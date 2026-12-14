#!/usr/bin/env bash
# Bootstrap the headless board explorer on Raspberry Pi OS, as the SSH user.
set -euo pipefail

usage() {
    cat <<'HELP'
Usage: bash setup-pi.sh [--check] [--receiver PATH]
Default: install missing receiver software and verify it.
--check: report software readiness without installing (exit 1 if incomplete).
--receiver PATH: also exercise this receiver in simulation.
Run as the account used by the desktop UI. Setup calls sudo when needed.
HELP
}
die() { printf '%s\n' "$*" >&2; exit 1; }

# Keep user-scoped packages available to the login account even under sudo.
if [[ $EUID == 0 && -n ${SUDO_USER:-} && $SUDO_USER != root ]]; then
    exec sudo -H -u "$SUDO_USER" -- bash "$0" "$@"
fi

check_only=false
receiver=
while (($#)); do
    case "$1" in
        --check) check_only=true ;;
        --receiver) [[ -n ${2:-} ]] || die '--receiver requires a path'; receiver=$2; shift ;;
        -h|--help) usage; exit 0 ;;
        *) usage >&2; die "Unknown option: $1" ;;
    esac
    shift
done

if ! command -v apt-get >/dev/null || ! command -v dpkg >/dev/null; then
    die 'Run this script on the Pi using Raspberry Pi OS or Debian.'
fi
arch=$(dpkg --print-architecture)
case "$arch" in
    arm64) platform=aarch64-linux-buster; digest=d4d16ff68cf87d675ce8b4995b563c857991379d22c71a30026217a5d2e3c131 ;;
    armhf) platform=arm-linux-raspbian; digest=87eac8b95962bf79497dc7132f785fa681087e21e91d8912b6a8eea6e120973d ;;
    *) die "Expected a Raspberry Pi OS arm64 or armhf installation. Found $arch." ;;
esac
if [[ -n $receiver ]]; then
    [[ -r $receiver ]] || die "Cannot read receiver: $receiver"
else
    module=tutorials/2-reduction-languages/allegory/board-explorer/receiver.rhm
    for candidate in "$(dirname -- "$0")/receiver.rhm" "$HOME/board-receiver/$module" "$HOME/context-rhombus/$module"; do
        if [[ -f $candidate ]]; then receiver=$candidate; break; fi
    done
fi

as_root() { if ((EUID == 0)); then "$@"; else sudo -- "$@"; fi; }
apt_updated=false
refresh_apt() {
    if ! "$apt_updated"; then as_root apt-get update; apt_updated=true; fi
}
apt_install() { refresh_apt; as_root apt-get install -y --no-install-recommends "$@"; }

work=
stage=
cleanup() {
    if [[ -n $work ]]; then rm -rf -- "$work"; fi
    if [[ -n $stage ]]; then as_root rm -rf -- "$stage"; fi
}
trap cleanup EXIT
download() {
    local url=$1 file=$2 checksum=$3
    if [[ -z $work ]]; then work=$(mktemp -d); fi
    if ! command -v curl >/dev/null || [[ ! -s /etc/ssl/certs/ca-certificates.crt ]]; then
        apt_install curl ca-certificates
    fi
    curl --fail --show-error --location --retry 3 --connect-timeout 15 --proto '=https' --proto-redir '=https' \
        --output "$work/$file" "$url"
    (cd "$work" && printf '%s  %s\n' "$checksum" "$file" | sha256sum -c -)
}

# Keep unrelated local installations intact. The receiver starts "racket" via SSH.
expose() {
    local from=$1 to=/usr/local/bin/${1##*/}
    if [[ -e $to || -L $to ]]; then
        [[ $from -ef $to ]] || die "$to already exists. Use $from on the SSH account’s PATH or move the conflicting launcher, then rerun."
    else
        as_root install -d /usr/local/bin
        as_root ln -s -- "$from" "$to"
    fi
    hash -r
}

rhombus_ok() {
    racket /dev/stdin <<'RHM'
#lang rhombus
import:
  ffi
  rhombus/json
  lib("redex/reduction-semantics.rkt") as redex
  lib("rackunit/main.rkt") as rackunit
unless json.from_string("[true]") == [#true] | error("Rhombus JSON check failed")
// The checkout also imports the Redex stepper inside a test submodule.
// Expand that dependency in the same way, without opening a display.
module test:
  import lib("redex/gui.rkt") as stepper
RHM
}
racket_ok() {
    command -v racket >/dev/null &&
        { racket -e '(require version/utils) (exit (if (version<=? "9.2" (version)) 0 1))' || rhombus_ok; }
}
install_racket() {
    local prefix=/opt/reflex-rhombus-1.1-racket-9.3
    local file="rhombus+racket-1.1+9.3-$platform-cs.sh"
    if [[ ! -x $prefix/bin/racket ]]; then
        [[ ! -e $prefix ]] || die "Incomplete runtime at $prefix. Move it aside and rerun."
        download "https://download.rhombus-lang.org/releases/1.1/installers/$file" "$file" "$digest"
        as_root install -d /opt
        stage=$(as_root mktemp -d /opt/reflex-stage.XXXXXXXX)
        as_root sh "$work/$file" --in-place --dest "$stage/runtime"
        as_root mv -T --no-clobber "$stage/runtime" "$prefix"
        as_root rm -rf -- "$stage"
        stage=
    fi
    expose "$prefix/bin/racket"
    expose "$prefix/bin/raco"
    expose "$prefix/bin/rhombus"
}
install_rhombus() {
    # The receiver's Redex imports also require the headless drawing libraries.
    apt_install libpangocairo-1.0-0
    local needed
    local -a packages
    needed=$(racket -e '(require pkg/lib)
      (for ([name (in-vector (current-command-line-arguments))] #:unless (pkg-directory name))
        (displayln name))' -- rhombus-lib rhombus-exe rhombus-json-lib rhombus-ffi-lib redex-lib redex-gui-lib rackunit-lib)
    if [[ -n $needed ]]; then
        mapfile -t packages <<< "$needed"
        racket -l raco -- pkg install --batch --auto --scope user --no-docs -j 2 "${packages[@]}"
    fi
}

midi_ok() { python3 -c 'from serial import Serial'; }
install_midi() { apt_install python3 python3-serial; }
dac_ok() { i2cset -V; }
install_dac() { apt_install i2c-tools; }
pico_ok() { mpremote --version; }
install_pico() {
    refresh_apt
    if apt-cache show mpremote >/dev/null 2>&1; then
        apt_install mpremote
    else
        local venv=/opt/reflex-mpremote
        apt_install python3-venv
        as_root /usr/bin/python3 -m venv "$venv"
        as_root "$venv/bin/python" -m pip install --disable-pip-version-check mpremote
        expose "$venv/bin/mpremote"
    fi
}
hat_ok() { 16uout -v; }
install_hat() {
    local commit=300e042b1d51df02371a470f0d10557f3e5055da
    download "https://codeload.github.com/SequentMicrosystems/16uout-rpi/tar.gz/$commit" 16uout.tar.gz \
        835e8cc8d535fad39c05ee1a4a5f83caf9968f0c308a78e4bcb9e06bb52ecb79
    apt_install build-essential libcrypt-dev
    tar -xzf "$work/16uout.tar.gz" -C "$work"
    make -C "$work/16uout-rpi-$commit"
    as_root install -D -m 0755 "$work/16uout-rpi-$commit/16uout" /usr/local/bin/16uout
}
rsync_ok() { rsync --version; }
install_rsync() { apt_install rsync; }

missing=0
ensure() {
    local label=$1 probe=$2 installer=$3
    if "$probe" >/dev/null 2>&1; then
        printf 'OK       %s\n' "$label"
    elif "$check_only"; then
        printf 'MISSING  %s\n' "$label"
        missing=$((missing + 1))
    else
        printf 'INSTALL  %s\n' "$label"
        "$installer"
        hash -r
        "$probe" >/dev/null || die "Verification failed for $label. Check the SSH account’s PATH and rerun."
        printf 'OK       %s\n' "$label"
    fi
}

ensure 'Racket for the receiver' racket_ok install_racket
ensure 'Rhombus with JSON, FFI and Redex' rhombus_ok install_rhombus
ensure 'DataPoint MIDI (Python 3 and pySerial)' midi_ok install_midi
ensure 'DFR1230 (i2cset)' dac_ok install_dac
ensure 'Pico 2 W (mpremote)' pico_ok install_pico
ensure 'Sequent HAT (16uout)' hat_ok install_hat
ensure 'Project transfer (rsync)' rsync_ok install_rsync

if ((missing)); then die "$missing software checks need attention. Run bash $0 to install."; fi
if [[ -n $receiver ]]; then
    printf 'Testing simulation with %s\n' "$receiver"
    snapshot=$(printf '%s\n' '["snapshot"]' | racket "$receiver") || die "Receiver simulation failed: $receiver"
    python3 -c '
import json, sys
r = json.load(sys.stdin)
if r.get("version") != 1 or r.get("hardware") is not False or r.get("signals") != "simulation" or len(r.get("settings", [])) != 16:
    sys.exit("Unexpected receiver snapshot")
' <<< "$snapshot"
    printf 'Receiver ready. Module path on Pi: %s\n' "$(realpath "$receiver")"
else
    printf 'Tools ready. Copy the project to the Pi, then run this script with --check --receiver /path/to/receiver.rhm.\n'
fi
