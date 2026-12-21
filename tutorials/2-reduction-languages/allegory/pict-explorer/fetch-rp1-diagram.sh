#!/bin/sh
# Fetch two figures from the RP1 Peripherals datasheet for the explorer's
# data and clock views: the system diagram of RP1 (Figure 2), shown on the
# chip, and the diagram of a single IO pad (Figure 4), shown on the header.
# Needs curl and pdftoppm.
#
# Raspberry Pi RP1 Peripherals © 2023 Raspberry Pi Ltd, CC BY-ND 4.0
# https://creativecommons.org/licenses/by-nd/4.0/
# This script regenerates the two included PNGs by extracting the figures
# from https://datasheets.raspberrypi.com/rp1/rp1-peripherals.pdf at 250 dpi.
set -e
cd "$(dirname "$0")"
pdf="${1:-$(mktemp -d)/rp1-peripherals.pdf}"
[ -f "$pdf" ] || curl -sL -o "$pdf" https://datasheets.raspberrypi.com/rp1/rp1-peripherals.pdf
# Page 7, from the PCIe endpoint and AXI arbiter down to the peripherals and GPIO.
pdftoppm -f 7 -l 7 -r 250 -x 478 -y 1109 -W 1310 -H 1166 -png -singlefile "$pdf" rp1-system-diagram
# Page 19, the figure alone.
pdftoppm -f 19 -l 19 -r 250 -x 400 -y 275 -W 1475 -H 794 -png -singlefile "$pdf" rp1-io-pad
echo "wrote $(pwd)/rp1-system-diagram.png and $(pwd)/rp1-io-pad.png"
