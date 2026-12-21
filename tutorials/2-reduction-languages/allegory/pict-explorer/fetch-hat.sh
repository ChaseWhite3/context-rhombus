#!/bin/sh
# Refresh the photos and schematic excerpts of the Sequent Microsystems
# "Sixteen 0-10V Analog Outputs" HAT (SKU SM-I-027) for the explorer's HAT
# views: the board from underneath and from the top, the Pi connector (page 1), the processor
# (page 2) and the sixteen output channels (pages 6 and 7).
# Needs curl, pdftoppm, pdftotext and racket.
#
# They come from the maker's product page,
#   https://sequentmicrosystems.com/products/sixteen-0-10v-analog-outputs
# and are © Sequent Microsystems, with no licence stated on the product page.
# This script replaces the two JPEGs and ten PNGs included in the repository.
#
# The schematic is of board version 2.0. Version 1.1 is on the same page as
# 16-0-10V-OUTPUTS-Schematic-V1.1.pdf.
set -e
cd "$(dirname "$0")"
files=https://cdn.shopify.com/s/files/1/0534/4392/0067/files
pdf="${1:-$(mktemp -d)/hat-schematic.pdf}"
[ -f "$pdf" ] || curl -sL -o "$pdf" "$files/16-0-10V-OUTPUTS-Schematic-V2_0.pdf"
curl -sL -o hat-board.jpg "$files/sixteen-0-10v-analog-outputs-green-pcb-hat-5.jpg"
# The top of the board, whose silkscreen names the sixteen output terminals.
curl -sL -o hat-top.jpg "$files/sixteen-0-10v-analog-outputs-green-hat-terminal-connectors.jpg"
# Page 1: J1, the 40-pin connector, with SDA on pin 3 and SCL on pin 5.
pdftoppm -f 1 -l 1 -r 250 -x 648 -y 292 -W 1414 -H 958 -png -singlefile "$pdf" hat-connector
# Page 2: the STM32 that SDA and SCL run to, and that makes the PWM signals.
pdftoppm -f 2 -l 2 -r 250 -x 150 -y 60 -W 2030 -H 1400 -png -singlefile "$pdf" hat-processor
# Pages 6 and 7: the sixteen output channels, two to a picture. Each pair
# of PWM signals is filtered and amplified into two 10V_OUT lines that leave
# by pins 1 and 3 of one connector, J6 to J13. The picture is named for the
# first output of its pair.
# Each is kept as it was cut, too, for trace-hat.rkt to find the wires in.
raw="$(mktemp -d)"
crop() {
  pdftoppm -f "$1" -l "$1" -r 250 -x "$2" -y "$3" -W 1300 -H "$4" -png -singlefile "$pdf" "hat-outputs-$5"
  cp "hat-outputs-$5.png" "$raw/raw-$5.png"
}
# The first eight terminals are on the left edge of the board, seen from the
# top, so their signals leave to the left. Their pictures are turned over to
# run that way, with the words put back the right way round.
words="$(mktemp -d)/words.html"
pdftotext -f 6 -l 6 -bbox "$pdf" "$words"
flipped() {
  crop 6 "$1" "$2" "$3" "$4"
  racket flip-schematic.rkt "$words" 250 "$1" "$2" "hat-outputs-$4.png"
}
flipped 180 110 690 1
flipped 180 814 798 3
flipped 1431 110 690 5
flipped 1431 814 798 7
crop 7 79 135 690 9
crop 7 79 839 798 11
crop 7 1331 135 690 13
crop 7 1331 839 798 15
# Where each output's signal runs on its schematic: the nets from the PWM
# signal to the terminal, for the explorer to light.
racket trace-hat.rkt "$raw" > hat-traces.rhm
echo "wrote hat-traces.rhm, hat-board.jpg, hat-top.jpg, hat-connector.png, hat-processor.png and hat-outputs-1.png to hat-outputs-15.png in $(pwd)"
