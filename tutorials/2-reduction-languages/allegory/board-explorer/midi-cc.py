"""Send one MIDI Control Change through a DataPoint serial interface on the Pi."""
import argparse

import serial


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("port", help="Linux UART device wired to the MIDI interface")
    args.add_argument("channel", type=int, choices=range(1, 17), metavar="CHANNEL")
    args.add_argument("controller", type=int, choices=range(128), metavar="CC")
    args.add_argument("value", type=int, choices=range(128), metavar="VALUE")
    cmd = args.parse_args()
    message = bytes([0xB0 + cmd.channel - 1, cmd.controller, cmd.value])
    with serial.Serial(cmd.port, 31250, write_timeout=2, exclusive=True) as uart:
        if uart.write(message) != len(message):
            raise OSError("Incomplete MIDI Control Change")
        uart.flush()


if __name__ == "__main__":
    main()
