#!/usr/bin/env python3
"""Synchronize or check the definitions in the standalone Challenge."""

import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFINITIONS = ROOT / "Ununfoldability/Edge/Definitions.lean"
CHALLENGE = ROOT / "Palomar/Challenge.lean"
BEGIN = "-- BEGIN SHARED DEFINITIONS\n"
END = "-- END SHARED DEFINITIONS\n"


def split_at_definitions(path: Path) -> tuple[str, str, str]:
    text = path.read_text(encoding="utf-8")
    if text.count(BEGIN) != 1 or text.count(END) != 1:
        raise SystemExit(f"{path.name} must have one pair of shared definition markers")
    before, _, rest = text.partition(BEGIN)
    shared, end, after = rest.partition(END)
    if not end:
        raise SystemExit(f"{path.name} has shared definition markers out of order")
    return before + BEGIN, shared, END + after


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check the copy without writing it")
    args = parser.parse_args()

    _, definitions, _ = split_at_definitions(DEFINITIONS)
    before, challenge, after = split_at_definitions(CHALLENGE)
    if args.check:
        if challenge != definitions:
            raise SystemExit("Run python3 scripts/sync_challenge_defs.py to synchronize the Challenge")
        print("Challenge definitions match the library")
    else:
        CHALLENGE.write_text(before + definitions + after, encoding="utf-8")


if __name__ == "__main__":
    main()
