#!/usr/bin/env python3
"""Synchronize or check the definitions in the standalone Challenge."""

import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
DEFINITIONS = ROOT / "Ununfoldability/Edge/Definitions.lean"
CHALLENGE = ROOT / "Palomar/Edge/TopologicallyConvex/Challenge.lean"
VERTEX_CHALLENGE = ROOT / "Palomar/Vertex/TopologicallyConvex/Challenge.lean"
VERTEX_SOLUTION = ROOT / "Palomar/Vertex/TopologicallyConvex/Solution.lean"
VERTEX_SOURCES = (
    "Minima/Certificate", "Minima/Boundary", "Minima/Incidence", "Minima/HullExclusion",
    "Minima/ResidualCertificate", "Noncrossing", "SupportStrip", "PolygonBoundary",
    "PolygonRegion", "PolyhedralSurface", "VertexUnfolding", "Minimum",
)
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


def check_vertex_challenge() -> None:
    namespace = "namespace UnunfoldabilityVertexChallenge\n"
    definitions, _, statements = VERTEX_CHALLENGE.read_text(encoding="utf-8").partition(namespace)
    solution = VERTEX_SOLUTION.read_text(encoding="utf-8").partition(namespace)[2]
    declaration = re.compile(r"^(?:abbrev|def|inductive|structure|theorem) (\S+)", re.M)

    def blocks(source: str) -> list[str]:
        return [source[match.start():].split("\n\n", 1)[0] for match in declaration.finditer(source)]

    source_blocks = {
        block
        for module in VERTEX_SOURCES
        for block in blocks((ROOT / f"Ununfoldability/Vertex/{module}.lean").read_text(encoding="utf-8"))
    }
    for block in blocks(definitions):
        if block not in source_blocks:
            raise SystemExit(f"Vertex Challenge declaration differs from the library: {block.splitlines()[0]}")

    def signatures(source: str) -> dict[str, str]:
        return {
            block.split()[1]: block.split(" :=", 1)[0]
            for block in blocks(source)
        }

    config = json.loads(VERTEX_CHALLENGE.with_name("comparator.json").read_text(encoding="utf-8"))
    compared = {name.removeprefix("UnunfoldabilityVertexChallenge.") for name in config["theorem_names"]}
    challenge_types = signatures(statements)
    solution_types = signatures(solution)
    if set(challenge_types) != compared or any(
        signature != solution_types.get(name) for name, signature in challenge_types.items()
    ):
        raise SystemExit("Vertex Challenge and Solution theorem statements differ")
    print("Vertex Challenge declarations and theorem statements match")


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
        check_vertex_challenge()
    else:
        CHALLENGE.write_text(before + definitions + after, encoding="utf-8")


if __name__ == "__main__":
    main()
