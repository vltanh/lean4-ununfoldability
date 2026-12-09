"""Serialize exact rational certificate data as Lean source."""

import argparse
from fractions import Fraction
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EDGE = ROOT / "Ununfoldability/Edge"
CELLS_PER_PART = 32
DATA_NAMESPACE = "Ununfoldability.Data"


def rational(value):
    value = Fraction(value)
    if value.denominator != 1:
        return f"({value.numerator} / {value.denominator})"
    return str(value.numerator) if value >= 0 else f"({value.numerator})"


def box(bounds):
    lo, hi = map(rational, bounds)
    return f"⟨{lo}, {hi}⟩"


def header(modules, docstring=None):
    lines = ["module", "", *(f"public import {module}" for module in modules), "",
             "@[expose] public section", ""]
    if docstring:
        lines.extend([docstring, ""])
    return lines + [f"namespace {DATA_NAMESPACE}", "",
                    "set_option maxRecDepth 1000000", "set_option maxHeartbeats 0", ""]


def cell_source(name, cell):
    roots = ", ".join(map(box, cell["roots"]))
    rows = []
    for witness in cell["witnesses"]:
        left, right = witness["triangles"]
        x, y = map(rational, witness["point"])
        rows.append(f"      ⟨{left}, {right}, ({x}, {y})⟩")
    return [
        f"def {name} : ParameterCell :=",
        f"  ⟨⟨{box(cell['range'])},",
        f"      ![{roots}]⟩,",
        "    ![",
        ",\n".join(rows) + "]⟩",
        "",
        f"theorem {name}_checked : CellChecked {name} := by",
        "  decide +kernel",
        "",
    ]


def part_source(part, cells, start):
    lines = header(["Ununfoldability.Edge.Cells"],
                   "/-! Exact certificate data. Regeneration is optional; Lean checks all entries. -/")
    names = []
    for index, cell in enumerate(cells, start):
        name = f"cell{index:03d}"
        names.append(name)
        lines.extend(cell_source(name, cell))
    proof = "checked_nil"
    for name in reversed(names):
        proof = f"checked_cons {name}_checked ({proof})"
    lines.extend([
        f"def {part} : List ParameterCell :=",
        "  [" + ", ".join(names) + "]",
        "",
        f"theorem {part}_checked :",
        f"    ∀ c ∈ {part}, CellChecked c :=",
        "  " + proof,
        "",
        f"end {DATA_NAMESPACE}",
        "",
    ])
    return "\n".join(lines)


def cover_source(parts):
    lines = header([f"Ununfoldability.Edge.Data.{part.capitalize()}" for part in parts])
    lines.extend([
        "/-- A closed cover of the complete normalized real parameter interval. -/",
        "def allCells : List ParameterCell :=",
    ])
    for start in range(0, len(parts), 8):
        group = parts[start:start + 8]
        continuation = " ++" if start + len(group) < len(parts) else ""
        lines.append(("  " if start == 0 else "    ") + " ++ ".join(group) + continuation)
    lines.extend(["", "theorem allCells_checked : ∀ c ∈ allCells, CellChecked c := by",
                  "  unfold allCells"])
    lines.extend(f"  apply checked_append {part}_checked" for part in parts[:-1])
    lines.extend([
        f"  exact {parts[-1]}_checked",
        "",
        "/-- The closed rational cells cover the unit interval. -/",
        "theorem allCells_cover :",
        "    Cover.covers (allCells.map (fun c => c.coefficients.range)) 0 1 = true := by",
        "  decide +kernel",
        "",
        "theorem canonical_family {r : ℝ} (hlo : 0 ≤ r) (hhi : r ≤ 1) :",
        "    ¬ EdgeUnfoldable r :=",
        "  coveredCells_obstruct allCells_checked allCells_cover hlo hhi",
        "",
        f"end {DATA_NAMESPACE}",
        "",
    ])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check the generated sources")
    args = parser.parse_args()
    cells = json.loads((ROOT / "research/family_certificate.json").read_text())["cells"]
    output = {}
    parts = []
    for index, start in enumerate(range(0, len(cells), CELLS_PER_PART)):
        part = f"part{index:02d}"
        parts.append(part)
        output[EDGE / f"Data/{part.capitalize()}.lean"] = part_source(
            part, cells[start:start + CELLS_PER_PART], start
        )
    output[EDGE / "CertificateData.lean"] = cover_source(parts)
    for path, source in output.items():
        if args.check:
            if path.read_text() != source:
                raise SystemExit(f"Certificate source differs: {path.relative_to(ROOT)}")
        elif not path.exists() or path.read_text() != source:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(source)
    print("Lean certificate sources match the rational data.")


if __name__ == "__main__":
    main()
