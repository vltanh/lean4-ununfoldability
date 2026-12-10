#!/usr/bin/env python3
"""Export explicit normalized-star witnesses as uncompiled Lean source.

No compiler, elaborator, Lake command, or external proof oracle is invoked.
The source contains the executable search checks and the proof transporting
their result to every normalized target through TriangulationSearch.
"""

import gzip
import json
from collections import defaultdict
from pathlib import Path


ROOT = Path(__file__).resolve().parents[3]
SOURCE = ROOT / "data/vertex/minima/minima_normalized_triangulations.json.gz"
DEST = ROOT / "Ununfoldability/Vertex/Minima/TriangulationData"


def ls(items):
    return "[" + ", ".join(map(str, items)) + "]"


def complex_source(faces):
    return "{" + ", ".join("{" + ", ".join(map(str, t)) + "}" for t in faces) + "}"


def main():
    data = json.loads(gzip.decompress(SOURCE.read_bytes()))
    data["description"] = (
        "Literal normalized maximum-degree-star completions and explicit vertex "
        "permutations. Boundary-extension completeness is supplied by the "
        "uncompiled TriangulationSearch and TriangulationData Lean sources; "
        "the separate original-map normalization bridge is not asserted by this data."
    )
    SOURCE.write_bytes(gzip.compress(json.dumps(data, separators=(",", ":")).encode(), mtime=0))
    DEST.mkdir(parents=True, exist_ok=True)
    targets = {row["id"]: i for i, row in enumerate(data["targets"])}
    header = "module\n\npublic import Ununfoldability.Vertex.Minima.TriangulationCertificate\n\n@[expose] public section\n\nnamespace Ununfoldability.Vertex.Minima.TriangulationData\n\nopen TriangulationSearch\n\n"
    rows = []
    for row in data["targets"]:
        edges = "[" + ", ".join(f"({u}, {v})" for u, v in row["edges"]) + "]"
        faces = "[" + ", ".join(ls(t) for t in row["faces"]) + "]"
        rows.append(f'  ⟨"{row["id"]}", ⟨{row["V"]}, {faces}, {edges}⟩⟩')
    (DEST / "Targets.lean").write_text(header + "def targets : List CensusTarget := [\n" + ",\n".join(rows) + "\n]\n\nend Ununfoldability.Vertex.Minima.TriangulationData\n")
    groups = defaultdict(list)
    for w in data["witnesses"]:
        groups[w["n"], w["d"]].append(w)
    parts = []
    for (n, d), rows in sorted(groups.items()):
        name = f"Order{n}Degree{d}"
        parts.append((n, d, name))
        header = f"module\n\npublic import Ununfoldability.Vertex.Minima.TriangulationData.Targets\n\n@[expose] public section\n\n/-! Literal witnesses; the kernel check below is draft proof text only. -/\n\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\nnamespace Ununfoldability.Vertex.Minima.TriangulationData.{name}\n\nopen TriangulationSearch\n\n"
        witnesses = []
        for w in rows:
            witnesses.append(f"  ⟨{n}, {d}, {complex_source(w['faces'])}, {targets[w['target']]}, {ls(w['permutation'])}⟩")
        body = "def witnesses : List LeafWitness := [\n" + ",\n".join(witnesses) + "\n]\n\n"
        body += "theorem witnesses_valid : ∀ w ∈ witnesses, ValidWitness targets w := by\n  decide +kernel\n\n"
        body += f"theorem search_checked :\n    check {n} {d} (fan {d}) (accept targets witnesses {n})\n      (2 * {n} - 4) (fan {d}) = true := by\n  decide +kernel\n\n"
        (DEST / (name + ".lean")).write_text(header + body + f"end Ununfoldability.Vertex.Minima.TriangulationData.{name}\n")
    out = "module\n\n" + "".join(f"public import Ununfoldability.Vertex.Minima.TriangulationData.{name}\n" for _, _, name in parts)
    out += "\n@[expose] public section\n\n/-! Exhaustive normalized triangulations of orders four through nine.\nThis theorem still exposes the ordinary normalized-triangulation properties;\nit does not assume membership in the table. Uncompiled draft. -/\n\nnamespace Ununfoldability.Vertex.Minima.TriangulationData\n\nopen TriangulationSearch\n\n"
    out += "def witnesses : List LeafWitness :=\n  " + " ++\n  ".join(name + ".witnesses" for _, _, name in parts) + "\n\n"
    out += "theorem normalized_census {n d : Nat} {T : Complex}\n    (hn : 4 ≤ n) (hn' : n ≤ 9) (hd : d < n)\n    (hmax : 6 * n - 12 ≤ n * d)\n    (hseed : fan d ⊆ T) (hvalid : PartialValid n d (fan d) T)\n    (hclosed : ∀ e ∈ allEdges n, edgeCount T e = 0 ∨ edgeCount T e = 2)\n    (hdual : DualConnected n T) (hsize : T.card = 2 * n - 4)\n    (hlinks : CyclicLinks n T) :\n    ∃ w ∈ witnesses, w.vertices = n ∧ w.source = T ∧ ValidWitness targets w := by\n"
    out += "  have hcases :\n      " + " ∨\n      ".join(f"(n = {n} ∧ d = {d})" for n, d, _ in parts) + " := by\n    interval_cases n <;> norm_num at hmax <;> omega\n"
    out += "  rcases hcases with " + " | ".join("h" for _ in parts) + "\n"
    for n, d, name in parts:
        out += f"  · rcases h with ⟨rfl, rfl⟩\n    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target\n      (by omega : 0 < {d}) hseed hvalid hclosed hdual hsize hlinks {name}.search_checked\n    exact ⟨w, by simp only [witnesses, List.mem_append]; tauto, hn, hs, hv⟩\n"
    out += "\nend Ununfoldability.Vertex.Minima.TriangulationData\n"
    (DEST.parent / "TriangulationData.lean").write_text(out)
    print(json.dumps({"parts": len(parts), "targets": len(targets), "witnesses": sum(map(len, groups.values()))}))


if __name__ == "__main__":
    main()
