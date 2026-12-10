#!/usr/bin/env python3
"""Export normalized-star witnesses and their kernel replay as Lean source."""

import gzip
import json
from collections import defaultdict
from pathlib import Path

from normalized_triangulations import SearchNode, normalized_search


ROOT = Path(__file__).resolve().parents[3]
SOURCE = ROOT / "data/vertex/minima/minima_normalized_triangulations.json.gz"
DEST = ROOT / "Ununfoldability/Vertex/Minima/TriangulationData"
MODULE_ROOT = "Ununfoldability.Vertex.Minima.TriangulationData"
# Limit kernel reduction to subtrees small enough to replay independently.
KERNEL_BATCH_SIZE = 12


def ls(items):
    return "[" + ", ".join(map(str, items)) + "]"


def complex_source(faces):
    return "{" + ", ".join("{" + ", ".join(map(str, t)) + "}" for t in faces) + "}"


def replay_shape(n, d, node, name, state):
    """Emit a search step and list the children requiring separate proofs."""
    if node.size <= KERNEL_BATCH_SIZE or node.boundary_edge is None:
        return ["  decide +kernel"], []
    u, v = node.boundary_edge
    tactics = [f"  refine check_succ_of_children (edge := ({u}, {v})) (by decide +kernel) ?_",
               "  intro w", "  fin_cases w"]
    children = []
    for w in range(n):
        triangle = f"{{{w}, {u}, {v}}}"
        if w in node.children:
            child = f"{name}_{w}"
            children.append((node.children[w], child, triangle))
            tactics.append(f"  · exact fun _ => {child}_checked")
        else:
            tactics.append(
                "  · exact fun h => ((by decide +kernel :\n"
                f"      ¬ admissible {n} {d} (fan {d}) ({state}) {triangle}) h).elim"
            )
    return tactics, children


def replay_theorem(n, d, name, fuel, state, tactics):
    return (f"theorem {name}_checked :\n"
            f"    check {n} {d} (fan {d}) (accept targets witnesses {n})\n"
            f"      {fuel} ({state}) = true := by\n" + "\n".join(tactics) + "\n\n")


def subtree_source(n, d, node, name, fuel, parent, triangle):
    tactics, children = replay_shape(n, d, node, name, name)
    source = f"def {name} : TriangulationSearch.Complex := insert {triangle} ({parent})\n\n"
    for child, child_name, child_triangle in children:
        source += subtree_source(n, d, child, child_name, fuel - 1, name, child_triangle)
    return source + replay_theorem(n, d, name, fuel, name, tactics)


def order_module(name, imports, body):
    header = "module\n\n" + "".join(f"public import {MODULE_ROOT}.{imp}\n" for imp in imports)
    header += ("\n@[expose] public section\n\nset_option maxRecDepth 1000000\n"
               "set_option maxHeartbeats 0\n\n"
               f"namespace {MODULE_ROOT}.{name}\n\nopen TriangulationSearch\n\n")
    return header + body + f"end {MODULE_ROOT}.{name}\n"


def main():
    data = json.loads(gzip.decompress(SOURCE.read_bytes()))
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
        witnesses = []
        for w in rows:
            witnesses.append(f"  ⟨{n}, {d}, {complex_source(w['faces'])}, {targets[w['target']]}, {ls(w['permutation'])}⟩")
        body = "def witnesses : List LeafWitness := [\n" + ",\n".join(witnesses) + "\n]\n\n"
        body += "theorem witnesses_valid : ∀ w ∈ witnesses, ValidWitness targets w := by\n  decide +kernel\n\n"
        root = SearchNode()
        normalized_search(n, d, root)
        state, fuel = f"fan {d}", 2 * n - 4
        tactics, children = replay_shape(n, d, root, "search", state)
        imports = ["Targets"]
        if children:
            directory = DEST / name
            directory.mkdir(exist_ok=True)
            witness_module = f"{name}.Witnesses"
            (directory / "Witnesses.lean").write_text(order_module(name, imports, body))
            imports, body = [witness_module], ""
            for child, child_name, triangle in children:
                branch = f"Branch{child_name.rsplit('_', 1)[1]}"
                imports.append(f"{name}.{branch}")
                branch_body = subtree_source(n, d, child, child_name, fuel - 1, state, triangle)
                (directory / f"{branch}.lean").write_text(order_module(name, [witness_module], branch_body))
        body += replay_theorem(n, d, "search", fuel, state, tactics)
        (DEST / f"{name}.lean").write_text(order_module(name, imports, body))
    out = "module\n\n" + "".join(f"public import Ununfoldability.Vertex.Minima.TriangulationData.{name}\n" for _, _, name in parts)
    out += "\n@[expose] public section\n\n/-! Exhaustive normalized triangulations of orders four through nine. -/\n\nnamespace Ununfoldability.Vertex.Minima.TriangulationData\n\nopen TriangulationSearch\n\n"
    out += "def witnesses : List LeafWitness :=\n  " + " ++\n  ".join(name + ".witnesses" for _, _, name in parts) + "\n\n"
    out += "private def censusOrder (n d : Nat) : Prop :=\n    "
    out += " ∨\n    ".join(f"(n = {n} ∧ d = {d})" for n, d, _ in parts)
    out += "\n\nprivate instance (n d : Nat) : Decidable (censusOrder n d) := by\n  unfold censusOrder\n  infer_instance\n\n"
    out += "private theorem census_orders {n d : Nat} (hn : 4 ≤ n) (hn' : n ≤ 9)\n    (hd : d < n) (hmax : 6 * n - 12 ≤ n * d) : censusOrder n d := by\n"
    out += "  have h : ∀ n ∈ List.range 10, ∀ d ∈ List.range 9,\n      4 ≤ n → d < n → 6 * n - 12 ≤ n * d → censusOrder n d := by\n    decide +kernel\n"
    out += "  exact h n (List.mem_range.mpr (by omega)) d (List.mem_range.mpr (by omega)) hn hd hmax\n\n"
    out += "theorem normalized_census {n d : Nat} {T : TriangulationSearch.Complex}\n    (hn : 4 ≤ n) (hn' : n ≤ 9) (hd : d < n)\n    (hmax : 6 * n - 12 ≤ n * d)\n    (hseed : fan d ⊆ T) (hvalid : PartialValid n d (fan d) T)\n    (hclosed : ∀ e ∈ allEdges n, edgeCount T e = 0 ∨ edgeCount T e = 2)\n    (hdual : DualConnected n T) (hsize : T.card = 2 * n - 4)\n    (hlinks : CyclicLinks n T) :\n    ∃ w ∈ witnesses, w.vertices = n ∧ w.source = T ∧ ValidWitness targets w := by\n"
    out += "  rcases census_orders hn hn' hd hmax with " + " | ".join("h" for _ in parts) + "\n"
    for index, (_, d, name) in enumerate(parts):
        out += f"  · rcases h with ⟨rfl, rfl⟩\n    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target\n      (by decide : 0 < {d}) hseed hvalid hclosed hdual hsize hlinks {name}.search_checked\n"
        out += "    refine ⟨w, ?_, hn, hs, hv⟩\n    unfold witnesses\n"
        out += "    apply List.mem_append_left _\n" * (len(parts) - index - 1)
        if index:
            out += "    exact List.mem_append_right _ hw\n"
        else:
            out += "    exact hw\n"
    out += "\nend Ununfoldability.Vertex.Minima.TriangulationData\n"
    (DEST.parent / "TriangulationData.lean").write_text(out)
    print(json.dumps({"parts": len(parts), "targets": len(targets), "witnesses": sum(map(len, groups.values()))}))


if __name__ == "__main__":
    main()
