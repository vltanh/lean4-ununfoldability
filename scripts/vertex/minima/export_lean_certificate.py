#!/usr/bin/env python3
"""Export finite support certificates as kernel-checkable Lean literals.

This script is a convenience for producing source, not part of Lean's trust
base.  Certificate.lean independently constructs all models and assignments
and checks each supplied outcome.  No theorem is generated from a Python
boolean, digest, serialized proof, or external executable.
"""
from __future__ import annotations

import argparse
from itertools import combinations, product
import gzip
import json
import re
from pathlib import Path


ROOT = Path(__file__).resolve().parents[3]
DATA = ROOT / "data/vertex/minima"
TARGET = ROOT / "Ununfoldability/Vertex/Minima/Data"
BATCH = 4


def read(name):
    path = DATA / name
    if path.exists():
        return json.loads(path.read_text())
    with gzip.open(str(path) + ".gz", "rt") as source:
        return json.load(source)


def models_for(cycle):
    result = []
    for hull in combinations(cycle, 3):
        result.append((set(tuple(sorted(p)) for p in combinations(hull, 2)),
                       set(cycle) - set(hull), set(hull)))
    for a, b, c, d in combinations(cycle, 4):
        result.append(({tuple(sorted((a, c))), tuple(sorted((b, d)))},
                       set(), {a, b, c, d}))
    return result


def outcomes_for(graph, record):
    """Select witnesses; Lean independently verifies every selection."""
    models = list(map(models_for, graph["faces"]))
    dimensions = [f for f, ms in enumerate(models) if len(ms) > 1]
    assert dimensions == record["dimensions"]
    radices = [len(models[f]) for f in dimensions]
    count = 1
    for radix in radices:
        count *= radix
    outcomes = [None] * count

    def index(choice):
        value = 0
        for digit, radix in zip(choice, radices):
            assert 0 <= digit < radix
            value = value * radix + digit
        return value

    for j, certificate in enumerate(record["certificates"]):
        for choice in product(*certificate["box"]):
            i = index(choice)
            if outcomes[i] is None:
                outcomes[i] = j + 3
    residuals = []
    declared = {tuple(r["choices"]) for r in record["failures"]}
    degree = [0] * graph["V"]
    for a, b in graph["edges"]:
        degree[a] += 1
        degree[b] += 1
    for reduced in product(*(range(radix) for radix in radices)):
        full = [0] * len(models)
        for f, digit in zip(dimensions, reduced):
            full[f] = digit
        i = index(reduced)
        if reduced in declared:
            residuals.append(full)
        if outcomes[i] is not None:
            continue
        chosen = [ms[d] for ms, d in zip(models, full)]
        omitted = set().union(*(m[1] for m in chosen))
        if len(omitted) + 4 > graph["V"]:
            outcomes[i] = 0
            continue
        corner_count = [0] * graph["V"]
        for cycle, (_, omitted, hull) in zip(graph["faces"], chosen):
            for k, v in enumerate(cycle):
                if (v in omitted and cycle[k - 1] in hull
                        and cycle[(k + 1) % len(cycle)] in hull):
                    corner_count[v] += 1
        if any(d == 3 and c > 1 for d, c in zip(degree, corner_count)):
            outcomes[i] = 1
            continue
        assert reduced in declared, (graph["id"], reduced)
        outcomes[i] = 2
    assert all(x is not None for x in outcomes)
    return outcomes, residuals


def list_lit(items):
    return "[" + ", ".join(map(str, items)) + "]"


def nat_lists(items):
    return list_lit(map(list_lit, items))


def decision_tree(graph, record, outcomes):
    """Compress coverage by an exhaustively checked binary domain split.

    Search choices are untrusted: Lean checks each branch's singleton/erasure
    domains and every covering leaf independently.
    """
    dimensions = record["dimensions"]
    radices = [len(models_for(graph["faces"][f])) for f in dimensions]
    initial = tuple((1 << r) - 1 for r in radices)
    masks = [tuple(sum(1 << j for j in allowed) for allowed in c["box"])
             for c in record["certificates"]]
    used = set()
    nodes = 0

    def visit(domain, candidates):
        nonlocal nodes
        nodes += 1
        best = None
        best_volume = -1
        for c in candidates:
            overlap = tuple(d & b for d, b in zip(domain, masks[c]))
            if overlap == domain:
                used.add(c)
                return ("trail", c)
            volume = 1
            for m in overlap:
                volume *= m.bit_count()
            if volume > best_volume:
                best_volume = volume
                best = c
        if all(d.bit_count() == 1 for d in domain):
            index = 0
            for d, radix in zip(domain, radices):
                index = index * radix + d.bit_length() - 1
            code = outcomes[index]
            if code >= 3:
                used.add(code - 3)
                return ("trail", code - 3)
            return (("hull", "corner", "residual")[code],)
        if best is None:
            axis = max(range(len(domain)), key=lambda k: domain[k].bit_count())
            chosen = domain[axis] & -domain[axis]
        else:
            # Separate all allowed values of a promising covering box at once.
            options = []
            for k, (d, b) in enumerate(zip(domain, masks[best])):
                yes_mask = d & b
                no_mask = d & ~b
                if not yes_mask or not no_mask:
                    continue
                yes_count = sum(bool(masks[c][k] & yes_mask) for c in candidates)
                no_count = sum(bool(masks[c][k] & no_mask) for c in candidates)
                options.append((max(yes_count, no_count),
                                -min(yes_mask.bit_count(), no_mask.bit_count()), k, yes_mask))
            _, _, axis, chosen = min(options)
        yes_domain = list(domain)
        no_domain = list(domain)
        yes_domain[axis] = chosen
        no_domain[axis] &= ~chosen
        assert no_domain[axis]
        yes_candidates = [c for c in candidates if masks[c][axis] & chosen]
        no_candidates = [c for c in candidates if masks[c][axis] & no_domain[axis]]
        yes = visit(tuple(yes_domain), yes_candidates)
        no = visit(tuple(no_domain), no_candidates)
        return ("split", dimensions[axis], chosen, yes, no)

    tree = visit(initial, list(range(len(masks))))
    used = sorted(used)
    return tree, used, nodes


def decision_blocks(name, graph, record, tree, used, block_limit=96):
    """Small reduction lemmas composed by an ordinary proved implication."""
    renumber = {old: new for new, old in enumerate(used)}
    sizes = {}

    def size(t):
        result = 1 if t[0] != "split" else 1 + size(t[3]) + size(t[4])
        sizes[id(t)] = result
        return result

    size(tree)

    def values(mask):
        return [j for j in range(mask.bit_length()) if mask & (1 << j)]

    def lean(t):
        if t[0] == "trail":
            return f"(.trail {renumber[t[1]]})"
        if t[0] == "split":
            return f"(.split {t[1]} {list_lit(values(t[2]))} {lean(t[3])} {lean(t[4])})"
        return f".{t[0]}"

    definitions = []
    proofs = []
    serial = 0
    initial = [list(range(len(models_for(c)))) for c in graph["faces"]]

    def build(t, domain):
        nonlocal serial
        if sizes[id(t)] <= block_limit:
            tree_name = f"{name}_tree{serial:03d}"
            serial += 1
            definitions.append(f"def {tree_name} : Decision := {lean(t)}\n")
            proofs.append(f'''theorem {tree_name}_checked :
    checkDecision {name} {nat_lists(domain)} {tree_name} = true := by decide +kernel
''')
            return tree_name
        _, f, chosen, yes, no = t
        choices = values(chosen)
        yes_domain = [list(xs) for xs in domain]
        no_domain = [list(xs) for xs in domain]
        yes_domain[f] = [j for j in domain[f] if j in choices]
        no_domain[f] = [j for j in domain[f] if j not in choices]
        yes_name = build(yes, yes_domain)
        no_name = build(no, no_domain)
        tree_name = f"{name}_tree{serial:03d}"
        serial += 1
        definitions.append(f"def {tree_name} : Decision := .split {f} {list_lit(choices)} {yes_name} {no_name}\n")
        proofs.append(f'''theorem {tree_name}_checked :
    checkDecision {name} {nat_lists(domain)} {tree_name} = true := by
  exact checkDecision_split_of_checks {name} {nat_lists(domain)}
    {f} {list_lit(choices)} {yes_name} {no_name} (by decide +kernel)
    {yes_name}_checked {no_name}_checked
''')
        return tree_name

    root = build(tree, initial)
    return "\n".join(definitions), "\n".join(proofs), root


def entry_source(i, graph, record):
    from noncrossing_trails import vertex_rotations, noncrossing_trail
    outcomes, residuals = outcomes_for(graph, record)
    tree, used, tree_nodes = decision_tree(graph, record, outcomes)
    certificates = [record["certificates"][j] for j in used]
    rotations = vertex_rotations(graph["V"], graph["faces"])
    converted = [noncrossing_trail(graph["V"], graph["faces"], c["trail"], rotations)
                 for c in certificates]
    edges = list_lit(f"({a}, {b})" for a, b in graph["edges"])
    trails = ",\n    ".join(
        list_lit(f"⟨{f}, {a}, {b}⟩" for f, a, b in trail)
        for trail in converted)
    boxes = []
    for certificate in certificates:
        full_box = [[0] for _ in graph["faces"]]
        for f, allowed in zip(record["dimensions"], certificate["box"]):
            full_box[f] = allowed
        boxes.append(nat_lists(full_box))
    boxes_lit = ",\n    ".join(boxes)
    def lookup_lit(lo, hi):
        if lo == hi:
            return ".empty"
        mid = (lo + hi) // 2
        return f"(.node {mid} {boxes[mid]} {lookup_lit(lo, mid)} {lookup_lit(mid + 1, hi)})"
    lookup = lookup_lit(0, len(boxes))
    name = f"entry{i:04d}"
    tree_defs, tree_proofs, tree_root = decision_blocks(name, graph, record, tree, used)
    source = tree_defs + f'''\n/-- {graph["id"]}: {len(outcomes)} exhaustive model assignments. -/
def {name} : Entry := {{
  incidence := ⟨{graph["V"]}, {nat_lists(graph["faces"])}, {edges}⟩
  trails := ⟨[
    {trails}]⟩
  boxes := ⟨[
    {boxes_lit}]⟩
  boxLookup := {lookup}
  residuals := {nat_lists(residuals)}
  outcomes := []
  tree := {tree_root} }}

def {name}_rotations : VertexRotations := {nat_lists(rotations)}

theorem {name}_noncrossing :
    checkNoncrossingWitnesses {name}.incidence {name}_rotations {name}.trails = true := by
  decide +kernel

theorem {name}_witnesses_checked :
    checkWitnesses {name}.incidence (modelTable {name}.incidence)
      {name}.trails {name}.boxes = true := by decide +kernel

theorem {name}_lookup_checked :
    LookupTree.checkAgreement {name}.boxLookup {name}.boxes {name}.trails.size [] = true := by
  decide +kernel

{tree_proofs}

theorem {name}_checked : checkTreeEntry {name} = true :=
  Bool.and_eq_true_iff.mpr ⟨{name}_witnesses_checked,
    Bool.and_eq_true_iff.mpr ⟨{name}_lookup_checked, {tree_root}_checked⟩⟩

'''
    return source, len(outcomes), len(residuals), len(used), tree_nodes


def residual_sources(graphs, by_id):
    from noncrossing_trails import vertex_rotations, noncrossing_trail
    from minima_verify_residual_certificate import (
        NOTCH_CASES, WEAK_DISJUNCTIONS, adjacent_reflex_collision, normalize)
    graph_by_id = {g["id"]: g for g in graphs}
    refined = read("minima_weak_refine_results.json")
    extra_trails = {}
    for row in read("minima_construction_flat_trails.json"):
        f, a, b = row["extra_pair"]
        extra_trails[(row["id"], row["failure"], f, min(a, b), max(a, b))] = row["trail"]
    for row in read("minima_lower_e15_flat_trails.json"):
        a, b = row["additional_weak_pair"]
        extra_trails[(row["id"], 0, row["face"], min(a, b), max(a, b))] = row["trail"]

    def trail_lit(trail):
        return list_lit(f"⟨{f}, {a}, {b}⟩" for f, a, b in trail)

    source = '''module

public import Ununfoldability.Vertex.Minima.ResidualCertificate
public import Ununfoldability.Vertex.Minima.ResidualWitness
public import Ununfoldability.Vertex.Noncrossing

@[expose] public section

/-! Generated data; geometric premise labels remain explicit. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.ResidualData

'''
    names = []
    for i, row in enumerate(refined):
        key = row["id"], row["failure_index"]
        graph = graph_by_id[row["id"]]
        rotations = vertex_rotations(graph["V"], graph["faces"])
        record = by_id[row["id"]]
        full = [0] * len(graph["faces"])
        for f, j in zip(record["dimensions"], row["original_choices"]):
            full[f] = j
        witnesses = {tuple(w["choices"]): j for j, w in enumerate(row["witnesses"])}
        outcomes = []
        for choice in product(*(range(len(o)) for o in row["options"])):
            if choice in witnesses:
                outcomes.append(witnesses[choice] + 4)
                continue
            selected = [normalize(options[j]) for options, j in zip(row["options"], choice)]
            if len(set().union(*(m[1] for m in selected))) + 4 > graph["V"]:
                outcomes.append(0)
            elif adjacent_reflex_collision(graph["faces"], selected):
                outcomes.append(1)
            elif row["id"] in NOTCH_CASES:
                outcomes.append(2)
            else:
                assert key in WEAK_DISJUNCTIONS
                outcomes.append(3)
        face_ids, inner, outer = NOTCH_CASES.get(row["id"], ([], [], []))
        notch = f"⟨{list_lit(face_ids)}, {list_lit(sorted(inner))}, {list_lit(sorted(outer))}⟩"
        alternatives = []
        for f, a, b in WEAK_DISJUNCTIONS.get(key, []):
            trail = noncrossing_trail(graph["V"], graph["faces"],
                extra_trails[(*key, f, min(a, b), max(a, b))], rotations)
            alternatives.append(f"⟨⟨{f}, {a}, {b}⟩, {trail_lit(trail)}⟩")
        name = f"residual{i:02d}"
        names.append(name)
        edges = list_lit(f"({a}, {b})" for a, b in graph["edges"])
        trails = list_lit(trail_lit(noncrossing_trail(graph["V"], graph["faces"],
            w["trail"], rotations)) for w in row["witnesses"])
        source += f'''/-- {row["id"]}, conservative residual {row["failure_index"]}. -/
def {name} : ResidualEntry := {{
  incidence := ⟨{graph["V"]}, {nat_lists(graph["faces"])}, {edges}⟩
  original := {list_lit(full)}
  trails := {trails}
  notch := {notch}
  alternatives := {list_lit(alternatives)}
  outcomes := {list_lit(outcomes)} }}

def {name}_rotations : VertexRotations := {nat_lists(rotations)}

theorem {name}_noncrossing :
    checkNoncrossingWitnesses {name}.incidence {name}_rotations
      ⟨{name}.trails ++ {name}.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem {name}_checked : checkResidualEntry {name} = true := by decide +kernel

'''
    source += f"def entries : List ResidualEntry := {list_lit(names)}\n\n"
    source += '''theorem entries_checked (e : ResidualEntry) (he : e ∈ entries) :
    checkResidualEntry e = true := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
'''
    source += "  rcases he with " + " | ".join("rfl" for _ in names) + "\n"
    source += "".join(f"  · exact {name}_checked\n" for name in names)
    source += '''
theorem entries_noncrossing (e : ResidualEntry) (he : e ∈ entries) :
    ∃ rotations, checkNoncrossingWitnesses e.incidence rotations
      ⟨e.trails ++ e.alternatives.map Alternative.trail⟩ = true := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
'''
    source += "  rcases he with " + " | ".join("rfl" for _ in names) + "\n"
    source += "".join(f"  · exact ⟨{name}_rotations, {name}_noncrossing⟩\n" for name in names)
    source += '''
theorem entries_size : entries.length = 29 := by decide +kernel

theorem refined_assignment_count :
    (entries.map fun e => (assignmentsFor (refinementTable e.incidence e.original)).length).sum
      = 140 := by decide +kernel

theorem entries_covered (e : ResidualEntry) (he : e ∈ entries)
    (a : Assignment) (ha : a ∈ assignmentsFor (refinementTable e.incidence e.original)) :
    ResidualCovered e a :=
  checkResidualEntry_sound e (entries_checked e he) a ha

theorem entries_noncrossing_covered (e : ResidualEntry) (he : e ∈ entries)
    (a : Assignment) (ha : a ∈ assignmentsFor (refinementTable e.incidence e.original)) :
    ∃ rotations, NoncrossingResidualCovered e rotations a := by
  obtain ⟨rotations, hnc⟩ := entries_noncrossing e he
  exact ⟨rotations, checkResidualEntry_noncrossing_sound e rotations
    (entries_checked e he) hnc a ha⟩

end Ununfoldability.Vertex.Minima.ResidualData
'''
    bridge = '''module

public import Ununfoldability.Vertex.Minima.Data
public import Ununfoldability.Vertex.Minima.ResidualData

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima

/-- Every residual actually returned by the conservative support replay has
a corresponding weak-hull refinement record. -/
theorem residuals_matched :
    ∀ e ∈ Data.catalogue, ∀ a ∈ e.residuals,
      ∃ r ∈ ResidualData.entries, r.incidence = e.incidence ∧ r.original = a := by
  decide +kernel

end Ununfoldability.Vertex.Minima
'''
    return {TARGET.parent / "ResidualData.lean": source,
            TARGET.parent / "Residuals.lean": bridge}


def concat(names):
    """Right-nested concatenation, so that kernel reduction reaches every
    element through a single append per enclosing part."""
    return " ++ (\n  ".join(names) + ")" * (len(names) - 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="check reproducibility without changing files")
    args = parser.parse_args()
    graphs = read("minima_graph_catalogue.json")["graphs"]
    records = sum((read(f"minima_support_{name}_results.json")
                   for name in ("initial", "e14", "remaining")), [])
    by_id = {r["id"]: r for r in records}
    assert set(by_id) == {g["id"] for g in graphs}
    TARGET.mkdir(parents=True, exist_ok=True)
    files = {}
    total = residual_count = trail_count = checked_trails = node_count = 0
    parts = []
    for start in range(0, len(graphs), BATCH):
        part = f"Part{start // BATCH:02d}"
        parts.append(part)
        source = f'''module

public import Ununfoldability.Vertex.Noncrossing

@[expose] public section

/-! Generated by scripts/vertex/minima/export_lean_certificate.py.
The data are untrusted witnesses. Every result below uses kernel reduction.
The exclusions and residuals remain explicit in `checkEntry_sound`. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.Data.{part}

'''
        names = []
        for i in range(start, min(start + BATCH, len(graphs))):
            graph = graphs[i]
            record = by_id[graph["id"]]
            assert record["faces"] == graph["faces"]
            body, count, residuals, kept, nodes = entry_source(i, graph, record)
            source += body
            names.append(f"entry{i:04d}")
            total += count
            residual_count += residuals
            trail_count += len(record["certificates"])
            checked_trails += kept
            node_count += nodes
        source += f"def entries : List Entry := {list_lit(names)}\n\n"
        source += '''theorem entries_checked (e : Entry) (he : e ∈ entries) :
    checkTreeEntry e = true := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
'''
        source += "  rcases he with " + " | ".join("rfl" for _ in names) + "\n"
        source += "".join(f"  · exact {name}_checked\n" for name in names)
        source += '''
theorem entries_noncrossing (e : Entry) (he : e ∈ entries) :
    ∃ rotations, checkNoncrossingWitnesses e.incidence rotations e.trails = true := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
'''
        source += "  rcases he with " + " | ".join("rfl" for _ in names) + "\n"
        source += "".join(f"  · exact ⟨{name}_rotations, {name}_noncrossing⟩\n" for name in names)
        source += f"\nend Ununfoldability.Vertex.Minima.Data.{part}\n"
        files[TARGET / f"{part}.lean"] = source

    top = "module\n\n" + "".join(
        f"public import Ununfoldability.Vertex.Minima.Data.{p}\n" for p in parts)
    top += '''
@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.Data

/-! Finite support replay only.  The geometric soundness of the exclusion
tests, completeness of the incidence catalogue, support-model realization,
and resolution of the printed residuals are separate mathematical claims. -/

'''
    top += "def catalogue : List Entry :=\n  " + concat(
        [f"{p}.entries" for p in parts]) + "\n\n"
    top += '''theorem catalogue_checked (e : Entry) (he : e ∈ catalogue) :
    checkTreeEntry e = true := by
  revert e
  unfold catalogue
'''
    top += "".join(f"  refine List.forall_mem_append.mpr ⟨{p}.entries_checked, ?_⟩\n" for p in parts[:-1])
    top += f"  exact {parts[-1]}.entries_checked\n"
    top += '''
theorem catalogue_noncrossing (e : Entry) (he : e ∈ catalogue) :
    ∃ rotations, checkNoncrossingWitnesses e.incidence rotations e.trails = true := by
  revert e
  unfold catalogue
'''
    top += "".join(f"  refine List.forall_mem_append.mpr ⟨{p}.entries_noncrossing, ?_⟩\n" for p in parts[:-1])
    top += f"  exact {parts[-1]}.entries_noncrossing\n"
    top += f'''
theorem catalogue_size : catalogue.length = {len(graphs)} := by decide +kernel

/-- Every conservative assignment of every listed incidence type has an
explicit support trail or an explicitly named remaining obligation. -/
theorem catalogue_covered (e : Entry) (he : e ∈ catalogue)
    (a : Assignment) (ha : a ∈ assignments e.incidence) :
    Covered e.incidence e.residuals a :=
  checkTreeEntry_sound e (catalogue_checked e he) a ha

theorem catalogue_noncrossing_covered (e : Entry) (he : e ∈ catalogue)
    (a : Assignment) (ha : a ∈ assignments e.incidence) :
    ∃ rotations, NoncrossingCovered e.incidence rotations e.residuals a := by
  obtain ⟨rotations, hnc⟩ := catalogue_noncrossing e he
  exact ⟨rotations, checkTreeEntry_noncrossing_sound e rotations
    (catalogue_checked e he) hnc a ha⟩

end Ununfoldability.Vertex.Minima.Data
'''
    files[TARGET.parent / "Data.lean"] = top
    files.update(residual_sources(graphs, by_id))
    # Only generated numeric entry/part filenames are removed. Unexpected
    # user-named files are reported by --check instead of silently discarded.
    existing = set(TARGET.glob("Part*.lean")) | set((TARGET / "Entries").glob("*.lean"))
    surplus = existing - set(files)
    if args.check:
        assert not surplus, "Surplus generated paths: " + ", ".join(map(str, sorted(surplus)))
    else:
        for path in surplus:
            if re.fullmatch(r"(?:Entry|Part)\d+\.lean", path.name):
                path.unlink()
            else:
                raise ValueError(f"Unexpected file in generated output: {path}")
    for path, source in files.items():
        if args.check:
            assert path.exists() and path.read_text() == source, str(path)
        else:
            path.write_text(source)
    print(json.dumps({"files": len(files), "graphs": len(graphs),
                      "assignments": total, "source_trails": trail_count,
                      "checked_trails": checked_trails, "decision_nodes": node_count,
                      "residuals": residual_count,
                      "lean_bytes": sum(len(s.encode()) for s in files.values()),
                      "mode": "check" if args.check else "export"}, indent=2))


if __name__ == "__main__":
    main()
