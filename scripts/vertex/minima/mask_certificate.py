"""Lean source for one support-catalogue entry in the packed format of
`MaskCertificate.lean`.

This module only writes source.  Every table, trail, box and tree below is
untrusted data that Lean checks by kernel reduction.
"""
from __future__ import annotations

import sys

from export_lean_certificate import list_lit, models_for, nat_lists, outcomes_for

sys.set_int_max_str_digits(0)

BLOCK_LIMIT = 1500

_SUPPORT: dict = {}
_CORNER: dict = {}


def positional_models(k):
    """Models of the standard cycle `0, ..., k - 1`, in `modelsFor` order."""
    return models_for(list(range(k)))


def support_bits(k, i, j):
    """Models of the standard cycle of length `k` containing positions `i`, `j`."""
    key = (k, min(i, j), max(i, j))
    if key not in _SUPPORT:
        pair = key[1:]
        _SUPPORT[key] = sum(1 << m for m, (pairs, _, _) in enumerate(positional_models(k))
                            if pair in pairs)
    return _SUPPORT[key]


def corner_bits(k, p):
    """Models of the standard cycle of length `k` forcing a corner at position `p`."""
    if (k, p) not in _CORNER:
        _CORNER[(k, p)] = sum(
            1 << m for m, (_, omitted, hull) in enumerate(positional_models(k))
            if p in omitted and (p + k - 1) % k in hull and (p + 1) % k in hull)
    return _CORNER[(k, p)]


def positional_trail(faces, trail):
    return [(f, faces[f].index(a), faces[f].index(b)) for f, a, b in trail]


def trail_box(faces, steps, width):
    box = 0
    for f, i, j in steps:
        box |= support_bits(len(faces[f]), i, j) << (f * width)
    return box


def mask_tree(graph, record, outcomes, boxes):
    """Cover all model assignments by splits of one face's model choices.

    A trail leaf needs the domain inside the trail's box; a corner leaf needs
    two faces whose remaining models all force a corner at one cubic vertex.
    """
    faces = graph["faces"]
    counts = [len(models_for(c)) for c in faces]
    dimensions = record["dimensions"]
    assert dimensions == [f for f, n in enumerate(counts) if n > 1]
    radices = [counts[f] for f in dimensions]
    degree = [0] * graph["V"]
    for a, b in graph["edges"]:
        degree[a] += 1
        degree[b] += 1
    corner_rows = []
    for v in range(graph["V"]):
        if degree[v] == 3:
            corner_rows.append([(f, c.index(v), corner_bits(len(c), c.index(v)))
                                for f, c in enumerate(faces) if v in c])
    used = set()
    nodes = 0

    def corner(domain):
        for rows in corner_rows:
            good = [(f, p) for f, p, bits in rows if domain[f] & ~bits == 0]
            if len(good) >= 2:
                return ("corner", *good[0], *good[1])
        return None

    def visit(domain, candidates):
        nonlocal nodes
        nodes += 1
        best = None
        best_volume = -1
        for c in candidates:
            if c in used and all(d & ~b == 0 for d, b in zip(domain, boxes[c])):
                return ("trail", c)
        for c in candidates:
            overlap = [d & b for d, b in zip(domain, boxes[c])]
            if overlap == domain:
                used.add(c)
                return ("trail", c)
            volume = 1
            for f in dimensions:
                volume *= overlap[f].bit_count()
            if volume > best_volume:
                best_volume = volume
                best = c
        leaf = corner(domain)
        if leaf:
            return leaf
        if all(domain[f].bit_count() == 1 for f in dimensions):
            index = 0
            for f, radix in zip(dimensions, radices):
                index = index * radix + domain[f].bit_length() - 1
            code = outcomes[index]
            if code >= 3:
                assert all(d & ~b == 0 for d, b in zip(domain, boxes[code - 3]))
                used.add(code - 3)
                return ("trail", code - 3)
            assert code != 1, graph["id"]
            return (("hull", None, "residual")[code], [d.bit_length() - 1 for d in domain])
        if best is None:
            axis = max(dimensions, key=lambda k: domain[k].bit_count())
            chosen = domain[axis] & -domain[axis]
        else:
            options = []
            for k in dimensions:
                d, b = domain[k], boxes[best][k]
                yes_mask = d & b
                no_mask = d & ~b
                if not yes_mask or not no_mask:
                    continue
                yes_count = sum(bool(boxes[c][k] & yes_mask) for c in candidates)
                no_count = sum(bool(boxes[c][k] & no_mask) for c in candidates)
                options.append((max(yes_count, no_count),
                                -min(yes_mask.bit_count(), no_mask.bit_count()), k, yes_mask))
            _, _, axis, chosen = min(options)
        yes_domain = list(domain)
        no_domain = list(domain)
        yes_domain[axis] = domain[axis] & chosen
        no_domain[axis] = domain[axis] & ~chosen
        assert yes_domain[axis] and no_domain[axis]
        yes_candidates = [c for c in candidates if boxes[c][axis] & yes_domain[axis]]
        no_candidates = [c for c in candidates if boxes[c][axis] & no_domain[axis]]
        yes = visit(yes_domain, yes_candidates)
        no = visit(no_domain, no_candidates)
        return ("split", axis, yes_domain[axis], yes, no)

    initial = [(1 << n) - 1 for n in counts]
    tree = visit(initial, list(range(len(boxes))))
    return tree, sorted(used), nodes


def tree_source(name, width, tree, renumber, initial):
    """Subtrees of at most `BLOCK_LIMIT` nodes, combined by `checkTree_split`."""
    sizes = {}

    def size(t):
        result = 1 + (size(t[3]) + size(t[4]) if t[0] == "split" else 0)
        sizes[id(t)] = result
        return result

    size(tree)

    def lean(t):
        if t[0] == "trail":
            return f"(.trail {renumber[t[1]]})"
        if t[0] == "split":
            return f"(.split {t[1]} {t[2] << (t[1] * width)} {lean(t[3])} {lean(t[4])})"
        if t[0] == "corner":
            return f"(.corner {t[1]} {t[2]} {t[3]} {t[4]})"
        return f"(.{t[0]} {list_lit(t[1])})"

    def pack(domain):
        return sum(d << (f * width) for f, d in enumerate(domain))

    definitions = []
    proofs = []
    serial = 0

    def build(t, domain):
        nonlocal serial
        if sizes[id(t)] <= BLOCK_LIMIT:
            tree_name = f"{name}_tree{serial:03d}"
            serial += 1
            definitions.append(f"def {tree_name} : MaskTree := {lean(t)}\n")
            proofs.append(
                f"theorem {tree_name}_checked :\n"
                f"    checkTree {name} {pack(domain)} {tree_name} = true := by decide +kernel\n")
            return tree_name
        _, f, chosen, yes, no = t
        yes_domain = list(domain)
        no_domain = list(domain)
        yes_domain[f] = domain[f] & chosen
        no_domain[f] = domain[f] & ~chosen
        yes_name = build(yes, yes_domain)
        no_name = build(no, no_domain)
        tree_name = f"{name}_tree{serial:03d}"
        serial += 1
        definitions.append(f"def {tree_name} : MaskTree :=\n"
                           f"  .split {f} {chosen << (f * width)} {yes_name} {no_name}\n")
        proofs.append(
            f"theorem {tree_name}_checked :\n"
            f"    checkTree {name} {pack(domain)} {tree_name} = true :=\n"
            f"  checkTree_split {pack(yes_domain)} {pack(no_domain)} (by decide +kernel)\n"
            f"    {yes_name}_checked {no_name}_checked\n")
        return tree_name

    root = build(tree, initial)
    return "\n".join(definitions), "\n".join(proofs), root


def entry_source(i, graph, record):
    """Lean source of entry `i`, with its counts for the export summary."""
    from noncrossing_trails import vertex_rotations, noncrossing_trail
    faces = graph["faces"]
    outcomes, residuals = outcomes_for(graph, record)
    counts = [len(models_for(c)) for c in faces]
    width = max(counts)
    boxes = []
    for certificate in record["certificates"]:
        box = trail_box(faces, positional_trail(faces, certificate["trail"]), width)
        boxes.append([(box >> (f * width)) & ((1 << width) - 1) for f in range(len(faces))])
    tree, used, nodes = mask_tree(graph, record, outcomes, boxes)
    renumber = {old: new for new, old in enumerate(used)}
    rotations = vertex_rotations(graph["V"], faces)
    trails = [positional_trail(faces, noncrossing_trail(
        graph["V"], faces, record["certificates"][j]["trail"], rotations)) for j in used]
    bw = len(faces) * width
    packed = sum(trail_box(faces, steps, width) << (j * bw) for j, steps in enumerate(trails))
    lengths = sum(len(c) << (f * 4) for f, c in enumerate(faces))
    labels = sum(v << ((f * 8 + k) * 4) for f, c in enumerate(faces) for k, v in enumerate(c))
    positions = sum(p << ((v * 16 + f) * 4)
                    for v, row in enumerate(rotations) for p, f in enumerate(row))
    name = f"entry{i:04d}"
    definitions, proofs, root = tree_source(name, width, tree, renumber,
                                            [(1 << n) - 1 for n in counts])
    edges = list_lit(f"({a}, {b})" for a, b in graph["edges"])
    trail_lits = ",\n    ".join(
        list_lit(f"⟨{f}, {a}, {b}⟩" for f, a, b in steps) for steps in trails)
    source = (
        f"/-- {graph['id']}: {len(outcomes)} model assignments. -/\n"
        f"def {name} : Entry := {{\n"
        f"  incidence := ⟨{graph['V']}, {nat_lists(faces)}, {edges}⟩\n"
        f"  residuals := {nat_lists(residuals)}\n"
        f"  rotations := {nat_lists(rotations)}\n"
        f"  layout := ⟨{len(faces)}, {width}, {len(trails)}, {lengths}, {labels}, {positions}⟩\n"
        f"  boxes := {packed}\n"
        f"  trails := [\n    {trail_lits}] }}\n\n"
        f"theorem {name}_layout : checkLayout {name} = true := by decide +kernel\n\n"
        f"theorem {name}_trails : checkTrails {name} = true := by decide +kernel\n\n"
        + definitions + "\n" + proofs +
        f"\ntheorem {name}_covered : {name}.Covered :=\n"
        f"  Entry.covered_of_checks {name} {name}_layout {name}_trails\n"
        f"    (checkTree_initial (by decide +kernel) {root}_checked)\n\n")
    return source, len(outcomes), len(residuals), len(used), nodes
