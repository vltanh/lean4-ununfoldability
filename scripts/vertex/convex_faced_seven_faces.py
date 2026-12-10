"""Independent standard-library replay of the printed support tables.

No import from the path search, renderer, optimizer, or repository.
"""
import json
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
records = json.loads((ROOT / "data/vertex/convex_faced_seven_face_tables.json").read_text())
printed = (ROOT / "docs/proof/vertex/convex-faced-seven-face-tables.md").read_text()
total_rows = total_cases = 0

for record in records:
    faces = record["faces"]
    support = []
    for face in faces:
        assert len(face) == len(set(face))
        if len(face) == 3:
            support.append([{frozenset(p) for p in combinations(face, 2)}])
        else:
            support.append([
                {frozenset((face[a], face[c])),
                 frozenset((face[b], face[d]))}
                for a, b, c, d in combinations(range(len(face)), 4)
            ])
    variable_faces = [i for i, m in enumerate(support) if len(m) > 1]
    domains = [len(support[i]) for i in variable_faces]
    extra = record["extra"]
    if extra is not None:
        q, alternatives = extra
        assert len(faces[q]) == 4 and len(alternatives) == 2
        edges = [frozenset((faces[q][i], faces[q][(i+1) % 4]))
                 for i in range(4)]
        assert all(frozenset(e) in edges for e in alternatives)
        assert not set(alternatives[0]) & set(alternatives[1])
        domains.append(2)
    assert record["variables"] == variable_faces
    assert record["domains"] == domains
    assignments = list(product(*(range(n) for n in domains)))
    assert record["model_count"] == len(assignments)
    covered = set()

    for row_number, row in enumerate(record["rows"], 1):
        order, hinges, conditions = row["order"], row["hinges"], row["sets"]
        assert sorted(order) == list(range(len(faces)))
        assert len(hinges) == len(faces) - 1
        assert len(set(hinges)) == len(hinges)
        assert len(conditions) == len(domains)
        for values, size in zip(conditions, domains):
            assert values and len(values) == len(set(values))
            assert all(0 <= x < size for x in values)
        for j, hinge in enumerate(hinges):
            assert hinge in faces[order[j]] and hinge in faces[order[j+1]]
        for assignment in product(*conditions):
            chosen = {f: assignment[j] for j, f in enumerate(variable_faces)}
            for j in range(1, len(order)-1):
                face = order[j]
                connection = frozenset((hinges[j-1], hinges[j]))
                available = support[face][chosen.get(face, 0)]
                valid = connection in available
                if extra is not None and face == extra[0]:
                    valid |= connection == frozenset(extra[1][assignment[-1]])
                assert valid, (record["name"], row_number, assignment, face)
            covered.add(assignment)
        # Match the printed witness itself, independently of its formatting.
        row_id = f"{record['name']}.{row_number}"
        lines = [line for line in printed.splitlines()
                 if line.startswith(f"| {row_id} |")]
        assert len(lines) == 1
        cells = [cell.strip() for cell in lines[0].strip("|").split("|")]
        assert list(map(int, cells[-2].split(","))) == order
        assert list(map(int, cells[-1].split(","))) == hinges
        # Also compare every printed condition with the structured record.
        # Omitted model columns are unrestricted terminal faces.
        columns = {
            "G3": [4], "G4": [0, 1, 2, 5],
            "G5": [1, 4, "extra"], "C6": ["extra"],
        }.get(record["name"], [])
        printed_conditions = [set(range(size)) for size in domains]
        for column, cell in zip(columns, cells[1:-2]):
            j = len(domains)-1 if column == "extra" else variable_faces.index(column)
            if column == "extra":
                parsed = {0, 1} if cell == "A/B" else {0} if cell == "A" else {1}
            elif cell == "all":
                parsed = set(range(domains[j]))
            else:
                parsed = set(map(int, cell.strip("{}").split(",")))
            printed_conditions[j] = parsed
        assert printed_conditions == list(map(set, conditions)), row_id
        total_rows += 1
    assert covered == set(assignments), record["name"]
    total_cases += len(assignments)
    print(f"{record['name']}: {len(record['rows'])} rows, "
          f"{len(assignments)} assignments, full support and coverage checks passed")

print(f"TOTAL: {total_rows} printed paths; {total_cases} assignments")
