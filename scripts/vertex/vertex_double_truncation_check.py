"""Independent replay of the printed twice-truncated-tetrahedron certificate.

Standard-library only. This reads the Markdown model, path, and decision
tables; it does not call a solver or search for missing paths. The geometric
support lemmas and impossible-hull argument remain pen-and-paper arguments.
"""
from itertools import combinations, product
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
TEXT = (ROOT / "docs/proof/vertex/double-truncation.md").read_text()
FACES = {
    "P": tuple("abexc"), "Q": tuple("abfyd"),
    "R": tuple("cxyd"), "S": tuple("exyf"),
    "T": tuple("acd"), "U": tuple("bef"),
}


def fields(line):
    return [cell.strip() for cell in line.split("|")[1:-1]]


def tex_word(cell):
    return re.search(r"\\\(([a-z]+)\\\)", cell).group(1)


def index_set(cell):
    return set(map(int, re.search(r"\\\{([0-9,]+)\\\}", cell).group(1).split(",")))


def model(vertices, triangular):
    pairs = (
        {frozenset(pair) for pair in combinations(vertices, 2)}
        if triangular else
        {frozenset((vertices[0], vertices[2])),
         frozenset((vertices[1], vertices[3]))}
    )
    return set(vertices), pairs


# Read, then independently validate, the printed fifteen pentagon models.
printed = {"P": {}, "Q": {}}
for line in TEXT.splitlines():
    match = re.match(
        r"^\| ([0-9]+) \| \\\(([a-z,]+)\\\) \| \\\(([a-z,]+)\\\) \|$", line
    )
    if match:
        number = int(match.group(1))
        for face, group in (("P", 2), ("Q", 3)):
            printed[face][number] = tuple(match.group(group).split(","))

MODELS = {}
for face in "PQ":
    cycle = FACES[face]
    expected = list(combinations(cycle, 3))
    expected += [tuple(v for i, v in enumerate(cycle) if i != omit)
                 for omit in range(5)]
    assert printed[face] == dict(enumerate(expected)), ("pentagon table", face)
    MODELS[face] = [model(printed[face][i], i < 10) for i in range(15)]

for face in "RS":
    cycle = FACES[face]
    MODELS[face] = [model(cycle, False)]
    MODELS[face] += [
        model(tuple(v for i, v in enumerate(cycle) if i != omit), True)
        for omit in range(4)
    ]
for face in "TU":
    MODELS[face] = [model(FACES[face], True)]


def admitted(face, used):
    return {
        index for index, (endpoints, pairs) in enumerate(MODELS[face])
        if (used[0] in endpoints if len(used) == 1 else frozenset(used) in pairs)
    }


# Read and verify every advertised pentagon-model set.
sets = {}
for line in TEXT.splitlines():
    if re.match(r"^\| \\\([A-N]\\\) \|", line):
        row = fields(line)
        name = re.search(r"[A-N]", row[0]).group()
        required_p, required_q = tex_word(row[1]), tex_word(row[2])
        allowed = index_set(row[3])
        assert allowed == admitted("P", required_p) == admitted("Q", required_q), name
        sets[name] = allowed
assert len(sets) == 14

# Read the 32 actual paths and recompute all four allowed-model columns.
paths = {}
for line in TEXT.splitlines():
    if re.match(r"^\| [0-9]+ \| \\\([PQRSTU]-", line):
        row = fields(line)
        number = int(row[0])
        sequence = row[1][2:-2].split("-")
        faces, hinges = sequence[::2], sequence[1::2]
        assert sorted(faces) == list("PQRSTU")
        assert len(hinges) == len(set(hinges)) == 5
        for i, vertex in enumerate(hinges):
            assert vertex in FACES[faces[i]] and vertex in FACES[faces[i + 1]]
        computed = {}
        for i, face in enumerate(faces):
            used = [hinges[j] for j in (i - 1, i) if 0 <= j < 5]
            computed[face] = admitted(face, used)
            assert computed[face], (number, face)
        stated = {
            "P": sets[row[2][2:-2]], "Q": sets[row[3][2:-2]],
            "R": index_set(row[4]), "S": index_set(row[5]),
        }
        assert all(stated[f] == computed[f] for f in "PQRS"), number
        paths[number] = computed
assert set(paths) == set(range(1, 33))

# Validate the two actual vertex symmetries and their action on support models.
face_by_set = {frozenset(vs): f for f, vs in FACES.items()}
for exchanges in (("cd", "ef", "xy"), ("ab", "ce", "df")):
    permutation = {v: v for vs in FACES.values() for v in vs}
    for a, b in exchanges:
        permutation[a], permutation[b] = b, a
    for face, cycle in FACES.items():
        target = face_by_set[frozenset(permutation[v] for v in cycle)]
        for endpoints, pairs in MODELS[face]:
            transformed = (
                {permutation[v] for v in endpoints},
                {frozenset(permutation[v] for v in pair) for pair in pairs},
            )
            assert transformed in MODELS[target], (exchanges, face)

rho = [0, 4, 3, 2, 1]
representatives = []
for r, s in product(range(5), repeat=2):
    orbit = {(r, s), (s, r), (rho[r], rho[s]), (rho[s], rho[r])}
    if (r, s) == min(orbit):
        representatives.append((r, s))
assert representatives == [
    (0, 0), (0, 1), (0, 2), (1, 1), (1, 2),
    (1, 3), (1, 4), (2, 2), (2, 3),
]

# Read the 135 decision cells and verify their advertised set unions.
decision_text = TEXT[TEXT.index("## 5. Decision table"):TEXT.index("## 6.")]
columns = []
cell_count = 0
exceptions = []
for line in decision_text.splitlines():
    if line.startswith(r"| \(p\)"):
        columns = [tuple(map(int, entry))
                   for entry in re.findall(r"=\(([0-4]),([0-4])\)", line)]
    elif re.match(r"^\| [0-9]+ \|", line):
        row = fields(line)
        p = int(row[0])
        assert len(columns) == 3 and len(row) == 4
        for cell, (r, s) in zip(row[1:], columns):
            numbers = list(map(int, re.findall(r"\d+", cell)))
            union = set()
            for number in numbers:
                allowed = paths[number]
                assert p in allowed["P"] and r in allowed["R"] and s in allowed["S"]
                union |= allowed["Q"]
            missing = set(range(15)) - union
            if missing:
                exceptions.append((p, r, s, missing))
            cell_count += 1
assert cell_count == 135
assert exceptions == [(6, 2, 3, {5})]

# The exceptional model's six certified non-hull vertices are distinct.
non_hull = set(FACES["P"]) - MODELS["P"][6][0]
non_hull |= set(FACES["Q"]) - MODELS["Q"][5][0]
non_hull |= set(FACES["R"]) - MODELS["R"][2][0]
non_hull |= set(FACES["S"]) - MODELS["S"][3][0]
assert non_hull == set("abc fxy".replace(" ", ""))
assert set().union(*map(set, FACES.values())) - non_hull == {"d", "e"}

print("DOUBLE_TRUNCATION_TABLE_PASS: 15 models, 14 sets, 32 paths, 135 cells")
print("SYMMETRY_PASS: nine quadrilateral-model orbits cover all 25 pairs")
print("SOLE_EXCEPTION: (p,q,r,s)=(6,5,2,3), leaving only d,e as possible hull vertices")
