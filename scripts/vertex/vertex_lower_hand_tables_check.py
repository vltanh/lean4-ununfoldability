"""Optional exact audit of the printed paths and cube orbit certificate.

Standard-library only. Counts and representatives are read from the proof
note and checked against all assignments and signed coordinate symmetries.
The geometric lemmas remain pen-and-paper arguments, not script premises.
"""
from collections import Counter
from itertools import product,combinations,permutations
from pathlib import Path
import re
ROOT=Path(__file__).resolve().parents[2]
text=(ROOT/'docs/proof/vertex/strengthen-lower.md').read_text()
wedge=text.split('## 1.')[1].split('## 2.')[0]
faces={'Q_1':('A','B','F','D'),'Q_2':('A','C','G','E'),'Q_3':('B','C','G','F'),'Q_4':('D','E','G','F'),'X':('A','E','D'),'Y':('A','C','B')}
def validate_path(path,allowed,facecycles):
 terms=path.split('-');fs=terms[::2];vs=terms[1::2]
 assert set(fs)==set(facecycles) and len(fs)==len(facecycles)
 assert len(vs)==len(set(vs))
 for i,f in enumerate(fs):
  req={vs[0]}if i==0 else {vs[-1]}if i==len(fs)-1 else{vs[i-1],vs[i]}
  assert any(req<=set(pair)for pair in allowed[f]),(path,f,req,allowed[f])
  assert req<=set(facecycles[f])
def basic(bits):
 out={}
 for f,c in faces.items():
  if len(c)==3:out[f]=list(combinations(c,2))
  else:d=int(bits[int(f[-1])-1]);out[f]=[(c[d],c[d+2])]
 return out
for bits,path in re.findall(r'^\| ([01]{4}) \| [^\n]*? \| \\\(([^|]+)\\\) \|$',wedge,re.M):
 validate_path(path,basic(bits),faces)
rows=re.findall(r'^\| ([01]) \| (.*?) \| \\\(([^|]+)\\\) \|$',wedge,re.M)
assert len(rows)==6
for a in (0,1):
 for r2,r3,r4 in product('CE','CF','EF'):
  idx=(0 if r3=='C' else 1 if r4=='E' else 2 if r2=='C'else 3)if a==0 else(4 if r2=='E'else 5)
  assert int(rows[idx][0])==a
  allowed=basic(str(a)+'000')
  for f,r in [('Q_2',r2),('Q_3',r3),('Q_4',r4)]:allowed[f]=list(combinations([v for v in faces[f]if v!=r],2))
  validate_path(rows[idx][2],allowed,faces)
print('PASS: all five ordinary rows and six exceptional wedge path schemes')
# Verify every printed pentagon path directly for its stated exceptional corners.
pent=text.split('## 2.')[1].split('## 3.')[0]
fs={'Q':('O','H','A','E'),'R':('O','D','B','H'),'T':('O','E','D'),'U':('A','H','C'),'W':('B','C','H')}
endpoint_rows=re.findall(r'^\| \\\(([ABCD])\\\) \| \\\(([^|]+)\\\) \|$',pent,re.M)
assert len(endpoint_rows)==6
for j,(start,path) in enumerate(endpoint_rows):
 bad={'Q':'E','R':'D'}if j<3 else{'Q':'A','R':'B'}
 terms=path.split('-');assert terms[0]==start
 allowed={f:list(combinations([v for v in c if v!=bad.get(f)],2))for f,c in fs.items()}
 seq=terms[1::2];hinges=terms[::2]
 assert set(seq)==set(fs)and len(seq)==5 and len(set(hinges))==5
 for i,f in enumerate(seq):
  req={hinges[i]}if i==4 else{hinges[i],hinges[i+1]}
  assert any(req<=set(pair)for pair in allowed[f]),(path,f,req)
print('PASS: all six exceptional pentagon endpoint paths')
# Read the six displayed cube cycles; all subsequent actions use these labels.
cube=text.split('\n## 3.',1)[1].split('\n## ',1)[0]
face_rows=re.findall(r'F_([0-5])=\(([0-7](?:,[0-7]){3})\)',cube)
assert len(face_rows)==6 and {int(f)for f,_ in face_rows}==set(range(6))
cubefaces=[tuple(map(int,dict(face_rows)[str(f)].split(',')))for f in range(6)]
# All 79 cube rows: direct path and corner restrictions, no path search.
rows=re.findall(r'^\| ([0-4]{6}) \| ([0-5]{6}) \| ([0-7]{5}) \|$',text,re.M)
assert len(rows)==79
for word,order,hinges in rows:
 ts=list(map(int,word));order=list(map(int,order));hinges=list(map(int,hinges))
 assert len(set(order))==6 and len(set(hinges))==5
 for i,f in enumerate(order):
  req={hinges[0]}if i==0 else{hinges[-1]}if i==5 else{hinges[i-1],hinges[i]}
  assert req<=set(cubefaces[f])
  if ts[f]:assert cubefaces[f][ts[f]-1]not in req
  elif len(req)==2:
   ids=[cubefaces[f].index(v)for v in req];assert(ids[0]-ids[1])%4==2
print('PASS: all 79 printed cube paths')


def cycle_key(cycles):
    """Descending cycle length, with negative signs first at equal length."""
    return tuple(sorted(cycles, key=lambda c: (-abs(c), c)))


def signed_cycle_type(permutation, flips):
    unseen = set(range(3))
    cycles = []
    while unseen:
        coordinate = min(unseen)
        length, parity = 0, 0
        while coordinate in unseen:
            unseen.remove(coordinate)
            length += 1
            parity ^= (flips >> coordinate) & 1
            coordinate = permutation[coordinate]
        cycles.append(-length if parity else length)
    return cycle_key(cycles)


# Exhaust all size-one through size-four face/vertex incidence matchings.
assignments = []
for word in product(range(5), repeat=6):
    vertices = [cubefaces[f][corner - 1]
                for f, corner in enumerate(word) if corner]
    if 1 <= len(vertices) <= 4 and len(vertices) == len(set(vertices)):
        assignments.append(word)
assert len(assignments) == 3000

# Generate the full group independently from binary coordinate operations.
# new_bit[i] = old_bit[permutation[i]] XOR flip[i].
face_by_vertices = {frozenset(cycle): f for f, cycle in enumerate(cubefaces)}
symmetries = []
vertex_maps = set()
for permutation in permutations(range(3)):
    for flips in range(8):
        vertex_map = tuple(
            sum((((v >> permutation[i]) ^ (flips >> i)) & 1) << i
                for i in range(3))
            for v in range(8)
        )
        vertex_maps.add(vertex_map)
        action = []
        for cycle in cubefaces:
            image_face = face_by_vertices[frozenset(vertex_map[v] for v in cycle)]
            image_corners = (0,) + tuple(
                cubefaces[image_face].index(vertex_map[v]) + 1 for v in cycle
            )
            action.append((image_face, image_corners))
        assert {f for f, _ in action} == set(range(6))
        symmetries.append((signed_cycle_type(permutation, flips), action))
assert len(symmetries) == len(vertex_maps) == 48

# Read every numeric column of the actual printed Burnside table.
burnside_rows = re.findall(
    r'^\| \\\(([+-][1-3](?:,[+-][1-3])*)\\\)'
    r' \| (\d+) \| (\d+) \| (\d+) \| (\d+) \| (\d+) \|$',
    cube, re.M,
)
printed_burnside = {}
for label, multiplicity, *fixed in burnside_rows:
    key = cycle_key(map(int, label.split(',')))
    assert key not in printed_burnside, ('duplicate Burnside row', label)
    printed_burnside[key] = int(multiplicity), tuple(map(int, fixed))
assert len(printed_burnside) == 10
class_sizes = Counter(kind for kind, _ in symmetries)
assert set(class_sizes) == set(printed_burnside)
for kind, count in class_sizes.items():
    assert count == printed_burnside[kind][0], ('class size', kind)

# Directly count fixed assignments for EACH symmetry, while finding the
# least word of each orbit. This is independent of the flag-orbit recipe.
fixed_counts = [[0] * 4 for _ in symmetries]
canonical_words = set()
for word in assignments:
    size = sum(corner != 0 for corner in word)
    least = word
    for index, (_, action) in enumerate(symmetries):
        image = [0] * 6
        for f, (image_face, image_corners) in enumerate(action):
            image[image_face] = image_corners[word[f]]
        image = tuple(image)
        if image == word:
            fixed_counts[index][size - 1] += 1
        least = min(least, image)
    canonical_words.add(least)
for (kind, _), fixed in zip(symmetries, fixed_counts):
    assert tuple(fixed) == printed_burnside[kind][1], ('fixed counts', kind, fixed)

printed_words = [tuple(map(int, word)) for word, _, _ in rows]
assert len(printed_words) == len(set(printed_words)) == 79
assert canonical_words == set(printed_words), (
    'canonical representatives',
    canonical_words - set(printed_words), set(printed_words) - canonical_words,
)
orbit_counts = Counter(sum(corner != 0 for corner in word)
                       for word in canonical_words)
weighted_sums = [sum(count * fixed[k]
                     for count, fixed in printed_burnside.values())
                 for k in range(4)]
assert all(total % 48 == 0 for total in weighted_sums)
printed_totals = re.search(
    r'The weighted column sums, divided by 48, are \\\(([0-9,]+)\\\)', cube
)
assert printed_totals is not None
assert (tuple(total // 48 for total in weighted_sums)
        == tuple(orbit_counts[k] for k in range(1, 5))
        == tuple(map(int, printed_totals.group(1).split(','))))
print('PASS: 3,000 cube assignments, 48 symmetries, 79 canonical rows; '
      'all printed Burnside counts agree')
