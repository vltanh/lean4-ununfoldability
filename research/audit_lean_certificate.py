"""Independent, non-Lean static/data audit. Reads repository files only."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product, combinations
import re,json,sys
ROOT=Path(__file__).resolve().parents[1]
D=json.loads((ROOT/'research/family_certificate.json').read_text())
TOK=re.compile(r'!\[|⟨|⟩|\[|\]|\(|\)|,|/|-|\d+')
class Parser:
 def __init__(self,s):
  self.t=TOK.findall(s);self.k=0
  assert not TOK.sub('',s).strip(),TOK.sub('',s)
 def peek(self):return self.t[self.k] if self.k<len(self.t) else None
 def pop(self,w=None):
  z=self.t[self.k];self.k+=1
  assert w is None or z==w,(z,w)
  return z
 def atom(self):
  z=self.peek()
  if z=='-':self.pop();return -self.atom()
  if z in ('⟨','![','['):
   self.pop();end='⟩' if z=='⟨' else ']';a=[]
   if self.peek()!=end:
    while True:
     a.append(self.expr())
     if self.peek()!=',':break
     self.pop(',')
   self.pop(end);return a
  if z=='(':
   self.pop();a=self.expr()
   if self.peek()==',':
    out=[a]
    while self.peek()==',':self.pop();out.append(self.expr())
    a=out
   self.pop(')');return a
  return Q(int(self.pop()))
 def expr(self):
  a=self.atom()
  while self.peek()=='/':self.pop();a/=self.atom()
  return a
 def all(self):
  a=self.expr();assert self.k==len(self.t),(self.k,self.t[self.k:]);return a

parts=sorted((ROOT/'Ununfoldability/Edge/Data').glob('Part*.lean'))
assert len(parts)==19
cells=[];proofs=0
for partno,p in enumerate(parts):
 s=p.read_text();assert p.name==f'Part{partno:02}.lean'
 blocks=re.findall(r'def cell(\d{3}) : ParameterCell :=\s*(.*?)\n\ntheorem cell\1_checked : CellChecked cell\1 := by\n  decide',s,re.S)
 assert len(blocks)==(32 if partno<18 else 2),(p,len(blocks))
 names=[]
 for n,body in blocks:
  assert int(n)==len(cells),(n,len(cells))
  parsed=Parser(body).all();assert len(parsed)==2
  (bounds,roots),witnesses=parsed
  assert len(bounds)==2 and len(roots)==4 and len(witnesses)==45
  out={'range':bounds,'roots':roots,'witnesses':[]}
  for i,j,pt in witnesses:
   assert i.denominator==j.denominator==1 and 0<=i<6 and 0<=j<6
   assert [0,0,1,2,3,4][int(i)] != [0,0,1,2,3,4][int(j)]
   assert len(pt)==2
   out['witnesses'].append({'triangles':[int(i),int(j)],'point':pt})
  src=D['cells'][int(n)]
  assert out['range']==list(map(Q,src['range']))
  assert out['roots']==[list(map(Q,b)) for b in src['roots']]
  for a,b in zip(out['witnesses'],src['witnesses']):
   assert a['triangles']==b['triangles']
   assert a['point']==list(map(Q,b['point']))
  cells.append(out);names.append('cell'+n);proofs+=1
 m=re.search(r'def part\d+ : List ParameterCell :=\s*\[([^]]+)\]',s)
 assert [x.strip() for x in m.group(1).split(',')]==names
 m=re.search(r'theorem part\d+_checked :.*? :=\s*(.*?)\n\nend',s,re.S)
 assert re.findall(r'checked_cons (cell\d+)_checked',m.group(1))==names
 assert m.group(1).count('checked_nil')==1
assert len(cells)==578==len(D['cells'])
agg=(ROOT/'Ununfoldability/Edge/CertificateData.lean').read_text()
assert re.findall(r'public import Ununfoldability.Edge.Data.Part(\d+)',agg)==[f'{i:02}' for i in range(19)]
agglist=re.search(r'def allCells : List ParameterCell :=\s*(.*?)\n\n',agg,re.S).group(1)
assert re.findall(r'part(\d+)',agglist)==[f'{i:02}' for i in range(19)]
assert cells[0]['range'][0]==0 and cells[-1]['range'][1]==1
for i,c in enumerate(cells):
 lo,hi=c['range'];assert lo<hi
 if i:assert lo==cells[i-1]['range'][1]

s=(ROOT/'Ununfoldability/Edge/Combinatorics.lean').read_text()
table=re.search(r'def treeTable : Fin 45 → Parents :=\s*(.*?)\n\ntheorem treeTable_valid',s,re.S).group(1)
parents=Parser(table).all();parents=[tuple(map(int,p)) for p in parents]
assert parents==list(map(tuple,D['parents']))
assert len(parents)==len(set(parents))==45
V=[(0,0,0),(35,0,0),(29,1,0),(100,7,0),(37,1,3)]
FACES=[(0,1,2,3),(1,0,4),(2,1,4),(3,2,4),(0,3,4)]
E=[(i,j) for i,j in combinations(range(5),2) if len(set(FACES[i])&set(FACES[j]))==2]
A=set(E)|{(j,i) for i,j in E}
def valid(p):
 if any((p[f-1],f) not in A for f in range(1,5)):return False
 for f in range(5):
  for _ in range(4):f=0 if f==0 else p[f-1]
  if f!=0:return False
 return True
assert set(parents)=={p for p in product(range(5),repeat=4) if valid(p)}
s=(ROOT/'Ununfoldability/Edge/Definitions.lean').read_text()
hbody=re.search(r'def hinge .*? :=\s*(.*?)\ndef lenCoeff',s,re.S).group(1)
ht={tuple(map(int,(a,b))):tuple(map(int,(x,y,z))) for a,b,x,y,z in re.findall(r'\| (\d), (\d) => \((\d), (\d), (\d)\)',hbody)}
assert len(ht)==12
H={}
for p,f in A:
 if f==0:continue
 common=set(FACES[p])&set(FACES[f])
 a,b=next((v,FACES[p][(i+1)%len(FACES[p])]) for i,v in enumerate(FACES[p]) if {v,FACES[p][(i+1)%len(FACES[p])]}==common)
 c=next(v for v in FACES[f] if v not in common)
 assert ht[p,f]==(a,b,c)
 H[p,f]=(a,b,c)

def coeff(a,b):
 v=[V[b][i]-V[a][i] for i in range(3)]
 return v[0]*v[0],v[1]*v[1]+v[2]*v[2]
def gram(a,b,c):
 u=[V[b][i]-V[a][i] for i in range(3)];v=[V[c][i]-V[a][i] for i in range(3)]
 w=[u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0]]
 return w[1]*w[1]+w[2]*w[2],w[0]*w[0]
for c in cells:
 lo,hi=c['range']
 for (p,f),(a,b,z) in H.items():
  A0,B0=coeff(a,b);assert A0+B0*lo>0
  U,W=gram(a,b,z);l,h=c['roots'][f-1]
  assert 0<=l and 0<=h and l*l<=U+W*lo and U+W*hi<=h*h
print('SERIALIZATION_PASS',len(parts),'modules',len(cells),'cells',sum(len(c['witnesses']) for c in cells),'witnesses',proofs,'decide proofs',flush=True)
print('FINITE_TABLE_PASS',len(parents),'of 625 parent functions; JSON/Lean order identical',flush=True)
print('COEFFICIENT_CHECKS_PASS',12*len(cells),'oriented hinge/cell cases; cover [0,1] contiguous',flush=True)

if '--replay' not in sys.argv:raise SystemExit
# Replay from the Lean-parsed data, with independently coded interval primitives.
S=1<<24
def one(q):return (Q(q),Q(q))
def plus(a,b):return a[0]+b[0],a[1]+b[1]
def minus(a,b):return a[0]-b[1],a[1]-b[0]
def times(a,b):
 v=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return min(v),max(v)
def over(a,b):
 assert b[0]>0
 return times(a,(1/b[1],1/b[0]))
def rounded(a):
 return Q((a[0]*S).__floor__(),S),Q((a[1]*S).__ceil__(),S)
def determinant(a,b,c):
 return minus(times(minus(b[0],a[0]),minus(c[1],a[1])),times(minus(b[1],a[1]),minus(c[0],a[0])))
BASE={v:(one(V[v][0]),one(V[v][1])) for v in range(4)};BASE[4]=(one(0),one(0))
TRIS=[(0,1,2),(0,2,3),*FACES[1:]];OWN=[0,0,1,2,3,4]
minimum=None
for ci,cell in enumerate(cells):
 R=cell['range'];cache={(0,):BASE}
 def length(a,b):
  aa,bb=coeff(a,b);return plus(one(aa),times(one(bb),R))
 def make(path):
  if path in cache:return cache[path]
  p,f=path[-2:];old=make(path[:-1]);a,b,z=H[p,f]
  lab=length(a,b);alpha=over(minus(plus(lab,length(a,z)),length(b,z)),times(one(2),lab))
  sigma=over(cell['roots'][f-1],lab)
  dx,dy=minus(old[b][0],old[a][0]),minus(old[b][1],old[a][1])
  X=rounded(plus(plus(old[a][0],times(alpha,dx)),times(times(R,sigma),dy)))
  Y=rounded(minus(plus(old[a][1],times(alpha,dy)),times(sigma,dx)))
  out={v:(one(0),one(0)) for v in range(5)};out[a]=old[a];out[b]=old[b];out[z]=(X,Y)
  cache[path]=out;return out
 for ti,(par,w) in enumerate(zip(parents,cell['witnesses'])):
  maps={0:BASE}
  for f in range(1,5):
   path=[f]
   while path[-1]!=0:path.append(par[path[-1]-1])
   maps[f]=make(tuple(reversed(path)))
  pt=tuple(one(x) for x in w['point'])
  for tri in w['triangles']:
   v=TRIS[tri];mp=maps[OWN[tri]]
   for k in range(3):
    bound=determinant(mp[v[k]],mp[v[(k+1)%3]],pt)[0]
    assert bound>0,(ci,ti,tri,k,bound)
    minimum=bound if minimum is None else min(minimum,bound)
 if ci%100==0:print('REPLAY',ci,'of',len(cells),flush=True)
print('FULL_LEAN_DATA_REPLAY_PASS',len(cells)*45,'rows',len(cells)*45*6,'strict inequalities',flush=True)
print('MINIMUM_LOWER_BOUND',float(minimum),'EXACT',str(minimum),flush=True)
