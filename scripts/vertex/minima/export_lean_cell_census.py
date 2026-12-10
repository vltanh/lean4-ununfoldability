#!/usr/bin/env python3
"""Replay and export exact face-preserving deletion witnesses; never run Lean."""
import gzip,json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[3]
DATA=ROOT/'data/vertex/minima'
DEST=ROOT/'Ununfoldability/Vertex/Minima/CellCensusData'
BATCH=32
ATTACHMENT_CHECK_BATCH=8
MOVE_CHECK_BATCH=4

def ls(xs):return '['+', '.join(map(str,xs))+']'
def fs(xs):
 xs=list(xs)
 return '{'+', '.join(map(str,xs))+'}' if xs else '∅'
def pair(e):return fs(e)
def face(c):return frozenset(tuple(sorted((a,c[(i+1)%len(c)]))) for i,a in enumerate(c))
def code(r):return set(range(r['V'])),set(map(tuple,r['edges'])),set(map(face,r['faces']))
def renamed(C,p):
 V,E,F=C;edge=lambda e:tuple(sorted(p[v] for v in e))
 return {p[v] for v in V},{edge(e) for e in E},{frozenset(edge(e) for e in f) for f in F}
def delete(C,e):
 V,E,F=C;incident={f for f in F if e in f}
 return V,E-{e},(F-incident)|{frozenset(set().union(*incident)-{e})}
def validate(data):
 records=data['records']
 for r in records:
  C=code(r);V,E,F=C
  assert sorted(tuple(m[:2]) for m in r['moves'])==sorted(E)
  for row in r['moves']:
   e=tuple(row[:2]);D=delete(C,e)
   if row[2]==0:
    j,p=row[3:];assert sorted(p)==list(range(r['V']))
    assert renamed(D,p)==code(records[j])
   else:
    a,b,left=row[3:];removed={a,b};left=set(left);right=V-removed-left
    assert len(removed)<=2 and left and left<=V-removed and right
    assert all(tuple(sorted((u,v))) not in D[1] for u in left for v in right)

def header(namespace,imports):
 return 'module\n\n'+''.join('public import '+m+'\n' for m in imports)+'\n@[expose] public section\n\n/-! Literal uncompiled cell-census witnesses. -/\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\nnamespace '+namespace+'\n\nopen CellComplex\n\n'

def checked_rows(rows, row_type, proposition, batch_size):
    source = ""
    names = []
    for start in range(0, len(rows), batch_size):
        name = f"rows{start // batch_size}"
        names.append(name)
        source += f"def {name} : List {row_type} := [\n"
        source += ",\n".join(rows[start:start + batch_size]) + "\n]\n\n"
        source += f"theorem {name}_checked : ∀ row ∈ {name}, {proposition} := by\n  decide +kernel\n\n"
    source += f"def rows : List {row_type} :=\n  " + " ++\n  ".join(names) + "\n\n"
    source += f"theorem rows_checked : ∀ row ∈ rows, {proposition} := by\n  unfold rows\n"
    for name in reversed(names[1:]):
        source += f"  refine List.forall_mem_append.mpr ⟨?_, {name}_checked⟩\n"
    return source + f"  exact {names[0]}_checked\n\n"


def main():
 data=json.loads(gzip.decompress((DATA/'minima_cell_census.json.gz').read_bytes()))
 validate(data);records=data['records'];parts=[]
 for sub in ['Maps','Moves']:(DEST/sub).mkdir(parents=True,exist_ok=True)
 for start in range(0,len(records),BATCH):
  name=f'Part{start//BATCH:02d}';parts.append(name)
  ns='Ununfoldability.Vertex.Minima.CellCensusData.Maps.'+name
  s=header(ns,['Ununfoldability.Vertex.Minima.CellCensusCertificate'])
  rows=[]
  for r in records[start:start+BATCH]:
   V,E,F=code(r)
   edges=fs(pair(e) for e in sorted(E))
   faces=fs(fs(pair(e) for e in sorted(f)) for f in sorted(F,key=lambda f:sorted(f)))
   rows.append(f'  ⟨Finset.range {r["V"]}, {edges}, {faces}⟩')
  s+='def maps : List CellComplex.Complex := [\n'+',\n'.join(rows)+'\n]\n\nend '+ns+'\n'
  (DEST/'Maps'/f'{name}.lean').write_text(s)
 ns='Ununfoldability.Vertex.Minima.CellCensusData.Maps'
 s=header(ns,['Ununfoldability.Vertex.Minima.CellCensusData.Maps.'+p for p in parts])
 s+='def maps : List CellComplex.Complex :=\n  '+' ++\n  '.join(p+'.maps' for p in parts)+'\n\n'
 s+='theorem maps_length : maps.length = 2907 := by decide +kernel\n\nend '+ns+'\n'
 (DEST/'Maps.lean').write_text(s)
 for start in range(0,len(records),BATCH):
  name=f'Part{start//BATCH:02d}'
  ns='Ununfoldability.Vertex.Minima.CellCensusData.Moves.'+name
  s=header(ns,['Ununfoldability.Vertex.Minima.CellCensusData.Maps'])
  rows=[]
  for i,r in enumerate(records[start:start+BATCH],start):
   moves=[]
   for row in r['moves']:
    e=pair(row[:2])
    if row[2]==0:w=f'.target {row[3]} {ls(row[4])}'
    else:w=f'.blocked {fs(row[3:5])} {fs(row[5])}'
    moves.append(f'({e}, {w})')
   rows.append(f'  ({i}, '+ls(moves)+')')
  s+=checked_rows(rows, '(Nat × List Move)',
                  'MovesComplete Maps.maps (Maps.maps.getD row.1 default) row.2', MOVE_CHECK_BATCH)
  s+='end '+ns+'\n'
  (DEST/'Moves'/f'{name}.lean').write_text(s)
 ns='Ununfoldability.Vertex.Minima.CellCensusData'
 s=header(ns,['Ununfoldability.Vertex.Minima.CellCensusData.Moves.'+p for p in parts])
 s+='def rows : List (Nat × List Move) :=\n  '+' ++\n  '.join('Moves.'+p+'.rows' for p in parts)+'\n\n'
 s+='theorem rows_checked (row : Nat × List Move) (hr : row ∈ rows) :\n    MovesComplete Maps.maps (Maps.maps.getD row.1 default) row.2 := by\n  revert row\n  unfold rows\n'
 for p in reversed(parts[1:]):s+=f'  refine List.forall_mem_append.mpr ⟨?_, Moves.{p}.rows_checked⟩\n'
 s+=f'  exact Moves.{parts[0]}.rows_checked\n'
 s+='\ntheorem rows_indices : rows.map Prod.fst = List.range Maps.maps.length := by\n  decide +kernel\n\n'
 s+='theorem deletion_closed : ClosedUnderDeletion Maps.maps := by\n  intro C hC D hD\n  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hC\n  have hget : Maps.maps.getD i.val default = C :=\n    (List.getD_eq_get Maps.maps default i).trans hi\n  have himem : i.val ∈ rows.map Prod.fst := by\n    rw [rows_indices]\n    exact List.mem_range.mpr i.isLt\n  obtain ⟨row, hr, heq⟩ := List.mem_map.mp himem\n  have hc := rows_checked row hr\n  rw [heq, hget] at hc\n  exact hc.closed hD\n\n'
 s+='end '+ns+'\n'
 (DEST.parent/'CellCensusData.lean').write_text(s)
 export_attachments(data,parts)
 print(json.dumps({'maps':len(records),'parts':len(parts),'allowed':data['totals']['allowed_deletions'],'blocked':data['totals']['blocked_deletions']}))

def load(name):
 p=DATA/name
 return json.loads(p.read_text()) if p.exists() else json.loads(gzip.decompress(Path(str(p)+'.gz').read_bytes()))

def export_attachments(data,parts):
 records=data['records'];old=load('minima_graph_catalogue.json')['graphs']
 supp=load('minima_support_supplemental.json')['graphs'];targets=old+supp
 (DEST/'Support').mkdir(exist_ok=True)
 for start in range(0,len(records),BATCH):
  name=f'Part{start//BATCH:02d}';ns='Ununfoldability.Vertex.Minima.CellCensusData.Support.'+name
  s=header(ns,['Ununfoldability.Vertex.Minima.CellCensusData.Maps','Ununfoldability.Vertex.Minima.SupportCatalogue'])
  rows=[]
  for i,r in enumerate(records[start:start+BATCH],start):
   kind,j,p=r['support'];j+=len(old) if kind else 0
   assert renamed(code(r),p)==code(targets[j])
   rows.append(f'  ({i}, {j}, {ls(p)})')
  s+=checked_rows(rows, 'Attachment', 'AttachmentValid Maps.maps SupportCatalogue.maps row',
                  ATTACHMENT_CHECK_BATCH)
  s+='end '+ns+'\n'
  (DEST/'Support'/f'{name}.lean').write_text(s)
 ns='Ununfoldability.Vertex.Minima.CellCensusData.Support'
 s=header(ns,['Ununfoldability.Vertex.Minima.CellCensusData.Support.'+p for p in parts])
 s+='def rows : List Attachment :=\n  '+' ++\n  '.join(p+'.rows' for p in parts)+'\n\n'
 s+='theorem rows_checked (row : Attachment) (hr : row ∈ rows) :\n    AttachmentValid Maps.maps SupportCatalogue.maps row := by\n  revert row\n  unfold rows\n'
 for p in reversed(parts[1:]):s+=f'  refine List.forall_mem_append.mpr ⟨?_, {p}.rows_checked⟩\n'
 s+=f'  exact {parts[0]}.rows_checked\n'
 s+='\ntheorem rows_indices : rows.map Prod.fst = List.range Maps.maps.length := by\n  decide +kernel\n\n'
 s+='theorem represented (C : CellComplex.Complex) (hC : C ∈ Maps.maps) :\n    Represented SupportCatalogue.maps C :=\n  attachment_represented rows_indices rows_checked hC\n\nend '+ns+'\n'
 (DEST/'Support.lean').write_text(s)
 ns='Ununfoldability.Vertex.Minima.CellCensusData.Triangulations'
 s=header(ns,['Ununfoldability.Vertex.Minima.CellCensusData.Maps','Ununfoldability.Vertex.Minima.TriangulationData.Targets'])
 s+='def maps : List CellComplex.Complex := TriangulationData.targets.map fun t => ofIncidence t.incidence\n\n'
 norm=load('minima_normalized_triangulations.json')
 rows=[]
 for i,(t,j) in enumerate(zip(norm['targets'],data['triangulation_targets'])):
  assert code(t)==code(records[j])
  rows.append(f'  ({i}, {j}, {ls(range(t["V"]))})')
 s+=checked_rows(rows, 'Attachment', 'AttachmentValid maps Maps.maps row', ATTACHMENT_CHECK_BATCH)
 s+='theorem rows_indices : rows.map Prod.fst = List.range maps.length := by\n  decide +kernel\n\n'
 s+='theorem represented (C : CellComplex.Complex) (hC : C ∈ maps) : Represented Maps.maps C :=\n  attachment_represented rows_indices rows_checked hC\n\nend '+ns+'\n'
 (DEST/'Triangulations.lean').write_text(s)

if __name__=='__main__':main()
