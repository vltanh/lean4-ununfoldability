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
def tp(e):return '('+', '.join(map(str,e))+')'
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

def concat(names):
    """Right-nested concatenation, so that kernel reduction reaches every
    element through a single append per enclosing part."""
    return " ++ (\n  ".join(names) + ")" * (len(names) - 1)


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
    source += f"def rows : List {row_type} :=\n  " + concat(names) + "\n\n"
    source += f"theorem rows_checked : ∀ row ∈ rows, {proposition} := by\n  unfold rows\n"
    for name in names[:-1]:
        source += f"  refine List.forall_mem_append.mpr ⟨{name}_checked, ?_⟩\n"
    return source + f"  exact {names[-1]}_checked\n\n"


def main():
 data=json.loads(gzip.decompress((DATA/'minima_cell_census.json.gz').read_bytes()))
 validate(data);records=data['records'];parts=[]
 for sub in ['Maps','Moves']:(DEST/sub).mkdir(parents=True,exist_ok=True)
 for start in range(0,len(records),BATCH):
  name=f'Part{start//BATCH:02d}';parts.append(name)
  ns='Ununfoldability.Vertex.Minima.CellCensusData.Maps.'+name
  s=header(ns,['Ununfoldability.Vertex.Minima.CellCode'])
  rows=[]
  for r in records[start:start+BATCH]:
   V,E,F=code(r)
   edges=ls(tp(e) for e in sorted(E))
   faces=ls(ls(tp(e) for e in sorted(f)) for f in sorted(F,key=lambda f:sorted(f)))
   rows.append(f'  ⟨{r["V"]}, {edges}, {faces}⟩')
  s+='def codes : List CellComplex.Code := [\n'+',\n'.join(rows)+'\n]\n\nend '+ns+'\n'
  (DEST/'Maps'/f'{name}.lean').write_text(s)
 ns='Ununfoldability.Vertex.Minima.CellCensusData.Maps'
 s=header(ns,['Ununfoldability.Vertex.Minima.CellCensusData.Maps.'+p for p in parts])
 s+='def blocks : List (List CellComplex.Code) :=\n  ['+',\n   '.join(p+'.codes' for p in parts)+']\n\n'
 s+='def codes : List CellComplex.Code := blocks.flatten\n\n'
 s+='def maps : List CellComplex.Complex := codes.map CellComplex.Code.toComplex\n\n'
 s+=f'/-- Map `i`, read from block `i / {BATCH}`. -/\ndef get (i : Nat) : CellComplex.Code := CellComplex.blockGet blocks {BATCH} i\n\n'
 s+=f'theorem blocks_le : ∀ b ∈ blocks, b.length ≤ {BATCH} := by decide +kernel\n\n'
 s+=f'theorem blocks_full : ∀ b ∈ blocks.dropLast, b.length = {BATCH} := by decide +kernel\n\n'
 s+='theorem get_eq (i : Nat) : get i = codes.getD i default :=\n  CellComplex.blockGet_eq (by decide) blocks_le blocks_full i\n\n'
 s+=f'theorem codes_length : codes.length = {len(records)} := by decide +kernel\n\nend '+ns+'\n'
 (DEST/'Maps.lean').write_text(s)
 for start in range(0,len(records),BATCH):
  name=f'Part{start//BATCH:02d}'
  ns='Ununfoldability.Vertex.Minima.CellCensusData.Moves.'+name
  s=header(ns,['Ununfoldability.Vertex.Minima.CellCensusData.Maps'])
  rows=[]
  for i,r in enumerate(records[start:start+BATCH],start):
   moves=[]
   assert sorted(tuple(row[:2]) for row in r['moves'])==sorted(code(r)[1])
   for row in sorted(r['moves'],key=lambda row:tuple(row[:2])):
    e=tp(row[:2])
    if row[2]==0:w=f'.target {row[3]} {ls(row[4])}'
    else:w=f'.blocked {ls(row[3:5])} {ls(row[5])}'
    moves.append(f'({e}, {w})')
   rows.append(f'  ({i}, '+ls(moves)+')')
  s+=checked_rows(rows, '(Nat × List CodeMove)',
                  f'movesCheck Maps.get {len(records)} (Maps.get row.1) row.2 = true',
                  MOVE_CHECK_BATCH)
  s+='end '+ns+'\n'
  (DEST/'Moves'/f'{name}.lean').write_text(s)
 ns='Ununfoldability.Vertex.Minima.CellCensusData'
 s=header(ns,['Ununfoldability.Vertex.Minima.CellCensusData.Moves.'+p for p in parts])
 s+='def rows : List (Nat × List CodeMove) :=\n  '+concat(['Moves.'+p+'.rows' for p in parts])+'\n\n'
 s+=f'theorem rows_checked (row : Nat × List CodeMove) (hr : row ∈ rows) :\n    movesCheck Maps.get {len(records)} (Maps.get row.1) row.2 = true := by\n  revert row\n  unfold rows\n'
 for p in parts[:-1]:s+=f'  refine List.forall_mem_append.mpr ⟨Moves.{p}.rows_checked, ?_⟩\n'
 s+=f'  exact Moves.{parts[-1]}.rows_checked\n'
 s+='\ntheorem rows_indices : rows.map Prod.fst = List.range Maps.maps.length := by\n  decide +kernel\n\n'
 s+='theorem deletion_closed : ClosedUnderDeletion Maps.maps := by\n  intro C hC D hD\n  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hC\n  have hget : Maps.maps.getD i.val default = C :=\n    (List.getD_eq_get Maps.maps default i).trans hi\n  have himem : i.val ∈ rows.map Prod.fst := by\n    rw [rows_indices]\n    exact List.mem_range.mpr i.isLt\n  obtain ⟨row, hr, heq⟩ := List.mem_map.mp himem\n  have hc := movesCheck_sound Maps.get_eq Maps.codes_length (rows_checked row hr)\n  rw [Maps.get_eq, ← Code.getD_map, heq] at hc\n  change MovesComplete Maps.maps (Maps.maps.getD i.val default) _ at hc\n  rw [hget] at hc\n  exact hc.closed hD\n\n'
 s+='end '+ns+'\n'
 (DEST.parent/'CellCensusData.lean').write_text(s)
 export_attachments(data,parts)
 print(json.dumps({'maps':len(records),'parts':len(parts),'allowed':data['totals']['allowed_deletions'],'blocked':data['totals']['blocked_deletions']}))

def load(name):
 p=DATA/name
 return json.loads(p.read_text()) if p.exists() else json.loads(gzip.decompress(Path(str(p)+'.gz').read_bytes()))

def export_catalogue(old_count,supp_count):
 """Read code `j` of the support catalogue from the entry lists of the parts."""
 data_parts=sorted((ROOT/'Ununfoldability/Vertex/Minima/Data').glob('Part*.lean'),key=lambda q:int(q.stem[4:]))
 supp_parts=sorted((ROOT/'Ununfoldability/Vertex/Minima/SupplementalData').glob('Part*.lean'),key=lambda q:int(q.stem[4:]))
 assert len(data_parts)==(old_count+7)//8 and len(supp_parts)==(supp_count+15)//16
 ns='Ununfoldability.Vertex.Minima.CellCensusData.Catalogue'
 s=header(ns,['Ununfoldability.Vertex.Minima.SupportCatalogue'])
 s+='/-- The entries of the original catalogue, in parts of 8. -/\n'
 s+='def dataBlocks : List (List Entry) :=\n  ['+',\n   '.join(f'Data.{q.stem}.entries' for q in data_parts)+']\n\n'
 s+='/-- The entries of the supplemental catalogue, in parts of 16. -/\n'
 s+='def suppBlocks : List (List Entry) :=\n  ['+',\n   '.join(f'SupplementalData.{q.stem}.entries' for q in supp_parts)+']\n\n'
 s+='theorem dataBlocks_flatten : dataBlocks.flatten = Data.catalogue := by\n  simp only [dataBlocks, List.flatten_cons, List.flatten_nil, List.append_nil]\n  rfl\n\n'
 s+='theorem suppBlocks_flatten : suppBlocks.flatten = SupplementalData.catalogue := by\n  simp only [suppBlocks, List.flatten_cons, List.flatten_nil, List.append_nil]\n  rfl\n\n'
 s+=f'/-- Code `j` of the support catalogue, read from its part. -/\ndef get (j : Nat) : CellComplex.Code :=\n  Code.ofIncidence (bif Nat.blt j {old_count} then blockGet dataBlocks 8 j\n    else blockGet suppBlocks 16 (j - {old_count})).incidence\n\n'
 s+='theorem dataBlocks_le : ∀ b ∈ dataBlocks, b.length ≤ 8 := by decide +kernel\n\n'
 s+='theorem dataBlocks_full : ∀ b ∈ dataBlocks.dropLast, b.length = 8 := by decide +kernel\n\n'
 s+='theorem suppBlocks_le : ∀ b ∈ suppBlocks, b.length ≤ 16 := by decide +kernel\n\n'
 s+='theorem suppBlocks_full : ∀ b ∈ suppBlocks.dropLast, b.length = 16 := by decide +kernel\n\n'
 s+=('theorem get_eq (j : Nat) : get j = SupportCatalogue.codes.getD j default := by\n'
     '  have hd := blockGet_eq (by decide) dataBlocks_le dataBlocks_full\n'
     '  have hs := blockGet_eq (by decide) suppBlocks_le suppBlocks_full\n'
     '  rw [dataBlocks_flatten] at hd\n  rw [suppBlocks_flatten] at hs\n'
     '  unfold get SupportCatalogue.codes SupportCatalogue.entries\n'
     '  by_cases hj : j < Data.catalogue.length\n'
     f'  · have hj\' : Nat.blt j {old_count} = true := by rw [Data.catalogue_size] at hj; simpa using hj\n'
     '    rw [hj\', Bool.cond_true, hd, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,\n'
     '      List.getElem?_map, List.getElem?_append_left hj]\n'
     '    cases (Data.catalogue[j]?) <;> rfl\n'
     f'  · have hj\' : Nat.blt j {old_count} = false :=\n'
     '      Bool.eq_false_iff.mpr fun h => hj (by rw [Data.catalogue_size]; exact Nat.blt_eq.mp h)\n'
     '    rw [hj\', Bool.cond_false, hs, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,\n'
     '      List.getElem?_map, List.getElem?_append_right (by omega), Data.catalogue_size]\n'
     '    cases (SupplementalData.catalogue[j - ' + str(old_count) + ']?) <;> rfl\n\n')
 s+='end '+ns+'\n'
 (DEST/'Catalogue.lean').write_text(s)

def export_attachments(data,parts):
 records=data['records'];old=load('minima_graph_catalogue.json')['graphs']
 supp=load('minima_support_supplemental.json')['graphs'];targets=old+supp
 (DEST/'Support').mkdir(exist_ok=True)
 export_catalogue(len(old),len(supp))
 for start in range(0,len(records),BATCH):
  name=f'Part{start//BATCH:02d}';ns='Ununfoldability.Vertex.Minima.CellCensusData.Support.'+name
  s=header(ns,['Ununfoldability.Vertex.Minima.CellCensusData.Maps','Ununfoldability.Vertex.Minima.CellCensusData.Catalogue'])
  rows=[]
  for i,r in enumerate(records[start:start+BATCH],start):
   kind,j,p=r['support'];j+=len(old) if kind else 0
   assert renamed(code(r),p)==code(targets[j])
   rows.append(f'  ({i}, {j}, {ls(p)})')
  s+=checked_rows(rows, 'Attachment',
                  f'attachCheck Maps.get {len(records)} Catalogue.get {len(targets)} row = true',
                  ATTACHMENT_CHECK_BATCH)
  s+='end '+ns+'\n'
  (DEST/'Support'/f'{name}.lean').write_text(s)
 ns='Ununfoldability.Vertex.Minima.CellCensusData.Support'
 s=header(ns,['Ununfoldability.Vertex.Minima.CellCensusData.Support.'+p for p in parts])
 s+='def rows : List Attachment :=\n  '+concat([p+'.rows' for p in parts])+'\n\n'
 s+=f'theorem rows_checked (row : Attachment) (hr : row ∈ rows) :\n    attachCheck Maps.get {len(records)} Catalogue.get {len(targets)} row = true := by\n  revert row\n  unfold rows\n'
 for p in parts[:-1]:s+=f'  refine List.forall_mem_append.mpr ⟨{p}.rows_checked, ?_⟩\n'
 s+=f'  exact {parts[-1]}.rows_checked\n'
 s+='\ntheorem rows_indices : rows.map Prod.fst = List.range Maps.maps.length := by\n  decide +kernel\n\n'
 s+='theorem represented (C : CellComplex.Complex) (hC : C ∈ Maps.maps) :\n    Represented SupportCatalogue.maps C := by\n  rw [SupportCatalogue.maps_eq_codes]\n  exact attachment_represented (source := Maps.codes.map Code.toComplex) rows_indices\n    (fun row hr => attachCheck_sound Maps.get_eq Maps.codes_length Catalogue.get_eq\n      SupportCatalogue.codes_length (rows_checked row hr)) hC\n\nend '+ns+'\n'
 (DEST/'Support.lean').write_text(s)
 ns='Ununfoldability.Vertex.Minima.CellCensusData.Triangulations'
 s=header(ns,['Ununfoldability.Vertex.Minima.CellCensusData.Maps','Ununfoldability.Vertex.Minima.TriangulationData.Targets'])
 s+='def maps : List CellComplex.Complex := TriangulationData.targets.map fun t => ofIncidence t.incidence\n\n'
 s+='def codes : List CellComplex.Code :=\n  TriangulationData.targets.map fun t => Code.ofIncidence t.incidence\n\n'
 s+='theorem maps_eq_codes : maps = codes.map Code.toComplex := by\n  simp only [maps, codes, List.map_map, Function.comp_def, Code.toComplex_ofIncidence]\n\n'
 norm=load('minima_normalized_triangulations.json')
 s+=f'theorem codes_length : codes.length = {len(norm["targets"])} := by decide +kernel\n\n'
 rows=[]
 for i,(t,j) in enumerate(zip(norm['targets'],data['triangulation_targets'])):
  assert code(t)==code(records[j])
  rows.append(f'  ({i}, {j}, {ls(range(t["V"]))})')
 s+=checked_rows(rows, 'Attachment',
                 f'attachCheck (codes.getD · default) {len(norm["targets"])} Maps.get {len(records)} row = true',
                 ATTACHMENT_CHECK_BATCH)
 s+='theorem rows_indices : rows.map Prod.fst = List.range maps.length := by\n  decide +kernel\n\n'
 s+='theorem represented (C : CellComplex.Complex) (hC : C ∈ maps) : Represented Maps.maps C := by\n  rw [maps_eq_codes] at hC\n  exact attachment_represented (source := codes.map Code.toComplex)\n    (target := Maps.codes.map Code.toComplex) (by rw [← maps_eq_codes]; exact rows_indices)\n    (fun row hr => attachCheck_sound (fun _ => rfl) codes_length Maps.get_eq Maps.codes_length\n      (rows_checked row hr)) hC\n\nend '+ns+'\n'
 (DEST/'Triangulations.lean').write_text(s)

if __name__=='__main__':main()
