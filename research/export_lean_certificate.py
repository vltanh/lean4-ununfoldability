"""Optional untrusted serialization of the already checked rational certificate.

The exported Lean files must still be checked by Lean; this program is never
called by a proof or a build.
"""
from pathlib import Path
import json
from fractions import Fraction
root=Path(__file__).resolve().parents[1]
data=json.loads((root/'research/family_certificate.json').read_text())
def q(x):
 x=Fraction(x)
 if x.denominator==1:return str(x.numerator) if x>=0 else '('+str(x.numerator)+')'
 return '('+str(x.numerator)+' / '+str(x.denominator)+')'
def box(b):return '⟨'+q(b[0])+', '+q(b[1])+'⟩'
parts=[]
path=root/'Ununfoldability/Data'
path.mkdir(exist_ok=True)
for start in range(0,len(data['cells']),32):
 part=start//32;partname=f'Part{part:02d}';parts.append(partname)
 names=[]
 lines=['module','','public import Ununfoldability.Cells','','@[expose] public section','','/-! Exact certificate data. Regeneration is optional; Lean checks all entries. -/','','namespace Ununfoldability.Data','','set_option maxRecDepth 1000000','set_option maxHeartbeats 0','']
 for i,c in enumerate(data['cells'][start:start+32],start):
  name=f'cell{i:03d}';names.append(name)
  lines += [f'def {name} : ParameterCell :=', '  ⟨⟨'+box(c['range'])+',', '      !['+', '.join(box(b) for b in c['roots'])+']⟩,','    ![']
  rows=[]
  for w in c['witnesses']:
   a,b=w['triangles'];x,y=w['point']
   rows.append(f'      ⟨{a}, {b}, ({q(x)}, {q(y)})⟩')
  lines += [',\n'.join(rows)+']⟩','',f'theorem {name}_checked : CellChecked {name} := by','  decide','']
 lines += [f'def {partname[0].lower()+partname[1:]} : List ParameterCell :=','  ['+', '.join(names)+']','',f'theorem {partname[0].lower()+partname[1:]}_checked :',f'    ∀ c ∈ {partname[0].lower()+partname[1:]}, CellChecked c :=']
 expr='checked_nil'
 for n in reversed(names):expr=f'checked_cons {n}_checked ({expr})'
 lines += ['  '+expr,'','end Ununfoldability.Data','']
 (path/(partname+'.lean')).write_text('\n'.join(lines))
lines=['module','']+['public import Ununfoldability.Data.'+p for p in parts]+['','@[expose] public section','','namespace Ununfoldability.Data','','set_option maxRecDepth 1000000','set_option maxHeartbeats 0','','/-- A closed cover of the complete normalized real parameter interval. -/','def allCells : List ParameterCell :=','  '+' ++ '.join(p[0].lower()+p[1:] for p in parts),'','theorem allCells_checked : ∀ c ∈ allCells, CellChecked c :=']
expr=parts[-1][0].lower()+parts[-1][1:]+'_checked'
for p in reversed(parts[:-1]):expr=f'checked_append {p[0].lower()+p[1:]}_checked ({expr})'
lines += ['  '+expr,'','/-- Endpoints are checked exactly; this is a cover, not a parameter sample. -/','theorem allCells_cover :','    Cover.covers (allCells.map (fun c => c.coefficients.range)) 0 1 = true := by','  decide','','theorem canonical_family {r : ℝ} (hlo : 0 ≤ r) (hhi : r ≤ 1) :','    ¬ EdgeUnfoldable r :=','  coveredCells_obstruct allCells_checked allCells_cover hlo hhi','','end Ununfoldability.Data','']
(root/'Ununfoldability/CertificateData.lean').write_text('\n'.join(lines))
print('EXPORTED',len(data['cells']),'cells',len(parts),'data modules')
print('LEAN_DATA_BYTES',sum(p.stat().st_size for p in path.glob('*.lean')))
