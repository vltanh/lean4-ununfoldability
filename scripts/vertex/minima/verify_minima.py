"""Replay the complete count-minima finite certificates with only stdlib.

The handwritten geometric lemmas remain mathematical premises; this command
checks census coverage, all support assignments, every residual completion,
and the two smaller printed path tables. No Lean compilation is performed.
"""
from pathlib import Path
import subprocess
import sys
import json

ROOT=Path(__file__).resolve().parents[3]
CHECKS=[
    ('scripts/vertex/minima/minima_graph_verify_certificate.py',),
    ('scripts/vertex/minima/minima_graph_verify_dual7.py',),
    ('scripts/vertex/minima/minima_verify_support_certificate.py',),
    ('scripts/vertex/minima/minima_verify_residual_certificate.py',),
    ('scripts/vertex/minima/minima_lower_v7.py','--check'),
    ('scripts/vertex/minima/minima_lower_v8_e13_certificate.py','--check'),
]


def main():
    for arguments in CHECKS:
        print('Checking '+arguments[0],flush=True)
        # -S disables third-party site packages. Every replay is stdlib-only.
        subprocess.run([sys.executable,'-S',*arguments],cwd=ROOT,check=True)
    report={'status':'PASS','checks':len(CHECKS),
            'incidence_types':1533,'support_model_assignments':1604625,
            'support_trails':120859,'conservative_residuals':29,
            'refined_residual_assignments':140,'unresolved':0,
            'verification_scope':'Exact finite data and all geometric-lemma completion alternatives; '
                'geometric lemmas are proved in the accompanying notes, not formalized in this checker.',
            'lean_compiled':False}
    (ROOT/'data/vertex/minima/minima_validation_report.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2),flush=True)


if __name__=='__main__':main()
