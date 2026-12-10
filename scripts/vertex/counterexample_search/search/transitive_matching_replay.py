"""Replay the bounded narrow-arc batch with transitive source coincidences.

Geometric parity is audited separately; solver UNSAT is never a proof.
"""
from pathlib import Path
from itertools import combinations
from collections import defaultdict
import json, sys, time

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'global'))
import hinge_conflicts as hc


def problem_for(record):
    faces=record['faces'];wide=record['wide_edges']
    narrow=[set(f)-set(w) for f,w in zip(faces,wide)]
    base=hc.build_problem(faces)
    dangerous=[];atface=defaultdict(list)
    for j,h in enumerate(base.hinges):
        if h.vertex in narrow[h.a] and h.vertex in narrow[h.b]:
            dangerous.append(j)
            atface[h.a].append((j,h.b));atface[h.b].append((j,h.a))
    conflicts=set()
    for xx in atface.values():
        for (j,neighbor1),(k,neighbor2) in combinations(xx,2):
            if neighbor1!=neighbor2:
                conflicts.add(tuple(sorted((j,k))))
    problem=hc.build_problem(faces,sorted(conflicts),transitive=True)
    vertices=sorted(set(v for f in faces for v in f))
    incidence={v:[i for i,f in enumerate(faces) if v in f] for v in vertices}
    odd=[{'vertex':v,'degree':len(incidence[v]),
          'narrow_count':sum(v in narrow[f] for f in incidence[v])}
         for v in vertices if sum(v in narrow[f] for f in incidence[v])%2]
    return problem,odd


def replay(source,output,limit=4):
    records=json.loads((HERE/source).read_text());out=[]
    for i,record in enumerate(records,1):
        problem,odd=problem_for(record)
        begin=time.monotonic();result=hc.solve_problem(problem,time_limit=limit)
        concise={k:v for k,v in result.items() if k not in ('exact_instance',)}
        concise.update(source_case=i,source_file=source,seconds=round(time.monotonic()-begin,3),
                       odd_narrow_vertices=odd,
                       passes_necessary_guard_parity=not odd,
                       geometric_status=('fails_guard_angle_parity' if odd else 'parity_only_not_metric_certificate'))
        out.append(concise)
        (HERE/output).write_text(json.dumps(out,indent=2)+'\n')
        print(source,i,result['status'],'odd vertices',len(odd),'seconds',concise['seconds'],flush=True)
        if result['status']=='solver_reports_infeasible_unproved':
            (HERE/f'transitive_unsat_{source.split(".")[0]}_{i:02d}.json').write_text(json.dumps(problem.exact_instance(),indent=2)+'\n')
    return out


if __name__=='__main__':
    replay('narrow_matching_stress_results.json','transitive_matching_stress_results.json')
    replay('narrow_matching_results.json','transitive_matching_original_results.json')
