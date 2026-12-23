import json, csv
from fractions import Fraction as F
from pathlib import Path
out=Path('reports'); out.mkdir(exist_ok=True)
target=F(223,1000) # illustrative on-shell benchmark, not a precision fit
rows=[]
for z in range(2,201):
    for w in range(1,z):
        a=1-F(w*(w+1),z*(z+1))
        rows.append((abs(a-target),w,z,a))
rows.sort()
with (out/'angle_search.csv').open('w') as f:
    writer=csv.writer(f); writer.writerow(['w','z','angle_exact','absolute_error_exact'])
    writer.writerows((w,z,str(a),str(e)) for e,w,z,a in rows)
checks={'low_level_angle':1-F(2,6)==F(2,3),'low_level_excluded_at_benchmark':abs(F(2,3)-target)>F(1,100)}
result={'status':'pass' if all(checks.values()) else 'fail','checks':checks,'benchmark':str(target),'max_z':200,'pairs':len(rows),'best':[{'w':w,'z':z,'angle':str(a),'error':str(e)} for e,w,z,a in rows[:10]],'interpretation':'Conditional arithmetic search only; no proof of gauge/Higgs admissibility or physical parameter selection.'}
(out/'numerical.json').write_text(json.dumps(result,indent=2)+'\n'); print(json.dumps(result,indent=2))
assert all(checks.values())
