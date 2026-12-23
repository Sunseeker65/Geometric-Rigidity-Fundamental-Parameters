import json,re,os,hashlib
from pathlib import Path
from collections import Counter
p=Path('reports'); p.mkdir(exist_ok=True)
def read(n):
    f=p/n; return f.read_text(errors='replace') if f.exists() else ''
source=Path('GRFP.lean').read_text(); expected=re.findall(r'^#print axioms\s+(\S+)',source,re.M)
log=read('lean.log'); pairs=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",log,re.M)+[(n,'') for n in re.findall(r"^'([^']+)' does not depend on any axioms",log,re.M)]
counts=Counter(n for n,a in pairs); allowed={'propext','Classical.choice','Quot.sound'}
bad={n:a for n,a in pairs if set(x.strip() for x in a.split(',') if x.strip())-allowed}; missing=sorted(set(expected)-set(counts)); unexpected=sorted(set(counts)-set(expected)); duplicates={n:c for n,c in counts.items() if c!=1}; errors=[l for l in log.splitlines() if re.search(r'\berror(?:\([^)]*\))?:',l)]; warnings=[l for l in log.splitlines() if re.search(r'\bwarning(?:\([^)]*\))?:',l)]
lean_ok=read('lean.exit').strip()=='0' and bool(expected) and len(expected)==len(set(expected)) and not any([bad,missing,unexpected,duplicates,errors])
num=json.loads(read('numerical.json') or '{}'); python_ok=read('python.exit').strip()=='0' and num.get('status')=='pass'
nanoda=read('nanoda.status').strip() or 'not run'; requested=os.getenv('NANODA_REQUESTED')=='true'
result={'commit':os.getenv('GITHUB_SHA'),'source_sha256':hashlib.sha256(Path('GRFP.lean').read_bytes()).hexdigest(),'lean':{'passed':lean_ok,'expected':len(expected),'received':len(pairs),'accepted':sum(counts[n]==1 and n not in bad for n in set(expected)),'missing':missing,'unexpected':unexpected,'duplicates':duplicates,'disallowed':bad,'errors':errors,'warnings':warnings,'exit':read('lean.exit').strip()},'python':num,'python_passed':python_ok,'nanoda':nanoda,'nanoda_requested':requested,'passed':lean_ok and python_ok and (not requested or nanoda=='pass'),'scientific_scope':'Conditional algebraic seed results only. No physical parameter determined.','next_targets':['Derive vector and Higgs spectral admissibility from field equations.','Prove or disprove simultaneous sector selection with shared geometry.','Control running couplings and interaction-dependent mixing.']}
(p/'verification.json').write_text(json.dumps(result,indent=2)+'\n')
md='# GRFP research report\n\n'+f"Overall: {result['passed']}\n\nLean accepted: {result['lean']['accepted']} / {len(expected)}; exit: {result['lean']['exit']}\n\nPython: {python_ok}\n\nNanoda: {nanoda}\n\n"+result['scientific_scope']+'\n\n## Next targets\n'+'\n'.join('- '+x for x in result['next_targets'])+'\n\n## Full data\n```json\n'+json.dumps(result,indent=2)+'\n```\n'
(p/'research_report.md').write_text(md); print(md)
if os.getenv('GITHUB_STEP_SUMMARY'):
    with open(os.environ['GITHUB_STEP_SUMMARY'],'a') as f:f.write(md)
raise SystemExit(0 if result['passed'] else 1)
