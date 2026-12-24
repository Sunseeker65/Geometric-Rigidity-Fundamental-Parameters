import json,re,os,hashlib
from pathlib import Path
from collections import Counter
p=Path('reports'); p.mkdir(exist_ok=True)
def read(n):
    f=p/n; return f.read_text(errors='replace') if f.exists() else ''
sources=[Path(n) for n in ('GRFPFoundation.lean','GRFPCore.lean','GRFP.lean')]; source='\n'.join(f.read_text() for f in sources); expected=re.findall(r'^#print axioms\s+(\S+)',source,re.M)
log=read('lean.log'); pairs=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",log,re.M)+[(n,'') for n in re.findall(r"^'([^']+)' does not depend on any axioms",log,re.M)]
counts=Counter(n for n,a in pairs); allowed={'propext','Classical.choice','Quot.sound'}
bad={n:a for n,a in pairs if set(x.strip() for x in a.split(',') if x.strip())-allowed}; missing=sorted(set(expected)-set(counts)); unexpected=sorted(set(counts)-set(expected)); duplicates={n:c for n,c in counts.items() if c!=1}; errors=[l for l in log.splitlines() if re.search(r'\berror(?:\([^)]*\))?:',l)]; warnings=[l for l in log.splitlines() if re.search(r'\bwarning(?:\([^)]*\))?:',l)]
lean_ok=read('lean.exit').strip()=='0' and bool(expected) and len(expected)==len(set(expected)) and not any([bad,missing,unexpected,duplicates,errors,warnings])
num=json.loads(read('numerical.json') or '{}'); python_ok=read('python.exit').strip()=='0' and num.get('status')=='pass'
nanoda=read('nanoda.status').strip() or 'not run'; requested=os.getenv('NANODA_REQUESTED')=='true'
result={'commit':os.getenv('GITHUB_SHA'),'source_sha256':hashlib.sha256(source.encode()).hexdigest(),'module_sha256':{str(f):hashlib.sha256(f.read_bytes()).hexdigest() for f in sources},'lean':{'passed':lean_ok,'expected':len(expected),'received':len(pairs),'accepted':sum(counts[n]==1 and n not in bad for n in set(expected)),'missing':missing,'unexpected':unexpected,'duplicates':duplicates,'disallowed':bad,'errors':errors,'warnings':warnings,'exit':read('lean.exit').strip()},'python':num,'python_passed':python_ok,'nanoda':nanoda,'nanoda_requested':requested,'passed':lean_ok and python_ok and (not requested or nanoda=='pass'),'scientific_scope':'Conditional algebraic seed results only. No physical parameter determined.','next_targets':['Derive vector and Higgs spectral admissibility from field equations.','Prove or disprove simultaneous sector selection with shared geometry.','Control running couplings and interaction-dependent mixing.']}
(p/'verification.json').write_text(json.dumps(result,indent=2)+'\n')
L = result['lean']
lines = [
    '# GRFP verification',
    '',
    f"Overall: {'PASS' if result['passed'] else 'FAIL'}",
    f"Reports: {L['received']} / {L['expected']}",
    f"Accepted reports: {L['accepted']} / {L['expected']}",
    f"Active Lean exit status: {L['exit'] or 'missing'}",
    f"Missing reports: {L['missing']}",
    f"Unexpected reports: {L['unexpected']}",
    f"Duplicate reports: {L['duplicates']}",
    f"Error locations: {L['errors']}",
    f"Disallowed dependencies: {L['disallowed']}",
    f"Warnings: {len(L['warnings'])} (details in verification.json and lean.log)",
    f"Python: {'PASS' if python_ok else 'FAIL'}",
    f"Parameter pairs: {num.get('pairs', 'not reported')}",
    f"Nanoda: {nanoda}",
    '',
    result['scientific_scope'],
    'Full data: GRFP-research-report / reports/verification.json',
]
if L['warnings']:
    lines.append("Strict quality gate: FAIL (warnings are forbidden)")
    lines.extend(L['warnings'])
if not python_ok:
    lines.append(f"Python exit status: {read('python.exit').strip() or 'missing'}")
    lines.append(f"Python checks: {num.get('checks', {})}")
md = '\n'.join(lines) + '\n'
(p/'research_report.md').write_text(md); print(md)
if os.getenv('GITHUB_STEP_SUMMARY'):
    with open(os.environ['GITHUB_STEP_SUMMARY'],'a') as f:f.write(md)
raise SystemExit(0 if result['passed'] else 1)
