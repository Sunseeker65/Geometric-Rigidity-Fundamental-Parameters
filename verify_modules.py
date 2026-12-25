import hashlib, json, os, re, subprocess, sys
from collections import Counter
from pathlib import Path
P=Path('reports'); P.mkdir(exist_ok=True)
C=Path('.grfp-cache'); C.mkdir(exist_ok=True)
modules=['GRFPFoundation','GRFPCore','GRFP']
allowed={'propext','Classical.choice','Quot.sound'}
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def valid(src,log):
    expected=re.findall(r'^#print axioms\s+(\S+)',src.read_text(),re.M)
    pairs=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",log,re.M)+[(n,'') for n in re.findall(r"^'([^']+)' does not depend on any axioms",log,re.M)]
    return bool(expected) and len(expected)==len(set(expected)) and Counter(expected)==Counter(n for n,a in pairs) and all(set(x.strip() for x in a.split(',') if x.strip())<=allowed for n,a in pairs) and not re.search(r'\b(?:warning|error)(?:\([^)]*\))?:',log)
base='|'.join(digest(Path(n)) for n in ['lean-toolchain','lake-manifest.json','lakefile.toml','verify_modules.py'])
env=os.environ.copy(); env['LEAN_PATH']=str(C.resolve())+os.pathsep+env.get('LEAN_PATH','')
status=0; records=[]
(P/'foundation.ok').unlink(missing_ok=True)
with (P/'lean.log').open('w') as combined:
    for m in modules:
        src=Path(m+'.lean'); base=hashlib.sha256((base+'|'+digest(src)).encode()).hexdigest()
        obj=C/(m+'.olean'); log=C/(m+'.log'); meta=C/(m+'.json')
        hit=False
        if m!='GRFP' and all(f.is_file() for f in (obj,log,meta)):
            try: hit=json.loads(meta.read_text())=={'key':base,'olean':digest(obj),'log':digest(log)} and valid(src,log.read_text())
            except (ValueError,OSError): pass
        if not hit:
            for f in (obj,log,meta): f.unlink(missing_ok=True)
            print('Compiling',m,flush=True)
            with log.open('w') as out:
                proc=subprocess.Popen(['timeout','--kill-after=30s','210m','lean','-o',str(obj),str(src)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,env=env)
                for line in proc.stdout: out.write(line); out.flush(); print(line,end='',flush=True)
                rc=proc.wait()
            if rc or not obj.is_file() or not valid(src,log.read_text()): status=rc or 1
            elif m!='GRFP': meta.write_text(json.dumps({'key':base,'olean':digest(obj),'log':digest(log)}))
        else: print('Certified cache hit:',m,flush=True)
        combined.write(log.read_text()); combined.flush()
        records.append({'module':m,'cache_hit':hit,'key':base,'status':status})
        if m=='GRFPFoundation' and not status: (P/'foundation.ok').write_text('pass')
        if m=='GRFP': obj.unlink(missing_ok=True); log.unlink(missing_ok=True)
        if status:
            for f in (obj,log,meta): f.unlink(missing_ok=True)
            break
(P/'modules.json').write_text(json.dumps(records,indent=2)); (P/'lean.exit').write_text(str(status)); sys.exit(status)
