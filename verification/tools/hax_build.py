"""Build every translated module and replay it in its own Lean process."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import os, re, subprocess as sp

jobs=int(os.environ.get('HAX_JOBS','3'))
if jobs < 1:
    raise ValueError('HAX_JOBS must be positive')
checker=Path(sp.check_output(['lean','--print-prefix'],text=True).strip())/'bin/leanchecker'
manifest=Path('../extraction/modules')
order=[s.split()[0] for s in manifest.read_text().splitlines()]
assert order and len(order)==len(set(order))
imports={}
for name in order:
    source=Path(name+'.lean').read_text()
    deps=set(re.findall(r'^(?:public )?import (\w+)',source,re.M)).intersection(order)
    if not deps <= imports.keys():
        raise ValueError(f'{name} precedes required imports {deps-imports.keys()}')
    imports[name]=deps

def build(name, dependencies):
    for dep in dependencies:
        dep.result()
    with Path('../logs',name+'.log').open('w') as log:
        sp.run(['lean','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],
               stdout=log,stderr=sp.STDOUT,check=True)

def replay(name):
    run=sp.run([checker,'--verbose',name],capture_output=True,text=True)
    if run.returncode or 'replaying '+name not in run.stdout.splitlines():
        raise RuntimeError(f'{name} replay failed ({run.returncode})\n{run.stdout}\n{run.stderr}')
    return run.stdout

with ThreadPoolExecutor(max_workers=jobs) as pool:
    tasks={}
    for name in order:
        tasks[name]=pool.submit(build,name,[tasks[dep] for dep in imports[name]])
    for name,t in tasks.items():
        print(name,flush=True)
        try:
            t.result()
        except Exception:
            for other in tasks.values(): other.cancel()
            print('\n'.join(Path('../logs',name+'.log').read_text().splitlines()[-35:]))
            raise
    sp.run(['python3','../tools/axioms.py',manifest,'hax-axioms.txt'],check=True)
    for report in pool.map(replay,order):
        print(report,end='',flush=True)
