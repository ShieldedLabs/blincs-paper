"""Compile public scenarios shared by desktop, compact and stream comparisons."""
from compare import deterministic, fixtures, lean, root, kat, native
from pathlib import Path
import concurrent.futures as cf
import hashlib, json, subprocess as sp

public=root/'build/public-host'
session_sizes=[0,1,63,64,65,1023,1024,1025,16384,16385,65537]
def digest(data):return hashlib.sha256(data).hexdigest()
def prepare(i):
    d=public/str(i)
    d.mkdir(parents=True,exist_ok=True)
    if i<2:
        seed,cases=list(fixtures())[i]
        (d/'seed').write_bytes(seed)
    else:
        for tag in ['run','gen','a','b']:
            (d/tag).write_bytes(deterministic('session/'+tag,32))
        cases=[(deterministic('session/msg/'+str(n),n),deterministic('session/os/'+str(n),32))
               for n in session_sizes]
    paths=[]
    for j,(m,x) in enumerate(cases):
        case=d/str(j)
        paths.append(case)
        case.mkdir(exist_ok=True)
        (case/'msg').write_bytes(m)
        (case/('os' if i==2 else 'opt')).write_bytes(x)
    (d/'count').write_text(str(len(paths)))
    sp.run([lean,'session' if i==2 else 'host',d,*paths],check=True)
    sp.run([native,'seed',*paths],check=True,cwd=d)
    pk=(d/'vk').read_bytes()
    assert (d/'host-vk').read_bytes()==pk
    table=(d/'host-nodes').read_bytes()
    assert len(table)==32767*16
    assert table[:255*16]==(d/'cache').read_bytes()[16:]
    if i==0: assert pk.hex()==kat['pk']
    for j,p in enumerate(paths):
        sig=(p/'sig').read_bytes()
        assert sig==(p/'host').read_bytes()
        if i==0: assert sig.hex()==kat['vectors'][j]['sig_hex']
    print(f'PASS batch {i} key {digest(pk)} heap {digest(table)} {len(paths)} signatures',flush=True)

def inventory():
    f={str(p.relative_to(public)):digest(p.read_bytes()) for p in sorted(public.glob('[012]/**/*')) if p.is_file()}
    return dict(lean=digest(lean.read_bytes()),compact=digest(native.read_bytes()),files=f)
def check_inputs():
    assert json.loads((public/'checked.json').read_text())==inventory(), 'regenerate host inputs'
if __name__=='__main__':
    with cf.ThreadPoolExecutor(3) as pool:
        list(pool.map(prepare,range(3)))
    (public/'checked.json').write_text(json.dumps(inventory(),sort_keys=True))
    print('PASS Lean and compact Rust, 3 public keys, 255 shared heap nodes each, 30 signatures')
