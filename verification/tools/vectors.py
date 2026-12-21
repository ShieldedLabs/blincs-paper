"""Run the compiled Lean definitions on the paper's public test fixtures."""
from pathlib import Path
import concurrent.futures as cf
import subprocess as sp
import tempfile, json, os
root = Path(__file__).resolve().parents[1]
os.chdir(root)
kat = Path('cache/paper/blincs_v2_kat.json').read_bytes()
if kat != Path('cache/rust/test_vectors/blincs_v2_kat.json').read_bytes():
    raise ValueError('paper/Rust vectors differ')
j = json.loads(kat)
def run(*args):
    return sp.check_output(['build/runner',*args],text=True).strip()
def same(a,b,label):
    if a!=b: raise ValueError(label)
    print('PASS', label,flush=True)
def put(folder,name,data):
    f=folder/name
    f.write_bytes(bytes.fromhex(data) if isinstance(data,str) else data)
    return f
def end_to_end(v):
    with tempfile.TemporaryDirectory() as folder:
        d=Path(folder)
        s,p=put(d,'s',j['sk_seed']),put(d,'p',j['P'])
        vk=put(d,'v',j['pk'])
        if v is None:
            run('key',s,p,d/'key')
            same((d/'key').read_bytes(),vk.read_bytes(),'KeyGen')
            return
        r=put(d,'r',v['sig_hex'])
        m=put(d,'m',v['msg_hex'])
        o=put(d,'o',v['opt_rand'])
        same(run('verify',vk,m,r),'true',f"Verify {v['id']}")
        run('sign',s,p,o,m,d/'sig')
        same((d/'sig').read_bytes(),r.read_bytes(),f"Sign {v['id']}")
with tempfile.TemporaryDirectory() as folder:
    d=Path(folder)
    for v in j['domain_kats']+j['chunk_kats']:
        key=put(d,'key',v['key'])
        inp=put(d,'inp',v['input'] if 'input' in v else bytes(i%251 for i in range(v['msg_len'])))
        ctr=str(int(v['counter_t_hex'],16)) if v.get('mode')=='xof' else 'tree'
        run('hash',key,inp,ctr,d/'out')
        same((d/'out').read_bytes()[:v.get('out_len',32)].hex(),v['output'],v.get('name',v.get('msg_len')))
with cf.ThreadPoolExecutor(4) as executor:
    list(executor.map(end_to_end,[None,*j['vectors']]))
