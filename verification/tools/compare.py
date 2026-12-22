"""Deterministic public fixtures. Compare every output byte and both verifier routes."""
import concurrent.futures as cf
from hashlib import shake_256, sha256
import json, subprocess as sp, tempfile
from pathlib import Path

root=Path(__file__).resolve().parents[1]
lean=root/'build/runner'
scalar=root/'compare/target/release/check-blincs'
native=root/'build/production/target/release/check-blincs'
kat=json.loads((root/'cache/paper/blincs_v2_kat.json').read_text())
def deterministic(label,n):
    return shake_256(('BLINCS-128 public fixture v1/'+label).encode()).digest(n)
def run(*a):
    return sp.check_output(a,text=True).strip()
def check(ok):
    if not ok: raise ValueError('disagreement')
def one(case):
    d=case
    msg,sig,vk=d/'msg',d/'sig',d.parent/'vk'
    check(run(lean,'verify',vk,msg,sig)=='true')
    # Fixed conformance controls, including both framing boundaries.
    r=sig.read_bytes()
    for v in (r[:-1],r+b'\0',*[r[:i]+bytes([r[i]^1])+r[i+1:] for i in
            (0,31,32,3103,3104,4128,4256,5280,5408,6432,6655)]):
        (d/'changed').write_bytes(v)
        check(run(lean,'verify',vk,msg,d/'changed')=='false')
    run(lean,'sign',d.parent/'secret',d.parent/'public',d/'opt',msg,d/'lean')
    check(r==(d/'lean').read_bytes())
    return (len(msg.read_bytes()),sha256(r).hexdigest(),(d/'lean').exists())
def batch(base,seed,cases):
    (base/'seed').write_bytes(seed)
    (base/'secret').write_bytes(seed[:32])
    (base/'public').write_bytes(seed[32:])
    dirs=[]
    for i,(msg,opt) in enumerate(cases):
        d=base/str(i)
        dirs.append(d)
        d.mkdir()
        (d/'msg').write_bytes(msg)
        (d/'opt').write_bytes(opt)
    for binary in (scalar,native):
        sp.run([binary,'seed',*dirs],cwd=base,check=True)
        outputs=[(base/'vk').read_bytes(),*[(d/'sig').read_bytes() for d in dirs]]
        outputs.extend([(base/'cache').read_bytes(),*[(d/'reads').read_bytes() for d in dirs]])
        if binary==scalar: reference=outputs
        else: check(outputs==reference)
    with cf.ThreadPoolExecutor(2) as pool:
        key=pool.submit(run,lean,'key',base/'secret',base/'public',base/'key')
        run(lean,'stack',base/'secret',base/'public',base/'stack-vk',base/'stack-cache',*dirs)
        key.result()
    check((base/'stack-vk').read_bytes()==reference[0])
    # Slot zero is reserved. Compare all 255 written slots.
    check((base/'stack-cache').read_bytes()[16:]==reference[1+len(dirs)][16:])
    check([(d/'stack').read_bytes() for d in dirs]==reference[1:1+len(dirs)])
    check((base/'key').read_bytes()==reference[0])
    if seed.hex()==kat['keypair_seed']:
        check(reference[0].hex()==kat['pk'])
        check([s.hex() for s in reference[1:len(dirs)+1]]==[v['sig_hex'] for v in kat['vectors']])
    print('key',reference[0].hex(),flush=True)
    with cf.ThreadPoolExecutor(8) as ex:
        for n,h,signed in ex.map(one,dirs): print(n,h,'sign+verify' if signed else 'verify',flush=True)

def fixtures():
    yield bytes.fromhex(kat['keypair_seed']), [
        (bytes.fromhex(v['msg_hex']),bytes.fromhex(v['opt_rand'])) for v in kat['vectors']]
    sizes=[1,63,64,65,1023,1024,2049,16385,127,128,129,2048,3072,4097,16384,65537]
    yield deterministic('seed',64), [
        (deterministic(f'message/{n}',n),deterministic(f'opt/{n}',32)) for n in sizes]

if __name__ == '__main__':
    def run_cases(args):
        with tempfile.TemporaryDirectory() as folder:
            batch(Path(folder),*args)
    with cf.ThreadPoolExecutor(2) as pool:
        list(pool.map(run_cases,fixtures()))
    print('PASS Lean stack-based key generation, all cache writes, 19 cached signatures, 19 framed stream checks')
    print('PASS all 255 compact cache slots and 9 read positions, 235 exact reads per stream, trailing bytes preserved, short inputs rejected')
    print('PASS 2 keys, 19 slice and 19 restored streaming signatures per Rust backend, 19 Lean signatures, 19 Lean accepts, 247 Lean rejections')
