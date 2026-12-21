"""Execute the production compact harness on AArch64 Linux under QEMU user mode.
Run after the comparison build, with the rustup aarch64-unknown-linux-musl target.
"""
from pathlib import Path
from hashlib import sha256
import json, os, subprocess as sp, tempfile

base=Path(__file__).resolve().parents[1]
os.chdir(base)
qemu=os.environ.get('QEMU_AARCH64','qemu-aarch64')
target='aarch64-unknown-linux-musl'
sysroot=Path(sp.check_output(['rustc','--print','sysroot'],text=True).strip())
host=next(s.split(': ')[1] for s in sp.check_output(['rustc','-vV'],text=True).splitlines() if s.startswith('host: '))
os.environ['CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER']=str(sysroot/'lib/rustlib'/host/'bin/rust-lld')
prod=base/'build/production'
assert (prod/'src/main.rs').read_bytes()==(base/'compare/src/main.rs').read_bytes()
sp.run(['cargo','build','--manifest-path',prod/'Cargo.toml','--release','--locked','--target',target],check=True)
native=prod/'target/release/check-blincs'
arm=prod/'target'/target/'release/check-blincs'
print(sp.check_output([qemu,'--version'],text=True).splitlines()[0],flush=True)
print(target,sha256(arm.read_bytes()).hexdigest(),'cpu=max',flush=True)
kat=json.loads(Path('cache/paper/blincs_v2_kat.json').read_text())
with tempfile.TemporaryDirectory() as d:
    root=Path(d)
    (root/'seed').write_bytes(bytes.fromhex(kat['keypair_seed']))
    dirs=[]
    for i,v in enumerate(kat['vectors']):
        case=root/str(i)
        case.mkdir()
        (case/'opt').write_bytes(bytes.fromhex(v['opt_rand']))
        (case/'msg').write_bytes(bytes.fromhex(v['msg_hex']))
        dirs.append(case)
    results=[]
    for command in [[native],[qemu,'-cpu','max',arm]]:
        sp.run([*command,'seed',*dirs],cwd=root,check=True)
        result=[(root/'vk').read_bytes(),(root/'cache').read_bytes()]
        assert result[0].hex()==kat['pk']
        for case,v in zip(dirs,kat['vectors'],strict=True):
            sig=(case/'sig').read_bytes()
            assert sig.hex()==v['sig_hex']
            result.extend([sig,(case/'reads').read_bytes()])
        results.append(result)
        print('PASS',command[-1].name, '3 vectors, both compact signing routes, both verification routes',flush=True)
    assert results[0]==results[1]
    print('PASS x86-64 Linux vs emulated AArch64 Linux, key, full compact cache, signatures and read positions')
