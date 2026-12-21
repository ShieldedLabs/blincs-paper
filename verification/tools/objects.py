"""Compare text of standalone packed objects with unlinked release rlibs.
Compare emitted vs source counter functions with identical rustc flags.
"""
from pathlib import Path
import hashlib, json, subprocess as sp, os, re
os.chdir(Path(__file__).resolve().parents[1])
def call(*a):
    sp.run(a,check=True)
def sha(b):return hashlib.sha256(b).hexdigest()
targets=['x86_64-unknown-linux-gnu','aarch64-unknown-linux-gnu','aarch64-apple-darwin']
cases=[('x86-64_unix',targets[:1],[]),('neon_aarch64',targets[1:],[]),('sme2_aarch64',targets[1:],['-march=armv9-a+sme2'])]
for t in targets:
    call('cargo','build','--manifest-path','cache/rust/Cargo.toml','--workspace','--locked','--release','--target',t)
for part,ts,flags in cases:
    src='blake3_packed_'+part+'.S'
    obj='build/'+part+'.o'
    text='build/'+part+'.bin'
    call('clang','-c','--target='+ts[0],*flags,'cache/core/c/'+src,'-o',obj)
    call('llvm-objcopy','--dump-section','.text='+text,obj)
    b=Path(text).read_bytes()
    if not b: raise ValueError(src)
    for t in ts:
        ar,=Path('cache/rust/target',t,'release/deps').glob('libblake3_servil_core-*.rlib')
        members=sp.check_output(['llvm-ar','t',ar],text=True).splitlines()
        hits=0
        for name in members:
            if not name.endswith('.o'):continue
            data=sp.check_output(['llvm-ar','p',ar,name])
            hits+=data.count(b)
        if hits!=1: raise ValueError((t,src,hits))
        print(t,src,len(b),sha(b),'unique match in object member')

# Compile both sets with identical export attributes and flags. This check
# covers these small standalone functions only, not arbitrary inlining.
meta=json.loads(Path('build/counters.json').read_text())
files={r:Path('cache/rust',r).read_text() for n,a,r,l,b in meta}
dom='\n'.join(re.findall('const DOM_\\w+: u64 = 0x[0-9A-F]+;', '\n'.join(files.values())))
raw='#![no_std]\n'+dom+'\n'+'\n'.join(f'pub const fn {n}({a}) -> u64 {{ {b} }}' for n,a,r,l,b in meta)
for t in targets:
    for source in [raw,Path('build/counters.rs').read_text()]:
        Path('build/counter_test.rs').write_text(source.replace('pub const fn','#[unsafe(no_mangle)]\npub const fn'))
        call('rustc','--edition=2024','--target',t,'-O','--crate-type=lib','--emit=asm',
             'build/counter_test.rs','-o','build/counter.s')
        asm=Path('build/counter.s').read_bytes()
        if source==raw: ref=asm
        elif ref!=asm: raise ValueError('assembly differs on '+t)
    if not all((n+':').encode() in asm for n,*_ in meta): raise ValueError('missing function')
    print(t,'12 counter functions',sha(asm),'identical assembly')
