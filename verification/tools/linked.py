"""Match standalone packed code and function labels in final test images."""
from pathlib import Path
import hashlib,json,os,re,shutil,subprocess as sp
root=Path(__file__).resolve().parents[1]
os.chdir(root)
arm='aarch64-unknown-linux-musl'
apple='aarch64-apple-darwin'
def run(*argv):
    return sp.check_output(argv,text=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def check(v,reason):
    if not v: raise RuntimeError(reason)

def mach():
    path=Path('build/mach')
    src=path/'src'
    src.mkdir(parents=True,exist_ok=True)
    text=Path('build/production/Cargo.toml').read_text()+'''
[lib]
name = "answer"
crate-type = ["staticlib"]

[profile.release]
panic = "abort"
'''
    (path/'Cargo.toml').write_text(text)
    shutil.copy('compare/production.lock',path/'Cargo.lock')
    shutil.copy('compare/macos.rs',src/'lib.rs')
    kat=json.loads(Path('cache/paper/blincs_v2_kat.json').read_text())
    v=kat['vectors'][-1]
    for tag,field in [('seed',kat['keypair_seed']),('pk',kat['pk']),('msg',v['msg_hex']),
                      ('opt',v['opt_rand']),('sig',v['sig_hex'])]:
        (src/tag).write_bytes(bytes.fromhex(field))
    sp.run(['cargo','build','--manifest-path',path/'Cargo.toml','--locked','--release',
            '--lib','--target',apple],check=True)
    lib=path/'target'/apple/'release/libanswer.a'
    image=path/'libanswer.dylib'
    sp.run(['ld64.lld','-arch','arm64','-platform_version','macos','11.0','11.0','-dylib',
        '-dead_strip','-u','_blincs_known_answer','-exported_symbol','_blincs_known_answer',
        '-undefined','dynamic_lookup','-install_name','@rpath/libanswer.dylib','-o',image,lib],check=True)
    return image

def labels(image,public):
    flags=['-g'] if public else []
    result={}
    for row in run('llvm-nm',*flags,'--defined-only',image).splitlines():
        m=re.fullmatch(r'([a-f0-9]+) [Tt] (_?blake3_servil_\w+)',row)
        if not m:continue
        tag=m[2].removeprefix('_')
        addr=int(m[1],16)
        check(result.setdefault(tag,addr)==addr,'alias addresses differ')
    return result

def inspect(image,parts,is_mach=False):
    print(image,sha(image.read_bytes()))
    sec,attr=('__text','__TEXT,__text') if is_mach else ('.text','.text')
    rows=[r.split() for r in run('llvm-objdump','-h',image).splitlines() if sec in r.split()]
    check(len(rows)==1 and rows[0][-1]=='TEXT','expected unique text section')
    size,vma=[int(s,16) for s in rows[0][2:4]]
    text=Path('build/linked-text.bin')
    sp.run(['llvm-objcopy','--dump-section',attr+'='+str(text),image,'build/linked-copy'],check=True)
    code=text.read_bytes()
    check(len(code)==size,'unexpected section length')
    locations=labels(image,False)
    for part in parts:
        expected=Path('build',part+'.bin').read_bytes()
        check(len(expected)>0 and code.count(expected)==1,part+' missing or not unique')
        base=vma+code.index(expected)
        original=labels(Path('build',part+'.o'),True)
        entries={k for k in original if not k.endswith('_end')}
        check(len(entries)=={'x86-64_unix':45,'neon_aarch64':14,'sme2_aarch64':17}[part],'symbol count')
        for name,addr in original.items():
            check(0<=addr<=len(expected) and locations.get(name)==base+addr,'address of '+name)
        print('PASS',part,len(expected),'bytes at',hex(base),len(entries),'entry labels and',
              len(original)-len(entries),'end labels',sha(expected))
    if is_mach:
        exports=run('llvm-nm','-g','--defined-only',image)
        check(' T _blincs_known_answer' in exports,'missing KAT export')
        print('Darwin link fixture only, unresolved platform imports',', '.join(run('llvm-nm','-u',image).split()))
if __name__=='__main__':
    prod=Path('build/production/target')
    inspect(prod/'release/check-blincs',['x86-64_unix'])
    parts=['neon_aarch64','sme2_aarch64']
    inspect(prod/arm/'release/check-blincs',parts)
    inspect(mach(),parts,True)
