"""Capture defined Rust symbol bodies from independent ELF and Mach-O builds."""
from pathlib import Path
import hashlib,json,os,re,subprocess as sp
root=Path(__file__).resolve().parents[1]
os.chdir(root)
def out(*args):return sp.check_output(args,text=True)
def ident(b):return hashlib.sha256(b).hexdigest()
meta=json.loads(Path('build/counters.json').read_text())
names=[r[0] for r in meta]
def original():
    files={r:Path('cache/rust',r).read_text() for n,a,r,l,b in meta}
    domains='\n'.join(re.findall(r'const DOM_\w+: u64 = 0x[0-9A-F]+;', '\n'.join(files.values())))
    return '#![no_std]\n'+domains+'\n'+'\n'.join(f'pub const fn {n}({a}) -> u64 {{ {b} }}' for n,a,r,l,b in meta)

def extract(source,target):
    work=Path('build/counter-machine')
    work.mkdir(exist_ok=True)
    file=work/'counter.rs'
    obj=work/'counter.o'
    file.write_text(source.replace('pub const fn','#[unsafe(no_mangle)]\npub const fn'))
    sp.run(['rustc','--edition=2024','--target',target,'-O','--crate-type=lib','--emit=obj',
            file,'-o',obj],check=True)
    def section(name):
        dest=work/'section'
        sp.run(['llvm-objcopy','--dump-section',name+'='+str(dest),obj,work/'copy.o'],check=True)
        return dest.read_bytes()
    if re.search(r'RELOCATION RECORDS FOR \[(?:\.text|__text)',out('llvm-objdump','-r',obj)):
        raise ValueError('unexpected relocation')
    if 'apple' in target:
        data=section('__TEXT,__text')
        symbols=sorted((int(addr,16),name) for addr,name in re.findall(
            r'^(\w+) T _(t_\w+)$',out('llvm-nm','--defined-only',obj),re.M))
        assert symbols[0][0]==0
        functions={name:data[i:j] for (i,name),(j,_) in zip(symbols,symbols[1:]+[(len(data),'')],strict=True)}
    else:
        symbols=re.findall(r'^(\w+) (\w+) T (t_\w+)$',out('llvm-nm','--defined-only','--print-size',obj),re.M)
        functions={}
        for addr,n,name in symbols:
            data=section('.text.'+name)
            assert int(addr,16)==0 and len(data)==int(n,16)
            functions[name]=data
    assert len(symbols)==len(names) and set(functions)==set(names)
    return {n:functions[n].hex() for n in names}

if __name__=='__main__':
    print(out('rustc','--version').strip())
    print(out('llvm-objcopy','--version').splitlines()[0])
    images={}
    for target in ['x86_64-unknown-linux-gnu','aarch64-unknown-linux-gnu','aarch64-apple-darwin']:
        ref=extract(original(),target)
        lowered=extract(Path('generated/counters.rs').read_text(),target)
        assert ref==lowered and all(ref.values())
        body=bytes.fromhex(''.join(ref[n] for n in sorted(ref)))
        print('PASS',target,len(ref),'symbol bodies, original and generated',len(body),'bytes',ident(body))
        arch='darwin' if 'apple' in target else ('arm' if target.startswith('aarch64') else 'x86')
        images[arch]=ref
    different=[n for n in names if images['arm'][n]!=images['darwin'][n]]
    print('Separately checked Arm encodings differing across targets',', '.join(different) or 'none')
    Path('build/counter-bytes.json').write_text(json.dumps(images,indent=2)+'\n')
