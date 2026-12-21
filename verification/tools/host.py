"""Differential host tests. The only effect substitution is public OS input in a test build."""
from pathlib import Path
import hashlib, io, os, subprocess as sp, sys, tarfile, tempfile
from host_inputs import check_inputs,root,public

def prepare(directory,scalar):
    src=directory/'rust'
    tree=sp.check_output(['git','-C',root/'cache/rust','archive','27445c6005f8f8a7702078a77452e01ce71db865'])
    with tarfile.open(fileobj=io.BytesIO(tree)) as archive:
        archive.extractall(src,filter='data')
    with (src/'src/lib.rs').open('ab') as f:f.write((root/'compare/host.rs').read_bytes())
    rng=src/'src/randomness.rs'
    s=rng.read_text()
    origin='#[allow(unsafe_code)]\nfn read_os_randomness()'
    assert s.count(origin)==1
    rng.write_text(s.replace(origin,'#[cfg(not(test))]\n'+origin)+'''
#[cfg(test)]
fn read_os_randomness() -> io::Result<[u8;32]> { crate::public_host::read() }
#[cfg(test)]
pub(crate) fn fixture_count(r:&Randomness) -> u64 {r.state.lock().unwrap().count}
''')
    if scalar:
        with (src/'Cargo.toml').open('a') as f:
            f.write(f'\n[patch.crates-io]\nblake3-servil-core = {{path="{root}/compare/portable"}}\n')
        (src/'Cargo.lock').write_bytes((root/'compare/host-scalar.lock').read_bytes())
    return src

def run(target,scalar,hard,compile_only):
    with tempfile.TemporaryDirectory(dir=root/'build') as temp:
        path=prepare(Path(temp),scalar)
        env={**os.environ,'BLINCS_PUBLIC_HOST':str(public),'CARGO_TARGET_DIR':str(root/'build/host-target')}
        cmd=['cargo','test','--release','--locked','--lib']
        if target:
            host=next(s.split(': ')[1] for s in sp.check_output(['rustc','-vV'],text=True).splitlines() if s.startswith('host: '))
            rust=Path(sp.check_output(['rustc','--print','sysroot'],text=True).strip())
            env['CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER']=str(rust/'lib/rustlib'/host/'bin/rust-lld')
            env['CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_RUNNER']=os.environ.get('QEMU_AARCH64','qemu-aarch64')+' -cpu max'
            cmd+=['--target',target]
        if hard: cmd+=['--features','glitch-hardening']
        if compile_only:cmd+=['--no-run']
        cmd+=['public_host::agreement','--','--exact']
        out=sp.check_output(cmd,cwd=path,env=env,text=True)
        if compile_only:return
        assert '1 passed' in out
        print('PASS',target or 'native','scalar' if scalar else 'Servil','hardened' if hard else 'standard',
              '3 keys, 98301 nodes, 30 slice and 30 streamed fixtures, 11 paired ratchet runs, 22 producer errors',flush=True)

if __name__=='__main__':
    os.chdir(root)
    dry='--compile-only' in sys.argv
    if not dry:check_inputs()
    arm='--arm' in sys.argv
    target='aarch64-unknown-linux-musl' if arm else None
    for scalar in ([False] if arm else [False,True]):
        for hard in [False,True]:
            run(target,scalar,hard,dry)
    if not dry:
        check_inputs()
        print('PASS public trace outputs and all recorded state transitions matched Lean')
