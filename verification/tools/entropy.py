"""Differential tests of the two ratchet keys, count, outputs and terminal stop."""
from pathlib import Path
import hashlib, os, subprocess as sp, tempfile, tarfile, io
base=Path(__file__).resolve().parents[1]
os.chdir(base)
def fixture(index, n):
    return hashlib.shake_256(f'BLINCS public ratchet v1/{index}'.encode()).digest(n)

with tempfile.TemporaryDirectory(dir=base/'build') as folder:
    path=Path(folder)
    src=path/'rust'
    dest=path/'public'
    dest.mkdir()
    rust='27445c6005f8f8a7702078a77452e01ce71db865'
    tree=sp.check_output(['git','-C','cache/rust','archive',rust])
    with tarfile.open(fileobj=io.BytesIO(tree)) as archive:
        archive.extractall(src,filter='data')
    with (src/'src/randomness.rs').open('ab') as f:
        f.write(Path('compare/ratchet.rs').read_bytes())
    max64=2**64-1
    cases=[(0,1024),(254,4),(65534,4),(2**32-2,4),(2**63-2,4),(max64-2,4),
           (max64,1),(max64,1),(max64,1)]
    for i,(start,n) in enumerate(cases):
        buf=bytearray(start.to_bytes(8,'little')+fixture(f'{i}/state',64))
        for j in range(n):
            tag=(i+j)%3 if i else fixture(f'choice/{j}',1)[0]%3
            buf.append(tag)
            buf+=fixture(f'{i}/{j}',64)
        (dest/f'{i}.in').write_bytes(buf)
    cmd=['cargo','test','--locked','--lib','randomness::public_trace','--','--exact']
    log=sp.check_output(cmd,cwd=src,env={**os.environ,'BLINCS_PUBLIC_TRACE':str(dest),
       'CARGO_TARGET_DIR':str(base/'build/ratchet-test')},text=True)
    if '1 passed' not in log: raise RuntimeError(log)
    for i,(start,n) in enumerate(cases):
        p=dest/f'{i}.in'
        sp.run(['build/ratchet',p,p.with_suffix('.lean')],check=True)
        got=p.with_suffix('.lean').read_bytes()
        assert got and got==p.with_suffix('.rust').read_bytes(),i
        passed=min(max64-start,n)
        print(f'PASS start={start} draws={passed} exhausted={n>passed} transcript-sha256={hashlib.sha256(got).hexdigest()}')
    print('PASS', sum(min(max64-start,n) for start,n in cases),
          'state transitions and',sum(max64-start<n for start,n in cases),
          'counter exhaustion checks, synthetic public inputs only')
