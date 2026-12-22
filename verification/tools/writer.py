"""Join the compact key constructors to earlier translations.

Every shared block is removed by exact comparison. Keep both originals
of the public constructor and its loop, including the no-std call graph.
"""
from pathlib import Path
from hashlib import sha256
import sys

hashes = {
    'WriterExports': 'e14ce620ed9b0f721eaccbe857224149a5aa11115a3a9b059431d792d070f92e',
    'WriterTypes': 'e8218dc6764e7bf085b9738447751648f161151d6a0be34f5196a818a177de57',
    'CoreWriterTypes': '93478dedf6cdf1de301f14de7bf9e10b1ac639608f2a573827aadcee9feec3bb',
    'Writer': '244eff10e337b3a3954b29e1e0185abe8a7d0272f71b53e07a4fc69b0070f719',
    'CoreWriter': '9d43cc68204a6fc05f31ea2ff800f5121778ea12cd15b3c4e862c17efde1caf7',
}

def raw(name):
    b=Path('extraction',name+'.raw').read_bytes()
    if name in hashes and sha256(b).hexdigest()!=hashes[name]:
        raise ValueError(f'generated {name} changed')
    return b.decode()

def share(name,*others):
    blocks={b for other in others for b in raw(other).split('\n\n') if b.startswith('/-- ')}
    return '\n\n'.join(b for b in raw(name).split('\n\n') if b not in blocks)

def once(s,old,new):
    if s.count(old)!=1:raise ValueError(old)
    return s.replace(old,new)

def output(name,s,script='writer.py'):
    (Path(sys.argv[1])/('Rust'+name+'.lean')).write_text(f'-- See tools/{script} for imports and closure adapters.\n'+s)

def integrate():
    s=share('WriterExports','Verifier')
    s=once(s,'public import BlincsVerify.Extraction.Types\npublic import BlincsVerify.Extraction.FunsExternal',
             'public import RustVerifier')
    s=once(s,'  t_ht_node layer tree h u','  _root_.blincs_verify.t_ht_node layer tree h u')
    s=once(s,'namespace blincs_verify\n','namespace blincs_verify\nset_option linter.style.nameCheck false\n')
    output('WriterExports',s)
    types=share('WriterTypes','StackTypes','KeysTypes')
    assert types==share('CoreWriterTypes','StackTypes','KeysTypes','CoreRangeTypes')
    types=once(types,'public import Blincs.Extraction.TypesExternal','public import RustStackTypes\npublic import RustKeysTypes')
    output('WriterTypes',types)
    s=share('Writer','Keys','Signer','Stack','Wots')
    other=share('CoreWriter','Keys','Signer','Stack','CoreWots')
    assert s==other
    s=once(s,'\nmodule\n','\n').replace('public import ','import ')
    s=once(s,'import Blincs.Extraction.Types\nimport Blincs.Extraction.FunsExternal\n@[expose] public section',
             'import RustWriterTypes\nimport RustWriterExports\nimport RustBorrow\nimport RustCoreWots')
    s=once(s,'← blincs_verify.__internal.H_L2','← ok blincs_verify.__internal.H_L2')
    # The writer closure captures a mutable reference. Its generated
    # call_mut returns (state, back). Preserve both in the FnMut view.
    closure='compact.CompactSignet.from_seed_with_cache_writer.closure_1.Insts.CoreOpsFunction'
    inst='coreopsfunctionFnMutT0PairUsizeShared0ArrayU816TupleInst'
    for kind,fn in [('FnOnce','call_once'),('FnMut','call_mut')]:
        f=closure+kind+'TupleUsizeUsizeShared2ArrayU816Tuple.'+fn
        old=fn+' :=\n    '+f+'\n    '+inst+'\n}'
        body=('let (v, back) ← '+f+' '+inst+' c args\n    ok ((),back v)' if kind=='FnMut'
              else 'let _ ← '+f+' '+inst+' c args\n    ok ()')
        s=once(s,old,fn+' := fun c args => do\n    '+body+'\n}')
    empty='compact.CompactSignet.from_seed.closure.Insts.CoreOpsFunctionFnMutPairUsizeShared1ArrayU816Tuple.call_mut'
    s=once(s,'call_mut :=\n    '+empty+'\n}',
             'call_mut := fun c args => do\n    let v ← '+empty+' c args\n    ok ((),v)\n}')
    s=once(s,'compact.MerkleStack.push\n','compact.MerkleStack.push_borrow\n')
    output('Writer',s)
    # Keep every transitive caller of the compact engine constructor.
    # Reuse the accessors and closures that have no dispatch dependency.
    prefix=s[:s.index('/-- [blincs::params::L2_LEAVES]')]
    bodies=s.split('\n\n')
    tag='compact.CompactSignet.from_seed_with_cache_writer'
    selected=[b for b in bodies if '\ndef '+tag in b or '\ndef compact.CompactSignet.from_seed\n' in b]
    assert len(selected)==4
    selected.extend(b for b in bodies if '\ndef compact.CompactSignet.from_seed_and_root\n' in b)
    seed,=[b for b in raw('CoreWriter').split('\n\n') if '\ndef params.SecretKey.from_keypair_seed\n' in b]
    seed=once(seed,'← blincs_verify.__internal.KEY_LEN','← ok blincs_verify.__internal.KEY_LEN')
    seed=once(seed,'engine.HashEngine.new sk_seed1 engine.Dispatch.OnCore',
                   'engine.HashEngine.new_core sk_seed1 engine.CompactDispatch.OnCore')
    selected.insert(0,seed)
    assert len(selected)==6
    out=prefix.replace('import RustWriterTypes','import RustWriter')+'\n\n'.join(selected)+'\n\nend blincs\n'
    out=out.replace(tag+'_loop',tag+'_core_loop')
    out=out.replace(tag+'\n',tag+'_core\n')
    out=once(out,'def compact.CompactSignet.from_seed\n','def compact.CompactSignet.from_seed_core\n')
    out=once(out,'one_time.wots_pk_single sk','one_time.wots_pk_single_core sk')
    out=once(out,'engine.HashEngine.new p engine.Dispatch.OnCore',
                 'engine.HashEngine.new_core p engine.CompactDispatch.OnCore')
    out=once(out,'def compact.CompactSignet.from_seed_and_root\n','def compact.CompactSignet.from_seed_and_root_core\n')
    assert out.count('params.SecretKey.from_keypair_seed')==3
    out=out.replace('params.SecretKey.from_keypair_seed','params.SecretKey.from_keypair_seed_core')
    output('CoreWriter',out)

if __name__=='__main__':
    integrate()
