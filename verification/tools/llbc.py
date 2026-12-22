"""Translate the pinned verifier through Charon and Aeneas.

Use the same cargo settings as 'cargo hax into -v lean'. Request an
unshared JSON tree so that local references and uses can be compared
directly. The resulting Funs file is pinned separately from this program.
"""
import copy
import itertools
import json
import os
from pathlib import Path
import subprocess as sp
import sys

root=Path(__file__).resolve().parents[1]
cache=Path(os.environ.get('XDG_CACHE_HOME',Path.home()/'.cache'))/'hax/tools'
charon=cache/'charon/nightly-2026.12.03/charon'
aeneas=cache/'aeneas/build-cfd79c8/aeneas'

def tag(s):
    k=s['kind']
    return k if type(k)==str else next(iter(k))

def nodes(o):
    if isinstance(o,dict):
        yield o
        for v in o.values():yield from nodes(v)
    elif isinstance(o,list):
        for v in o:yield from nodes(v)

def blocks(body):
    for node in nodes(body):
        if 'statements' in node:yield node

def end_indices(d,f,ids):
    """Set StorageDead immediately after a temporary's only dereference.

    Check the complete function including other branches. The only two
    occurrences of each reference as a place must be its definition
    and the read or write immediately after that definition. Earlier
    cleanup changes no call or assignment and the reference cannot escape.
    """
    body=f['body']['Structured']['body']
    original=copy.deepcopy(body)
    seq=itertools.count(100000)
    assert all(t['id']<100000 for b in blocks(body) for t in b['statements'])
    refs={i:0 for i in ids}
    for o in nodes(body):
        if o.get('Local') in refs:refs[o['Local']]+=1
    assert set(refs.values())=={2},refs
    seen=set()
    for b in list(blocks(body)):
        xs=b['statements']
        for k in reversed(range(len(xs))):
            if tag(xs[k])!='StorageLive':continue
            i=xs[k]['kind']['StorageLive']
            if i not in refs:continue
            assert i not in seen
            seen.add(i)
            call=xs[k+1]['kind']['Call']
            ref=call['dest']
            assert ref['kind']=={'Local':i}
            region,ty,mut=ref['ty']['Untagged']['Ref']
            assert region=='Erased' and mut in ['Shared','Mut']
            assert all('Ref' not in o for o in nodes(ty))
            fun=call['call']['func']['Regular']['kind']['Fun']
            name=d['translated']['fun_decls'][fun]['item_meta']['name'][-1]['Ident'][0]
            lhs,rhs=xs[k+2]['kind']['Assign']
            access={'kind':{'Projection':[ref,'Deref']},'ty':ty}
            if mut=='Mut':
                assert name=='index_mut' and lhs==access
            else:
                assert name=='index' and rhs['Use'][0]['Copy'][0]==access
            xs.insert(k+3,dict(span=xs[k+2]['span'],id=next(seq),kind={'StorageDead':i},comments_before=[]))
            print('End index reference',i,name,'after assignment',xs[k+2]['id'])
    assert seen==set(ids)
    erased=copy.deepcopy(body)
    for b in blocks(erased):
        b['statements']=[s for s in b['statements'] if s['id']<100000]
    assert original==erased

def extract(name,repo,out):
    core=['clone::Clone::clone_from','cmp::PartialEq::ne',
          *('cmp::PartialOrd::'+x for x in ['lt','le','gt','ge']),
          *('iter::range::Step::'+x for x in ['forward','forward_unchecked','backward','backward_unchecked']),
          'ops::range::RangeBounds::contains']
    entry={'Chunk':'verify_wots_chunk16','Fors':'stream_fors',
           'StreamTop':'SignetId::verify_streaming'}[name]
    out.mkdir(parents=True,exist_ok=True)
    src=out/'input.llbc'
    path=out/'blincs_verify.llbc'
    args=[charon,'cargo','--preset=aeneas','--dest-file',src,
          '--rustc-arg=--cfg=hax_compilation','--rustc-arg=--cfg=hax_backend_lean']
    for label in core:args.extend(['--start-from','core::'+label])
    args.extend(['--no-dedup-serialized-ast','--start-from','blincs_verify::'+entry])
    if name=='StreamTop':
        for fn in ['stream_fors','stream_wots_layer','stream_ht_path','hash_message_with']:
            args.extend(['--opaque','blincs_verify::'+fn])
    args.extend(['--','-Zhost-config','-Ztarget-applies-to-host','--config',
                 'host.rustflags=["--cfg","hax","--cfg","hax_backend_lean","--cfg","anodized_hax"]'])
    sp.run(args,cwd=repo/'crates/blincs-verify',check=True,
           env=dict(os.environ,RUSTUP_TOOLCHAIN='nightly-2026-11-25'))
    d=json.loads(src.read_text())
    assert not d['has_errors'] and d['charon_version']=='0.1.333'
    f=d['translated']['fun_decls'][12]
    assert f['item_meta']['name'][-1]['Ident']==[entry.split('::')[-1],0]
    if name=='Chunk':end_indices(d,f,[162,164,166,168,170,172,174])
    else:
        from expand import unroll
        cert=unroll(name,f)
        assert cert==(root/'extraction'/('Flow'+name+'.lean')).read_text()
    path.write_text(json.dumps(d,separators=(',',':')))
    sp.run([aeneas,'-backend','lean','-core-models-lib','-split-files','-specs','hax',
            path,'-dest',out,'-subdir','BlincsVerify/Extraction','-abort-on-error'],check=True)
    target=out/'BlincsVerify/Extraction/Funs.lean'
    assert target.read_bytes()==(root/'extraction'/(name+'.raw')).read_bytes()
    if name!='Chunk':
        types='TreeTypes.raw' if name=='Fors' else 'StreamTopTypes.raw'
        assert target.with_name('Types.lean').read_bytes()==(root/'extraction'/types).read_bytes()

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Python assertions must be enabled')
    extract(sys.argv[1],Path(sys.argv[2]).resolve(),Path(sys.argv[3]).resolve())
