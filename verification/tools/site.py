"""Build a static proof explorer from the official Lean environment export."""
from pathlib import Path
import json,re,shutil,subprocess as sp,sys,hashlib
out=Path(sys.argv[1]);out.mkdir(exist_ok=True,parents=True)
def head(path='.'):return sp.check_output(['git','-C',path,'rev-parse','HEAD'],text=True).strip()
rev=head()
repos={k:'https://github.com/'+repo+'/blob/'+(rev if k=='ours' else head('cache/'+k))+'/' for k,repo in {
'ours':'ShieldedLabs/blincs-paper','paper':'servil-software-factory/blincs-paper',
'rust':'servil-software-factory/blincs','core':'servil-software-factory/BLAKE3'}.items()}
src=repos['ours']+'verification/'
sources={'Spec':repos['paper']+'BLINCS_SPEC.tex','Reduction':repos['paper']+'BLINCS_SECURITY_REDUCTION.tex',
'Capped':repos['paper']+'lean/SlincsV2Capped.lean','Verify':repos['rust']+'crates/blincs-verify/src/lib.rs',
'Security':repos['rust']+'SECURITY.md','Core':repos['core']+'QUALITY.md',
'Hash':src+'src/BlincsHash.lean','Objects':src+'tools/objects.py','Check':src+'tools/check.sh',
'Native':src+'tools/native.sh','Reader':src+'tools/counters.py','Printer':src+'tools/EmitCounters.lean',
'Trailing':src+'extraction/Trailing.lean','ByteIter':src+'extraction/IterBytes.lean',
'Throughput':repos['core']+'src/throughput.rs','TreeView':src+'extraction/TreeView.lean',
'Read16':src+'extraction/HaxReads.lean','Wire16':src+'extraction/HaxHtWire.lean',
'Ct':repos['core']+'src/ct.rs','HashType':repos['core']+'src/lib.rs',
'EqDecode':src+'src/BlincsEqDecode.lean','EqModel':src+'src/BlincsEquality.lean',
'Nodes':src+'extraction/IterNodes.lean','StackDriver':src+'extraction/HaxStackDrive.lean',
'StackTop':src+'extraction/HaxStackTop.lean','StackSpec':src+'extraction/HaxStackRule.lean',
'FSignAdapter':src+'tools/core_fors.py','FSignProof':src+'extraction/HaxFSignWire.lean',
'FSignRecord':src+'extraction/HaxFSignRecord.lean','FSignLoop':src+'extraction/HaxFSignQuads.lean',
'SubAdapter':src+'tools/subtree.py',
'SubProof':src+'extraction/HaxSubPaper.lean','SubLoop':src+'extraction/HaxSubLoop.lean',
'TopAdapter':src+'tools/stream_top.py','StreamDriver':src+'extraction/HaxTopRun.lean',
'StreamWire':src+'extraction/HaxTopWire.lean','HostAPI':repos['rust']+'src/lib.rs',
'StreamGame':src+'extraction/HaxTopGame.lean','StreamFrame':src+'extraction/HaxTopWrapper.lean',
'SinkModel':src+'extraction/MessageView.lean','Producer':src+'extraction/HaxMsgProducer.lean',
'MsgAdapter':src+'tools/message.py','MsgCount':src+'extraction/HaxMsgCount.lean',
'MsgResult':src+'extraction/HaxMsgResult.lean','Recheck':src+'extraction/HaxMsgLoop.lean',
'Flow':src+'extraction/Flow.lean','FlowFors':src+'extraction/FlowFors.lean',
'FlowTop':src+'extraction/FlowStreamTop.lean','Expand':src+'tools/expand.py',
'ForsProof':src+'extraction/HaxFors.lean','ForsAdapter':src+'tools/fors.py',
'RequestProof':src+'extraction/HaxRequests.lean','LayerProof':src+'extraction/HaxLayer.lean',
'LayerAdapter':src+'tools/stream_layer.py','LayerWire':src+'extraction/HaxLayerWire.lean',
'LLBC':src+'tools/llbc.py','ChunkAdapter':src+'tools/chunk.py',
'ChunkProof':src+'extraction/HaxChunk.lean','WordIter':src+'extraction/IterWord.lean',
'CaptureAdapter':src+'tools/capture_sign.py','CaptureProof':src+'extraction/HaxCapture.lean',
'CaptureRead':src+'extraction/HaxCaptureRead.lean','Coding':repos['rust']+'src/coding.rs',
'WriterAdapter':src+'tools/writer.py','BorrowAdapter':src+'tools/borrow.py',
'BorrowProof':src+'extraction/HaxBorrow.lean','WriterProof':src+'extraction/HaxWriterKey.lean',
'WriterLoop':src+'extraction/HaxWriterLoop.lean','Restore':src+'extraction/HaxRestore.lean',
'ChainModel':src+'extraction/ChainView.lean','ChainStep':src+'extraction/HaxWotsStep.lean',
'RangeModel':src+'extraction/RangeView.lean','Tile':repos['rust']+'src/one_time.rs',
'FewTime':repos['rust']+'src/few_time.rs','RangeCalls':src+'extraction/HaxRangeUse.lean',
'KeyView':src+'extraction/KeyView.lean','SeedProof':src+'extraction/HaxKeySplit.lean',
'IdProof':src+'extraction/HaxIdBytes.lean',
'HashView':src+'extraction/HashView.lean','Compare':src+'tools/comparison.py',
'Machine':src+'src/BlincsMachine.lean','Decode':src+'src/BlincsDecode.lean','Symbols':src+'tools/capture.py',
'Link':src+'tools/linked.py','Adapt':src+'tools/adapter.py','Iter':src+'extraction/IterMut.lean','Extractor':src+'tools/extract.sh',
'Direct':src+'tools/hax.sh','Tests':src+'tools/rust.sh','Diff':src+'tools/compare.py'}
for name,file in zip(['Key','Compact','RNG','Content','Params','Engine'],['lib','compact','randomness','content','params','engine']):
    sources[name]=repos['rust']+'src/'+file+'.rs'
def link(mod):
    if mod in extra:return src+'extraction/'+mod+'.lean'
    if mod.startswith('Blincs'):return src+('generated/' if mod in ['BlincsRust','BlincsObject','BlincsEqObject'] else 'src/')+mod+'.lean'
    if mod=='Blake3':return repos['core']+'c2sp/BLAKE3/Blake3.lean'
    if mod in ['Term','Generic','Sound','Bridge']:return repos['core']+'tools/verify/lean/'+mod+'.lean'
    return repos['paper']+'lean/'+mod+'.lean'
def write(name,ob):
    (out/name).write_text(json.dumps(ob,ensure_ascii=False,separators=(',',':')))
extra=dict(line.split() for line in Path('extraction/modules').read_text().splitlines())
ds={}
for file in ['declarations','hax-declarations']:
    for d in map(json.loads,Path('build/'+file+'.jsonl').read_text().splitlines()):
        # Lean can independently generate the same simplifier lemma for
        # an imported constant. Keep it once only when every field agrees.
        if d['id'] in ds:
            assert d['start']==0 and re.search(r'\.(?:congr_simp|eq_\d+)$',d['id']),d['id']
            assert {**ds[d['id']],'module':d['module']}==d,d['id']
            continue
        ds[d['id']]=d
modules=sorted({d['module'] for d in ds.values()})
checks={}
for m in modules:
    for name,ax in re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", Path('logs',m+'.log').read_text(),re.M):
        assert name in ds and ds[name]['module']==m,(name,m)
        assert name not in checks, name
        checks[name]=re.sub(r'\s+',' ',ax)
print('declarations, named checks, modules',len(ds),len(checks),len(modules))
counts={mod:int(n) for mod,n in (line.split() for line in Path('tools/modules').read_text().splitlines())}
counts.update({k:int(v) for k,v in extra.items()})
assert set(modules)==set(counts),set(modules)^set(counts)
assert all(sum(ds[name]['module']==m for name in checks)==counts[m] for m in modules)
for name,d in ds.items():
    if name in checks:
        d['axioms']=checks[name]
        assert d['statement'] and d['start'],name
    for field in ('type','value'):
        d[field]=sorted(set(d[field])&ds.keys()-{name})
    d['value']=[x for x in d['value'] if x not in d['type']]
audit=[]
for l in Path('site/audit.txt').read_text().splitlines():
    if '|' not in l: group=l;continue
    i,t,c,links,decl=l.split('|')
    assert decl in ds,decl
    refs={x:sources[x.split(':')[0]]+'#L'+x.split(':')[1] for x in links.split(',')}
    audit.append(dict(id=i,title=t,group=group,check=c,refs=refs,decl=decl))
write('audit.json',audit)
labels=['WOTS-MT antichain and unranking','QuadFold with 16 or 64 inputs','Merkle authentication','Chain suffixes and constant sums','Twelve counter domains','Three-layer correctness','Slice capacity and heap layout','Binomial expectation','FORS rational certificates','Public seed setup','TriFold sibling parameters','Three tree transitions','Lazy and full signing','Top-down layer extraction','Three-layer terminal game','Canonical wire codecs','Byte-level verifier','Non-vacuity checks','Comparative four-game result','Finite sums and sharpness','Early reduction wrappers','Terminal wrappers and budgets','Finite multi-user decomposition','Terminal event partition','Product sampling and caches','Adaptive views and resampling','Capped multi-user bound','Multinomial coverage','CNS and byte games','One- and two-user seed caps','Registration and indexed targets','Structural calls and setup']
groups=[]
for lineno,l in enumerate(Path('cache/paper/BLINCS_SECURITY_REDUCTION.tex').read_text().splitlines(),1):
    if not (hit:=re.search(r'label\{mech:(M\d+)\}',l)):continue
    g=dict(id=hit[1],title=labels[len(groups)],line=lineno,lean=[],hol=[])
    for typ,f,n,x in re.findall(r'\\([lh])link\{([^{}]*)\}\{(\d+)\}\{([^{}]*)\}',l):
        x=x.replace('\\_','_')
        if typ=='h':
            g['hol'].append([x,repos['paper']+f'lean/{f}#L{n}'])
        else:
            candidates=[k for k,d in ds.items() if d['module']+'.lean'==f and k.split('.')[-1]==x]
            if not candidates:
                candidates=[k for k,d in ds.items() if d['module']+'.lean'==f and d['start']==int(n)]
            assert candidates,(f,n,x)
            g['lean'].append(candidates[0])
    assert g['lean'],g
    groups.append(g)
assert len(groups)==32
rust=[]
for name in ['Selector','Shape','Signer','Verifier','Pair','Tree','Quad','Keys','Range','CoreRange','Stack','Wots','CoreWots','Writer','CoreWriter','CoreCapture','Chunk','StreamLayer','Fors','Message','StreamTop','VerifyID','Wrapper','CoreSub','CoreFors']:
    raw=Path('extraction',name+'.raw').read_text()
    for path,first,last in re.findall(r"Source: '([^']*)', lines (\d+):\d+-(\d+):\d+",raw):
        text=Path('cache/rust',path).read_text().splitlines()[int(first)-1]
        if not (match:=re.search(r'fn (\w+)(?:<[^>]*>)?\(',text)):continue
        sig=match[1]
        writer=name in ('Writer','CoreWriter')
        if writer and sig not in ('from_keypair_seed','from_seed','from_seed_with_cache_writer',
                                  'from_seed_and_root','seed','id'):continue
        key='blincs.params.' if name=='Signer' else 'blincs_verify.'
        decl=key+sig
        proof='Blincs.Direct.'+sig+'_correct'
        if name=='CoreFors':
            ident={
                'fors_sign_compact':('fors_sign_compact','few_time.fors_sign_compact','fors_sign_compact_correct'),
                'fold_fors_quad':('few_time.fold_fors_quad','few_time.fold_fors_quad','signer_fold_all'),
                'engine':('SignetId.engine','SignetId.engine','signer_engine'),
                'hasher':('HashEngine.hasher','engine.HashEngine.impl.hasher','signer_hasher')
            }
            if sig not in ident:continue
            sig,body,check=ident[sig]
            decl='blincs.'+body
            proof='Blincs.Direct.'+check
        if name=='CoreSub':
            if sig!='stream_subtree_compact':continue
            decl='blincs.compact.'+sig
        if name=='StreamTop':
            if sig not in ('split','verify_streaming'):continue
            sig='SignetId.'+sig
            decl='blincs_verify.'+sig
        if name=='Wrapper':
            assert sig=='verify_streaming'
            sig=decl='blincs.SignetId.verify_streaming'
            proof='Blincs.Direct.host_verify_streaming_correct'
        if name=='VerifyID':
            proof='Blincs.Direct.verifier_'+sig
            sig=decl='blincs_verify.SignetId.'+sig
        if name=='Message':
            if sig in ('push','update'):
                proof='Blincs.Direct.sink_'+sig+'_correct'
                sig='Sink.'+sig
            elif sig.startswith('hash_message_with'):
                if int(first)>1000:
                    if sig=='hash_message_with':proof='Blincs.Direct.export_hash_correct'
                    sig='__internal.'+sig
            else:continue
            decl='blincs_verify.'+sig
        if name=='Fors' and sig!='stream_fors':continue
        if name=='StreamLayer' and sig!='stream_wots_layer':continue
        if name=='Chunk' and sig!='verify_wots_chunk16':continue
        if name=='CoreCapture':
            if sig not in ('wots_sign_capture_single','wots_mt_unrank'):continue
            decl='blincs.one_time.'+sig
            if sig=='wots_mt_unrank':
                sig='coding.wots_mt_unrank'
                decl='blincs.'+sig
                proof='Blincs.Direct.compact_digits'
        elif writer:
            if sig=='from_keypair_seed':
                decl='blincs.params.SecretKey.'+sig
            else:
                group='compact.CompactSignet'
                accessor=sig in ('seed','id')
                decl='blincs.'+group+('.impl.' if accessor else '.')+sig
                if accessor:proof='Blincs.Direct.compact_'+sig+'_correct'
                sig='CompactSignet.'+sig
        elif name in ('Keys','Range','CoreRange','Stack','Wots','CoreWots'):
            group={'src/engine.rs':'engine.HashEngine','src/one_time.rs':'one_time','src/lib.rs':'SignetId','src/compact.rs':'compact.MerkleStack',
                   'src/params.rs':{'from_keypair_seed':'params.SecretKey',
                     'derive_k_salt':'params.SecretKey','from_j':'params.HtCoords'}.get(sig,'params')}[path]
            if sig in ('fill_dual_prf','fors_prf_range','wots_prf_range'):group='params.SecretKey'
            decl='blincs.'+group+'.'+sig
            if group=='compact.MerkleStack':
                if sig=='root':decl='blincs.compact.MerkleStack.impl.root'
                if sig!='push':proof='Blincs.Direct.stack_'+sig+'_correct'
            if sig=='compress_at_n':proof='Blincs.Direct.engine_compress_at_n_correct'
            if sig in ('new','p','root','compress_at','from_bytes','as_bytes','from_parts','compress_at_n','push'):
                sig=group.split('.')[-1]+'.'+sig
        repeated=[r for r in rust if r['name']==sig]
        if repeated:
            assert (writer or name in ('Tree','Quad') and sig in ('t_ht_node','t_fors_quad','order_pair','compress_at_n')
                    or name in ('Wots','CoreWots') and sig in ('HashEngine.new','HashEngine.compress_at',
                        'HashEngine.compress_at_n','compress_counter_range_empty_32','fill_dual_prf','t_wots_prf','wots_prf_range')
                    or name=='CoreWots' and sig in ('compress_many','compress_chains_16_strided','wots_pk_single')
                    or name=='Stack' and sig=='HashEngine.compress_at'
                    or name=='Keys' and sig in ('t_sk_prf','t_kdf_salt')
                    or name in ('Range','CoreRange') and sig in ('HashEngine.new','t_fors_prf','t_wots_prf')
                    or name=='CoreRange' and sig in ('fill_dual_prf','fors_prf_range','wots_prf_range',
                                                    'compress_counter_range_empty_32'))
            assert repeated[0]['body']==decl
            assert repeated[0]['url']==repos['rust']+path+'#L'+first+'-L'+last
            if name=='CoreWriter' and not sig in ('CompactSignet.seed','CompactSignet.id'):
                variant=decl+'_core'
                check=proof.removesuffix('_correct')+'_core_correct'
                assert variant in ds and ds[variant]['module']=='RustCoreWriter'
                assert check in checks and variant in ds[check]['type']
                repeated[0].update(coreBody=variant,coreProof=check,coreFile=name)
            if name=='CoreWots' and sig=='wots_pk_single':
                variant=decl+'_core'
                check='Blincs.Direct.wots_pk_single_core_correct'
                assert variant in ds and ds[variant]['module']=='RustCoreWots'
                assert check in checks and variant in ds[check]['type']
                repeated[0].update(coreBody=variant,coreProof=check)
            if name=='CoreRange':
                variant=decl+'_core'
                if sig in ('HashEngine.new','fill_dual_prf','fors_prf_range','wots_prf_range'):
                    assert variant in ds and ds[variant]['module']=='RustCoreRange'
                    check='Blincs.Direct.new_core_correct' if sig=='HashEngine.new' else proof
                    assert check in checks and variant in ds[check]['type']
                    repeated[0].update(coreBody=variant,coreProof=check)
            continue
        assert decl in ds,decl
        assert proof in checks,proof
        rust.append(dict(name=sig,body=decl,proof=proof,file=name,url=repos['rust']+path+'#L'+first+'-L'+last))
assert len(rust)==len(set(f['name'] for f in rust))==78
assert sum('coreBody' in f for f in rust)==9
blobs=json.loads(Path('generated/counter-bytes.json').read_text())
comparison=json.loads(Path('generated/comparison.json').read_text())
for r in rust:
    equality=r['name'] in ('ct_eq_16','ct_eq_32','ct_eq_48')
    if not (equality or r['name'].startswith('t_')):continue
    r['targets']=[]
    for arch,label in [('x86','x86-64 Linux'),('arm','AArch64 Linux'),('darwin','Apple Silicon')]:
        if equality:
            isa='x86' if arch=='x86' else 'arm'
            obj='Blincs.Equality.'+arch
            program='Blincs.Equality.'+isa+'Program'
            proof='Blincs.Direct.'+arch+'_compare'
            assert proof in checks and obj+'_decode' in checks and obj+'_comparison' in checks and program in ds
            r['targets'].append(dict(target=label,proof=proof,obj=obj,program=program,hex=comparison[arch]))
            continue
        key=arch+'_'+r['name']
        proof='Blincs.Direct.'+key+'_hax'
        obj='Blincs.Machine.'+key
        assert proof in checks and obj in checks and obj+'_decode' in ds
        r['targets'].append(dict(target=label,proof=proof,obj=obj,hex=blobs[arch][r['name']]))
write('proofs.json',dict(declarations=list(ds.values()),rust=rust,modules={m:link(m) for m in modules},
    paper=groups,checks=list(checks),repos=repos,revision=rev))
for f in ['index.html','app.js','style.css','mark.svg']:
    if Path('site',f).exists():shutil.copy('site/'+f,out)
