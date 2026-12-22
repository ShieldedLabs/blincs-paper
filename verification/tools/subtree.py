"""Reuse the borrowed writer and link the compact WOTS operations."""
from hashlib import sha256
from writer import raw, share, once, output

def check(name,digest):
    if sha256(raw(name).encode()).hexdigest()!=digest:
        raise ValueError(f'changed extraction for {name}')

def link(s,dependencies):
    s=once(s,'\nmodule\n','\n').replace('public import ','import ')
    return once(s,'import Blincs.Extraction.Types\nimport Blincs.Extraction.FunsExternal\n@[expose] public section',
                '\n'.join('import '+m for m in dependencies.split()))

def borrowed(s,ref):
    # Retain the state returned by call_mut and apply its back function.
    for kind,fn in [('FnOnce','call_once'),('FnMut','call_mut')]:
        f=ref.replace('FnMut',kind)+'.'+fn
        old=fn+' :=\n    '+f+'\n}'
        body=('let (v, back) ← '+f+' c args\n    ok ((),back v)' if kind=='FnMut'
              else 'let _ ← '+f+' c args\n    ok ()')
        s=once(s,old,fn+' := fun c args => do\n    '+body+'\n}')
    return once(s,'compact.MerkleStack.push\n','compact.MerkleStack.push_borrow\n')

if __name__=='__main__':
    check('CoreSub','f4df9bce21bac6ea09b1d56d97d0aeecf6367008416cdf93e5534e04d8d9605d')
    check('CoreSubTypes','21c80a44892e3c53d1adbf9c5146e427c586025c8b2f66152dc993a46ea3c27b')
    ty=share('CoreSubTypes','StackTypes','KeysTypes')
    ty=once(ty,'public import Blincs.Extraction.TypesExternal','public import RustStackTypes\npublic import RustKeysTypes')
    output('CoreSubTypes',ty,'subtree.py')
    s=share('CoreSub','Stack','CoreWots')
    s=link(s,'RustCoreSubTypes RustCoreCapture RustWriterExports RustBorrow')
    s=borrowed(s,'compact.stream_subtree_compact.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeUsizeShared6ArrayU816Tuple')
    s=once(s,'one_time.wots_pk_single sk','one_time.wots_pk_single_core sk')
    output('CoreSub',s,'subtree.py')
