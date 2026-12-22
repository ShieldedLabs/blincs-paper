"""Reproduce narrow adapters to the generated hax/Aeneas modules.
Keep every original extraction alongside the Lean sources for comparison.
"""
from pathlib import Path
from hashlib import sha256
import sys

hashes = {
    'Pair': 'df9f9813497c8de8dd18d1b4c7a8121161a625ee71e32a78e39d1ac5b053eff3',
    'Shape': 'f528503000cf470f6040a67d21f8da00988169d0a59ab9517078bf9b6dd968ac',
    'Selector': '4b99ab020277655317a180c15240717ca1f761720b3ea40d6f1c51f16dcab159',
    'Verifier': 'ab2f2f298ffe6b6c8510c32de81dc2ebee816cffe3f67d218cca600b63f0c39e',
    'Signer': '98b74d7f0080a9952c24df238e1af2fb6418cdc1fd4a049734df8e1f4d908f8d',
}
def adapt(name, out):
    raw=Path('extraction',name+'.raw').read_bytes()
    if sha256(raw).hexdigest() != hashes[name]:
        raise ValueError(f'generated {name} changed')
    s=raw.decode()
    def replace(before,after):
        nonlocal s
        if s.count(before)!=1: raise ValueError(before)
        s=s.replace(before,after)
    base='Blincs' if name=='Signer' else 'BlincsVerify'
    imports={'Pair':'public import HashView\n','Shape':'public import Trailing\npublic import IterBytes\n','Selector':'public import IterMut\n','Signer':'public import RustVerifier\n','Verifier':''}
    replace(f'public import {base}.Extraction.Types\npublic import {base}.Extraction.FunsExternal\n',imports[name])
    if name in ['Selector','Shape']:
        ty,it=('U16','BlincsIter') if name=='Selector' else ('U8','BlincsBytesIter')
        replace(f'''core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next
      (core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT
      Std.{ty}) iter''',f'{it}.next iter')
        replace(f'''core.iter.traits.iterator.Iterator.enumerate.default
      (core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT
      Std.{ty}) im''',f'{it}.enumerate im')
    if name=='Verifier':
        replace('/-- [blincs_verify::__internal::H_L2]',
                'set_option linter.style.nameCheck false in\n/-- [blincs_verify::__internal::H_L2]')
        # Preserve Rust super::H_L2 and disambiguate the re-export in Lean.
        replace('def __internal.H_L2 : Std.Usize := H_L2',
                'def __internal.H_L2 : Std.Usize := _root_.blincs_verify.H_L2')
    if name=='Signer':
        # External constants are modeled as fallible. Import the exact value
        # generated from the verifier crate, lifted to the result type.
        replace('let i ← blincs_verify.__internal.H_L2','let i ← ok blincs_verify.__internal.H_L2')
    (out/('Rust'+name+'.lean')).write_text('-- Imports and model adapters are recorded in tools/adapter.py.\n'+s)
for key in hashes:
    adapt(key,Path(sys.argv[1]))
