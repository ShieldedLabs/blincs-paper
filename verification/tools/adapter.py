"""Reproduce narrow adapters to the generated hax/Aeneas modules.
Keep every original extraction alongside the Lean sources for comparison.
"""
from pathlib import Path
from hashlib import sha256
import sys

hashes = {
    'WotsExports': '53db5284d8db0cb595f77e813d3c8163c65b09001b398dbc6feffbb87f4ef29f',
    'Wots': 'f60b2cb8795341242541215a621034dd09eaf955e698e27fd05ff0438c0e53cf',
    'CoreWots': 'ee838a6adc5b6da8552fba0889efb2fca4519f313bd3f9ae5a9c5c99cfcdc2b1',
    'Stack': 'bbfe1c13292cb2264812c9737b5c53cd40cd9a1414e0ac940a40e1c0e141a9d8',
    'StackTypes': '69072921a54f80cbdd73990b3841091857703a9fc0f481a0f465f6889c6e88ac',
    'Range': '12ed1edcf32736e0dc57cedf0e21c5cbd3c5c8a21a2f7a26399f03641c44095f',
    'RangeTypes': '7aeffd271dbb1395d6552ff98add1d2f55ae5864e27bdf910756f0ee1a7228d0',
    'CoreRange': '85220ad679dd23115a6faaed686708b29ea437ef5791b4b66e829da3f2297c15',
    'CoreRangeTypes': 'defc9989cddd5fa47fd8a647e680356ba752cf99e5cca69ec69a66559f1c9531',
    'Keys': '353560810a31f0e217c1448784a4bd162bd3c5ffa2052c3b3e36038c4568b321',
    'KeysTypes': '51ae94aa61d90c353c69a5678f862dc6f0306a31ccc35038eda8cc4726cd708e',
    'Exports': '85d46f128356f581f2f87a6b25b74832a21d2c0e1f6062bf73bc9eea1abf4108',
    'TreeTypes': '55caf92642b4b71e35e7b719efe9c1503c1d6165ede6eb174a936c8e6536ad5f',
    'Tree': '36fe1946a65ea0c54873cbc15a87ce538dcde0f1ef678612c48a24c784be9397',
    'Quad': '011d1c8b16dd01050f708ffd239f736f09771364ea861de7f77f876995770903',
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
    base='Blincs' if name in ('Signer','Wots','CoreWots','Keys','KeysTypes','Stack','StackTypes','Range','RangeTypes','CoreRange','CoreRangeTypes') else 'BlincsVerify'
    imports={'Pair':'public import HashView\n','Shape':'public import Trailing\npublic import IterBytes\n','Selector':'public import IterMut\n','Signer':'public import RustVerifier\n','Verifier':''}
    imports.update(Tree='public import RustTreeTypes\npublic import TreeView\npublic import RustPair\npublic import RustVerifier\n',
                   Quad='public import RustTree\n')
    imports.update(Exports='public import RustPair\npublic import RustSelector\n',
                   Keys='public import KeyView\npublic import RustKeysTypes\npublic import RustExports\npublic import RustSigner\n')
    imports.update(Range='public import RustKeys\npublic import RangeView\n',
                   CoreRange='public import RustRange\npublic import RustCoreRangeTypes\n')
    imports['WotsExports']='public import RustVerifier\n'
    imports['Wots']='public import RustStack\npublic import RustRange\npublic import ChainView\npublic import RustWotsExports\n'
    imports['CoreWots']='public import RustWots\npublic import RustCoreRange\n'
    imports['Stack']='public import RustKeys\npublic import IterNodes\npublic import RustStackTypes\n'
    if name.endswith('Types'):
        replace(f'public import {base}.Extraction.TypesExternal\n',
                'public import TreeView\n' if name=='KeysTypes' else '')
    else:
        replace(f'public import {base}.Extraction.Types\npublic import {base}.Extraction.FunsExternal\n',imports[name])
    if name in ('Range','RangeTypes','CoreRange','CoreRangeTypes','Stack','StackTypes','Wots','CoreWots'):
        # Require complete byte-identical definitions before sharing a type
        # or function with the earlier translation of the same Rust item.
        def shared_block(other,decl):
            blocks=Path('extraction',other+'.raw').read_text().split('\n\n')
            block,=[b for b in blocks if b.startswith('/-- [blincs::'+decl+']')]
            replace(block+'\n\n','')
        # A shared iteration primitive for mutable arrays of 16-byte nodes.
        def node_iter():
            ty='(core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT (Array\n      Std.U8 16#usize)) '
            replace('core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next\n      '+ty+'iter',
                    'BlincsNodes.next iter')
            replace('core.iter.traits.iterator.Iterator.enumerate.default\n      '+ty+'im',
                    'BlincsNodes.enumerate im')
        if name in ('Wots','CoreWots'):
            cfg='Range' if name=='Wots' else 'CoreRange'
            for item in ('DOM_WOTS_PRF','t_wots_prf'):
                shared_block('Signer','params::'+item)
            engine='engine::{blincs::engine::HashEngine}::'
            for loc,item in [(cfg,'new'),('Keys','compress_at'),('Stack','compress_at_n'),
                             (cfg,'compress_counter_range_empty_32')]:
                shared_block(loc,engine+item)
            for item in ('fill_dual_prf','wots_prf_range'):
                shared_block(cfg,'params::{blincs::params::SecretKey}::'+item)
            if name=='CoreWots':
                for item in ('compress_many','compress_chains_16_strided'):
                    shared_block('Wots',engine+item)
                s=s.replace('one_time.wots_pk_single','one_time.wots_pk_single_core')
                replace('params.SecretKey.wots_prf_range sk','params.SecretKey.wots_prf_range_core sk')
            ref='← blincs_verify.__internal.WOTS_STEPS'
            assert s.count(ref)==(2 if name=='Wots' else 1)
            s=s.replace(ref,'← ok blincs_verify.__internal.WOTS_STEPS')
            node_iter()
        elif name=='StackTypes':
            shared_block('KeysTypes','engine::HashEngine')
        elif name=='Stack':
            shared_block('Keys','engine::{blincs::engine::HashEngine}::compress_at')
            ref='← blincs_verify.__internal.N'
            assert s.count(ref)==2
            s=s.replace(ref,'← ok blincs_verify.__internal.N')
            node_iter()
        elif name.endswith('Types'):
            shared_block('KeysTypes','engine::HashEngine')
            shared_block('KeysTypes','params::SecretKey')
            if name=='RangeTypes':
                shared_block('KeysTypes','engine::Dispatch')
                assert '/-- [' not in s
                return
            s=s.replace('engine.Dispatch','engine.CompactDispatch')
        else:
            for item in ('DOM_FORS_PRF','DOM_WOTS_PRF','t_fors_prf','t_wots_prf'):
                shared_block('Signer','params::'+item)
            engine='engine::{blincs::engine::HashEngine}::'
            if name=='Range':
                shared_block('Keys',engine+'new')
            else:
                shared_block('Range',engine+'compress_counter_range_empty_32')
                # Keep compact control flow separate. Distinct Lean names
                # prevent accidentally using the desktop method in its place.
                s=s.replace('engine.Dispatch','engine.CompactDispatch')
                for item in ('HashEngine.new','SecretKey.fill_dual_prf',
                             'SecretKey.fors_prf_range','SecretKey.wots_prf_range'):
                    s=s.replace(item,item+'_core')
    if name in ('Tree','Quad','Keys','Exports','WotsExports'):
        # Use an imported definition only for byte-identical blocks,
        # including the source span, signature and complete body.
        shared={'Pair':['N'],'Verifier':[]}
        if name=='WotsExports':
            shared={'Verifier':['DOM_WOTS_CHAIN','DOM_WOTS_QUAD','t_wots_chain','t_wots_quad']}
            replace(':= WOTS_STEPS\n',':= _root_.blincs_verify.WOTS_STEPS\n')
            for fn in ['t_wots_chain','t_wots_quad']:
                replace('  '+fn+' layer tree leaf','  _root_.blincs_verify.'+fn+' layer tree leaf')
            replace('namespace blincs_verify','namespace blincs_verify\nset_option linter.style.nameCheck false')
        elif name=='Tree':
            shared['Pair'].append('order_pair')
            shared['Verifier']=['DOM_HT_NODE','t_ht_node']
        elif name=='Exports':
            shared['Selector']=['H_L0','H_L1','HYPER_MASK','ht_coords']
        elif name=='Keys':
            shared={'Signer':['params::'+n for n in ('DOM_KDF_SALT','DOM_SK_PRF','t_kdf_salt','t_sk_prf')]}
        else:
            shared['Tree']=['compress_at_n']
            shared['Verifier']=['DOM_FORS_QUAD','t_fors_quad']
        for other,names in shared.items():
            blocks=Path('extraction',other+'.raw').read_text().split('\n\n')
            for symbol in names:
                block,=[b for b in blocks if b.startswith('/-- ['+('blincs' if other=='Signer' else 'blincs_verify')+'::'+symbol+']')]
                replace(block+'\n\n','')
    if name=='Exports':
        for k in ('N','KEY_LEN','HYPER_MASK'):
            replace(':= '+k+'\n',':= _root_.blincs_verify.'+k+'\n')
        replace('  ht_coords j\n','  _root_.blincs_verify.ht_coords j\n')
        replace('namespace blincs_verify','namespace blincs_verify\nset_option linter.style.nameCheck false')
    if name in ('Keys','Range','CoreRange','Stack','Wots','CoreWots'):
        # The existing executable paper definitions are non-module Lean
        # sources. Use ordinary imports so the concrete keyed model is visible.
        replace('\nmodule\n','\n')
        replace('@[expose] public section\n','')
        s=s.replace('public import ','import ')
    if name=='Keys':
        read='let i ← blincs_verify.__internal.KEY_LEN'
        assert s.count(read)==4
        s=s.replace(read,'let i ← ok blincs_verify.__internal.KEY_LEN')
    if name=='Tree':
        ty='core.ops.function.FnMut T2 (Slice Std.U8) (core.result.Result Unit R)'
        assert s.count(ty)==3
        s=s.replace(ty,ty.replace('core.ops.function.FnMut','BlincsViews.Reader'))
        replace('core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next',
                'BlincsViews.next')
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
