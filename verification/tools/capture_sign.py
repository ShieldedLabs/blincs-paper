"""Adapters for the compact WOTS signer and verifier re-exports."""
from pathlib import Path
from hashlib import sha256
from writer import share, once, output

for name,digest in {
    'CaptureExports':'f0d28970387ddb40a117f338ed2b5b212999741266a5c69b5d6834b36de686aa',
    'CoreCapture':'c0e0ae7b6ee6b4a3d6b1d5ca8c1c905c14e1ff3e199f971a2d3e4b5e30d79e7b',
}.items():
    assert sha256(Path('extraction',name+'.raw').read_bytes()).hexdigest()==digest

s=share('CaptureExports','Shape','Pair')
s=once(s,'public import BlincsVerify.Extraction.Types\npublic import BlincsVerify.Extraction.FunsExternal',
         'public import RustShape\npublic import RustPair')
s=once(s,'namespace blincs_verify\n','namespace blincs_verify\nset_option linter.style.nameCheck false\n')
s=once(s,':= WOTS_LAYER_LEN\n',':= _root_.blincs_verify.WOTS_LAYER_LEN\n')
s=once(s,'  wots_mt_unrank digest16','  _root_.blincs_verify.wots_mt_unrank digest16')
output('CaptureExports',s,'capture_sign.py')

s=share('CoreCapture','CoreWots')
s=once(s,'\nmodule\n','\n').replace('public import ','import ')
s=once(s,'import Blincs.Extraction.Types\nimport Blincs.Extraction.FunsExternal\n@[expose] public section',
         'import RustCoreWots\nimport RustCaptureExports')
ty='(core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT (Array\n      Std.U8 16#usize)) '
s=once(s,'core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next\n      '+ty+'iter',
         'BlincsNodes.next iter')
s=once(s,'core.iter.traits.iterator.Iterator.enumerate.default\n      '+ty+'im',
         'BlincsNodes.enumerate im')
for const,n in [('WOTS_STEPS',1),('N',2)]:
    ref='← blincs_verify.__internal.'+const
    assert s.count(ref)==n
    s=s.replace(ref,'← ok blincs_verify.__internal.'+const)
s=once(s,'params.SecretKey.wots_prf_range sk','params.SecretKey.wots_prf_range_core sk')
output('CoreCapture',s,'capture_sign.py')
