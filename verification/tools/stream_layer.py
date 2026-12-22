"""Connect the layer driver to the checked chunk and reader models."""
from pathlib import Path
from hashlib import sha256
from writer import share, once, output

expected='09b5421e4d6100f73f3b77739cd6050a6eafe6955fdefc89ddb625065550d865'
assert sha256(Path('extraction/StreamLayer.raw').read_bytes()).hexdigest()==expected
s=share('StreamLayer','Shape','Pair','Tree','Verifier','WotsExports')
s=once(s,'\nmodule\n','\n').replace('public import ','import ')
s=once(s,'import BlincsVerify.Extraction.Types\nimport BlincsVerify.Extraction.FunsExternal\n@[expose] public section',
         'import RustChunk\nimport RustShape\nimport IterNodes\nimport RangeView')
ty='(core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT (Array\n      Std.U8 16#usize)) '
s=once(s,'core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next\n      '+ty+'iter',
         'BlincsNodes.next iter')
s=once(s,'core.iter.traits.iterator.Iterator.enumerate.default\n      '+ty+'im',
         'BlincsNodes.enumerate im')
ty='core.ops.function.FnMut T2 (Slice Std.U8) (core.result.Result Unit R)'
assert s.count(ty)==3
s=s.replace(ty,ty.replace('core.ops.function.FnMut','BlincsViews.Reader'))
output('StreamLayer',s,'stream_layer.py')
