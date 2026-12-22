"""Use the shared verifier and mutable reader in the FORS translation."""
from pathlib import Path
from hashlib import sha256
from writer import share, once, output

expected='fa9809f9b501d498cb6ce40f54284657a51ab86e78a7262655345967ba02b5a3'
assert sha256(Path('extraction/Fors.raw').read_bytes()).hexdigest()==expected
s=share('Fors','Verifier','Tree','Quad','Pair','Selector','Shape')
s=once(s,'\nmodule\n','\n').replace('public import ','import ')
s=once(s,'import BlincsVerify.Extraction.Types\nimport BlincsVerify.Extraction.FunsExternal\n@[expose] public section',
         'import RustQuad\nimport RustSelector')
ty='core.ops.function.FnMut T2 (Slice Std.U8) (core.result.Result Unit R)'
assert s.count(ty)==3
s=s.replace(ty,ty.replace('core.ops.function.FnMut','BlincsViews.Reader'))
it='core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next'
assert s.count(it)==12
s=s.replace(it,'BlincsViews.next')
output('Fors',s,'fors.py')
