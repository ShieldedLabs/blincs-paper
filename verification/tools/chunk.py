"""Reuse checked counters, the hash model and mutable word iterator."""
from pathlib import Path
from hashlib import sha256
from writer import share, once, output

expected='d872935ec019d4c45baeaa178b36f6b0151150b10621469b51c044dd1fb645eb'
assert sha256(Path('extraction/Chunk.raw').read_bytes()).hexdigest()==expected
s=share('Chunk','Shape','Pair','Tree','Verifier','WotsExports')
s=once(s,'public import BlincsVerify.Extraction.Types\npublic import BlincsVerify.Extraction.FunsExternal',
         'public import RustTree\npublic import RustWotsExports\npublic import IterWord')
ty='(core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT\n      Std.U64) '
s=once(s,'core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next\n      '+ty+'iter',
         'BlincsWord.next iter')
s=once(s,'core.iter.traits.iterator.Iterator.enumerate.default\n      '+ty+'im',
         'BlincsWord.enumerate im')
output('Chunk',s,'chunk.py')
