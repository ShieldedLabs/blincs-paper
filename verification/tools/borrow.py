"""Retain the writer value at both exits of the generic push method.

In CompactSignet, the FnMut passed to push borrows the enclosing writer.
The generated caller expects the writer back. The generic extraction of
push (called by value) drops it. Keep the same computations, append the
writer to done, and return that field to the caller. HaxBorrow checks the
result including its projection back to the by-value method.
"""
from pathlib import Path
import sys

def borrowed(text):
    begin = text.index('/-- [blincs::compact::')
    first = text.index('/-- [blincs::compact::', begin+1)
    last = text.index('/-- [blincs::compact::', text.index('def compact.MerkleStack.push\n'))
    header = text[:begin]
    s = text[first:last]
    def replace(x,y):
        nonlocal s
        assert s.count(x) == 1, (x,s.count(x))
        s = s.replace(x,y)
    s = s.replace('compact.MerkleStack.push','compact.MerkleStack.push_borrow')
    replace('16#usize)))))\n  := do','16#usize))) × T2))\n  := do')
    replace('16#usize))))\n  := do','16#usize))) × T2)\n  := do')
    replace('                 back e))','                 back e, on_node))')
    replace('        back e))','        back e, on_node1))')
    replace('RustM (compact.MerkleStack H)','RustM ((compact.MerkleStack H) × T2)')
    replace('let (a, back) ←','let (a, back, writer) ←')
    replace('ok { slots := a1, root := a }','ok ({ slots := a1, root := a }, writer)')
    return header.replace('import RustStackTypes','import RustStack') + \
        '-- Borrowed writer result adapter in tools/borrow.py.\n' + s + 'end blincs\n'

if __name__ == '__main__':
    work = Path(sys.argv[1])
    (work / 'RustBorrow.lean').write_text(borrowed((work / 'RustStack.lean').read_text()))
