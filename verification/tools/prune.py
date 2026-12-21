"""Avoid eager initialization of three infeasibly large proof-only enumerations.

The removed objects are deliberately left undefined. With section GC, linking
must fail if the runner transitively references any of them.
"""
from pathlib import Path
import sys
tables = {'SlincsV2Log':'Ledger_schedule','SlincsV2Sampling':'Sample_dual','SlincsV2Capped':'Capped_alphabet'}
path = Path(sys.argv[1])
if path.stem in tables:
    name = 'l_SlincsV2Prob_' + tables[path.stem]
    text = path.read_text()
    for old, new in [
        (f'LEAN_EXPORT lean_object* {name};',f'extern lean_object* {name};'),
        (f'{name} = _init_{name}();',''),
        (f'lean_mark_persistent({name});','')]:
        if text.count(old) != 1:
            raise ValueError(old)
        text = text.replace(old,new)
    path.write_text(text)
