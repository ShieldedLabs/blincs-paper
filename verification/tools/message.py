"""Link the message producer to the shared keyed hashing interface."""
from pathlib import Path
from hashlib import sha256
from writer import raw, once, output

def imported(name,expected,imports):
    s=raw(name)
    assert sha256(s.encode()).hexdigest()==expected
    s=once(s,'\nmodule\n','\n').replace('public import ','import ')
    start=s.index('import BlincsVerify.Extraction.')
    end=s.index('open CoreModels Aeneas')
    s=s[:start]+imports+'\n'+s[end:]
    return once(s,'namespace blincs_verify\n','namespace blincs_verify\nset_option linter.style.nameCheck false\n')

types=imported('MessageTypes','c7b9fa7b226c01b13abd9224498f983cd8835eb3b334ec28a597da6eb4866557',
               'import MessageView')
s=imported('Message','9e434762deb37b078b0fadc7e24acb934cda891dc4aa5b17cb9dac5bee0cbd0c',
           'import RustMessageTypes')
ty='core.ops.function.FnOnce T1 Sink (core.result.Result Unit E)'
assert s.count(ty)==3
s=s.replace(ty,ty.replace('core.ops.function.FnOnce','BlincsViews.Producer'))
s=once(s,'  hash_message_with coreopsfunctionFnOnce','  _root_.blincs_verify.hash_message_with coreopsfunctionFnOnce')
s=once(s,'let (primary1, recheck1) :=',
       'let (primary1, recheck1) := show blake3_servil_core.incremental.Hasher × blake3_servil_core.incremental.Hasher from')
output('MessageTypes',types,'message.py')
output('Message',s,'message.py')
