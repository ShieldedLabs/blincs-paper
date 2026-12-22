"""Link the streaming entry point to the four previously translated functions."""
from hashlib import sha256
from writer import raw, share, once, output

def imported(name,digest,others,imports):
    assert sha256(raw(name).encode()).hexdigest()==digest
    s=share(name,*others)
    s=once(s,'\nmodule\n','\n').replace('public import ','import ')
    start=s.index('import BlincsVerify.Extraction.')
    end=s.index('open CoreModels Aeneas')
    return s[:start]+imports+'\n'+s[end:]

types=imported('StreamTopTypes','bd9d019bce3c1ebba16ff4b79b0262c83c3129f70cee51622639cae3dd97a4e6',
               ['MessageTypes','TreeTypes'],'import RustMessageTypes\nimport RustTreeTypes')
s=imported('StreamTop','6176b2ff7ed5b8ac1998027a6e4749bfdc542896d9ecf759f60625bcf256246e',
           ['Verifier','Tree','Quad','Pair','Selector','Shape','Exports'],
           'import RustStreamTopTypes\nimport RustStreamLayer\nimport RustFors\nimport RustExports\nimport RustMessage')
s=once(s,'core.ops.function.FnOnce T3 Sink','BlincsViews.Producer T3 Sink')
s=once(s,'core.ops.function.FnMut T2 (Slice Std.U8)','BlincsViews.Reader T2 (Slice Std.U8)')
output('StreamTopTypes',types,'stream_top.py')
output('StreamTop',s,'stream_top.py')

for name,base,digest in [
    ('VerifyIDTypes','StreamTopTypes','84192f2a4f75a6770b066a594bd6b4fd24dc8096e7c11e7aa874f78820c628a5'),
    ('WrapperTypes','KeysTypes','02d08c14e8e6a59150b02dde707f35c42b6d4f38a311a53a6b58b4f1f0a30943')]:
    assert sha256(raw(name).encode()).hexdigest()==digest
    assert '/-- [' not in share(name,base)
idfn=imported('VerifyID','b8a5fcdb2f8f500433fcfe548a8e281c33637af6b781d10a0b9a09852d5ebb5f',
              [],'import RustStreamTopTypes')
output('VerifyID',idfn,'stream_top.py')
s=raw('Wrapper')
assert sha256(s.encode()).hexdigest()=='f338fe86934e22473247bdde2b5b82a77b33f3585f6a70c5f17294cc2a4b96b4'
s=once(s,'\nmodule\n','\n').replace('public import ','import ')
s=once(s,'import Blincs.Extraction.Types\nimport Blincs.Extraction.FunsExternal\n@[expose] public section',
         'import RustVerifyID\nimport RustStreamTop\nimport RustKeys')
s=once(s,'core.ops.function.FnOnce T3 blincs_verify.Sink','BlincsViews.Producer T3 blincs_verify.Sink')
s=once(s,'core.ops.function.FnMut T2 (Slice Std.U8)','BlincsViews.Reader T2 (Slice Std.U8)')
output('Wrapper',s,'stream_top.py')
