"""Link the no_std FORS signer to earlier translations."""
from subtree import check, link, borrowed, share, once, output

check('ForsExports','5a2499f4858b73fb16e9893686403c51a4acf6569c530c0f1c4e5152acc3be11')
check('CoreFors','9385f7db6fe1094282f0678c1a62bab26072c33d6571b1a05b84f21f68528e42')
check('CoreForsTypes','e2217180e25413c102a6ec9f7eb6e533da1501db8102105700b72288ad9f1978')

s=share('ForsExports','Verifier','Selector','Tree','Quad')
s=once(s,'public import BlincsVerify.Extraction.Types\npublic import BlincsVerify.Extraction.FunsExternal',
         'public import RustSelector\npublic import RustQuad')
s=once(s,'namespace blincs_verify\n','namespace blincs_verify\nset_option linter.style.nameCheck false\n')
for ref in ('FORS_A','FORS_RECORD_LEN','WIRE_FORS_OFF'):
    s=once(s,':= '+ref+'\n',':= _root_.blincs_verify.'+ref+'\n')
for ref in ('t_fors_leaf','t_fors_node','fold_fors_quad'):
    s=once(s,'\n  '+ref+' ','\n  _root_.blincs_verify.'+ref+' ')
output('ForsExports',s,'core_fors.py')

ty=share('CoreForsTypes','StackTypes','KeysTypes','CoreRangeTypes')
ty=once(ty,'public import Blincs.Extraction.TypesExternal','public import RustStackTypes\npublic import RustKeysTypes\npublic import RustCoreRangeTypes')
output('CoreForsTypes',ty,'core_fors.py')

s=share('CoreFors','Stack','CoreRange','CoreWots','Keys','Signer')
s=link(s,'RustCoreForsTypes RustCoreCapture RustBorrow RustForsExports')
s=borrowed(s,'few_time.fors_sign_compact.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeUsizeShared7ArrayU816Tuple')
for ref,count in [('FORS_A',2),('N',2),('WIRE_FORS_OFF',1)]:
    name='← blincs_verify.__internal.'+ref
    assert s.count(name)==count
    s=s.replace(name,'← ok blincs_verify.__internal.'+ref)
s=once(s,'params.SecretKey.fors_prf_range sk','params.SecretKey.fors_prf_range_core sk')
s=once(s,'engine.HashEngine.new a dispatch','engine.HashEngine.new_core a dispatch')
assert s.count('engine.Dispatch')==2
s=s.replace('engine.Dispatch','engine.CompactDispatch')
output('CoreFors',s,'core_fors.py')
