'use strict'
const $=s=>document.querySelector(s), $$=s=>[...document.querySelectorAll(s)]
const esc=s=>String(s).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;').replaceAll("'","&#39;")
const icons={
 search:'<circle cx="10" cy="10" r="7"/><path d="m16 16 5 5"/>',
 proof:'<path d="m12 2 8 3v6c0 5-3 8-8 11-5-3-8-6-8-11V5Z"/><path d="m8.5 11.5 2.5 2.4 4.7-5"/>',
 check:'<circle cx="12" cy="12" r="9"/><path d="m8 12 2.7 2.6L16 9"/>',
 def:'<path d="m12 2 9 5v10l-9 5-9-5V7Zm0 10L3 7m9 5 9-5m-9 5v10"/>',
 plus:'<path d="M5 12h14M12 5v14"/>',minus:'<path d="M5 12h14"/>',
 fit:'<path d="M8 4H4v4m12-4h4v4M8 20H4v-4m12 4h4v-4"/>',
 link:'<path d="m10 13 4-4M7 10l-2 2a5 5 0 0 0 7 7l3-3m2-2 2-2a5 5 0 0 0-7-7L9 8"/>',
 copy:'<rect x="8" y="8" width="12" height="13" rx="2"/><path d="M15 5V3H3v12h2"/>',
 list:'<rect x="5" y="4" width="14" height="17" rx="2"/><path d="M9 3h6v4H9zM9 11h6M9 15h6"/>',
 code:'<path d="m7 6-5 6 5 6m10-12 5 6-5 6M14 3l-4 18"/>',
 graph:'<rect x="9" y="2" width="6" height="6" rx="1"/><path d="M12 8v4H5v4m7-4h7v4"/><rect x="2" y="16" width="6" height="6" rx="1"/><rect x="16" y="16" width="6" height="6" rx="1"/>',
 file:'<path d="M5 3h10l4 4v14H5zM14 3v5h5M9 12h6m-6 4h6"/>',
 test:'<path d="M8 3h8m-6 0v7l-6 9q0 2 2 2h12q2 0 2-2l-6-9V3M8 14h8"/>',
 print:'<path d="M7 9V3h10v6M7 17H3V9h18v8h-4M7 14h10v7H7z"/>'
}
function ic(name,s=18){return '<svg width="'+s+'" height="'+s+'" aria-hidden="true" viewBox="0 0 24 24" stroke="currentColor" stroke-width="1.8" fill="none" stroke-linejoin="round" stroke-linecap="round">'+icons[name]+'</svg>'}
const B='Blincs.', C='SlincsV2Prob.Capped.', W='SlincsV2Prob.Wire.', E='SlincsV2EndToEnd.', F=B+'Fast.'
const maps=[
 ['Security bound',[
  [[B+'executable_bound','Security bound','MU-SUF-CMA']],
  [[B+'wins_iff','Winning event','Byte game'],[B+'suite','Hash instantiation','Packed primitives'],[C+'slincs128_packed_capped_mu_suf_cma','Packed reduction','Paper · M27']],
  [[B+'verify_iff','Verifier equivalence','Boolean to Prop'],[B+'short','Keyed XOF','Counter block'],[C+'capped_byte_bound','Capped bound','Good-seed mass']],
  [[B+'decoded_wellFormed','Decoded shape','Path lengths'],[B+'block','Compression','BLAKE3'],[C+'telescope','Game hops','Nine terms']]
 ]],
 ['Signing correctness',[
  [[B+'sign_verify','Signing correctness','All honest inputs']],
  [[B+'verify_iff','Verifier equivalence','Boolean to Prop'],[W+'honest_bytes','Honest verification','Paper · M29'],[E+'signLazyG0_eq_full','Lazy signing','Full tree equality']],
  [[B+'decoded_wellFormed','Decoded shape','Path lengths'],[W+'sig_rt','Signature round trip','6,656 bytes'],[E+'signHybrid_verify_true','Hybrid signing','Three layers']]
 ]],
 ['KeyGen, Sign, Verify',[
  [[B+'wins','Byte experiment','Fresh pair per user']],
  [[B+'keyGen','KeyGen','48-byte key'],[B+'sign','Sign','6,656-byte signature'],[B+'verify','Verify','Boolean decision']],
  [[E+'keyGenTopG0','Top tree','Layer 2'],[E+'signLazyG0','Lazy signer','Visited subtrees'],[E+'verifyRoot','Root recovery','Three layers']]
 ]],
 ['WOTS optimization',[
  [[B+'fast_eq','Optimized suite','Compiler rewrite']],
  [[F+'replace_ok','Replace digits','Record equality'],[F+'digits_ok','All digests','64 digits']],
  [[F+'replace','Fast digits','WOTS-MT'],[F+'unrank_ok','Unranking','Combinations']],
  [[F+'find_ok','Digit search','Greedy step'],[F+'binom_ok','Table lookup','Pascal recurrence']]
 ]],
 ['BLAKE3 digest',[
  [[B+'digest_eq','Digest equality','C2SP keyed hash']],
  [[B+'digest','Raw digest','All messages'],[B+'block_zero','Block zero','32-byte output'],[B+'root','Keyed tree','Chunk assembly']],
  [[B+'short','Keyed XOF','Counter block'],[B+'output_zero','Folded output','Low 32 bytes'],['Blake3.tree','Tree recursion','C2SP definition']]
 ]],
 ['Counter code generation',[
  [[B+'Codegen.result','Generated program','Exact result']],
  [[B+'Codegen.lower','Lowering','Stack instructions'],[B+'Codegen.lower_correct','Correct lowering','All continuations'],[B+'Codegen.execute','Execution','Stack semantics']],
  [[B+'Codegen.Expr','Expressions','Unsigned fields'],[B+'Codegen.eval','Expression value','64-bit semantics'],[B+'Codegen.Op','Instructions','Load, push, shift, OR']]
 ]],
 ['Selector decoding',[
  [[B+'Selector.message_selector','Message selector','All 32-byte outputs']],
  [[B+'Selector.parse_ok','Selector fields','All input values']],
  [[B+'Selector.slot_ok','FORS windows','16 × 11 bits'],[B+'Selector.index_ok','Hypertree index','30 bits']],
  [[B+'Selector.three_ok','Three-byte read','Overlapping words'],[B+'Selector.drop_le','Byte offset','Little endian'],[B+'Selector.four_ok','Four-byte read','Little endian']]
 ]],
 ['Streaming verification',[
  [[B+'Stream.check_ok','Stream decision','First frame only']],
  [[B+'Stream.transcript_ok','Read transcript','Exact sizes'],[B+'Stream.schedule_size','Read plan','235 reads'],[B+'Stream.decide_ok','Verify bytes','All inputs']],
  [[B+'Stream.transcript','Prefix reads','Partial reads fail'],[B+'Stream.schedule','Field sizes','6,656 bytes'],[B+'Stream.recover_ok','Recover root','Staged verifier']],
  [[B+'Stream.fors_ok','FORS roots','16 openings'],[B+'Selector.message_selector','Message selector','All hash outputs'],[B+'Stream.layer_ok','Layer recovery','WOTS and paths']]
 ]],
 ['Compact cache',[
  [[B+'Cache.compact_bytes','Compact signing','Exact bytes']],
  [[B+'Cache.cached_ok','Cached path','Replace layer 2'],[B+'Cache.compact_ok','Compact checks','C1, C2 and C3']],
  [[B+'Cache.index_bound','Index bound','14 bits'],[B+'Cache.fetch_ok','Heap siblings','Stored levels'],[B+'Cache.path_split','Path split','7 + 7 levels']],
  [[B+'Cache.index','Chosen leaf','Layer 2'],[B+'Cache.sibling','Sibling index','XOR with 1'],[B+'Cache.slot','Heap slot','1-based layout']]
 ]],
 ['Signing entropy',[
  [[B+'Entropy.signing_draw','Signing draw','32 output bytes']],
  [[B+'Entropy.update_eq','Next state','Key selection'],[B+'Entropy.parts_ok','Split output','Key and coins']],
  [[B+'Entropy.draw','Checked draw','Counter guard'],[B+'Entropy.update','State update','Three operations'],[B+'Entropy.parts','XOF material','Prefix and suffix']],
  [[B+'Entropy.le','Little endian','8-byte counter'],[B+'digest','Raw digest','BLAKE3'],[B+'Entropy.xof','Keyed XOF','Exact output size']]
 ]],
 ['KeyGen stack',[
  [[B+'Stack.compact_key_sign','KeyGen to signing','Exact compact bytes']],
  [[B+'Stack.built_valid','Written cache','All upper nodes'],[B+'Stack.root_ok','Computed root','All tree heights'],[B+'Cache.compact_bytes','Cache agreement','Signature bytes']],
  [[B+'Stack.emitted','Node callbacks','Height and index'],[B+'Stack.root_of_ready','Final merge','Root register'],[B+'Cache.compact_ok','Compact checks','C1, C2 and C3']],
  [[B+'Stack.invariant','Stack invariant','Every prefix'],[B+'Stack.Ready','Pending children','Stored left nodes'],[B+'Cache.fetch_ok','Heap siblings','Stored levels']]
 ]],
 ['Two-pass signing',[
  [[B+'Runtime.compact_stream','Compact stream','Stable input']],
  [[B+'Runtime.run_ok','Signer result','Both modes'],[B+'Cache.compact_ok','Compact checks','Cache integrity']],
  [[B+'Runtime.recheck','Second pass','Length and salt'],[B+'Runtime.finish_ok','Release result','Exact signature'],[B+'Cache.path_split','Path split','7 + 7 levels']],
  [[B+'Runtime.twoPass','Dual feed','Producer result'],[B+'Runtime.self_check','Verify core','Precomputed X'],[B+'Runtime.finish','Release gate','Hardened or plain']]
 ]],
 ['Table-free WOTS',[
  [[B+'Cns.digits_ok','Verifier digits','16-byte input']],
  [[B+'Cns.split_ok','Rank extraction','Two 64-bit words'],[B+'Cns.group_ok','Bucket positions','Four groups']],
  [[B+'Cns.split128','Bit slices','128 bits'],[B+'Cns.scan_ok','Descending scan','Any valid rank']],
  [[B+'Cns.pick','Selected bit','Take branch'],[B+'Cns.cell_ok','Update formula','32 and 64 bits'],[B+'Cns.skip','Skipped bit','Skip branch']],
  [[B+'Cns.table','Exhaustive proof','1,512 cases']]
 ]],
 ['Paired WOTS',[
  [[B+'Cns.host_digits_ok','Host digits','16-byte input']],
  [[B+'Cns.host63_ok','First bucket','63 positions'],[B+'Cns.paired_ok','Paired scan','Two steps'],[B+'Cns.serial_ok','Serial scan','Paper unranking']],
  [[B+'Cns.host63','First step','Odd length'],[B+'Cns.pair_ok','Choices','Both comparisons'],[B+'Cns.serial','One step','State transition']]
 ]],
 ['Rust selector',[
  [[B+'Direct.from_message','Message to indices','Lean digest input']],
  [[B+'Direct.selector_and_coords','Selector and paths','All 32-byte inputs'],[B+'Selector.message_selector','Message selector','All hash outputs']],
  [[B+'Direct.parse_selector_correct','Parsed indices','16 plus one'],[B+'Direct.ht_coords_correct','Tree coordinates','Three layers'],[B+'Selector.parse_ok','Bit windows','Reference bytes']],
  [[B+'Direct.full','Complete return','Loop and index'],[B+'Direct.ht_coords_returns','Checked casts','All valid indices'],[B+'Selector.coords_ok','Leaf and tree','Coordinate bounds']]
 ]],
 ['Rust iterator',[
  [[B+'Direct.full','Complete return','Loop and index']],
  [[B+'Direct.input','Initial state','16 zeroes'],[B+'Direct.hyper_mask','Hypertree mask','30 bits']],
  [[B+'Direct.run','Loop termination','Any suffix'],[B+'Direct.start_ok','Array length','16 slots']],
  [[B+'Direct.next_step','Write-back','Mutable iterator'],[B+'Direct.active','Loop body','Read one window'],[B+'Direct.exhausted','End of input','Stop and return']],
  [[B+'Direct.combine','Byte ordering','Little endian'],[B+'Direct.read_ok','Index safety','Below 32'],[B+'Direct.next_empty','Empty slice','No writes']]
 ]],
 ['Rust to counter code',[
  [[B+'Direct.t_wots_chain_correct','WOTS counter','Protocol fields']],
  [[B+'Direct.t_wots_chain_translation','Translated function','Full Rust widths'],[B+'Rust.t_wots_chain_ok','Paper equality','Within bounds'],[B+'Codegen.result','Compiled evaluation','All expressions']],
  [['blincs_verify.t_wots_chain','Rust translation','hax and Aeneas'],[B+'Rust.t_wots_chain','Read expression','Unsigned terms'],[B+'Codegen.lower_correct','Lowering proof','Any stack']]
 ]],
 ['Rust heap index',[
  [[B+'Direct.top_heap_slot_correct','Heap location','Valid coordinates']],
  [[B+'Direct.heapShift','Shift safety','32 or 64 bits'],[B+'Cache.slot_decode','Decode index','Height and offset'],[B+'Cache.slot_bounds','Index range','Fits the cache']],
  [[B+'Direct.usval','Platform width','Natural value'],[B+'Cache.slot','Heap index','One-based']]
 ]],
 ['Desktop session',[
  [[B+'Host.success','Desktop session','Ratchet and release']],
  [[B+'Host.release_ok','Release bytes','Both settings'],[B+'Host.coins_iff','Signing coins','One draw'],[B+'sign_verify','Signing correctness','All honest inputs']],
  [[B+'Host.candidate_ok','Cached signature','All input bytes'],[B+'Runtime.finish_ok','Release result','Exact signature'],[B+'Entropy.signing_draw','Draw shape','32 bytes']],
  [[B+'Cache.host_bytes','Heap agreement','Host reads'],[B+'Runtime.self_check','Verify core','Precomputed X'],[B+'Entropy.parts_ok','XOF split','Key and output']]
 ]],
 ['Desktop KeyGen',[
  [[B+'Host.generated_key','Desktop KeyGen','Public output']],
  [[B+'Host.init_ok','Valid cache','32,767 entries'],[B+'Host.generate_iff','Keypair bytes','64 bytes'],[B+'Entropy.keygen_draw','KeyGen draw','Ratchet step']],
  [[B+'Stack.root_ok','Computed root','All tree heights'],[B+'Stack.built_valid','Written cache','All nodes'],[B+'Entropy.pack_unpack','Packing','No bytes lost']]
 ]],
 ['x86-64 return value',[
  [[B+'Direct.x86_t_wots_chain_hax','Rust and RAX','WOTS chain counter']],
  [[B+'Direct.t_wots_chain_translation','Translated function','Full Rust widths'],[B+'Machine.x86_t_wots_chain','Register result','Captured bytes']],
  [['blincs_verify.t_wots_chain','Rust translation','hax and Aeneas'],[B+'Machine.x86_t_wots_chain_decode','Object decoder','x86-64'],[B+'Machine.x86_t_wots_chain_registers','Leaf program','All registers']],
  [[B+'Machine.decode','Decode bytes','Return terminator'],[B+'Machine.x86_t_wots_chain_program','Instructions','Register semantics'],[B+'Machine.shl32_exact','Narrow shifts','No lost bits']]
 ]],
 ['Arm Linux return value',[
  [[B+'Direct.arm_t_wots_chain_hax','Rust and X0','WOTS chain counter']],
  [[B+'Direct.t_wots_chain_translation','Translated function','Full Rust widths'],[B+'Machine.arm_t_wots_chain','Arm Linux result','Captured bytes']],
  [['blincs_verify.t_wots_chain','Rust translation','hax and Aeneas'],[B+'Machine.arm_t_wots_chain_decode','Arm decoder','Linux ELF'],[B+'Machine.arm_t_wots_chain_registers','Leaf program','All registers']],
  [[B+'Machine.decode','Decode bytes','Return terminator'],[B+'Machine.arm_t_wots_chain_program','Instructions','Linux AArch64'],[B+'Machine.mask8','Eight-bit mask','Clears high bits']]
 ]],
 ['Apple return value',[
  [[B+'Direct.darwin_t_wots_chain_hax','Rust and X0','WOTS chain counter']],
  [[B+'Direct.t_wots_chain_translation','Translated function','Full Rust widths'],[B+'Machine.darwin_t_wots_chain','Apple result','Captured bytes']],
  [['blincs_verify.t_wots_chain','Rust translation','hax and Aeneas'],[B+'Machine.darwin_t_wots_chain_decode','Arm decoder','Mach-O'],[B+'Machine.darwin_t_wots_chain_registers','Leaf program','All registers']],
  [[B+'Machine.decode','Decode bytes','Return terminator'],[B+'Machine.darwin_t_wots_chain_program','Instructions','Apple Silicon'],[B+'Machine.mask8','Eight-bit mask','Clears high bits']]
 ]],
 ['Rust WOTS masks',[
  [[B+'Direct.wots_mt_unrank_masks_correct','WOTS masks','All 16-byte inputs']],
  [[B+'Direct.schedule_exact','Macro expansion','143 updates'],[B+'Direct.ranks_exact','Four ranks','128 bits'],[B+'Direct.scans_ok','Scan results','Four masks']],
  [['blincs_verify.wots_mt_unrank_masks','Rust translation','Unrolled verifier'],[B+'Cns.split_ok','Bit extraction','57 + 35 + 24 + 12'],[B+'Direct.initial_result','Paper masks','Descending indices']],
  [[B+'Cns.scan_ok','CNS equality','Every valid rank']]
 ]],
 ['Rust WOTS scans',[
  [[B+'Direct.scans_ok','Scan results','All four groups']],
  [[B+'Direct.init0','Initial value','63 choose 23'],[B+'Direct.schedule_ok','Interleaving','All four phases'],[B+'Direct.initial_result','Remaining mask','Reference positions']],
  [[B+'Direct.comb_u64_correct','Binomial loop','64-bit products'],[B+'Direct.phase2_rule','Wide words','Two scans'],[B+'Direct.phase4_rule','Narrow words','Four scans']],
  [[B+'Direct.comb_start','Start the loop','Accumulator one'],[B+'Direct.cns_step_u64_correct','64-bit update','27 to 63'],[B+'Direct.cns_step_u32_correct','32-bit update','1 to 26']]
 ]],
 ['Rust active chains',[
  [[B+'Direct.wots_mt_unrank_active_correct','Active chains','41 output bytes']],
  [[B+'Direct.wots_mt_unrank_masks_correct','Four masks','All digests'],[B+'Direct.active_result','Compact and order','Actual bounded loops']],
  [[B+'Direct.first','Initial pass','64 into 42 slots'],[B+'Buckets.order_ok','Reference order','Digit 4 to 1'],[B+'Direct.partition_active_buckets_correct','Stable partition','Three passes']],
  [[B+'Direct.fill_run','Termination','First range loop'],[B+'Buckets.Stage.cut','Inverse merge','Retained order'],[B+'Direct.combineActive_ok','Slice copies','6, 9, 12 and 14']]
 ]],
 ['Rust array writes',[
  [[B+'Direct.partition_active_buckets_correct','Stable partition','Three passes']],
  [[B+'Direct.split0','First pass','41 entries'],[B+'Direct.split1','Second pass','27 entries'],[B+'Direct.split2','Third pass','15 entries']],
  [[B+'Direct.split_run','Both destinations','One spare byte']],
  [[B+'Direct.scatter_run','Write and advance','Checked bounds']],
  [[B+'Direct.scatter_step','Loop step','Both writes'],[B+'Direct.scatter_stop','Stop','No spare-byte read']]
 ]],
 ['Rust WOTS agreement',[
  [[B+'Direct.paths_agree','Both WOTS paths','One digest']],
  [[B+'Direct.wots_mt_unrank_correct','Streaming digits','64 output bytes'],[B+'Direct.wots_mt_unrank_active_correct','Active indices','41 output bytes']],
  [[B+'Direct.all_writes','All writes','Four loops'],[B+'Direct.overwrite_ok','Digit values','Every channel'],[B+'Direct.active_result','Group order','Slice verifier']],
  [[B+'Direct.defaultPass_ok','Initial pass','Mutable iterator'],[B+'Direct.otherDigits_ok','Overwrite','Three groups'],[B+'Direct.assigned_ok','Reference digits','Pointwise proof']]
 ]],
 ['Rust digit writes',[
  [[B+'Direct.otherDigits_ok','Later digits','41, 27 and 15']],
  [[B+'Direct.rewrite_ok','Two passes','In-place compaction'],[B+'Direct.last_run','Last pass','Remaining slice']],
  [[B+'Direct.rewrite_run','Loop invariant','Prefix and suffix'],[B+'Direct.last_step','Last loop step','Digit 3 or 4']],
  [[B+'Direct.rewrite_step','Compaction step','Checked stores']],
  [[B+'Direct.remaining_write','Next prefix','Preserves future reads'],[B+'Direct.digit_write','Digit store','Original channel']]
 ]],
 ['Rust sibling order',[
  [[B+'Direct.order_pair_correct','Order two nodes','Both child positions']],
  [[B+'Direct.order_exact','Offset arithmetic','0 or 16'],[B+'Direct.place_rule','Copy one node','Arbitrary prior buffer']],
  [['blincs_verify.order_pair','Rust translation','Two slice writes'],[B+'Direct.view_mut','Mutable range','Checked bounds'],[B+'Direct.copy_ok','Slice copy','Equal lengths']]
 ]],
 ['Rust equality',[
  [[B+'Direct.ct_eq_48_correct','Identifier equality','All 48 bytes']],
  [[B+'Direct.view_from','Suffix view','Last 16 bytes'],[B+'Direct.split_bytes','Split and combine','All bytes count'],[B+'Direct.ct_eq_16_correct','Node equality','All 16 bytes']],
  [[B+'Direct.compact_eq_exact','Pad both arrays','32-byte comparisons'],[B+'Direct.place_rule','Write prefix','Zero suffix stays']],
  [['blincs_verify.ct_eq_16','Rust translation','16-byte wrapper'],[B+'Direct.view_mut','Mutable range','Restores destination']]
 ]],
 ['x86 comparison',[
  [[B+'Direct.x86_compare','Hash comparison','x86-64 Linux']],
  [[B+'Direct.agrees','Rust interface','Two raw arrays'],[B+'Equality.x86_comparison','Result and reads','Captured symbol']],
  [[B+'Direct.hash_result','Hash equality','Both arrays'],[B+'Equality.x86_decode','Decoder result','51 bytes'],[B+'Equality.decoded_x','Return in AL','Eight loads']],
  [[B+'Equality.x86_result','Instruction proof','All registers']],
  [[B+'Equality.compare_x86','Fold four words','Left to right'],[B+'Equality.write8_low','Write low byte','High bits retained']]
 ]],
 ['Arm comparison',[
  [[B+'Direct.arm_both','Both Arm targets','ELF and Mach-O']],
  [[B+'Direct.darwin_compare','Hash comparison','Apple Silicon'],[B+'Direct.arm_compare','Hash comparison','AArch64 Linux']],
  [[B+'Equality.darwin_comparison','Mach-O proof','64 bytes'],[B+'Direct.agrees','Rust interface','Two raw arrays'],[B+'Equality.arm_comparison','ELF proof','64 bytes']],
  [[B+'Equality.darwin_decode','Mach-O decode','16 instructions'],[B+'Equality.decoded_a','Return in W0','Four load pairs'],[B+'Equality.arm_decode','ELF decode','16 instructions']],
  [[B+'Equality.arm_result','Instruction proof','All registers']],
  [[B+'Equality.compare_arm','Fold pairs','Four words'],[B+'Equality.flag64_nonzero','Normalize','Boolean return']]
 ]],
 ['Rust Merkle path',[
  [[B+'Direct.ht_path_bytes','Merkle root','Any trailing bytes']],
  [[B+'Direct.stream_ht_path_correct','Streaming path','Every valid height'],[B+'Direct.read_blocks_ok','Reader trace','16 bytes per level'],[B+'Direct.wire16_len','Consumed bytes','Height × 16']],
  [[B+'Direct.ht_start','Initialize','Root and scratch'],[B+'Direct.ht_prefix','Loop invariant','Prefix of reads'],[B+'Direct.ht_stop','Completion','Last level reached']],
  [[B+'Direct.advance_step','Range step','Inclusive end'],[B+'Direct.ht_read','Read and hash','One parent'],[B+'Direct.parent_path','Parent identity','Reference path']]
 ]],
 ['Rust reader errors',[
  [[B+'Direct.ht_path_short','Short input','Last block incomplete']],
  [[B+'Direct.read_blocks_short','Sample callback','Retain partial bytes'],[B+'Direct.stream_ht_path_failed','Reader failure','After any prefix']],
  [[B+'Direct.ht_prefix','Prefix of reads','All prior levels'],[B+'Direct.advance_step','Range step','One more request'],[B+'Direct.ht_reader_error','Return error','Propagates state']],
  [[B+'Direct.ht_read','Success step','Reads one node'],['blincs_verify.stream_ht_path_loop.body','Loop body','Translated Rust']]
 ]],
 ['Rust Merkle step',[
  [[B+'Direct.ht_read','Read and hash','One parent']],
  [[B+'Direct.order_pair_correct','Child order','Two copies'],[B+'Direct.ht_valid','Parent counter','Level and index'],[B+'Direct.ht_hash','Hash two nodes','32-byte input']],
  [[B+'Direct.place_rule','Slice write','16 bytes'],[B+'Direct.t_ht_node_correct','Counter equality','Checked widths'],[B+'Direct.compress_at_n_correct','Truncate hash','First 16 bytes']],
  [[B+'Direct.compress_ok','Translated call','Keyed model'],[B+'Direct.first_half','Paper value','Low half']]
 ]],
 ['Rust FORS fold',[
  [[B+'Direct.fold_fors_quad_correct','FORS root','Every array of roots']],
  [[B+'Direct.root_flat','Flatten','256 bytes'],[B+'Direct.split_root','Four blocks','No remainder'],[B+'Direct.fold_batch','Fold roots','Two levels']],
  [[B+'Direct.chunks_four','Input groups','Four nodes each'],[B+'Direct.batch_calls','Four outputs','Keyed compression'],[B+'Direct.last_quad','Final call','Four nodes to one']],
  [[B+'Direct.all4','Order','All 16 inputs'],[B+'Direct.lane_correct','Lane equality','Paper counter'],[B+'Direct.final_block','Payload order','64-byte input']]
 ]],
 ['Rust FORS lanes',[
  [[B+'Direct.fold_batch','Two hash levels','Four then one']],
  [[B+'Direct.repeat_nodes','Allocate outputs','16-byte nodes'],[B+'Direct.batch_flat','Collect outputs','64 bytes'],[B+'Direct.last_quad','Last quad','Level 1']],
  [[B+'Direct.lane_correct','One lane','All four groups'],[B+'Direct.compress_at_n_correct','Last truncation','First 16 bytes']],
  [[B+'Direct.quad_bound','Counter range','Fits 64 bits'],[B+'Direct.compress_ok','Hash wrapper','Keyed model']]
 ]],
 ['Rust signer salt',[
  [[B+'Direct.ratchet_to_salt','Signing salt','Two successful draws']],
  [[B+'Entropy.keygen_draw','Key draw','64 bytes'],[B+'Direct.signer_salt_key','Salt agreement','Any legal message'],[B+'Entropy.signing_draw','Signing draw','32 bytes']],
  [[B+'Direct.from_keypair_seed_correct','Key constructor','Both seed halves'],[B+'Direct.derive_k_salt_correct','Derive salt key','All signing inputs']],
  [[B+'Direct.seed_key','PRF key','Keyed model'],[B+'Direct.new_correct','Dispatch','Both modes'],[B+'Direct.compress_at_correct','Compression','32-byte output']]
 ]],
 ['Rust seed split',[
  [[B+'Direct.from_keypair_seed_correct','Key constructor','Any 64-byte seed']],
  [[B+'Direct.view_to','Secret slice','First 32 bytes'],[B+'Direct.seed_key','PRF key','Full derivation'],[B+'Direct.view_from','Public slice','Final 32 bytes']],
  [[B+'Direct.copy_seed_parts','Split','Reference seed pair'],[B+'Direct.t_sk_prf_correct','PRF counter','Domain separation'],[B+'Direct.compress_at_correct','Keyed compression','Modeled interface']]
 ]],
 ['Rust key bytes',[
  [[B+'Direct.seed_and_id','Identifier','Reference tree root']],
  [[B+'Direct.from_keypair_seed_correct','Key components','64-byte seed'],[B+'Entropy.unpack_pack','Seed round trip','Two 32-byte halves'],[B+'Direct.key_id','KeyGen encoding','48 bytes']],
  [[B+'Direct.seed_key','PRF call','Keyed interface'],[B+'Direct.from_parts_correct','Write both fields','Public seed then root']],
  [[B+'Direct.compress_at_correct','PRF output','32 bytes'],[B+'Direct.segment','Slice writes','Stored prefix'],[B+'Direct.copy_ok','Full copy','Equal lengths']]
 ]],
 ['Rust key decoder',[
  [[B+'Direct.id_decode','Public key','Any 48 bytes']],
  [[B+'Direct.p_correct','Read seed','First 32 bytes'],[B+'Direct.from_bytes_correct','Constructor','Exact input'],[B+'Direct.root_correct','Read root','Final 16 bytes']],
  [[B+'Direct.view_to','Prefix slice','Checked length'],[B+'Direct.ensure_init_correct','Initialization','Assumed success'],[B+'Direct.view_from','Suffix slice','Checked length']]
 ]],
 ['Rust FORS secrets',[
  [[B+'Direct.host_fors_chunk','Four FORS trees','8,192 outputs']],
  [[B+'Direct.fors_prf_range_correct','FORS range','Both configurations']],
  [[B+'Direct.t_fors_prf_correct','Start counter','Packed address'],[B+'Direct.fors_lane','FORS position','Tree and leaf'],[B+'Direct.fill_lanes','Each output','Ordered halves']],
  [[B+'Direct.t_fors_prf_translation','Rust counter','All machine values'],[B+'Direct.block_get','Read a half','Even or odd offset'],[B+'Direct.fill_dual_prf_correct','Batch result','Both dispatches']]
 ]],
 ['Rust WOTS secrets',[
  [[B+'Direct.host_wots_tile','WOTS tile','Adjacent leaves']],
  [[B+'Direct.wots_prf_range_correct','WOTS range','Both configurations']],
  [[B+'Direct.t_wots_prf_correct','Start counter','Packed address'],[B+'Direct.wots_lane','WOTS position','Leaf and chain'],[B+'Direct.fill_lanes','Each output','Ordered halves']],
  [[B+'Direct.t_wots_prf_translation','Rust counter','All machine values'],[B+'Direct.block_get','Read a half','Even or odd offset'],[B+'Direct.fill_dual_prf_correct','Batch result','Both dispatches']]
 ]],
 ['Rust paired secrets',[
  [[B+'Direct.fill_dual_prf_correct','Paired outputs','Even lengths']],
  [[B+'Direct.fill_modes','Dispatch','Bulk and on-core'],[B+'Direct.compress_counter_range_empty_32_correct','Counter range','Full digests'],[B+'Direct.write_pairs','Restore slices','Exact contents']],
  [[B+'Direct.new_core_correct','Compact mode','On-core only'],[B+'Direct.range_blocks','Each call','Empty input'],[B+'Direct.chunks16_get','Split bytes','16-byte nodes']],
  [[B+'Direct.wire16_get','Read a node','Any offset']]
 ]],
 ['Rust secret halves',[
  [[B+'Direct.fill_lanes','All output nodes','Ascending order']],
  [[B+'Direct.fill_dual_prf_correct','Batch result','Two configurations'],[B+'Direct.block_get','Digest selection','Pair and half']],
  [[B+'Direct.write_pairs','Restore slices','Full contents'],[B+'Direct.expand_get','Half index','Even or odd'],[B+'Direct.second_half','Odd position','Last 16 bytes']],
  [[B+'Direct.expand_wire','Packed bytes','Preserve both halves'],[B+'Direct.expand_len','Node count','Two per digest']]
 ]],
 ['Rust stack push',[
  [[B+'Direct.push_correct','Rust push','Heights 1 to 16']],
  [[B+'Direct.stack_run','Initialize loop','Mutable slots'],[B+'Direct.stack_loop','Carry loop','Ordered visits'],[B+'Direct.visits_bind','Return stack','Effect order']],
  [[B+'Direct.nodes_more','Borrow slot','Exact write-back'],[B+'Direct.push_advance','Loop transition','Index and height'],[B+'Direct.push_stop','End iterator','Keep root']],
  [[B+'Direct.push_step','Process a node','Left or right child'],[B+'Direct.nodes_done','Exhaustion','No pending slot']]
 ]],
 ['Rust stack parent',[
  [[B+'Direct.push_step','Process a node','Single iteration']],
  [[B+'Direct.pair_views','Pair writes','Left then right'],[B+'Direct.engine_parent','Parent node','32-byte input'],[B+'Direct.parent_height','Height','Checked addition']],
  [[B+'Direct.segment','Range updates','Disjoint slices'],[B+'Direct.engine_compress_at_n_correct','Truncate','First 16 bytes']],
  [[B+'Direct.view_mut','Mutable view','Preserve outside'],[B+'Direct.compress_ok','Keyed wrapper','Library model']]
 ]],
 ['Rust stack root',[
  [[B+'Direct.stack_keygen','Public key bytes','Reference WOTS leaves']],
  [[B+'Direct.from_keypair_seed_correct','Key seed','Both halves'],[B+'Direct.translated_top','Top root','16,384 leaves'],[B+'Direct.from_parts_correct','Encode key','48 bytes']],
  [[B+'Direct.top_contract','Parent counters','Layer 2, tree 0'],[B+'Direct.drive_root','Root read','Successful writer']],
  [[B+'Direct.subtree_contract','Subtree address','Shifted offset'],[B+'Direct.drive_ok','Run stack','Translated methods'],[B+'Direct.built_root','Root equality','Complete prefix']]
 ]],
 ['Rust stack driver',[
  [[B+'Direct.drive_ok','Repeated pushes','Successful writer']],
  [[B+'Direct.drive_exact','Call sequence','Any writer'],[B+'Direct.play_ok','Replay','Each call returns']],
  [[B+'Direct.stack_new_correct','Zero stack','Every height'],[B+'Direct.push_correct','Rust push','Exact calls'],[B+'Direct.visits_ok','One push','Writer state']],
  [[B+'Direct.stack_loop','Loop','Payload and effects'],[B+'Direct.stack_run','Iteration','Mutable array']]
 ]],
 ['Rust stack writes',[
  [[B+'Direct.complete_once','Exactly one write','Each valid coordinate']],
  [[B+'Direct.emitted_once','Any prefix','Zero or one']],
  [[B+'Direct.unique_writes','No duplicate','Height and index'],[B+'Direct.built_order','Global order','Push then height'],[B+'Direct.built_prefix','Correct value','Completed nodes']],
  [[B+'Direct.push_order','One insertion','Ascending height'],[B+'Direct.built_tracks','All frames','Reference model'],[B+'Stack.lookup_of_ready','Read frame','From invariant']]
 ]],
 ['Rust stack cache',[
  [[B+'Direct.cached_from_stack','Cached signing','Reference signer']],
  [[B+'Cache.compact_bytes','Compact','Heights 7–14'],[B+'Direct.from_events_valid','Cache contents','From callback list'],[B+'Cache.host_bytes','Full cache','Heights 0–14']],
  [[B+'Cache.cached_ok','Path substitution','Signature bytes'],[B+'Direct.top_once','Top coordinates','One write each'],[B+'Cache.slot_decode','Heap index','Height and offset']],
  [[B+'Direct.complete_once','Complete run','All coordinates'],[B+'Direct.top_contract','Layer 2','Parent counters']]
 ]],
 ['Rust stack paths',[
  [[B+'Direct.fors_stack_path','FORS siblings','Every target leaf']],
  [[B+'Direct.fors_contract','Parent inputs','FORS addresses'],[B+'Direct.callback_path','Recover path','Sibling positions']],
  [[B+'Direct.fors_address','Rust counter','Every used node'],[B+'Direct.complete_once','One node','Each coordinate'],[B+'Cache.sibling','Toggle bit','Left or right']]
 ]],
 ['Rust WOTS key',[
  [[B+'Direct.wots_pk_single_core_correct','Compact WOTS key','16 exact bytes']],
  [[B+'Direct.wots_modes','Same function','Both configurations'],[B+'Direct.wots_pk_single_correct','Desktop WOTS key','16 exact bytes']],
  [[B+'Direct.wots_loop_modes','Same loop','All inputs'],[B+'Direct.wots_pk_run','Key computation','All 64 chains'],[B+'Direct.short_inverse','Output bytes','Round trip']],
  [[B+'Direct.wots_pk_all','Low level','16 nodes'],[B+'Direct.wots_collapse','Upper levels','4 nodes and root'],[B+'Direct.reduce_wots','Paper key','Fold of 64']]
 ]],
 ['Rust WOTS groups',[
  [[B+'Direct.wots_pk_all','All 16 groups','Exact positions']],
  [[B+'Direct.wots_pk_loop','Mutable loop','Remaining slots']],
  [[B+'Direct.nodes_done','Stop','No pending slot'],[B+'Direct.wots_pk_step','Next group','Four chains'],[B+'Direct.nodes_more','Store','Restore iterator']],
  [[B+'Direct.wots_chain_counter','Start','First chain'],[B+'Direct.wots_batch','Advance','Four steps each'],[B+'Direct.wots_quad_call','Compress','Group to node']]
 ]],
 ['Rust WOTS chains',[
  [[B+'Direct.wots_batch','Four endpoints','Original order']],
  [[B+'Direct.wots_seed_group','Secret inputs','Two pairs'],[B+'Direct.compress_chains_16_strided_correct','Strided call','Wrapper contract'],[B+'Direct.wchain_correct','One lane','Zero to four steps']],
  [[B+'Direct.compact_wots_group','Secret range','Four outputs'],[B+'Direct.chain_map','Each step','Node conversion'],[B+'Direct.wchain_lane','Lane offset','No wrap']],
  [[B+'Direct.wchain_start','Base address','Step zero'],[B+'Direct.wchain_linear','Stride','Four per lane'],[B+'Direct.offset_exact','Addition','64-bit counter']]
 ]],
 ['Rust WOTS fold',[
  [[B+'Direct.wots_collapse','Upper levels','Sixteen to one']],
  [[B+'Direct.split_root','Split blocks','No remainder'],[B+'Direct.compress_mid_four','Middle level','Four digests'],[B+'Direct.wots_quad_call','Root','Final digest']],
  [[B+'Direct.chunks_four','Grouping','Four by four'],[B+'Direct.compress_many_correct','Batch call','One per counter'],[B+'Direct.engine_compress_at_n_correct','Root call','First 16 bytes']]
 ]],
 ['Rust compact KeyGen',[
  [[B+'Direct.from_seed_core_correct','Key from seed','Compact build']],
  [[B+'Direct.compact_seed_modes','Both builds','Same result'],[B+'Direct.from_seed_correct','Key from seed','Desktop build']],
  [[B+'Direct.no_cache_ok','No cache','Empty callback'],[B+'Direct.keygen_complete','Successful writer','48-byte identifier']],
  [[B+'Direct.calls_complete','All writes','Responsive writer'],[B+'Direct.from_seed_with_cache_writer_correct','Key and cache','Arbitrary writer']],
  [[B+'Direct.writer_run','Constructor','All seeds'],[B+'Direct.writer_events','Callbacks','Height filter'],[B+'Direct.exact_writes','Cache values','All 255 slots']]
 ]],
 ['Rust KeyGen loop',[
  [[B+'Direct.writer_run','Key construction','Translated outer loop']],
  [[B+'Direct.from_keypair_seed_correct','Key derivation','Secret and public'],[B+'Direct.writer_start','All leaves','0 through 16,383'],[B+'Direct.top_state_root','Top root','Paper value']],
  [[B+'Direct.writer_all','Whole run','With writer state'],[B+'Direct.built_root','Tree invariant','Full height'],[B+'Direct.top_contract','Counter contract','Layer 2']],
  [[B+'Direct.writer_prefix','Any prefix','Given initial state'],[B+'Direct.writer_stop','Last iteration','Stop at 16,384']],
  [[B+'Direct.writer_next','One iteration','Hash and push'],[B+'Direct.trace_append','Compose callbacks','Preserve order']],
  [[B+'Direct.top_leaf','WOTS public key','Translated leaf'],[B+'Direct.writer_ctr','Parent counter','Checked casts'],[B+'Direct.push_borrow_correct','Push','Keep writer state']]
 ]],
 ['Rust borrowed writer',[
  [[B+'Direct.borrow_projection','Forget state','Same push result']],
  [[B+'Direct.push_correct','Owned writer','Original translation'],[B+'Direct.push_borrow_correct','Borrowed writer','State returned'],[B+'Direct.visit_forget','Forget state','Ordered calls']],
  [[B+'Direct.borrow_run','Open iterator','Mutable slots'],[B+'Direct.borrow_loop','Push loop','State and events'],[B+'Direct.visit_keep_bind','Callback return','Writer continuation']],
  [[B+'Direct.borrow_advance','Next level','Preserve state'],[B+'Direct.borrow_stop','Stack end','Return writer']]
 ]],
 ['Rust cache slots',[
  [[B+'Direct.exact_writes','Emitted cache','Bytes and indices']],
  [[B+'Direct.cache_write_count','255 writes','Total length']],
  [[B+'Direct.cache_permutation','Slots 1–255','Each exactly once']],
  [[B+'Direct.cache_key_count','Call count','Per slot'],[B+'Direct.cache_contents','Actual contents','16 bytes or absent']],
  [[B+'Direct.schedule_at','In range','Heap address'],[B+'Direct.top_once','Tree values','Reference nodes'],[B+'Direct.schedule_outside','Other indices','No writes']]
 ]],
 ['Rust restored key',[
  [[B+'Direct.restore_slot_one','Restore signer','First cache slot']],
  [[B+'Direct.restored_key','Same signer','Correct root'],[B+'Direct.top_once','Root emitted','One value'],[B+'Direct.schedule_at','Slot to node','Address proof']],
  [[B+'Direct.from_seed_and_root_correct','Restore','Arbitrary root'],[B+'Direct.id_ext','Identifier','Byte equality'],[B+'Direct.from_seed_correct','Recompute','All leaves']]
 ]],
 ['Rust cache to signer',[
  [[B+'Direct.keygen_cached_sign','Key and cache','Reference signing']],
  [[B+'Direct.keygen_complete','Rust key','Writer completes'],[B+'Direct.writes_valid','Cache reader','Emitted values'],[B+'sign_verify','Verification','Reference bytes']],
  [[B+'Direct.from_seed_with_cache_writer_correct','Rust writer','Every callback'],[B+'Direct.schedule_at','Slot selection','Each coordinate'],[B+'Direct.top_once','Contents','Paper nodes']]
 ]],
 ['Rust WOTS signature',[
  [[B+'Direct.wots_sign_capture_single_correct','Compact signing','Key and 1,024 bytes']],
  [[B+'Direct.compact_digits','Signer digits','no_std call'],[B+'Direct.capture_all','16 groups','All output bytes'],[B+'Direct.wots_collapse','Upper fold','16-byte key']],
  [[B+'Direct.wots_mt_unrank_correct','Digest decoding','64 digits'],[B+'Direct.capture_loop','Mutable loop','16 slots'],[B+'Direct.captured_init','Initial buffer','Any contents']],
  [[B+'Direct.captured_done','Coverage','All 64 positions'],[B+'Direct.capture_group','Four chains','One group']]
 ]],
 ['Rust WOTS capture',[
  [[B+'Direct.capture_group','Group result','Key and signature']],
  [[B+'Direct.capture_init','Secret starts','Two pairs'],[B+'Direct.capture_rounds','Four rounds','Alternating buffers'],[B+'Direct.capture_last','Zero digit','After four rounds']],
  [[B+'Direct.wots_seed_group','Lane order','PRF outputs'],[B+'Direct.capture_next','One round','Read then hash'],[B+'Direct.captured_group','Group complete','Four blocks']],
  [[B+'Direct.capture_four','Visit lanes','All four'],[B+'Direct.advance_group','Next buffer','Strided hashes'],[B+'Direct.capture_counter','Counter','Chain and step']],
  [[B+'Direct.capture_scan','One pass','Iterator'],[B+'Direct.advance_lane','Lane step','Paper chain'],[B+'Direct.wchain_addr','Rust address','Field packing']]
 ]],
 ['Rust cut points',[
  [[B+'Direct.capture_scan','Lane scan','Shared iterator']],
  [[B+'Direct.shared_more','Next element','Index order'],[B+'Direct.capture_lane','One chain','Read its digit'],[B+'Direct.shared_done','End of group','No writes']],
  [[B+'Direct.captured_write','Match','Copy 16 bytes'],[B+'Direct.capture_test','Cut point','Exact step'],[B+'Direct.captured_skip','Other step','Leave unchanged']],
  [[B+'Direct.copy16_ok','Rust copy','Mutable view'],[B+'Direct.window_after_write','Preservation','Other blocks']]
 ]],
 ['Rust WOTS readback',[
  [[B+'Direct.capture_readback','Read signature','Recovered key']],
  [[B+'Direct.wots_sign_capture_single_correct','Rust call','Output bytes'],[B+'Direct.capture_bytes','Flattening','Paper order'],[B+'Direct.capture_roundtrip','Verify','Chain endpoints']],
  [[B+'Direct.capture_all','Signature','64 blocks'],[B+'Direct.short_value','Block encoding','16 bytes'],[B+'Direct.reduce_wots','Public key','Fold result']]
 ]],
 ['Rust WOTS chunk',[
  [[B+'Direct.verify_wots_chunk16_correct','256-byte chunk','16-byte result']],
  [[B+'Direct.chunk_chains','16 chains','Exact endpoints'],[B+'Direct.chunk_ctrs','Mutable counters','Four slots'],[B+'Direct.chunk_fold','Group digest','Two levels']],
  [[B+'Direct.chunk_rounds','Stage loop','Four iterations'],[B+'Direct.chunk_words','Counter loop','One per group'],[B+'Direct.first_quad','First level','Four endpoints']],
  [[B+'Direct.chunk_progress','Chain length','Paper cut point'],[B+'Direct.chunk_stage','Step','Active lanes'],[B+'Direct.chunk_word','Counter write','Group address']]
 ]],
 ['Rust WOTS gather',[
  [[B+'Direct.gather_chunk','Select chains','16 positions']],
  [[B+'Direct.gather_scan','Shared scan','Keep lane order'],[B+'Direct.nodes_at','Starting nodes','16-byte blocks']],
  [[B+'Direct.shared_more','Next pair','Index and value'],[B+'Direct.gather_slot','Append lane','Only if active'],[B+'Direct.shared_done','Stop','No more lanes']],
  [[B+'Direct.chunk_selected','Selection test','Step at cut'],[B+'Direct.gather_snoc','Three writes','Inputs and IDs'],[B+'Direct.chunk_ctr','Chain counter','Global index']]
 ]],
 ['Rust WOTS scatter',[
  [[B+'Direct.chunk_batch','Hash and return','Only active lanes']],
  [[B+'Direct.hash_gathered','Hash inputs','In scan order'],[B+'Direct.chunk_scatter','Write results','Indices preserved']],
  [[B+'Direct.front_run','Batch call','Populated part'],[B+'Direct.chunk_scatter_loop','Loop bound','Active count']],
  [[B+'Direct.front_mut','Output borrow','Exact length'],[B+'Direct.front_ok','Input slices','Equal lengths'],[B+'Direct.chunk_scatter_step','Scatter','One result']],
  [[B+'Direct.restore_lane','Slot write','Preserve others'],[B+'Direct.read_cell','Index access','Defined'],[B+'Direct.range_more','Range iterator','Increment once']]
 ]],
 ['Rust WOTS round trip',[
  [[B+'Direct.rust_wots_roundtrip','Sign and read','Same key bytes']],
  [[B+'Direct.wots_sign_capture_single_correct','Write signature','1,024 bytes'],[B+'Direct.capture_roundtrip','Paper rule','Recovered key'],[B+'Direct.layer_bytes','Stream bytes','Retain suffix']],
  [[B+'Direct.capture_all','Output slice','All 64 blocks'],[B+'Direct.stream_wots_layer_correct','Verifier','Four reads'],[B+'Direct.frame_join','Concatenation','Byte order']]
 ]],
 ['Rust WOTS layer',[
  [[B+'Direct.stream_wots_layer_correct','Streaming layer','Any signature']],
  [[B+'Direct.wots_mt_unrank_correct','Step counts','Every digest'],[B+'Direct.layer_loop','Group loop','Reader state']],
  [[B+'Direct.layer_step','Read and verify','256 bytes'],[B+'Direct.layer_filled','Slot order','Four nodes'],[B+'Direct.layer_stop','Last hash','16-byte key']],
  [[B+'Direct.read_piece','Mutable buffer','Write back'],[B+'Direct.layer_chunk','16 chains','Partial digest'],[B+'Direct.layer_last_call','Final address','Level two']],
  [[B+'Direct.frame_restore','Byte windows','No reordering'],[B+'Direct.verify_wots_chunk16_correct','Rust chunk','All positions'],[B+'Direct.middle_key','Paper WOTS key','Quad fold']]
 ]],
 ['Rust WOTS reader',[
  [[B+'Direct.layer_short','Short signature','Every prefix']],
  [[B+'Direct.read_prefix_failure','Partial input','First short read'],[B+'Direct.stream_wots_layer_correct','Rust layer','Exact outcome'],[B+'Direct.frame_join','Frame order','Four pieces']],
  [[B+'Direct.stream_short','Report error','Partial suffix'],[B+'Direct.supply_bytes','Full read','Drop one piece'],[B+'Direct.layer_loop','Four reads','Exact state']],
  [[B+'Direct.layer_fault','Stop on error','Reader exit'],[B+'Direct.layer_step','Continue','Successful read']]
 ]],
 ['Rust FORS bytes',[
  [[B+'Direct.rust_fors_bytes','Streamed FORS','3,072 bytes']],
  [[B+'Direct.paper_selector','Selector','16 indices'],[B+'Direct.stream_fors_correct','Verifier','192 reads'],[B+'Direct.paper_fors_wire','Encoding','Paper order']],
  [[B+'Direct.parse_selector_correct','Bit windows','32 input bytes'],[B+'Direct.fors_loop','Tree loop','16 openings'],[B+'Direct.paper_index','Index values','11 bits each']],
  [[B+'Direct.fors_piece','Opening','12 reads'],[B+'Direct.store_root','Root array','Slot by slot'],[B+'Direct.fors_done','Finish','QuadFold']]
 ]],
 ['Rust FORS path',[
  [[B+'Direct.fors_piece','One opening','Secret and path']],
  [[B+'Direct.fors_leaf','Leaf','Secret hash'],[B+'Direct.fors_walk','Path','11 siblings'],[B+'Direct.fors_compact','Translation','Exact recursion']],
  [[B+'Direct.t_fors_leaf_correct','Leaf address','Index and tree'],[B+'Direct.fors_read','Read sibling','Child order'],[B+'Direct.fors_walk_error','Failed read','Retain error']],
  [[B+'Direct.order_pair_correct','Children','Left and right'],[B+'Direct.fors_address','Node address','Level and index'],[B+'Direct.fors_hash','Parent','Keyed hash']]
 ]],
 ['Rust FORS reader',[
  [[B+'Direct.fors_short','Short input','Every prefix']],
  [[B+'Direct.read_prefix_failure','Reader error','Any schedule'],[B+'Direct.fors_size','Section size','3,072 bytes'],[B+'Direct.stream_fors_correct','Verifier','Reader state']],
  [[B+'Direct.stream_short','Partial read','Reference reader'],[B+'Direct.fors_schedule','192 requests','16 bytes each'],[B+'Direct.fors_loop','Propagate error','Stop at first']],
  [[B+'Direct.piece_lengths','12 requests','One tree'],[B+'Direct.request_split','Concatenation','Failure or next']]
 ]],
 ['FORS loop expansion',[
  [[B+'Flow.Fors.preserves_result','FORS expansion','Control flow']],
  [[B+'Flow.Fors.exact_tree','LLBC trees','11 steps'],[B+'Flow.expand_sound','Expansion rule','Result and state']],
  [[B+'Flow.stop_only','Exit guard','One last test'],[B+'Flow.one_step','One iteration','Exits and repeat']],
  [[B+'Flow.eval_sub','Substitution','Sequence effects']]
 ]],
 ['Layer loop expansion',[
  [[B+'Flow.StreamTop.preserves_result','Layer expansion','Control flow']],
  [[B+'Flow.StreamTop.exact_tree','LLBC trees','3 steps'],[B+'Flow.expand_sound','Expansion rule','Result and state']],
  [[B+'Flow.one_step','One iteration','Branch handling'],[B+'Flow.stop_only','Exit guard','One last test']],
  [[B+'Flow.eval_sub','Substitution','Sequence effects']]
 ]],
 ['Rust message recheck',[
  [[B+'Direct.rust_recheck','Stable recheck','Two passes']],
  [[B+'Direct.export_hash_correct','First hash','Salt key'],[B+'Direct.chunk_emits','Producer','Any partition'],[B+'Direct.hash_message_with_recheck_correct','Second pass','Two keys']],
  [[B+'Direct.hash_message_with_correct','One hash','Length and digest'],[B+'Direct.updates_correct','Many updates','Write-back']],
  [[B+'Direct.sink_update_correct','Single update','Any byte slice'],[B+'Direct.sink_join','Concatenation','Count and bytes'],[B+'Direct.sink_back_ok','Release','Keep both hashes']]
 ]],
 ['Rust message updates',[
  [[B+'Direct.sink_update_overflow','Length limit','At 2⁶⁴ bytes']],
  [[B+'Direct.sink_update_correct','Update','Exact outcome']],
  [[B+'Direct.sink_push_correct','Push bytes','One or two hashes']],
  [[B+'Direct.usize_to_u64','Length cast','Pointer width'],[B+'Direct.checked_count','Checked sum','No wraparound'],[B+'Direct.recheck_bytes','Two hashes','Same bytes']],
  [[B+'Direct.usize_bound','Size bound','32 or 64 bits'],[B+'Direct.recheck_loop','Chunk loop','16,384 bytes']]
 ]],
 ['Streaming security',[
  [[B+'Direct.streaming_bound','Security bound','Exactly one frame']],
  [[B+'Direct.streaming_wins_iff','Game equality','Per user'],[B+'Direct.streamingWins','Oracle','Reference Sign'],[B+'executable_bound','Paper bound','Conditional']],
  [[B+'Direct.key_output','Compact keys','Both builds'],[B+'Direct.key_bytes','Key bytes','Unique result'],[B+'Direct.strictAccept','Framing','Exact length']]
 ]],
 ['Rust framed verification',[
  [[B+'Direct.strict_iff','Acceptance','One whole frame']],
  [[B+'Direct.host_verify_streaming_correct','Public API','Any stream']],
  [[B+'Direct.wrapper_stream','Delegation','Verifier crate'],[B+'Direct.rust_stream_all','First frame','Any identifier']],
  [[B+'Direct.verifier_from_bytes','Load key','48 bytes'],[B+'Direct.verifier_all_bytes','Stream result','All lengths'],[B+'Direct.every_message','Producer','Every message']]
 ]],
 ['Rust verifier bytes',[
  [[B+'Direct.verifier_all_bytes','Stream result','Any length']],
  [[B+'Direct.verifier_bytes','Full input','Keep suffix'],[B+'Direct.verifier_incomplete','Short input','Reader error']],
  [[B+'Direct.signature_decode','Decode','6,656 bytes'],[B+'Direct.split_correct','Public key','32 plus 16'],[B+'Direct.verify_streaming_correct','Verifier','Decision or error']],
  [[B+'Direct.signature_wire','Read order','Exact bytes'],[B+'Direct.after_message','Process','All sections']]
 ]],
 ['Rust streaming verifier',[
  [[B+'Direct.verify_streaming_correct','Verifier','Decision or error']],
  [[B+'Direct.first_read','Read salt','32 bytes'],[B+'Direct.after_rand','Message','Hash input'],[B+'Direct.after_message','Decision','Hash and trees']],
  [[B+'Direct.split_public','Key fields','Seed and root'],[B+'Direct.hash_message_with_correct','Producer','Byte contract'],[B+'Direct.run_layers','Hypertree','Three layers']],
  [[B+'Direct.layers_loop','Layer loop','Check final root']]
 ]],
 ['Rust stream layers',[
  [[B+'Direct.run_layers','Hypertree','Three layers']],
  [[B+'Direct.layers_loop','Layer loop','All stages']],
  [[B+'Direct.next_layer','Step','Key and path'],[B+'Direct.final_layer','Final root','Decision']],
  [[B+'Direct.layer_read','Coordinates','Tree and leaf'],[B+'Direct.wots_request','WOTS key','1,024 bytes'],[B+'Direct.path_request','Path','Layer height']],
  [[B+'Direct.coordinate_at','Index table','Checked access'],[B+'Direct.stream_wots_layer_correct','Verify layer','Four reads'],[B+'Direct.requests_path','Read siblings','In order']]
 ]],
 ['Rust stream schedule',[
  [[B+'Direct.signature_read_count','Read count','235 reads']],
  [[B+'Direct.signature_schedule','Exact schedule','6,656 bytes']],
  [[B+'Direct.fors_schedule','FORS','192 reads'],[B+'Direct.layer_schedule','Per layer','WOTS and path']],
  [[B+'Direct.wots_schedule','Blocks','4 × 256 bytes'],[B+'Direct.node_lengths','Path nodes','16 bytes each']]
 ]],
 ['Rust stream errors',[
  [[B+'Direct.verify_streaming_message_error','Producer error','After salt read']],
  [[B+'Direct.first_read','Read salt','32 bytes'],[B+'Direct.after_rand_failed','Hash failure','Return error']],
  [[B+'Direct.verify_decompose','Control flow','Expanded loop'],[B+'Direct.split_public','Key fields','Seed and root'],[B+'Direct.hash_message_failed','Callback','Propagate error']]
 ]],
 ['Rust signed subtree',[
  [[B+'Direct.subtree_paper','Paper outputs','Aligned base']],
  [[B+'Direct.stream_subtree_compact_correct','Subtree','All outputs'],[B+'Direct.aligned_result','Alignment','Global indices'],[B+'Direct.sub_signature','Signature','1,024 bytes']],
  [[B+'Direct.sub_loop','Leaf loop','All targets'],[B+'Direct.path_aligned','Global path','Same siblings'],[B+'Direct.capture_bytes','Chain outputs','64 blocks']],
  [[B+'Direct.sub_next','Loop step','Target or other'],[B+'Direct.build_aligned','Global root','Subtree index'],[B+'Direct.sibling_aligned','Index change','Local to global']]
 ]],
 ['Rust subtree loop',[
  [[B+'Direct.stream_subtree_compact_correct','Subtree','Three outputs']],
  [[B+'Direct.sub_loop','All leaves','Exact range'],[B+'Direct.sub_auth','Siblings','Every level'],[B+'Direct.sub_root_bytes','Root','16 bytes']],
  [[B+'Direct.sub_next','Loop step','One leaf'],[B+'Direct.recorded_auth','Path bytes','Callback output'],[B+'Direct.built_root','Stack root','Paper tree']],
  [[B+'Direct.sub_capture','Selected leaf','WOTS bytes'],[B+'Direct.sub_public','Other leaves','Public keys'],[B+'Direct.sub_push','Merge','Keep siblings']]
 ]],
 ['Rust sibling writes',[
  [[B+'Direct.sub_auth','Path','Low to high']],
  [[B+'Direct.recorded_auth','Stored path','All levels']],
  [[B+'Direct.record_slot','Final value','Last write'],[B+'Direct.complete_once','Uniqueness','One visit'],[B+'Direct.auth_slot','Sibling','Paper path']],
  [[B+'Direct.sibling_slot','Array slot','Selected height'],[B+'Direct.emitted_once','Prefix','Every node']]
 ]],
 ['Rust subtree merge',[
  [[B+'Direct.sub_push','Merge','Preserve state']],
  [[B+'Direct.sub_ctr','Parent index','Offset and level'],[B+'Direct.push_borrow_correct','Push','Writer returned'],[B+'Direct.record_keep','Write-back','Recorded nodes']],
  [[B+'Direct.ht_address','Hash address','Absolute index'],[B+'Direct.borrow_loop','Stack loop','Borrowed state'],[B+'Direct.note_sibling','Store sibling','Height and index']]
 ]],
 ['Rust FORS signing',[
  [[B+'Direct.fors_sign_paper','Paper output','Whole section']],
  [[B+'Direct.signed_selector','Selection','Tree and leaves'],[B+'Direct.fors_sign_compact_correct','Signer','16 records'],[B+'Direct.signed_fors_key','Returned key','First digest']],
  [[B+'Direct.parse_selector_correct','Selector','All bits'],[B+'Direct.sign_trees','Tree loop','16 iterations'],[B+'Direct.signed_root','Individual root','2,048 leaves']],
  [[B+'Direct.shared_all','Iterator','All inputs'],[B+'Direct.tree_next','Loop step','One record'],[B+'Direct.signed_leaves','Leaf hashes','Paper values']]
 ]],
 ['Rust FORS readback',[
  [[B+'Direct.fors_sign_stream','Read back','3,072 bytes']],
  [[B+'Direct.fors_sign_compact_correct','Sign','Write records'],[B+'Direct.fors_readback','Read section','After salt'],[B+'Direct.stream_fors_correct','Verify','Recover key']],
  [[B+'Direct.signer_fold','Root fold','16 roots'],[B+'Direct.fors_record_region','Byte range','32 to 3,103'],[B+'Direct.fors_size','Length','192 × 16']],
  [[B+'Direct.series_roots','Root array','All indices'],[B+'Direct.put_exact','Replacement','Keep neighbors'],[B+'Direct.fors_schedule','Requests','192 buffers']]
 ]],
 ['Rust FORS groups',[
  [[B+'Direct.sign_quads','Tree loop','512 groups']],
  [[B+'Direct.quad_next','Four leaves','One step']],
  [[B+'Direct.sign_batch','Derive','Two pairs'],[B+'Direct.raw_four','Opening','Copy if selected'],[B+'Direct.leaf_four','Insert','Stack of 11']],
  [[B+'Direct.sign_leaf_batch','Leaf hashes','Four lanes'],[B+'Direct.raw_next','Selection','Test each index'],[B+'Direct.leaf_next','Push','One node']],
  [[B+'Direct.sign_leaf_lane','Counter','Consecutive'],[B+'Direct.fors_take','Secret write','Order preserved'],[B+'Direct.fors_push','Merge','Save siblings']]
 ]],
 ['Rust FORS record',[
  [[B+'Direct.record_bytes','Record','192 bytes']],
  [[B+'Direct.record_outside','Other bytes','Preserved'],[B+'Direct.record_part','Contents','All 12 fields'],[B+'Direct.put_fields','Layout','16 bytes each']],
  [[B+'Direct.outside_writes','Other fields','No change'],[B+'Direct.record_secret','Secret','First field'],[B+'Direct.writes_at','Siblings','Low to high']],
  [[B+'Direct.field_write','Byte write','Exact offset'],[B+'Direct.note_field','Callback','Select sibling']]
 ]],
 ['Rust FORS callback',[
  [[B+'Direct.fors_push','Insert leaf','11 levels']],
  [[B+'Direct.sign_ctr','Parent index','Within bounds'],[B+'Direct.push_borrow_correct','Stack update','Writer returned'],[B+'Direct.fors_keep','Writer','Carry state']],
  [[B+'Direct.fors_address','Counter','Tree and node'],[B+'Direct.borrow_loop','Push loop','Borrowed state'],[B+'Direct.fors_note','Sibling write','One field']],
  [[B+'Direct.shift_index','Shift','Target leaf'],[B+'Direct.record_offset','Position','Within signature'],[B+'Direct.copy_field','Copy','16 bytes']]
 ]]
]
const meaning={
 [B+'Direct.fors_sign_paper']:'Given the signer’s public identifier, the translated selector and no_std FORS signer produce exactly the paper’s 3,072 bytes and the public key used by the first WOTS layer. The salt and later bytes are unchanged.',
 [B+'Direct.fors_sign_stream']:'The translated streaming verifier reads the actual bytes placed in the frame by the translated FORS signer. They yield the same 16-byte key for every allowed selector, with any suffix left in place.',
 [B+'Direct.fors_sign_compact_correct']:'The selector has one 30-bit index and sixteen 11-bit indices. The compact signer writes sixteen records, each with one secret and eleven siblings, and folds the sixteen tree roots.',
 [B+'Direct.sign_quads']:'The proof follows all 512 groups of four leaves for one tree. Both temporary arrays start with arbitrary contents.',
 [B+'Direct.record_bytes']:'The 192-byte record in the output contains one selected secret and all eleven path nodes, in order. All other bytes are unchanged.',
 [B+'Direct.subtree_paper']:'For an aligned leaf range, the translated compact signer returns the paper’s subtree root and authentication path. Its 1,024 WOTS signature bytes agree for every digest and initial buffer of the required size.',
 [B+'Direct.stream_subtree_compact_correct']:'The signer visits the full leaf range once. Only the selected leaf emits WOTS signature bytes. The returned root and sibling array match the tree built from public keys.',
 [B+'Direct.aligned_result']:'When the starting leaf is a multiple of the subtree size, local parent and sibling indices give the same nodes as their positions in the whole tree.',
 [B+'Direct.sub_push']:'Each translated push returns both the updated stack and the sibling array after all callbacks. The parent address includes the shifted starting leaf.',
 [B+'Direct.streaming_bound']:'The paper’s conditional bound transfers to both translated compact KeyGen modes and the translated public verifier when acceptance requires exactly one complete signature. This game uses the Lean reference signing oracle.',
 [B+'Direct.strict_iff']:'The public Rust streaming wrapper with a reference reader and an exact length check accepts precisely the candidate bytes accepted by the executable Lean verifier.',
 [B+'Direct.rust_stream_all']:'For any 48-byte identifier and message below 2⁶⁴ bytes, a short input gives a reader error. A complete input returns the paper decision on its first 6,656 bytes. A producer supplies the message one byte at a time.',
 [B+'Direct.verify_streaming_correct']:'Any reader fulfilling the stated requests and any producer emitting the message in order give the paper decision or a propagated reader error. Producer errors have a separate proof.',
 [B+'Direct.signature_read_count']:'For every well-formed signature, the 235 requested buffers cover a total of 6,656 bytes. The wire proof identifies their exact order and contents.',
 [B+'Direct.keygen_stream']:'Keys from both compact constructors accept a reference signature followed by any suffix. The conditional security theorem additionally requires an exact-length signature field.',

 [B+'Direct.rust_recheck']:'The same message can be partitioned differently between passes. The recheck digest and byte count agree, and the second pass also yields the independently keyed message digest.',
 [B+'Direct.sink_update_correct']:'One update appends exactly the input slice to each active hash and updates the checked byte count. The result includes the write-back function.',
 [B+'Direct.sink_update_overflow']:'A cumulative length of 2⁶⁴ bytes or more reaches the documented panic branch before either hash is updated.',
 [B+'Direct.hash_message_with_correct']:'Under the producer contract the Rust function returns the full keyed digest and the exact byte count.',
 [B+'Direct.hash_message_with_recheck_correct']:'The second pass returns two keyed digests of the same message and a shared byte count.',
 [B+'Direct.rust_fors_bytes']:'For every well-formed signature, public seed and selector input, the translated selector and FORS reader recover the paper key from its exact encoding and leave the suffix untouched.',
 [B+'Direct.stream_fors_correct']:'A stateful reader supplies sixteen opening records. The translated function returns the key or propagates the first reader error and the state at that point.',
 [B+'Direct.fors_piece']:'One secret and eleven sibling nodes determine the tree root. The proof covers errors at all twelve reads.',
 [B+'Direct.fors_short']:'The reference reader reports an error on every shorter prefix of the 3,072-byte FORS section.',
 [B+'Direct.fors_compact']:'The recursive definition used by the induction is definitionally equal to the translated loop body.',
 [B+'Flow.Fors.preserves_result']:'Each result of the expanded control tree has an execution of the original inner loop with the same exit and state. V11 covers the mapping from Charon output to these trees.',
 [B+'Flow.StreamTop.preserves_result']:'Returning a result in the three-layer expansion preserves the exit and state of the original control tree. This theorem concerns the loop transformation.',
 [B+'Direct.rust_wots_roundtrip']:'For any original buffer of the required length, the bytes actually written by the translated no_std signing routine give the same public key in the translated streaming verifier. The reader leaves every later byte in place.',
 [B+'Direct.stream_wots_layer_correct']:'The layer takes four 256-byte reads in order and returns the paper key. If a read fails, the layer carries the exact error and updated reader state out of the loop.',
 [B+'Direct.layer_short']:'For every prefix shorter than 1,024 bytes, the reference reader reports an error in the translated WOTS loop.',
 [B+'Direct.layer_step']:'One successful 256-byte read fills the 16 mutable blocks passed directly to the chunk proof.',
 [B+'Direct.verify_wots_chunk16_correct']:'The verifier reads 16 arbitrary signature blocks at one of four chunk positions. It returns the paper’s intermediate digest for those chains. All scratch arrays may have any starting values.',
 [B+'Direct.chunk_progress']:'Each chain begins at its own cut point. Each later round adds exactly one hash to that chain.',
 [B+'Direct.gather_chunk']:'The scan copies exactly the active inputs, counters and original positions into the fronts of three scratch arrays in the same order.',
 [B+'Direct.chunk_batch']:'If the count is zero, the group stays unchanged. Otherwise a batch call hashes exactly the active prefix, and the loop places results back into the original lanes.',
 [B+'Direct.wots_sign_capture_single_correct']:'For any initial 1,024 bytes, the no_std routine emits all 64 paper signature blocks and the expected 16-byte key. K12 and K14 cover the hash contracts and caller configuration.',
 [B+'Direct.capture_readback']:'A reader that takes all 64 blocks in order from the Rust result reconstructs the returned key with the paper verification rule.',
 [B+'Direct.capture_group']:'For one group of four chains, the translated loop records each required signature value and returns the hash of the final endpoints.',
 [B+'Direct.capture_test']:'The Rust equality test selects exactly the paper cut point for this chain. A zero digit selects the final endpoint.',
 [B+'Direct.captured_write']:'The 16-byte write fills the intended window and preserves every previously completed block.',
 [B+'Direct.capture_wrong_size']:'Buffers of any other length make the Rust assertion fail before digit calculation.',
 [B+'Direct.from_seed_correct']:'The translated CompactSignet constructor returns the original seed, the expected signing key and the 48 paper public key bytes for every seed. Hashing and startup use explicit contracts.',
 [B+'Direct.from_seed_with_cache_writer_correct']:'The constructor runs the same calls in the same order as the proved cache schedule. A writer can maintain mutable state. The result also accounts for a writer that fails.',
 [B+'Direct.borrow_projection']:'The adapter keeps the captured writer state. Projecting that state away recovers the by-value push result for valid indices and the supplied parent counter contract.',
 [B+'Direct.restore_slot_one']:'Using the root emitted to cache slot 1 and the same seed recovers the exact signer produced by full initialization.',
 [B+'Direct.from_seed_and_root_correct']:'Restoration uses the supplied root directly. The resulting public identifier matches key generation exactly when that root is correct.',
 [B+'Direct.keygen_cached_sign']:'The translated key constructor supplies the identifier and the cache. The signer and verifier in this statement use the Lean reference definitions.',
 [B+'Direct.cache_contents']:'For each index from 1 to 255 the emitter supplies a single block containing the reference node. There are no calls at any other slot.',
 [B+'Direct.wots_pk_single_correct']:'For any secret key, public seed and address inside the protocol fields, the desktop translation produces the paper WOTS public key byte for byte. External hashing uses the contracts in audit K12.',
 [B+'Direct.wots_pk_single_core_correct']:'The compact translation computes the same public key. Its range call uses the compact hash engine constructor.',
 [B+'Direct.wots_pk_all']:'The mutable iterator stores all sixteen compressed groups in order. The result is independent of the initial scratch bytes.',
 [B+'Direct.wots_batch']:'Each four-chain group starts from the correct two secret pairs and advances every lane by four steps.',
 [B+'Direct.wots_collapse']:'The final sixteen nodes form four full 64-byte blocks with no remainder. The last call compresses all four intermediate results in order.',
 [B+'Direct.push_correct']:'One translated insertion has the same effects as the ordered callback list and the pure update of pending siblings and root. The writer may carry state or fail.',
 [B+'Direct.stack_loop']:'The loop borrows one slot per height. An even index stores the child. An odd index hashes it with the pending left sibling and advances to the parent.',
 [B+'Direct.push_step']:'A single Rust iteration agrees with this callback and index transition for every stack state and both parities.',
 [B+'Direct.stack_keygen']:'Given the reference WOTS leaves and a successful writer, the translated constructors and stack methods produce the public key bytes. A Lean driver supplies the outer loop and closure arguments.',
 [B+'Direct.drive_ok']:'When every call to the writer succeeds, repeated calls to the translated constructor and push method return the specified stack state.',
 [B+'Direct.drive_exact']:'The Lean driver and the explicit callback schedule have equal modeled effects, including when a callback fails.',
 [B+'Direct.complete_once']:'Every valid node in the completed tree appears in the callback list exactly once and equals the reference node at that height and index.',
 [B+'Direct.emitted_once']:'After any prefix of leaves, every completed node appears exactly once. No unfinished coordinate has been emitted.',
 [B+'Direct.built_order']:'Callbacks are ordered by the leaf that completes each node. When several nodes finish together, lower heights come first.',
 [B+'Direct.cached_from_stack']:'Materializing the full or compact cache from the proved callback list makes the reference cached signer return the exact original signature.',
 [B+'Direct.fors_stack_path']:'The FORS sibling nodes selected from the complete callback list are exactly the paper authentication path, for every target index.',
 [B+'Direct.callback_path']:'For each height, toggling the low bit identifies the unique sibling. Reading these callback values builds the reference authentication path.',
 [B+'Direct.host_fors_chunk']:'One desktop batch contains four adjacent trees. For every tree and leaf, the translated range output is the corresponding paper secret.',
 [B+'Direct.host_wots_tile']:'The tile has 64 secret nodes per WOTS leaf. Every output agrees with the paper, even when a batch spans multiple leaves.',
 [B+'Direct.fors_prf_range_correct']:'For both Rust configurations, the initial counter and every subsequent pair produce the correct FORS secrets throughout the requested range.',
 [B+'Direct.wots_prf_range_correct']:'Both configurations produce the WOTS-MT secrets in chain order, advancing to the next leaf after chain 63.',
 [B+'Direct.fill_lanes']:'Given the counter identity for a family of secrets, every output position gets the correct half of its keyed digest.',
 [B+'Direct.fill_dual_prf_correct']:'For even output lengths, the two translations return identical slices. The proof accounts for the length checks, the dispatch threshold and both mutable views.',
 [B+'Direct.fill_modes']:'The desktop branch and the on-core-only branch are extensionally equal because their modeled engines use the same keyed function.',
 [B+'Direct.block_get']:'Position i uses digest number floor(i / 2). Even positions take the first 16 bytes and odd positions take the last 16.',
 [B+'Direct.ratchet_to_salt']:'Two successful draws in the entropy model give the bytes for the translated seed constructor and salt key. Applying the reference digest to that key gives the signing salt for every permitted message.',
 [B+'Direct.signer_salt_key']:'For every 64-byte seed and 32-byte signing input, the translated key and salt routines feed the correct digest key to the reference hash.',
 [B+'Direct.from_keypair_seed_correct']:'The translated constructor splits the secret and public halves, then derives the secret PRF key. Every checked slice operation succeeds.',
 [B+'Direct.seed_key']:'The copied secret is the hash key. The copied public seed is the full 32-byte input. The derived key equals the paper PRF.',
 [B+'Direct.seed_and_id']:'Packing a reference key and running both translated constructors returns its secret and public seed and the exact public identifier when supplied the reference tree root.',
 [B+'Direct.key_id']:'The Rust identifier constructor applied to the reference top root produces the exact public key returned by KeyGen.',
 [B+'Direct.from_parts_correct']:'The two writes populate all 48 bytes, in the same order as the paper encoding.',
 [B+'Direct.id_decode']:'Every 48-byte array is preserved by construction and reading. Its public seed and root agree with the paper decoder.',
 [B+'Direct.ensure_init_correct']:'This statement follows from modeling external initialization as successful. Each deployment needs an independent check of that assumption.',
 [B+'Direct.ht_path_bytes']:'For a sequence of complete 16-byte siblings followed by any suffix, the translated loop consumes exactly the siblings and returns the paper root.',
 [B+'Direct.stream_ht_path_correct']:'The Rust path and the paper agree at every supported height, given successful reads with the specified bytes and the modeled keyed compression function.',
 [B+'Direct.stream_ht_path_failed']:'After any shorter successful prefix, a callback error returns the reader error and its updated state.',
 [B+'Direct.ht_prefix']:'Running the translated path over a prefix leaves the reference intermediate root, next index, correct reader state and remaining loop count.',
 [B+'Direct.ht_read']:'The current node and a 16-byte sibling form a parent. The low index bit selects their order. Shifting the index gives the parent coordinate.',
 [B+'Direct.fold_fors_quad_correct']:'All 16 input roots are grouped into four blocks. Four batch outputs feed one last call and yield the reference FORS root.',
 [B+'Direct.fold_batch']:'The proof follows two rounds of keyed compression with the ordered lane contract. Platform selection remains a release check.',
 [B+'Direct.order_pair_correct']:'Both slice writes succeed. The first 16 bytes hold the left child and the second 16 bytes hold the right child, independent of the original destination.',
 [B+'Direct.ct_eq_48_correct']:'The identifier comparison returns true exactly when all 48 bytes match. Both halves are checked through the external Hash equality model.',
 [B+'Direct.ct_eq_16_correct']:'After equal zero padding, equality of the two 32-byte arrays is equivalent to equality of the 16 input bytes.',
 [B+'Direct.x86_compare']:'The x86-64 symbol implements the Hash equality interface on readable inputs. The result includes the ordered load addresses.',
 [B+'Direct.arm_compare']:'The Arm Linux code returns the equality bit and issues four paired reads in the modeled instruction order.',
 [B+'Direct.darwin_compare']:'The Apple Silicon object has a separate byte certificate. This theorem checks its comparison result and logical read addresses.',
 [B+'Direct.paths_agree']:'For every digest, the digits returned by the streaming verifier determine the exact active list used by the slice verifier. The same theorem checks the sum and all five counts.',
 [B+'Direct.wots_mt_unrank_correct']:'The translated streaming verifier succeeds and returns the 64 digits prescribed by the paper.',
 [B+'Direct.otherDigits_ok']:'The last three passes may overwrite earlier entries in the remaining list. Their writes preserve every unread element.',
 [B+'Direct.remaining_write']:'Each write to the remaining list lands at or behind the current read position.',
 [B+'Direct.wots_mt_unrank_active_correct']:'The translated function succeeds on every digest. It returns exactly the nonzero chain numbers in descending digit groups, with each group in channel order.',
 [B+'Direct.active_result']:'The number and order of remaining entries after each mask suffice to justify every checked write and group length.',
 [B+'Direct.partition_active_buckets_correct']:'Three passes classify the first 41 bytes of a slice. Counts 14, 12 and 9 leave six entries. Copying the groups in reverse order produces the active array.',
 [B+'Buckets.order_ok']:'Recover the same channel order either by applying masks to shrinking lists or by filtering the original list by the final digit.',
 [B+'Direct.scatter_run']:'Both buffers receive every byte at their current write index. Only one counter advances. The final counts ensure one spare slot for a write that is later discarded.',
 [B+'Direct.wots_mt_unrank_masks_correct']:'For every digest, the translated Rust mask computation succeeds. The four 64-bit masks equal the selected positions in the four reference unrankings.',
 [B+'Direct.schedule_exact']:'Expanding the four phases in Lean gives exactly the translated unrolled routine. This checks the order of every update and every checked conversion.',
 [B+'Direct.schedule_ok']:'All four accumulators reach the required masks, including the two conversions from wide to narrow words.',
 [B+'Direct.scans_ok']:'For every valid set of ranks, starting the scans at the Rust coefficients yields the four reference masks.',
 [B+'Direct.ranks_exact']:'The two little-endian words produce four ranks in the same order and at the same bit boundaries as the specification.',
 [B+'Machine.from_bytes']:'A successful decode and a register proof connect the return value to both the counter expression and the result of the lowering pass.',
 [B+'Machine.decode']:'Decode only the register instructions observed here. Reject other encodings, bytes outside 0–255, missing returns or trailing data.',
 [B+'Direct.x86_t_wots_chain_hax']:'For every initial register file, read the five arguments at their Rust widths. The translated function succeeds and its value equals the modeled return in RAX.',
 [B+'Direct.arm_t_wots_chain_hax']:'Under the AArch64 model, decoding the Linux symbol gives the translated Rust value in X0 for all initial register contents.',
 [B+'Direct.darwin_t_wots_chain_hax']:'The Darwin object is checked independently. Its modeled X0 result agrees with the translated Rust function for every register file.',
 [B+'Host.success']:'With valid cached nodes and successful draw and mix, the modeled desktop signer returns the reference bytes and verification succeeds. The shared counter advances exactly twice.',
 [B+'Host.generated_key']:'A successful key generation advances the shared counter once and leaves the signing ratchet key unchanged. The cache initializer yields the reference public key.',
 [B+'Host.producer_fail']:'A producer error on either pass leaves the post-draw randomness state. No signature or subsequent mix is produced.',
 [B+'Host.mix_exhausted']:'If the draw reaches the last counter value, a successful message feed cannot proceed past the mix.',
 [B+'Direct.from_message']:'For the selector digest computed by the Lean suite, the two translated Rust functions return the same indices, trees and leaves as the paper. The Rust hash implementation remains a separate obligation.',
 [B+'Direct.parse_selector_correct']:'Every 32-byte array produces the specified sixteen FORS indices and 30-bit hypertree value under the translated Rust semantics. The mutable iterator uses an explicit adapter that still needs independent audit.',
 [B+'Direct.ht_coords_correct']:'For every valid 30-bit index the translated function returns the three tree and leaf coordinates with successful checked casts.',
 [B+'Direct.run']:'Each iteration consumes one element. The loop terminates and writes the selected values in enumeration order through the returned continuation.',
 [B+'Direct.t_wots_chain_correct']:'The translated constructor succeeds on all in-range fields. Its result equals both the reference counter and the output of the verified stack compiler.',
 [B+'Direct.top_heap_slot_correct']:'Every valid layer-two coordinate maps to the reference heap slot, stays in range and can be decoded to the original height and node.',
 [B+'Cns.digits_ok']:'For any 16 bytes, the modeled verifier’s shift and wrapping-multiply recurrence selects the same WOTS digits as the reference. The last merge uses the paper routine.',
 [B+'Cns.table']:'The kernel evaluates both coefficient updates at every combination of 63 positions and 24 remaining bucket sizes. The rank itself stays arbitrary.',
 [B+'Cns.host_digits_ok']:'The model of speculative paired selection agrees for all inputs. The final lookup uses the rule that constructs a table entry. Physical table storage and scatter still need review.',
 [B+'Stack.compact_key_sign']:'Starting with the seed pair, the stack builds the root and all upper cache entries. The compact signer reads them and emits the reference signature for every message and signing input.',
 [B+'Stack.invariant']:'After any prefix of the leaves, a level stores a pending left child whenever the number of nodes seen there is odd. The recorded callbacks contain every completed node.',
 [B+'Runtime.compact_stream']:'For stable message bytes and correct compact cache reads, both normal and hardened executions release the ordinary signature in this deterministic model.',
 [B+'Runtime.recheck']:'The recheck compares lengths and salts. The proof derives the exact digest and selector for the second pass without assuming equal salts imply equal messages.',
 [B+'Runtime.release_check']:'The release decision requires verification with the precomputed selector. Hardened mode additionally requires equality of the two signature digests.',
 [B+'Runtime.stop_wipes']:'A failed modeled final check leaves 6,656 zeros in the output buffer. Compiler retention and physical erasure are external checks.',
 [B+'Cache.compact_bytes']:'For a stable, correct height-7 through height-14 cache, the compact path yields the exact same signature bytes as the reference signer.',
 [B+'Cache.host_bytes']:'For a stable, correct full cache, the cached path yields the same bytes as the reference signer.',
 [B+'Cache.compact_ok']:'Rebuild the 128-leaf subtree. Compare its root with the stored node and hash the upper siblings to the key’s root. This proves the valid-cache case.',
 [B+'Entropy.signing_draw']:'After a successful signing draw, the key-generation key is unchanged. The first 32 XOF bytes replace the signing key and the remaining 32 become the signing coins.',
 [B+'Entropy.keygen_draw']:'A successful key draw absorbs both OS inputs and the little-endian count. It replaces the key-generation key and returns exactly 64 keypair bytes.',
 [B+'Entropy.counts_unique']:'Every successful serialized trace uses distinct counter values. Backups, restart and external synchronization are outside this model.',
 [B+'Selector.message_selector']:'The overlapping byte reads, masks and shifts used in the verifier model return the paper’s FORS indices and hypertree index for every possible digest.',
 [B+'Selector.slot_ok']:'Each three-byte window contains the correct 11-bit value, including fields crossing a byte boundary.',
 [B+'Stream.check_ok']:'The read schedule consumes exactly the first signature and preserves the remaining input. Short input fails. The application decides whether to reject trailing bytes.',
 [B+'Stream.recover_ok']:'The functional model of staged verification reconstructs the paper’s root for every decoded signature, even when the verifier will reject it.',
 [B+'Stream.lane_ok']:'Testing each of four possible steps against the digit produces exactly the required suffix of a WOTS chain.',
 [B+'executable_bound']:'Bounds the probability of a fresh, accepted message and signature pair for one user among up to 10¹⁵ users. The result depends on the primitive terms below.',
 [B+'wins_iff']:'The event defined with the executable signer and Boolean verifier agrees with the paper’s byte game on every trial.',
 [B+'suite']:'Instantiates the paper’s two hash parameters with keyed BLAKE3. The same suite drives key derivation, signing and verification.',
 [C+'slincs128_packed_capped_mu_suf_cma']:'The paper’s main theorem assumes abstract short and message hashes. A legal strategy respects both total and per-user signing budgets.',
 [B+'verify_iff']:'For every key and signature byte string and every permitted message, the Boolean verifier returns true exactly when the paper’s byte predicate holds.',
 [B+'short']:'Selects the first 32 bytes of keyed output block t. Each structured call uses a counter below 2⁵⁸.',
 [C+'capped_byte_bound']:'Proves the good-seed weight is positive and bounds the byte-game event after clearing denominators.',
 [B+'decoded_wellFormed']:'Every successfully decoded signature has 16 FORS paths of length 11 and three hypertree paths of lengths 8, 8 and 14.',
 [B+'block']:'Uses the C2SP compression function with the root flag set and serializes the low half of its output.',
 [C+'telescope']:'Combines two PRF differences, target collision resistance, three UD hops, ITSR, O-PRE and PRE with the seed exception.',
 [B+'sign_verify']:'For any pair of 32-byte seeds, signing coins and message below 2⁶⁴ bytes, verifying the generated signature with the derived public key succeeds.',
 [B+'wins']:'Keys, signing responses and acceptance use the executable algorithms. Freshness is measured against the selected user’s own history.',
 [B+'keyGen']:'Derives the top root from the WOTS secrets and encodes the public seed followed by the 16-byte root.',
 [B+'sign']:'Derives the salt from explicit signing coins, signs along the visited path and encodes the five signature sections.',
 [B+'verify']:'Decodes both wire inputs and compares the reconstructed root to the key. Failed decoding returns false.',
 [B+'fast_eq']:'The native WOTS implementation computes the same suite as the mathematical definitions. Lean uses this equality during compilation.',
 [F+'digits_ok']:'The table-based implementation returns exactly the paper’s WOTS digits for every 16-byte digest.',
 [B+'digest_eq']:'For every key and byte list, the raw digest equals the first 32 bytes of C2SP keyed BLAKE3.',
 [B+'Codegen.result']:'Every expression in the restricted counter language lowers to a program that returns its exact 64-bit value. Parsing and Rust printing are separate review obligations.',
 [B+'accepted_lengths']:'Every accepted pair has exactly 48 key bytes and 6,656 signature bytes.',
 [B+'signature_length']:'Every signature emitted by the Lean signer has exactly 6,656 bytes.',
 [B+'key_length']:'Every public key emitted by Lean has exactly 48 bytes.'
}
const dataURL='proofs.json', main=$('#main'), finder=$('#finder')
let db, audits, ds, reverse={}, names={}, obs, timer, currentGraph, page=''
const isCheck=d=>Object.hasOwn(d,'axioms')
const shortName=id=>id.split('.').at(-1)
const human=id=>names[id]||shortName(id).replaceAll('_',' ')
const local=d=>[...d.type,...d.value]
const prop=id=>'#property/'+encodeURIComponent(id)
const source=d=>db.modules[d.module]+(d.start?'#L'+d.start+(d.end>d.start?'-L'+d.end:''):'')
const gh=(p,t)=>'<a href="'+db.repos.ours+'verification/'+p+'">'+esc(t)+'</a>'
function head(title,sub,buttons=''){return '<div class="title"><div><h1>'+title+'</h1><p>'+sub+'</p></div><div class="row">'+buttons+'</div></div>'}
function links(ids){return '<div class="linklist">'+ids.map(id=>'<a title="'+esc(id)+'" href="'+prop(id)+'">'+esc(shortName(id))+'</a>').join('')+'</div>'}
function pill(d){return d.kind==='theorem'?'<span class="chip">'+ic('check',15)+'Lean theorem</span>':'<span class="tag">'+ic('def',15)+esc(d.kind)+'</span>'}
function copy(url=location.href){navigator.clipboard.writeText(url).then(()=>notice('Link copied')).catch(()=>notice('Copy the address from the browser bar'))}
function notice(t){const n=$('#notice');n.textContent=t;n.style.display='block';clearTimeout(timer);timer=setTimeout(()=>n.style.display='none',2500)}
function detail(d){
 const bound=d.id===B+'executable_bound'
 return '<div class="inspector"><div class="row">'+pill(d)+'<button class="icon" data-copy title="Copy link" aria-label="Copy link">'+ic('link')+'</button></div>'+
 '<h2>'+esc(human(d.id))+'</h2><div class="mono">'+esc(d.id)+'</div>'+
 (meaning[d.id]?'<p>'+meaning[d.id]+'</p>':'')+
 (bound?'<div class="label">Normalized bound</div><div class="formula">Pr[win] ≤ ε<sub>seed</sub> + PRFs&nbsp;/&nbsp;T + post&nbsp;/&nbsp;G</div><div class="sub">T is total weight. G is the positive weight of good seeds. The two PRF gaps use T and the other seven terms use G.</div>':'')+
 '<details '+(!bound?'open':'')+'><summary>'+(d.kind==='theorem'?'Formal statement':'Lean type')+'</summary><pre>'+esc(d.statement||d.id)+'</pre></details>'+
 '<div class="sub">'+d.type.length+' type references · '+d.value.length+(d.kind==='theorem'?' proof':' body')+' references</div></div>'+
 '<div class="actions"><a class="btn primary" href="'+prop(d.id)+'">Inspect property</a><a class="btn" href="'+source(d)+'">'+ic('code')+' Lean source</a></div>'
}
// Stable numeric routes keep earlier bookmarks valid as new maps arrive.
const mapSections=new Map([
 ['Security bound','Reference and security'],
 ['Rust selector','Rust selectors and counters'],
 ['Desktop session','Desktop signer'],
 ['x86-64 return value','Counter objects'],
 ['Rust WOTS masks','WOTS digits and active chains'],
 ['Rust sibling order','Byte comparison and ordering'],
 ['Rust Merkle path','Streaming paths and FORS'],
 ['Rust signer salt','Signer seeds and public keys'],
 ['Rust FORS secrets','Secret ranges'],
 ['Rust stack push','Merkle stack'],
 ['Rust WOTS key','WOTS public keys'],
 ['Rust compact KeyGen','Compact KeyGen and cache'],
 ['Rust WOTS signature','WOTS signing'],
 ['Rust WOTS chunk','WOTS verification'],
 ['Rust FORS bytes','FORS verification and loop expansion'],
 ['Rust message recheck','Message input and rechecking'],
 ['Streaming security','Streaming verification and security'],
 ['Rust signed subtree','Signing a compact subtree'],
 ['Rust FORS signing','Compact FORS signing and readback']
])
function mapOptions(k){
 return maps.map(([n],i)=>{
   const label=mapSections.get(n)
   return (label?(i?'</optgroup>':'')+'<optgroup label="'+esc(label)+'">':'')+
     '<option value="'+i+'" '+(i===k?'selected':'')+'>'+esc(n)+'</option>'
 }).join('')+'</optgroup>'
}
function graph(k,id){
 const [label,rows]=maps[k]
 const all=rows.flat()
 if(!all.some(x=>x[0]===id))id=all[0][0]
 const key='rules/'+k+'/'
 if(currentGraph!==k){
 currentGraph=k
 main.innerHTML=head('Proof dependencies','Explore the Lean models and <a href="#rust">translated Rust functions</a>. Full binary correspondence remains open.','<span class="chip">'+ic('check',16)+'Kernel checked</span><span class="mono">Lean 4.36.0</span>')+
 '<div class="work"><section class="diagram" aria-label="Dependency graph"><div class="tools"><select id="which" aria-label="Proof map">'+mapOptions(k)+'</select><div class="zoom"><button id="out" aria-label="Zoom out">'+ic('minus')+'</button><span id="percent"></span><button id="in" aria-label="Zoom in">'+ic('plus')+'</button><button id="fit" title="Fit to view" aria-label="Fit to view">'+ic('fit')+'</button></div></div><div id="canvas"><div id="scene"></div></div><div class="legend"><span>'+ic('check',16)+'Theorem</span><span>'+ic('def',16)+'Definition</span><span>Selected dependencies · Read top down</span></div></section><aside id="detail"></aside></div>'+
 '<section class="stats">'+[['proof',db.checks.length,'Named checks','Browse formal properties','properties'],['test','420','Assembly cases','Inspect build evidence','evidence'],['list',audits.length,'Open audit items','Review all obligations','audit']].map(([i,n,t,s,a])=>'<a href="#'+a+'">'+ic(i,24)+'<b>'+n+'</b><div>'+t+'<small>'+s+'</small></div></a>').join('')+'</section>'
 $('#which').onchange=e=>location.hash='rules/'+e.target.value
 const canvas=$('#canvas'),scene=$('#scene')
 const small=matchMedia("(max-width:620px)").matches,width=small?370:800,step=small?111:126,height=rows.length*step-6
 let coords={},edges='',nodes=''
 rows.forEach((row,j)=>row.forEach(([name,title,sub],i)=>{
   const gap=small?121:260,x=(width-(row.length-1)*gap)/2+i*gap,y=step/2+j*step
   coords[name]=[x,y,j]
   const d=ds[name],w=j?(small?112:232):254
   if(!d)throw Error('Missing '+name)
   nodes+='<a class="node '+(!j?'root ':d.kind!=='theorem'?'def ':'')+'" href="#'+key+encodeURIComponent(name)+'" data-id="'+name+'" style="left:'+(x-w/2)+'px;top:'+(y-36)+'px;width:'+w+'px;height:72px"><span class="symbol">'+ic(d.kind==='theorem'?'check':'def',19)+'</span><span><b>'+title+'</b><small>'+sub+'</small></span></a>'
 }))
 for(const [a,[x,y,j]] of Object.entries(coords))for(const b of local(ds[a])){
   if(!coords[b]||coords[b][2]!==j+1)continue
   const [u,v]=coords[b],mid=(v+y)/2
   const path='M'+x+' '+(y+36)+' C'+x+' '+mid+' '+u+' '+mid+' '+u+' '+(v-36)
   edges+='<g data-a="'+a+'" data-b="'+b+'"><path d="'+path+'" fill="none"/><circle cx="'+u+'" cy="'+(v-36)+'" r="3.5"/></g>'
 }
 scene.innerHTML='<svg width="'+width+'" height="'+height+'" stroke="#a2acc3" stroke-width="1.8" fill="#a2acc3">'+edges+'</svg>'+nodes
 let scale=1,dx=0,dy=0,drag=null,moved=false
 function paint(){scene.style.transform='translate('+dx+'px,'+dy+'px) scale('+scale+')';$('#percent').textContent=Math.round(scale*100)+'%'}
 function fit(){scale=Math.max(small?.68:.76,Math.min(1.22,canvas.clientWidth/width,canvas.clientHeight/height));dx=(canvas.clientWidth-width*scale)/2;dy=(canvas.clientHeight-height*scale)/2;paint()}
 function focusNode(name){
  const [x,y]=coords[name]
  if(scale*width>canvas.clientWidth+1&&(x*scale+dx<120*scale||x*scale+dx>canvas.clientWidth-120*scale))dx=canvas.clientWidth/2-x*scale
  if(y*scale+dy<37*scale||y*scale+dy>canvas.clientHeight-37*scale)dy=canvas.clientHeight/2-y*scale
  paint()
 }
 function zoom(f){const next=Math.max(.36,Math.min(2.2,scale*f)),cx=canvas.clientWidth/2,cy=canvas.clientHeight/2
  dx=cx+(dx-cx)*next/scale;dy=cy+(dy-cy)*next/scale;scale=next;paint()}
 $('#in').onclick=()=>zoom(1.18);$('#out').onclick=()=>zoom(1/1.18);$('#fit').onclick=fit
 canvas.onpointerdown=e=>{if(e.button!==0)return;drag=[e.clientX,e.clientY,dx,dy];moved=false}
 canvas.onpointermove=e=>{if(!drag)return;let x=e.clientX-drag[0],y=e.clientY-drag[1];if(Math.abs(x)+Math.abs(y)>5||moved){moved=true;canvas.setPointerCapture(e.pointerId);canvas.classList.add('grab');dx=drag[2]+x;dy=drag[3]+y;paint()}}
 canvas.onpointerup=canvas.onpointercancel=()=>{drag=null;canvas.classList.remove('grab')}
 canvas.onclick=e=>{if(moved){e.preventDefault();moved=false}}
 canvas.onfocusin=e=>{if(e.target.dataset.id)focusNode(e.target.dataset.id)}
 obs?.disconnect()
 obs=new ResizeObserver(()=>{if(small!==matchMedia("(max-width:620px)").matches){currentGraph=null;obs.disconnect();route();return}fit();const n=$('.node.on');if(n)focusNode(n.dataset.id)});obs.observe(canvas)
 canvas.reveal=focusNode
 }
 $$('.node').forEach(n=>{n.classList.toggle('on',n.dataset.id===id);n.setAttribute('aria-current',String(n.dataset.id===id))})
 $$('#scene g').forEach(g=>{let on=[g.dataset.a,g.dataset.b].includes(id);g.style.stroke=g.style.fill=on?'#745add':'#a2acc3';g.style.strokeWidth=on?'2.5':'1.8'})
 $('#detail').innerHTML=detail(ds[id]);$('#canvas').reveal(id)
}
function entry(d){
 const label=names[d.id]||shortName(d.id)
 return '<a class="entry" href="'+prop(d.id)+'"><div class="row">'+pill(d)+'<strong>'+esc(label)+'</strong></div><span class="mono">'+esc(d.id)+'</span>'+(meaning[d.id]?'<p>'+meaning[d.id]+'</p>':'')+'</a>'
}
function paperView(){
 return '<div class="papergrid">'+db.paper.map(g=>'<article class="box panel"><a href="'+db.repos.paper+'BLINCS_SECURITY_REDUCTION.tex#L'+g.line+'" class="tag">'+g.id+'</a><h3>'+esc(g.title)+'</h3>'+links(g.lean)+'<details><summary>HOL Light sources</summary>'+g.hol.map(([a,b])=>'<a href="'+b+'">'+esc(a)+'</a>').join('')+'</details></article>').join('')+'</div>'
}
function properties(mode){
 main.innerHTML=head('Formal properties','Inspect quantified statements, definitions, proof references and source locations.','<a class="btn" href="proofs.json" download>'+ic('file')+' Export JSON</a>')+
 '<div class="row filters"><input type="search" id="filter" aria-label="Filter properties" placeholder="Search by name or statement"><select id="mode" aria-label="Collection"><option value="checks">Named checks ('+db.checks.length+')</option><option value="paper">Paper index (M1–M32)</option><option value="all">All declarations ('+dsCount()+')</option></select><select id="module" aria-label="Module"><option value="">All modules</option>'+Object.keys(db.modules).sort().map(m=>'<option>'+m+'</option>').join('')+'</select></div><div id="properties"></div>'
 $('#mode').value=['all','paper'].includes(mode)?mode:'checks'
 const show=()=>{
  const q=$('#filter').value.toLowerCase().trim(),m=$('#module').value,mode=$('#mode').value
  $('#module').hidden=mode==='paper'
  if(mode==='paper'){
    $('#properties').innerHTML='<p class="sub" style="margin-bottom:14px">The paper groups related results under 32 labels. Links follow its index, including sibling parameters and comparative results. HOL Light links are source references only.</p>'+paperView()
    $$('.papergrid article').forEach(a=>a.hidden=!a.textContent.toLowerCase().includes(q))
    if(!$('.papergrid article:not([hidden])'))$('#properties').innerHTML='<p>No matching paper entries.</p>'
    return
  }
  const items=(mode==='all'?Object.values(ds):db.checks.map(n=>ds[n])).filter(d=>(!m||d.module===m)&&matches(d,q))
  if(!m&&!q)items.sort((a,b)=>rank(a)-rank(b))
  $('#properties').innerHTML='<p class="sub" style="margin:12px 0">'+items.length+' matches · '+(mode==='checks'?'Each named check has a separate axiom report.':'Includes generated Lean helpers and internal declarations.')+'</p><div class="box" id="items"></div><div class="section" id="more"></div>'
  let n=0
  const append=()=>{const part=items.slice(n,n+50);n+=part.length;$('#items').insertAdjacentHTML('beforeend',part.map(entry).join(''));$('#more').innerHTML=n<items.length?'<button>Show more ('+(items.length-n)+' left)</button>':'';if($('#more button'))$('#more button').onclick=append}
  append()
 }
 $('#filter').oninput=$('#mode').onchange=$('#module').onchange=show;show()
}
const preferred=[B+'executable_bound',B+'Direct.streaming_bound',B+'Direct.rust_stream_all',B+'Direct.verify_streaming_correct',B+'Direct.signature_read_count',B+'sign_verify',B+'verify_iff',B+'signature_length',B+'key_length',B+'digest_eq',C+'slincs128_packed_capped_mu_suf_cma']
const rank=d=>preferred.includes(d.id)?preferred.indexOf(d.id):d.id.startsWith(B)?30:40
const dsCount=()=>Object.keys(ds).length.toLocaleString('en-US')
function matches(d,q){return !q||[d.id,d.module,d.statement,names[d.id],meaning[d.id]].join(' ').toLowerCase().includes(q)}
function walk(id,parents=false){
 const found=new Map([[id,null]])
 for(const k of found.keys())
 for(const dep of parents?(reverse[k]||[]):local(ds[k]))if(!found.has(dep))found.set(dep,k)
 return found
}
function property(id){
 const d=ds[id];if(!d)return missing()
 const incoming=reverse[id]||[], all=walk(id), used=walk(id,true)
 const mapped=maps.findIndex(([,rows])=>rows.flat().some(x=>x[0]===id))
 const refs=audits.filter(a=>a.decl===id)
 const sections=db.paper.filter(x=>x.lean.includes(id))
 const edge=(t,ids)=>'<div class="box panel"><h2>'+t+' · '+ids.length+'</h2>'+(ids.length?links(ids):'<p>No local references.</p>')+'</div>'
 main.innerHTML='<div class="property"><div class="row"><a href="#properties">Properties</a> / '+esc(d.module)+'</div>'+
 head(esc(id),pill(d)+' '+(isCheck(d)?'<span class="sub">Named axiom check</span>':''),'<button data-copy>'+ic('link')+' Copy link</button><a class="btn" href="'+source(d)+'">'+ic('code')+' '+(d.start?'Source · L'+d.start:'Module source')+'</a>')+
 '<div class="box panel">'+(meaning[id]?'<p style="margin:0 0 18px">'+meaning[id]+'</p>':'')+
 '<h2>'+(d.kind==='theorem'?'Formal statement':'Declaration type')+'</h2><pre>'+esc(d.statement||'Internal helper. See the enclosing source module.')+'</pre>'+
 (isCheck(d)?'<div class="sub">Axioms used by this declaration</div><code>'+esc(d.axioms||'None')+'</code>':'')+
 '<div class="row">'+(mapped>=0?'<a class="btn" href="#rules/'+mapped+'/'+encodeURIComponent(id)+'">'+ic('graph')+' Proof map</a>':'')+sections.map(g=>'<a class="btn" href="'+db.repos.paper+'BLINCS_SECURITY_REDUCTION.tex#L'+g.line+'">Paper · '+g.id+'</a>').join('')+refs.map(a=>'<a class="btn" href="#audit/'+a.id+'">Audit · '+a.id+'</a>').join('')+'</div></div>'+
 '<div class="section"><h2>Dependency trace</h2><span class="sub">'+(all.size-1)+' upstream · '+(used.size-1)+' downstream declarations</span></div>'+
 '<div class="box panel"><div class="row"><select id="direction" aria-label="Trace direction"><option value="up">Depends on</option><option value="down">Used by</option></select><input id="trace" type="search" placeholder="Search reachable declarations" aria-label="Trace by name"></div><div id="paths"></div></div>'+
 '<p class="sub" style="margin:14px 0">Direct references within the '+Object.keys(db.modules).length+' modules. Type references take precedence when a name occurs in both type and value. Lean library internals are excluded.</p>'+
 '<div class="propcols"><div>'+edge('Type',d.type)+edge(d.kind==='theorem'?'Proof':'Definition body',d.value)+'</div><div>'+edge('Direct uses',incoming)+'</div></div></div>'
 const trace=()=>{
  const down=$('#direction').value==='down',paths=down?used:all,q=$('#trace').value.toLowerCase().trim()
  const dest=[...paths.keys()].filter(k=>k!==id&&k.toLowerCase().includes(q)).sort((a,b)=>Number(isCheck(ds[b]))-Number(isCheck(ds[a])))
  $('#paths').innerHTML=dest.length?'<p class="sub">Showing '+Math.min(8,dest.length)+' of '+dest.length+' shortest paths. Each step is a direct reference.</p>'+dest.slice(0,8).map(k=>{
   const path=[];for(let n=k;n;n=paths.get(n))path.push(n)
   if(!down)path.reverse()
   return '<div class="linklist">'+path.map(n=>'<a href="'+prop(n)+'" title="'+esc(n)+'">'+esc(shortName(n))+'</a>').join('<span class="mini">uses</span>')+'</div>'
  }).join(''):'<div class="sub">No matching paths.</div>'
 }
 $('#trace').oninput=$('#direction').onchange=trace;trace()
}
function audit(picked){
 const groups=[...new Set(audits.map(a=>a.group))]
 main.innerHTML=head('Human audit','All '+audits.length+' obligations are open. A passing test or proof does not record a human sign-off.','<button id="csv" class="primary">'+ic('file')+' Export checklist</button><button id="print">'+ic('print')+' Print</button>')+
 '<div class="row filters"><input id="filter" type="search" aria-label="Search audit items" placeholder="Find a requirement"><select id="group" aria-label="Audit section"><option value="">All sections</option>'+groups.map(g=>'<option>'+g+'</option>').join('')+'</select><button data-copy>'+ic('link')+' Copy link</button></div><div id="count" class="sub"></div><div class="audit"></div>'
 const show=()=>{
  const q=$('#filter').value.toLowerCase().trim(),g=$('#group').value
  const list=audits.filter(a=>(!g||a.group===g)&&[a.title,a.id,a.group,a.check,a.decl].join(' ').toLowerCase().includes(q))
  $('#count').textContent=list.length+' of '+audits.length+' items · CSV includes all items and blank fields for the reviewer, date, decision and evidence.'
  $('.audit').innerHTML=groups.map(group=>{
   const rows=list.filter(a=>a.group===group)
   return !rows.length?'':'<div class="section"><h2>'+group+'</h2><span class="tag open">'+rows.length+' open</span></div><div class="stack">'+rows.map(a=>
    '<article id="'+a.id+'" class="box panel '+(picked===a.id?'picked':'')+'"><div class="itemhead"><code>'+a.id+'</code><h3>'+esc(a.title)+'</h3><a href="#audit/'+a.id+'" title="Permalink to '+a.id+'" aria-label="Permalink to '+a.id+'">'+ic('link')+'</a></div><p>'+esc(a.check)+'</p><div class="linklist"><a href="'+prop(a.decl)+'">Lean · '+esc(shortName(a.decl))+'</a>'+Object.entries(a.refs).map(([k,v])=>'<a href="'+v+'">'+k.replace(':',' · L')+'</a>').join('')+'</div></article>').join('')+'</div>'
  }).join('')
 }
 $('#filter').oninput=$('#group').onchange=show;show()
 $('#print').onclick=()=>{$('#filter').value='';$('#group').value='';show();window.print()}
 $('#csv').onclick=()=>{
  const rows=[['ID','Section','Property','Review criteria','Related Lean declaration','Sources','Permalink','Revision','Status','Reviewer','Date','Decision','Evidence'],...audits.map(a=>[a.id,a.group,a.title,a.check,a.decl,Object.values(a.refs).join(' '),location.origin+location.pathname+'#audit/'+a.id,db.revision,'Open','','','',''])]
  const body=rows.map(row=>row.map(x=>'"'+x.replaceAll('"','""')+'"').join(',')).join('\r\n')
  const link=document.createElement('a');link.download='BLINCS-128-audit.csv';link.href=URL.createObjectURL(new Blob(['\uFEFF',body],{type:'text/csv;charset=utf-8'}));link.click();setTimeout(()=>URL.revokeObjectURL(link.href),1000)
 }
 if(picked&&document.getElementById(picked))document.getElementById(picked).scrollIntoView()
}
function correspondence(key){
 const item=db.rust.find(r=>r.name===key)
 const rows=item?[item]:db.rust
 const proof=(n,title)=>'<a href="'+prop(n)+'">'+esc(title)+'</a>'
 const graphLink=(label,title)=>'<a href="#rules/'+maps.findIndex(m=>m[0]===label)+'">'+ic('graph',15)+esc(title)+'</a>'
 const machine=r=>r.targets?'<div class="targets"><div class="label">Captured symbol bytes</div><p>'+(r.name.startsWith('ct_eq_')?'The bytes below belong to the isolated 32-byte equality helper called by this function. Lean checks its Boolean return and eight logical loads for arbitrary readable inputs. The outer Rust wrapper is translated separately. See the <a href="#audit/V07">comparison audit</a> and the ':'Lean decodes each body and checks the returned value for every register file. See the ')+'<a href="#audit/T05">decoder and ABI audit</a> for the remaining assumptions.</p>'+r.targets.map(t=>'<div class="object"><b>'+esc(t.target)+'</b><code>'+esc(t.hex.match(/../g).join(' '))+'</code><div class="linklist">'+proof(t.obj+'_decode','Decode')+(t.program?proof(t.program,'Instructions')+proof(t.obj+'_comparison','Result and reads')+proof(t.proof,'Hash interface'):proof(t.obj+'_program','Instructions')+proof(t.obj+'_registers','Register proof')+proof(t.obj,'Lowering')+proof(t.proof,'Rust equality'))+'</div></div>').join('')+'</div>':''
 const roles={CoreFors:'Compact FORS signing',CoreSub:'Compact subtree',StreamTop:'Streaming verifier',Wrapper:'Public verifier',VerifyID:'Verifier key',Message:'Message input',Fors:'Streaming FORS',StreamLayer:'Streaming WOTS layer',Chunk:'WOTS verification',CoreCapture:'Compact WOTS signing',Writer:'Compact KeyGen',Wots:'WOTS public keys',Stack:'Compact stack',Range:'Secret ranges',Keys:'Signer keys',Tree:'Streaming path',Quad:'FORS root fold',Pair:'Ordering and equality',Shape:'WOTS unranking',Selector:'Indices and coordinates',Signer:'Signer parameters',Verifier:'Verifier parameters'}
 const scope={
  fors_sign_compact:'Every 30-bit tree index and every vector of sixteen 11-bit leaf indices. The signer writes 3,072 bytes beginning at offset 32, preserves surrounding bytes and returns the paper’s first WOTS input. Readback through stream_fors gives the same key.',
  'SignetId.engine':'The no_std public engine obtains the 32-byte public seed from the identifier and selects the core backend under the modeled initialization contract.',
  'HashEngine.hasher':'The signing engine supplies the same tree hasher to the verifier crate’s shared root-folding routine.',
  'few_time.fold_fors_quad':'Any 16-entry root array satisfying the slot invariant yields the FORS public key under the external compression contract.',
  stream_subtree_compact:'For every permitted offset, digest and target leaf, returns the subtree root, ordered siblings and 1,024 WOTS bytes. The paper theorem maps an aligned leaf range to the full tree. The caller must place these bytes in the correct signature fields.',
  'SignetId.split':'Splitting any 48 input bytes yields the public seed and root in the paper order.',
  'SignetId.verify_streaming':'All 48-byte identifiers, all messages below 2⁶⁴ bytes and all signature streams with the reference reader. A complete frame uses 235 reads, consuming 6,656 bytes. Any suffix stays outside the decision. Separate proofs cover callback partitions and failures.',
  'blincs.SignetId.verify_streaming':'The public wrapper delegates to the standalone verifier. Both feature configurations yielded the same translation. The security game also requires the candidate field to contain exactly one complete frame.',
  'blincs_verify.SignetId.from_bytes':'The standalone verifier stores all 48 input bytes. The external initialization call uses the library model.',
  'blincs_verify.SignetId.as_bytes':'The standalone verifier exposes all stored identifier bytes in their original order.',
  'Sink.push':'With one active hash the whole slice is appended. With two active hashes the same bytes reach both in chunks of up to 16,384 bytes. The counter uses checked 64-bit addition.',
  'Sink.update':'The returned sink, its byte count and the write-back function agree with the message model. Reaching 2⁶⁴ bytes takes the panic path.',
  hash_message_with:'The keyed message digest and count agree under the callback contract. A separate theorem covers any error returned by the producer.',
  '__internal.hash_message_with':'The signer’s wrapper supplies the same message to the single-hash function and returns its digest and count.',
  '__internal.hash_message_with_recheck':'The signer hashes the same stream under two keys. The recheck digest agrees with the first pass for every partition of the same bytes.',
  stream_fors:'The 16 secret blocks and 176 siblings occupy 3,072 bytes in paper order. The selector and stream proofs yield the paper key and leave the suffix unread. A reader failure stops the loop and preserves its error and state.',
  stream_wots_layer:'For any digest and 64 signature blocks, four 256-byte reads produce the paper WOTS key and advance the reader by exactly 1,024 bytes. Each error carries its reader state. A separate theorem reads the no_std signer’s actual output and returns the same public key.',
  verify_wots_chunk16:'All 16 arbitrary signature blocks in a 256-byte chunk reach their exact endpoints. For every valid address, chunk position and matching digit vector, the returned digest equals the paper’s two-level fold. Lean checks arbitrary initial scratch contents. The translation marks the final uses of seven temporary references.',
  'coding.wots_mt_unrank':'In the no_std build, this signer calls the verifier’s digit calculation. For every 16-byte digest the 64 output digits match the paper in order.',
  wots_sign_capture_single:'For every valid address, digest, secret key, public seed and 1,024-byte starting buffer, the no_std signer returns the paper’s one-time public key and fills every signature byte. Reading the blocks in order and using the paper verification rule recovers the same key. The desktop table lookup is a separate proof obligation.',
  'CompactSignet.from_seed':'For every 64-byte seed, both configurations return the original seed, the paper signing key material and all 48 public key bytes. The translated loop derives all 16,384 WOTS leaves and builds the complete top tree. Initialization and hashing use library contracts.',
  'CompactSignet.from_seed_with_cache_writer':'For any 64-byte seed, writer and initial writer state, both configurations run the proved sequence of cache calls. A successful run emits slots 1 through 255 once each with the reference values and returns the same public key as KeyGen. A failing callback has the behavior of the corresponding call in that sequence.',
  'CompactSignet.from_seed_and_root':'The translated constructor retains the seed and builds its identifier from the public half and the supplied 16 bytes. The identifier matches KeyGen if and only if those bytes are the correct root. The caller must authenticate persisted data.',
  'CompactSignet.seed':'For any compact signer the accessor returns all 64 bytes stored in the seed field. Human review covers protection of this secret material.',
  'CompactSignet.id':'For any compact signer the accessor returns the exact stored 48-byte identifier. The constructor proofs determine how those bytes were formed.',
  wots_pk_single:'All 64 chains, all three compression levels and the final 16 bytes match the paper for any supported layer, tree, leaf, private seed and public seed. The two extractions use separate dispatch choices. The external hash contracts require human review.',
  compress_many:'Given equal input, counter and output counts and blocks of 16, 32 or 64 bytes, each output is the first 16 bytes of the modeled digest for that input and counter.',
  compress_chains_16_strided:'With equal input and output counts and enough steps left in the four-step chain, the wrapper returns each modeled lane in order. Its counter starts at the base plus the lane index times the stride, with 64-bit wrapping in the external contract.',
  'MerkleStack.new':'For every stack height, every pending slot and the root start as 16 zero bytes.',
  'MerkleStack.root':'Reading a stack returns exactly the stored 16-byte root. The driver proof establishes when that root is complete.',
  'MerkleStack.push':'For heights 1 through 16, any stack, node, index, stateful writer and supplied counter function. Lean checks the exact order and arguments of the calls, the pending siblings and the root. The driver connects repeated calls to the reference for successful writers.',
  'HashEngine.compress_at_n':'The signer wrapper returns the first 16 bytes of the modeled keyed digest for every input up to 64 bytes and every counter.',
  compress_counter_range_empty_32:'All output lengths and initial counters whose final requested counter fits in 64 bits. Each entry is a full keyed hash of the empty input, in ascending counter order. This uses the external range API model.',
  fill_dual_prf:'For any even number of 16-byte outputs that fit in a byte slice, both the desktop and compact versions split consecutive full digests in the specified order. The counter range must fit in 64 bits.',
  fors_prf_range:'For each valid even-length range within the sixteen FORS trees, both configurations produce the paper secret at every offset, including positions after a tree boundary.',
  wots_prf_range:'For any layer, tree and valid even-length range within the 14-bit leaf field, both configurations produce the paper secret at every offset, including positions after a leaf boundary.',
  'HashEngine.new':'Both dispatch choices preserve the complete 32-byte key in the model. Physical CPU selection and successful library initialization need review.',
  'HashEngine.compress_at':'Every counter and input of at most 64 bytes. The wrapper returns all 32 bytes of the modeled keyed BLAKE3 result.',
  ensure_init:'Under the explicit assumption that Servil initialization succeeds, the translated wrapper returns success. This assumption needs review on every target.',
  'SignetId.from_bytes':'For any 48 bytes, the constructor stores the entire array after successful initialization.',
  'SignetId.as_bytes':'Every identifier returns exactly the bytes it stores.',
  'SignetId.from_parts':'For any public seed and root, the two mutable slice writes give the paper encoding, with all 32 seed bytes first and all 16 root bytes second.',
  'SignetId.p':'Every 48-byte identifier. Borrowing and converting the first 32 bytes yields exactly the public seed.',
  'SignetId.root':'Every 48-byte identifier. Borrowing and converting the final 16 bytes yields exactly the root.',
  from_keypair_seed:'Every 64-byte seed. The first half is the secret, the second half is the public seed, and the translated on-core call derives the paper secret PRF key using the keyed hash model.',
  derive_k_salt:'Every secret-key record and 32-byte signing input. The derived key agrees with the reference keyed call, including its domain counter. The message digest uses the Lean model.',
  from_j:'Every 32-bit input. The constructor keeps the low 30 bits. The resulting tree and leaf coordinates agree at all three layers.',
  ct_eq_32:'Every two 32-byte arrays. The signer wrapper calls the modeled external equality helper and returns true exactly when all bytes match.',
  compress_at_n:'Every input up to 64 bytes and every 64-bit counter. The translated Rust wrapper returns the first 16 bytes from the keyed compression model. Review the external TreeHasher contract under H07.',
  stream_ht_path:'For heights up to 14 and coordinates within the field widths, the translated loop returns the paper Merkle root and final reader state. It also preserves reader errors after any successful prefix.',
  fold_fors_quad:'Every 30-bit selector and arbitrary array of 16 roots. The translated function groups the roots into four 64-byte blocks, checks the remainder and folds them to the paper result. It assumes the keyed batch interface under H07.',
  order_pair:'Every pair of 16-byte nodes, either child position and every previous destination. The translated function writes the left child first and the right child second.',
  ct_eq_16:'Every two 16-byte arrays. The translated wrapper compares both arrays after zero padding. The external Hash equality interface agrees with the captured comparison helpers below.',
  ct_eq_48:'Every two 48-byte arrays. The translated wrapper compares the first 32 bytes and the last 16 bytes, then combines the two results. Both calls use the same external equality interface.',
  wots_mt_unrank:'Every 16-byte input. The streaming verifier writes all 64 paper digits. The proof uses a local model for mutable iteration and follows all four loops, including writes to the remaining channel list.',
  wots_mt_unrank_active:'Every 16-byte input. The slice verifier returns exactly 41 active channels, grouped by the paper digits 4, 3, 2 and 1, with ascending channel numbers within each group.',
  partition_active_buckets:'Every slice with a 41-byte prefix and masks selecting 14, 12 and 9 positions on successive passes. The spare slots, counters, count assertions and four slice copies produce the specified stable order.',
  wots_mt_unrank_masks:'Every 16-byte input. The macro-unrolled Rust routine returns all four reference masks. This includes byte loads, rank slices, checked conversions, all 143 coefficient updates and four final bits.',
  comb_u64:'For n up to 63 and any 32-bit k with min(k, n − k) at most 23, the loop returns the paper’s binomial coefficient, including zero for k greater than n. All four WOTS initial coefficients are covered.',
  odd_inv_u32:'Every position from 1 to 26. The translated routine returns the specified shift count and 32-bit modular multiplier.',
  odd_inv_u64:'Every position from 27 to 63. The translated routine returns the specified shift count and 64-bit modular multiplier.',
  cns_step_u32:'For positions 1 through 26, every valid rank, coefficient and remaining count, and arbitrary mask bits, the 32-bit translation performs one specified update.',
  cns_step_u64:'For positions 27 through 63, every valid rank, coefficient and remaining count, and arbitrary mask bits, the 64-bit translation performs one specified update.',
  parse_selector:'Every 32-byte input. The translated loop returns all sixteen FORS indices and the 30-bit hypertree index. Mutable enumeration uses a local adapter.',
  ht_coords:'Every 30-bit index. All checked casts succeed and both arrays contain exactly the reference tree and leaf coordinates.',
  top_heap_slot:'Every valid height and node in layer two. The returned heap index stays in range and decodes to the input pair. The cross-crate constant uses a qualified name and a successful result wrapper.'
 }
 main.innerHTML=head('Rust correspondence',db.rust.length+' translated functions · Servil '+db.repos.rust.split('/').at(-2).slice(0,10),
   '<a class="btn" href="#audit/T04">'+ic('list')+' Translation audit</a>')+
  '<div class="stack rust">'+
  (item?'<a href="#rust">← All translated functions</a>':
   '<section class="box panel"><div class="row"><h2 style="margin:0">What the proofs cover</h2><span class="tag open">Partial coverage</span></div><p>Lean checked selected functions translated by hax, Charon and Aeneas. Each row links to the original Rust, generated Lean and the exact theorem. The Rust front end, library models and documented adapters remain trusted. The compact constructors now reach the paper’s public key bytes. The no_std WOTS signer reaches the paper’s 1,024 signature bytes. The streaming verifier reaches the paper decision on the first complete frame. Desktop KeyGen, full signing, slice verification and the linked machine code remain open.</p><div class="linklist">'+gh('tools/extract.sh','Re-extract')+gh('tools/adapter.py','Review adaptations')+gh('tools/writer.py','Writer closure')+gh('tools/borrow.py','Borrowed state')+gh('evidence/extraction.txt','File hashes')+gh('evidence/hax-kernel.txt','Kernel replay')+'</div></section>')+
   (item?'':'<div class="row filters rustFilters"><input type="search" id="rustSearch" placeholder="Find a function or property" aria-label="Filter Rust functions"><select id="rustGroup" aria-label="Group"><option value="">All functions</option>'+Object.entries(roles).map(([k,t])=>'<option value="'+k+'">'+t+'</option>').join('')+'</select><span id="rustCount" class="sub" aria-live="polite"></span></div>')+
   rows.map(r=>'<section class="box panel translation" data-role="'+r.file+'"><div class="row"><a class="mono" href="#rust/'+esc(r.name)+'">'+esc(r.name)+'</a><span class="tag">'+roles[r.file]+'</span></div>'+
    '<p>'+esc(scope[r.name]||'All Rust argument values agree with the extracted expression. For fields within protocol widths the result also equals the paper counter and the verified stack program.')+'</p>'+
    '<div class="linklist"><a href="'+r.url+'">Rust source</a>'+gh('extraction/'+r.file+'.raw','Raw output')+proof(r.body,'Lean body')+
     (r.name.startsWith('t_')?proof(B+'Direct.'+r.name+'_translation','Full input widths'):'')+proof(r.proof,r.proof===r.coreProof?'Both configurations':'Correctness theorem')+
     (r.coreBody?gh('extraction/'+(r.coreFile||'Core'+r.file)+'.raw','Compact output')+proof(r.coreBody,'Compact body')+(r.coreProof===r.proof?'':proof(r.coreProof,'Compact proof')):'')+
     (['StreamTop','Wrapper','VerifyID'].includes(r.file)?graphLink('Rust framed verification','Public API')+graphLink('Rust verifier bytes','All lengths')+graphLink('Rust streaming verifier','Driver')+graphLink('Rust stream schedule','Read schedule')+graphLink('Rust stream errors','Callback errors')+proof(B+'Direct.streaming_bound','Conditional bound')+'<a href="#audit/V14">Framing audit</a>':r.file==='Message'?graphLink('Rust message recheck','Two passes')+graphLink('Rust message updates','Length limit')+proof(B+'Direct.hash_message_failed','Producer error')+proof(B+'Direct.recheck_failed','Recheck error')+'<a href="#audit/V13">Callback audit</a>':r.file==='Fors'?graphLink('Rust FORS bytes','Paper bytes')+graphLink('Rust FORS path','One path')+graphLink('Rust FORS reader','Short reads')+graphLink('FORS loop expansion','Compiler loop')+proof(B+'Direct.rust_fors_bytes','Byte theorem')+'<a href="#audit/V11">Loop audit</a><a href="#audit/V12">Reader audit</a>':r.file==='StreamLayer'?graphLink('Rust WOTS round trip','Sign and verify')+graphLink('Rust WOTS layer','Layer loop')+graphLink('Rust WOTS reader','Short input')+proof(B+'Direct.rust_wots_roundtrip','Round-trip theorem')+'<a href="#audit/V10">Reader audit</a>':r.file==='Chunk'?graphLink('Rust WOTS chunk','Chunk result')+graphLink('Rust WOTS gather','Active lanes')+graphLink('Rust WOTS scatter','Return values')+gh('tools/llbc.py','Reference lifetimes')+'<a href="#audit/V09">Translation audit</a>':r.file==='CoreFors'?graphLink('Rust FORS signing','All 16 trees')+graphLink('Rust FORS readback','Read back')+graphLink('Rust FORS groups','Groups of four')+graphLink('Rust FORS record','192-byte record')+graphLink('Rust FORS callback','Sibling writes')+proof(B+'Direct.fors_sign_paper','Paper equality')+'<a href="#audit/K16">FORS signing audit</a>':r.file==='CoreSub'?graphLink('Rust signed subtree','All outputs')+graphLink('Rust subtree loop','Leaf loop')+graphLink('Rust sibling writes','Store siblings')+graphLink('Rust subtree merge','Stack writes')+proof(B+'Direct.subtree_paper','Paper equality')+'<a href="#audit/K15">Subtree audit</a>':r.file==='CoreCapture'?graphLink('Rust WOTS signature','Signature bytes')+graphLink('Rust WOTS capture','Capture loop')+graphLink('Rust cut points','Block writes')+graphLink('Rust WOTS readback','Read back')+proof(B+'Direct.capture_wrong_size','Size assertion')+'<a href="#audit/K14">Signing audit</a>':r.file==='Writer'?graphLink('Rust compact KeyGen','Key from seed')+graphLink('Rust KeyGen loop','Top tree')+graphLink('Rust cache slots','Cache slots')+graphLink('Rust restored key','Restore')+graphLink('Rust borrowed writer','Writer state')+graphLink('Rust cache to signer','Cached signing')+'<a href="#audit/K13">Constructor audit</a>':r.file==='Wots'?graphLink('Rust WOTS key','Public key')+graphLink('Rust WOTS groups','Group loop')+graphLink('Rust WOTS chains','Chain steps')+graphLink('Rust WOTS fold','Root fold')+'<a href="#audit/K12">Hash contract</a>':r.file==='Stack'?graphLink('Rust stack push','Push proof')+graphLink('Rust stack root','Root proof')+graphLink('Rust stack writes','Callback order')+graphLink('Rust stack cache','Cache proof')+proof(B+'Direct.fors_stack_root','FORS root')+proof(B+'Direct.subtree_path','Subtree path'):r.name==='fors_prf_range'?graphLink('Rust FORS secrets','Every position')+proof(B+'Direct.host_fors_chunk','Four trees')+proof(B+'Direct.compact_fors_group','Four leaves'):r.name==='wots_prf_range'?graphLink('Rust WOTS secrets','Every position')+proof(B+'Direct.host_wots_tile','Desktop tile')+proof(B+'Direct.compact_wots_group','Four chains'):r.file==='Range'?graphLink('Rust paired secrets','Write-back')+graphLink('Rust secret halves','Digest halves')+proof(B+'Direct.fill_modes','Both modes'):r.name==='stream_ht_path'?graphLink('Rust Merkle path','Success')+graphLink('Rust reader errors','Errors')+proof(B+'Direct.ht_path_bytes','Exact bytes')+proof(B+'Direct.ht_path_short','Short input'):r.name==='fold_fors_quad'?graphLink('Rust FORS fold','Fold proof')+graphLink('Rust FORS lanes','Four lanes'):r.name==='compress_at_n'?graphLink('Rust Merkle step','Hash inputs'):r.name==='order_pair'?graphLink('Rust sibling order','Sibling writes'):r.name==='ct_eq_32'?graphLink('x86 comparison','x86-64')+graphLink('Arm comparison','Arm'):r.file==='Keys'?(r.name.startsWith('SignetId.')?graphLink('Rust key bytes','Key construction')+graphLink('Rust key decoder','Key reading'):r.name==='from_j'?graphLink('Rust selector','Coordinates'):graphLink('Rust signer salt','Salt proof')+graphLink('Rust seed split','Key derivation')):r.file==='Pair'?graphLink('Rust equality','Both lengths')+graphLink('x86 comparison','x86-64')+graphLink('Arm comparison','Arm'):r.name==='wots_mt_unrank'?graphLink('Rust WOTS agreement','Both paths'):r.name==='wots_mt_unrank_active'?graphLink('Rust active chains','Active order'):r.name==='partition_active_buckets'?graphLink('Rust array writes','Array proof'):r.name==='wots_mt_unrank_masks'?graphLink('Rust WOTS masks','Mask proof'):r.file==='Shape'?graphLink('Rust WOTS scans','Scan proof'):r.name==='parse_selector'?graphLink('Rust iterator','Loop steps'):r.name==='ht_coords'?graphLink('Rust selector','Selector proof'):r.name==='top_heap_slot'?graphLink('Rust heap index','Index proof'):r.name==='t_wots_chain'?graphLink('Rust to counter code','Compilation proof'):'')+'</div>'+
     (item?'<div class="label">Formal statement</div><pre>'+esc(ds[r.proof].statement)+'</pre>'+machine(r):r.targets?'<a class="bodylink" href="#rust/'+esc(r.name)+'">View all three machine proofs →</a>':'')+'</section>').join('')+
     '<section class="box panel"><h2>Remaining work</h2><p>Full crate extraction still encounters unsupported control flow, traits and borrowing. The hand-written Lean models and byte-level comparisons give separate evidence for the remaining paths. The centralized audit lists the assumptions and checks needed for a release.</p><div class="linklist">'+gh('extraction/README.md','Scope and blockers')+'<a href="#audit">Human audit</a><a href="#evidence">Test and build evidence</a></div></section></div>'
 if(!item){
   const search=document.getElementById('rustSearch'),group=document.getElementById('rustGroup')
   function showFunctions(){
     let n=0
     for(const e of document.querySelectorAll('.translation')){
       e.hidden=!!((group.value && group.value!==e.dataset.role)||!e.textContent.toLowerCase().includes(search.value.trim().toLowerCase()))
       if(!e.hidden)n++
     }
     document.getElementById('rustCount').textContent=n+' of '+rows.length
   }
   search.oninput=group.onchange=showFunctions
   showFunctions()
 }
}
function evidence(){
 const bundle=db.repos.ours.replace('/blob/','/tree/')+'verification/'
 const row=(title,tag,body,files)=>'<section class="box panel"><div class="row"><h2 style="margin:0">'+title+'</h2><span class="tag">'+tag+'</span></div><p>'+body+'</p><div class="linklist">'+files.map(([p,t])=>gh(p,t)).join('')+'</div></section>'
 main.innerHTML=head('Verification evidence','BLINCS-128 · 2026-12-10-r2 · SLINCS-128[BLAKE3]','<a class="btn" href="'+bundle+'">'+ic('code')+' Pinned sources</a>')+
 '<div class="stack"><section class="box panel"><div class="row"><h2 style="margin:0">Release conclusion</h2><span class="tag open">Human review pending</span></div><p>The executable Lean model has a correctness proof and a conditional security reduction. Selected translated functions and isolated counter objects also have Lean proofs. Universal equivalence of the shipped Rust implementation, all its accelerated paths and a final linked binary remains open. See the <a href="#audit">full human audit</a> before relying on the results.</p></section>'+
 row('Official Lean 4.36.0',db.checks.length+' named checks','The kernel checked '+Object.keys(db.modules).length+' modules. Of the named axiom reports, 221 come from the paper suite, one from the Servil symbolic bridge and '+(db.checks.length-222)+' from this extension. The allowed set is propext, Classical.choice and Quot.sound. Leap supported development. Official Lean recompiled the checked modules and replayed the main module with leanchecker --fresh. The extraction uses separate, per-module replay against pinned dependencies. HOL Light was not rerun.',[['tools/check.sh','Replay driver'],['evidence/kernel.txt','Kernel log'],['evidence/axioms.txt','Axiom reports'],['tools/Export.lean','Graph exporter'],['evidence/hax-kernel.txt','Rust proof replay'],['evidence/hax-axioms.txt','Rust axiom reports']])+
 row('Conditional multi-user security','Paper M27','For legal strategies of positive total weight and U ≤ 10¹⁵, the theorem bounds a fresh message and signature pair per user. Message-only freshness is a special case. The seed term and nine reduction terms require separate interpretation. The result gives no unconditional bit-security rating. <a href="'+prop(B+'executable_bound')+'">Read the exact theorem</a>.',[['src/Blincs.lean','Executable game'],['src/BlincsHash.lean','Hash instantiation']])+
 row('Byte agreement','19 public fixtures','The paper and Rust repositories share a byte-identical vector file. Lean reproduced all 14 domain and five chunk checks. Both Lean implementations and both Rust backends agreed on two keys and all 19 signatures. The Lean stack reproduced every written compact cache node. Both Rust runs also matched restored two-pass signing, 255 cache writes, nine read positions and 235 frame reads. Lean rejected 247 altered or wrongly sized signatures. The scalar adapter uses official BLAKE3 with SIMD disabled. The production profile uses Servil assembly.',[['evidence/vectors.txt','Paper vectors'],['evidence/compare.txt','Comparison log'],['tools/compare.py','Fixture driver'],['compare/portable/src/lib.rs','Scalar adapter']])+
 row('Rust translation',db.rust.length+' functions','<a href="#rust">Inspect the function list</a> for seed derivation, public identifiers, the selector, coordinates, heap index, WOTS masks and digits, node ordering, equality, streaming Merkle path, FORS root fold and twelve counter constructors. The selector proof starts with the digest from the Lean hash model. It uses a local mutable enumeration adapter. All trust assumptions belong to the <a href="#audit/T04">translation audit</a>.',[['tools/extract.sh','Extraction'],['tools/hax.sh','Replay'],['tools/adapter.py','Adapters']])+
 row('Staged verifier','All modeled inputs','The Lean model reads sixteen overlapping FORS windows and a 30-bit index. It proves the staged recovery, WOTS steps, Merkle ordering and 235 read sizes match one 6,656-byte frame. A short read fails. Suffix bytes remain the caller’s responsibility. The transcription, callbacks, memory and machine code are separate audit items.',[['src/BlincsSelector.lean','Bit extraction'],['src/BlincsStream.lean','Frame proof']])+
 row('Compact KeyGen','All 64-byte seeds','The translated <a href="#rust/CompactSignet.from_seed">constructor</a> produces the paper’s 48 public bytes. The <a href="#rust/CompactSignet.from_seed_with_cache_writer">stateful writer</a> follows a schedule with exactly 255 distinct calls, one per valid slot. Using slot 1 to <a href="#rust/CompactSignet.from_seed_and_root">restore</a> returns the same signer. A separate theorem feeds that cache to the reference signer. See <a href="#audit/K13">K13</a> for the writer adapter and persistence checks.',[['extraction/HaxWriterKey.lean','Constructor proof'],['extraction/HaxWriterSlots.lean','Cache contents'],['extraction/HaxRestore.lean','Restore proof'],['tools/writer.py','Closure adapter']])+
 row('Compact Merkle stack','16,384 top leaves','The <a href="#rust/MerkleStack.push">translated push loop</a> records each completed coordinate once. For a full run, callback values give the paper root, sibling paths and cache. The <a href="#property/Blincs.Direct.writer_run">compact constructor proof</a> supplies the translated caller and WOTS leaves. Other uses of the stack have <a href="#audit/K11">separate obligations</a>.',[['extraction/HaxStackDrive.lean','Repeated calls'],['extraction/HaxStackOnce.lean','Exact counts'],['extraction/HaxStackAuth.lean','Paths'],['extraction/HaxStackTop.lean','Top tree']])+
 row('Compact FORS signing','16 records · 3,072 bytes','The translated <a href="#rust/fors_sign_compact">compact signer</a> writes the <a href="#property/Blincs.Direct.fors_sign_paper">paper bytes</a> for all 16 trees. The <a href="#property/Blincs.Direct.fors_sign_stream">translated verifier</a> reads them back and obtains the same key. The <a href="#audit/K16">FORS audit</a> covers shared code, dispatch and record placement.',[['extraction/HaxFSignWire.lean','Paper outputs'],['extraction/HaxFSign.lean','Readback'],['tools/core_fors.py','Adapter']])+
 row('Compact subtree','Leaf, path and root','The translated <a href="#rust/stream_subtree_compact">subtree routine</a> writes the selected leaf’s signature and returns its siblings and root. The <a href="#property/Blincs.Direct.subtree_paper">alignment proof</a> handles a nonzero starting leaf, as used by the cached top layer. Review <a href="#audit/K15">caller bounds and output placement</a>.',[['extraction/HaxSubPaper.lean','Paper comparison'],['extraction/HaxSubLoop.lean','Leaf loop'],['tools/subtree.py','Adapter']])+
 row('Streaming verifier','235 reads · 6,656 bytes','The translated <a href="#rust/SignetId.verify_streaming">verifier</a> checks the first frame and reports incomplete input. Its <a href="#rust/blincs.SignetId.verify_streaming">public wrapper</a> gives the same decision. The <a href="#property/Blincs.Direct.streaming_bound">conditional security bound</a> covers an exact-length field, translated compact keys and the reference signing oracle. Review the <a href="#audit/M07">game</a> and <a href="#audit/V14">stream framing</a>.',[['extraction/HaxTopRun.lean','Driver'],['extraction/HaxTopWire.lean','Schedule'],['extraction/HaxTopGame.lean','Bound']])+
 row('Message callbacks','Two passes · 64-bit count','The translated <a href="#rust/Sink.update">sink</a> preserves byte order for any partition of a message. The <a href="#property/Blincs.Direct.rust_recheck">recheck proof</a> connects the single and double hash passes. A separate theorem checks the documented panic at 2⁶⁴ bytes. The external incremental hashing implementation is an <a href="#audit/V13">audit assumption</a>.',[['extraction/HaxMsgResult.lean','Recheck'],['extraction/HaxMsgPush.lean','Byte count'],['extraction/MessageView.lean','Hash contract']])+
 row('Streaming FORS','192 reads · 3,072 bytes','The translated <a href="#rust/stream_fors">FORS verifier</a> recovers the paper key using the translated selector and the exact signature bytes. The <a href="#property/Blincs.Direct.fors_short">short input theorem</a> covers all incomplete prefixes. The <a href="#audit/V11">loop review</a> covers the boundary between compiler output and the two checked control trees.',[['extraction/HaxFors.lean','Byte proof'],['extraction/Flow.lean','Expansion rule'],['tools/expand.py','Control trees']])+
 row('WOTS signing and verification','1,024 bytes · four reads','The <a href="#property/Blincs.Direct.rust_wots_roundtrip">Rust round-trip theorem</a> feeds the translated compact signer’s bytes to the translated <a href="#rust/stream_wots_layer">streaming verifier</a>. The returned keys agree for every digest. Each incomplete prefix gives a reader error with the reference reader. The full three-layer signature has additional sections and obligations.',[['extraction/HaxLayerAgree.lean','Round trip'],['extraction/HaxLayerLoop.lean','Loop proof'],['extraction/HaxRequests.lean','Reader contract']])+
 row('Streaming WOTS chunk','16 chains · 256 bytes','The <a href="#rust/verify_wots_chunk16">Rust verifier loop</a> selects active chains, hashes the populated slices and writes results back to their original positions. Lean checks every endpoint and the resulting digest. The <a href="#audit/V09">translation audit</a> covers seven local changes to reference lifetimes.',[['extraction/HaxChunk.lean','Complete chunk'],['extraction/HaxChunkScan.lean','Gather'],['extraction/HaxChunkScatter.lean','Scatter'],['tools/llbc.py','Compiler output']])+
 row('Compact WOTS signing','64 blocks · 1,024 bytes','The <a href="#rust/wots_sign_capture_single">translated no_std routine</a> fills all 64 signature blocks from the paper’s exact chain positions. The <a href="#property/Blincs.Direct.capture_readback">readback proof</a> relates those bytes to the paper verifier. The surrounding signer and the desktop digit table still need proofs.',[['extraction/HaxCapture.lean','Signing proof'],['extraction/HaxCaptureRead.lean','Readback'],['extraction/HaxCaptureLoop.lean','Group loop'],['tools/capture_sign.py','Adapter']])+
 row('WOTS public key','64 chains · 16 bytes','The <a href="#rust/wots_pk_single">translated single-key routine</a> returns the exact paper leaf in both configurations. Lean checks the secret order, every chain address, all 16 mutable slots, both upper levels and serialization. The <a href="#audit/K12">hash contract audit</a> covers the external batch and strided calls.',[['extraction/HaxWots.lean','Final proof'],['extraction/HaxWotsLoop.lean','Group loop'],['extraction/HaxWotsBatch.lean','Chain batches'],['extraction/ChainView.lean','Strided model']])+
 row('Secret ranges','Both configurations','Every position returned by the translated <a href="#rust/fors_prf_range">FORS</a> and <a href="#rust/wots_prf_range">WOTS</a> routines agrees with the corresponding paper secret for a valid range. This includes a batch of 8,192 FORS leaves, WOTS tiles and the compact four-output groups. The <a href="#audit/K10">range audit</a> covers the external batch interface and release configurations.',[['extraction/HaxRangeUse.lean','Batch statements'],['extraction/RangeView.lean','Library assumptions'],['extraction/CoreRange.raw','Compact translation']])+
 row('Signer inputs','64-byte seed · 32-byte coins','The translated <a href="#rust/from_keypair_seed">key constructor</a> and <a href="#rust/derive_k_salt">salt derivation</a> agree with the reference on all inputs. A <a href="#property/Blincs.Direct.ratchet_to_salt">combined theorem</a> starts from two successful modeled entropy draws. Initialization, dispatch, real entropy and the external hash implementation still need review.',[['extraction/HaxKeyInputs.lean','Combined proof'],['extraction/KeyView.lean','Library assumptions']])+
 row('Public identifiers','Every 48-byte array','The translated <a href="#rust/SignetId.from_parts">constructor</a> writes the reference public key for any seed and root. Reading both fields agrees with the paper decoder. The compact constructor proof supplies the root computed by the translated loop.',[['extraction/HaxIdBytes.lean','Byte proofs'],['extraction/RustKeys.lean','Lean bodies']])+
 row('Translated Merkle path','0–14 levels','The <a href="#rust/stream_ht_path">streaming path</a> checks the inclusive loop, both child positions, node counters and the resulting root. The <a href="#property/Blincs.Direct.ht_path_bytes">sample reader</a> consumes exactly 16 bytes per level and preserves a suffix. A failed read returns its error and state, including after a successful prefix. Check each actual callback under <a href="#audit/V08">V08</a>.',[['extraction/HaxHtPath.lean','Success and failure'],['extraction/HaxHtStep.lean','One level'],['extraction/HaxHtWire.lean','Byte reader']])+
 row('Translated FORS root fold','16 roots to 1','The <a href="#rust/fold_fors_quad">Rust fold</a> matches the reference for all roots and valid selectors. It uses four consecutive first-round counters and one final call. The external <a href="#audit/H07">TreeHasher model</a> supplies scalar and per-lane keyed hash values. The reader loop that computes the 16 starting roots remains open.',[['extraction/HaxQuad.lean','Root equality'],['extraction/HaxQuadPack.lean','Block layout'],['extraction/TreeView.lean','Models']])+
 row('WOTS digit recovery','All 16-byte inputs','The standalone model follows the 64-bit and 32-bit coefficient updates. The host model takes two positions at a time and computes a final table entry from its construction rule. Both use the reference merge. The host lookup tables and host digit stores remain separate obligations.',[['src/BlincsCns.lean','Arithmetic proofs']])+
 row('Translated WOTS digits','All 16-byte inputs','The <a href="#rust/wots_mt_unrank">streaming verifier</a> writes all 64 paper digits. The <a href="#property/Blincs.Direct.paths_agree">joint theorem</a> relates these digits to the slice verifier’s active channels. It also proves the five counts 23, 14, 12, 9 and 6, and total digit sum 89.',[['extraction/HaxDigits.lean','Agreement'],['extraction/HaxMutable.lean','Initial pass'],['extraction/HaxRewrite.lean','Updates'],['extraction/HaxLast.lean','Last loop']])+
 row('Translated active order','All 16-byte inputs','The <a href="#rust/wots_mt_unrank_active">translated slice verifier</a> produces the exact ordered list of 41 active channels. The proof covers compacting stores to arrays with a spare byte, reads of the populated prefixes, count assertions, and final copies of 6, 9, 12 and 14 bytes. Batch hashing with those indices is a separate obligation.',[['src/BlincsBuckets.lean','Reference order'],['extraction/HaxActive.lean','Rust equality'],['extraction/HaxPartition.lean','Partition loops'],['extraction/HaxPaste.lean','Four copies']])+
 row('Translated WOTS masks','All 16-byte inputs','The hax translation of the verifier’s macro-unrolled routine returns all four masks. Lean checks the input bytes, the interleaving of 143 updates, the switches to narrower words and the final bits. <a href="#rust/wots_mt_unrank_masks">Inspect the theorem</a>. The <a href="#audit/V06">WOTS audit</a> covers target selection, library models and the remaining callers.',[['extraction/HaxMasks.lean','Result'],['extraction/HaxSchedule.lean','Interleaving'],['extraction/HaxStep.lean','Both widths']])+
 row('Cache and entropy','1,042 transitions','The cache proofs require correct, stable heap contents. Host and compact paths then preserve every signature byte. The entropy proofs cover full reads and serialized ratchet updates. Rust and compiled Lean matched 1,042 synthetic transitions and four counter exhaustion cases. Uniformity, freshness, physical erasure and persistence remain assumptions.',[['src/BlincsCache.lean','Cache model'],['src/BlincsEntropy.lean','RNG model'],['evidence/ratchet.txt','Trace results'],['tools/entropy.py','Replay test']])+
 row('Desktop sessions','6 configurations','The cached desktop model combines key generation, a signing draw, a message digest mix and a verified release. Each tested configuration matched all 98,301 heap entries across three keys and 30 signatures, including eleven ratchet-backed pairs of slice and streaming calls. The 22 producer errors preserved the post-draw state. The test supplies synthetic OS input, with standard and hardened signing on x86-64 scalar, x86-64 Servil and emulated Arm Linux Servil.',[['src/BlincsHost.lean','Session proof'],['evidence/host-inputs.log','Inputs'],['evidence/host-native.txt','Native results'],['evidence/host-arm.txt','Arm results'],['compare/host.rs','Test harness']])+
 row('KeyGen and signature release','Both hardening settings','The modeled stack emits every reference node and derives the key without prefilled cache assumptions. The two-pass signer checks lengths and salts. The release gate uses the precomputed selector. In hardened mode it additionally compares the two candidate digests. Compiled erasure and faults still need review.',[['src/BlincsStack.lean','Accumulator proof'],['src/BlincsRuntime.lean','Release model']])+
 row('Rust behavior','19 planted faults caught','The upstream suite exercised desktop, compact, streaming, cache, entropy and glitch-hardening behavior on x86-64 Linux. Each planted fault triggered its expected test. These finite tests do not establish universal source correspondence.',[['evidence/rust-gates.txt','Test log'],['tools/rust.sh','Test matrix']])+
 row('Sibling order and equality','4 Rust functions','The translated <a href="#rust/order_pair">sibling writes</a> cover every prior destination. <a href="#rust/ct_eq_16">Node equality</a>, <a href="#rust/ct_eq_32">signer equality</a> and <a href="#rust/ct_eq_48">identifier equality</a> match mathematical equality. The latter includes the split at byte 32 and both comparisons.',[['extraction/HaxPair.lean','Sibling order'],['extraction/HaxEquality.lean','Nodes'],['extraction/HaxIdEq.lean','Identifiers']])+
 row('Comparison assembly','3 captured helpers','The kernel decodes the 51-byte x86 symbol and both 64-byte Arm symbols from the pinned Servil comparison code. For arbitrary memory and register files it checks the low result byte and the eight logical 64-bit read addresses, including overlapping buffers. The <a href="#audit/V07">release review</a> covers actual inlining, readable memory and physical timing.',[['tools/comparison.py','Capture'],['evidence/comparison.txt','Bytes'],['src/BlincsEquality.lean','Load semantics'],['generated/BlincsEqObject.lean','Kernel decoding'],['extraction/HaxCompare.lean','Interface']])+
 row('Counter expressions','12 constructors','The extracted unsigned shifts and bitwise ORs match the paper for every input of the stated field widths. Lean proves lowering preserves expression values. The generated and original functions produced identical standalone assembly on all three targets. Reader accuracy, valid callers, printing, optimization and inlining remain review items.',[['generated/BlincsRust.lean','Extracted proofs'],['src/BlincsCodegen.lean','Lowering theorem'],['generated/counters.rs','Generated Rust'],['evidence/objects.txt','Build comparison'],['tools/capture.py','Extract bytes']])+
 row('Machine return values','36 symbol proofs','Lean decodes the isolated original and generated counter bodies for x86-64 Linux, Arm Linux and Apple Silicon. For each initial register file the return value agrees with the hax translation. Eight Arm bodies have different bytes between Linux and Darwin. <a href="#rust/t_wots_chain">Inspect bytes and proof terms</a>. This result depends on the small ISA model and symbol extraction.',[['src/BlincsDecode.lean','Decoder'],['src/BlincsMachine.lean','Semantics'],['generated/BlincsObject.lean','Instruction proofs'],['extraction/HaxObject.lean','Rust correspondence'],['evidence/counter-objects.txt','Capture log']])+
 row('Linked test images','3 images','The Linux compact comparison binaries contain the standalone packed section bytes at the expected symbol addresses. The cross-linked Apple Silicon test library contains both Arm sections. It uses dynamic lookup for 15 platform imports. It has not run on macOS. No release binary is certified.',[['evidence/linked.txt','Image hashes'],['tools/linked.py','Match symbols'],['compare/macos.rs','Darwin fixture']])+
 row('Arm Linux execution','3 vectors · emulated','Under QEMU, AArch64 Linux matched x86-64 Linux for all three paper vectors. This covers the compact key, cache, read positions, both signing routes and both verification routes. Physical Arm and Apple Silicon execution remain open.',[['evidence/arm-run.txt','Emulation log'],['tools/arm.py','Replay harness']])+
 row('Packed assembly','420 symbolic cases','The Servil harness passed 248 x86-64 cases and 172 AArch64 cases for specified shapes, including AVX2, AVX-512, NEON and SME2. The checked Lean symbolic expression was regenerated byte for byte. Standalone packed text sections matched release archive members on x86-64 Linux, AArch64 Linux and Apple Silicon. Arm builds were cross-compiled. The AArch64 proof harness assembled Linux objects. Dispatch, the release link, platform ABI and physical execution require separate evidence.',[['evidence/packed-x86.log','x86-64 cases'],['evidence/packed-arm.log','AArch64 cases'],['evidence/objects.txt','Text digests'],['tools/objects.py','Comparison code']])+
 '<section class="box panel"><h2>Reproduce this snapshot</h2><pre>git clone https://github.com/ShieldedLabs/blincs-paper.git\ncd blincs-paper\ngit checkout '+db.revision+'\ncd verification\nbash tools/check.sh\nbash tools/hax.sh\nbash tools/native.sh\npython3 tools/vectors.py\nbash tools/rust.sh\nbash tools/compare.sh\npython3 tools/host_inputs.py\npython3 tools/host.py\nbash tools/assembly.sh</pre><p>'+gh('README.md','Dependencies and scope')+' · '+gh('evidence/environment.txt','Toolchain versions')+'</p><div class="linklist">'+Object.entries(db.repos).map(([k,url])=>'<a href="'+url.replace('/blob/','/tree/')+'">'+({ours:'Extension',paper:'Paper',rust:'Rust',core:'BLAKE3'}[k])+' · '+url.split('/').at(-2).slice(0,9)+'</a>').join('')+'</div></section></div>'
}
function missing(){main.innerHTML=head('Unknown declaration','Check the link or <a href="#properties">browse all properties</a>.')}
function route(){
 if(finder.open)finder.close()
 let [s='rules',k,id]=(location.hash.slice(1)||'rules').split('/')
 try{k=decodeURIComponent(k||'');id=decodeURIComponent(id||'')}catch{return missing()}
 if(s!=='rules'){currentGraph=null;obs?.disconnect()}else if(currentGraph!==Number(k)){obs?.disconnect()}
 const stay=page==='rules'&&s==='rules'&&currentGraph===Number(k)
 page=s
 $$('nav a').forEach(a=>a.classList.toggle('active',a.hash==='#'+(s==='property'?'properties':s)))
 if(!stay)window.scrollTo(0,0)
 switch(s){
 case 'rules':graph(maps[Number(k)]?Number(k):0,id);break
 case 'properties':properties(k);break
 case 'property':property(k);break
 case 'audit':audit(k);break
 case 'rust':correspondence(k);break
 case 'evidence':evidence();break
 default:missing()
 }
 document.title=(s==='audit'&&k?k+' · ':'')+(main.querySelector('h1')?.textContent||'Verification')+' · BLINCS-128'
}
function search(){
 const q=$('#needle').value.toLowerCase().trim()
 const a=q?audits.filter(x=>(x.id+' '+x.title+' '+x.check).toLowerCase().includes(q)).slice(0,5):[]
 const items=Object.values(ds).filter(d=>matches(d,q)).sort((a,b)=>Number(b.id.toLowerCase().includes(q))-Number(a.id.toLowerCase().includes(q))||rank(a)-rank(b)).slice(0,45)
 $('#results').innerHTML=a.map(x=>'<a class="entry" href="#audit/'+x.id+'">'+x.id+' · '+esc(x.title)+'</a>').join('')+items.map(entry).join('')||'<p>No matches.</p>'
}
async function start(){
 [db,audits]=await Promise.all([dataURL,'audit.json'].map(x=>fetch(x).then(r=>r.json())))
 ds=Object.fromEntries(db.declarations.map(d=>[d.id,d]))
 for(const [,rows] of maps)for(const [name,label] of rows.flat())names[name]=label
 for(const d of Object.values(ds))for(const x of local(d))(reverse[x]??=[]).push(d.id)
 $('#search').innerHTML=ic('search',22)
 $('#search').onclick=()=>{finder.showModal();$('#needle').value='';$('#needle').focus();search()}
 $('#close').onclick=()=>finder.close()
 $('#needle').oninput=search
 finder.onclick=e=>{if(e.target.closest('a'))finder.close()}
 document.addEventListener('keydown',e=>{if(e.key==='/'&&!e.ctrlKey&&!e.metaKey&&!finder.open&&!/INPUT|SELECT/.test(e.target.tagName)){e.preventDefault();$('#search').click()}})
 document.addEventListener('click',e=>{if(e.target.closest('[data-copy]'))copy()})
 $('#foot').innerHTML='<div>BLINCS-128 v2 &nbsp;·&nbsp; '+gh('README.md',db.revision.slice(0,9))+'</div><div class="row"><a href="#properties/paper">Paper index</a><a href="https://servil-software-factory.github.io/blincs-paper/">Specification</a><a href="#evidence">Reproduce checks</a></div>'
 addEventListener('hashchange',route);route()
}
start().catch(e=>{main.innerHTML='<h1>Unable to load the proof data</h1><p>Reload this page to try again.</p>';console.error(e)})
