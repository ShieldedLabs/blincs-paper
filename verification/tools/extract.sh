#!/usr/bin/env bash
# Re-extract from the pinned Rust tree with the installed hax toolchain.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
bash tools/fetch.sh
mkdir -p build logs
cargo hax --version | tee logs/hax.version
grep -qxF 'version=0.5.1' logs/hax.version
root=$PWD
work=$(mktemp -d "$PWD/build/translations.XXXXXX")
extract() {
    local name=$1 path=$2 mod=$3
    shift 3
    local opts=''
    for item in "$@"; do opts+=" --start-from $item"; done
    if [[ $name == StreamLayer ]]; then opts+=" --opaque blincs_verify::verify_wots_chunk16"; fi
    case "$name" in
        CoreSub) opts+=" --opaque blincs::one_time::wots_pk_single --opaque blincs::one_time::wots_sign_capture_single --opaque blincs::compact::MerkleStack::push" ;;
        CoreFors) opts+=" --opaque blincs::compact::MerkleStack::push --opaque blincs::params::SecretKey::fors_prf_range" ;;
        CoreOnce) opts+=" --opaque blincs::compact::stream_subtree_compact --opaque blincs::few_time::fors_sign_compact" ;;
    esac
    mkdir -p "$work/$name"
    git -C cache/rust archive HEAD | tar xf - -C "$work/$name"
    (cd "$work/$name/$path"
     if [[ $name == CoreRange || $name == CoreWots || $name == CoreCapture || $name == CoreWriter || $name == CoreWrapper || $name == CoreSub || $name == CoreFors || $name == CoreOnce ]]; then
         # hax 0.5.1 does not pass the top-level cargo flag through
         # to the Lean backend. Select the no-default-features source
         # in the isolated archive and leave every Rust file unchanged.
         python3 - <<'PY'
from pathlib import Path
p=Path('Cargo.toml')
s=p.read_text()
original='default = ["std"]'
assert s.count(original)==1
p.write_text(s.replace(original, 'default = []'))
PY
     fi
     cargo hax into lean --charon-args="${opts# }" >"$root/logs/$name-extract.log" 2>&1 ||
        { tail -30 "$root/logs/$name-extract.log"; exit 1; }
     if [[ $name == CoreWrapper ]]; then
         cmp "proofs/lean/$mod/Extraction/Types.lean" "$root/extraction/WrapperTypes.raw"
         cmp "proofs/lean/$mod/Extraction/Funs.lean" "$root/extraction/Wrapper.raw"
         echo "WrapperTypes.raw and Wrapper.raw match the no-default-features build"
         exit 0
     fi
     if [[ $name == Tree || $name == Keys || $name == Range || $name == CoreRange || $name == Stack || $name == Writer || $name == CoreWriter || $name == Message || $name == VerifyID || $name == Wrapper || $name == CoreSub || $name == CoreFors || $name == CoreOnce ]]; then
         cmp "proofs/lean/$mod/Extraction/Types.lean" "$root/extraction/${name}Types.raw"
         sha256sum "$root/extraction/${name}Types.raw" | sed "s|$root/||"
     fi
     if [[ $name == StreamLayer ]]; then
         cmp "proofs/lean/$mod/Extraction/Types.lean" "$root/extraction/TreeTypes.raw"
     fi
     if [[ $name == CoreCapture ]]; then
         cmp "proofs/lean/$mod/Extraction/Types.lean" "$root/extraction/CoreRangeTypes.raw"
     fi
     if [[ $name == Wots || $name == CoreWots ]]; then
         cmp "proofs/lean/$mod/Extraction/Types.lean" "$root/extraction/${name%Wots}RangeTypes.raw"
     fi
     cmp "proofs/lean/$mod/Extraction/Funs.lean" "$root/extraction/$name.raw"
     sha256sum "$root/extraction/$name.raw" | sed "s|$root/||")
    # These build products belong to this invocation's private archive.
    cargo clean --quiet --manifest-path "$work/$name/Cargo.toml" --target-dir "$work/$name/target"
}
extract Selector crates/blincs-verify BlincsVerify blincs_verify::{parse_selector,ht_coords}
extract Verifier crates/blincs-verify BlincsVerify \
    blincs_verify::{t_k_msg,t_h_msg_fin,t_fors_leaf,t_fors_node,t_fors_quad,t_wots_chain,t_wots_quad,t_ht_node,__internal::H_L2}
extract Signer . Blincs blincs::params::{t_kdf_salt,t_fors_prf,t_wots_prf,t_sk_prf,top_heap_slot}
extract Shape crates/blincs-verify BlincsVerify blincs_verify::{wots_mt_unrank_masks,partition_active_buckets,wots_mt_unrank,wots_mt_unrank_active}
extract Pair crates/blincs-verify BlincsVerify blincs_verify::{order_pair,ct_eq_16,ct_eq_48}
extract Tree crates/blincs-verify BlincsVerify blincs_verify::stream_ht_path
extract Quad crates/blincs-verify BlincsVerify blincs_verify::fold_fors_quad
extract Exports crates/blincs-verify BlincsVerify blincs_verify::__internal::{KEY_LEN,N,HYPER_MASK,ht_coords}
extract Keys . Blincs \
    blincs::params::SecretKey::{from_keypair_seed,derive_k_salt} blincs::params::ct_eq_32 \
    blincs::SignetId::{from_parts,p,root,from_bytes,as_bytes} blincs::params::HtCoords::from_j
extract Range . Blincs blincs::params::SecretKey::{fors_prf_range,wots_prf_range}
extract CoreRange . Blincs blincs::params::SecretKey::{fors_prf_range,wots_prf_range}
extract Stack . Blincs blincs::compact::MerkleStack::{push,new,root}
extract WotsExports crates/blincs-verify BlincsVerify blincs_verify::__internal::{WOTS_STEPS,t_wots_chain,t_wots_quad}
extract Wots . Blincs blincs::one_time::wots_pk_single
extract CoreWots . Blincs blincs::one_time::wots_pk_single
extract WriterExports crates/blincs-verify BlincsVerify blincs_verify::__internal::t_ht_node
for name in Writer CoreWriter; do
    extract "$name" . Blincs blincs::compact::CompactSignet::{from_seed,from_seed_and_root,from_seed_with_cache_writer,seed,id}
done
extract CaptureExports crates/blincs-verify BlincsVerify blincs_verify::__internal::{WOTS_LAYER_LEN,wots_mt_unrank}
extract CoreCapture . Blincs blincs::one_time::wots_sign_capture_single
extract_llbc() {
    local name=$1
    mkdir -p "$work/$name"
    git -C cache/rust archive HEAD | tar xf - -C "$work/$name"
    python3 -B tools/llbc.py "$name" "$work/$name" "$work/$name/proofs" \
        >"logs/$name-extract.log" 2>&1 || { tail -22 "logs/$name-extract.log"; exit 1; }
    sha256sum "extraction/$name.raw"
    cargo clean --quiet --manifest-path "$work/$name/Cargo.toml" --target-dir "$work/$name/target"
}
extract_llbc Chunk
extract StreamLayer crates/blincs-verify BlincsVerify blincs_verify::stream_wots_layer
extract_llbc Fors
extract_llbc StreamTop
sha256sum extraction/StreamTopTypes.raw
extract Message crates/blincs-verify BlincsVerify blincs_verify::{hash_message_with,Sink::update} \
    blincs_verify::__internal::{hash_message_with,hash_message_with_recheck}
extract VerifyID crates/blincs-verify BlincsVerify blincs_verify::SignetId::{from_bytes,as_bytes}
extract Wrapper . Blincs blincs::SignetId::verify_streaming
extract CoreWrapper . Blincs blincs::SignetId::verify_streaming
extract CoreSub . Blincs blincs::compact::stream_subtree_compact
extract CoreFors . Blincs blincs::few_time::fors_sign_compact
extract CoreOnce . Blincs blincs::compact::CompactSignet::sign_once
extract ForsExports crates/blincs-verify BlincsVerify blincs_verify::__internal::{FORS_A,FORS_RECORD_LEN,WIRE_FORS_OFF,t_fors_leaf,t_fors_node,fold_fors_quad}
extract OnceExports crates/blincs-verify BlincsVerify blincs_verify::__internal::{HYPER_MASK,H_L0,H_L1,SALT_LEN,WIRE_L0_AUTH_OFF,WIRE_L0_WOTS_OFF,WIRE_L1_AUTH_OFF,WIRE_L1_WOTS_OFF,WIRE_L2_AUTH_OFF,WIRE_L2_WOTS_OFF,WIRE_SALT_OFF,ct_eq_16,ht_coords,parse_selector}
