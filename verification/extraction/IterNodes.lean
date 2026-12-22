module
public import Aeneas
public import CoreModels

/- Adapter for Rust enumerate on IterMut. The bundled Iterator trait cannot
   express the third (write-back) result of the existing IterMut.next model.
   Retain that result and thread the index alongside the element. -/
@[expose] public section
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace BlincsNodes
abbrev Items := core.slice.iter.IterMut (Array Std.U8 16#usize)
abbrev Counted := core.iter.adapters.enumerate.Enumerate Items
abbrev Pair := core.option.Option (Std.Usize × (Array Std.U8 16#usize))

noncomputable def enumerate (s : Items) : RustM (Counted × (Counted → Items)) := do
  let it ← core.iter.adapters.enumerate.Enumerate.new s
  ok (it,fun e => e.iter)

noncomputable def next (self : Counted) :
    RustM (Pair × Counted × (Counted → Pair → Counted)) := do
  let (o,t,write) ← core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.next self.iter
  let back := fun (it : Counted) (entry : Pair) =>
    let v := match entry with
      | core.option.Option.None => core.option.Option.None
      | core.option.Option.Some p => core.option.Option.Some p.2
    {it with iter := write it.iter v}
  match o with
  | core.option.Option.Some a =>
    let count ← self.count + 1#usize
    ok (core.option.Option.Some (self.count,a),⟨t,count⟩,back)
  | core.option.Option.None =>
    ok (core.option.Option.None,{self with iter := t},back)
end BlincsNodes
