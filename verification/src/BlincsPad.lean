/- C2SP uses ByteArray.get! for zero padding. Use an explicit default at
   runtime, including when Lean is configured to abort on a panic. -/
namespace Blincs
def zeroPad (b : ByteArray) (i : Nat) : UInt8 := b.data[i]?.getD 0
@[csimp] theorem pad_eq : ByteArray.get! = zeroPad := by
  funext b i
  cases b with
  | mk a =>
    change a[i]! = a[i]?.getD 0
    rw [getElem!_def]
    cases a[i]? <;> rfl
end Blincs
#print axioms Blincs.pad_eq
