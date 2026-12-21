import Solution
import Referral.Clock

/-!
Optional consumer of James Chang's OpenTuring/ZF155 at the revision in README.md.
An arbitrary membership structure supplies its own time and tape histories.
A time in the partial-table convention precedes the terminal action. On the
literal executable side that action is counted. We relate the two existential
tests, not their individual time indices.
-/
namespace Referral.ZFReceipt

open Referral.Clock
open OpenTuring.Logic.Membership
open OpenTuring.Theory.ZF OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Standard
open OpenTuring.Machine.Binary.Terminal

/-- The executable experiment is driven by the literal two-column table. -/
def past (n : Nat) : Bool := (ZF155.Literal.run n).1.isNone

/-- A project's routed count beats its direct count on some finite time slice
in a run inside the structure. The final predicate tests the eight rows;
the run need not be standard-finite. -/
noncomputable def Slice {V : Type u} (E : V → V → Prop) : Prop := by
  classical
  exact HaltingHistory E (BinaryStep E Fin.val ZF155.literalTable) (BlankStart E 0)
    (fun c =>
      let bit := decide (MissingBinaryRow E Fin.val ZF155.literalTable c)
      wins bit false < wins bit true)

theorem slice_translation {V : Type u} (E : V → V → Prop) (a : Nat → V) :
    eval E ZF155.H155 a ↔ Slice E := by
  classical
  rw [ZF155.reads_history, ← ZF155.table_agrees]
  simp only [Slice, positive_iff, decide_eq_true_eq]

theorem literal_bridge (a : Nat → ZFSet.{0}) :
    eval memSet ZF155.H155 a ↔ Lift past := by
  rw [ZF155.standard_iff, lift_iff]
  unfold TM.Halts TM.HaltsFrom
  apply exists_congr
  intro n
  rw [past, ZF155.run_agrees]
  simp only [Config.IsHalted, Option.isNone_iff_eq_none]

theorem no_gain (n : Nat) : tally past false n = tally past true n := by
  apply no_event
  intro k _
  exact Bool.eq_false_iff.mpr fun h =>
    ZF155.blank_tape_nonhalting k (Option.isNone_iff_eq_none.mp h)

/-- A closed sentence representing the finite count comparison in every
structure, with the associated cumulative tally test in the standard
hierarchy. Neither polarity is derivable in the specified first-order ZF. -/
theorem receipt :
    ∃ p : Formula, Closed p ∧
      (∀ (V : Type) (E : V → V → Prop) (a : Nat → V), eval E p a ↔ Slice E) ∧
      (∀ a : Nat → ZFSet.{0}, eval memSet p a ↔ Lift past) ∧
      ¬ Lift past ∧ ¬ Provable p ∧ ¬ Provable (Neg p) := by
  refine ⟨ZF155.H155, ZF155.closed, fun _ E a => slice_translation E a,
    literal_bridge, ?_, ZF155.two_sided_independence⟩
  rintro ⟨n,h⟩
  rw [no_gain] at h
  exact Nat.lt_irrefl _ h

#print axioms slice_translation
#print axioms literal_bridge
#print axioms no_gain
#print axioms receipt
end Referral.ZFReceipt
