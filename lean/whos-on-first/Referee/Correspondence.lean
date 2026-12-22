import Referee.Bridge

/-! The first report, the final byline, and the order of the two
opposed proof codes. No hypothesis of consistency enters these lemmas. -/
namespace Referee.Correspondence
open Race Bridge Diagonal Desk

def named (b : Bool) : Author := if b then .ai else .editor

theorem first_report (F : Family) {i : Nat} {b : Bool}
    (firstCode : First F.code i b) (env : Nat → Nat) :
    (R.holds F.interpretation env ↔ b = false) ∧
    byline F.fallback = named (!b) ∧
    twice F.fallback (named b) = 2 ∧ twice F.fallback (named (!b)) = 4 := by
  classical
  have claim : Necessary F.code ↔ b = false := by
    rw [necessary_iff]
    cases b with
    | true => exact ⟨fun h => False.elim (h _ (hit _ firstCode)), by simp⟩
    | false => exact ⟨fun _ => rfl, fun _ => reject_blocks _ (hit _ firstCode)⟩
  refine ⟨(sentence_meaning F env).trans claim, ?_⟩
  rw [fallback_iff] at claim
  cases b with
  | true =>
    have h : F.fallback := Classical.byContradiction fun hn => by
      have := claim.mp hn
      contradiction
    simp [byline, named, twice, points, h]
  | false =>
    have h := claim.mpr rfl
    simp [byline, named, twice, points, h]

private theorem later {code : Code} {i : Nat} {b : Bool}
    (h : First code i b) (ex : ∃ j, code j = some (!b)) :
    ∃ j, i < j ∧ code j = some (!b) := by
  obtain ⟨j, hj⟩ := ex
  refine ⟨j, ?_, hj⟩
  by_cases lt : j < i
  · rw [h.2 j lt] at hj
    contradiction
  have ne : j ≠ i := by
    rintro rfl
    rw [h.1] at hj
    cases b <;> contradiction
  omega

/-- The opposite proof is strictly later in the same enumeration.
The single referee supplies finite traces and the diagonal implications. -/
theorem appeal {α : Type} {P Q : α} {neg : α → α} {prove : α → Prop}
    (sc : Scanner P neg prove) (tr : Trace sc.code Q neg prove)
    (link : Links P Q neg prove) {i : Nat} {b : Bool}
    (h : First sc.code i b) : ∃ j, i < j ∧ sc.code j = some (!b) := by
  apply later h
  cases b with
  | true => exact sc.no.mp (link.no (tr.on_release (hit _ h)))
  | false => exact sc.yes.mp (link.yes (tr.on_lock (hit _ h)))

end Referee.Correspondence
