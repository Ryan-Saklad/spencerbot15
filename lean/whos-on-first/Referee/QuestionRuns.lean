import Referee.TwoCorrections
import Referee.Majority

/-! Run a tree against an exact list of replies, checking the link to
the error-budget semantics and concrete paths through both decoders. -/
namespace Referee.Questions
open Tree
variable {Q A H : Type}

def run : Tree Q A H → List A → Option (List Q × H)
  | done x, [] => some ([],x)
  | ask q next, a::rest =>
      (run (next a) rest).map fun r => (q::r.1,r.2)
  | _,_ => none

variable [DecidableEq A]

def errors (f : Q → A) : List Q → List A → Nat
  | q::qs, a::as => miss (f q) a + errors f qs as
  | _,_ => 0

theorem run_correct {t : Tree Q A H} {f : Q → A} {h v : H} {b : Nat}
    {qs : List Q} {as : List A} (hs : Safe f h t b) (hr : run t as = some (qs,v))
    (he : errors f qs as ≤ b) : v = h := by
  induction t generalizing qs as b with
  | done g =>
    cases as with
    | nil => simp [run] at hr; exact hr.2.symm.trans hs
    | cons a rest => simp [run] at hr
  | ask q next ih =>
    cases as with
    | nil => simp [run] at hr
    | cons a rest =>
      rw [run] at hr
      cases hx : run (next a) rest with
      | none => rw [hx] at hr; contradiction
      | some p =>
        obtain ⟨qs',v'⟩ := p
        rw [hx] at hr
        simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at hr
        obtain ⟨rfl,rfl⟩ := hr
        rw [errors] at he
        exact ih a (hs a (by omega)) hx (by omega)

end Referee.Questions

namespace Referee.PermutationDesk
open Referee.Questions

def displayed {k : Nat} (t : Plan k) (answers : List (Index k)) :=
  (run t answers).map fun r => (r.1,(List.finRange k).map r.2)

theorem sample_duplicate :
    displayed (adaptive 4) [2,1,3,1,3] = some
      ([(false,0),(false,1),(false,2),(false,3),(true,1)], [2,0,3,1]) := by
  decide +kernel

theorem sample_clean :
    displayed (adaptive 4) [2,0,3,1] = some
      ([(false,0),(false,1),(false,2),(false,3)], [2,0,3,1]) := by
  decide +kernel

theorem sample_omitted :
    displayed (appointments (1 : Index 4)) [2,1,3,1,1,0,2] = some
      ([(false,0),(false,1),(false,2),(false,3),(true,0),(true,2),(true,3)], [2,0,3,1]) := by
  decide +kernel

theorem sample_reverse_error :
    displayed (appointments (1 : Index 4)) [2,0,3,1,2,0,2] = some
      ([(false,0),(false,1),(false,2),(false,3),(true,0),(true,2),(true,3)], [2,0,3,1]) := by
  decide +kernel

end Referee.PermutationDesk
