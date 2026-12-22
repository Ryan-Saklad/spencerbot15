import Referee.Diagonal
import Referee.Race
import Referee.Desk

/-!
# The same sentence, search and causal model

The global schedule checks a proposal of referee i with local number j for
each pair (i,j). Its printed syntactic conclusion fixes the proof relation
used in the standard interpretation of the diagonal formula.
-/
namespace Referee.Bridge
open Diagonal

theorem separate : R.neg ≠ R :=
  fun h => distinct_codes (congrArg Formula.code h.symm)

/-- The finite arithmetic sentence rules out a first positive proof with
global index i<n. Inside the inner quantifier the comparison is j<i. -/
def bounded (n : Nat) : Formula :=
  .neg (.ex (.both (.lt (.idx 0) (.num n))
    (.both (.proof (.idx 0) (.num R.code))
      (.neg (.ex (.both (.lt (.idx 0) (.idx 1))
        (either (.proof (.idx 0) (.num R.code)) (.proof (.idx 0) (.num R.neg.code)))))))))

theorem bounded_closed (n : Nat) : (bounded n).closed := by
  simp [bounded, Formula.closed, Formula.inScope, Term.inScope, either]

structure Family where
  theory : Nat → Theory
  check : Nat → Nat → Option Formula
  lists : ∀ i φ, (theory i).provable φ ↔ ∃ j, check i j = some φ

def Family.archive (F : Family) : Race.Archive Formula :=
  ⟨F.check,fun i => (F.theory i).provable,F.lists⟩

def Family.panel (F : Family) := F.archive.panel R Formula.neg separate

def Family.code (F : Family) := F.panel.code

def Family.interpretation (F : Family) : Interpretation where
  proof k num := ∃ φ, F.archive.output k = some φ ∧ φ.code = num

theorem proof_iff (F : Family) (k : Nat) (φ : Formula) :
    F.interpretation.proof k φ.code ↔ F.archive.output k = some φ := by
  constructor
  · rintro ⟨ψ,hψ,e⟩
    rw [Formula.injective e] at hψ
    exact hψ
  · exact fun h => ⟨φ,h,rfl⟩

theorem printed (F : Family) (k : Nat) :
    F.interpretation.proof k R.code ↔ F.code k = some true := by
  rw [proof_iff]
  exact (Race.classify_true R Formula.neg (F.archive.output k)).symm

theorem irrelevant (F : Family) (k : Nat) :
    ¬ (F.interpretation.proof k R.code ∨ F.interpretation.proof k R.neg.code) ↔
      F.code k = none := by
  rw [proof_iff,proof_iff]
  exact (Race.classify_none R Formula.neg (F.archive.output k)).symm

theorem finite_meaning (F : Family) (n : Nat) (env : Nat → Nat) :
    (bounded n).holds F.interpretation env ↔ Race.AtDeadline F.code n := by
  rw [Race.finite_iff, ne_eq, Race.scan_some]
  simp only [bounded, either, Formula.holds, Term.value, extend]
  apply not_congr
  refine exists_congr fun i => and_congr_right fun _ => ?_
  unfold Race.First
  rw [printed]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h j hj
    apply (irrelevant F j).mp
    intro e
    exact h ⟨j,hj,fun a => e.elim a.1 a.2⟩
  · rintro h ⟨j,hj,b⟩
    have hn := (irrelevant F j).mpr (h j hj)
    exact b ⟨fun e => hn (.inl e), fun e => hn (.inr e)⟩

theorem sentence_meaning (F : Family) (env : Nat → Nat) :
    R.holds F.interpretation env ↔ Race.Necessary F.code := by
  rw [holds_R,holds_S,Race.necessary_iff,Race.genuine_iff]
  simp only [irrelevant]
  simp only [printed]

def Family.fallback (F : Family) := Race.delivered F.code false

theorem fallback_iff (F : Family) :
    Race.Necessary F.code ↔ ¬F.fallback :=
  ⟨fun h => h.2, fun h => ⟨⟨0,rfl⟩,h⟩⟩

/-- The unfiltered refined verdict needs no independence assumption.
The other three causal tests express exactly the closed sentence. -/
theorem desk_meaning (F : Family) (env : Nat → Nat) :
    Desk.Cause (Desk.refined F.fallback) ∧
    (Desk.Cause (Desk.coarse F.fallback) ↔ R.holds F.interpretation env) ∧
    (Desk.Filtered (Desk.refined F.fallback) ↔ R.holds F.interpretation env) ∧
    (Desk.Robust F.fallback ↔ R.holds F.interpretation env) := by
  rw [sentence_meaning,fallback_iff,Desk.coarse_iff,Desk.filtered_iff,Desk.robust_iff]
  exact ⟨Desk.refined_iff _,Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem links (T : Theory) : Race.Links R S Formula.neg T.provable :=
  ⟨to_R T, to_neg_R T⟩

/-- A referee must internally verify the computations of the common
enumeration, including those referring to other referees. We fix the
deadline sentences, rather than choosing a provable proxy for each n. -/
structure Internal (F : Family) where
  trace : ∀ i, Race.Trace F.code S Formula.neg (F.theory i).provable
  finite : ∀ i n, (trace i).through n = bounded n

def SeparateConsistency (F : Family) :=
  ∀ i, Race.ConsistentAt R Formula.neg (F.theory i).provable

theorem desk_result (F : Family) (proofs : Internal F) (safe : SeparateConsistency F) :
    (∀ env, R.holds F.interpretation env) ∧
    (∀ i, ¬(F.theory i).provable R ∧ ¬(F.theory i).provable R.neg) ∧
    (∀ i n, Race.AtDeadline F.code n ∧ (F.theory i).provable (bounded n)) ∧
    (∀ n, Race.scan F.code n = none) ∧
    Desk.Cause (Desk.coarse F.fallback) ∧ Desk.Cause (Desk.refined F.fallback) ∧
    Desk.Filtered (Desk.refined F.fallback) ∧ Desk.Robust F.fallback := by
  have lift : ∀ i, Race.Links R S Formula.neg (F.archive.proves i) :=
    fun i => links (F.theory i)
  obtain ⟨nec,indep,fin⟩ := F.panel.result proofs.trace lift safe
  have hn := (fallback_iff F).mp nec
  refine ⟨fun env => (sentence_meaning F env).mpr nec,indep,?_,
    F.panel.waits proofs.trace lift safe,(Desk.coarse_iff _).mpr hn,
    Desk.refined_iff _,(Desk.filtered_iff _).mpr hn,(Desk.robust_iff _).mpr hn⟩
  intro i n
  rw [←proofs.finite i n]
  exact fin i n

end Referee.Bridge
