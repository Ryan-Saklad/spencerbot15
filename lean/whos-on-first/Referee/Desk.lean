import Std

/-!
# Who is on first? The causal contribution statement.

A denotes the release signal. D denotes appearance of the specified file
on the desk. F is the eventual result of the fallback procedure run in
isolation. Truth of F need not be decidable. No theorem here assumes the
existence or consistency of a foundation.
-/
namespace Referee.Desk

/-- A response model for the two original variables. The factual signal
is on. A Hold describes which auxiliaries, if any, remain at their
factual values. The unrestricted empty hold is always available. A model
can have no internally visible states. -/
structure Model (F : Prop) where
  Hold : Type
  free : Hold
  release : Bool → Hold → Prop
  allowed : Bool → Hold → Prop
  ordinary : ∀ a, release a free ↔ (a = true ∨ F)
  stable : ∀ h, release true h
  legal : ∀ a, allowed a free
  erase : ∀ a h, allowed a h → (release a h ↔ release a free)

variable {F : Prop}

/-- Apply the two old interventions. Neither response at a free original
variable depends on how the record is represented internally. -/
def report (M : Model F) (context : Bool) (setA setD : Option Bool) : Bool × Prop :=
  let a := setA.getD context
  (a, match setD with
   | some d => d = true
   | none => M.release a M.free)

theorem same_register (M N : Model F) : report M = report N := by
  funext c a d
  cases d <;> simp [report,M.ordinary,N.ordinary]

/-- Only the action is a candidate. Minimality is automatic. Holding D
at its factual value true cannot witness absence. The explicit restoration
clause covers all choices of factual holds, including empty ones. -/
def Cause (M : Model F) : Prop :=
  M.release true M.free ∧ ∃ h, ¬ M.release false h ∧ ∀ r, M.release true r

def Filtered (M : Model F) : Prop :=
  M.release true M.free ∧ ∃ h, M.allowed false h ∧ ¬ M.release false h ∧
    ∀ r, M.release true r

def coarse (F : Prop) : Model F where
  Hold := Unit
  free := ()
  release a _ := a = true ∨ F
  allowed _ _ := True
  ordinary _ := Iff.rfl
  stable _ := .inl rfl
  legal _ := trivial
  erase _ _ _ := Iff.rfl

theorem coarse_iff (F : Prop) : Cause (coarse F) ↔ ¬ F := by
  simp [Cause,coarse]

theorem filtered_exact (M : Model F) : Filtered M ↔ ¬F := by
  constructor
  · rintro ⟨_,h,ok,no,_⟩ fallback
    exact no ((M.erase false h ok).mpr ((M.ordinary false).mpr (.inr fallback)))
  · intro no
    refine ⟨M.stable _, M.free, M.legal _, ?_, M.stable⟩
    simpa only [M.ordinary, Bool.false_eq_true,false_or] using no

theorem required (M : Model F) (h : ¬F) : Cause M := by
  obtain ⟨a,w,_,no,r⟩ := (filtered_exact M).mpr h
  exact ⟨a,w,no,r⟩

def Robust (F : Prop) : Prop := ∀ M : Model F, Cause M

theorem robust_iff (F : Prop) : Robust F ↔ ¬F :=
  ⟨fun h => (coarse_iff F).mp (h (coarse F)),fun h M => required M h⟩

/-- The auxiliary records an actual fallback release. With the direct
signal present its value is false. The only nonempty factual hold fixes
that bit at false. The model has the same two old endogenous variables. -/
def refined (F : Prop) : Model F where
  Hold := Bool
  free := false
  release a held := a = true ∨ (held = false ∧ a = false ∧ F)
  allowed a held := held = false ∨ ¬(a = false ∧ F)
  ordinary a := by cases a <;> simp
  stable _ := .inl rfl
  legal _ := .inl rfl
  erase a h ok := by cases a <;> cases h <;> simp_all

theorem refined_iff (F : Prop) : Cause (refined F) :=
  ⟨(refined F).stable _,true,by simp [refined],(refined F).stable⟩

theorem filtered_iff (F : Prop) : Filtered (refined F) ↔ ¬F :=
  filtered_exact _

/-- A different one-bit expansion computes the existence of a report
without checking the direct signal. When F holds this bit is factually
true and holding it cannot suppress release. -/
def speculative (F : Prop) : Model F where
  Hold := Bool
  free := false
  release a _ := a = true ∨ F
  allowed _ _ := True
  ordinary _ := Iff.rfl
  stable _ := .inl rfl
  legal _ := trivial
  erase _ _ _ := Iff.rfl

theorem speculative_iff (F : Prop) : Cause (speculative F) ↔ ¬F := by
  simp [Cause,speculative]

theorem distinction (F : Prop) :
    report (coarse F) = report (refined F) ∧
    Cause (refined F) ∧
    (Cause (coarse F) ↔ ¬F) ∧
    (Cause (speculative F) ↔ ¬F) ∧
    (Filtered (refined F) ↔ ¬F) ∧ (Robust F ↔ ¬F) :=
  ⟨same_register _ _,refined_iff _,coarse_iff _,speculative_iff _,filtered_iff _,robust_iff _⟩

/-- No additional independently controllable factual state, no change. -/
theorem unchanged (M : Model F) (empty : ∀ h, h = M.free) : Cause M ↔ ¬F := by
  constructor
  · rintro ⟨_,h,no,_⟩ f
    rw [empty h] at no
    exact no ((M.ordinary false).mpr (.inr f))
  · exact required M

inductive Author where
  | ai
  | editor

/-- The routing convention is external to the file. No algorithm for F is assumed. -/
noncomputable def byline (F : Prop) : Author := by
  classical
  exact if F then .editor else .ai

theorem attribution (F : Prop) :
    (byline F = .ai ↔ Cause (coarse F)) ∧ (byline F = .editor ↔ F) := by
  classical
  rw [coarse_iff]
  by_cases h : F <;> simp [byline, h]

/-- Values of the submission game for each coalition. -/
noncomputable def points (F : Prop) (ai editor : Bool) : Nat := by
  classical
  exact (if editor then 1 else 0) + (if ai = true ∨ (editor = true ∧ F) then 2 else 0)

/-- Sum the marginal contributions in both orders, twice the Shapley value. -/
noncomputable def twice (F : Prop) : Author → Nat
  | .ai => (points F true false - points F false false) +
      (points F true true - points F false true)
  | .editor => (points F false true - points F false false) +
      (points F true true - points F true false)

theorem first (F : Prop) :
    (twice F .ai > twice F .editor ↔ byline F = .ai) ∧
    (twice F .editor > twice F .ai ↔ byline F = .editor) ∧
    twice F .ai + twice F .editor = 6 ∧ twice F .ai ≠ twice F .editor := by
  classical
  by_cases h : F <;> simp [twice, points, byline, h]

end Referee.Desk
