import Referee.Recount

/-! Constructing a decision tree with a limit on *truthful* replies.
A batch stops at its first answer to reach a threshold, or when every
possible explanation already exceeds the allowed number of errors. -/
namespace Referee.Recount
open Referee.Questions Referee.Questions.Tree
variable {Q A H P : Type} [DecidableEq A]
variable {F : P → Q → A} {out : P → H} {e : Nat} {loss credit : P → Nat}

def Can (F : P → Q → A) (out : P → H) (e : Nat) (loss credit : P → Nat) :=
  ∃ T, ∀ p, loss p ≤ e → Good (F p) (out p) T (e-loss p) (credit p)

theorem branch (q : Q) (pos : ∀ p, loss p ≤ e → 0 < credit p)
    (step : ∀ a, Can F out e (fun p => loss p + miss (F p q) a)
      (fun p => credit p - paid (F p q) a)) :
    Can F out e loss credit := by
  obtain ⟨next,hn⟩ := Classical.axiomOfChoice step
  refine ⟨ask q next,?_⟩
  intro p hp a ha
  have h := pos p hp
  have := unit (F p q) a
  refine ⟨by omega,?_⟩
  rw [Nat.sub_sub]
  exact hn a p (by exact (show loss p + miss (F p q) a ≤ e by omega))

theorem vacant (default : H) (h : ∀ p, e < loss p) : Can F out e loss credit := by
  exact ⟨done default,fun p hp => False.elim (by have := h p; omega)⟩

/-- r and m count agreements and disagreements within the current batch.
The crossing inequality is what pays for the final comparison. -/
structure Batch (a : Nat) (r m : A → Nat) (winner : A) : Prop where
  cap : ∀ x, r x ≤ a
  won : r winner = a
  cross : ∀ x y, x ≠ y → r x ≤ m y

theorem batch (q : Q) (a : Nat) (default : H)
    (endgame : ∀ (r m : A → Nat) (winner : A), Batch a r m winner →
      Can F out e (fun p => loss p + m (F p q))
        (fun p => credit p + a - r (F p q))) :
    Can F out e loss (fun p => credit p + a) := by
  classical
  have loop : ∀ fuel (r m : A → Nat), (∀ x, r x ≤ a) →
      (∀ x y, x ≠ y → r x ≤ m y) → (∀ x, r x + m x + fuel = a+e+1) →
      Can F out e (fun p => loss p + m (F p q))
        (fun p => credit p + a - r (F p q)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro r m cap _ budget
      apply vacant default
      intro p
      have := budget (F p q)
      have := cap (F p q)
      omega
    | succ n ih =>
      intro r m cap cross budget
      by_cases win : ∃ x, r x = a
      · obtain ⟨x,hx⟩ := win
        exact endgame r m x ⟨cap,hx,cross⟩
      have lt (x : A) : r x < a := by
        have : r x ≠ a := fun hx => win ⟨x,hx⟩
        have := cap x
        omega
      apply branch q (by intro p _; have := lt (F p q); omega)
      intro y
      have hh := ih (fun x => r x + paid x y) (fun x => m x + miss x y)
        (by intro x; have := lt x; have := unit x y; omega)
        (by
          intro x z hx
          have := cross x z hx
          unfold paid miss
          split <;> split <;> grind)
        (by intro x; have := budget x; have := unit x y; omega)
      simpa only [Nat.add_assoc,Nat.sub_sub] using hh
  simpa using loop (a+e+1) (fun _ => 0) (fun _ => 0) (by simp)
    (by simp) (by simp)

/-- If at most two different outputs survive, ask a distinguishing question
until one is excluded. Each truthful reply eliminates one unit of the
other candidate's remaining error allowance. -/
def Few (out : P → H) (loss : P → Nat) (e : Nat) :=
  ∀ p q r, loss p ≤ e → loss q ≤ e → loss r ≤ e →
    out p = out q ∨ out p = out r ∨ out q = out r

theorem runoff (default : H) (few : Few out loss e)
    (distinguish : ∀ p r, out p ≠ out r → ∃ q, F p q ≠ F r q)
    (coherent : ∀ p r, out p = out r → F p = F r)
    (res : ∀ p r, loss p ≤ e → loss r ≤ e → out p ≠ out r → e < credit p + loss r) :
    Can F out e loss credit := by
  classical
  by_cases two : ∃ p r, loss p ≤ e ∧ loss r ≤ e ∧ out p ≠ out r
  · obtain ⟨p,r,hp,hr,ne⟩ := two
    obtain ⟨q,hq⟩ := distinguish p r ne
    have neq : ∀ i j, loss i ≤ e → loss j ≤ e → out i ≠ out j → F i q ≠ F j q := by
      intro i j hi hj he
      have hx := few p r i hp hr hi
      have hy := few p r j hp hr hj
      rcases hx with h|h|h
      · contradiction
      all_goals
        have := coherent _ _ h
        rcases hy with g|g|g
        · contradiction
        all_goals
          have := coherent _ _ g
          grind
    have loop : ∀ n (L C : P → Nat),
        (∀ i j, L i ≤ e → L j ≤ e → out i ≠ out j → F i q ≠ F j q) →
        (∀ i j, L i ≤ e → L j ≤ e → out i ≠ out j → e < C i + L j) →
        (∀ i j, L i ≤ e → L j ≤ e → out i ≠ out j → 2*e < L i + L j + n) →
        Can F out e L C := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro L C diff bal fuel
        by_cases active : ∃ i, L i ≤ e
        · obtain ⟨i,hi⟩ := active
          by_cases alt : ∃ j, L j ≤ e ∧ out i ≠ out j
          · obtain ⟨j,hj,nij⟩ := alt
            have hn := fuel i j hi hj nij
            apply branch q
            · intro x hx
              by_cases eq : out x = out i
              · have := bal x j hx hj (by grind)
                omega
              · have := bal x i hx hi eq
                omega
            intro a
            apply ih (n-1) (by omega)
            · intro x y hx hy ne'
              exact diff x y (by omega) (by omega) ne'
            · intro x y hx hy ne'
              have := diff x y (by omega) (by omega) ne'
              have := bal x y (by omega) (by omega) ne'
              unfold paid miss
              split <;> split <;> grind
            · intro x y hx hy ne'
              have := diff x y (by omega) (by omega) ne'
              have := fuel x y (by omega) (by omega) ne'
              have hmiss : 1 ≤ miss (F x q) a + miss (F y q) a := by
                unfold miss
                split <;> split <;> grind
              omega
          · refine ⟨done (out i),?_⟩
            intro j hj
            exact Classical.byContradiction (fun h => alt ⟨j,hj,h⟩)
        · exact vacant default (by intro i; have : ¬L i ≤ e := fun h => active ⟨i,h⟩; omega)
    exact loop (2*e+1) loss credit neq res (by intros; omega)
  by_cases active : ∃ i, loss i ≤ e
  · obtain ⟨i,hi⟩ := active
    refine ⟨done (out i),?_⟩
    intro j hj
    exact Classical.byContradiction (fun h => two ⟨i,j,hi,hj,h⟩)
  · exact vacant default (by intro i; have : ¬loss i ≤ e := fun h => active ⟨i,h⟩; omega)

end Referee.Recount
