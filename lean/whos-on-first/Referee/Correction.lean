import Referee.PermutationDesk

/-! An executable adaptive correction tree. After asking for all names
in order, ask only the repeated name which position belongs to it. -/
namespace Referee.PermutationDesk
open Referee.Questions Referee.Questions.Tree

section
variable {Q A : Type} [DecidableEq A] {f g : Q → A} {qs : List Q}

theorem discrepant {i : Q} (hi : i ∈ qs) (he : f i ≠ g i) : 1 ≤ dist f g qs := by
  induction qs with
  | nil => simp at hi
  | cons q qs ih =>
    rw [dist]
    rcases List.mem_cons.mp hi with rfl|h
    · rw [miss,ite_eq_right he]; omega
    · have := ih h; omega

theorem two_errors {i j : Q} (hi : i ∈ qs) (hj : j ∈ qs) (hne : i ≠ j)
    (he : f i ≠ g i) (hf : f j ≠ g j) : 2 ≤ dist f g qs := by
  induction qs with
  | nil => simp at hi
  | cons q qs ih =>
    rw [dist]
    rcases List.mem_cons.mp hi with rfl|h
    · have := discrepant ((List.mem_cons.mp hj).resolve_left (Ne.symm hne)) hf
      rw [miss,ite_eq_right he]; omega
    · rcases List.mem_cons.mp hj with rfl|h'
      · have := discrepant h he
        rw [miss,ite_eq_right hf]; omega
      · have := ih h h'; omega

end

variable {k : Nat}

theorem Order.injective (p : Order k) : Function.Injective p.name := by
  intro i j he
  have h := congrArg p.pos he
  rwa [p.left,p.left] at h

def askFor (b : Bool) (is : List (Index k)) : List (Query k) :=
  is.map (fun i => (b,i))

theorem new_queries (b : Bool) {is : List (Index k)} (hi : is.Nodup) :
    (askFor b is).Nodup := by
  rw [askFor,List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact List.Pairwise.imp (by intro i j h he; exact h (congrArg Prod.snd he)) hi

theorem asked (b : Bool) {is : List (Index k)} {i : Index k} (hi : i ∈ is) :
    (b,i) ∈ askFor b is := List.mem_map.mpr ⟨i,hi,rfl⟩

def positions (k : Nat) := askFor false (List.finRange k)

theorem forward (i : Index k) : (false,i) ∈ positions k := asked false (List.mem_finRange i)

theorem fresh_forward (k : Nat) : (positions k).Nodup := new_queries _ (List.nodup_finRange _)

theorem no_reverse (i : Index k) : (true,i) ∉ positions k := by simp [positions,askFor]

/-- Return the duplicated name, if any. -/
def duplicate (v : Index k → Index k) : Option (Index k) :=
  ((List.finRange k).find? fun i => decide (∃ j, i ≠ j ∧ v i = v j)).map v

def absent (v : Index k → Index k) : Option (Index k) :=
  (List.finRange k).find? fun x => decide (∀ j, v j ≠ x)

def repair (v : Index k → Index k) (dup missing actual : Index k) (j : Index k) :=
  if v j = dup ∧ j ≠ actual then missing else v j

def checkAnswers (v : Index k → Index k) : Plan k :=
  match duplicate v, absent v with
  | some dup, some missing => ask (true,dup) (fun actual => done (repair v dup missing actual))
  | _, _ => done v

def finish (w : Query k → Index k) : Plan k := checkAnswers (fun i => w (false,i))

def adaptive (k : Nat) : Plan k := collect finish (positions k) Prod.snd

theorem clean (p : Order k) : duplicate p.name = none := by
  unfold duplicate
  have h : (List.finRange k).find? (fun i => decide (∃ j, i ≠ j ∧ p.name i = p.name j)) = none := by
    rw [List.find?_eq_none]
    intro i _
    rw [decide_eq_true_eq]
    rintro ⟨j,hn,he⟩
    exact hn (p.injective he)
  rw [h]
  rfl

structure Corrupted (p : Order k) (v : Index k → Index k) (i : Index k) : Prop where
  wrong : p.name i ≠ v i
  rest : ∀ j, j ≠ i → v j = p.name j

namespace Corrupted
variable {p : Order k} {v : Index k → Index k} {i : Index k}

theorem other (h : Corrupted p v i) : p.pos (v i) ≠ i := by
  intro he
  have e := p.right (v i)
  rw [he] at e
  exact h.wrong e

theorem repeated (h : Corrupted p v i) : duplicate v = some (v i) := by
  let pred := fun a => decide (∃ j, a ≠ j ∧ v a = v j)
  change Option.map v ((List.finRange k).find? pred) = _
  cases e : (List.finRange k).find? pred with
  | none =>
    have he := List.find?_eq_none.mp e i (List.mem_finRange _)
    apply False.elim
    apply he
    exact decide_eq_true ⟨p.pos (v i),Ne.symm h.other,by rw [h.rest _ h.other,p.right]⟩
  | some a =>
    have hf := List.find?_some e
    unfold pred at hf
    obtain ⟨b,hn,he⟩ := of_decide_eq_true hf
    by_cases ha : a = i
    · rw [ha]; rfl
    by_cases hb : b = i
    · rw [hb] at he; exact congrArg some he
    rw [h.rest a ha,h.rest b hb] at he
    exact False.elim (hn (p.injective he))

theorem missing (h : Corrupted p v i) : absent v = some (p.name i) := by
  unfold absent
  cases e : (List.finRange k).find? (fun x => decide (∀ j, v j ≠ x)) with
  | none =>
    apply False.elim
    apply List.find?_eq_none.mp e _ (List.mem_finRange (p.name i))
    apply decide_eq_true
    intro j he
    by_cases hj : j=i
    · subst j; exact h.wrong he.symm
    · rw [h.rest j hj] at he
      exact hj (p.injective he)
  | some a =>
    have hf := List.find?_some e
    have ha := of_decide_eq_true hf
    by_cases hn : p.pos a = i
    · rw [← hn,p.right]
    · have := ha (p.pos a)
      rw [h.rest _ hn,p.right] at this
      contradiction

theorem restored (h : Corrupted p v i) : repair v (v i) (p.name i) (p.pos (v i)) = p.name := by
  funext j
  unfold repair
  by_cases he : j=i
  · subst j; exact ite_eq_left ⟨rfl,Ne.symm h.other⟩
  · rw [h.rest _ he]
    apply ite_eq_right
    rintro ⟨h1,h2⟩
    rw [← h1,p.left] at h2
    contradiction

theorem resolved (h : Corrupted p v i) : Safe (truth p) p.name (checkAnswers v) 0 := by
  rw [checkAnswers,h.repeated,h.missing]
  intro a ha
  have he : p.pos (v i) = a := by
    change miss (p.pos (v i)) a ≤ 0 at ha
    unfold miss at ha
    split at ha <;> first | assumption | omega
  subst a
  exact h.restored

end Corrupted

theorem adaptive_correct (k : Nat) : Solves (adaptive k) := by
  intro p
  apply collect_safe _ _ (fresh_forward k)
  intro w _ b hb
  let v := fun i => w (false,i)
  change Safe (truth p) p.name (checkAnswers v) b
  by_cases h : ∀ i, p.name i = v i
  · rw [show v = p.name from (funext h).symm,checkAnswers,clean]
    rfl
  obtain ⟨i,hi⟩ := Classical.not_forall.mp h
  have he : truth p (false,i) ≠ w (false,i) := hi
  have := discrepant (forward i) he
  have hc : Corrupted p v i := by
    refine ⟨hi,?_⟩
    intro j hj
    apply Classical.byContradiction
    intro hn
    have := two_errors (f:=truth p) (g:=w) (forward j) (forward i) (by simp [hj]) (Ne.symm hn) he
    omega
  rw [show b=0 by omega]
  exact hc.resolved

theorem adaptive_within (k : Nat) : Within (adaptive k) (k+1) := by
  have h : (positions k).length = k := by simp [positions,askFor]
  have e := collect_within finish (positions k) Prod.snd (n:=1) (by
    intro w
    unfold finish checkAnswers
    split <;> simp [Within])
  rwa [h] at e

theorem adaptive_fresh (k : Nat) : Fresh (adaptive k) [] := by
  apply collect_fresh _ _ _ _ (fresh_forward k) (by simp)
  intro w past h
  unfold finish checkAnswers
  split
  · rename_i dup missing _ _
    rw [Fresh]
    exact ⟨fun he => no_reverse dup ((h _ he).resolve_right (List.not_mem_nil)),by intro; trivial⟩
  · trivial

end Referee.PermutationDesk
