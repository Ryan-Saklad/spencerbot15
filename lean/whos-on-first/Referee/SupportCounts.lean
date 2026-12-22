import Referee.Derangements

/-! Partition orders by exact moved set. The recursion adds an optional
point either to the mandatory moved list or to the fixed complement. -/
namespace Referee.Ambiguity
open Referee.PermutationDesk

def choose : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | k+1,n+1 => choose k n + choose k (n+1)

theorem choose_zero (k : Nat) : choose k 0 = 1 := by cases k <;> rfl

theorem choose_one (k : Nat) : choose k 1 = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [choose,choose_zero,ih]; omega

theorem choose_two (k : Nat) : choose k 2 = k*(k-1)/2 := by
  have h : 2*choose k 2 = k*(k-1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [choose,choose_one,Nat.mul_add,ih,Nat.add_sub_cancel,Nat.succ_mul]
      cases k with
      | zero => rfl
      | succ k => rw [Nat.add_sub_cancel]; grind
  omega

variable {k : Nat}
def support (p : Order k) := (List.finRange k).filter (fun x => decide (p.name x ≠ x))
def moves (p : Order k) := (support p).length

theorem moved_count (p : Order k) : Exact (Moved p) (moves p) := by
  refine ⟨support p,List.Pairwise.filter _ (List.nodup_finRange _),rfl,?_⟩
  intro x
  simp [support,Moved]

theorem length_of_carrier {A : List (Index k)} (hd : A.Nodup) {p : Order k}
    (h : Carries A p) : moves p = A.length :=
  (moved_count p).unique ⟨A,hd,rfl,fun x => (h x).symm⟩

theorem size_bound {A : List (Index k)} (hd : A.Nodup) {p : Order k}
    (h : ∀ x ∈ A, Moved p x) : A.length ≤ moves p := by
  obtain ⟨S,_,e,hm⟩ := moved_count p
  rw [← e]
  exact hd.length_le_of_subset (by intro x hx; exact (hm x).mpr (h x hx))

def Shape (A B : List (Index k)) (n : Nat) (p : Order k) :=
  (∀ x ∈ A, Moved p x) ∧ (∀ x, Moved p x → x ∈ A ∨ x ∈ B) ∧ moves p = A.length+n

theorem shape_zero {A : List (Index k)} (hd : A.Nodup) (B : List (Index k)) (p : Order k) :
    Shape A B 0 p ↔ Carries A p := by
  constructor
  · rintro ⟨ha,_,he⟩ x
    refine ⟨?_,ha x⟩
    intro hm
    apply Classical.byContradiction
    intro hn
    have := size_bound (List.nodup_cons.mpr ⟨hn,hd⟩) (p:=p) (by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · exact hm
      · exact ha _ h)
    rw [List.length_cons] at this
    omega
  · intro hc
    exact ⟨fun x => (hc x).mpr,fun x h => Or.inl ((hc x).mp h),length_of_carrier hd hc⟩

theorem shape_step (A B : List (Index k)) (x : Index k) (n : Nat) (p : Order k) :
    Shape A (x::B) (n+1) p ↔ Shape (x::A) B n p ∨ Shape A B (n+1) p := by
  simp only [Shape,List.mem_cons,List.length_cons]
  constructor
  · rintro ⟨ha,hb,he⟩
    by_cases h : Moved p x
    · left
      refine ⟨?_,?_,by omega⟩
      · intro y hy
        rcases hy with rfl|hn
        · exact h
        · exact ha y hn
      · intro y hy
        have := hb y hy
        grind
    · right
      refine ⟨ha,?_,he⟩
      intro y hy
      have := hb y hy
      grind
  · rintro (⟨ha,hb,he⟩|⟨ha,hb,he⟩)
    · refine ⟨fun y hy => ha y (Or.inr hy),?_,by omega⟩
      intro y hy
      have := hb y hy
      grind
    · refine ⟨ha,?_,he⟩
      intro y hy
      have := hb y hy
      grind

theorem count_shapes (P : Order k → Prop) (cost : Nat → Nat)
    (A B : List (Index k)) (hd : (A++B).Nodup)
    (base : ∀ C : List (Index k), C.Nodup → A ⊆ C →
      Exact (fun p => Carries C p ∧ P p) (cost C.length)) (n : Nat) :
    Exact (fun p => Shape A B n p ∧ P p) (choose B.length n * cost (A.length+n)) := by
  induction B generalizing A n with
  | nil =>
    rw [List.append_nil] at hd
    cases n with
    | zero =>
      rw [choose_zero,Nat.one_mul,Nat.add_zero]
      exact (base A hd (fun {_} h => h)).congr (by intro p; rw [shape_zero hd])
    | succ n =>
      rw [List.length_nil,choose,Nat.zero_mul]
      apply Exact.empty
      rintro p ⟨⟨ha,hb,he⟩,_⟩
      have h : Carries A p :=
        fun x => ⟨fun hm => (hb x hm).resolve_right List.not_mem_nil,ha x⟩
      have := length_of_carrier hd h
      omega
  | cons x B ih =>
    obtain ⟨ha,hb,hcross⟩ := List.nodup_append.mp hd
    obtain ⟨hn,hu⟩ := List.nodup_cons.mp hb
    have hx : x ∉ A := fun hm => hcross x hm x List.mem_cons_self rfl
    cases n with
    | zero =>
      rw [choose_zero,Nat.one_mul,Nat.add_zero]
      exact (base A ha (fun {_} h => h)).congr (by intro p; rw [shape_zero ha])
    | succ n =>
      have tail : (A++B).Nodup :=
        List.nodup_append.mpr ⟨ha,hu,fun y hy z hz => hcross y hy z (by simp [hz])⟩
      have front : ((x::A)++B).Nodup := by
        rw [List.cons_append,List.nodup_cons,List.mem_append]
        exact ⟨not_or.mpr ⟨hx,hn⟩,tail⟩
      have h1 := ih (x::A) front (fun C hC hsub => base C hC (by
        intro y hy; exact hsub (by simp [hy]))) n
      have h2 := ih A tail base (n+1)
      rw [List.length_cons,show A.length+1+n = A.length+(n+1) by omega] at h1
      rw [List.length_cons,choose,Nat.add_mul]
      have hdis : ∀ p, (Shape (x::A) B n p ∧ P p) →
          (Shape A B (n+1) p ∧ P p) → False := by
        intro p h g
        exact (g.1.2.1 x (h.1.1 x List.mem_cons_self)).elim hx hn
      apply (h1.add h2 hdis).congr
      intro p
      rw [shape_step]
      grind

end Referee.Ambiguity
