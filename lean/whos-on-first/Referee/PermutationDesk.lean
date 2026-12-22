import Referee.Questions

/-! Lower bounds by swapping two indices on the identity-answer path. -/
namespace Referee.PermutationDesk
open Referee.Questions Referee.Questions.Tree
abbrev Index (k : Nat) := Fin k
abbrev Query (k : Nat) := Bool × Index k
abbrev Plan (k : Nat) := Tree (Query k) (Index k) (Index k → Index k)

variable {k : Nat}

structure Order (k : Nat) where
  name : Index k → Index k
  pos : Index k → Index k
  left : ∀ i, pos (name i) = i
  right : ∀ i, name (pos i) = i

def truth (p : Order k) (q : Query k) := if q.1 then p.pos q.2 else p.name q.2

def Solves (t : Plan k) := ∀ p : Order k, Safe (truth p) p.name t 1

def standard (k : Nat) : Order k := ⟨id,id,fun _ => rfl,fun _ => rfl⟩

def swap (i j z : Index k) := if z = i then j else if z = j then i else z

theorem undo (i j z : Index k) : swap i j (swap i j z) = z := by
  unfold swap
  grind

def switched (i j : Index k) : Order k := ⟨swap i j,swap i j,undo i j,undo i j⟩

theorem distinct {i j : Index k} (hne : i ≠ j) :
    (standard k).name ≠ (switched i j).name := by
  intro e
  have := congrFun e i
  exact hne (by simpa [standard,switched,swap] using this)

def uses (qs : List (Query k)) (i : Index k) := (qs.map Prod.snd).count i

theorem swap_dist {i j : Index k} (hne : i ≠ j) (qs : List (Query k)) :
    dist (truth (switched i j)) (truth (standard k)) qs = uses qs i + uses qs j := by
  unfold uses
  induction qs with
  | nil => simp [dist]
  | cons q qs ih =>
    simp only [dist,List.map_cons,List.count_cons,ih,beq_iff_eq]
    have e : miss (truth (switched i j) q) (truth (standard k) q) =
        (if q.2=i then 1 else 0)+(if q.2=j then 1 else 0) := by
      simp [truth,miss,switched,standard,swap]
      grind
    rw [e]
    omega

theorem tally (is : List (Index k)) (q : Query k) (qs : List (Query k)) :
    (is.map (uses (q::qs))).sum = (is.map (uses qs)).sum + is.count q.2 := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.count_cons,ih]
    simp only [uses,List.map_cons,List.count_cons,beq_iff_eq]
    split <;> split <;> grind

theorem all_tallied (qs : List (Query k)) :
    ((List.finRange k).map (uses qs)).sum = qs.length := by
  induction qs with
  | nil =>
    suffices ∀ is : List (Index k), (is.map (uses [])).sum = 0 from this _
    intro is
    induction is with
    | nil => rfl
    | cons i is ih => rw [List.map_cons,List.sum_cons,ih]; simp [uses]
  | cons q qs ih =>
    rw [tally,ih,(List.nodup_finRange _).count,ite_eq_left (List.mem_finRange _)]
    rfl

theorem total_floor (f : Index k → Nat) (is : List (Index k)) (d : Nat)
    (h : ∀ i ∈ is, d ≤ f i) : d*is.length ≤ (is.map f).sum := by
  induction is with
  | nil => simp
  | cons i is ih =>
    have := h i List.mem_cons_self
    have := ih (by intro j hj; exact h j (by simp [hj]))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem split_sum (f : Index k → Nat) (is : List (Index k)) (i : Index k) (hi : i ∈ is) :
    (is.map f).sum = f i + ((is.erase i).map f).sum := by
  induction is with
  | nil => simp at hi
  | cons j is ih =>
    by_cases h : j=i
    · subst j; simp
    · have hx := ih ((List.mem_cons.mp hi).resolve_left (Ne.symm h))
      rw [List.erase_cons_tail (by simp [h]),List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,hx]
      omega

theorem light (qs : List (Query k)) (i : Index k) (d : Nat)
    (h : ∀ j, j ≠ i → d ≤ uses qs j) :
    uses qs i + d*(k-1) ≤ qs.length := by
  let is := List.finRange k
  have hi : i ∈ is := List.mem_finRange _
  have e := total_floor (uses qs) (is.erase i) d (by
    intro j hj
    apply h
    intro eq
    subst j
    exact (List.nodup_finRange _).not_mem_erase hj)
  rw [List.length_erase_of_mem hi] at e
  have he := split_sum (uses qs) is i hi
  unfold is at e he
  rw [List.length_finRange] at e
  rw [all_tallied] at he
  omega

theorem enough (qs : List (Query k)) (d : Nat) (h : ∀ i, d ≤ uses qs i) :
    d*k ≤ qs.length := by
  have he := total_floor (uses qs) (List.finRange k) d (fun i _ => h i)
  rw [all_tallied,List.length_finRange] at he
  exact he

theorem cover_two (hk : 2 ≤ k) (qs : List (Query k))
    (h : ∀ i j, i ≠ j → 1 < uses qs i + uses qs j) : k ≤ qs.length := by
  by_cases e : ∀ i, 1 ≤ uses qs i
  · simpa using enough qs 1 e
  · obtain ⟨i,hi⟩ := Classical.not_forall.mp e
    have := light qs i 2 (by intro j hj; have := h j i hj; omega)
    omega

theorem cover_three (hk : 2 ≤ k) (qs : List (Query k))
    (h : ∀ i j, i ≠ j → 2 < uses qs i + uses qs j) : 2*k-1 ≤ qs.length := by
  by_cases e : ∀ i, 2 ≤ uses qs i
  · have := enough qs 2 e; omega
  · obtain ⟨i,hi⟩ := Classical.not_forall.mp e
    by_cases ez : uses qs i = 0
    · have := light qs i 3 (by intro j hj; have := h j i hj; omega)
      omega
    · have := light qs i 2 (by intro j hj; have := h j i hj; omega)
      omega

theorem adaptive_lower (hk : 2 ≤ k) {t : Plan k} {n : Nat} (hs : Solves t) (hd : Within t n) :
    k+1 ≤ n := by
  cases n with
  | zero =>
    have := adaptive_three (distinct (i:=⟨0,by omega⟩) (j:=⟨1,by omega⟩) (k:=k) (by simp))
      (hs _) (hs _) hd
    omega
  | succ n =>
    have he := cover_two hk (path (truth (standard k)) n t) (by
      intro i j ne
      rw [← swap_dist ne]
      exact adaptive_separation (distinct ne) (hs _) (hs _) hd)
    have := path_length (truth (standard k)) n t
    omega

theorem fixed_lower (hk : 2 ≤ k) {t : Plan k} {qs : List (Query k)} (hs : Solves t)
    (hd : Fixed t qs) : 2*k-1 ≤ qs.length := by
  apply cover_three hk
  intro i j ne
  rw [← swap_dist ne]
  exact fixed_separation (Ne.symm (distinct ne)) (hs _) (hs _) hd

end Referee.PermutationDesk
