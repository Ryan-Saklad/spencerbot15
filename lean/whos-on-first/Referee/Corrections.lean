import Referee.Transition

/-! Set changes under correction. For even allowances a correction only
adds candidates. For odd allowances it only deletes candidates. -/
namespace Referee.Ambiguity
open Referee.PermutationDesk Referee.Questions
variable {k : Nat}

theorem shell_fixed (x : Index k) (r : Nat) :
    Exact (fun s : Order k => moves s = r ∧ s.name x = x)
      (choose (k-1) r * derange r) := by
  let B := (List.finRange k).erase x
  have h := count_shapes (fun _ => True) derange [] B ((List.nodup_finRange k).erase _)
    (fun _ hu _ => (carries_count hu).congr (by simp)) r
  have bl : B.length = k-1 := by
    unfold B
    rw [List.length_erase_of_mem (List.mem_finRange _),List.length_finRange]
  rw [bl,List.length_nil,Nat.zero_add] at h
  apply h.congr
  intro s
  simp only [Shape,List.not_mem_nil,false_implies,implies_true,true_and,false_or,
    List.length_nil,Nat.zero_add,and_true]
  constructor
  · rintro ⟨hm,he⟩
    exact ⟨he,Classical.byContradiction (fun hn =>
      (List.nodup_finRange k).not_mem_erase (hm x hn))⟩
  · rintro ⟨he,hx⟩
    refine ⟨?_,he⟩
    intro i hi
    have nx : i ≠ x := by intro h; subst i; exact hi hx
    exact (List.mem_erase_of_ne nx).mpr (List.mem_finRange _)

theorem restored (p : Order k) (dir : Bool) {x y : Index k} (ne : x ≠ y) (r : Nat) :
    let C := Candidate (truth p) (2*r)
    let T := Candidate (typo p dir x y) (2*r)
    (∀ q, T q → C q) ∧
    Exact (fun q => C q ∧ ¬ T q) (choose (k-1) r * derange r) := by
  constructor
  · intro q
    obtain ⟨s,rfl⟩ := relative_onto p dir q
    rw [even_test p s dir ne,Candidate,score]
    omega
  · apply transfer p dir
    apply (shell_fixed x r).congr
    intro s
    rw [even_test p s dir ne,Candidate,score]
    unfold Moved
    grind

theorem withdrawn (p : Order k) (dir : Bool) {x y : Index k} (ne : x ≠ y) (r : Nat) :
    let C := Candidate (truth p) (2*(r+1)+1)
    let T := Candidate (typo p dir x y) (2*(r+1)+1)
    (∀ q, C q → T q) ∧
    Exact (fun q => T q ∧ ¬ C q) (choose (k-2) r * (derange (r+2)/(r+1))) := by
  constructor
  · intro q
    obtain ⟨s,rfl⟩ := relative_onto p dir q
    rw [odd_test p s dir ne,Candidate,score]
    omega
  · apply transfer p dir
    apply (shell_edge ne r).congr
    intro s
    rw [odd_test p s dir ne,Candidate,score]
    grind

theorem changed_lists (p : Order 1024) (dir : Bool) {x y : Index 1024} (ne : x ≠ y) :
    Exact (fun q => Candidate (truth p) 4 q ∧ ¬Candidate (typo p dir x y) 4 q) 522753 ∧
    Exact (fun q => Candidate (typo p dir x y) 5 q ∧ ¬Candidate (truth p) 5 q) 1022 := by
  have h := (restored p dir ne 2).2
  have g := (withdrawn p dir ne 1).2
  rw [choose_two,short_counts.2.2.1] at h
  rw [choose_one,show 1+2=3 by decide,short_counts.2.2.2] at g
  exact ⟨h,g⟩

theorem support_pair {i j : Index k} (ne : i ≠ j) :
    moves (switched i j) = 2 := by
  have h : Carries [i,j] (switched i j) := by
    intro x
    simp [Moved,switched,swap]
    grind
  exact length_of_carrier (by simp [ne]) h

/-- Four errors leave every name eligible for every position. -/
theorem eligible (p : Order k) (position name : Index k) :
    ∃ q, Candidate (truth p) 4 q ∧ q.name position = name := by
  let j := p.pos name
  by_cases hn : position = j
  · refine ⟨p,?_,?_⟩
    · have h : ∀ qs, dist (truth p) (truth p) qs = 0 := by
        intro qs
        induction qs with
        | nil => rfl
        | cons q qs ih => rw [dist,ih]; simp [miss]
      rw [Candidate,errors,h]
      decide
    · rw [hn]; exact p.right name
  · refine ⟨relative p false (switched position j),?_,?_⟩
    · rw [Candidate,score,support_pair hn]
      decide
    · change p.name (swap position j position) = name
      rw [swap,ite_eq_left rfl]
      exact p.right name

end Referee.Ambiguity
