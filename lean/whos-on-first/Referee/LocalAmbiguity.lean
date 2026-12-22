import Referee.Corrections

/-! What does the shorter list actually tell the clerk? At the affected
question every answer is still possible. At each other question asked in
that direction there are exactly two possibilities. -/
namespace Referee.Ambiguity
open Referee.PermutationDesk Referee.Questions
variable {k : Nat}

theorem two_points (s : Order k) (x : Index k) (h : moves s ≤ 2)
    (hx : Moved s x) :
    ∀ i, s.name i = swap x (s.name x) i := by
  let j := s.name x
  have ne : j ≠ x := hx
  have hm : Moved s j := moved_image s hx
  have only (i : Index k) (hi : Moved s i) : i=x ∨ i=j := by
    apply Classical.byContradiction
    intro hn
    have hd : [i,x,j].Nodup := by simp; grind
    have hs := size_bound hd (p:=s) (by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl <;> assumption)
    simp at hs
    omega
  have first : s.name j = x := (only _ (moved_image s hm)).resolve_right hm
  intro i
  change s.name i = swap x j i
  by_cases hi : i=x
  · subst i; simp [swap,j]
  by_cases hj : i=j
  · subst i; simp [swap,ne,first]
  have e : s.name i = i := Classical.byContradiction
    (fun hn => (only _ hn).elim hi hj)
  simp [swap,hi,hj,e]

theorem star (p : Order k) (dir : Bool) {x y : Index k} (ne : x ≠ y) (q : Order k) :
    Candidate (typo p dir x y) 4 q ↔ ∃ j, q = relative p dir (switched x j) := by
  constructor
  · obtain ⟨s,rfl⟩ := relative_onto p dir q
    rw [even_test p s dir ne 2]
    rintro (h|⟨h,hm⟩)
    · refine ⟨x,congrArg (relative p dir) (order_eq ?_)⟩
      intro i
      have he : s.name i = i := by
        apply Classical.byContradiction
        intro hn
        have hne : Moved s (s.name i) := moved_image s (x:=i) hn
        have hd : [s.name i,i].Nodup := by simp [hn]
        have hh := size_bound hd (p:=s) (by
          intro z hz
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
          rcases hz with rfl|rfl
          · exact hne
          · exact hn)
        simp at hh
        omega
      simp [switched,swap,he]; grind
    · exact ⟨s.name x,congrArg (relative p dir) (order_eq (two_points s x (by omega) hm))⟩
  · rintro ⟨j,rfl⟩
    rw [even_test p _ dir ne 2]
    by_cases h : x=j
    · subst j
      have he : Carries [] (switched x x) := by
        intro i
        simp [Moved,switched,swap]
        grind
      left
      rw [length_of_carrier (by simp) he]
      simp
    · exact Or.inr ⟨support_pair h,by simp [Moved,switched,swap,Ne.symm h]⟩

theorem possible_reply (p : Order k) (dir : Bool) {x y : Index k} (ne : x ≠ y)
    (i v : Index k) :
    (∃ q, Candidate (typo p dir x y) 4 q ∧ truth q (dir,i) = v) ↔
      i=x ∨ v = truth p (dir,i) ∨ v = truth p (dir,x) := by
  constructor
  · rintro ⟨q,hq,hv⟩
    obtain ⟨j,rfl⟩ := (star p dir ne q).mp hq
    rw [read_relative] at hv
    simp only [switched,swap] at hv
    grind
  · intro h
    obtain ⟨u,hu⟩ : ∃ u, truth p (dir,u) = v := by
      cases dir
      · exact ⟨_,p.right _⟩
      · exact ⟨_,p.left _⟩
    have possible (j : Index k) (hj : swap x j i = u) :
        ∃ q, Candidate (typo p dir x y) 4 q ∧ truth q (dir,i) = v := by
      refine ⟨_,(star p dir ne _).mpr ⟨j,rfl⟩,?_⟩
      rw [read_relative]
      change truth p (dir,swap x j i) = v
      rw [hj,hu]
    rcases h with he|he|he
    · exact possible u (by simp [swap,he])
    · have h' := (reply_injective p dir).mp (hu.trans he)
      exact possible x (by unfold swap; grind)
    · have h' := (reply_injective p dir).mp (hu.trans he)
      exact possible i (by unfold swap; grind)

end Referee.Ambiguity
