import Referee.FullRecord

/-! Exact lists for every tolerance, every original order, and every
single change in either direction. The only boundary terms are the
orders moving one specified point or using one specified directed edge. -/
namespace Referee.Ambiguity
open Referee.PermutationDesk Referee.Questions
variable {k : Nat}

theorem dist_congr (q : Order k) (r t : Replies k) (xs : List (Query k))
    (h : ∀ i ∈ xs, r i = t i) : dist (truth q) r xs = dist (truth q) t xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [dist,dist,h _ List.mem_cons_self,ih (fun j hj => h j (by simp [hj]))]

theorem one_change (q : Order k) (r t : Replies k) (i : Query k)
    (h : ∀ j, j ≠ i → r j = t j) :
    errors r q + miss (truth q i) (t i) = errors t q + miss (truth q i) (r i) := by
  have he := List.perm_cons_erase ((full_properties k).2.2 i)
  have eq := dist_congr q r t ((full k).erase i) (by
    intro j hj
    apply h
    intro e; subst j
    exact (full_properties k).1.not_mem_erase hj)
  rw [errors,errors,perm_dist _ r he,perm_dist _ t he,dist,dist,eq]
  omega

theorem typo_score (p s : Order k) (dir : Bool) {x y : Index k} (ne : x ≠ y) :
    errors (typo p dir x y) (relative p dir s) + miss (s.name x) x =
      2*moves s + miss (s.name x) y := by
  have he := one_change (relative p dir s) _ _ (dir,x) (typo_wrong p dir ne).2
  rw [score,read_relative,show typo p dir x y (dir,x) = truth p (dir,y) by simp [typo]] at he
  simpa only [miss,reply_injective] using he

theorem even_test (p s : Order k) (dir : Bool) {x y : Index k} (ne : x ≠ y) (r : Nat) :
    Candidate (typo p dir x y) (2*r) (relative p dir s) ↔
      moves s < r ∨ (moves s = r ∧ Moved s x) := by
  have e := typo_score p s dir ne
  unfold Candidate Moved
  unfold miss at e
  split at e <;> split at e <;> grind

theorem odd_test (p s : Order k) (dir : Bool) {x y : Index k} (ne : x ≠ y) (r : Nat) :
    Candidate (typo p dir x y) (2*r+1) (relative p dir s) ↔
      moves s ≤ r ∨ (moves s = r+1 ∧ s.name x = y) := by
  have e := typo_score p s dir ne
  unfold Candidate
  unfold miss at e
  split at e <;> split at e <;> grind

theorem transfer (p : Order k) (dir : Bool) (P : Order k → Prop) {n : Nat}
    (h : Exact (fun s => P (relative p dir s)) n) : Exact P n := by
  apply h.image _ (relative_injective p dir) (fun _ hm => hm)
  intro q hq
  obtain ⟨s,rfl⟩ := relative_onto p dir q
  exact ⟨s,hq,rfl⟩

theorem clean_list (p : Order k) (e : Nat) :
    Exact (Candidate (truth p) e) (ball k (e/2)) := by
  apply transfer p false
  apply (within k (e/2)).congr
  intro s
  rw [Candidate,score]
  omega

theorem even_list (p : Order k) (dir : Bool) {x y : Index k} (ne : x ≠ y) (r : Nat) :
    Exact (Candidate (typo p dir x y) (2*(r+1)))
      (ball k r + choose (k-1) r * derange (r+1)) := by
  apply transfer p dir
  have h := (within k r).add (shell_moving x r) (by intro s h g; omega)
  apply h.congr
  intro s
  rw [even_test p s dir ne]
  exact or_congr (show moves s ≤ r ↔ moves s < r+1 from by omega) Iff.rfl

theorem odd_list (p : Order k) (dir : Bool) {x y : Index k} (ne : x ≠ y) (r : Nat) :
    Exact (Candidate (typo p dir x y) (2*(r+1)+1))
      (ball k (r+1) + choose (k-2) r * (derange (r+2)/(r+1))) := by
  apply transfer p dir
  have h := (within k (r+1)).add (shell_edge ne r) (by intro s h g; omega)
  apply h.congr
  intro s
  exact (odd_test p s dir ne (r+1)).symm

theorem zero_list (p : Order k) (dir : Bool) {x y : Index k} (ne : x ≠ y) :
    Exact (Candidate (typo p dir x y) 0) 0 := by
  apply transfer p dir
  apply Exact.empty
  intro s h
  have hh := (even_test p s dir ne 0).mp h
  have hx := hh.resolve_left (by omega)
  have := size_bound (A:=[x]) (by simp) (p:=s) (by simpa using hx.2)
  simp at this
  omega

theorem one_list (p : Order k) (dir : Bool) {x y : Index k} (ne : x ≠ y) :
    Exact (Candidate (typo p dir x y) 1) 1 := by
  apply transfer p dir
  have hx : Exact (fun s : Order k => moves s = 1) 0 := by
    simpa [short_counts.2.1] using shell k 1
  have hb : Exact (fun s : Order k => moves s ≤ 0) 1 := by
    simpa [ball,short_counts.1,choose_zero] using within k 0
  apply hb.congr
  intro s
  rw [odd_test p s dir ne 0]
  have hne : moves s ≠ 1 := by
    obtain ⟨xs,_,h0,hmem⟩ := hx
    have hempty : xs = [] := List.eq_nil_of_length_eq_zero h0
    intro he
    have hey := (hmem s).mpr he
    rw [hempty] at hey
    exact List.not_mem_nil hey
  omega

/-- The illustrated counts hold for every record formed by altering a
single reply, for every roster and either direction of question. -/
theorem four_five (p : Order k) (dir : Bool) {x y : Index k} (ne : x ≠ y) :
    Exact (Candidate (truth p) 4) (1 + k*(k-1)/2) ∧
    Exact (Candidate (truth p) 5) (1 + k*(k-1)/2) ∧
    Exact (Candidate (typo p dir x y) 4) k ∧
    Exact (Candidate (typo p dir x y) 5) (1 + k*(k-1)/2 + (k-2)) := by
  obtain ⟨h0,h1,h2,h3⟩ := short_counts
  have hpos : 0 < k := by have := x.isLt; omega
  have hb : ball k 1 = 1 := by simp [ball,h0,h1,choose_zero]
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [show 4/2=2 by decide,ball_two] using clean_list p 4
  · simpa only [show 5/2=2 by decide,ball_two] using clean_list p 5
  · have h := even_list p dir ne 1
    change Exact _ (ball k 1 + choose (k-1) 1 * derange 2) at h
    rw [hb,choose_one,h2,Nat.mul_one,show 1+(k-1)=k by omega] at h
    exact h
  · have h := odd_list p dir ne 1
    change Exact _ (ball k 2 + choose (k-2) 1 * (derange 3/2)) at h
    rw [ball_two,choose_one,h3,show (2:Nat)/2=1 by decide,Nat.mul_one] at h
    exact h

theorem journal (p : Order 1024) (dir : Bool) {x y : Index 1024} (ne : x ≠ y) :
    Exact (Candidate (typo p dir x y) 4) 1024 ∧
    Exact (Candidate (truth p) 4) 523777 ∧
    Exact (Candidate (typo p dir x y) 5) 524799 ∧
    Exact (Candidate (truth p) 5) 523777 ∧
    523777 - 1024 = (522753 : Nat) ∧ 524799 - 523777 = (1022 : Nat) := by
  obtain ⟨a,b,c,d⟩ := four_five p dir ne
  exact ⟨c,a,d,b,by decide,by decide⟩

end Referee.Ambiguity
