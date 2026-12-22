import Referee.Typo
import Referee.Staircase

/-! A conflicting record contains two individually consistent directions
that differ by transposing x and y. Compare it with the record that only
changes the answer at x. Use the original order as the common reference. -/
namespace Referee.Ambiguity
open Referee.PermutationDesk Referee.Questions Referee.Staircase
variable {k : Nat}

def conflict (p : Order k) (dir : Bool) (x y : Index k) : Replies k :=
  fun q => if q=(dir,y) then truth p (dir,x) else typo p dir x y q

theorem conflict_issues (p : Order k) (dir : Bool) (x y : Index k) (i : Index k) :
    conflict p dir x y (dir,i) = truth p (dir,swap x y i) ∧
    conflict p dir x y (!dir,i) = truth p (!dir,i) := by
  unfold conflict typo swap
  cases dir <;> simp <;> grind

theorem conflict_score (p s : Order k) (dir : Bool) {x y : Index k} (ne : x ≠ y) :
    errors (conflict p dir x y) (relative p dir s) + miss (s.name y) y =
      errors (typo p dir x y) (relative p dir s) + miss (s.name y) x := by
  have e := one_change (relative p dir s) (conflict p dir x y) (typo p dir x y) (dir,y)
    (fun q h => ite_eq_right h)
  have h1 : typo p dir x y (dir,y) = truth p (dir,y) := by simp [typo,Ne.symm ne]
  have h2 : conflict p dir x y (dir,y) = truth p (dir,x) := by simp [conflict]
  rw [read_relative,h1,h2] at e
  simpa only [miss,reply_injective] using e

theorem odd_loss (p s : Order k) (dir : Bool) {x y : Index k} (ne : x ≠ y) (r : Nat) :
    (Candidate (typo p dir x y) (2*r+1) (relative p dir s) ∧
      ¬Candidate (conflict p dir x y) (2*r+1) (relative p dir s)) ↔
    moves s = r ∧ s.name x = x ∧ s.name y = y := by
  have h1 := typo_score p s dir ne
  have h2 := conflict_score p s dir ne
  have inj : s.name x ≠ s.name y := fun he => ne (s.injective he)
  unfold Candidate
  unfold miss at h1 h2
  grind

theorem odd_gain (p s : Order k) (dir : Bool) {x y : Index k} (ne : x ≠ y) (r : Nat) :
    (Candidate (conflict p dir x y) (2*r+1) (relative p dir s) ∧
      ¬Candidate (typo p dir x y) (2*r+1) (relative p dir s)) ↔
    moves s = r+1 ∧ s.name y = x ∧ s.name x ≠ y := by
  have h1 := typo_score p s dir ne
  have h2 := conflict_score p s dir ne
  have inj : s.name x ≠ s.name y := fun he => ne (s.injective he)
  unfold Candidate
  unfold miss at h1 h2
  grind

theorem loss_count {x y : Index k} (ne : x ≠ y) (r : Nat) :
    Exact (fun s : Order k => moves s = r ∧ s.name x = x ∧ s.name y = y)
      (choose (k-2) r * derange r) := by
  let U := (List.finRange k).erase x
  let B := U.erase y
  have hy : y ∈ U := (List.mem_erase_of_ne (Ne.symm ne)).mpr (List.mem_finRange _)
  have hu : U.Nodup := (List.nodup_finRange _).erase x
  have h := count_shapes (fun _ => True) derange [] B (hu.erase _)
    (fun _ hd _ => (carries_count hd).congr (by simp)) r
  have bl : B.length = k-2 := by
    unfold B
    rw [List.length_erase_of_mem hy]
    unfold U
    rw [List.length_erase_of_mem (List.mem_finRange _),List.length_finRange]
    omega
  rw [bl,List.length_nil,Nat.zero_add] at h
  apply h.congr
  intro s
  have hx : x ∉ B := fun h => (List.nodup_finRange k).not_mem_erase (List.erase_subset h)
  have hy' : y ∉ B := hu.not_mem_erase
  simp only [Shape,List.not_mem_nil,false_implies,implies_true,true_and,false_or,
    List.length_nil,Nat.zero_add,and_true]
  constructor
  · rintro ⟨hm,he⟩
    exact ⟨he,Classical.byContradiction (fun hn => hx (hm x hn)),
      Classical.byContradiction (fun hn => hy' (hm y hn))⟩
  · rintro ⟨he,hx,hy⟩
    refine ⟨?_,he⟩
    intro i hi
    have nx : i ≠ x := by intro h; subst i; exact hi hx
    have ny : i ≠ y := by intro h; subst i; exact hi hy
    exact (List.mem_erase_of_ne ny).mpr ((List.mem_erase_of_ne nx).mpr (List.mem_finRange _))

theorem contracted_count {x y : Index k} (ne : x ≠ y) (r : Nat) :
    Exact (fun s : Order k => moves s = r+1 ∧ s.name x = x ∧ Moved s y)
      (choose (k-2) r * derange (r+1)) := by
  let U := (List.finRange k).erase x
  let B := U.erase y
  have hy : y ∈ U := (List.mem_erase_of_ne (Ne.symm ne)).mpr (List.mem_finRange _)
  have hu : U.Nodup := (List.nodup_finRange _).erase x
  have hd : ([y]++B).Nodup := List.nodup_cons.mpr ⟨hu.not_mem_erase,hu.erase _⟩
  have h := count_shapes (fun _ => True) derange [y] B hd
    (fun _ hs _ => (carries_count hs).congr (by simp)) r
  have bl : B.length = k-2 := by
    unfold B
    rw [List.length_erase_of_mem hy]
    unfold U
    rw [List.length_erase_of_mem (List.mem_finRange _),List.length_finRange]
    omega
  rw [bl,show [y].length+r=r+1 by simp [Nat.add_comm]] at h
  apply h.congr
  intro s
  have hx : x ∉ B := fun h => (List.nodup_finRange k).not_mem_erase (List.erase_subset h)
  constructor
  · rintro ⟨⟨hy',hm,he⟩,_⟩
    refine ⟨by simp [Nat.add_comm] at he; exact he,?_,hy' _ List.mem_cons_self⟩
    apply Classical.byContradiction
    intro hn
    exact hx ((hm x hn).resolve_left (by simp [ne]))
  · rintro ⟨he,hfix,hmo⟩
    refine ⟨⟨by simpa using hmo,?_,by simpa [Nat.add_comm] using he⟩,trivial⟩
    intro i hi
    by_cases ny : i=y
    · exact Or.inl (by simp [ny])
    have nx : i ≠ x := by intro h; subst i; exact hi hfix
    exact Or.inr ((List.mem_erase_of_ne ny).mpr ((List.mem_erase_of_ne nx).mpr (List.mem_finRange _)))

/-- Swapping the two inputs of a permutation that fixes x but moves y
inserts x into the cycle just after y, and increases its support by one. -/
theorem insert_point (s : Order k) {x y : Index k} (ne : x ≠ y)
    (hx : s.name x = x) (hy : Moved s y) :
    moves (exchange s x y) = moves s + 1 := by
  let u := exchange s x y
  have h1 : u.name x = s.name y := by simp [u,exchange,swap]
  have h2 : u.name y = x := by simp [u,exchange,swap,Ne.symm ne,hx]
  have hm : Moved u x := by
    unfold Moved
    rw [h1]
    exact fun h => ne (s.injective (hx.trans h.symm))
  have he : ∀ i, Moved u i ↔ i=x ∨ Moved s i := by
    intro i
    by_cases a : i=x
    · subst i; simp [hm]
    by_cases b : i=y
    · subst i; simp [Moved,h2,ne,show s.name y ≠ y from hy]
    · simp [Moved,u,exchange,swap,a,b]
  have one : Exact (fun i => i=x) 1 := ⟨[x],by simp,rfl,fun _ => List.mem_singleton⟩
  have count := one.add (moved_count s) (by intro i hi hi'; subst i; exact hi' hx)
  rw [Nat.add_comm]
  exact (moved_count u).unique (count.congr (fun i => (he i).symm))

theorem unexchange (s : Order k) (x y : Index k) : exchange (exchange s x y) x y = s := by
  apply order_eq
  intro i
  simp [exchange,undo]

theorem gain_count {x y : Index k} (ne : x ≠ y) (r : Nat) :
    Exact (fun s : Order k => moves s = r+2 ∧ s.name y = x ∧ s.name x ≠ y)
      (choose (k-2) r * derange (r+1)) := by
  apply (contracted_count ne r).image (fun s => exchange s x y)
  · intro s t h
    have := congrArg (fun v => exchange v x y) h
    simpa only [unexchange] using this
  · rintro s ⟨he,hx,hy⟩
    rw [insert_point s ne hx hy,he]
    exact ⟨rfl,by simp [exchange,swap,hx,Ne.symm ne],by simpa [Moved,exchange,swap] using hy⟩
  · rintro s ⟨he,hx,hy⟩
    have h1 : (exchange s x y).name x = x := by simp [exchange,swap,hx]
    have h2 : Moved (exchange s x y) y := by simp [Moved,exchange,swap,Ne.symm ne,hy]
    have hm := insert_point _ ne h1 h2
    rw [unexchange] at hm
    exact ⟨_,⟨by omega,h1,h2⟩,unexchange _ _ _⟩

theorem odd_comparison (p : Order k) (dir : Bool) {x y : Index k} (ne : x ≠ y) (r : Nat) :
    let e := 2*(r+1)+1
    let first := Candidate (typo p dir x y) e
    let second := Candidate (conflict p dir x y) e
    Exact (fun q => first q ∧ ¬second q) (choose (k-2) (r+1) * derange (r+1)) ∧
    Exact (fun q => second q ∧ ¬first q) (choose (k-2) r * derange (r+1)) := by
  constructor
  · apply transfer p dir
    exact (loss_count ne (r+1)).congr (fun s => (odd_loss p s dir ne (r+1)).symm)
  · apply transfer p dir
    exact (gain_count ne r).congr (fun s => (odd_gain p s dir ne (r+1)).symm)

def spoiledOdd (k r : Nat) :=
  ball k (r+1) + choose (k-2) r * (derange (r+2)/(r+1))

def conflictingOdd (k r : Nat) :=
  spoiledOdd k r - choose (k-2) (r+1) * derange (r+1) + choose (k-2) r * derange (r+1)

theorem conflict_list (p : Order k) (dir : Bool) {x y : Index k} (ne : x ≠ y) (r : Nat) :
    Exact (Candidate (conflict p dir x y) (2*(r+1)+1)) (conflictingOdd k r) ∧
    conflictingOdd k r + choose (k-2) (r+1) * derange (r+1) =
      spoiledOdd k r + choose (k-2) r * derange (r+1) := by
  let e := 2*(r+1)+1
  let P := Candidate (typo p dir x y) e
  let Q := Candidate (conflict p dir x y) e
  have hc : Exact P (spoiledOdd k r) := odd_list p dir ne r
  obtain ⟨hl,hg⟩ := odd_comparison p dir ne r
  obtain ⟨n,hn⟩ := hc.restrict Q
  have eq : spoiledOdd k r = n + choose (k-2) (r+1) * derange (r+1) := by
    apply hc.unique
    exact (hn.add hl (by intro q h g; exact g.2 h.2)).congr
      (fun q => by change (P q ∧ Q q ∨ P q ∧ ¬Q q) ↔ P q; grind)
  unfold conflictingOdd
  rw [eq,Nat.add_sub_cancel]
  exact ⟨(hn.add hg (by intro q h g; exact g.2 h.1)).congr
    (fun q => by change (P q ∧ Q q ∨ Q q ∧ ¬P q) ↔ Q q; grind),by omega⟩

end Referee.Ambiguity
