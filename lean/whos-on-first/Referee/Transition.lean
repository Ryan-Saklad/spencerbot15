import Referee.ConflictingRecords

/-! The exact crossover of the two odd-budget candidates. These
comparisons do not assert global maximality against arbitrary records. -/
namespace Referee.Ambiguity
open Referee.PermutationDesk

theorem choose_pos {r n : Nat} (h : r ≤ n) : 0 < choose n r := by
  induction n generalizing r with
  | zero => rw [show r=0 by omega]; decide
  | succ n ih =>
    cases r with
    | zero => rw [choose_zero]; decide
    | succ r =>
      have := ih (r:=r) (by omega)
      rw [choose]
      omega

theorem adjacent (n r : Nat) :
    (r+1)*choose n (r+1) + r*choose n r = n*choose n r := by
  induction n generalizing r with
  | zero => cases r <;> simp [choose]
  | succ n ih =>
    cases r with
    | zero => simp [choose_one,choose_zero]
    | succ r =>
      have h1 := ih r
      have h2 := ih (r+1)
      rw [choose,choose]
      grind

theorem choose_compare {n r : Nat} (h : r ≤ n) :
    (choose n r < choose n (r+1) ↔ 2*r+1 < n) ∧
    (choose n (r+1) < choose n r ↔ n < 2*r+1) := by
  have he := adjacent n r
  have hx : (2*r+1)*choose n r = (r+1)*choose n r + r*choose n r := by grind
  have hp := choose_pos h
  constructor
  · rw [← Nat.mul_lt_mul_left (show 0 < r + 1 by omega),← Nat.mul_lt_mul_right (b:=2*r+1) hp]
    omega
  · rw [← Nat.mul_lt_mul_left (show 0 < r + 1 by omega),← Nat.mul_lt_mul_right (b:=n) hp]
    omega

theorem derange_positive {n : Nat} (h : 2 ≤ n) : 0 < derange n := by
  let f := fun i : Fin n => if ht : i.val+1 < n then
    (⟨i.val+1,ht⟩ : Fin n) else ⟨0,by omega⟩
  have hin : Function.Injective f := by
    intro i j he
    have hx := congrArg Fin.val he
    unfold f at hx
    split at hx <;> split at hx <;> simp only at hx <;> omega
  let rho : Referee.Order.Ranking n := ⟨f,hin⟩
  have no : noFixed rho := by
    intro i he
    have hx := congrArg Fin.val (show f i = i from he)
    unfold f at hx
    split at hx <;> simp only at hx <;> omega
  obtain ⟨xs,_,hl,hm⟩ := derange_count n
  rw [← hl]
  exact List.length_pos_of_mem ((hm rho).mpr no)

theorem crossover {k r : Nat} (p : Order k) (dir : Bool) {x y : Index k} (ne : x ≠ y)
    (hr : 1 ≤ r) (hk : r+2 ≤ k) :
    let e := 2*(r+1)+1
    (spoiledOdd k r > conflictingOdd k r ↔ e < k) ∧
    (spoiledOdd k r = conflictingOdd k r ↔ e = k) ∧
    (spoiledOdd k r < conflictingOdd k r ↔ k < e) := by
  intro e
  have h := (conflict_list p dir ne r).2
  obtain ⟨a,b⟩ := choose_compare (r:=r) (n:=k-2) (by omega)
  have hp := derange_positive (n:=r+1) (by omega)
  rw [← Nat.mul_lt_mul_right hp] at a b
  unfold e
  omega

theorem illustrated_conflict (p : Order 1024) (dir : Bool) {x y : Index 1024} (ne : x ≠ y) :
    Exact (Candidate (conflict p dir x y) 5) 4090 := by
  have h := (conflict_list p dir ne 1).1
  have form (k : Nat) : conflictingOdd k 1 =
      1+k*(k-1)/2+(k-2) - ((k-2)*(k-2-1)/2) + (k-2) := by
    obtain ⟨_,_,h2,h3⟩ := short_counts
    change ball k 2 + choose (k-2) 1 * (derange 3/2) - choose (k-2) 2 * derange 2 +
      choose (k-2) 1 * derange 2 = _
    rw [ball_two,choose_one,choose_two,h2,h3,show (2:Nat)/2=1 by decide]
    simp
  rw [form] at h
  exact h

end Referee.Ambiguity
