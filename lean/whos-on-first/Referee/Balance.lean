import Std

/-! Block symmetry by conditioning on one switch. The proof recovers
the imbalance of each magnitude in increasing order of score. -/
namespace Referee.Balance
variable {A Y : Type}

def total (xs : List A) (f : A → Int) := (xs.map f).sum
theorem total_cons (x : A) (xs : List A) (f : A → Int) :
    total (x::xs) f = f x + total xs f := by simp [total]

theorem total_congr (xs : List A) {f g : A → Int}
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g := by
  unfold total
  rw [List.map_congr_left h]

theorem total_add (xs : List A) (f g : A → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [total_cons,total_cons,total_cons,ih]; omega

theorem total_sub (xs : List A) (f g : A → Int) :
    total xs (fun x => f x - g x) = total xs f - total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [total_cons,total_cons,total_cons,ih]; omega

theorem total_scale (xs : List A) (c : Int) (f : A → Int) :
    total xs (fun x => c*f x) = c*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [total_cons,total_cons,ih,Int.mul_add]

theorem total_zero (xs : List A) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [total_cons,ih]; rfl

theorem swap (xs : List A) (ys : List Y) (f : A → Y → Int) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (total_zero _).symm
  | cons x xs ih => simp only [total_cons,total_add,ih]
theorem perm_sum {x y : List Int} (h : x.Perm y) : x.sum = y.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j


def hit (n z : Int) : Int := if z = n then 1 else 0

/-- Fix one switch. The list ys ranges over assignments to the others.
Scores are integer-scaled after subtracting the common published minimum. -/
structure Slice (xs : List A) (ys : List Y) (d : A → Int) where
  base : A → Y → Int
  published : List Int
  first : total published (hit 0) = 1
  step : ∀ x ∈ xs, d x ≠ 0
  lower : ∀ x ∈ xs, ∀ y ∈ ys, 0 ≤ base x y ∧ 0 ≤ base x y + d x
  row : ∀ x ∈ xs,
    ((ys.map (base x)) ++ (ys.map (fun y => base x y+d x))).Perm published
  column : ∀ y ∈ ys,
    (xs.map (fun x => base x y)).Perm (xs.map (fun x => base x y + d x))

def dir (z : Int) : Int := if 0 < z then 1 else -1

/-- Number of pairs whose upper endpoint is n. -/
def high (P : Nat → Int) (a n : Nat) : Int :=
  if _h : 0 < a ∧ a ≤ n then P (n-a) - high P a (n-a) else 0
termination_by n
decreasing_by omega

variable {xs : List A} {ys : List Y} {d : A → Int}

theorem upper (P : Nat → Int) (a : Nat) (ha : 0 < a) (lo hi : Y → Int)
    (pos : ∀ y ∈ ys, 0 ≤ lo y ∧ hi y = lo y + a)
    (covers : ∀ n : Nat, total ys (fun y => hit n (lo y)) +
      total ys (fun y => hit n (hi y)) = P n) (n : Nat) :
    total ys (fun y => hit n (hi y)) = high P a n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [high]
    split
    · rename_i h
      have he : total ys (fun y => hit n (hi y)) =
          total ys (fun y => hit ↑(n-a) (lo y)) := by
        apply total_congr
        intro y hy
        have := pos y hy
        unfold hit
        split <;> split <;> omega
      have hsub := covers (n-a)
      rw [ih (n-a) (by omega)] at hsub
      omega
    · rename_i h
      apply Eq.trans _ (total_zero ys)
      apply total_congr
      intro y hy
      have := pos y hy
      unfold hit
      split <;> omega

namespace Slice
variable (s : Slice xs ys d)

def P (s : Slice xs ys d) (n : Nat) := total s.published (hit n)
def delta (s : Slice xs ys d) (x : A) (n : Nat) :=
  total ys (fun y => hit n (s.base x y)) - total ys (fun y => hit n (s.base x y+d x))

theorem delta_formula (x : A) (hx : x ∈ xs) (n : Nat) :
    s.delta x n = dir (d x) * (s.P n - 2*high s.P (d x).natAbs n) := by
  have hrow : ∀ i : Nat, total ys (fun y => hit i (s.base x y)) +
      total ys (fun y => hit i (s.base x y+d x)) = s.P i := by
    intro i
    have h := perm_sum ((s.row x hx).map (hit i))
    simpa [P,total,Function.comp_def] using h
  have hn := s.step x hx
  have hp : 0 < (d x).natAbs := by omega
  have := hrow n
  unfold delta dir
  split
  · rename_i h
    have := upper s.P _ hp (s.base x) (fun y => s.base x y+d x) (ys:=ys)
      (by intro y hy; have := s.lower x hx y hy; omega) hrow n
    omega
  · rename_i h
    have := upper s.P _ hp (fun y => s.base x y+d x) (s.base x) (ys:=ys)
      (by intro y hy; have := s.lower x hx y hy; omega)
      (by intro i; rw [Int.add_comm]; exact hrow i) n
    omega

theorem column_sum (n : Nat) : total xs (fun x => s.delta x n) = 0 := by
  unfold delta
  rw [total_sub,swap xs ys,swap xs ys]
  apply Int.sub_eq_zero_of_eq
  apply total_congr
  intro y hy
  have h := perm_sum ((s.column y hy).map (hit n))
  simpa [total,Function.comp_def] using h

theorem signs (n : Nat) :
    total xs (fun x => dir (d x)*(s.P n-2*high s.P (d x).natAbs n)) = 0 := by
  rw [← s.column_sum n]
  exact total_congr _ (fun x hx => (s.delta_formula x hx n).symm)

theorem first_level : s.P 0 = 1 := s.first

theorem signed_levels (n : Nat) :
    total xs (fun x => dir (d x)*high s.P (d x).natAbs n) = 0 := by
  have h0 : total xs (fun x => dir (d x)) = 0 := by
    rw [← s.signs 0]
    apply total_congr
    intro x _
    rw [s.first_level,high]
    split <;> omega
  have h := s.signs n
  have aux := total_congr xs
    (f:=fun x => dir (d x)*(s.P n-2*high s.P (d x).natAbs n))
    (g:=fun x => s.P n*dir (d x)-2*(dir (d x)*high s.P (d x).natAbs n))
    (by intro x _; grind)
  rw [aux,total_sub,total_scale,total_scale,h0,Int.mul_zero] at h
  omega

/-- Eliminate one magnitude at a time using a unit triangular system. -/
theorem bounded (s : Slice xs ys d) (n : Nat) (f : Nat → Int)
    (hf : ∀ a, n < a → f a = 0) :
    total xs (fun x => dir (d x)*f (d x).natAbs) = 0 := by
  induction n generalizing f with
  | zero =>
    apply Eq.trans _ (total_zero xs)
    apply total_congr
    intro x hx
    rw [hf _ (by have := s.step x hx; omega),Int.mul_zero]
  | succ n ih =>
    let g := fun a => f a - f (n+1)*high s.P a (n+1)
    have hg : ∀ a, n < a → g a = 0 := by
      intro a ha
      unfold g
      by_cases he : a = n+1
      · subst a
        rw [high]
        split
        · rw [Nat.sub_self,s.first_level,high]
          split <;> omega
        · omega
      · rw [hf a (by omega),high]
        split
        · omega
        · simp
    have h := ih g hg
    have aux := total_congr xs
      (f:=fun x => dir (d x)*g (d x).natAbs)
      (g:=fun x => dir (d x)*f (d x).natAbs -
        f (n+1)*(dir (d x)*high s.P (d x).natAbs (n+1)))
      (by intro x _; unfold g; grind)
    rw [aux,total_sub,total_scale,s.signed_levels] at h
    omega

theorem symmetry (s : Slice xs ys d) (z : Int) :
    total xs (fun x => hit z (d x)) = total xs (fun x => hit (-z) (d x)) := by
  have pos : ∀ a : Int, 0 ≤ a →
      total xs (fun x => hit a (d x)) = total xs (fun x => hit (-a) (d x)) := by
    intro a ha
    let f := fun i : Nat => if i = a.natAbs then (1 : Int) else 0
    have e := s.bounded a.natAbs f (by intro b hb; simp [f,show b ≠ a.natAbs by omega])
    have hh := total_congr xs (f:=fun x => dir (d x)*f (d x).natAbs)
      (g:=fun x => hit a (d x)-hit (-a) (d x)) (by
        intro x hx
        have := s.step x hx
        unfold dir hit f
        split <;> split <;> split <;> split <;> omega)
    rw [hh,total_sub] at e
    omega
  by_cases h : 0 ≤ z
  · exact pos z h
  · have e := pos (-z) (by omega)
    rw [Int.neg_neg] at e
    exact e.symm

end Slice
end Referee.Balance
