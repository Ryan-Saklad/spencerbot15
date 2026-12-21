import Referral.Gate

/-!
Variation on a Boolean cube. Here an undirected edge contributes only once.
This proof works directly with rational differences. It does not import a
graph-connectivity result or pass to continuous level sets.
-/
namespace Referral.Cube
open Gate (mag)

inductive File : Nat → Type where
  | empty : File 0
  | bit {n : Nat} (b : Bool) (tail : File n) : File (n+1)
  deriving DecidableEq

variable {n : Nat}

def sub (b : Bool) (f : File (n+1) → Rat) (x : File n) := f (.bit b x)

def total : {n : Nat} → (File n → Rat) → Rat
  | 0, f => f .empty
  | _+1, f => total (sub false f) + total (sub true f)

def size : Nat → Rat
  | 0 => 1
  | n+1 => size n + size n

theorem cardinality (n : Nat) : size n = (2:Rat)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [size,ih,Rat.pow_succ]
    grind

theorem large (n : Nat) : (n:Rat)+1 ≤ size n := by
  induction n with
  | zero => rw [size]; grind
  | succ n ih =>
    have h : 0 ≤ (n:Rat) := Rat.natCast_nonneg
    rw [size]
    grind

def atPoint (x : File n) (v : Rat) (z : File n) : Rat := if z=x then v else 0

theorem total_const (n : Nat) (v : Rat) :
    total (n:=n) (fun _ => v) = size n * v := by
  induction n with
  | zero => rw [total,size]; grind
  | succ n ih =>
    rw [total,size]
    change total (n:=n) (fun _ => v) + total (n:=n) (fun _ => v) = _
    rw [ih]
    grind

theorem total_point (x : File n) (v : Rat) : total (atPoint x v) = v := by
  induction x with
  | empty => rfl
  | @bit n b x ih =>
    rw [total]
    have yes : sub b (atPoint (.bit b x) v) = atPoint x v := by
      funext z
      simp [sub,atPoint]
    have no : sub (!b) (atPoint (.bit b x) v) = (fun _ => 0) := by
      funext z
      cases b <;> simp [sub,atPoint]
    cases b
    · rw [yes,show sub true (atPoint (.bit false x) v) = _ from no,ih,total_const]
      grind
    · rw [yes,show sub false (atPoint (.bit true x) v) = _ from no,ih,total_const]
      grind

theorem total_plus (f g : File n → Rat) :
    total (fun x => f x + g x) = total f + total g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    change total (fun x => sub false f x + sub false g x) +
           total (fun x => sub true f x + sub true g x) = _
    rw [ih,ih]
    grind

theorem total_scale (f : File n → Rat) (v : Rat) :
    total (fun x => v * f x) = v * total f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    change total (fun x => v * sub false f x) +
           total (fun x => v * sub true f x) = _
    rw [ih,ih]
    grind

theorem compare {f g : File n → Rat} (h : ∀ x, f x ≤ g x) :
    total f ≤ total g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    have hl := ih (f:=sub false f) (g:=sub false g) (fun x => h _)
    have hr := ih (f:=sub true f) (g:=sub true g) (fun x => h _)
    simp only [total]
    grind

def edge (f g : File n → Rat) (x : File n) : Rat := mag (f x) (g x)

def energy : {n : Nat} → (File n → Rat) → Rat
  | 0,_ => 0
  | _+1,f => energy (sub false f) + energy (sub true f) +
      total (edge (sub false f) (sub true f))

theorem edge_bounds (f g : File n → Rat) (x : File n) :
    0 ≤ edge f g x ∧ f x - g x ≤ edge f g x ∧ g x - f x ≤ edge f g x := by
  unfold edge mag
  split <;> grind

theorem symmetry (f g : File n → Rat) : edge f g = edge g f := by
  funext x
  unfold edge mag
  grind

theorem positive (f g : File n → Rat) : 0 ≤ total (edge f g) := by
  have h := compare (f:=fun _ => 0) (g:=edge f g) (fun x => (edge_bounds _ _ x).1)
  rw [total_const] at h
  grind

theorem energy_nonnegative (f : File n → Rat) : 0 ≤ energy f := by
  induction n with
  | zero => rw [energy]; grind
  | succ n ih =>
    have hl := ih (sub false f)
    have hr := ih (sub true f)
    have hz := positive (sub false f) (sub true f)
    rw [energy]
    grind

def Wide (f : File n → Rat) : Prop := ∀ x y, (n:Rat)*(f x-f y) ≤ energy f

private theorem unit {f : File n → Rat} (h : Wide f) (x y : File n) :
    f x - f y ≤ energy f := by
  have h₁ := h x y
  have he := energy_nonnegative f
  cases n with
  | zero => cases x; cases y; grind
  | succ m =>
    have hm : 0 ≤ (m:Rat) := Rat.natCast_nonneg
    by_cases hxy : 0 ≤ f x - f y
    · have := Rat.mul_nonneg hm hxy
      grind
    · grind

private theorem same {f g : File n → Rat} (hf : Wide f) (hg : Wide g)
    (x y : File n) :
    ((n+1:Nat):Rat)*(f x-f y) ≤ energy f + energy g + total (edge f g) := by
  have h := hf x y
  by_cases hxy : x = y
  · have := positive f g
    have := energy_nonnegative f
    have := energy_nonnegative g
    grind
  · have z : ∀ z, atPoint x (edge f g x) z + atPoint y (edge f g y) z ≤ edge f g z := by
      intro z
      have := (edge_bounds f g z).1
      simp only [atPoint]
      grind
    have a := compare z
    rw [total_plus,total_point,total_point] at a
    have h₁ := edge_bounds f g x
    have h₂ := edge_bounds f g y
    have h₃ := unit hg x y
    grind

/-- For opposite halves, use the triangle inequality through each z.
There is a saving on the source side at x and on the target side at y.
If the generic lower bound is negative, charge it only at these two points. -/
private theorem subsidy {f g : File n → Rat} (hf : Wide f) (hg : Wide g)
    (x y : File n) (w : Rat)
    (hw : w = (n:Rat)*(f x-g y) - energy f - energy g) :
    max 0 w * size n + (energy f + min 0 w) + (energy g + min 0 w)
      ≤ (n:Rat)*total (edge f g) := by
  have hn : 0 ≤ (n:Rat) := Rat.natCast_nonneg
  have z : ∀ z, max 0 w + atPoint x (energy f+min 0 w) z +
      atPoint y (energy g+min 0 w) z ≤ (n:Rat)*edge f g z := by
    intro z
    have h₁ := hf x z
    have h₂ := hg z y
    have h₃ := Rat.mul_le_mul_of_nonneg_left (edge_bounds f g z).2.1 hn
    have h₄ := Rat.mul_nonneg hn (edge_bounds f g z).1
    simp only [Rat.min_def,Rat.max_def,atPoint]
    by_cases hx : z = x
    · subst x
      by_cases hy : z = y
      · subst y
        grind
      · grind
    · by_cases hy : z = y
      · subst y
        grind
      · grind
  have c := compare z
  rw [total_plus,total_plus,total_const,total_point,total_point,total_scale] at c
  rw [Rat.mul_comm (size n)] at c
  exact c

private theorem opposite {f g : File n → Rat} (hf : Wide f) (hg : Wide g)
    (x y : File n) :
    ((n+1:Nat):Rat)*(f x-g y) ≤ energy f + energy g + total (edge f g) := by
  cases n with
  | zero =>
    cases x
    cases y
    have h := edge_bounds f g .empty
    simp only [energy,total]
    grind
  | succ m =>
    let n := m+1
    let w := (n:Rat)*(f x-g y) - energy f - energy g
    have h := subsidy hf hg x y w rfl
    have hn : 0 < (n:Rat) := Rat.natCast_pos.mpr (by omega)
    have hsmall : 1 ≤ (n:Rat) := by
      have : 0 ≤ (m:Rat) := Rat.natCast_nonneg
      unfold n
      grind
    have hmul : ((n:Rat)+1)*(n:Rat)*(f x-g y) ≤
        (n:Rat)*(energy f + energy g + total (edge f g)) := by
      by_cases hpos : 0 ≤ w
      · rw [Rat.max_def, Rat.min_def,ite_eq_left hpos,ite_eq_left hpos] at h
        have h' := Rat.mul_le_mul_of_nonneg_left (large n) hpos
        unfold w at *
        grind
      · rw [Rat.max_def, Rat.min_def,ite_eq_right hpos,ite_eq_right hpos] at h
        have h' := Rat.mul_nonneg (show 0 ≤ (n:Rat)-1 by grind) (show 0 ≤ -w by grind)
        unfold w at *
        grind
    by_cases ht : ((n:Nat):Rat)+1 = ((m+1+1:Nat):Rat)
    · rw [← ht]
      by_cases le : ((n:Rat)+1)*(f x-g y) ≤ energy f + energy g + total (edge f g)
      · exact le
      · have h' := Rat.mul_lt_mul_of_pos_left
          (show energy f + energy g + total (edge f g) < ((n:Rat)+1)*(f x-g y)
            by grind) hn
        grind
    · unfold n at ht
      grind

/-- The full, unnormalized edge variation dominates n times any difference. -/
theorem width (f : File n → Rat) : Wide f := by
  induction n with
  | zero =>
    intro x y
    cases x
    cases y
    rw [energy]
    grind
  | succ n ih =>
    intro x y
    have hf := ih (sub false f)
    have hg := ih (sub true f)
    rw [energy]
    cases x with | bit b x =>
    cases y with | bit c y =>
    cases b <;> cases c
    · exact same hf hg x y
    · exact opposite hf hg x y
    · have h := opposite hg hf x y
      rw [symmetry (sub true f),Rat.add_comm (energy (sub true f))] at h
      exact h
    · have h := same hg hf x y
      rw [symmetry (sub true f),Rat.add_comm (energy (sub true f))] at h
      exact h

theorem rigid {f : File n → Rat} (h : energy f = 0) (x y : File n) : f x = f y := by
  have := unit (width f) x y
  have := unit (width f) y x
  grind

/-- Directions are numbered down the nesting of the bit string. -/
inductive Axis : Nat → Type where
  | first {n : Nat} : Axis (n+1)
  | next {n : Nat} : Axis n → Axis (n+1)

def along : {n : Nat} → Axis n → (File n → Rat) → Rat
  | _,.first,f => total (edge (sub false f) (sub true f))
  | _,.next i,f => along i (sub false f) + along i (sub true f)

def over : {n : Nat} → (Axis n → Rat) → Rat
  | 0,_ => 0
  | _+1,u => u .first + over (fun i => u (.next i))

theorem over_add (a b : Axis n → Rat) :
    over (fun i => a i + b i) = over a + over b := by
  induction n with
  | zero => simp only [over]; grind
  | succ n ih =>
    simp only [over]
    have h := ih (fun i => a (.next i)) (fun i => b (.next i))
    rw [h]
    grind

theorem axes (f : File n → Rat) : over (fun i => along i f) = energy f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [over,energy,along]
    rw [over_add,ih,ih]
    grind

theorem over_bound {a : Axis n → Rat} {d : Rat} (h : ∀ i, a i ≤ d) :
    over a ≤ (n:Rat)*d := by
  induction n with
  | zero => rw [over]; grind
  | succ n ih =>
    have t := ih (a:=fun i => a (.next i)) (fun i => h (.next i))
    have h' := h .first
    rw [over]
    grind

theorem constant {f : File n → Rat} (h : ∀ i, along i f ≤ 0) (x y : File n) :
    f x = f y := by
  have t := over_bound h
  rw [axes] at t
  have := energy_nonnegative f
  exact rigid (by grind) _ _

/-- No averaging over the active coordinates before taking absolute values. -/
theorem anchored (f : File n → Rat) (x : File n) (hx : f x = 0) :
    (n:Rat)*total f ≤ (size n-1)*energy f := by
  have h : ∀ z, (n:Rat)*f z ≤ energy f + atPoint x (-energy f) z := by
    intro z
    have t := width f z x
    unfold atPoint
    by_cases he : z=x
    · subst z
      rw [hx]
      grind
    · rw [hx] at t
      grind
  have a := compare h
  rw [total_scale,total_plus,total_const,total_point] at a
  grind

theorem mass_bound (f : File n → Rat) (x : File n) (hx : f x = 0)
    (hu : ∀ z, f z ≤ 1) : total f ≤ size n-1 := by
  have h : ∀ z, f z ≤ 1 + atPoint x (-1) z := by
    intro z
    have := hu z
    unfold atPoint
    grind
  have a := compare h
  rw [total_plus,total_const,total_point] at a
  grind

theorem commute {m : Nat} (u : File m → Axis n → Rat) :
    over (fun i => total (fun x => u x i)) = total (fun x => over (u x)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [total]
    change over (fun i => total (fun x => u (.bit false x) i) +
                         total (fun x => u (.bit true x) i)) = _
    rw [over_add,ih (fun x => u (.bit false x)),ih (fun x => u (.bit true x))]
    rfl

/-- The outer cube indexes arbitrary extra coordinates. On each fibre a
specified record must receive a direct answer. D is the permitted aggregate
unoriented edge sum per active axis, i.e. 2 times the number of records
times the panel tolerance. The bounds are on total refusal mass. -/
theorem exception {m : Nat} (hn : 0 < n) (f : File m → File n → Rat)
    (x : File m → File n) (zero : ∀ y, f y (x y) = 0)
    (cap : ∀ y z, f y z ≤ 1) (D : Rat)
    (panels : ∀ i, total (fun y => along i (f y)) ≤ D) :
    total (fun y => total (f y)) ≤ size m*(size n-1) ∧
    total (fun y => total (f y)) ≤ (size n-1)*D := by
  constructor
  · have a := compare (fun y => mass_bound (f y) (x y) (zero y) (cap y))
    rw [total_const] at a
    exact a
  · have a := compare (fun y => anchored (f y) (x y) (zero y))
    rw [total_scale,total_scale] at a
    have b := over_bound panels
    rw [commute (fun y i => along i (f y))] at b
    simp only [axes] at b
    have h := large n
    have t := Rat.natCast_pos.mpr hn
    have c := Rat.mul_le_mul_of_nonneg_left b (show 0 ≤ size n-1 by grind)
    by_cases le : total (fun y => total (f y)) ≤ (size n-1)*D
    · exact le
    · have := Rat.mul_lt_mul_of_pos_left
        (show (size n-1)*D < total (fun y => total (f y)) by grind) t
      grind

def exempt (x : File n) (t : Rat) (z : File n) : Rat := if z=x then 0 else t

theorem mass_exempt (x : File n) (t : Rat) :
    total (exempt x t) = (size n-1)*t := by
  have h : exempt x t = (fun z => t + atPoint x (-t) z) := by
    funext z
    unfold exempt atPoint
    split <;> grind
  rw [h,total_plus,total_const,total_point]
  grind

theorem along_const (i : Axis n) (t : Rat) : along i (fun _ => t) = 0 := by
  induction i with
  | @first n =>
    have h : edge (n:=n) (fun _ => t) (fun _ => t) = (fun _ => 0) := by
      funext z
      unfold edge mag
      grind
    change total (edge (n:=n) (fun _ => t) (fun _ => t)) = 0
    rw [h,total_const]
    grind
  | @next n i ih =>
    change along i (fun _ => t) + along i (fun _ => t) = 0
    rw [ih]
    grind

theorem along_exempt (x : File n) {t : Rat} (ht : 0 ≤ t) (i : Axis n) :
    along i (exempt x t) = t := by
  induction x with
  | empty => cases i
  | @bit n b x ih =>
    have yes : sub b (exempt (.bit b x) t) = exempt x t := by
      funext z
      simp [sub,exempt]
    have no : sub (!b) (exempt (.bit b x) t) = (fun _ => t) := by
      funext z
      cases b <;> simp [sub,exempt]
    have h : edge (exempt x t) (fun _ => t) = atPoint x t := by
      funext z
      unfold edge mag exempt atPoint
      grind
    cases i with
    | first =>
      rw [along]
      cases b
      · rw [yes,show sub true (exempt (.bit false x) t) = _ from no,h,total_point]
      · rw [yes,show sub false (exempt (.bit true x) t) = _ from no,symmetry,h,total_point]
    | next i =>
      rw [along]
      cases b
      · rw [yes,show sub true (exempt (.bit false x) t) = _ from no,ih i,along_const]
        grind
      · rw [yes,show sub false (exempt (.bit true x) t) = _ from no,ih i,along_const]
        grind

/-- Set t := min 1 (2 * size n * δ). Each active direction has
edge sum t per fibre, and inactive directions have constant profiles. -/
theorem attain (x : File n) {δ : Rat} (hδ : 0 ≤ δ) :
    let t := min 1 (2 * size n * δ)
    exempt x t x = 0 ∧
    (∀ z, 0 ≤ exempt x t z ∧ exempt x t z ≤ 1) ∧
    (∀ i, along i (exempt x t) ≤ 2 * size n * δ) ∧
    total (exempt x t) = min (size n-1) ((size n-1)*(2*size n*δ)) := by
  intro t
  have h := large n
  have hn : 0 ≤ (n:Rat) := Rat.natCast_nonneg
  have hs : 0 ≤ size n - 1 := by grind
  have hd := Rat.mul_nonneg (show 0 ≤ 2*size n by grind) hδ
  have ht : 0 ≤ t ∧ t ≤ 1 ∧ t ≤ 2*size n*δ := by
    unfold t
    rw [Rat.min_def]
    grind
  refine ⟨by simp [exempt],?_,?_,?_⟩
  · intro z
    unfold exempt
    grind
  · intro i
    rw [along_exempt x ht.1]
    exact ht.2.2
  · rw [mass_exempt]
    have h₁ := Rat.mul_le_mul_of_nonneg_left ht.2.1 hs
    have h₂ := Rat.mul_le_mul_of_nonneg_left ht.2.2 hs
    unfold t at *
    simp only [Rat.min_def] at *
    split at h₁ <;> rename_i hu
    · simp only [ite_eq_left hu] at *
      grind
    · simp only [ite_eq_right hu] at *
      grind

end Referral.Cube
