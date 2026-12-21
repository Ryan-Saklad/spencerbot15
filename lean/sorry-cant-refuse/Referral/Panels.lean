import Referral.Cube

/-!
The damaged-file audit. Work with the two conditional laws multiplied by γ.
A file records the set of ordinary failures. The all-false file is the
all-pass case. No exchangeability, product law or uniform marginals assumed.
-/
namespace Referral.Panels
open Cube Gate

variable {n : Nat}

def emptyFile : (n : Nat) → File n
  | 0 => .empty
  | k+1 => .bit false (emptyFile k)

def odd : {n : Nat} → File n → Bool
  | _,.empty => false
  | _,.bit b x => xor b (odd x)

theorem even_root (n : Nat) : odd (emptyFile n) = false := by
  induction n <;> simp_all [emptyFile,odd]

def twist (f : File n → Rat) (x : File n) := if odd x then -f x else f x

def difference (f g : File n → Rat) (x : File n) := f x - g x

def valid (f : File n → Rat) (γ : Rat) := (∀ x, 0 ≤ f x) ∧ total f = γ

/-- Absolute sum of the four-cell (or larger) marginal after deleting i.
The second protected value cancels the factor one half in TV. -/
def omitTV : {n : Nat} → Axis n → (File n → Rat) → Rat
  | _,.first,f => total fun z => mag (sub false f z + sub true f z) 0
  | _,.next i,f => omitTV i (sub false f) + omitTV i (sub true f)

theorem mag_flip (a b : Rat) : mag (-a) (-b) = mag a b := by
  unfold mag
  grind

theorem along_neg (i : Axis n) (f : File n → Rat) :
    along i (fun x => -f x) = along i f := by
  induction i with
  | first =>
    rw [along,along]
    congr 1
    funext x
    simp only [edge,sub,mag_flip]
  | next i ih =>
    rw [along,along]
    have a := ih (sub false f)
    have b := ih (sub true f)
    change along i (fun z => -sub false f z) + along i (fun z => -sub true f z) = _
    rw [a,b]

theorem as_edge (i : Axis n) (f : File n → Rat) :
    omitTV i f = along i (twist f) := by
  induction i with
  | first =>
    rw [omitTV,along]
    congr 1
    funext x
    cases h : odd x <;> simp [edge,sub,twist,odd,h] <;> unfold mag <;> grind
  | next i ih =>
    rw [omitTV,along,ih,ih]
    have a : sub false (twist f) = twist (sub false f) := by
      funext x
      simp [twist,sub,odd]
    have b : sub true (twist f) = fun z => -twist (sub true f) z := by
      funext x
      cases h : odd x <;> simp [twist,sub,odd,h]
    rw [a,b,along_neg]

/-- Sharp pointwise control from an average of the directed budgets. -/
theorem spread (f : File n → Rat) (x y : File n) :
    (n:Rat) * (twist f x - twist f y) ≤ over (fun i => omitTV i f) := by
  simp only [as_edge,axes]
  exact width _ x y

theorem root_floor (hn : 0 < n) (f : File n → Rat) {δ : Rat}
    (ha : over (fun i => omitTV i f) ≤ (n:Rat)*δ) (x : File n) :
    f (emptyFile n)-δ ≤ twist f x := by
  have h := Rat.le_trans (spread f (emptyFile n) x) ha
  rw [twist,even_root] at h
  simp only [Bool.false_eq_true,↓reduceIte] at h
  apply Classical.byContradiction
  intro no
  have hn' : 0 < (n:Rat) := Rat.natCast_pos.mpr hn
  have := Rat.mul_lt_mul_of_pos_left
    (show δ < f (emptyFile n) - twist f x by grind) hn'
  grind [twist]

/-- Stable parity recovery, in mass per cell. -/
theorem recovery (hn : 0 < n) (f g : File n → Rat) {δ t : Rat}
    (ha : over (fun i => omitTV i (difference f g)) ≤ (n:Rat)*δ)
    (gain : t ≤ f (emptyFile n)-g (emptyFile n)) (x : File n) :
    (odd x = false → t-δ + g x ≤ f x) ∧ (odd x = true → t-δ + f x ≤ g x) := by
  have := root_floor hn (difference f g) ha x
  unfold twist difference at *
  cases h : odd x <;> grind

theorem total_eq {f g : File n → Rat} (h : ∀ x, f x ≤ g x)
    (e : total f = total g) (x : File n) : f x = g x := by
  have h' : ∀ y, f y + atPoint x (g x-f x) y ≤ g y := by
    intro y
    have := h y
    simp only [atPoint]
    grind
  have := compare h'
  rw [total_plus,total_point,e] at this
  have := h x
  grind

theorem sharp_upper (hn : 0 < n) (f g : File n → Rat) {γ : Rat}
    (hf : valid f γ) (hg : valid g γ)
    (exactAudit : ∀ i, omitTV i (difference f g) ≤ 0) :
    size n * (f (emptyFile n)-g (emptyFile n)) ≤ 2*γ := by
  let t := f (emptyFile n)-g (emptyFile n)
  have h : ∀ x, t ≤ f x + g x := by
    intro x
    have a := recovery hn f g (over_bound exactAudit) (t:=t) (by exact Rat.le_refl) x
    have := hf.1 x
    have := hg.1 x
    cases h : odd x <;> grind
  have := compare h
  rw [total_const,total_plus,hf.2,hg.2] at this
  unfold t at this
  grind

def parityLaw (b : Bool) (t : Rat) (x : File n) := if odd x = b then t else 0

theorem unique (hn : 0 < n) (f g : File n → Rat) {γ : Rat}
    (hf : valid f γ) (hg : valid g γ)
    (exactAudit : ∀ i, omitTV i (difference f g) ≤ 0)
    (hopt : size n * (f (emptyFile n)-g (emptyFile n)) = 2*γ)
    (x : File n) :
    let t := f (emptyFile n)-g (emptyFile n)
    f x = parityLaw false t x ∧ g x = parityLaw true t x := by
  let t := f (emptyFile n)-g (emptyFile n)
  have hh (y : File n) := recovery hn f g (over_bound exactAudit) (t:=t) (by exact Rat.le_refl) y
  have le : ∀ y, t ≤ f y + g y := by
    intro y
    have := hh y
    have := hf.1 y
    have := hg.1 y
    cases hv : odd y <;> grind
  have eq : t = f x + g x := total_eq le (by
    rw [total_const,total_plus,hf.2,hg.2]
    unfold t
    grind) x
  have := hh x
  have := hf.1 x
  have := hg.1 x
  change f x = parityLaw false t x ∧ g x = parityLaw true t x
  simp only [parityLaw]
  cases h : odd x <;> grind

/-- Pair each string with the string obtained by flipping its first bit. -/
theorem split_total {m : Nat} (f : File (m+1) → Rat) :
    total f = total (fun x => sub false f x + sub true f x) := by
  rw [total_plus,total]

theorem sum_parity (m : Nat) (b : Bool) (t : Rat) :
    total (n:=m+1) (parityLaw b t) = size m*t := by
  have heq : (fun x : File m => sub false (parityLaw b t) x +
      sub true (parityLaw b t) x) = (fun _ : File m => t) := by
    funext x
    cases h : odd x <;> cases b <;> simp [sub,odd,parityLaw,h] <;> grind
  rw [split_total,heq,total_const]

theorem feasible (m : Nat) (b : Bool) {t : Rat} (ht : 0 ≤ t) :
    valid (n:=m+1) (parityLaw b t) (size m*t) := by
  refine ⟨?_,sum_parity m b t⟩
  intro x
  unfold parityLaw
  split <;> grind

theorem attainable (m : Nat) (t : Rat) :
    (∀ i : Axis (m+1), omitTV i (difference (parityLaw false t) (parityLaw true t)) = 0) ∧
    parityLaw false t (emptyFile (m+1)) - parityLaw true t (emptyFile (m+1)) = t := by
  constructor
  · intro i
    rw [as_edge]
    have h : twist (n:=m+1) (difference (parityLaw false t) (parityLaw true t)) =
        fun _ => t := by
      funext x
      simp only [twist,difference,parityLaw]
      cases h : odd x <;> simp <;> grind
    rw [h,along_const]
  · simp [parityLaw,even_root] <;> grind

/-- Total shared mass, normalized by γ when interpreting it probabilistically. -/
def overlap (f g : File n → Rat) : Rat := total (fun x => min (f x) (g x))

theorem agreement (m : Nat) {f g : File (m+1) → Rat} {t e δ γ : Rat}
    (hf : valid f γ) (hg : valid g γ) (he : 0 ≤ e+δ)
    (ha : over (fun i => omitTV i (difference f g)) ≤ ((m+1:Nat):Rat)*δ)
    (gain : t-e ≤ f (emptyFile (m+1))-g (emptyFile (m+1))) :
    size m*(t-e-δ) ≤ overlap f (parityLaw false t) ∧
    size m*(t-e-δ) ≤ overlap g (parityLaw true t) := by
  have h (x : File (m+1)) := recovery (by omega) _ _ ha gain x
  constructor
  · unfold overlap
    rw [← sum_parity m false]
    apply Cube.compare
    intro x
    have := hf.1 x
    have := hg.1 x
    have := h x
    simp only [parityLaw,Rat.min_def]
    cases hx : odd x <;> grind
  · unfold overlap
    rw [← sum_parity m true]
    apply Cube.compare
    intro x
    have := hf.1 x
    have := hg.1 x
    have := h x
    simp only [parityLaw,Rat.min_def]
    cases hx : odd x <;> grind

end Referral.Panels
