import Referral.Star

/-!
Randomized omission of one coordinate. A selector is a fractional perfect
matching on the ordinary cube. Its edge weight is the chance that the two
endpoints will remain indistinguishable. At a fixed protected value a
refinement of any adaptive audit has this form. We even allow matchings
that need not arise from decision trees.
-/
namespace Referral.Selectors
open Cube Panels Envelope Star

variable {n : Nat}

def flat : {n : Nat} → Axis n → (File n → Rat) → Prop
  | _,.first,w => ∀ x, w (.bit false x) = w (.bit true x)
  | _,.next i,w => flat i (sub false w) ∧ flat i (sub true w)

abbrev Plan (n : Nat) := Axis n → File n → Rat

structure Legal (δ : Axis n → Rat) (c : Rat) (w : Plan n) : Prop where
  pos : ∀ i x, 0 ≤ w i x
  full : ∀ x, over (fun i => w i x) = 1
  pair : ∀ i, flat i (w i)
  menu : ∀ i, c < δ i → ∀ x, w i x = 0

def bill (u : File n → Rat) (w : Plan n) :=
  over (fun i => along i (fun x => w i x * u x))

def safe (δ : Axis n → Rat) (u : File n → Rat) : Prop :=
  ∀ c w, Legal δ c w → bill u w ≤ c

def single : {n : Nat} → Axis n → File n
  | k+1,.first => .bit true (emptyFile k)
  | _,.next i => .bit false (single i)

theorem agree (i : Axis n) {v : File n → Rat} (h : flat i v) :
    v (emptyFile n) = v (single i) := by
  induction i with
  | first => exact h _
  | next i ih => exact ih h.1

theorem one (i : Axis n) (a : Axis n → Rat) :
    spoke a (single i) = a i := by
  induction i with
  | first => simp [single,spoke,atPoint]
  | @next n i ih =>
    have d : single i ≠ emptyFile n := by
      clear ih a
      induction i with
      | first => simp [single,emptyFile]
      | next j h => simp [single,emptyFile,h]
    simp only [single,spoke,atPoint,ih (fun j => a (.next j)),ite_eq_right d]
    grind

theorem coarse (i : Axis n) (u : File n → Rat) (h : ∀ x, 0 ≤ u x) :
    along i u ≤ total u := by
  induction i with
  | first =>
    have q := Cube.compare (f:=edge (sub false u) (sub true u))
        (g:=fun x => sub false u x + sub true u x) (by
      intro x
      have := h (.bit false x)
      have := h (.bit true x)
      unfold edge sub Gate.mag
      grind)
    rw [total_plus] at q
    exact q
  | next i ih =>
    have := ih (sub false u) (fun _ => h _)
    have := ih (sub true u) (fun _ => h _)
    rw [along,total]
    grind

/-- Cancellation on the edge through the record of all passes. -/
theorem saving (i : Axis n) (u : File n → Rat) {s : Rat} (h : ∀ x, 0 ≤ u x)
    (e : s ≤ u (emptyFile n)) (f : s ≤ u (single i)) :
    along i u + 2*s ≤ total u := by
  induction i with
  | @first n =>
    have q := Cube.compare
        (f:=fun x => edge (sub false u) (sub true u) x + atPoint (emptyFile n) (2*s) x)
        (g:=fun x => sub false u x + sub true u x) (by
      intro x
      have := h (.bit false x)
      have := h (.bit true x)
      unfold edge sub Gate.mag atPoint
      simp only [emptyFile,single] at e f
      by_cases hx : x = emptyFile n <;> grind)
    rw [total_plus,total_plus,total_point] at q
    exact q
  | @next n i ih =>
    have q := ih (sub false u) (fun _ => h _) e f
    have := coarse i (sub true u) (fun _ => h _)
    rw [along,total]
    grind

theorem scale (a : Axis n → Rat) (t : Rat) :
    over (fun i => t*a i) = t*over a := by
  induction n with
  | zero => simp [over]
  | succ n ih =>
    rw [over,over,ih (fun i => a (.next i))]
    grind

theorem accounting {δ : Axis n → Rat} {c : Rat} {w : Plan n} (h : Legal δ c w)
    (u : File n → Rat) :
    over (fun i => total (fun x => w i x * u x)) = total u := by
  rw [commute (fun x i => w i x * u x)]
  congr 1
  funext x
  have p : (fun i => w i x*u x) = fun i => u x*w i x := by funext; grind
  rw [p,scale,h.full]
  grind

theorem any_plan {δ : Axis n → Rat} {c : Rat} {w : Plan n} (h : Legal δ c w)
    {u : File n → Rat} (hu : ∀ x, 0 ≤ u x) : bill u w ≤ total u := by
  exact Rat.le_trans (order_sum _ _ (fun i =>
    coarse i _ (fun x => Rat.mul_nonneg (h.pos i x) (hu x)))) (by rw [accounting h]; exact Rat.le_refl)

/-- The singleton mixture pays at most the average fixed cost, with
weights prescribed by the selector on the all-pass transcript. -/
theorem mean (a : Axis n → Rat) (ha : ∀ i, 0 ≤ a i)
    {δ : Axis n → Rat} {c : Rat} {w : Plan n} (h : Legal δ c w) :
    bill (spoke a) w + 2*over (fun i => w i (emptyFile n)*a i) ≤ 2*over a := by
  have subbill (i : Axis n) :
      along i (fun x => w i x*spoke a x) + 2*(w i (emptyFile n)*a i) ≤
      total (fun x => w i x*spoke a x) := by
    apply saving
    · exact fun x => Rat.mul_nonneg (h.pos i x) (top _ ha x).1
    · apply Rat.mul_le_mul_of_nonneg_left _ (h.pos i _)
      rw [← one i a]
      exact (top _ ha _).2
    · rw [agree i (h.pair i),one]
      exact Rat.le_refl
  have z := order_sum _ _ subbill
  rw [over_add,accounting h,Star.mass,scale] at z
  exact z

theorem spoke_safe (a : Axis n → Rat) (ha : ∀ i, 0 ≤ a i)
    {δ : Axis n → Rat} (fit : ∀ i, 2*(over a-a i) ≤ δ i) :
    safe δ (spoke a) := by
  intro c w h
  have q (i : Axis n) :
      (over a-c/2)*w i (emptyFile n) ≤ w i (emptyFile n)*a i := by
    by_cases paid : c < δ i
    · rw [h.menu i paid]
      grind
    · have l := fit i
      have z := Rat.mul_le_mul_of_nonneg_right (show over a-c/2 ≤ a i by grind)
        (h.pos i (emptyFile n))
      grind
  have p := order_sum _ _ q
  rw [scale,h.full] at p
  have := mean a ha h
  grind

theorem constant_layer (i : Axis n) {w : File n → Rat} (hw : flat i w)
    (u : File n → Rat) (t : Rat) :
    along i (fun x => w x*(u x+t)) = along i (fun x => w x*u x) := by
  induction i with
  | first =>
    rw [along,along]
    congr 1
    funext x
    unfold edge sub Gate.mag
    have := hw x
    grind
  | next i ih =>
    rw [along,along]
    congr 1
    · exact ih hw.1 (sub false u)
    · exact ih hw.2 (sub true u)

theorem extend {δ : Axis n → Rat} {u : File n → Rat} (h : safe δ u) (t : Rat) :
    safe δ (fun x => u x+t) := by
  intro c w hw
  have e : bill (fun x => u x+t) w = bill u w := by
    unfold bill
    congr 1
    funext i
    exact constant_layer i (hw.pair i) _ _
  rw [e]
  exact h c w hw

def tail (w : Plan (n+1)) : Plan n := fun i => sub false (w (.next i))

theorem drop_head {δ : Axis (n+1) → Rat} {w : Plan (n+1)} {c : Rat}
    (h : Legal δ c w) (low : c < δ .first) :
    Legal (fun i => δ (.next i)) c (tail w) := by
  refine ⟨fun _ _ => h.pos _ _,?_,fun i => (h.pair (.next i)).1,
    fun i p _ => h.menu (.next i) p _⟩
  intro x
  have e := h.full (.bit false x)
  rw [over,h.menu .first low,Rat.zero_add] at e
  exact e

theorem descent {δ : Axis (n+1) → Rat} {w : Plan (n+1)} {c : Rat}
    (h : Legal δ c w) (low : c < δ .first) (u : File n → Rat) :
    bill (embed u) w = bill u (tail w) := by
  have e : (fun x => w .first x*embed u x) = fun _ => 0 := by
    funext x
    rw [h.menu .first low]
    grind
  unfold bill
  rw [over,e,along_const,Rat.zero_add]
  congr 1
  funext i
  have p : sub true (fun x => w (.next i) x*embed u x) = fun _ => 0 := by
    funext x
    simp [sub,embed]
  rw [along,p,along_const,Rat.add_zero]
  rfl

/-- An examiner with room for the loose test can see at most the mass of
the smaller cube. An examiner without it must leave a lower axis unread. -/
theorem lift {δ : Axis (n+1) → Rat} {u : File n → Rat}
    (hu : aligned u (δ .first/2)) (h : safe (fun i => δ (.next i)) u) :
    safe δ (embed u) := by
  intro c w hw
  by_cases low : c < δ .first
  · rw [descent hw low]
    exact h c (tail w) (drop_head hw low)
  · have e := (embedding hu).1
    have p := any_plan hw e.1
    rw [e.2.1] at p
    grind

/-- Cost for a specified protected grade, allowing the two grades to use
different selectors. The sum is over transcripts that reveal all but i. -/
def distance (f g : File n → Rat) (w : Plan n) :=
  over (fun i => omitTV i (fun x => w i x * (f x-g x)))

theorem identity (f g : File n → Rat) (w : Plan n) :
    distance f g w = bill (twist (difference f g)) w := by
  unfold distance bill
  congr 1
  funext i
  rw [as_edge]
  congr 1
  funext x
  unfold twist difference
  split <;> grind

theorem untwist (u : File n → Rat) :
    twist (difference (restrict u false) (restrict u true)) = u := by
  funext x
  unfold twist difference restrict
  cases odd x <;> simp <;> grind

theorem both {δ : Axis n → Rat} {u : File n → Rat} (h : safe δ u)
    {c : Rat} {v w : Plan n} (hv : Legal δ c v) (hw : Legal δ c w) :
    (distance (restrict u false) (restrict u true) v +
     distance (restrict u false) (restrict u true) w)/2 ≤ c := by
  rw [identity,identity,untwist]
  have := h c v hv
  have := h c w hw
  grind

open Classical in
noncomputable def fixed (i : Axis n) : Plan n := fun j _ => if j=i then 1 else 0

theorem flat_const (i : Axis n) (t : Rat) : flat i (fun _ => t) := by
  induction i with
  | first => exact fun _ => rfl
  | next i ih => exact ⟨ih,ih⟩

theorem over_zero (n : Nat) : over (n:=n) (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [over, ih, Rat.zero_add]

theorem over_one {i : Axis n} {f : Axis n → Rat} (e : ∀ j, j ≠ i → f j = 0) :
    over f = f i := by
  induction i with
  | @first n =>
    have h : (fun j : Axis n => f (.next j)) = fun _ => 0 := by
      funext j
      exact e _ (by simp)
    rw [over,h,over_zero,Rat.add_zero]
  | @next n i ih =>
    rw [over,e _ (by simp),Rat.zero_add]
    apply ih (f:=fun j => f (.next j))
    intro j p
    exact e _ (by simp [p])

theorem fixed_legal (δ : Axis n → Rat) (i : Axis n) : Legal δ (δ i) (fixed i) := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro j x
    unfold fixed
    split <;> grind
  · intro x
    rw [over_one (i:=i) (by intro j p; simp [fixed,p])]
    simp [fixed]
  · intro j
    exact flat_const _ _
  · intro j p x
    have ne : j ≠ i := by grind
    simp [fixed,ne]

theorem fixed_bill (u : File n → Rat) (i : Axis n) :
    bill u (fixed i) = along i u := by
  classical
  unfold bill
  rw [over_one (i:=i)]
  · simp [fixed,Rat.one_mul]
  · intro j ne
    simp only [fixed,ite_eq_right ne,Rat.zero_mul,along_const]

/-- All refined transcripts have TV bounded by c. The two protected
values may be audited using entirely unrelated adaptive selectors. -/
def passes (δ : Axis n → Rat) (f g : File n → Rat) : Prop :=
  ∀ c v w, Legal δ c v → Legal δ c w → (distance f g v + distance f g w)/2 ≤ c

theorem fixed_pass {δ : Axis n → Rat} {f g : File n → Rat} (p : passes δ f g)
    (i : Axis n) : omitTV i (difference f g) ≤ δ i := by
  have q := p _ _ _ (fixed_legal δ i) (fixed_legal δ i)
  rw [identity,fixed_bill,← as_edge] at q
  grind

theorem pass {δ : Axis n → Rat} {f g : File n → Rat}
    (h : safe δ (twist (difference f g))) : passes δ f g := by
  intro c v w hv hw
  rw [identity,identity]
  have := h c v hv
  have := h c w hw
  grind

end Referral.Selectors
