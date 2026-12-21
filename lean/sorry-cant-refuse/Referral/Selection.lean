import Referral.Selectors

/-!
Selection before inspection. The image of a record is the other endpoint
of its transcript. A query removes one available axis in both subtrees.
Query costs are measured on the uniform ordinary cube. The probability
masses to which the audit is applied can be completely nonuniform.
-/
namespace Referral.Selection
open Cube Gate Panels

variable {n m : Nat}

def bitAt : {n : Nat} → Axis n → File n → Bool
  | _,.first,.bit b _ => b
  | _,.next i,.bit _ x => bitAt i x

def change : {n : Nat} → Axis n → File n → File n
  | _,.first,.bit b x => .bit (!b) x
  | _,.next i,.bit b x => .bit b (change i x)

theorem reverse (i : Axis n) (x : File n) : change i (change i x) = x := by
  induction i with
  | first => cases x <;> simp [change]
  | next i ih => cases x <;> simp [change,ih]

theorem invert (i : Axis n) (x : File n) : bitAt i (change i x) = !bitAt i x := by
  induction i with
  | first => cases x; rfl
  | next i ih => cases x <;> simp [change,bitAt,ih]

theorem other (i j : Axis n) (ne : i ≠ j) (x : File n) :
    bitAt i (change j x) = bitAt i x := by
  induction i with
  | first => cases j <;> cases x <;> simp_all [bitAt,change]
  | next i ih =>
    cases j with
    | first => cases x; rfl
    | next j =>
      cases x
      exact ih j (by grind) _

theorem swap (i j : Axis n) (x : File n) :
    change i (change j x) = change j (change i x) := by
  induction i with
  | first => cases j <;> cases x <;> rfl
  | next i ih =>
    cases j with
    | first => cases x; rfl
    | next j => cases x <;> simp [change,ih j]

abbrev Map (n : Nat) := File n → File n

def fork (i : Axis n) (l r : Map n) (x : File n) : File n :=
  if bitAt i x then r x else l x

inductive Tree : (Axis n → Prop) → Map n → Rat → Prop
  | leave {U : Axis n → Prop} (i : Axis n) (h : U i) : Tree U (change i) 0
  | ask {U : Axis n → Prop} (i : Axis n) (h : U i) {l r : Map n} {s t : Rat}
      (left : Tree (fun j => U j ∧ i ≠ j) l s)
      (right : Tree (fun j => U j ∧ i ≠ j) r t) :
      Tree U (fork i l r) (1+(s+t)/2)

variable {U : Axis n → Prop} {p : Map n} {q : Rat}

theorem past (e : Tree U p q) (j : Axis n) (h : ¬ U j) (x : File n) :
    bitAt j (p x) = bitAt j x ∧ p (change j x) = change j (p x) := by
  induction e with
  | leave i g => exact ⟨other j i (by grind) x,swap i j x⟩
  | ask i g l r hl hr =>
    have t := other i j (by grind) x
    obtain ⟨a,b⟩ := hl (by grind)
    obtain ⟨c,d⟩ := hr (by grind)
    unfold fork
    rw [t]
    split <;> grind

theorem pairing (e : Tree U p q) (x : File n) : p (p x) = x := by
  induction e with
  | leave i _ => exact reverse i x
  | ask i _ l r hl hr =>
    have a := (past l i (by simp) x).1
    have b := (past r i (by simp) x).1
    unfold fork
    cases w : bitAt i x <;> simp only [a,b,w,Bool.false_eq_true,↓reduceIte] <;> assumption

theorem transpose (f : File n → File m → Rat) :
    total (fun x => total (f x)) = total (fun y => total (fun x => f x y)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total]
    unfold sub
    rw [ih (fun x => f (.bit false x)),ih (fun x => f (.bit true x)),← total_plus]
    rfl

theorem preserve {r : Map n} (h : ∀ x, r (r x) = x) (u : File n → Rat) :
    total (fun x => u (r x)) = total u := by
  have eq (y : File n) : (fun x => atPoint (r x) (u (r x)) y) = atPoint (r y) (u y) := by
    funext x
    unfold atPoint
    by_cases t : y = r x
    · have e : x = r y := by rw [t,h]
      rw [ite_eq_left t,ite_eq_left e,t]
    · have e : x ≠ r y := fun a => t (by rw [a,h])
      rw [ite_eq_right t,ite_eq_right e]
  have w := transpose (fun x => atPoint (r x) (u (r x)))
  simp only [total_point,eq] at w
  exact w

def jump (u : File n → Rat) (p : Map n) (x : File n) := mag (u x) (u (p x))

theorem scale (i : Axis n) (u : File n → Rat) :
    total (jump u (change i)) = 2*along i u := by
  induction i with
  | @first n =>
    have a : sub false (jump u (change .first)) = edge (sub false u) (sub true u) := by
      funext; rfl
    have b : sub true (jump u (change .first)) = edge (sub true u) (sub false u) := by
      funext; rfl
    rw [total,a,b,symmetry (sub true u),along]
    grind
  | next i ih =>
    rw [total,along]
    change total (jump (sub false u) (change i)) + total (jump (sub true u) (change i)) = _
    rw [ih,ih]
    grind

theorem rectangle (a b c d : Rat) : mag a b ≤ mag c d + (mag a c + mag b d) := by
  unfold mag
  grind

/-- Flip the query bit and exchange the two continuation policies.
At the opposite endpoint this reproduces the choice made by the first.
Each query can add at most one fixed panel's worth of discrepancy. -/
theorem step (i : Axis n) (h : U i) {l r : Map n} {s t : Rat}
    (left : Tree (fun j => U j ∧ i ≠ j) l s)
    (right : Tree (fun j => U j ∧ i ≠ j) r t) (u : File n → Rat) :
    2*total (jump u (fork i l r)) ≤
    total (jump u l)+total (jump u r)+2*total (jump u (change i)) := by
  let p := fork i l r
  let a := fork i r l
  let w := jump u (change i)
  have sum : (fun x => jump u p x+jump u a x) =
             (fun x => jump u l x+jump u r x) := by
    funext x
    unfold p a jump fork
    split <;> grind
  have z := congrArg total sum
  rw [total_plus,total_plus] at z
  have e (x : File n) : a (change i x) = change i (p x) := by
    unfold a p fork
    rw [invert]
    cases bitAt i x
    · exact (past left i (by simp) x).2
    · exact (past right i (by simp) x).2
  have bound (x : File n) :
      jump u p x ≤ jump u a (change i x) + (w x+w (p x)) := by
    unfold jump
    rw [e]
    exact rectangle _ _ _ _
  have b := Cube.compare bound
  rw [total_plus,total_plus,preserve (reverse i) (jump u a),
    preserve (pairing (.ask i h left right)) w] at b
  change 2*total (jump u p) ≤ total (jump u l)+total (jump u r)+2*total w
  grind

theorem charge (e : Tree U p q) (u : File n → Rat) {D : Rat}
    (fixed : ∀ i, along i u ≤ D) :
    total (jump u p) ≤ 2*(1+q)*D := by
  induction e with
  | leave i _ =>
    rw [scale]
    have := fixed i
    grind
  | ask i h l r a b =>
    have z := step i h l r u
    rw [scale] at z
    have := fixed i
    grind

/-- TV convention. Each protected value and each endpoint occurs in
the directed sum. Divide by four to count each undirected pair once
and average over the two protected values. -/
theorem price {r : Map n} {s D : Rat}
    (l : Tree (fun _ => True) p q) (h : Tree (fun _ => True) r s)
    (v : File n → Rat) (fixed : ∀ i, omitTV i v ≤ D) :
    (total (jump (twist v) p)+total (jump (twist v) r))/4 ≤ (1+(q+s)/2)*D := by
  have d (i : Axis n) : along i (twist v) ≤ D := by rw [← as_edge]; exact fixed i
  have := charge l _ d
  have := charge h _ d
  grind

open Selectors

theorem direction (e : Tree U p q) (x : File n) :
    ∃ i, U i ∧ p x = change i x := by
  induction e with
  | leave i h => exact ⟨i,h,rfl⟩
  | ask i h l r a b =>
    unfold fork
    split
    · obtain ⟨j,w,z⟩ := b
      exact ⟨j,w.1,z⟩
    · obtain ⟨j,w,z⟩ := a
      exact ⟨j,w.1,z⟩

theorem distinct {i j : Axis n} (x : File n) (ne : i ≠ j) :
    change i x ≠ change j x := by
  intro h
  have d := congrArg (bitAt i) h
  rw [invert,other i j ne] at d
  cases bitAt i x <;> simp_all

def mask (p : Map n) : Plan n := fun i x => if p x = change i x then 1 else 0

theorem flat_iff (i : Axis n) (w : File n → Rat) :
    flat i w ↔ ∀ x, w x = w (change i x) := by
  induction i with
  | first =>
    rw [flat]
    constructor
    · intro h x
      cases x with | bit b x =>
      cases b
      · exact h x
      · exact (h x).symm
    · intro h x
      exact h (.bit false x)
  | next i ih =>
    rw [flat,ih,ih]
    constructor
    · intro h x
      cases x with | bit b x =>
      cases b
      · exact h.1 x
      · exact h.2 x
    · intro h
      exact ⟨fun x => h (.bit false x),fun x => h (.bit true x)⟩

theorem usable {δ : Axis n → Rat} {c : Rat}
    (e : Tree (fun i => δ i ≤ c) p q) : Legal δ c (mask p) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i x
    unfold mask
    split <;> grind
  · intro x
    obtain ⟨i,_,z⟩ := direction e x
    rw [over_one (i:=i)]
    · simp [mask,z]
    · intro j w
      simp only [mask,z,ite_eq_right (distinct x (Ne.symm w))]
  · intro i
    rw [flat_iff]
    intro x
    unfold mask
    rw [reverse]
    have := pairing e x
    have := pairing e (change i x)
    split <;> split <;> grind
  · intro i denied x
    obtain ⟨j,hj,z⟩ := direction e x
    have neq : j ≠ i := by grind
    simp only [mask,z,ite_eq_right (distinct x neq)]

theorem distance_eq {δ : Axis n → Rat} {c : Rat}
    (e : Tree (fun i => δ i ≤ c) p q) (u : File n → Rat) :
    2*bill u (mask p) = total (jump u p) := by
  have h (i : Axis n) :
      2*along i (fun x => mask p i x*u x) =
      total (fun x => mask p i x * jump u p x) := by
    rw [← scale]
    congr 1
    funext x
    have g := (flat_iff i _).mp ((usable e).pair i) x
    dsimp only [jump]
    rw [← g]
    by_cases z : p x = change i x
    · simp [mask,z,Rat.one_mul]
    · simp [mask,z,mag]
      grind
  unfold bill
  rw [← Selectors.scale]
  have b : (fun i => 2*along i (fun x => mask p i x*u x)) =
      (fun i => total (fun x => mask p i x*jump u p x)) := funext h
  rw [b,accounting (usable e)]

def transcript (v : File n → Rat) (l r : Map n) :=
  (total (jump (twist v) l)+total (jump (twist v) r))/4

def allTrees (δ : Axis n → Rat) (v : File n → Rat) :=
  ∀ c l r s t, Tree (fun i => δ i ≤ c) l s → Tree (fun i => δ i ≤ c) r t →
    transcript v l r ≤ c

theorem audit {δ : Axis n → Rat} {f g : File n → Rat} (h : passes δ f g) :
    allTrees δ (difference f g) := by
  intro c l r s t left right
  have k := h c _ _ (usable left) (usable right)
  rw [identity,identity] at k
  rw [transcript,← distance_eq left,← distance_eq right]
  grind

theorem static {δ : Axis n → Rat} {v : File n → Rat} (h : allTrees δ v)
    (i : Axis n) : omitTV i v ≤ δ i := by
  have e : Tree (fun j => δ j ≤ δ i) (change i) 0 := .leave i Rat.le_refl
  have b := h _ _ _ _ _ e e
  rw [transcript,scale,← as_edge] at b
  grind

end Referral.Selection
