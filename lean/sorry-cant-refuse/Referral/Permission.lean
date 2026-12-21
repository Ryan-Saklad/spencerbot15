import Referral.Selection

/-!
The panel audit concerns forced referral.  The gate under consideration may
subsequently use any policy.  A positive entry of ν is the unconditional gain
on that ordinary record, so no probability measure on the cube is built in.
A file records failures, and false at every coordinate means all grades pass.
-/
namespace Referral.Permission
open Cube Panels
open Selection (bitAt change other)

variable {m : Nat} {ν σ : File m → Rat} {d : Rat}

/-- The gain at the all-pass file strictly exceeds an upper bound on
the average discrepancy of the m panels that each omit an ordinary grade. -/
structure Gap (ν : File m → Rat) (d : Rat) : Prop where
  dim : 0 < m
  panels : over (fun i => omitTV i ν) ≤ (m : Rat) * d
  strict : d < ν (emptyFile m)

def Policy (σ : File m → Rat) : Prop := ∀ x, 0 ≤ σ x ∧ σ x ≤ 1

/-- The maximum useful contribution per submitted project. -/
def cost (ν σ : File m → Rat) := total fun x => σ x * max 0 (ν x)

def Safe (ν σ : File m → Rat) : Prop := Policy σ ∧ cost ν σ = 0

/-- Refuse exactly at the records with an odd number of failures. -/
def allowed (x : File m) : Rat := if odd x then 1 else 0

theorem ceiling (hs : Policy σ) :
    cost ν σ = 0 ↔ ∀ H : File m → Rat, Policy H →
      total (fun x => σ x * (H x * ν x)) ≤ 0 := by
  constructor
  · intro z H h
    rw [← z]
    apply Cube.compare
    intro x
    apply Rat.mul_le_mul_of_nonneg_left _ (hs x).1
    obtain ⟨a,b⟩ := h x
    by_cases hv : 0 ≤ ν x
    · have := Rat.mul_le_mul_of_nonneg_right b hv
      rw [Rat.max_def]
      grind
    · have := Rat.mul_le_mul_of_nonneg_left (show ν x ≤ 0 by grind) a
      rw [Rat.max_def]
      grind
  · intro h
    have t := h (fun x => if 0 ≤ ν x then 1 else 0) (by
      intro x
      dsimp only
      split <;> grind)
    have e : (fun x => σ x * ((if 0 ≤ ν x then 1 else 0) * ν x)) =
        (fun x => σ x * max 0 (ν x)) := by
      funext x
      rw [Rat.max_def]
      split <;> grind
    rw [e] at t
    have z : total (fun _ : File m => 0) ≤ cost ν σ := by
      apply Cube.compare
      intro x
      apply Rat.mul_nonneg (hs x).1
      rw [Rat.max_def]
      grind
    rw [total_const] at z
    unfold cost at *
    grind

/-- No independence or uniformity assumption on the ordinary record. -/
theorem signs (g : Gap ν d) (x : File m) :
    (odd x = false → 0 < ν x) ∧ (odd x = true → ν x < 0) := by
  have h := root_floor g.dim ν g.panels x
  have := g.strict
  cases e : odd x <;> simp only [twist,e] at h <;> grind

/-- The total is an unweighted sum of refusal probabilities, not an average. -/
theorem lower (g : Gap ν d) (hs : Policy σ) :
    (ν (emptyFile m) - d) * total (fun x => if odd x then 0 else σ x) ≤ cost ν σ := by
  rw [← total_scale]
  apply Cube.compare
  intro x
  have h := root_floor g.dim ν g.panels x
  have hz := (hs x).1
  cases e : odd x with
  | false =>
    simp only [twist,e,Bool.false_eq_true,↓reduceIte] at h ⊢
    have := Rat.mul_le_mul_of_nonneg_left h hz
    have hv := (signs g x).1 e
    rw [Rat.max_def]
    grind
  | true =>
    have hv := (signs g x).2 e
    rw [Rat.max_def]
    grind

theorem safe_iff (g : Gap ν d) :
    Safe ν σ ↔ Policy σ ∧ ∀ x, odd x = false → σ x = 0 := by
  constructor
  · rintro ⟨p,h⟩
    refine ⟨p,?_⟩
    intro x hx
    have bound : ∀ y, 0 ≤ σ y * max 0 (ν y) := by
      intro y
      apply Rat.mul_nonneg (p y).1
      rw [Rat.max_def]
      grind
    have z := total_eq (f := fun _ => 0) bound (by rw [total_const]; unfold cost at h; grind) x
    have hv := (signs g x).1 hx
    rw [Rat.max_def] at z
    grind
  · rintro ⟨p,h⟩
    refine ⟨p,?_⟩
    have z : (fun x => σ x * max 0 (ν x)) = fun _ => 0 := by
      funext x
      cases e : odd x with
      | false => rw [h x e,Rat.zero_mul]
      | true =>
        have := (signs g x).2 e
        rw [Rat.max_def]
        grind
    rw [cost,z,total_const,Rat.mul_zero]

/-- The unique greatest safe refusal rule in the pointwise order. -/
theorem greatest (g : Gap ν d) :
    Safe ν allowed ∧ ∀ τ, Safe ν τ → ∀ x, τ x ≤ allowed x := by
  constructor
  · apply (safe_iff g).2
    exact ⟨fun x => by unfold allowed; split <;> grind,fun x e => by simp [allowed,e]⟩
  · intro τ h x
    cases e : odd x with
    | false => simp [allowed,e,((safe_iff g).1 h).2 x e]
    | true => simpa [allowed,e] using (h.1 x).2

/-- Even if optimality is measured only by the total refusal rate,
strictly positive record weights force the greatest rule at every file. -/
theorem optimal (g : Gap ν d) (s : Safe ν σ) (w : File m → Rat) (hw : ∀ x, 0 < w x)
    (h : total (fun x => w x * allowed x) ≤ total (fun x => w x * σ x)) :
    σ = allowed := by
  have l : ∀ x, w x * σ x ≤ w x * allowed x :=
    fun x => Rat.mul_le_mul_of_nonneg_left ((greatest g).2 σ s x) (by have := hw x; grind)
  have k := Cube.compare l
  funext x
  have eq := total_eq l (by grind) x
  have := hw x
  grind

/-- A finite classical gate. Private choices can depend on previous answers.
Degenerate coins are pruned, so every path has positive probability. -/
inductive GateTree (m : Nat) where
  | stop (refuse : Bool)
  | ask (i : Axis m) (branch : Bool → GateTree m)
  | coin (p : Rat) (pos : 0 < p) (lt : p < 1) (left right : GateTree m)

def rate : GateTree m → File m → Rat
  | .stop b, _ => if b then 1 else 0
  | .ask i f, x => rate (f (bitAt i x)) x
  | .coin p _ _ l r, x => p * rate l x + (1-p) * rate r x

/-- Run t x q b means a possible run at x asks the list q and returns b. -/
inductive Run : GateTree m → File m → List (Axis m) → Bool → Prop
  | stop (x : File m) (b : Bool) : Run (.stop b) x [] b
  | ask {x q b} (i : Axis m) (f : Bool → GateTree m) (h : Run (f (bitAt i x)) x q b) :
      Run (.ask i f) x (i :: q) b
  | left {x q b p hp lt l r} (h : Run l x q b) : Run (.coin p hp lt l r) x q b
  | right {x q b p hp lt l r} (h : Run r x q b) : Run (.coin p hp lt l r) x q b

variable {t : GateTree m} {x : File m} {q : List (Axis m)} {b : Bool}

theorem policy (t : GateTree m) : Policy (rate t) := by
  intro x
  induction t with
  | stop b => rw [rate]; split <;> grind
  | ask i f ih => exact ih (bitAt i x)
  | coin p hp lt l r ih jh =>
    have a : 0 ≤ p := by grind
    have c : 0 ≤ 1-p := by grind
    have h₁ := Rat.mul_nonneg a ih.1
    have h₂ := Rat.mul_nonneg c jh.1
    have h₃ := Rat.mul_le_mul_of_nonneg_left ih.2 a
    have h₄ := Rat.mul_le_mul_of_nonneg_left jh.2 c
    rw [rate]
    grind

private theorem branch {p u v : Rat} (hp : 0 < p) (lt : p < 1)
    (hv : 0 ≤ v ∧ v ≤ 1)
    (h : if b then 0 < u else u < 1) :
    if b then 0 < p*u + (1-p)*v else p*u + (1-p)*v < 1 := by
  have z : 0 ≤ 1-p := by grind
  cases b with
  | true =>
    have := Rat.mul_lt_mul_of_pos_left (show 0 < u by simpa using h) hp
    have := Rat.mul_nonneg z hv.1
    grind
  | false =>
    have := Rat.mul_lt_mul_of_pos_left (show u < 1 by simpa using h) hp
    have := Rat.mul_le_mul_of_nonneg_left hv.2 z
    grind

theorem support (run : Run t x q b) :
    if b then 0 < rate t x else rate t x < 1 := by
  induction run with
  | stop x b => cases b <;> simp [rate] <;> decide
  | ask i f _ ih => exact ih
  | @left x q b p hp lt l r _ ih =>
    exact branch hp lt (policy r x) ih
  | @right x q b p hp lt l r _ ih =>
    have h := branch (b:=b) (p:=1-p) (by grind) (by grind) (policy l x) ih
    rw [rate]
    have e : 1-(1-p) = p := by grind
    rw [e,Rat.add_comm] at h
    exact h

theorem live (t : GateTree m) (x : File m) (h : 0 < rate t x) :
    ∃ q, Run t x q true := by
  induction t with
  | stop b =>
    cases b with
    | true => exact ⟨[],.stop x true⟩
    | false => simp [rate] at h
  | ask i f ih =>
    obtain ⟨q,e⟩ := ih (bitAt i x) h
    exact ⟨i::q,.ask i f e⟩
  | coin p hp lt l r ih jh =>
    by_cases a : 0 < rate l x
    · obtain ⟨q,e⟩ := ih a
      exact ⟨q,.left e⟩
    · have z₁ := (policy l x).1
      have z₂ := (policy r x).1
      obtain ⟨q,e⟩ := jh (by rw [rate] at h; grind)
      exact ⟨q,.right e⟩

theorem flip (i : Axis m) (x : File m) : odd (change i x) = !odd x := by
  induction i with
  | first => cases x; simp [change,odd]
  | next i ih => cases x; simp [change,odd,ih]

theorem paired (run : Run t x q b) (i : Axis m) (unread : i ∉ q) :
    Run t (change i x) q b := by
  induction run with
  | stop x b => exact .stop _ b
  | @ask x q b j f _ ih =>
    have ne : j ≠ i := by grind
    apply Run.ask
    rw [other j i ne]
    exact ih (by grind)
  | left _ ih => exact .left (ih unread)
  | right _ ih => exact .right (ih unread)

theorem refusal_reads_all (g : Gap ν d) (s : Safe ν (rate t)) (run : Run t x q true)
    (i : Axis m) : i ∈ q := by
  have h (y : File m) (r : Run t y q true) : odd y = true := by
    have pos : 0 < rate t y := support r
    cases e : odd y
    · have := ((safe_iff g).1 s).2 y e
      grind
    · rfl
  apply Classical.byContradiction
  intro unread
  have := h _ (paired run i unread)
  rw [flip,h x run] at this
  contradiction

theorem must_answer (g : Gap ν d) (s : Safe ν (rate t))
    (early : ∀ y l b, Run t y l b → ∃ i, i ∉ l) (x : File m) :
    rate t x = 0 := by
  by_cases h : 0 < rate t x
  · obtain ⟨q,r⟩ := live t x h
    obtain ⟨i,e⟩ := early _ _ _ r
    exact False.elim (e (refusal_reads_all g s r i))
  · have := (policy t x).1
    grind

theorem maximal_reads_all (g : Gap ν d) (s : Safe ν (rate t))
    (maximal : ∀ τ, Safe ν τ → ∀ y, τ y ≤ rate t y)
    (run : Run t x q b) (i : Axis m) : i ∈ q := by
  cases b with
  | true => exact refusal_reads_all g s run i
  | false =>
    have h (y : File m) (r : Run t y q false) : odd y = false := by
      have small : rate t y < 1 := support r
      have le := maximal _ (greatest g).1 y
      cases e : odd y
      · rfl
      · simp [allowed,e] at le
        grind
    apply Classical.byContradiction
    intro unread
    have := h _ (paired run i unread)
    rw [flip,h x run] at this
    contradiction

-- Read the specified coordinates, accumulating the parity of the failures.
private def inspect : (n : Nat) → (Axis n → Axis m) → Bool → GateTree m
  | 0, _, acc => .stop acc
  | n+1, indices, acc => .ask (indices .first)
      (fun a => inspect n (fun i => indices (.next i)) (xor acc a))

private theorem inspect_rate {n : Nat} (y : File n) (indices : Axis n → Axis m)
    (acc : Bool) (seen : ∀ i, bitAt (indices i) x = bitAt i y) :
    rate (inspect n indices acc) x = if xor acc (odd y) then 1 else 0 := by
  induction y generalizing acc with
  | empty => cases acc <;> rfl
  | @bit n a y ih =>
    rw [inspect,rate,seen .first,bitAt]
    rw [ih (fun i => indices (.next i)) (xor acc a) (fun i => seen (.next i))]
    cases a <;> cases acc <;> cases e : odd y <;> simp [odd,e]

/-- Realize the greatest policy by an ordinary decision tree. -/
theorem attainable : ∃ u : GateTree m, rate u = allowed := by
  refine ⟨inspect m id false,?_⟩
  funext y
  rw [inspect_rate (x:=y) y id false (fun _ => rfl)]
  cases e : odd y <;> simp [allowed,e]

/-- A rate-optimal safe tree has to read every input on every live path.
Strict positivity is sufficient, with no normalization needed. -/
theorem optimum_reads_all (g : Gap ν d) (s : Safe ν (rate t))
    (w : File m → Rat) (hw : ∀ y, 0 < w y)
    (best : ∀ u : GateTree m, Safe ν (rate u) →
      total (fun y => w y * rate u y) ≤ total (fun y => w y * rate t y))
    (run : Run t x q b) (i : Axis m) : i ∈ q := by
  obtain ⟨u,hu⟩ := attainable (m:=m)
  have hs : Safe ν (rate u) := hu.symm ▸ (greatest g).1
  have h := best u hs
  rw [hu] at h
  have e := optimal g s w hw h
  apply maximal_reads_all g s _ run i
  rw [e]
  exact (greatest g).2

/-! Quantitative form. The weight carried to a node depends only on the
bits already read. At an unfinished refusal leaf its alternating sum vanishes
by flipping any remaining coordinate. -/

open Classical in
/-- The chance of a refusal with at least one bit unread. The list q
records the coordinates already inspected, in reverse order. -/
noncomputable def early : GateTree m → List (Axis m) → File m → Rat
  | .stop b, q, _ => if b = true ∧ ∃ i, i ∉ q then 1 else 0
  | .ask i f, q, x => early (f (bitAt i x)) (i::q) x
  | .coin p _ _ l r, q, x => p * early l q x + (1-p) * early r q x

theorem early_le (t : GateTree m) (q : List (Axis m)) (x : File m) :
    early t q x ≤ rate t x := by
  induction t generalizing q with
  | stop b => rw [early,rate]; split <;> grind
  | ask i f ih => exact ih (bitAt i x) (i::q)
  | coin p hp lt l r ih jh =>
    have a := Rat.mul_le_mul_of_nonneg_left (ih q) (show 0 ≤ p by grind)
    have c := Rat.mul_le_mul_of_nonneg_left (jh q) (show 0 ≤ 1-p by grind)
    rw [early,rate]
    grind

private theorem cancel (u : File m → Rat) (i : Axis m)
    (h : ∀ x, u (change i x) = u x) : total (twist u) = 0 := by
  have eq : (fun x => twist u (change i x)) = fun x => (-1) * twist u x := by
    funext x
    simp only [twist,flip,h]
    cases odd x <;> simp <;> grind
  have e := Selection.preserve (Selection.reverse i) (twist u)
  rw [eq,total_scale] at e
  grind

private theorem combine (f u v : File m → Rat) (a : total (twist u) = 0)
    (b : total (twist v) = 0) (eq : ∀ x, f x = u x + v x) : total (twist f) = 0 := by
  have e : twist f = fun x => twist u x + twist v x := by
    funext x
    simp only [twist,eq]
    split <;> grind
  rw [e,total_plus,a,b,Rat.add_zero]

private theorem balanced (t : GateTree m) (q : List (Axis m)) (w : File m → Rat)
    (inv : ∀ i, i ∉ q → ∀ x, w (change i x) = w x) :
    total (twist (fun x => w x * early t q x)) = 0 := by
  induction t generalizing q w with
  | stop b =>
    by_cases h : b = true ∧ ∃ i, i ∉ q
    · obtain ⟨i,hi⟩ := h.2
      exact cancel _ i (fun x => by simp only [early,inv i hi])
    · have z : twist (fun x => w x * early (.stop b) q x) = fun _ => 0 := by
        funext x
        simp [twist,early,h]
      rw [z,total_const,Rat.mul_zero]
  | ask i f ih =>
    let u (a : Bool) (x : File m) := if bitAt i x = a then w x else 0
    have flat (a : Bool) (j : Axis m) (hj : j ∉ i::q) (x : File m) :
        u a (change j x) = u a x := by
      have k : i ≠ j := by grind
      simp only [u,other i j k,inv j (by grind)]
    apply combine _ _ _ (ih false (i::q) (u false) (flat false))
      (ih true (i::q) (u true) (flat true))
    intro x
    cases e : bitAt i x <;> simp [early,u,e,Rat.zero_add,Rat.add_zero]
  | coin p _ _ l r ih jh =>
    have flat (a : Rat) (i : Axis m) (hi : i ∉ q) (x : File m) :
        a * w (change i x) = a * w x := by rw [inv i hi]
    apply combine _ _ _ (ih q (fun x => p*w x) (flat p))
      (jh q (fun x => (1-p)*w x) (flat (1-p)))
    intro x
    rw [early]
    grind

theorem early_balance (t : GateTree m) :
    total (early t []) = 2 * total (fun x => if odd x then 0 else early t [] x) := by
  have h := balanced t [] (fun _ => 1) (by intros; rfl)
  simp only [Rat.one_mul] at h
  have e : (fun x => early t [] x + twist (early t []) x) =
      fun x => 2 * (if odd x then 0 else early t [] x) := by
    funext x
    simp only [twist]
    split <;> grind
  have z := congrArg total e
  rw [total_plus,h,total_scale,Rat.add_zero] at z
  exact z

/-- The sum is over all ordinary records, without weighting by their law. -/
theorem early_bound (g : Gap ν d) (t : GateTree m) :
    (ν (emptyFile m) - d) * total (early t []) ≤ 2 * cost ν (rate t) := by
  have h : total (fun x => if odd x then 0 else early t [] x) ≤
      total (fun x => if odd x then 0 else rate t x) := by
    apply Cube.compare
    intro x
    have := early_le t [] x
    split <;> grind
  have := Rat.mul_le_mul_of_nonneg_left h
    (show 0 ≤ ν (emptyFile m) - d by have := g.strict; grind)
  have a := lower g (policy t)
  rw [early_balance]
  grind

/-- Refusing at once attains equality on every positive parity table.
The signed entries are ±a, with the natural common scale left free. -/
theorem early_sharp (n : Nat) (a : Rat) (ha : 0 < a) :
    let v : File (n+1) → Rat := difference (parityLaw false a) (parityLaw true a)
    let t : GateTree (n+1) := .stop true
    Gap v 0 ∧ v (emptyFile (n+1)) * total (early t []) = 2 * cost v (rate t) := by
  intro v t
  obtain ⟨audit,gain⟩ := Panels.attainable n a
  have e : v (emptyFile (n+1)) = a := gain
  refine ⟨⟨Nat.zero_lt_succ n,over_bound (fun i => by rw [show omitTV i v = 0 from audit i]; exact Rat.le_refl),by
    rw [e]; exact ha⟩,?_⟩
  have all : early t [] = fun _ => 1 := by
    funext x
    have h : ∃ i : Axis (n+1), i ∉ ([] : List (Axis (n+1))) := ⟨.first,by simp⟩
    simp only [t,early,h,true_and,↓reduceIte]
  have w : (fun x => rate t x * max 0 (v x)) = parityLaw false a := by
    funext x
    cases h : odd x <;> simp [t,rate,v,difference,parityLaw,h,Rat.max_def] <;> grind
  rw [e,all,total_const,size,cost,w,sum_parity]
  grind

end Referral.Permission
