import Referral.Flow

/-!
Exact upper envelope of a noisy proper-panel audit. The extra d axes are
prepended one at a time: the head axis is the last (cheapest) term in
the displayed bound. Scaling by the number of vertices avoids all limits.
-/
namespace Referral.Envelope
open Cube Panels Flow

variable {k d n : Nat}

def budget (k : Nat) : (d : Nat) → (Axis (k+d) → Rat) → Rat
  | 0,a => slope k * over a
  | d+1,a => a .first + 2 * budget k d (fun i => a (.next i))

def residual (k d : Nat) := size d * (k:Rat) * bias k

def cost (k d : Nat) (f : File (k+d) → Rat) :=
  budget k d (fun i => along i f)

theorem addition (a b : Axis (k+d) → Rat) :
    budget k d (fun i => a i+b i) = budget k d a + budget k d b := by
  induction d with
  | zero => simp only [budget,over_add]; grind
  | succ d ih =>
    simp only [budget]
    rw [ih (fun i => a (.next i)) (fun i => b (.next i))]
    grind

theorem order_sum (a b : Axis n → Rat) (h : ∀ i, a i ≤ b i) : over a ≤ over b := by
  induction n with
  | zero => simp only [over]; grind
  | succ n ih =>
    have := ih (fun i => a (.next i)) (fun i => b (.next i)) (fun _ => h _)
    have := h .first
    rw [over,over]
    grind

theorem order (hk : 2 ≤ k) (a b : Axis (k+d) → Rat) (h : ∀ i, a i ≤ b i) :
    budget k d a ≤ budget k d b := by
  induction d with
  | zero =>
    rw [budget,budget]
    have hb := sign_bounds hk
    exact Rat.mul_le_mul_of_nonneg_left (order_sum _ _ h) (by grind)
  | succ d ih =>
    have := ih (fun i => a (.next i)) (fun i => b (.next i)) (fun _ => h _)
    have := h .first
    rw [budget,budget]
    grind

theorem start (f : File k → Rat) : cost k 0 f = slope k*energy f := by
  unfold cost
  rw [budget,axes]

theorem step (f : File (k+(d+1)) → Rat) :
    cost k (d+1) f =
    total (edge (sub false f) (sub true f)) +
    2*(cost k d (sub false f)+cost k d (sub true f)) := by
  unfold cost
  rw [budget]
  simp only [along]
  rw [addition]

theorem residual_step : residual k (d+1) = 2*residual k d := by
  unfold residual
  rw [size]
  grind

/-- A face can have nonzero signed mass. The part outside that face
pays for the alternating correction in the level calculation. -/
theorem credit (hk : 2 ≤ k) (f : File (k+d) → Rat) :
    -(cost k d f) ≤ residual k d*balance f ∧
    residual k d*balance f ≤ cost k d f := by
  induction d with
  | zero =>
    obtain ⟨p,t⟩ := sign_bounds hk
    have h := pay (bias k) (slope k) f p t
    rw [start]
    unfold residual
    rw [size]
    grind
  | succ d ih =>
    have hl := ih (sub false f)
    have hr := ih (sub true f)
    have he := positive (sub false f) (sub true f)
    rw [step,residual_step,split_balance]
    grind

theorem comparison (f g : File n → Rat) :
    total f-total g ≤ total (edge f g) := by
  have h : ∀ x, f x ≤ g x+edge f g x := by
    intro x
    have := edge_bounds f g x
    grind
  have := Cube.compare h
  rw [total_plus] at this
  grind

theorem attached (hk : 2 ≤ k) (f : File (k+d) → Rat) :
    size (k+d)*f (emptyFile (k+d)) ≤
      total f + cost k d f + residual k d * balance f := by
  induction d with
  | zero =>
    have t := initial f hk
    rw [start]
    unfold residual
    rw [size]
    grind
  | succ d ih =>
    have h := ih (sub false f)
    have c := credit (d:=d) hk (sub true f)
    have t := comparison (sub false f) (sub true f)
    rw [step,residual_step,split_balance,total]
    change size (k+d+1)*f (emptyFile (k+d+1)) ≤ _
    rw [size,emptyFile]
    change (size (k+d)+size (k+d))*sub false f (emptyFile (k+d)) ≤ _
    grind

/-- The marginals are total variations as computed by omitTV. The joint
law is given by the conditional masses f and g, both of total mass γ.
No exchangeability. Any permutation and any split k can be used. -/
theorem upper (hk : 2 ≤ k) (f g : File (k+d) → Rat) {γ : Rat}
    (hf : valid f γ) (hg : valid g γ)
    (δ : Axis (k+d) → Rat) (ha : ∀ i, omitTV i (difference f g) ≤ δ i) :
    size (k+d)*(f (emptyFile (k+d))-g (emptyFile (k+d))) ≤
      2*γ + budget k d δ := by
  let u := difference f g
  have hzero : total u = 0 := by
    have e : u = fun x => f x+(-1)*g x := by funext; unfold u difference; grind
    rw [e,total_plus,total_scale,hf.2,hg.2]
    grind
  have hw : total (twist u) ≤ 2*γ := by
    have e : ∀ x, twist u x ≤ f x + g x := by
      intro x
      have := hf.1 x
      have := hg.1 x
      unfold twist u difference
      split <;> grind
    have := Cube.compare e
    rw [total_plus,hf.2,hg.2] at this
    grind
  have hb : cost k d (twist u) ≤ budget k d δ := by
    apply order hk
    intro i
    rw [← as_edge]
    exact ha i
  have t := attached (d:=d) hk (twist u)
  rw [signed,hzero] at t
  have e : twist u (emptyFile (k+d)) = f (emptyFile (k+d))-g (emptyFile (k+d)) := by
    simp only [twist,u,difference,even_root,Bool.false_eq_true,↓reduceIte]
  rw [e] at t
  grind

end Referral.Envelope
