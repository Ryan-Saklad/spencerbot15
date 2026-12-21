import External.Influence.Forward

open AaronsonAmbainis Finset
open scoped RealInnerProductSpace
noncomputable section
namespace RefusalAA

namespace Trial
variable {ι E : Type} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {h : ℕ} (T : Trial ι E h)

/-- The coefficient of a forward mass includes all later interactions.
Keeping the j-dependence is needed for the constant 4. -/
theorem account (A B I : ℕ → ℝ) (start : I 0 = 0)
    (step : ∀ t, I (t+1) ≤ I t+2*B t*(A t+2*∑ j ∈ range t, A j)) (n : ℕ) :
    I n ≤ 2*n*(∑ j ∈ range n, A j^2) +
      ∑ j ∈ range n, (2*(j:ℝ)+1)*(B j^2-A j^2) := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    have hh : 2*B n*∑ j ∈ range n, A j ≤
        (n:ℝ)*B n^2 + ∑ j ∈ range n, A j^2 := by
      have h' : ∀ j, 2*B n*A j ≤ B n^2 + A j^2 :=
        fun j => by nlinarith [sq_nonneg (B n-A j)]
      have he := sum_le_sum (s:=range n) (fun j _ => h' j)
      simpa only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum] using he
    rw [sum_range_succ,sum_range_succ,Nat.cast_succ]
    linarith only [ih,hh,step n,sq_nonneg (B n-A n)]

def bill (x : Cube ι) (i : ι) : ℝ :=
  ∑ j ∈ range h, ((4*(h:ℝ)-(2*(j:ℝ)+1))*‖(T.C.addresses j).P i (T.C.state x j)‖^2 +
    (2*(j:ℝ)+1)*‖(T.C.addresses j).P i (T.back x j)‖^2)

theorem bill_nonnegative (x : Cube ι) (i : ι) : 0 ≤ T.bill x i := by
  apply sum_nonneg
  intro j hj
  have lt : (j:ℝ) < h := by exact_mod_cast mem_range.mp hj
  have hj' : (j:ℝ)+1 ≤ h := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
  have : 0 ≤ 4*(h:ℝ) - (2*(j:ℝ)+1) := by linarith
  positivity

theorem total_bill (x : Cube ι) (I : Finset ι) :
    ∑ i ∈ I, T.bill x i ≤ 4*(h:ℝ)*T.expected x := by
  unfold bill expected
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' : (j:ℝ)+1 ≤ h := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
  have hm := T.budget_forward x j (mem_range.mp hj) I
  have hn := T.budget_back x j (mem_range.mp hj) I
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have h₀ : 0 ≤ 4*(h:ℝ)-(2*(j:ℝ)+1) := by linarith
  linarith only [mul_le_mul_of_nonneg_left hm h₀,
    mul_le_mul_of_nonneg_left hn (show 0 ≤ 2*(j:ℝ)+1 by positivity)]

theorem linear (x : Cube ι) (S : Finset ι) :
    |⟪T.back x h, T.C.state (flipSet x S) h - T.C.state x h⟫| ≤
      2*h*(∑ j ∈ range h, T.C.amp x S j^2) +
      ∑ j ∈ range h, (2*(j:ℝ)+1)*(T.revAmp x S j^2-T.C.amp x S j^2) := by
  let I (t : ℕ) := |⟪T.back x t,T.C.state (flipSet x S) t - T.C.state x t⟫|
  refine account (T.C.amp x S) (T.revAmp x S) I ?_ ?_ h
  · simp [I,Circuit.initial]
  · intro t
    apply (T.local_change x S t).trans
    apply add_le_add le_rfl
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (T.C.change x S t))
      (show 0 ≤ 2*T.revAmp x S t by unfold revAmp; positivity)

theorem expand_bill (x : Cube ι) (S : Finset ι) :
    ∑ i ∈ S, T.bill x i =
      4*(h:ℝ)*(∑ j ∈ range h, T.C.amp x S j^2) +
      ∑ j ∈ range h, (2*(j:ℝ)+1)*(T.revAmp x S j^2-T.C.amp x S j^2) := by
  unfold bill
  rw [sum_comm,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  simp only [revAmp,Circuit.amp,Addresses.energy]
  ring

/-- A pointwise certificate for the event probability on every input,
even when the subset being flipped depends on the input. -/
theorem certificate (x : Cube ι) (S : Finset ι) :
    |T.reply x - T.reply (flipSet x S)| ≤ ∑ i ∈ S, T.bill x i := by
  rw [T.expand_bill,abs_sub_comm]
  linarith only [T.difference x (flipSet x S),T.linear x S,T.C.hybrid x S h]

end Trial
end RefusalAA
