import Mathlib

/-!
Integration of the level-set inequality for two possibly different
one-sided bounds. All intervals are half open so that no genericity
assumption is needed on ties among the finitely many values.
-/
open MeasureTheory Finset
namespace RefusalAA
noncomputable section

def ramp (a b : ℝ) : ℝ → ℝ := (Set.Ico a b).indicator (fun t => t-a)
def step (a b : ℝ) : ℝ → ℝ := (Set.Ico a b).indicator (fun _ => 1)

lemma ramp_integrable (a b : ℝ) : Integrable (ramp a b) := by
  unfold ramp
  rw [integrable_indicator_iff measurableSet_Ico]
  exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ico_subset_Icc_self

lemma step_integrable (a b : ℝ) : Integrable (step a b) := by
  unfold step
  rw [integrable_indicator_iff measurableSet_Ico]
  exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ico_subset_Icc_self

lemma ramp_value (a b : ℝ) : ∫ t, ramp a b t = max (b-a) 0 ^ 2 / 2 := by
  unfold ramp
  rw [integral_indicator measurableSet_Ico]
  rcases le_total a b with h | h
  · rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h,
        intervalIntegral.integral_sub (by exact continuous_id.intervalIntegrable _ _)
          (by exact continuous_const.intervalIntegrable _ _),integral_id,
        intervalIntegral.integral_const,smul_eq_mul,max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [Set.Ico_eq_empty_of_le h,setIntegral_empty,max_eq_right (sub_nonpos.mpr h)]
    norm_num

lemma step_value (a b : ℝ) : ∫ t, step a b t = max (b-a) 0 := by
  unfold step
  rw [integral_indicator measurableSet_Ico,setIntegral_const,
    Real.volume_real_Ico,smul_eq_mul,mul_one]

/-- Integrate a family of level inequalities, leaving unnormalized sums.
The right side counts each positively oriented edge just once. -/
theorem accumulate {α β : Type} [Fintype α] [Fintype β]
    (low high : α → ℝ) (p q : β → α → ℝ) (w : β → ℝ)
    (h : ∀ t, (∑ x, ramp (low x) (high x) t) ≤
      ∑ i, w i * ∑ x, step (p i x) (q i x) t) :
    (∑ x, max (high x - low x) 0 ^ 2) ≤
      2 * ∑ i, w i * ∑ x, max (q i x - p i x) 0 := by
  have h₁ (x : α) (_ : x ∈ univ) := ramp_integrable (low x) (high x)
  have h₂ (i : β) (x : α) (_ : x ∈ univ) := step_integrable (p i x) (q i x)
  have h₃ (i : β) (_ : i ∈ univ) := (integrable_finsetSum univ (h₂ i)).const_mul (w i)
  have h₄ := integral_mono (integrable_finsetSum univ h₁) (integrable_finsetSum univ h₃) h
  rw [integral_finsetSum univ h₁,integral_finsetSum univ h₃] at h₄
  simp only [integral_const_mul,integral_finsetSum univ (h₂ _),ramp_value,
    step_value,← Finset.sum_div] at h₄
  linarith only [h₄]

end
end RefusalAA
