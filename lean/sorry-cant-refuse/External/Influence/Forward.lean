import External.Influence.Oracles

open AaronsonAmbainis Finset
open scoped RealInnerProductSpace
noncomputable section
namespace RefusalAA

namespace Trial
variable {ι E : Type} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {h : ℕ} (T : Trial ι E h)

def back (x : Cube ι) (j : ℕ) :=
  (T.C.rest x h j).symm (T.S (T.C.state x h))

def reply (x : Cube ι) : ℝ := (1 + ⟪T.S (T.C.state x h), T.C.state x h⟫)/2

def expected (x : Cube ι) := ∑ j ∈ range h, ‖T.live x j‖ ^ 2

def revAmp (x : Cube ι) (S : Finset ι) (j : ℕ) :=
  ‖(T.C.addresses j).part S (T.back x j)‖

theorem backward (x : Cube ι) (j : ℕ) :
    T.back x (j+1) = T.C.op j x (T.back x j) := by
  apply (T.C.rest x h (j+1)).injective
  rw [T.C.advance]
  simp [back]

theorem final (x : Cube ι) : T.back x h = T.S (T.C.state x h) := by
  simp [back,Circuit.rest]
  rfl

theorem in_unit_interval (x : Cube ι) : T.reply x ∈ Set.Icc (0:ℝ) 1 := by
  unfold reply
  have hl := abs_real_inner_le_norm (T.S (T.C.state x h)) (T.C.state x h)
  have hw := T.contract (T.C.state x h)
  rw [T.C.unit,mul_one] at hl
  rw [T.C.unit] at hw
  have ⟨i,j⟩ := abs_le.mp (hl.trans hw)
  constructor <;> linarith

theorem budget_forward (x : Cube ι) (j : ℕ) (hj : j < h) (I : Finset ι) :
    ∑ i ∈ I, ‖(T.C.addresses j).P i (T.C.state x j)‖^2 ≤ ‖T.live x j‖^2 := by
  have e (i : ι) : (T.C.addresses j).P i (T.C.state x j) =
      (T.C.addresses j).P i (T.live x j) := by
    simpa only [map_sub,sub_eq_zero] using T.forward x j hj i
  simp only [e]
  exact (T.C.addresses j).control I (T.live x j)

theorem budget_back (x : Cube ι) (j : ℕ) (hj : j < h) (I : Finset ι) :
    ∑ i ∈ I, ‖(T.C.addresses j).P i (T.back x j)‖^2 ≤ ‖T.live x j‖^2 := by
  let u := (T.C.rest x h j).symm (T.S (T.C.rest x h j (T.live x j)))
  have e (i : ι) : (T.C.addresses j).P i (T.back x j) = (T.C.addresses j).P i u := by
    simpa only [map_sub,sub_eq_zero,T.C.complete,back,u] using T.stopped x j hj i
  simp only [e]
  apply ((T.C.addresses j).control I u).trans
  apply pow_le_pow_left₀ (norm_nonneg _)
  unfold u
  rw [LinearIsometryEquiv.norm_map]
  simpa only [LinearIsometryEquiv.norm_map] using T.contract (T.C.rest x h j (T.live x j))

/-- The change in the centered expectation is a linear term plus
one quadratic remainder. -/
theorem difference (x y : Cube ι) :
    |T.reply y - T.reply x| ≤
      |⟪T.back x h, T.C.state y h - T.C.state x h⟫| +
        ‖T.C.state y h - T.C.state x h‖^2/2 := by
  let u := T.C.state x h
  let v := T.C.state y h - u
  have hy : T.C.state y h = u+v := by unfold v; abel
  have he : T.reply y - T.reply x = ⟪T.S u,v⟫ + ⟪T.S v,v⟫ / 2 := by
    unfold reply
    rw [hy]
    change (1 + ⟪T.S (u+v),u+v⟫)/2 - (1 + ⟪T.S u,u⟫)/2 = _
    simp only [map_add,inner_add_left,inner_add_right]
    rw [T.symm v u,real_inner_comm (T.S u) v]
    ring
  rw [T.final,he]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hf := (abs_real_inner_le_norm (T.S v) v).trans
    (mul_le_mul_of_nonneg_right (T.contract v) (norm_nonneg v))
  rw [← sq] at hf
  exact div_le_div_of_nonneg_right hf (by norm_num)

theorem local_change (x : Cube ι) (S : Finset ι) (j : ℕ) :
    |⟪T.back x (j+1),T.C.state (flipSet x S) (j+1) - T.C.state x (j+1)⟫| ≤
      |⟪T.back x j,T.C.state (flipSet x S) j - T.C.state x j⟫| +
      2 * T.revAmp x S j * (T.C.amp x S j + ‖T.C.state (flipSet x S) j - T.C.state x j‖) := by
  let A := T.C.addresses j
  let u := T.C.state x j
  let v := T.C.state (flipSet x S) j
  let w := T.back x j
  have h1 : |⟪w,A.part S u⟫| ≤ ‖A.part S w‖*‖A.part S u‖ := by
    rw [← A.move,← A.orth]
    exact abs_real_inner_le_norm _ _
  have h2 : |⟪w,A.part S v⟫| ≤ ‖A.part S w‖*(‖A.part S u‖+‖v-u‖) := by
    have hx : ⟪w,A.part S v⟫ = ⟪w,A.part S u⟫ + ⟪A.part S w,v-u⟫ := by
      rw [← A.move,← A.move,inner_sub_right]
      ring
    rw [hx,mul_add]
    exact (abs_add_le _ _).trans (add_le_add h1 (abs_real_inner_le_norm _ _))
  rw [T.backward,T.C.next,T.C.next,T.C.phase,← map_sub,LinearIsometryEquiv.inner_map_map,
      sub_right_comm,inner_sub_right,real_inner_smul_right]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (by norm_num)

end Trial
end RefusalAA
