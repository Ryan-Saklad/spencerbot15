import External.Influence.Pairs

/-!
The bracketing estimate over the reals. The masks in Pairs give the
all-pairs comparison. The sums over the two groups below need not run
over the whole cube, and only the conditional average costs are used.
-/
open AaronsonAmbainis Finset
noncomputable section
namespace RefusalAA

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def cost (a : Cube ι → ι → ℝ) (A : Finset (Cube ι)) := ∑ x ∈ A, ∑ i, a x i

def price (a : Cube ι → ι → ℝ) (A : Finset (Cube ι)) (K η : ℝ) (i : ι) :=
  3*K*(∑ x ∈ A, a x i) / (A.card * η)

omit [DecidableEq ι] in
theorem price_sum (a : Cube ι → ι → ℝ) (A : Finset (Cube ι)) {K H η : ℝ}
    (hA : 0 < (A.card : ℝ)) (hK : 0 < K) (hη : 0 < η)
    (ca : cost a A ≤ A.card * H) :
    η * (∑ i, price a A K η i) ≤ 3 * K * H := by
  unfold price
  rw [← sum_div,← mul_sum,sum_comm]
  unfold cost at ca
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  calc
    _ ≤ η * (3*K*(A.card*H)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ca (by positivity)) hη.le
    _ = _ := by ring

omit [DecidableEq ι] in
theorem cost_charge (a b : Cube ι → ι → ℝ) (A B : Finset (Cube ι)) {K η : ℝ}
    (hA : 0 < (A.card : ℝ)) (hK : 0 < K) (hη : 0 < η)
    (hb : ∀ y i, 0 ≤ b y i) (cb : cost b B ≤ B.card * K) :
    ∑ x ∈ A, ∑ y ∈ B, charge (price a A K η) a b x y ≤ (A.card:ℝ)*B.card*η/3 := by
  let w := price a A K η
  have line (i : ι) : 3*K*(∑ x ∈ A, a x i) = w i * (A.card*η) := by
    exact (div_mul_cancel₀ _ (show (A.card : ℝ) * η ≠ 0 by positivity)).symm
  have bound (y : Cube ι) : 3*K*(∑ x ∈ A, charge w a b x y)
      ≤ (∑ i, b y i)*(A.card*η) := by
    unfold charge
    rw [sum_comm, mul_sum]
    calc
      _ = (∑ i ∈ priced w b y, w i)*(A.card*η) := by
          rw [sum_mul]
          exact sum_congr rfl fun i _ => line i
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        refine (sum_le_sum (s:=priced w b y) (g:=b y)
          (fun i hi => (mem_filter.mp hi).2.le)).trans ?_
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hb y i)
  apply le_of_mul_le_mul_left _ (show 0 < 3*K by positivity)
  rw [sum_comm (s:=A) (t:=B), mul_sum]
  calc
    _ ≤ ∑ y ∈ B, (∑ i, b y i)*(A.card*η) := sum_le_sum fun y _ => bound y
    _ = cost b B * (A.card*η) := by rw [← sum_mul]; rfl
    _ ≤ B.card*K*(A.card*η) := mul_le_mul_of_nonneg_right cb (by positivity)
    _ = _ := by ring

theorem supported (L U : Cube ι → ℝ) (a b : Cube ι → ι → ℝ) (w : ι → ℝ)
    (A B : Finset (Cube ι)) {η : ℝ} (hη : 0 < η)
    (diff : (A.card:ℝ)*B.card*η ≤
      (∑ x ∈ A, L x) * B.card - A.card * (∑ y ∈ B, U y))
    (h : ∑ x ∈ A, ∑ y ∈ B, charge w a b x y ≤ (A.card:ℝ)*B.card*η/3) :
    (A.card:ℝ)*B.card*(2*η/3)^2 ≤ ∑ x, ∑ y, rise L U a b w x y ^ 2 := by
  let r (x y : Cube ι) := L x - charge w a b x y - U y
  let c := 2*η/3
  have h₀ : 0 ≤ 2*c := by unfold c; positivity
  have h₁ : (A.card:ℝ)*B.card*c ≤ ∑ x ∈ A, ∑ y ∈ B, r x y := by
    simp only [r, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,c]
    linarith only [diff,h]
  have h₂ (x y : Cube ι) : 2*c*r x y - c^2 ≤ rise L U a b w x y ^ 2 := by
    change 2*c*r x y - c^2 ≤ max (r x y) 0 ^ 2
    linarith only [sq_nonneg (max (r x y) 0 - c),
      mul_le_mul_of_nonneg_left (le_max_left (r x y) 0) h₀]
  calc
    _ ≤ 2*c*(∑ x ∈ A, ∑ y ∈ B, r x y) - (A.card:ℝ)*B.card*c^2 := by
      change (A.card:ℝ)*B.card*c^2 ≤ _
      linarith only [mul_le_mul_of_nonneg_left h₁ h₀]
    _ = ∑ x ∈ A, ∑ y ∈ B, (2*c*r x y - c^2) := by
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      ring
    _ ≤ ∑ x ∈ A, ∑ y ∈ B, rise L U a b w x y ^ 2 :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => h₂ x y
    _ ≤ ∑ x ∈ A, ∑ y, rise L U a b w x y ^ 2 :=
      sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun y _ _ => sq_nonneg _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => sum_nonneg fun y _ => sq_nonneg _)

/-- Unnormalized form of the paper's comparison. Divide both sides by
the squared cardinality of the cube to get 2 p_A p_B η³ ≤ 27 D K_A K_B.
The certificates are required only on their own groups. -/
theorem brackets (F L U : Cube ι → ℝ) (a b : Cube ι → ι → ℝ)
    (A B : Finset (Cube ι)) {η K_A K_B D : ℝ}
    (hA : 0 < (A.card : ℝ)) (hK : 0 < K_B) (hη : 0 < η)
    (rangeF : ∀ x, F x ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ x i, 0 ≤ a x i) (hb : ∀ x i, 0 ≤ b x i)
    (hl : ∀ x ∈ A, ∀ S, L x - ∑ i ∈ S, a x i ≤ F (flipSet x S))
    (hu : ∀ y ∈ B, ∀ S, F (flipSet y S) ≤ U y + ∑ i ∈ S, b y i)
    (ca : cost a A ≤ A.card * K_A) (cb : cost b B ≤ B.card * K_B)
    (diff : (A.card:ℝ)*B.card*η ≤
      (∑ x ∈ A, L x) * B.card - A.card * (∑ y ∈ B, U y))
    (hD : 0 ≤ D) (edges : ∀ i, meanAbsIncr F i ≤ 4 * D) :
    2 * (A.card:ℝ) * B.card * η^3 ≤ 27 * (Fintype.card (Cube ι):ℝ)^2 * D * K_A * K_B := by
  let w := price a A K_B η
  let lower (x : Cube ι) := if x ∈ A then L x else 0
  let upper (y : Cube ι) := if y ∈ B then U y else 1
  have hw (i : ι) : 0 ≤ w i := by
    have hc : 0 ≤ ∑ x ∈ A, a x i := sum_nonneg fun _ _ => ha _ _
    unfold w price
    positivity
  have q₁ (x : Cube ι) (S : Finset ι) :
      lower x - ∑ i ∈ S, a x i ≤ F (flipSet x S) := by
    by_cases hx : x ∈ A
    · simpa [lower,hx] using hl x hx S
    · rw [show lower x = 0 from ite_eq_right hx]
      exact (sub_nonpos.mpr (sum_nonneg fun i _ => ha _ i)).trans (rangeF _).1
  have q₂ (y : Cube ι) (S : Finset ι) :
      F (flipSet y S) ≤ upper y + ∑ i ∈ S, b y i := by
    by_cases hy : y ∈ B
    · simpa [upper,hy] using hu y hy S
    · rw [show upper y = 1 from ite_eq_right hy]
      exact (rangeF _).2.trans (le_add_of_nonneg_right (sum_nonneg fun i _ => hb _ i))
  have q₃ : (A.card:ℝ)*B.card*η ≤
      (∑ x ∈ A, lower x) * B.card - A.card * (∑ y ∈ B, upper y) := by
    have h₁ : ∑ x ∈ A, lower x = ∑ x ∈ A, L x := sum_congr rfl fun x hx => ite_eq_left hx
    have h₂ : ∑ y ∈ B, upper y = ∑ y ∈ B, U y := sum_congr rfl fun y hy => ite_eq_left hy
    rwa [h₁,h₂]
  let N := (Fintype.card (Cube ι) : ℝ)
  have hN : N = 2 ^ Fintype.card ι := by
    unfold N Cube
    simp
  have ht (i : ι) : ∑ x, |F x - F (flipSet x {i})| ≤ 4 * D * N := by
    rw [hN]
    exact (div_le_iff₀ (by positivity)).mp (edges i)
  have en := price_bound F lower upper a b ha hb q₁ q₂ w hw D ht
  have low := supported lower upper a b w A B hη q₃ (cost_charge a b A B hA hK hη hb cb)
  have h₁ := mul_le_mul_of_nonneg_left (low.trans en) hη.le
  have h₂ := mul_le_mul_of_nonneg_left (price_sum a A hA hK hη ca)
    (show 0 ≤ 2 * N^2 * D by positivity)
  change 2 * (A.card:ℝ) * B.card * η^3 ≤ 27 * N^2 * D * K_A * K_B
  unfold w at h₁
  unfold N at *
  linarith only [h₁,h₂]

end RefusalAA
