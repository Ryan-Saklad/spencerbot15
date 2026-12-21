import External.Influence.Faces

/-!
Represent a random face by two ordered endpoint files and a mask. Each
mixed file chooses one endpoint value per bit. Even an equal endpoint bit
is assigned a mask coordinate. It then contributes zero to the edge sum.
-/
open AaronsonAmbainis Finset
noncomputable section
namespace RefusalAA
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Pair (ι : Type) := Cube ι × Cube ι

def pick (u : Cube ι) (p : Pair ι) : Cube ι :=
  fun i => if u i then p.2 i else p.1 i

def permute (u : Cube ι) : Equiv.Perm (Pair ι) where
  toFun p := (pick u p, pick (antipode u) p)
  invFun p := (pick u p, pick (antipode u) p)
  left_inv p := by
    apply Prod.ext <;> funext i <;> cases h : u i <;> simp [pick,antipode,h]
  right_inv p := by
    apply Prod.ext <;> funext i <;> cases h : u i <;> simp [pick,antipode,h]

def toggle (i : ι) : Equiv.Perm (Cube ι) where
  toFun x := flipSet x {i}
  invFun x := flipSet x {i}
  left_inv x := by funext j; by_cases h : j=i <;> simp [flipSet,h]
  right_inv x := by funext j; by_cases h : j=i <;> simp [flipSet,h]

omit [Fintype ι] in
theorem masked (p : Pair ι) (z : Cube ι) (S : Finset ι) :
    ∃ T ⊆ S, pick (flipSet z S) p = flipSet (pick z p) T := by
  refine ⟨S.filter fun i => p.1 i ≠ p.2 i,filter_subset _ _,?_⟩
  funext i
  by_cases e : p.1 i = p.2 i <;> by_cases h : i ∈ S <;> cases hz : z i <;>
    cases a : p.1 i <;> cases b : p.2 i <;> simp_all [pick,flipSet]

omit [Fintype ι] in
theorem masked_single (p : Pair ι) (u : Cube ι) (i : ι) :
    pick (flipSet u {i}) p =
      if pick u p i = pick (antipode u) p i then pick u p else flipSet (pick u p) {i} := by
  funext j
  by_cases eq : j=i
  · subst j
    cases h : u i <;> cases a : p.1 i <;> cases b : p.2 i <;>
      simp [pick,flipSet,antipode,h,a,b]
  · split <;> simp [pick,flipSet,eq]

theorem one_bit (x : Cube ι) (i : ι) (v : ℝ) :
    (∑ y : Cube ι, if x i = y i then 0 else v) = Fintype.card (Cube ι) * v / 2 := by
  let f (y : Cube ι) : ℝ := if x i = y i then 0 else v
  have ht := Equiv.sum_comp (toggle i) f
  have h : (∑ y, f (toggle i y)) + ∑ y, f y = Fintype.card (Cube ι) * v := by
    rw [← sum_add_distrib]
    have hc (y : Cube ι) : f (toggle i y)+f y=v := by
      change f (flipSet y {i}) + f y = v
      cases hx : x i <;> cases hy : y i <;> simp [f,flipSet,hx,hy]
    simp [hc]
  rw [ht] at h
  change (∑ y, f y) = _
  linarith

theorem positive_half (F : Cube ι → ℝ) (i : ι) :
    (∑ x, max (F x - F (flipSet x {i})) 0) =
      (∑ x, |F x - F (flipSet x {i})|) / 2 := by
  let f (x : Cube ι) : ℝ := max (F x - F (flipSet x {i})) 0
  have ht := Equiv.sum_comp (toggle i) f
  have h : (∑ x, f (toggle i x)) + ∑ x, f x = ∑ x, |F x - F (flipSet x {i})| := by
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro x _
    have hflip : flipSet (flipSet x {i}) {i} = x := (toggle i).left_inv x
    change f (flipSet x {i}) + f x = _
    unfold f
    rw [hflip]
    rcases le_total (F x) (F (flipSet x {i})) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),
          abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),
          abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  rw [ht] at h
  change (∑ x, f x) = _
  linarith

theorem mask_change (F : Cube ι → ℝ) (i : ι) (z : Cube ι) :
    (∑ p : Pair ι, max (F (pick z p) - F (pick (flipSet z {i}) p)) 0) =
    Fintype.card (Cube ι) * (∑ x, |F x - F (flipSet x {i})|) / 4 := by
  let h (q : Pair ι) := if q.1 i = q.2 i then (0:ℝ) else max (F q.1 - F (flipSet q.1 {i})) 0
  calc
    _ = ∑ q, h q := by
      refine Fintype.sum_equiv (permute z) _ h ?_
      intro p
      change _ = h (pick z p,pick (antipode z) p)
      rw [masked_single]
      simp only [h]
      split <;> simp
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [h,one_bit]
      rw [← sum_div,← mul_sum, positive_half]
      ring

/-- A face with fixed endpoints. Both inequalities are needed only at
the smaller set of bits that actually change. -/
theorem fixed (F L U : Cube ι → ℝ) (a b : Cube ι → ι → ℝ)
    (ha : ∀ x i, 0 ≤ a x i) (hb : ∀ x i, 0 ≤ b x i)
    (hl : ∀ x S, L x - ∑ i ∈ S, a x i ≤ F (flipSet x S))
    (hu : ∀ y S, F (flipSet y S) ≤ U y + ∑ i ∈ S, b y i)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (p : Pair ι) :
    (∑ z, rise L U a b w (pick z p) (pick (antipode z) p)^2) ≤
      2 * ∑ i, w i * ∑ z, max (F (pick z p) - F (pick (flipSet z {i}) p)) 0 := by
  refine face (fun z => F (pick z p)) (fun z => L (pick z p)) (fun z => U (pick z p))
    (fun z => a (pick z p)) (fun z => b (pick z p)) (fun _ => ha _) ?_ ?_ w hw
  · intro x S
    obtain ⟨T,sub,h⟩ := masked p x S
    rw [h]
    exact le_trans (sub_le_sub_left (sum_le_sum_of_subset_of_nonneg
      (f:=a (pick x p)) sub (fun _ _ _ => ha _ _)) _) (hl _ T)
  · intro y S
    obtain ⟨T,sub,h⟩ := masked p y S
    rw [h]
    exact le_trans (hu _ T) (add_le_add_right
      (sum_le_sum_of_subset_of_nonneg (f:=b (pick y p)) sub (fun _ _ _ => hb _ _)) _)

/-- The two endpoints in this bound range independently over the cube. -/
theorem price_bound (F L U : Cube ι → ℝ) (a b : Cube ι → ι → ℝ)
    (ha : ∀ x i, 0 ≤ a x i) (hb : ∀ x i, 0 ≤ b x i)
    (hl : ∀ x S, L x - ∑ i ∈ S, a x i ≤ F (flipSet x S))
    (hu : ∀ y S, F (flipSet y S) ≤ U y + ∑ i ∈ S, b y i)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (D : ℝ) (hD : ∀ i, (∑ x, |F x - F (flipSet x {i})|) ≤ 4 * D * Fintype.card (Cube ι)) :
    (∑ x, ∑ y, rise L U a b w x y ^ 2) ≤
      2 * (Fintype.card (Cube ι) : ℝ)^2 * D * ∑ i, w i := by
  let N := (Fintype.card (Cube ι) : ℝ)
  have hp : 0 < N := by unfold N; positivity
  let Z (z : Cube ι) (p : Pair ι) :=
    rise L U a b w (pick z p) (pick (antipode z) p)^2
  let H (i : ι) (z : Cube ι) (p : Pair ι) :=
    max (F (pick z p) - F (pick (flipSet z {i}) p)) 0
  have hZ (z : Cube ι) :
      ∑ p, Z z p = ∑ x, ∑ y, rise L U a b w x y ^ 2 := by
    have t := Equiv.sum_comp (permute z) (fun p => rise L U a b w p.1 p.2 ^ 2)
    rw [Fintype.sum_prod_type (fun p : Pair ι => rise L U a b w p.1 p.2 ^ 2)] at t
    exact t
  have hH (i : ι) (z : Cube ι) : ∑ p, H i z p ≤ N^2 * D := by
    unfold H
    rw [mask_change]
    have := mul_le_mul_of_nonneg_left (hD i) hp.le
    unfold N at *
    linarith only [this]
  have step (i : ι) :
      (∑ p, w i * ∑ z, H i z p) ≤ w i * (N * (N^2 * D)) := by
    rw [← mul_sum, sum_comm]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    refine le_trans (sum_le_sum fun z _ => hH i z) ?_
    simp [N]
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ∑ p, ∑ z, Z z p := by
      conv_rhs => rw [sum_comm]
      simp only [hZ,sum_const,card_univ,nsmul_eq_mul,N]
    _ ≤ ∑ p, 2 * ∑ i, w i * ∑ z, H i z p :=
      sum_le_sum fun p _ => fixed F L U a b ha hb hl hu w hw p
    _ ≤ 2 * ∑ i, w i * (N * (N^2 * D)) := by
      rw [← mul_sum,sum_comm]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => step i) (by norm_num)
    _ = _ := by rw [← sum_mul]; unfold N; ring

end RefusalAA
