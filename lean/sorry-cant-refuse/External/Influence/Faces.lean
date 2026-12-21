import External.Influence.Layers
import AaronsonAmbainis.DetTheorem

/-!
The determinant input below is Turturean's Corollary 3.2. The threshold
construction adapts Sra's Lemma 2.3 to two distinct systems of certificates.
No degree bound on the function in the middle is used.
-/
open AaronsonAmbainis Finset Filter Topology
noncomputable section
namespace RefusalAA
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Prices of zero are harmless by continuity of the finite sums. -/
theorem free (g : Cube ι → Bool) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (W : Cube ι → Finset ι) (hW : ∀ x ∈ zone g, IsWing g x (W x))
    (d : Cube ι → ℝ)
    (hd : ∀ x ∈ zone g, ∀ G : Finset ι, Disjoint G (W x) →
      g (flipSet (antipode x) G) = true → d x ≤ ∑ i ∈ G, w i) :
    ∑ x ∈ zone g, d x ≤ ∑ i, w i * (bdry g i : ℝ) := by
  let f (t : ℝ) := ∑ i, (w i + t) * (bdry g i : ℝ)
  have cf : Continuous f := by unfold f; fun_prop
  have hh : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)) :=
    (cf.tendsto 0).mono_left nhdsWithin_le_nhds
  suffices (∑ x ∈ zone g, d x) ≤ f 0 by simpa [f] using this
  apply ge_of_tendsto hh
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  apply detInequality ι g (fun i => w i + t) (fun i => add_pos_of_nonneg_of_pos (hw i) ht') W hW d
  intro x hx G hG hf
  exact (hd x hx G hG hf).trans
    (sum_le_sum fun i _ => le_add_of_nonneg_right ht'.le)

def site (F : Cube ι → ℝ) (t : ℝ) (x : Cube ι) := decide (t < F x)

def priced (w : ι → ℝ) (b : Cube ι → ι → ℝ) (y : Cube ι) :=
  univ.filter fun i => w i < b y i

def charge (w : ι → ℝ) (a b : Cube ι → ι → ℝ) (x y : Cube ι) : ℝ :=
  ∑ i ∈ priced w b y, a x i

def rise (L U : Cube ι → ℝ) (a b : Cube ι → ι → ℝ) (w : ι → ℝ)
    (x y : Cube ι) : ℝ := max ((L x - charge w a b x y) - U y) 0

theorem floorBound (F L U : Cube ι → ℝ) (a b : Cube ι → ι → ℝ)
    (ha : ∀ x i, 0 ≤ a x i)
    (hl : ∀ x S, L x - ∑ i ∈ S, a x i ≤ F (flipSet x S))
    (hu : ∀ y S, F (flipSet y S) ≤ U y + ∑ i ∈ S, b y i)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (t : ℝ) :
    (∑ x, ramp (U (antipode x)) (L x - charge w a b x (antipode x)) t) ≤
      ∑ i, w i * ∑ x, step (F (flipSet x {i})) (F x) t := by
  let g := site F t
  let e (x : Cube ι) := L x - charge w a b x (antipode x)
  let W (x : Cube ι) := if t < e x then priced w b (antipode x) else ∅
  let d (x : Cube ι) := ramp (U (antipode x)) (e x) t
  have side (x : Cube ι) (S : Finset ι) (hs : S ⊆ priced w b (antipode x)) :
      e x ≤ F (flipSet x S) := by
    have hv := sum_le_sum_of_subset_of_nonneg (f:=a x) hs (fun i _ _ => ha x i)
    exact (sub_le_sub_left hv _).trans (hl x S)
  have wing : ∀ x ∈ zone g, IsWing g x (W x) := by
    intro x hx S hS
    by_cases ht : t < e x
    · rw [show W x = priced w b (antipode x) from ite_eq_left ht] at hS
      exact decide_eq_true (ht.trans_le (side x S hS))
    · rw [show W x = ∅ from ite_eq_right ht] at hS
      rw [subset_empty.mp hS,DetBij.flipSet_empty]
      exact (mem_filter.mp hx).2.1
  have hd : ∀ x ∈ zone g, ∀ G : Finset ι, Disjoint G (W x) →
      g (flipSet (antipode x) G) = true → d x ≤ ∑ i ∈ G, w i := by
    intro x _ G hn hit
    unfold d ramp
    by_cases ht : t ∈ Set.Ico (U (antipode x)) (e x)
    · rw [Set.indicator_of_mem ht]
      have hh : t < F (flipSet (antipode x) G) := of_decide_eq_true hit
      have hprice : ∑ i ∈ G, b (antipode x) i ≤ ∑ i ∈ G, w i := by
        apply sum_le_sum
        intro i hi
        by_contra! h
        have hxi : i ∈ W x := by
          rw [show W x = priced w b (antipode x) from ite_eq_left ht.2]
          exact mem_filter.mpr ⟨mem_univ _,h⟩
        exact disjoint_left.mp hn hi hxi
      exact (sub_le_iff_le_add'.mpr (hh.le.trans (hu _ G))).trans hprice
    · rw [Set.indicator_of_notMem ht]
      exact sum_nonneg fun i _ => hw i
  have outside : ∑ x ∈ zone g, d x = ∑ x, d x := by
    apply sum_subset (subset_univ _)
    intro x _ hx
    apply Set.indicator_of_notMem
    intro ht
    have hlx := side x ∅ (empty_subset _)
    rw [DetBij.flipSet_empty] at hlx
    have huy := hu (antipode x) ∅
    rw [DetBij.flipSet_empty,sum_empty,add_zero] at huy
    apply hx
    exact mem_filter.mpr ⟨mem_univ _,decide_eq_true (ht.2.trans_le hlx),
      decide_eq_false (not_lt.mpr (huy.trans ht.1))⟩
  have he (i : ι) : (bdry g i : ℝ) = ∑ x, step (F (flipSet x {i})) (F x) t := by
    unfold bdry
    rw [← sum_boole]
    apply sum_congr rfl
    intro x _
    simp [g,site,step,Set.indicator,Set.mem_Ico,and_comm]
  have hh := free g w hw W wing d hd
  rw [outside] at hh
  simp only [he] at hh
  exact hh

theorem face (F L U : Cube ι → ℝ) (a b : Cube ι → ι → ℝ)
    (ha : ∀ x i, 0 ≤ a x i)
    (hl : ∀ x S, L x - ∑ i ∈ S, a x i ≤ F (flipSet x S))
    (hu : ∀ y S, F (flipSet y S) ≤ U y + ∑ i ∈ S, b y i)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ x, rise L U a b w x (antipode x)^2) ≤
      2 * ∑ i, w i * ∑ x, max (F x - F (flipSet x {i})) 0 := by
  exact accumulate (fun x => U (antipode x))
    (fun x => L x - charge w a b x (antipode x))
    (fun i x => F (flipSet x {i})) (fun _ x => F x) w
    (floorBound F L U a b ha hl hu w hw)

end RefusalAA
