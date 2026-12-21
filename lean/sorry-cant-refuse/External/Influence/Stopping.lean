import External.Influence.Rows
import External.Influence.Bracket

/-!
Families of truncated decisions. The true and false events by time h are
both measured in the query model from Oracles. A single eventual refusal
probability lies between the resulting bounds for every h. Finite mean
is the summability of the survival probabilities, as for any nonnegative
integer-valued cost. Only measurements of terminal events are charged.
-/
open AaronsonAmbainis Finset
noncomputable section
namespace RefusalAA

structure Process (ι E : Type) [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  F : Cube ι → ℝ
  test : (h : ℕ) → Bool → Trial ι E h
  lower : ∀ h x, (test h true).reply x ≤ F x
  upper : ∀ h x, (test h false).reply x ≤ 1 - F x
  cumulative : ∀ d x, Monotone (fun h => (test h d).reply x)
  account : ∀ h d x j, j < h → ‖(test h d).live x j‖^2 =
    1 - (test j true).reply x - (test j false).reply x
  finite_mean : ∀ x, Summable (fun j => 1 - (test j true).reply x - (test j false).reply x)

namespace Process
variable {ι E : Type} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (P : Process ι E)

def tail (x : Cube ι) (j : ℕ) : ℝ :=
  1 - (P.test j true).reply x - (P.test j false).reply x

def queries (x : Cube ι) : ℝ := ∑' j, P.tail x j

theorem prob (x : Cube ι) : P.F x ∈ Set.Icc (0:ℝ) 1 := by
  have h₁ := (P.test 0 true).in_unit_interval x
  have h₂ := (P.test 0 false).in_unit_interval x
  exact ⟨h₁.1.trans (P.lower 0 x),by linarith [h₂.1,P.upper 0 x]⟩

theorem tail_pos (x : Cube ι) (j : ℕ) : 0 ≤ P.tail x j := by
  unfold tail
  linarith only [P.lower j x,P.upper j x]

theorem decreases (x : Cube ι) : Antitone (P.tail x) := by
  intro j k hk
  unfold tail
  exact sub_le_sub (sub_le_sub_left (P.cumulative true x hk) _) (P.cumulative false x hk)

theorem price (x : Cube ι) (h : ℕ) (d : Bool) :
    (P.test h d).expected x ≤ P.queries x := by
  unfold Trial.expected
  calc
    _ = ∑ j ∈ range h, P.tail x j :=
      sum_congr rfl fun j hj => P.account h d x j (mem_range.mp hj)
    _ ≤ _ := Summable.sum_le_tsum _ (fun j _ => P.tail_pos x j) (P.finite_mean x)

theorem remaining (x : Cube ι) (h : ℕ) :
    ((h:ℝ)+1)*P.tail x h ≤ P.queries x := by
  calc
    _ = ∑ _j ∈ range (h+1), P.tail x h := by simp
    _ ≤ ∑ j ∈ range (h+1), P.tail x j :=
      sum_le_sum fun j hj => P.decreases x (Nat.le_of_lt_succ (mem_range.mp hj))
    _ ≤ _ := Summable.sum_le_tsum _ (fun j _ => P.tail_pos x j) (P.finite_mean x)

def cutoff (q g : ℝ) := ⌊5*q/g⌋₊

theorem mean_tail (A : Finset (Cube ι)) {q g : ℝ} (hg : 0 < g)
    (m : ∑ x ∈ A, P.queries x ≤ A.card * q) :
    ∑ x ∈ A, P.tail x (cutoff q g) ≤ A.card * g / 5 := by
  let h := cutoff q g
  have ml := (div_lt_iff₀ hg).mp (Nat.lt_floor_add_one (5*q/g))
  apply le_of_mul_le_mul_left _ (show 0 < (h:ℝ)+1 by positivity)
  rw [mul_sum]
  apply (sum_le_sum fun x _ => P.remaining x h).trans
  have mh : 5 * q ≤ ((h:ℝ)+1)*g := ml.le
  refine m.trans ?_
  linarith only [mul_le_mul_of_nonneg_left mh (show 0 ≤ (A.card:ℝ) by positivity)]

variable [Fintype ι]

theorem mean_bill (A : Finset (Cube ι)) {q g : ℝ} (hq : 0 < q) (hg : 0 < g)
    (m : ∑ x ∈ A, P.queries x ≤ A.card * q) (d : Bool) :
    cost (P.test (cutoff q g) d).bill A ≤ A.card * (20*q^2/g) := by
  let h := cutoff q g
  let T := P.test h d
  have hh : (h:ℝ)*g ≤ 5*q := (le_div_iff₀ hg).mp (Nat.floor_le (by positivity))
  calc
    _ ≤ ∑ x ∈ A, 4*(h:ℝ)*P.queries x := sum_le_sum fun x _ =>
      (T.total_bill x univ).trans (mul_le_mul_of_nonneg_left (P.price x h d) (by positivity))
    _ = 4*(h:ℝ)*∑ x ∈ A, P.queries x := (mul_sum _ _ _).symm
    _ ≤ 4*(h:ℝ)*(A.card*q) := mul_le_mul_of_nonneg_left m (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc,le_div_iff₀ hg]
      linarith only [mul_le_mul_of_nonneg_right hh
        (show 0 ≤ 4*(A.card:ℝ)*q by positivity)]

/-- An explicit dimension-free discrepancy bound from group-conditional
mean query costs. The two groups may even overlap. We state the comparison
with denominators cleared; p_A = #A/N and p_B = #B/N. -/
theorem missing_grade (A B : Finset (Cube ι)) {qA qB g D : ℝ}
    (hA : 0 < (A.card : ℝ)) (hqa : 0 < qA) (hqb : 0 < qB)
    (ca : ∑ x ∈ A, P.queries x ≤ A.card * qA)
    (cb : ∑ y ∈ B, P.queries y ≤ B.card * qB)
    (hg : 0 < g) (gap : (A.card:ℝ)*B.card*g ≤
      (∑ x ∈ A, P.F x) * B.card - A.card * (∑ y ∈ B, P.F y))
    (hD : 0 ≤ D) (audit : ∀ i, meanAbsIncr P.F i ≤ 4 * D) :
    (A.card:ℝ) * B.card * g^5 ≤
      25000 * (Fintype.card (Cube ι) : ℝ)^2 * D * qA^2 * qB^2 := by
  let s := cutoff qA g
  let t := cutoff qB g
  let L := P.test s true
  let H := P.test t false
  let U (y : Cube ι) := 1 - H.reply y
  have lo (x : Cube ι) : P.F x - P.tail x s ≤ L.reply x := by
    unfold tail L
    linarith only [P.upper s x]
  have hi (y : Cube ι) : U y ≤ P.F y + P.tail y t := by
    unfold U H tail
    linarith only [P.lower t y]
  have hl (x : Cube ι) (_ : x ∈ A) (S : Finset ι) :
      L.reply x - ∑ i ∈ S, L.bill x i ≤ P.F (flipSet x S) :=
    (sub_le_comm.mp (abs_le.mp (L.certificate x S)).2).trans (P.lower s _)
  have hu (y : Cube ι) (_ : y ∈ B) (S : Finset ι) :
      P.F (flipSet y S) ≤ U y + ∑ i ∈ S, H.bill y i := by
    unfold U
    have e : H.reply (flipSet y S) ≤ 1 - P.F (flipSet y S) := P.upper t _
    linarith only [e,(abs_le.mp (H.certificate y S)).2]
  have ha : (∑ x ∈ A, P.F x) - A.card*g/5 ≤ ∑ x ∈ A, L.reply x := by
    have t₁ := sum_le_sum (s:=A) fun x _ => lo x
    rw [sum_sub_distrib] at t₁
    exact (sub_le_sub_left (P.mean_tail A hg ca) _).trans t₁
  have hb : (∑ y ∈ B, U y) ≤ (∑ y ∈ B, P.F y) + B.card*g/5 := by
    have t₁ := sum_le_sum (s:=B) fun y _ => hi y
    rw [sum_add_distrib] at t₁
    exact t₁.trans (add_le_add le_rfl (P.mean_tail B hg cb))
  have diff : (A.card:ℝ)*B.card*(3*g/5) ≤
      (∑ x ∈ A, L.reply x) * B.card - A.card * (∑ y ∈ B, U y) := by
    linarith only [gap,mul_le_mul_of_nonneg_right ha (show 0 ≤ (B.card:ℝ) by positivity),
      mul_le_mul_of_nonneg_left hb hA.le]
  have br := brackets P.F L.reply U L.bill H.bill A B
    (η:=3*g/5) (K_A:=20*qA^2/g) (K_B:=20*qB^2/g) hA (by positivity)
    (by positivity) P.prob L.bill_nonnegative H.bill_nonnegative hl hu
    (P.mean_bill A hqa hg ca true) (P.mean_bill B hqb hg cb false) diff hD audit
  field_simp at br
  linarith only [br]

end Process
namespace Process
variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (P : Process ι E)

/-- Largest observed coordinate discrepancy, in the parity convention. -/
def drift (i : ι) : ℝ := meanAbsIncr P.F i / 4

theorem a_panel [Nonempty ι] (A B : Finset (Cube ι)) {qA qB g : ℝ}
    (hA : 0 < (A.card : ℝ)) (hqa : 0 < qA) (hqb : 0 < qB)
    (ca : ∑ x ∈ A, P.queries x ≤ A.card * qA)
    (cb : ∑ y ∈ B, P.queries y ≤ B.card * qB)
    (hg : 0 < g) (gap : (A.card:ℝ)*B.card*g ≤
      (∑ x ∈ A, P.F x) * B.card - A.card * (∑ y ∈ B, P.F y)) :
    ∃ i, (A.card:ℝ) * B.card * g^5 ≤
      25000 * (Fintype.card (Cube ι) : ℝ)^2 * P.drift i * qA^2 * qB^2 := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image P.drift univ_nonempty
  refine ⟨i,P.missing_grade A B hA hqa hqb ca cb hg gap ?_ ?_⟩
  · unfold drift meanAbsIncr
    positivity
  · intro j
    have h := hi j (mem_univ j)
    unfold drift at *
    linarith only [h]

theorem half [Nonempty ι] (A B : Finset (Cube ι)) {qA qB q : ℝ}
    (hqa : 0 < qA) (hqb : 0 < qB)
    (ha : 2 * A.card = Fintype.card (Cube ι))
    (hb : 2 * B.card = Fintype.card (Cube ι))
    (ca : ∑ x ∈ A, P.queries x ≤ A.card * qA)
    (cb : ∑ y ∈ B, P.queries y ≤ B.card * qB)
    (total : qA + qB ≤ 2*q)
    (left : ∑ x ∈ A, P.F x = A.card / (2:ℝ)) (right : ∑ y ∈ B, P.F y = 0) :
    ∃ i, 1 ≤ 3200000 * P.drift i * q^4 := by
  have pa : 2 * (A.card:ℝ) = Fintype.card (Cube ι) := by exact_mod_cast ha
  have pb : 2 * (B.card:ℝ) = Fintype.card (Cube ι) := by exact_mod_cast hb
  have pos : 0 < (Fintype.card (Cube ι):ℝ) := by positivity
  obtain ⟨i,h⟩ := P.a_panel A B (g:=1/2) (by linarith) hqa hqb ca cb (by norm_num) (by
    rw [left,right]
    exact le_of_eq (by ring))
  have low : 1 ≤ 3200000 * P.drift i * qA^2 * qB^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos pos)
    have he : 4 * (A.card:ℝ) * B.card = (Fintype.card (Cube ι):ℝ)^2 := by
      calc
        _ = (2 * (A.card:ℝ)) * (2 * B.card) := by ring
        _ = _ := by rw [pa,pb]; ring
    linarith only [h,he]
  have hp : qA*qB ≤ q^2 := by
    nlinarith [sq_nonneg (qA-qB),sq_nonneg (2*q-(qA+qB)),
      mul_le_mul_of_nonneg_left total (show 0 ≤ 2*q+(qA+qB) by linarith)]
  have hp' := pow_le_pow_left₀ (by positivity) hp 2
  have hv : 0 ≤ 3200000 * P.drift i := by unfold drift meanAbsIncr; positivity
  refine ⟨i,low.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hp' hv]

end Process

end RefusalAA
