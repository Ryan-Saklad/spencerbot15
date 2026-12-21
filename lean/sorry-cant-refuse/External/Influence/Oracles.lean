import AaronsonAmbainis.Defs

/-!
A stopped bit-query experiment. The Hilbert space is real; a complex
circuit may be read on its underlying real inner product space. A change
of input is a sign flip on the negative eigenspaces of the target X
operator, one orthogonal space for each active address. All branch
registers and workspace are included in E.

No runtime of a classical implementation is ascribed to a quantum query.
-/
open AaronsonAmbainis Finset
open scoped RealInnerProductSpace
noncomputable section
namespace RefusalAA

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal address projections. Different times may use different
decompositions of the ambient space. -/
structure Addresses (ι E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  P : ι → E →ₗ[ℝ] E
  twice : ∀ i v, P i (P i v) = P i v
  symm : ∀ i v w, ⟪P i v,w⟫ = ⟪v,P i w⟫
  apart : ∀ i j, i ≠ j → ∀ v w, ⟪P i v,P j w⟫ = 0

namespace Addresses
variable (A : Addresses ι E)

def part (S : Finset ι) (v : E) := ∑ i ∈ S, A.P i v

theorem move (S : Finset ι) (v w : E) : ⟪A.part S v,w⟫ = ⟪v,A.part S w⟫ := by
  simp only [part,sum_inner,inner_sum,A.symm]

theorem orth (S : Finset ι) (v w : E) :
    ⟪A.part S v,A.part S w⟫ = ⟪A.part S v,w⟫ := by
  unfold part
  rw [sum_inner,sum_inner]
  apply sum_congr rfl
  intro i hi
  rw [inner_sum, sum_eq_single_of_mem i hi]
  · rw [A.symm,A.twice,A.symm]
  · intro j _ hji
    exact A.apart i j (Ne.symm hji) v w

theorem energy (S : Finset ι) (v : E) :
    ‖A.part S v‖^2 = ∑ i ∈ S, ‖A.P i v‖^2 := by
  rw [← real_inner_self_eq_norm_sq,A.orth]
  unfold part
  rw [sum_inner]
  apply sum_congr rfl
  intro i _
  rw [← real_inner_self_eq_norm_sq,A.symm i v (A.P i v),A.twice,A.symm]

theorem control (S : Finset ι) (v : E) :
    ∑ i ∈ S, ‖A.P i v‖^2 ≤ ‖v‖^2 := by
  have t := (le_abs_self _).trans (abs_real_inner_le_norm (A.part S v) v)
  rw [← A.orth,real_inner_self_eq_norm_sq] at t
  rw [← A.energy]
  nlinarith only [t,sq_nonneg (‖A.part S v‖-‖v‖)]

end Addresses

/-- Unitary query steps. The intervening input-independent operations
can be included in the isometry following each oracle. -/
structure Circuit (ι E : Type) [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  init : E
  norm_init : ‖init‖ = 1
  addresses : ℕ → Addresses ι E
  op : ℕ → Cube ι → E ≃ₗᵢ[ℝ] E
  phase : ∀ j x S v, op j (flipSet x S) v = op j x (v - (2:ℝ) • (addresses j).part S v)

variable [DecidableEq ι]
namespace Circuit
variable (C : Circuit ι E)

def compose (x : Cube ι) : ℕ → E ≃ₗᵢ[ℝ] E
  | 0 => LinearIsometryEquiv.refl ℝ E
  | n+1 => (compose x n).trans (C.op n x)

def state (x : Cube ι) (j : ℕ) := C.compose x j C.init

def rest (x : Cube ι) (h j : ℕ) := (C.compose x j).symm.trans (C.compose x h)

theorem initial (x : Cube ι) : C.state x 0 = C.init := rfl

theorem unit (x : Cube ι) (j : ℕ) : ‖C.state x j‖ = 1 := by
  simp [state,C.norm_init]

theorem next (x : Cube ι) (j : ℕ) : C.state x (j+1) = C.op j x (C.state x j) := rfl

theorem complete (x : Cube ι) (h j : ℕ) : C.rest x h j (C.state x j) = C.state x h := by
  simp [rest,state]

theorem advance (x : Cube ι) (h j : ℕ) (u : E) :
    C.rest x h (j+1) (C.op j x u) = C.rest x h j u := by
  simp [rest,compose]

def amp (x : Cube ι) (S : Finset ι) (j : ℕ) :=
  ‖(C.addresses j).part S (C.state x j)‖

theorem change (x : Cube ι) (S : Finset ι) (t : ℕ) :
    ‖C.state (flipSet x S) t - C.state x t‖ ≤ 2 * ∑ j ∈ range t, C.amp x S j := by
  induction t with
  | zero => simp [initial]
  | succ t ih =>
    rw [C.next,C.next,sum_range_succ]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (C.op t (flipSet x S) (C.state x t)) _).trans ?_
    rw [← map_sub,LinearIsometryEquiv.norm_map,C.phase,← map_sub,LinearIsometryEquiv.norm_map,
      sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul]
    norm_num
    unfold amp at *
    linarith only [ih]

theorem hybrid (x : Cube ι) (S : Finset ι) (t : ℕ) :
    ‖C.state (flipSet x S) t - C.state x t‖^2 ≤
      4 * t * ∑ j ∈ range t, C.amp x S j ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (C.change x S t) 2
  have h' := sum_mul_sq_le_sq_mul_sq (range t) (fun _ => (1:ℝ)) (C.amp x S)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at h'
  linarith only [h,h']

end Circuit

/-- S is the centered output test. The live subspace contains the
query-address projections. The last condition expresses preservation of
earlier stopping histories by the output test, pulled back to time j.
It is automatic in a fixed-budget circuit by taking live = state. -/
structure Trial (ι E : Type) [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (h : ℕ) where
  C : Circuit ι E
  S : E →ₗ[ℝ] E
  symm : ∀ v w, ⟪S v,w⟫ = ⟪v,S w⟫
  contract : ∀ v, ‖S v‖ ≤ ‖v‖
  live : Cube ι → ℕ → E
  forward : ∀ x j, j < h → ∀ i,
    (C.addresses j).P i (C.state x j - live x j) = 0
  stopped : ∀ x j, j < h → ∀ i,
    (C.addresses j).P i ((C.rest x h j).symm
      (S (C.rest x h j (C.state x j - live x j)))) = 0

end RefusalAA
