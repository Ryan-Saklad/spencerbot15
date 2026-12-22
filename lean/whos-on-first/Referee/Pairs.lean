import Referee.Balance

/-! Classification of two-group blocks from the four membership cells. -/
namespace Referee.Pairs
open Referee.Balance

/-- The weights are positive, equal precisely at the same or complementary
sizes. The arithmetic uses a common integer scale throughout. -/
structure Pair (k : Int) (weight : Int → Int) where
  u : Int
  v : Int
  w : Int
  z : Int
  nonnegative : 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ z
  pop : u+v+w+z = k
  proper : 0 < v+z ∧ 0 < w+z ∧ 0 < u+w ∧ 0 < u+v
  distinct : 0 < v+w
  shift : Int

variable {k : Int} {weight : Int → Int}

def Pair.c (p : Pair k weight) := weight (p.v+p.z)
def Pair.d (p : Pair k weight) := weight (p.w+p.z)
def Pair.freq (p : Pair k weight) (t : Int) :=
  p.u*hit t p.shift + p.v*hit t (p.shift+p.c) +
  p.w*hit t (p.shift+p.d) + p.z*hit t (p.shift+p.c+p.d)

structure Weights (k : Int) (weight : Int → Int) : Prop where
  pos : ∀ r, 0 < r → r < k → 0 < weight r
  same : ∀ r s, 0 < r → r < k → 0 < s → s < k →
    (weight r = weight s ↔ r = s ∨ r+s = k)

theorem partners (p : Pair k weight) (sym : ∀ t, p.freq t = p.freq (-t))
    (t : Int) (h : 0 < p.freq t) :
    (0 < p.u ∧ -t = p.shift) ∨ (0 < p.v ∧ -t = p.shift+p.c) ∨
    (0 < p.w ∧ -t = p.shift+p.d) ∨ (0 < p.z ∧ -t = p.shift+p.c+p.d) := by
  rw [sym] at h
  unfold Pair.freq hit at h
  split at h <;> split at h <;> split at h <;> split at h <;> omega

theorem equal_weights (p : Pair k weight) (hwt : Weights k weight)
    (sym : ∀ t, p.freq t = p.freq (-t)) (none : p.freq 0 = 0) :
    p.c = p.d := by
  have hn := p.nonnegative
  have hp := p.proper
  have he := p.pop
  have hd := p.distinct
  have hc : 0 < p.c := hwt.pos _ (by omega) (by omega)
  have hd' : 0 < p.d := hwt.pos _ (by omega) (by omega)
  have hw : p.c = p.d ↔ p.v+p.z=p.w+p.z ∨ p.v+p.z+(p.w+p.z)=k :=
    hwt.same _ _ (by omega) (by omega) (by omega) (by omega)
  apply Classical.byContradiction
  intro hne
  have eu : p.freq p.shift = p.u := by
    unfold Pair.freq hit; split <;> split <;> split <;> split <;> omega
  have ev : p.freq (p.shift+p.c) = p.v := by
    unfold Pair.freq hit; split <;> split <;> split <;> split <;> omega
  have ew : p.freq (p.shift+p.d) = p.w := by
    unfold Pair.freq hit; split <;> split <;> split <;> split <;> omega
  have ez : p.freq (p.shift+p.c+p.d) = p.z := by
    unfold Pair.freq hit; split <;> split <;> split <;> split <;> omega
  have nu : p.shift = 0 → p.u = 0 := by intro h; rw [h] at eu; omega
  have nv : p.shift+p.c = 0 → p.v = 0 := by intro h; rw [h] at ev; omega
  have nw : p.shift+p.d = 0 → p.w = 0 := by intro h; rw [h] at ew; omega
  have nz : p.shift+p.c+p.d = 0 → p.z = 0 := by intro h; rw [h] at ez; omega
  have pu := fun hh : 0 < p.u => partners p sym p.shift (by omega)
  have pv := fun hh : 0 < p.v => partners p sym (p.shift+p.c) (by omega)
  have pw := fun hh : 0 < p.w => partners p sym (p.shift+p.d) (by omega)
  have pz := fun hh : 0 < p.z => partners p sym (p.shift+p.c+p.d) (by omega)
  have eq : -p.shift = p.shift+p.c+p.d := by omega
  have e := sym p.shift
  rw [eu,eq,ez] at e
  omega

set_option maxHeartbeats 950000 in
theorem classified {a : Int} (hk : k = 4*a) (p : Pair k weight) (hwt : Weights k weight)
    (sym : ∀ t, p.freq t = p.freq (-t)) (none : p.freq 0 = 0) :
    ((p.z = 0 ∧ p.v = a ∧ p.w = a ∧ p.u = 2*a) ∨
     (p.u = 0 ∧ p.v = a ∧ p.w = a ∧ p.z = 2*a)) ∧
    (∀ t, 0 < p.freq t → 2*t = weight a ∨ 2*t = -weight a) := by
  have hn := p.nonnegative
  have hp := p.proper
  have he := p.pop
  have hd := p.distinct
  have hc : 0 < p.c := hwt.pos _ (by omega) (by omega)
  have hcd := equal_weights p hwt sym none
  have hw : p.v+p.z=p.w+p.z ∨ p.v+p.z+(p.w+p.z)=k :=
    (hwt.same _ _ (by omega) (by omega) (by omega) (by omega)).mp hcd
  have eu : p.freq p.shift = p.u := by
    unfold Pair.freq hit; rw [← hcd]; split <;> split <;> split <;> omega
  have ev : p.freq (p.shift+p.c) = p.v+p.w := by
    unfold Pair.freq hit; rw [← hcd]; split <;> split <;> split <;> omega
  have ez : p.freq (p.shift+p.c+p.d) = p.z := by
    unfold Pair.freq hit; rw [← hcd]; split <;> split <;> split <;> omega
  have nu : p.shift = 0 → p.u = 0 := by intro h; rw [h] at eu; omega
  have nz : p.shift+p.c+p.d = 0 → p.z = 0 := by intro h; rw [h] at ez; omega
  have nv : p.shift+p.c ≠ 0 := by intro h; rw [h] at ev; omega
  have pu := fun hh : 0 < p.u => partners p sym p.shift (by omega)
  have pv := partners p sym (p.shift+p.c) (by omega)
  have pz := fun hh : 0 < p.z => partners p sym (p.shift+p.c+p.d) (by omega)
  have em := sym (p.shift+p.c)
  have cases : (p.z = 0 ∧ p.v = a ∧ p.w = a ∧ p.u = 2*a ∧
        -(p.shift+p.c) = p.shift) ∨
      (p.u = 0 ∧ p.v = a ∧ p.w = a ∧ p.z = 2*a ∧
        -(p.shift+p.c) = p.shift+p.c+p.d) := by
    by_cases h : -(p.shift+p.c) = p.shift
    · rw [ev,h,eu] at em
      clear pu pv
      have hz : p.z = 0 := by
        apply Classical.byContradiction
        intro hnz
        have := pz (by omega)
        clear pz hw
        omega
      clear pz
      left; omega
    · have hprime : -(p.shift+p.c) = p.shift+p.c+p.d := by clear pu pz hw; omega
      rw [ev,hprime,ez] at em
      clear pz pv
      have hu : p.u = 0 := by
        apply Classical.byContradiction
        intro hnu
        have := pu (by omega)
        clear pu hw
        omega
      clear pu
      right; omega
  clear pv pu pz hw
  have eq : p.c = weight a :=
    (hwt.same _ _ (by omega) (by omega) (by omega) (by omega)).mpr (by omega)
  refine ⟨by omega,?_⟩
  intro t ht
  have := partners p sym t ht
  omega

/-- Four membership counts are sufficient for computing the step histogram. -/
def flag (b : Bool) : Int := if b then 1 else 0

theorem freq_of_cells {A : Type} (xs : List A) (p : Pair k weight)
    (left right : A → Bool) (d : A → Int)
    (hu : total xs (fun x => flag (!left x && !right x)) = p.u)
    (hv : total xs (fun x => flag (left x && !right x)) = p.v)
    (hw : total xs (fun x => flag (!left x && right x)) = p.w)
    (hz : total xs (fun x => flag (left x && right x)) = p.z)
    (step : ∀ x ∈ xs, d x = p.shift + p.c*flag (left x) + p.d*flag (right x))
    (t : Int) : total xs (fun x => hit t (d x)) = p.freq t := by
  have e := total_congr xs (f:=fun x => hit t (d x))
    (g:=fun x => hit t p.shift * flag (!left x && !right x) +
      hit t (p.shift+p.c) * flag (left x && !right x) +
      hit t (p.shift+p.d) * flag (!left x && right x) +
      hit t (p.shift+p.c+p.d) * flag (left x && right x)) (by
      intro x hx
      rw [step x hx]
      cases left x <;> cases right x <;> simp [flag])
  rw [e,total_add,total_add,total_add,total_scale,total_scale,total_scale,total_scale,
    hu,hv,hw,hz]
  unfold Pair.freq
  grind

end Referee.Pairs
