import Referral.Envelope

/-!
Construct probability tables from nonnegative amplitudes on failure sets.
An amplitude goes in the first conditional law at even parity, and in the
second at odd parity. The elementary shapes are two-point distributions
on a coordinate and the full parity law on a face.
-/
namespace Referral.Star
open Cube Panels Flow Envelope

variable {n : Nat}

def aligned (u : File n → Rat) (γ : Rat) : Prop :=
  (∀ x, 0 ≤ u x) ∧ total u = 2*γ ∧ balance u = 0

def restrict (u : File n → Rat) (b : Bool) (x : File n) :=
  if odd x = b then u x else 0

theorem realize (u : File n → Rat) {γ : Rat} (hu : aligned u γ) :
    valid (restrict u false) γ ∧ valid (restrict u true) γ ∧
    restrict u false (emptyFile n) = u (emptyFile n) ∧
    restrict u true (emptyFile n) = 0 ∧
    ∀ i, omitTV i (difference (restrict u false) (restrict u true)) = along i u := by
  obtain ⟨nonneg,w,bal⟩ := hu
  have a : (fun x => restrict u false x + restrict u true x) = u := by
    funext x
    unfold restrict
    cases odd x <;> simp <;> grind
  have b : (fun x => restrict u false x + (-1)*restrict u true x) =
      fun x => sign (wt x)*u x := by
    funext x
    rw [sign_odd]
    unfold restrict
    cases odd x <;> simp <;> grind
  have t := congrArg total a
  have d := congrArg total b
  rw [total_plus,w] at t
  unfold balance at bal
  rw [total_plus,total_scale,bal] at d
  have p (c : Bool) (x : File n) : 0 ≤ restrict u c x := by
    have := nonneg x
    unfold restrict
    split <;> grind
  refine ⟨⟨p _,by grind⟩,⟨p _,by grind⟩,by simp [restrict,even_root],
    by simp [restrict,even_root],?_⟩
  intro i
  rw [as_edge]
  congr 1
  funext x
  unfold twist difference restrict
  cases odd x <;> simp <;> grind

def spike (u : File n → Rat) (x : File n) (t : Rat) (y : File n) :=
  u y + atPoint x t y

theorem bump (x : File n) {u : File n → Rat} {t : Rat}
    (high : ∀ z, u z ≤ u x) (ht : 0 ≤ t) (i : Axis n) :
    along i (spike u x t) = along i u+t := by
  induction x with
  | empty => cases i
  | @bit n b x ih =>
    have yes : sub b (spike u (.bit b x) t) = spike (sub b u) x t := by
      funext z
      simp [sub,spike,atPoint]
    have no : sub (!b) (spike u (.bit b x) t) = sub (!b) u := by
      funext z
      cases b <;> simp [sub,spike,atPoint] <;> grind
    have h : edge (spike (sub b u) x t) (sub (!b) u) =
        (fun z => edge (sub b u) (sub (!b) u) z + atPoint x t z) := by
      funext z
      have := high (.bit (!b) x)
      unfold edge Gate.mag spike atPoint sub
      by_cases e : z=x
      · subst z
        grind
      · grind
    have hh : ∀ z, sub b u z ≤ sub b u x := fun _ => high _
    cases i with
    | first =>
      rw [along,along]
      cases b <;> simp only [Bool.not_false,Bool.not_true] at h no
      · rw [yes,no,h,total_plus,total_point]
      · rw [yes,no,symmetry (sub false u) (spike _ x t),h,
          total_plus,total_point,symmetry (sub true u)]
    | next i =>
      rw [along,along]
      cases b
      · rw [yes,show sub true _ = _ from no,ih hh i]
        grind
      · rw [yes,show sub false _ = _ from no,ih hh i]
        grind

theorem point (x : File n) {t : Rat} (ht : 0 ≤ t) (i : Axis n) :
    along i (atPoint x t) = t := by
  have h := bump (u:=fun _ => 0) x (fun _ => Rat.le_refl) ht i
  have e : spike (fun _ => 0) x t = atPoint x t := by funext; unfold spike; grind
  rw [e,along_const] at h
  grind

def spoke : {n : Nat} → (Axis n → Rat) → File n → Rat
  | 0,_,_ => 0
  | k+1,w,.bit false x => spoke (fun i => w (.next i)) x + atPoint (emptyFile k) (w .first) x
  | k+1,w,.bit true x => atPoint (emptyFile k) (w .first) x

theorem spoke_base (w : Axis (n+1) → Rat) :
    sub false (spoke w) =
      spike (spoke (fun i => w (.next i))) (emptyFile n) (w .first) ∧
    sub true (spoke w) = atPoint (emptyFile n) (w .first) := by
  constructor <;> funext z <;> rfl

theorem center (w : Axis n → Rat) : spoke w (emptyFile n) = over w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [emptyFile,spoke,atPoint,ite_eq_left rfl,ih,over]
    grind

theorem top (w : Axis n → Rat) (hw : ∀ i, 0 ≤ w i) (x : File n) :
    0 ≤ spoke w x ∧ spoke w x ≤ spoke w (emptyFile n) := by
  induction x with
  | empty => simp [spoke,emptyFile]
  | @bit n b x ih =>
    have h := ih (fun i => w (.next i)) (fun i => hw _)
    have h₀ := hw .first
    cases b <;> simp only [spoke,emptyFile,atPoint] <;> grind

theorem mass (w : Axis n → Rat) : total (spoke w) = 2*over w := by
  induction n with
  | zero => rw [total,spoke,over]; grind
  | succ n ih =>
    rw [total,(spoke_base w).1,(spoke_base w).2,total_point,over]
    unfold spike
    rw [total_plus,total_point,ih]
    grind

theorem even (w : Axis n → Rat) : balance (spoke w) = 0 := by
  induction n with
  | zero => unfold balance; rw [total,wt,sign,spoke]; grind
  | succ n ih =>
    rw [split_balance,(spoke_base w).1,(spoke_base w).2]
    have add (f g : File n → Rat) :
        balance (fun z => f z+g z) = balance f+balance g := by
      have h : (fun z => sign (wt z)*(f z+g z)) =
          (fun z => sign (wt z)*f z+sign (wt z)*g z) := by funext; grind
      unfold balance
      rw [h,total_plus]
    unfold spike
    rw [add,ih]
    grind

theorem rates (w : Axis n → Rat) (hw : ∀ i, 0 ≤ w i) (i : Axis n) :
    along i (spoke w) = 2*(over w-w i) := by
  induction i with
  | @first n =>
    let v (i : Axis n) := w (.next i)
    have e : edge (spike (spoke v) (emptyFile n) (w .first))
        (atPoint (emptyFile n) (w .first)) = spoke v := by
      funext x
      have := (top v (fun _ => hw _) x).1
      unfold edge Gate.mag spike
      split <;> grind
    rw [along,(spoke_base w).1,(spoke_base w).2,e,mass,over]
    unfold v
    grind
  | @next n i ih =>
    have h := hw .first
    have h' (t : Axis n) := hw (.next t)
    rw [along,(spoke_base w).1,(spoke_base w).2,
      bump _ (fun x => (top _ h' x).2) h,point _ h,ih _ h',over]
    grind

theorem shift (u : File n → Rat) (t : Rat) (i : Axis n) :
    along i (fun x => u x+t) = along i u := by
  induction i with
  | first =>
    rw [along,along]
    congr 1
    funext z
    unfold edge sub Gate.mag
    grind
  | next i ih =>
    rw [along,along]
    change along i (fun x => sub false u x+t) + along i (fun x => sub true u x+t) = _
    rw [ih,ih]

theorem centered (u : File (n+1) → Rat) (t : Rat) :
    balance (fun x => u x+t) = balance u := by
  have add (f g : File (n+1) → Rat) :
      balance (fun z => f z+g z) = balance f+balance g := by
    have h : (fun z => sign (wt z)*(f z+g z)) =
        (fun z => sign (wt z)*f z+sign (wt z)*g z) := by funext; grind
    unfold balance
    rw [h,total_plus]
  rw [add u (fun _ => t),split_balance (fun _ => t)]
  change balance u+(balance (n:=n) (fun _ => t)-balance (n:=n) (fun _ => t))=balance u
  grind

theorem expand (u : File n → Rat) {γ v : Rat} (hn : 0 < n)
    (hu : aligned u γ) (hv : γ ≤ v) :
    ∃ g : File n → Rat, aligned g v ∧ (∀ i, along i g = along i u) ∧
      size n*g (emptyFile n) = size n*u (emptyFile n)+2*(v-γ) ∧
      ∃ t, g = fun x => u x+t := by
  let t := 2*(v-γ)/size n
  have sp : 0 < size n := by
    have := large n
    have : 0 ≤ (n:Rat) := Rat.natCast_nonneg
    grind
  have eq : size n*t=2*(v-γ) := by
    unfold t
    rw [Rat.mul_comm,Rat.div_mul_cancel (by grind)]
  have pos : 0 ≤ t := Rat.le_of_mul_le_mul_left (by grind) sp
  obtain ⟨h,z,b⟩ := hu
  refine ⟨fun x => u x+t,⟨?_,?_,?_⟩,shift u t,?_,t,rfl⟩
  · intro x
    have := h x
    grind
  · rw [total_plus,total_const,z]
    grind
  · cases n with
    | zero => omega
    | succ n => rw [centered,b]
  · grind

def embed (u : File n → Rat) : File (n+1) → Rat
  | .bit false x => u x
  | .bit true _ => 0

theorem embedding {u : File n → Rat} {γ : Rat} (hu : aligned u γ) :
    aligned (embed u) γ ∧ along .first (embed u) = 2*γ ∧
       (∀ i, along (.next i) (embed u) = along i u) ∧
       embed u (emptyFile (n+1)) = u (emptyFile n) := by
  have no : sub true (embed u) = (fun _ => 0) := by funext x; rfl
  have yes : sub false (embed u) = u := by funext x; rfl
  obtain ⟨h,z,b⟩ := hu
  refine ⟨⟨?_,?_,?_⟩,?_,?_,rfl⟩
  · intro x
    cases x with | bit v x =>
    cases v
    · exact h x
    · exact Rat.le_refl
  · rw [total,no,yes,total_const,z]
    grind
  · have h₀ : balance (n:=n) (fun _ => 0) = 0 := by
      unfold balance
      have e : (fun x : File n => sign (wt x)*0) = fun _ => 0 := by funext; grind
      rw [e,total_const]
      grind
    rw [split_balance,no,yes,h₀,b]
    grind
  · have e : edge u (fun _ => 0) = u := by
      funext x
      have := h x
      unfold edge Gate.mag
      grind
    rw [along,no,yes,e,z]
  · intro i
    rw [along,no,yes,along_const]
    grind

end Referral.Star
