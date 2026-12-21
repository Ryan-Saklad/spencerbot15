import Referral.Selection

/-!
Attaining the full nonuniform proper-panel bound. A "fit" identifies a
face on which the certificate is tight. The recursive step pays for the
largest tolerance with an additional uniform layer of the parity law.
-/
namespace Referral.Tight
open Cube Panels Flow Envelope Star Selectors

variable {n k d : Nat}

theorem over_down (δ : Axis n → Rat) (s : Rat) :
    over (fun i => s-δ i/2) = n*s-over δ/2 := by
  induction n with
  | zero => simp only [over]; grind
  | succ n ih =>
    rw [over,over,ih (fun i => δ (.next i))]
    grind

theorem ideal_spoke {v : Rat} (δ : Axis n → Rat)
    (hs : 2*((n:Rat)-1)*v = over δ)
    (hδ : ∀ i, δ i ≤ 2*v) :
    ∃ u : File n → Rat, aligned u v ∧ u (emptyFile n) = v ∧
      (∀ i, along i u = δ i) ∧ safe δ u := by
  let w := fun i => v-δ i/2
  have hw (i : Axis n) : 0 ≤ w i := by
    have := hδ i
    unfold w
    grind
  have he : over w = v := by unfold w; rw [over_down]; grind
  refine ⟨spoke w,⟨fun x => (top _ hw x).1,?_,even _⟩,?_,?_,?_⟩
  · rw [mass,he]
  · rw [center,he]
  · intro i
    rw [rates _ hw,he]
    unfold w
    grind

  · apply spoke_safe w hw
    intro i
    rw [he]
    unfold w
    grind

def fit (k : Nat) : (d : Nat) → Rat → (Axis (k+d) → Rat) → Prop
  | 0,γ,δ => ∃ v : Rat, 2*((k:Rat)-1)*v = over δ ∧
                       v ≤ γ ∧ ∀ i, δ i ≤ 2*v
  | d+1,γ,δ => δ .first ≤ 2*γ ∧ fit k d (δ .first/2) (fun i => δ (.next i))

theorem fill (hk : 2 ≤ k) {γ : Rat} (δ : Axis (k+d) → Rat)
    (h : fit k d γ δ) :
    ∃ g : File (k+d) → Rat, aligned g γ ∧ (∀ i, along i g = δ i) ∧
      size (k+d)*g (emptyFile (k+d)) = 2*γ+budget k d δ ∧ safe δ g := by
  induction d generalizing γ with
  | zero =>
    rw [fit] at h
    obtain ⟨v,hs,hv,hw⟩ := h
    obtain ⟨u,hu,he,ha,hsafe⟩ := ideal_spoke δ hs hw
    obtain ⟨g,hg,hc,ht,t,eq⟩ := expand u (by omega) hu hv
    refine ⟨g,hg,fun i => (hc i).trans (ha i),?_,by rw [eq]; exact extend hsafe t⟩
    rw [ht,he,budget,← hs]
    have := congrArg (fun s => s*v) (ratio hk)
    grind
  | succ d ih =>
    rw [fit] at h
    obtain ⟨u,hu,he,ha,hsafe⟩ := ih _ h.2
    obtain ⟨h₁,h₂,h₃,h₄⟩ := embedding hu
    obtain ⟨g,hg,hc,ht,t,eq⟩ := expand (embed u) (by omega) h₁ (v:=γ) (by grind)
    refine ⟨g,hg,?_,?_,by rw [eq]; exact extend (lift hu hsafe) t⟩
    · intro i
      cases i with
      | first => rw [hc,h₂]; grind
      | next i => rw [hc,h₃,he]
    · change size (k+d+1)*g (emptyFile (k+d+1)) = _
      rw [ht,h₄,budget,size]
      grind

theorem sharp (hk : 2 ≤ k) {γ : Rat} (δ : Axis (k+d) → Rat)
    (h : fit k d γ δ) :
    ∃ f g : File (k+d) → Rat, valid f γ ∧ valid g γ ∧ g (emptyFile (k+d)) = 0 ∧
      (∀ i, omitTV i (difference f g) = δ i) ∧
      size (k+d)*(f (emptyFile (k+d))-g (emptyFile (k+d))) = 2*γ+budget k d δ ∧
      safe δ (twist (difference f g)) := by
  obtain ⟨u,hu,e,t,hsafe⟩ := fill hk _ h
  obtain ⟨f,g,z,q,a⟩ := realize _ hu
  exact ⟨_,_,f,g,q,fun i => (a i).trans (e i),by rw [z,q]; grind,by rw [untwist]; exact hsafe⟩

def sorted : {n : Nat} → (Axis n → Rat) → Prop
  | 0,_ => True
  | _+1,a => (∀ i, a (.next i) ≤ a .first) ∧ sorted (fun i => a (.next i))

def splitAt (δ : Axis n → Rat) (γ : Rat) : Prop :=
  ∃ k d, 2 ≤ k ∧ ∃ e : n = k+d, fit k d γ (e ▸ δ)

theorem choose (δ : Axis n → Rat) {γ : Rat}
    (hn : 2 ≤ n) (ordered : sorted δ) (pos : ∀ i, 0 ≤ δ i)
    (clip : ∀ i, δ i ≤ 2*γ) (h : over δ ≤ 2*((n:Rat)-1)*γ) : splitAt δ γ := by
  induction n generalizing γ with
  | zero => omega
  | succ n ih =>
    rw [sorted] at ordered
    have hp : 0 < (n:Rat) := Rat.natCast_pos.mpr (by omega)
    by_cases core : (n:Rat) * δ .first ≤ over δ
    · let v := over δ/(2*(n:Rat))
      have ht : 0 < 2*(n:Rat) := by grind
      have e : 2*(n:Rat)*v = over δ := by
        unfold v
        rw [Rat.mul_comm,Rat.div_mul_cancel (by grind)]
      refine ⟨n+1,0,hn,rfl,?_⟩
      rw [fit]
      refine ⟨v,by grind,?_,?_⟩
      · exact Rat.le_of_mul_le_mul_left (by grind) ht
      · have hb : δ .first ≤ 2*v := Rat.le_of_mul_le_mul_left (by grind) hp
        intro i
        cases i with
        | first => exact hb
        | next i => exact Rat.le_trans (ordered.1 i) hb
    · let t := fun i => δ (.next i)
      have nonneg : 0 ≤ over t := by
        have p : over (n:=n) (fun _ => 0) = 0 := by
          have e := over_add (n:=n) (fun _ => 0) (fun _ => 0)
          have a : (fun _ : Axis n => (0:Rat)+0) = fun _ => 0 := by funext; grind
          rw [a] at e
          grind
        have l := order_sum (n:=n) (fun _ => 0) t (fun _ => pos _)
        rw [p] at l
        exact l
      have erase : over δ = δ .first + over t := by rw [over]
      have hdim : 2 ≤ n := by
        apply Classical.byContradiction
        intro hbad
        have en : n=1 := by omega
        have cn : (n:Rat)=1 := by rw [en]; grind
        grind
      have small : over t ≤ 2*((n:Rat)-1)*(δ .first/2) := by grind
      have hclip (i : Axis n) : t i ≤ 2*(δ .first/2) := by
        have b : t i ≤ δ .first := ordered.1 i
        grind
      have hs := ih t hdim ordered.2 (fun _ => pos _) hclip small
      obtain ⟨k,d,hk,rfl,hfit⟩ := hs
      refine ⟨k,d+1,hk,rfl,?_⟩
      rw [fit]
      exact ⟨clip .first,hfit⟩

theorem cap (f g : File n → Rat) {γ : Rat} (hf : valid f γ) (hg : valid g γ) :
    f (emptyFile n)-g (emptyFile n) ≤ γ := by
  have h : ∀ x, atPoint (emptyFile n) (f (emptyFile n)) x ≤ f x := by
    intro x
    have := hf.1 x
    unfold atPoint
    grind
  have := Cube.compare h
  rw [total_point,hf.2] at this
  have := hg.1 (emptyFile n)
  grind

def addHead (w : Axis (n+1) → Rat) (t : Rat) : Axis (n+1) → Rat
  | .first => w .first+t
  | .next i => w (.next i)

theorem surplus (δ : Axis (n+1) → Rat) {γ : Rat}
    (clip : ∀ i, δ i ≤ 2*γ) (h : 2*(n:Rat)*γ ≤ over δ) :
    ∃ f g : File (n+1) → Rat, valid f γ ∧ valid g γ ∧
      g (emptyFile (n+1)) = 0 ∧ (∀ i, omitTV i (difference f g) ≤ δ i) ∧
      f (emptyFile (n+1)) = γ ∧ safe δ (twist (difference f g)) := by
  let w := fun i => γ-δ i/2
  let s := γ-over w
  let v := addHead w s
  have hs : 0 ≤ s := by
    unfold s w
    rw [over_down]
    grind
  have he : over v = γ := by
    unfold v s
    simp only [over,addHead]
    grind
  have bound (i : Axis (n+1)) : γ-δ i/2 ≤ v i := by
    cases i <;> simp only [v,w,addHead] <;> grind
  have hv (i : Axis (n+1)) : 0 ≤ v i := by
    have := bound i
    have := clip i
    grind
  have hu : aligned (spoke v) γ := ⟨fun x => (top _ hv x).1, by rw [mass,he],even _⟩
  obtain ⟨f,g,z,q,a⟩ := realize _ hu
  refine ⟨_,_,f,g,q,?_,by rw [z,center,he],?_⟩
  · intro i
    rw [a,rates _ hv,he]
    have := bound i
    grind
  · rw [untwist]
    apply spoke_safe v hv
    intro i
    rw [he]
    have := bound i
    grind

/-- Meet every linear test, in units where conditional masses sum to γ.
The axis order is loosest first, so the strictest k occupy the last k axes. -/
def belowAll (δ : Axis n → Rat) (γ z : Rat) : Prop :=
  z ≤ γ ∧ ∀ k d, 2 ≤ k → ∀ e : n=k+d,
    size n*z ≤ 2*γ+budget k d (e ▸ δ)

def possible (δ : Axis n → Rat) (γ z : Rat) : Prop :=
  ∃ f g : File n → Rat, valid f γ ∧ valid g γ ∧
     (∀ i, omitTV i (difference f g) ≤ δ i) ∧ z ≤ f (emptyFile n)-g (emptyFile n)

theorem necessary {δ : Axis n → Rat} {γ z : Rat} (h : possible δ γ z) :
    belowAll δ γ z := by
  obtain ⟨f,g,hf,hg,table,goal⟩ := h
  refine ⟨Rat.le_trans goal (cap _ _ hf hg),?_⟩
  rintro k d hk rfl
  have p : 0 ≤ size (k+d) := by
    have := large (k+d)
    have : 0 ≤ ((k+d:Nat):Rat) := Rat.natCast_nonneg
    grind
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left goal p) (upper hk _ _ hf hg δ table)

theorem sufficient (δ : Axis n → Rat) {γ z : Rat} (hn : 2 ≤ n)
    (order : sorted δ) (pos : ∀ i, 0 ≤ δ i) (clip : ∀ i, δ i ≤ 2*γ)
    (bounds : belowAll δ γ z) :
    ∃ f g : File n → Rat, valid f γ ∧ valid g γ ∧ g (emptyFile n) = 0 ∧
       (∀ i, omitTV i (difference f g) ≤ δ i) ∧ z ≤ f (emptyFile n) ∧
       safe δ (twist (difference f g)) := by
  by_cases h : over δ ≤ 2*((n:Rat)-1)*γ
  · obtain ⟨k,d,hk,rfl,fit⟩ := choose δ hn order pos clip h
    obtain ⟨f,g,hf,hg,zero,e,amount,hsafe⟩ := sharp (d:=d) hk δ fit
    have a : size (k+d)*z ≤ 2*γ+budget k d δ := bounds.2 k d hk rfl
    have p : 0 < size (k+d) := by
      have := large (k+d)
      have : 0 ≤ ((k+d:Nat):Rat) := Rat.natCast_nonneg
      grind
    refine ⟨f,g,hf,hg,zero,fun i => by rw [e i]; exact Rat.le_refl,?_,hsafe⟩
    rw [zero] at amount
    exact Rat.le_of_mul_le_mul_left (by grind) p
  · cases n with
    | zero => omega
    | succ n =>
      obtain ⟨f,g,hf,hg,zero,e,amount,hsafe⟩ := surplus δ clip (by grind)
      exact ⟨f,g,hf,hg,zero,e,by rw [amount]; exact bounds.1,hsafe⟩

/-- Characterization for every number of questions and every sorted list
of individual rational tolerances. The maximizing case can prevent every
direct completion. No restriction on the competitors beyond the audit. -/
theorem test (δ : Axis n → Rat) (γ z : Rat) (hn : 2 ≤ n)
    (order : sorted δ) (pos : ∀ i, 0 ≤ δ i) (clip : ∀ i, δ i ≤ 2*γ) :
    possible δ γ z ↔ belowAll δ γ z := by
  refine ⟨necessary,?_⟩
  intro h
  obtain ⟨f,g,hf,hg,zero,e,amount,_⟩ := sufficient δ hn order pos clip h
  exact ⟨f,g,hf,hg,e,by rw [zero]; grind⟩

/-- Allow the omission kernel to be any fractional perfect matching,
with independent choices for the two protected values. Even requiring zero
direct completions, the same half-spaces characterize attainable gains. -/
theorem adaptive (δ : Axis n → Rat) (γ z : Rat) (hn : 2 ≤ n)
    (order : sorted δ) (pos : ∀ i, 0 ≤ δ i) (clip : ∀ i, δ i ≤ 2*γ) :
    (∃ f g : File n → Rat, valid f γ ∧ valid g γ ∧
      g (emptyFile n) = 0 ∧ passes δ f g ∧ z ≤ f (emptyFile n)) ↔ belowAll δ γ z := by
  constructor
  · rintro ⟨f,g,a,b,zero,h,t⟩
    exact necessary ⟨f,g,a,b,fixed_pass h,by rw [zero]; grind⟩
  · intro h
    obtain ⟨f,g,a,b,zero,_,t,hp⟩ := sufficient δ hn order pos clip h
    exact ⟨f,g,a,b,zero,pass hp,t⟩

/-- Every legal adaptive decision tree is included. A static audit is the
tree that names the omitted grade before reading any ordinary answer. -/
theorem trees (δ : Axis n → Rat) (γ z : Rat) (hn : 2 ≤ n)
    (order : sorted δ) (pos : ∀ i, 0 ≤ δ i) (clip : ∀ i, δ i ≤ 2*γ) :
    (∃ f g : File n → Rat, valid f γ ∧ valid g γ ∧ g (emptyFile n) = 0 ∧
      Selection.allTrees δ (difference f g) ∧ z ≤ f (emptyFile n)) ↔
      belowAll δ γ z := by
  constructor
  · rintro ⟨f,g,a,b,zero,h,t⟩
    exact necessary ⟨f,g,a,b,Selection.static h,by rw [zero]; grind⟩
  · intro h
    obtain ⟨f,g,a,b,zero,hp,t⟩ := (adaptive δ γ z hn order pos clip).mpr h
    exact ⟨f,g,a,b,zero,Selection.audit hp,t⟩

end Referral.Tight
