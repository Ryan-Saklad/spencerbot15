import Std

/-!
Policies on a uniform unfinished parity. The next fresh bit may be whichever
one the gate chooses at this history. Its two possible values split the
remaining sign into the two continuations. A lottery samples two branches
with weights a,b and answers without reading otherwise.

'Run n s u v c' describes exactly the recursive accounting of a finite
rational lottery tree. s is the running sign, u is the mass of referrals
on would-fail answers, v the mass on would-pass answers, and c the
expected number of additional bits read.
-/
namespace Referral.Gate

def high : Nat → Bool → Rat
  | 0,s => if s then 1 else 0
  | _+1,_ => 1/2

inductive Run : Nat → Bool → Rat → Rat → Rat → Prop
  | blind (n : Nat) (s : Bool) (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1) :
      Run n s (p*(1-high n s)) (p*high n s) 0
  | read {n : Nat} {s : Bool} {u v c u' v' c' : Rat}
      (zero : Run n s u v c) (one : Run n (!s) u' v' c') :
      Run (n+1) s ((u+u')/2) ((v+v')/2) (1+(c+c')/2)
  | mix {n : Nat} {s : Bool} {u v c u' v' c' a b : Rat}
      (first : Run n s u v c) (second : Run n s u' v' c')
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) :
      Run n s (a*u+b*u') (a*v+b*v') (a*c+b*c')

variable {n : Nat} {s : Bool} {u v c : Rat}

theorem high_bounds (n : Nat) (s : Bool) : 0 ≤ high n s ∧ high n s ≤ 1 := by
  cases n <;> cases s <;> simp only [high] <;> grind

theorem halves (n : Nat) (s : Bool) : high n s + high n (!s) = 1 := by
  cases n <;> cases s <;> simp only [high] <;> grind

private theorem mix_upper {p q r a b : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) (hp : 0 ≤ p)
    (hq : q ≤ p) (hr : r ≤ p) : a*q+b*r ≤ p := by
  have h₁ := Rat.mul_le_mul_of_nonneg_left hq ha
  have h₂ := Rat.mul_le_mul_of_nonneg_left hr hb
  have h₃ := Rat.mul_le_mul_of_nonneg_right hs hp
  grind

theorem mass (h : Run n s u v c) :
    0 ≤ u ∧ u ≤ 1-high n s ∧ 0 ≤ v ∧ v ≤ high n s ∧ 0 ≤ c := by
  induction h with
  | blind n s p lo hi =>
    obtain ⟨a,b⟩ := high_bounds n s
    have hn : 0 ≤ 1-high n s := by grind
    have hp := Rat.mul_nonneg lo a
    have hq := Rat.mul_nonneg lo hn
    have hu := Rat.mul_le_mul_of_nonneg_right hi hn
    have hv := Rat.mul_le_mul_of_nonneg_right hi a
    grind
  | @read n s u v c x y z _ _ ih ih' =>
    have := halves n s
    simp only [high]
    grind
  | @mix n s u v c x y z a b _ _ ha hb hs ih ih' =>
    obtain ⟨i,j,k,l,g⟩ := ih
    obtain ⟨i',j',k',l',g'⟩ := ih'
    have h₁ := Rat.mul_nonneg ha i
    have h₂ := Rat.mul_nonneg hb i'
    have h₃ := Rat.mul_nonneg ha k
    have h₄ := Rat.mul_nonneg hb k'
    have h₅ := Rat.mul_nonneg ha g
    have h₆ := Rat.mul_nonneg hb g'
    have h₇ := mix_upper ha hb hs (Rat.le_trans i j) j j'
    have h₈ := mix_upper ha hb hs (Rat.le_trans k l) l l'
    grind

theorem inspection (h : Run n s u v c) :
    2*(n:Rat)*(v-u) ≤ c := by
  induction h with
  | blind n s _ _ _ =>
    cases n <;> simp only [high] <;> grind
  | @read n s u v c x y z left right ih ih' =>
    have hl := mass left
    have hr := mass right
    have := halves n s
    grind
  | mix _ _ ha hb _ ih ih' =>
    have h₁ := Rat.mul_le_mul_of_nonneg_left ih ha
    have h₂ := Rat.mul_le_mul_of_nonneg_left ih' hb
    grind

def mag (p q : Rat) : Rat := if p ≤ q then q-p else p-q

/-- A projection pairs a would-pass refusal probability with a would-fail
one. Weights w are *half* the probability of the corresponding edge, so
one half of the weighted absolute discrepancy is the table TV. -/
inductive Projection : Rat → Rat → Rat → Prop
  | empty : Projection 0 0 0
  | edge {u v d p q w : Rat} (prior : Projection u v d) (hw : 0 ≤ w) :
    Projection (u+w*p) (v+w*q) (d+w*mag p q/2)

theorem variation {d : Rat} (h : Projection u v d) : v-u ≤ 2*d ∧ u-v ≤ 2*d := by
  induction h with
  | empty => grind
  | @edge u v d p q w _ hw ih =>
    have h₁ := Rat.mul_le_mul_of_nonneg_left
      (show p-q ≤ mag p q by unfold mag; split <;> grind) hw
    have h₂ := Rat.mul_le_mul_of_nonneg_left
      (show q-p ≤ mag p q by unfold mag; split <;> grind) hw
    grind

theorem ceilings {d ε δ q : Rat} (nh : 0 < n)
    (policy : Run n s u v c) (panel : Projection u v d)
    (hc : u/2 ≤ ε) (hd : d ≤ δ) (hq : c ≤ q) :
    u+v ≤ 1 ∧ u+v ≤ 1/2+2*ε ∧
    2*(n:Rat)*(u+v-4*ε) ≤ q ∧ u+v ≤ 4*ε+2*δ := by
  have hv := mass policy
  have hi := inspection policy
  have he := variation panel
  have hn : 0 ≤ (n:Rat) := Rat.natCast_nonneg
  have hm := Rat.mul_le_mul_of_nonneg_left (show u ≤ 2*ε by grind) hn
  have hf : high n s = 1/2 := by cases n <;> first | omega | rfl
  rw [hf] at hv
  grind

theorem complete_read (n : Nat) (s : Bool) : Run n s 0 (high n s) (n:Rat) := by
  induction n generalizing s with
  | zero =>
    have h := Run.blind 0 s (high 0 s) (high_bounds _ _).1 (high_bounds _ _).2
    cases s <;> simp only [high, Bool.false_eq_true, ↓reduceIte] at * <;> grind
  | succ n ih =>
    have h := Run.read (ih s) (ih (!s))
    rw [halves] at h
    have he : 1+((n:Rat)+(n:Rat))/2 = ((n+1:Nat):Rat) := by grind
    rw [he] at h
    simp only [high] at *
    grind

theorem attain {a b : Rat} (nh : 0 < n) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) :
    Run n s (a/2) ((a+b)/2) (b*(n:Rat)) ∧
    Projection (a/2) ((a+b)/2) (b/4) := by
  constructor
  · have h := Run.mix (Run.blind n s 1 (by decide) (by decide))
      (complete_read n s) ha hb hs
    have hf : high n s = 1/2 := by cases n <;> first | omega | rfl
    rw [hf] at h
    grind
  · have h := Projection.edge (p:=a) (q:=a+b) (w:=1/2) Projection.empty (by grind)
    rw [mag,ite_eq_left (show a ≤ a+b by grind)] at h
    grind

private theorem cancel {x y z : Rat} (hz : 0 < z)
    (hle : x*z ≤ y*z) : x ≤ y := by
  by_cases h : x ≤ y
  · exact h
  have := Rat.mul_lt_mul_of_pos_left (show y < x by grind) hz
  grind

/-- min {1, 1/2+2ε, 4ε+q/(2n), 4ε+2δ}, with q/n evaluated first. -/
def top (n : Nat) (ε δ q : Rat) : Rat :=
  min 1 (min (1/2 + 2*ε) (min (4*ε+(q/(n:Rat))/2) (4*ε+2*δ)))

def Possible (n : Nat) (s : Bool) (ε δ q rate : Rat) : Prop :=
  ∃ u v c d, Run n s u v c ∧ Projection u v d ∧
    u/2 ≤ ε ∧ d ≤ δ ∧ c ≤ q ∧ u+v = rate

variable {ε δ q rate : Rat}

theorem upper (nh : 0 < n) (h : Possible n s ε δ q rate) :
    rate ≤ top n ε δ q := by
  obtain ⟨u,v,c,d,pol,tab,hc,hd,hq,rfl⟩ := h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ceilings nh pol tab hc hd hq
  have hn := Rat.natCast_pos.mpr nh
  have hx : q/(n:Rat)*(n:Rat) = q := Rat.div_mul_cancel (by grind)
  have hy : 2*(u+v-4*ε) ≤ q/(n:Rat) := cancel hn (by grind)
  unfold top
  simp only [Rat.min_def]
  grind

private theorem rate_id {x : Rat} (he : 0 ≤ ε) (hd : 0 ≤ δ) (hx : 0 ≤ x) :
    let a := min 1 (4*ε)
    let b := min (1-a) (min x (4*δ))
    0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1 ∧ (a/2)/2 ≤ ε ∧ b/4 ≤ δ ∧ b ≤ x ∧
    a/2 + (a+b)/2 = min 1 (min (1/2+2*ε) (min (4*ε+x/2) (4*ε+2*δ))) := by
  simp only [Rat.min_def]
  grind

theorem sharp (s : Bool) (nh : 0 < n) (he : 0 ≤ ε) (hd : 0 ≤ δ) (hq : 0 ≤ q) :
    Possible n s ε δ q (top n ε δ q) ∧
    ∀ r, Possible n s ε δ q r → r ≤ top n ε δ q := by
  refine ⟨?_,fun _ => upper nh⟩
  have hn := Rat.natCast_pos.mpr nh
  have hq' : q/(n:Rat)*(n:Rat) = q := Rat.div_mul_cancel (by grind)
  have hx : 0 ≤ q/(n:Rat) := cancel hn (by grind)
  let a := min 1 (4*ε)
  let b := min (1-a) (min (q/(n:Rat)) (4*δ))
  obtain ⟨ha,hb,hs,he',hd',hx',hr⟩ := rate_id he hd hx
  obtain ⟨h,hh⟩ := attain (s:=s) nh ha hb hs
  have hy : b*(n:Rat) ≤ q/(n:Rat)*(n:Rat) :=
    Rat.mul_le_mul_of_nonneg_right hx' Rat.natCast_nonneg
  rw [hq'] at hy
  exact ⟨_,_,_,_,h,hh,he',hd',hy,hr⟩

/-- Only paths with a fresh bit still unread may terminate. Mixing
carries no cost and does not release a finished file. -/
inductive Early : Nat → Bool → Rat → Rat → Rat → Prop
  | blind (n : Nat) (s : Bool) (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1) :
      Early (n+1) s (p/2) (p/2) 0
  | read {n : Nat} {s : Bool} {u v c u' v' c' : Rat}
      (zero : Early n s u v c) (one : Early n (!s) u' v' c') :
      Early (n+1) s ((u+u')/2) ((v+v')/2) (1+(c+c')/2)
  | mix {n : Nat} {s : Bool} {u v c u' v' c' a b : Rat}
      (first : Early n s u v c) (second : Early n s u' v' c')
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) :
      Early n s (a*u+b*u') (a*v+b*v') (a*c+b*c')

theorem balanced (h : Early n s u v c) : u = v ∧ Run n s u v c := by
  induction h with
  | blind n s p lo hi =>
    have h := Run.blind (n+1) s p lo hi
    rw [high] at h
    grind
  | read _ _ ih ih' =>
    exact ⟨by rw [ih.1,ih'.1], Run.read ih.2 ih'.2⟩
  | mix _ _ ha hb hs ih ih' =>
    exact ⟨by rw [ih.1,ih'.1], Run.mix ih.2 ih'.2 ha hb hs⟩

theorem early (h : Early n s u v c) (hc : u/2 ≤ ε) :
    u+v ≤ min 1 (4*ε) := by
  obtain ⟨he,hr⟩ := balanced h
  have hv := mass hr
  rw [Rat.min_def]
  grind

theorem early_sharp (n : Nat) (s : Bool) (he : 0 ≤ ε) :
    ∃ u v, Early (n+1) s u v 0 ∧ Projection u v 0 ∧
      u/2 ≤ ε ∧ u+v = min 1 (4*ε) := by
  let a := min 1 (4*ε)
  have ha : 0 ≤ a ∧ a ≤ 1 ∧ a/2/2 ≤ ε := by
    unfold a
    rw [Rat.min_def]
    grind
  have h := (attain (n:=n+1) (s:=s) (a:=a) (b:=0)
    (by omega) ha.1 (by grind) (by grind)).2
  refine ⟨_,_,Early.blind n s a ha.1 ha.2.1,?_,ha.2.2,?_⟩
  · grind
  · change a/2+a/2 = a
    grind

theorem must_answer (h : Early n s u v c) (hc : u/2 ≤ 0) : u+v = 0 := by
  have hv := mass (balanced h).2
  have := balanced h
  grind

end Referral.Gate
