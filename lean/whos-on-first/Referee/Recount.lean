import Referee.Questions

/-! A depth bound restricted to paths with t errors. The algorithm knows
the larger tolerance e. Charging only truthful replies gives one strategy
working simultaneously at every t ≤ e. -/
namespace Referee.Recount
open Referee.Questions Referee.Questions.Tree
variable {Q A H P : Type} [DecidableEq A]

def Limited (f : Q → A) : Tree Q A H → Nat → Nat → Prop
  | done _,_,_ => True
  | ask _ _,_,0 => False
  | ask q next,t,n+1 => ∀ a, miss (f q) a ≤ t → Limited f (next a) (t-miss (f q) a) n

def paid (a b : A) := if a=b then 1 else 0

theorem unit (a b : A) : miss a b + paid a b = 1 := by unfold miss paid; split <;> omega

def Good (f : Q → A) (u : H) : Tree Q A H → Nat → Nat → Prop
  | done v,_,_ => v=u
  | ask q next,e,c => ∀ a, miss (f q) a ≤ e →
      paid (f q) a ≤ c ∧ Good f u (next a) (e-miss (f q) a) (c-paid (f q) a)

variable {f g : Q → A} {u v : H} {T : Tree Q A H} {e t c n : Nat}

theorem guarantees (h : Good f u T e c) :
    Safe f u T e ∧ ∀ t, t ≤ e → Limited f T t (c+t) := by
  induction T generalizing e c with
  | done r => exact ⟨h,fun _ _ => trivial⟩
  | ask q next ih =>
    constructor
    · exact fun a ha => (ih a (h a ha).2).1
    intro t ht
    have hp := (h (f q) (by simp [miss])).1
    simp [paid] at hp
    rw [show c+t = c+t-1+1 by omega,Limited]
    intro a ha
    have ⟨hc,hg⟩ := h a (by omega)
    have hchild := (ih a hg).2 (t-miss (f q) a) (by omega)
    have := unit (f q) a
    rwa [show c-paid (f q) a+(t-miss (f q) a)=c+t-1 by omega] at hchild

theorem delay (hne : u ≠ v) (hs : Safe f u T e) (hg : Safe g v T c)
    (ht : t ≤ e) (hb : Limited f T t n) : t < n := by
  induction T generalizing e t c n with
  | done r => simp only [Safe] at hs hg; grind
  | ask q next ih =>
    cases n with
    | zero => exact False.elim hb
    | succ n =>
      by_cases hz : t=0
      · omega
      have := unit (f q) (g q)
      have hw := hg (g q) (by simp [miss])
      have hh := ih (g q) (hs _ (by omega)) hw (t:=t-miss (f q) (g q))
        (by omega) (hb (g q) (by omega))
      omega

theorem delayed_distance (hne : u ≠ v) (hs : Safe f u T e) (hg : Safe g v T c)
    (ht : t ≤ e) (hb : Limited f T t n) : c < dist g f (path f (n-t) T) := by
  induction T generalizing n c with
  | done r => simp only [Safe] at hs hg; grind
  | ask q next ih =>
    have hp := delay hne hs hg ht hb
    cases n with
    | zero => omega
    | succ n =>
      rw [show n+1-t = n-t+1 by omega,path,dist]
      by_cases he : miss (g q) (f q) ≤ c
      · have hu := hs (f q) (by simp [miss])
        have hw := hb (f q) (by simp [miss])
        simp only [miss,ite_true,Nat.sub_zero] at hu hw
        have := ih _ hu (hg _ he) hw
        omega
      · omega

/-- General version of a fixed-list decoding theorem. -/
theorem fixed_decode (F : P → Q → A) (out : P → H) (default : H) (qs : List Q)
    (live : P → Prop) (cap : P → Nat)
    (sep : ∀ p r, live p → live r → out p ≠ out r →
      cap p + cap r < dist (F p) (F r) qs) :
    ∃ T, Fixed T qs ∧ ∀ p, live p → Safe (F p) (out p) T (cap p) := by
  classical
  induction qs generalizing live cap with
  | nil =>
    by_cases h : ∃ p, live p
    · obtain ⟨p,hp⟩ := h
      refine ⟨done (out p),by trivial,?_⟩
      intro r hr
      by_cases he : out p = out r
      · exact he
      have := sep p r hp hr he
      simp [dist] at this
    · exact ⟨done default,by trivial,fun p hp => False.elim (h ⟨p,hp⟩)⟩
  | cons q qs ih =>
    have step (a : A) := ih (fun p => live p ∧ miss (F p q) a ≤ cap p)
      (fun p => cap p - miss (F p q) a) (by
        intro p r hp hr hne
        have h := sep p r hp.1 hr.1 hne
        rw [dist] at h
        have hx : miss (F p q) (F r q) ≤ miss (F p q) a + miss (F r q) a := by
          unfold miss
          split <;> split <;> split <;> grind
        omega)
    obtain ⟨next,hn⟩ := Classical.axiomOfChoice step
    exact ⟨ask q next,⟨rfl,fun a => (hn a).1⟩,
      fun p hp a ha => (hn a).2 p ⟨hp,ha⟩⟩

end Referee.Recount
