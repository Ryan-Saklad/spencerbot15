import Referee.Batch

/-! Repeat the queries on a list up to their individual winning thresholds.
A transcript charges errors to a candidate and saves any unused truthful
allowance for an eventual two-way comparison. -/
namespace Referee.Recount
open Referee.Questions Referee.Questions.Tree
variable {Q A H P : Type} [DecidableEq A]

def cost (a : Q → Nat) (qs : List Q) := (qs.map a).sum

def penalty (qs : List Q) (a : Q → Nat) (f g : Q → A) :=
  cost (fun q => if f q = g q then 0 else a q) qs

theorem penalty_cons (q : Q) (qs : List Q) (a : Q → Nat) (f g : Q → A) :
    penalty (q::qs) a f g = (if f q = g q then 0 else a q) + penalty qs a f g := by
  simp [penalty,cost]

theorem penalty_congr {qs : List Q} {a : Q → Nat} {f g h : Q → A}
    (e : ∀ q ∈ qs, g q = h q) : penalty qs a f g = penalty qs a f h := by
  unfold penalty cost
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  rw [e q hq]

theorem hit_once {qs : List Q} {a : Q → Nat} {f g : Q → A} {i : Q}
    (hi : i ∈ qs) (he : f i ≠ g i) : a i ≤ penalty qs a f g := by
  induction qs with
  | nil => simp at hi
  | cons q qs ih =>
    rw [penalty_cons]
    rcases List.mem_cons.mp hi with rfl|h
    · rw [ite_eq_right he]; omega
    · have := ih h; omega

theorem hit_twice {qs : List Q} {a : Q → Nat} {f g : Q → A} {i j : Q}
    (hi : i ∈ qs) (hj : j ∈ qs) (hne : i ≠ j)
    (he : f i ≠ g i) (hg : f j ≠ g j) : a i + a j ≤ penalty qs a f g := by
  induction qs with
  | nil => simp at hi
  | cons q qs ih =>
    rw [penalty_cons]
    rcases List.mem_cons.mp hi with rfl|h
    · have := hit_once (a:=a) ((List.mem_cons.mp hj).resolve_left (Ne.symm hne)) hg
      rw [ite_eq_right he]; omega
    · rcases List.mem_cons.mp hj with rfl|h'
      · have := hit_once (a:=a) h he
        rw [ite_eq_right hg]; omega
      · have := ih h h'; omega

theorem batches (F : P → Q → A) (out : P → H) (e : Nat) (initial spare : P → Nat)
    (default : H) (blank : A) (a : Q → Nat) (qs : List Q) (hd : qs.Nodup)
    (finish : ∀ (w : Q → A) (L C : P → Nat),
      (∀ p, penalty qs a (F p) w ≤ L p) →
      (∀ p r, penalty qs a (F p) (F r) ≤ C p + L r) →
      Can F out e (fun p => initial p + L p) (fun p => spare p + C p)) :
    Can F out e initial (fun p => spare p + cost a qs) := by
  classical
  induction qs generalizing initial spare with
  | nil =>
    simpa [cost] using finish (fun _ => blank) (fun _ => 0) (fun _ => 0)
      (by simp [penalty,cost]) (by simp [penalty,cost])
  | cons q qs ih =>
    obtain ⟨hn,hu⟩ := List.nodup_cons.mp hd
    rw [show cost a (q::qs) = a q + cost a qs by simp [cost]]
    have rearrange : (fun p => spare p + (a q + cost a qs)) =
        (fun p => spare p + cost a qs + a q) := by funext p; omega
    rw [rearrange]
    apply batch q (a q) default
    intro r m winner hb
    have rc (p : P) := hb.cap (F p q)
    have extra : (fun p => spare p + cost a qs + a q - r (F p q)) =
        (fun p => (spare p + (a q-r (F p q))) + cost a qs) := by
      funext p; have := rc p; omega
    rw [extra]
    apply ih (fun p => initial p + m (F p q)) (fun p => spare p + (a q - r (F p q))) hu
    intro w L C hw hc
    let w' := fun i => if i=q then winner else w i
    have ew : ∀ p, penalty qs a (F p) w' = penalty qs a (F p) w := by
      intro p
      apply penalty_congr
      intro i hi
      exact ite_eq_right (by intro eq; subst i; contradiction)
    have h := finish w' (fun p => m (F p q)+L p) (fun p => a q-r (F p q)+C p)
      (by
        intro p
        rw [penalty_cons,ew,show w' q = winner by simp [w']]
        have := hw p
        split
        · omega
        · rename_i hn'
          have hx := hb.cross _ _ (Ne.symm hn')
          rw [hb.won] at hx
          omega)
      (by
        intro p s
        rw [penalty_cons]
        have := hc p s
        split
        · omega
        · rename_i hn'
          have := hb.cross _ _ hn'
          omega)
    simpa only [Nat.add_assoc] using h

theorem threshold_tree (F : P → Q → A) (out : P → H) (e : Nat)
    (default : H) (blank : A) (a : Q → Nat) (qs : List Q) (hd : qs.Nodup)
    (coherent : ∀ p r, out p = out r → F p = F r)
    (distinguish : ∀ p r, out p ≠ out r → ∃ q, F p q ≠ F r q)
    (apart : ∀ p r, out p ≠ out r → e < penalty qs a (F p) (F r))
    (near : ∀ w : Q → A, Few out (fun p => penalty qs a (F p) w) e) :
    ∃ T, ∀ p, Good (F p) (out p) T e (cost a qs) := by
  have h := batches F out e (fun _ => 0) (fun _ => 0) default blank a qs hd
    (by
      intro w L C hw hc
      simp only [Nat.zero_add]
      apply runoff default _ distinguish coherent
      · intro p r _ _ ne
        exact Nat.lt_of_lt_of_le (apart _ _ ne) (hc _ _)
      · intro p r s hp hr hs
        exact near w p r s (Nat.le_trans (hw p) hp) (Nat.le_trans (hw r) hr)
          (Nat.le_trans (hw s) hs))
  obtain ⟨T,ht⟩ := h
  exact ⟨T,fun p => by simpa using ht p (Nat.zero_le _)⟩

end Referee.Recount
