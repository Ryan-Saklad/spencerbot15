import Referee.RecountOptimal

/-! Black-box amplification of a noiseless strategy. For adaptive trees
one answer must reach e+1 repetitions at each node. For fixed schedules
use either repeated copies or a full position list followed by the original. -/
namespace Referee.Recount
open Referee.Questions Referee.Questions.Tree
variable {P Q A H : Type} [DecidableEq A]

theorem amplify (F : P → Q → A) (out : P → H) (default : H) (e : Nat)
    (init extra : P → Nat) (T : Tree Q A H) (q : Nat)
    (depth : Within T q) (hs : ∀ p, init p ≤ e → Safe (F p) (out p) T 0) :
    Can F out e init (fun p => extra p + (e+1)*q) := by
  induction T generalizing q init extra with
  | done u => exact ⟨done u,fun p hp => hs p hp⟩
  | ask z next ih =>
    cases q with
    | zero => exact False.elim depth
    | succ q =>
      simp only [Nat.mul_succ]
      have eq : (fun p => extra p + ((e+1)*q + (e+1))) =
          (fun p => (extra p + (e+1)*q) + (e+1)) := by funext p; omega
      rw [eq]
      apply batch z (e+1) default
      intro r m w hw
      have cap (p : P) := hw.cap (F p z)
      have cred : (fun p => extra p + (e+1)*q + (e+1) - r (F p z)) =
          (fun p => (extra p + (e+1-r (F p z))) + (e+1)*q) := by
        funext p; have := cap p; omega
      rw [cred]
      apply ih w (fun p => init p + m (F p z)) (fun p => extra p + (e+1-r (F p z))) _ (depth w)
      intro p hp
      change init p + m (F p z) ≤ e at hp
      have h : w = F p z := by
        apply Classical.byContradiction
        intro hn
        have := hw.cross _ _ hn
        rw [hw.won] at this
        omega
      simpa only [Nat.zero_sub] using hs p (by omega) w (by simp [miss,h])

theorem repeated_adaptive (F : P → Q → A) (out : P → H) (default : H) (e : Nat)
    (T : Tree Q A H) (q : Nat)
    (depth : Within T q) (hs : ∀ p, Safe (F p) (out p) T 0) :
    ∃ U, ∀ p, Safe (F p) (out p) U e ∧
      ∀ t, t ≤ e → Limited (F p) U t ((e+1)*q+t) := by
  obtain ⟨U,h⟩ := amplify F out default e (fun _ => 0) (fun _ => 0)
    T q depth (fun p _ => hs p)
  refine ⟨U,?_⟩
  intro p
  apply guarantees
  simpa using h p (Nat.zero_le _)

theorem constant_length (qs : List Q) (m : Nat) :
    cost (fun _ => m) qs = m*qs.length := by
  unfold cost
  induction qs with
  | nil => simp
  | cons q qs ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem constant_penalty (qs : List Q) (m : Nat) (f g : Q → A) :
    penalty qs (fun _ => m) f g = m * dist f g qs := by
  induction qs with
  | nil => simp [penalty,cost,dist]
  | cons q qs ih =>
    rw [penalty_cons,dist,ih,Nat.mul_add,miss]
    split <;> simp

theorem joined (qs rs : List Q) (f g : Q → A) :
    dist f g (qs ++ rs) = dist f g qs + dist f g rs := by
  induction qs with
  | nil => simp [dist]
  | cons q qs ih => rw [List.cons_append,dist,dist,ih,Nat.add_assoc]

end Referee.Recount

namespace Referee.Staircase
open Referee.PermutationDesk Referee.Questions Referee.Recount
variable {P : Type} {k : Nat}

/-- For any menu with a noiseless determining list of length q, the
smaller of the two schedules costs e min(2q,k) + q. -/
theorem fixed_menu (M : P → Order k) (e : Nat) (T : Plan k) (qs : List (Query k))
    (hd : Fixed T qs) (hs : ∀ p, Safe (truth (M p)) (M p).name T 0) :
    ∃ (U : Plan k) (xs : List (Query k)), Fixed U xs ∧
      (∀ p, Safe (truth (M p)) (M p).name U e) ∧
      xs.length = e * min (2*qs.length) k + qs.length := by
  let xs := if 2*qs.length ≤ k then copies (fun _ => 2*e+1) qs
            else copies (fun _ => e) (positions k) ++ qs
  have sep (p r : P) (ne : (M p).name ≠ (M r).name) :
      e+e < dist (truth (M p)) (truth (M r)) xs := by
    have h := fixed_separation ne (hs p) (hs r) hd
    unfold xs
    split
    · rw [copies_distance,constant_penalty]
      have := Nat.mul_le_mul_left (2*e+1)
        (show 1 ≤ dist (truth (M p)) (truth (M r)) qs from h)
      omega
    · rw [joined,copies_distance,constant_penalty]
      obtain ⟨i,j,hij,hi,hj⟩ := differ _ _ ne
      have hp : 2 ≤ dist (truth (M p)) (truth (M r)) (positions k) :=
        two_errors (forward i) (forward j) (by simp [hij]) hi hj
      have := Nat.mul_le_mul_left e hp
      omega
  obtain ⟨U,hu,he⟩ := fixed_decode (fun p => truth (M p)) (fun p => (M p).name) id
    xs (fun _ => True) (fun _ => e) (fun p r _ _ hn => sep p r hn)
  refine ⟨U,xs,hu,fun p => he p trivial,?_⟩
  unfold xs
  split
  · rename_i h
    rw [Nat.min_eq_left h,copies_length,constant_length]
    grind
  · rename_i h
    rw [Nat.min_eq_right (by omega),List.length_append,copies_length,constant_length]
    simp [positions,askFor]

end Referee.Staircase
