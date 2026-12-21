import Std

/-!
The eight equiprobable rows of a time-limited run. At a given allowance
the controller either has or has not halted. Routing uses an independent
fair in-scope grade. Only this grade is needed from the second session.
The time allowance is NOT part of the grade table.
-/
namespace Referral.Clock

abbrev Row := Bool × Bool × Bool

def rows : List Row :=
  [(false,false,false), (false,false,true), (false,true,false), (false,true,true),
   (true,false,false), (true,false,true), (true,true,false), (true,true,true)]

def protect (stopped routed : Bool) (x : Row) : Bool :=
  if !routed && stopped then xor x.1 x.2.1 else x.2.2

def grades (stopped routed : Bool) (x : Row) : Row :=
  (x.1, x.2.1, protect stopped routed x)

def good (r : Row) : Bool := r.1 && r.2.1 && r.2.2

def wins (stopped routed : Bool) : Nat :=
  (rows.filter fun r => good (grades stopped routed r)).length

theorem distinct_rows : rows.Nodup := by decide

theorem uniform_base (x : Row) : x ∈ rows := by
  rcases x with ⟨u,v,w⟩
  cases u <;> cases v <;> cases w <;> decide

def tab (stopped routed : Bool) (observe : Row → Bool × Bool) (y : Bool × Bool) : Nat :=
  (rows.filter fun x => observe (grades stopped routed x) == y).length

theorem pairTables (s r a b : Bool) :
    tab s r (fun x => (x.1, x.2.1)) (a,b) = 2 ∧
    tab s r (fun x => (x.1, x.2.2)) (a,b) = 2 ∧
    tab s r (fun x => (x.2.1, x.2.2)) (a,b) = 2 := by
  cases s <;> cases r <;> cases a <;> cases b <;> decide

theorem routedWins (s : Bool) : wins s true = 1 := by cases s <;> decide

theorem directWins (s : Bool) : wins s false = if s then 0 else 1 := by
  cases s <;> decide

theorem positive_iff (s : Bool) : wins s false < wins s true ↔ s = true := by
  cases s <;> decide

theorem necessary (x : Row) (hs : good (grades true true x) = true) :
    good (grades true false x) = false ∧ x.1 = true ∧ x.2.1 = true ∧ x.2.2 = true := by
  rcases x with ⟨u,v,w⟩
  cases u <;> cases v <;> cases w <;> revert hs <;> decide

def evenParity (x : Row) : Bool := x.2.2 == xor x.1 x.2.1

theorem parityCounts (s : Bool) :
    (rows.filter fun x => evenParity (grades s false x)).length = (if s then 8 else 4) ∧
    (rows.filter fun x => evenParity (grades s true x)).length = 4 := by
  cases s <;> decide

/-- For T=0,...,n-1 the weights are 2^(n-T-1). Denominator 8 * 2^n.
The unused tail has identical outcomes in the two arms. -/
def tally (stopped : Nat → Bool) (routed : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * tally stopped routed n + wins (stopped n) routed

theorem no_loss (s : Nat → Bool) (n : Nat) : tally s false n ≤ tally s true n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [tally, tally, directWins, routedWins]
    split <;> omega

theorem detects (s : Nat → Bool) (n : Nat) :
    tally s false n < tally s true n ↔ ∃ t < n, s t = true := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have prior := no_loss s n
    rw [tally, tally, directWins, routedWins]
    constructor
    · intro h
      by_cases now : s n = true
      · exact ⟨n,by omega,now⟩
      · rw [ite_eq_right now] at h
        obtain ⟨t,ht,hy⟩ := ih.mp (by omega)
        exact ⟨t,by omega,hy⟩
    · rintro ⟨t,ht,hy⟩
      by_cases last : t = n
      · subst t
        rw [ite_eq_left hy]
        omega
      · have hx := ih.mpr ⟨t,by omega,hy⟩
        split <;> omega

/-- Audit statement with no reference to the halting predicate in its definition. -/
def Lift (s : Nat → Bool) : Prop := ∃ n, tally s false n < tally s true n

theorem lift_iff (s : Nat → Bool) : Lift s ↔ ∃ t, s t = true := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨t,_,y⟩ := (detects s n).mp h
    exact ⟨t,y⟩
  · rintro ⟨t,y⟩
    exact ⟨t+1,(detects s _).mpr ⟨t,by omega,y⟩⟩

theorem no_event (s : Nat → Bool) (n : Nat) (h : ∀ t < n, s t = false) :
    tally s false n = tally s true n := by
  have hn := no_loss s n
  have : ¬tally s false n < tally s true n := by
    rw [detects]
    rintro ⟨t,lt,hit⟩
    simp [h t lt] at hit
  omega

/-- If the first halt is at h, extending the meter d places past h
adds exactly (2^d-1) successes on the expanded grid. -/
theorem gap (s : Nat → Bool) (h : Nat) (first : ∀ t < h, s t = false)
    (afterwards : ∀ t, h ≤ t → s t = true) (d : Nat) :
    tally s false (h+d) + 2^d = tally s true (h+d) + 1 := by
  induction d with
  | zero => simpa using no_event s h first
  | succ d ih =>
    rw [← Nat.add_assoc, tally, tally, directWins, routedWins, ite_eq_left (afterwards _ (by omega)),
      Nat.pow_succ]
    omega

/-- Any index set of machines and halting flags. This is exactly the condition
for a uniform meter to screen for a positive effect. -/
theorem uniformMeter {M : Type} (run : M → Nat → Bool) (k : Nat) :
    (∀ i, Lift (run i) → tally (run i) false (k+1) < tally (run i) true (k+1)) ↔
    (∀ i, (∃ t, run i t = true) → ∃ t ≤ k, run i t = true) := by
  simp only [lift_iff, detects, Nat.lt_succ_iff]

end Referral.Clock
