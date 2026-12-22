import Referee.Recount
import Referee.Correction

/-! The alternating lower bound, at every possible true order. A question
by name is charged to that name's position in the true order. -/
namespace Referee.Staircase
open Referee.PermutationDesk Referee.Questions Referee.Recount
variable {k : Nat}

def discount (e : Nat) := if e % 2 = 0 then 1 else 0
def base (s e : Nat) := (e/2 + 1)*s - discount e

theorem even (k m : Nat) : base k (2*m) = (m+1)*k-1 := by
  simp [base,discount]

theorem odd (k m : Nat) : base k (2*m+1) = (m+1)*k := by
  unfold base discount
  rw [show (2*m+1)/2 = m by omega,ite_eq_right (by omega),Nat.sub_zero]

theorem climb (hk : 2 ≤ k) (m : Nat) :
    base k (2*m+1) = base k (2*m)+1 ∧ base k (2*(m+1)) = base k (2*m+1)+(k-1) := by
  rw [even,odd,even,Nat.succ_mul (m+1),Nat.succ_mul m]
  omega

/-- A whole clique can be charged without assuming any transpositions
outside that clique. -/
theorem clique (S : List (Index k)) (hd : S.Nodup) (hk : 2 ≤ S.length)
    (f : Index k → Nat) (e : Nat)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → e < f i + f j) :
    base S.length e ≤ (S.map f).sum := by
  let m := e/2 + 1
  change m*S.length - discount e ≤ _
  by_cases hall : ∀ i ∈ S, m ≤ f i
  · have := total_floor f S m hall
    omega
  obtain ⟨i,hi⟩ := Classical.not_forall.mp hall
  have hmem : i ∈ S := by
    apply Classical.byContradiction
    intro hn
    exact hi (fun hu => False.elim (hn hu))
  have low : f i < m := by have : ¬ m ≤ f i := fun hx => hi (fun _ => hx); omega
  let d := m - f i - discount e
  have others : ∀ j ∈ S.erase i, m+d ≤ f j := by
    intro j hj
    have hn : j ≠ i := by intro he; subst j; exact hd.not_mem_erase hj
    have := h i hmem j ((List.mem_erase_of_ne hn).mp hj) (Ne.symm hn)
    unfold d m discount
    unfold m at low
    split <;> omega
  have sum := total_floor f _ _ others
  rw [List.length_erase_of_mem hmem,Nat.add_mul] at sum
  have de : d ≤ d*(S.length-1) := by
    simpa using Nat.mul_le_mul_left d (show 1 ≤ S.length-1 by omega)
  have hh : m ≤ f i+d+discount e := by unfold d; omega
  have be : m*S.length = m*(S.length-1)+m := by
    rw [← Nat.mul_succ,show (S.length-1).succ=S.length by omega]
  rw [split_sum f S i hmem]
  omega

def exchange (p : Order k) (i j : Index k) : Order k where
  name x := p.name (swap i j x)
  pos x := swap i j (p.pos x)
  left x := by rw [p.left,undo]
  right x := by rw [undo,p.right]

theorem exchange_ne (p : Order k) {i j : Index k} (h : i ≠ j) :
    p.name ≠ (exchange p i j).name := by
  intro e
  have := p.injective (congrFun e i)
  exact h (by simpa [exchange,swap] using this)

def charge (p : Order k) (q : Query k) : Query k := (q.1,if q.1 then p.pos q.2 else q.2)

theorem exchange_dist (p : Order k) {i j : Index k} (hne : i ≠ j) (qs : List (Query k)) :
    dist (truth (exchange p i j)) (truth p) qs =
      uses (qs.map (charge p)) i + uses (qs.map (charge p)) j := by
  rw [← swap_dist hne]
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons,dist,dist,ih]
    congr 1
    obtain ⟨b,x⟩ := q
    cases b
    · simp only [truth,charge,exchange,switched,standard,id,miss]
      simp
      have hh : p.name (swap i j x) = p.name x ↔ swap i j x = x :=
        ⟨fun e => p.injective e,fun e => congrArg _ e⟩
      simp [hh]
    · simp [truth,charge,exchange,switched,standard,miss]

def Robust (T : Plan k) (e : Nat) := ∀ p : Order k, Safe (truth p) p.name T e

theorem all_indices (hk : 2 ≤ k) (e : Nat) (p : Order k) (qs : List (Query k))
    (h : ∀ i j, i ≠ j → e < dist (truth (exchange p i j)) (truth p) qs) :
    base k e ≤ qs.length := by
  have he := clique (List.finRange k) (List.nodup_finRange _) (by simpa using hk)
    (uses (qs.map (charge p))) e (by
      intro i _ j _ hn
      rw [← exchange_dist p hn]
      exact h i j hn)
  rwa [List.length_finRange,all_tallied,List.length_map] at he

theorem adaptive_lower (hk : 2 ≤ k) {T : Plan k} {e t n : Nat}
    (hs : Robust T e) (p : Order k) (ht : t ≤ e)
    (h : Limited (truth p) T t n) : base k e + t ≤ n := by
  have he := all_indices hk e p (path (truth p) (n-t) T) (by
    intro i j hn
    exact delayed_distance (exchange_ne p hn) (hs p) (hs _) ht h)
  have hp := delay (exchange_ne p (i:=⟨0,by omega⟩) (j:=⟨1,by omega⟩) (by simp))
    (hs p) (hs _) ht h
  have := path_length (truth p) (n-t) T
  omega

theorem fixed_lower (hk : 2 ≤ k) {T : Plan k} {e : Nat} {qs : List (Query k)}
    (hs : Robust T e) (hd : Fixed T qs) : (e+1)*k-1 ≤ qs.length := by
  rw [← even]
  apply all_indices hk _ (standard k)
  intro i j hn
  rw [Nat.two_mul]
  exact fixed_separation (Ne.symm (exchange_ne _ hn)) (hs _) (hs _) hd

end Referee.Staircase
