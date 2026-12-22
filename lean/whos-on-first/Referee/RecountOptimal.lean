import Referee.CloseOrders

/-! The exact adaptive and fixed costs for all population sizes at least
two. The same adaptive tree meets every actual-error target t ≤ e. -/
namespace Referee.Recount
open Referee.Questions
variable {Q A : Type} [DecidableEq A]

def copies (a : Q → Nat) (qs : List Q) := qs.flatMap (fun q => List.replicate (a q) q)

theorem copies_length (a : Q → Nat) (qs : List Q) : (copies a qs).length = cost a qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    unfold copies cost at *
    rw [List.flatMap_cons,List.length_append,List.length_replicate,ih,List.map_cons,List.sum_cons]

theorem repeated (f g : Q → A) (q : Q) (m : Nat) (qs : List Q) :
    dist f g (List.replicate m q ++ qs) = (if f q = g q then 0 else m) + dist f g qs := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,dist,ih]
    unfold miss
    split <;> omega

theorem copies_distance (a : Q → Nat) (qs : List Q) (f g : Q → A) :
    dist f g (copies a qs) = penalty qs a f g := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    unfold copies at *
    rw [List.flatMap_cons,repeated,ih,penalty_cons]

end Referee.Recount

namespace Referee.Staircase
open Referee.PermutationDesk Referee.Questions Referee.Recount
variable {k : Nat}

def threshold (e : Nat) (o : Index k) (q : Query k) :=
  e/2 + 1 - (if q.2=o then discount e else 0)

theorem covered (e : Nat) (o : Index k) : PairCover k e (threshold e o) := by
  intro i j hn
  simp only [threshold,discount]
  by_cases he : i=o
  · simp only [ite_eq_left he,ite_eq_right (show j ≠ o by grind),Nat.sub_zero]
    split <;> omega
  · simp only [ite_eq_right he,Nat.sub_zero]
    by_cases hj : j=o
    · rw [ite_eq_left hj]; split <;> omega
    · rw [ite_eq_right hj]; omega

theorem price (e : Nat) (o : Index k) :
    cost (threshold e o) (positions k) = base k e := by
  have sum (xs : List (Index k)) :
      cost (threshold e o) (askFor false xs) + discount e * xs.count o =
      (e/2+1)*xs.length := by
    induction xs with
    | nil => simp [cost,askFor]
    | cons i xs ih =>
      unfold cost askFor at *
      rw [List.map_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,
        List.count_cons]
      simp only [beq_iff_eq]
      change (e/2+1-(if i=o then discount e else 0)) + _ + _ = _
      have hd : discount e ≤ 1 := by unfold discount; split <;> omega
      split
      · rw [Nat.mul_add,Nat.mul_one]; omega
      · simp only [Nat.add_zero,Nat.sub_zero]; omega
  have h := sum (List.finRange k)
  rw [(List.nodup_finRange k).count,ite_eq_left (List.mem_finRange _),Nat.mul_one,
    List.length_finRange] at h
  unfold positions base
  omega

theorem adaptive_upper (hk : 2 ≤ k) (e : Nat) :
    ∃ T : Plan k, Robust T e ∧
      ∀ (p : Order k) t, t ≤ e → Limited (truth p) T t (base k e+t) := by
  let i : Index k := ⟨0,by omega⟩
  obtain ⟨T,h⟩ := permutation_tree (covered e i) i
  rw [price] at h
  exact ⟨T,fun p => (guarantees (h p)).1,fun p => (guarantees (h p)).2⟩

theorem fixed_upper (hk : 2 ≤ k) (e : Nat) :
    ∃ (T : Plan k) (qs : List (Query k)), Robust T e ∧ Fixed T qs ∧
      qs.length = (e+1)*k-1 := by
  let o : Index k := ⟨0,by omega⟩
  let a := threshold (2*e) o
  let qs := copies a (positions k)
  have hd (p r : Order k) (ne : p.name ≠ r.name) :
      e+e < dist (truth p) (truth r) qs := by
    obtain ⟨i,j,hij,hi,hj⟩ := differ p r ne
    rw [← Nat.two_mul,copies_distance]
    exact Nat.lt_of_lt_of_le (covered (2*e) o i j hij)
      (hit_twice (forward i) (forward j) (by simp [hij]) hi hj)
  obtain ⟨T,hf,hs⟩ := fixed_decode truth Order.name id qs (fun _ => True)
    (fun _ => e) (fun p r _ _ ne => hd p r ne)
  exact ⟨T,qs,fun p => hs p trivial,hf,by unfold qs a; rw [copies_length,price,even]⟩

theorem optimal (hk : 2 ≤ k) (e : Nat) :
    (∃ T : Plan k, Robust T e ∧
      ∀ (p : Order k) t, t ≤ e → Limited (truth p) T t (base k e+t)) ∧
    (∀ (T : Plan k), Robust T e → ∀ (p : Order k) t n, t ≤ e →
      Limited (truth p) T t n → base k e+t ≤ n) ∧
    (∃ (T : Plan k) (qs : List (Query k)), Robust T e ∧ Fixed T qs ∧
      qs.length = (e+1)*k-1) ∧
    (∀ (T : Plan k) qs, Robust T e → Fixed T qs → (e+1)*k-1 ≤ qs.length) :=
  ⟨adaptive_upper hk e,fun _ hs p _ _ ht h => adaptive_lower hk hs p ht h,
    fixed_upper hk e,fun _ _ hs hd => fixed_lower hk hs hd⟩

end Referee.Staircase
