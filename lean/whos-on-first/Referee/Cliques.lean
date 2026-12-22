import Referee.RecountOptimal

/-! Several disjoint cliques of allowed transpositions can be charged
simultaneously. The proof works with any true order and arbitrary extra
outcomes in the menu. -/
namespace Referee.Staircase
open Referee.PermutationDesk Referee.Questions Referee.Recount
variable {k : Nat}

abbrev Family (k : Nat) := List (List (Index k))

structure Cliques (p : Order k) (G : Family k) (menu : Order k → Prop) : Prop where
  accepts : menu p
  disjoint : G.flatten.Nodup
  size : ∀ S ∈ G, 2 ≤ S.length
  swaps : ∀ S ∈ G, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → menu (exchange p i j)

def bill (G : Family k) (e : Nat) := (G.map (fun S => base S.length e)).sum

theorem tally_le (U : List (Index k)) (hd : U.Nodup) (qs : List (Query k)) :
    (U.map (uses qs)).sum ≤ qs.length := by
  induction qs with
  | nil =>
    suffices ∀ L : List (Index k), (L.map (uses [])).sum = 0 from Nat.le_of_eq (this _)
    intro L
    induction L with
    | nil => rfl
    | cons i L ih => rw [List.map_cons,List.sum_cons,ih]; simp [uses]
  | cons q qs ih =>
    rw [tally,hd.count,List.length_cons]
    split <;> omega

theorem stacked (e : Nat) (G : Family k) (xs : List (Query k)) (hd : G.flatten.Nodup)
    (hs : ∀ S ∈ G, 2 ≤ S.length)
    (h : ∀ S ∈ G, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → e < uses xs i + uses xs j) :
    bill G e ≤ (G.flatten.map (uses xs)).sum := by
  induction G with
  | nil => exact Nat.le_refl 0
  | cons S G ih =>
    rw [List.flatten_cons,List.nodup_append] at hd
    have hu := clique S hd.1 (hs _ List.mem_cons_self) _ e (h _ List.mem_cons_self)
    have ht := ih hd.2.1 (fun R hR => hs _ (by simp [hR])) (fun R hR => h _ (by simp [hR]))
    rw [List.flatten_cons,List.map_append,List.sum_append]
    exact Nat.add_le_add hu ht

theorem clique_budget {p : Order k} {G : Family k} {menu : Order k → Prop}
    (g : Cliques p G menu) (e : Nat) (qs : List (Query k))
    (h : ∀ i j, i ≠ j → menu (exchange p i j) →
      e < dist (truth (exchange p i j)) (truth p) qs) : bill G e ≤ qs.length := by
  have down := stacked e G (qs.map (charge p)) g.disjoint g.size (by
    intro S hS i hi j hj hn
    rw [← exchange_dist p hn]
    exact h i j hn (g.swaps S hS i hi j hj hn))
  have up := tally_le _ g.disjoint (qs.map (charge p))
  rw [List.length_map] at up
  exact Nat.le_trans down up

theorem clique_adaptive {p : Order k} {G : Family k} {menu : Order k → Prop}
    (g : Cliques p G menu) (hne : G ≠ []) {T : Plan k} {e t n : Nat}
    (hs : ∀ r, menu r → Safe (truth r) r.name T e) (ht : t ≤ e)
    (hb : Limited (truth p) T t n) : bill G e + t ≤ n := by
  have hp := hs p g.accepts
  have low := clique_budget g e (path (truth p) (n-t) T) (by
    intro i j hne' hm
    exact delayed_distance (exchange_ne p hne') hp (hs _ hm) ht hb)
  have := path_length (truth p) (n-t) T
  have pos : 0 < bill G e := by
    cases G with
    | nil => contradiction
    | cons S G =>
      have h := g.size S List.mem_cons_self
      have hx : 2 ≤ (e/2+1)*S.length := by rw [Nat.succ_mul]; omega
      rw [bill,List.map_cons,List.sum_cons,base]
      unfold discount
      split <;> omega
  omega

theorem clique_fixed {p : Order k} {G : Family k} {menu : Order k → Prop}
    (g : Cliques p G menu) {T : Plan k} {e : Nat} {qs : List (Query k)}
    (hs : ∀ r, menu r → Safe (truth r) r.name T e)
    (hd : Fixed T qs) : bill G (2*e) ≤ qs.length := by
  apply clique_budget g
  intro i j hn hm
  rw [Nat.two_mul]
  exact fixed_separation (Ne.symm (exchange_ne _ hn)) (hs _ hm) (hs p g.accepts) hd

theorem bill_odd (G : Family k) (m : Nat) :
    bill G (2*m+1) = (m+1)*G.flatten.length := by
  induction G with
  | nil => simp [bill]
  | cons S G ih =>
    rw [show bill (S::G) (2*m+1) = base S.length (2*m+1) + bill G (2*m+1) by simp [bill],
      odd,ih,List.flatten_cons,List.length_append,Nat.mul_add]

theorem bill_even (G : Family k) (m : Nat) (h : ∀ S ∈ G, 2 ≤ S.length) :
    bill G (2*m) + G.length = (m+1)*G.flatten.length := by
  induction G with
  | nil => simp [bill]
  | cons S G ih =>
    have hm := ih (by intro R hR; exact h R (by simp [hR]))
    have hs := h S List.mem_cons_self
    have hx : 2 ≤ (m+1)*S.length := by rw [Nat.succ_mul]; omega
    rw [show bill (S::G) (2*m) = base S.length (2*m) + bill G (2*m) by simp [bill],
      even,List.length_cons,List.flatten_cons,List.length_append,Nat.mul_add]
    omega

end Referee.Staircase
