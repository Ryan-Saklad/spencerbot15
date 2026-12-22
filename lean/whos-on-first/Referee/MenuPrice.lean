import Referee.Cliques
import Referee.Shortlist

/-! Matching bounds when q fixed position queries determine the menu
and a family of transposition cliques witnesses their necessity. -/
namespace Referee.Staircase
open Referee.PermutationDesk Referee.Questions Referee.Recount
variable {k : Nat} {P : Type}

def menuPrice (k q e : Nat) :=
  if e%2=0 then (e/2)*min (2*q) k + q else (e/2+1)*min (2*q) k

theorem schedule_depth {T : Plan k} {qs : List (Query k)} (hf : Fixed T qs) :
    Within T qs.length := by
  induction T generalizing qs with
  | done _ => trivial
  | ask q next ih =>
    cases qs with
    | nil => exact False.elim hf
    | cons z qs => exact fun a => ih a (hf.2 a)

theorem determine {S : List (Index k)} {M : P → Order k} (hd : Determines M S) :
    ∃ T : Plan k, Fixed T (askFor false S) ∧ ∀ p, Safe (truth (M p)) (M p).name T 0 := by
  obtain ⟨T,hf,hs⟩ := fixed_decode (fun p => truth (M p)) (fun p => (M p).name) id
    (askFor false S) (fun _ => True) (fun _ => 0) (by
      intro p r _ _ ne
      obtain ⟨i,hi⟩ := Classical.not_forall.mp (fun h => ne (hd p r h))
      have hmem : i ∈ S := Classical.byContradiction (fun hn => hi (fun hx => False.elim (hn hx)))
      exact discrepant (asked false hmem) (fun h => hi (fun _ => h)))
  exact ⟨T,hf,fun p => hs p trivial⟩

theorem direct_upper (hk : 2 ≤ k) {M : P → Order k} {S : List (Index k)}
    (hd : Determines M S) (hn : S.Nodup) (e : Nat) :
    ∃ T : Plan k, ∀ p, Safe (truth (M p)) (M p).name T e ∧
      ∀ t, t ≤ e → Limited (truth (M p)) T t (menuPrice k S.length e + t) := by
  by_cases small : 2*S.length ≤ k
  · obtain ⟨T,hf,hs⟩ := determine hd
    have depth := schedule_depth hf
    rw [askFor,List.length_map] at depth
    have eq : menuPrice k S.length e = (e+1)*S.length := by
      rw [menuPrice,Nat.min_eq_left small]
      split
      · rw [show e+1=e/2*2+1 by omega,Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
      · rw [show e+1=(e/2+1)*2 by omega,Nat.mul_assoc]
    rw [eq]
    exact repeated_adaptive _ _ id e T _ depth hs
  · have hmin : min (2*S.length) k = k := Nat.min_eq_right (by omega)
    by_cases he : e%2=0
    · have h := shortlist hk hd hn (e/2)
      rw [show 2*(e/2)=e by omega] at h
      rw [menuPrice,hmin,ite_eq_left he]
      exact h
    · obtain ⟨T,hs,ht⟩ := adaptive_upper hk e
      have eq : menuPrice k S.length e = base k e := by
        rw [menuPrice,hmin,ite_eq_right he,base,discount,ite_eq_right he,Nat.sub_zero]
      rw [eq]
      exact ⟨T,fun p => ⟨hs _,ht _⟩⟩

theorem price_of_cliques {G : Family k} {q : Nat}
    (hg : ∀ S ∈ G, 2 ≤ S.length)
    (hu : G.flatten.length = min (2*q) k) (hc : G.length+q=G.flatten.length) (e : Nat) :
    bill G e = menuPrice k q e := by
  rw [menuPrice,← hu]
  split
  · have h := bill_even G (e/2) hg
    rw [show 2*(e/2)=e by omega,Nat.succ_mul] at h
    omega
  · have h := bill_odd G (e/2)
    rw [show 2*(e/2)+1=e by omega] at h
    exact h

theorem direct_lower {G : Family k} {q : Nat} {p : Order k} {menu : Order k → Prop}
    (g : Cliques p G menu) (hg : G ≠ []) (hu : G.flatten.length = min (2*q) k)
    (hc : G.length+q=G.flatten.length) {T : Plan k} {e t n : Nat}
    (hs : ∀ r, menu r → Safe (truth r) r.name T e) (ht : t ≤ e)
    (hb : Limited (truth p) T t n) : menuPrice k q e + t ≤ n := by
  rw [← price_of_cliques g.size hu hc]
  exact clique_adaptive g hg hs ht hb

end Referee.Staircase
