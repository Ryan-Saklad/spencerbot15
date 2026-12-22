import Referee.Appointment

/-! A sharp limit to an office that will never ask the same question
twice. The two possible truths can steer the editor through the same tree
by splitting the questions on which the truths differ. -/
namespace Referee.Questions
open Tree
variable {Q A H : Type} [DecidableEq Q] [DecidableEq A]
  {f g : Q → A} {u v : H} {t : Tree Q A H} {b c : Nat} {seen : List Q}

theorem support_separation (hne : u ≠ v) (hs : Safe f u t b) (ht : Safe g v t c)
    (hd : Fresh t seen) (pool : List Q)
    (covers : ∀ q, q ∉ seen → f q ≠ g q → q ∈ pool) : b+c < pool.length := by
  induction t generalizing b c seen pool with
  | done r =>
    change r=u at hs
    change r=v at ht
    exact False.elim (hne (hs.symm.trans ht))
  | ask q next ih =>
    obtain ⟨hq,hn⟩ := hd
    by_cases he : f q = g q
    · have hu := hs (f q) (by simp [miss])
      have hv := ht (f q) (by simp [miss,he])
      rw [show miss (f q) (f q) = 0 by simp [miss],Nat.sub_zero] at hu
      rw [show miss (g q) (f q) = 0 by simp [miss,he],Nat.sub_zero] at hv
      exact ih (f q) hu hv (hn _) pool (fun i hi =>
        covers i (fun h => hi (List.mem_cons.mpr (Or.inr h))))
    have hmem := covers q hq he
    have len := List.length_erase_of_mem hmem
    have hp : 0 < pool.length := List.length_pos_of_mem hmem
    have rem : ∀ i, i ∉ q::seen → f i ≠ g i → i ∈ pool.erase q := by
      intro i hi hne'
      simp only [List.mem_cons,not_or] at hi
      exact (List.mem_erase_of_ne hi.1).mpr (covers i hi.2 hne')
    by_cases hb : 0 < b
    · have hu := hs (g q) (by simp [miss,he]; omega)
      have hv := ht (g q) (by simp [miss])
      have hh := ih _ hu hv (hn _) _ rem
      simp only [miss,ite_eq_right he,ite_true] at hh
      omega
    by_cases hc : 0 < c
    · have hu := hs (f q) (by simp [miss])
      have hv := ht (f q) (by simp [miss,Ne.symm he]; omega)
      have hh := ih _ hu hv (hn _) _ rem
      simp only [miss,ite_eq_right (Ne.symm he),ite_true] at hh
      omega
    omega

end Referee.Questions

namespace Referee.PermutationDesk
open Referee.Questions
variable {k : Nat}

/-- The obstruction is local. These two orders alone rule out any
no-repeat tree correcting two errors, regardless of its depth. -/
theorem four_questions {i j : Index k} (he : i ≠ j) {t : Plan k} {b c : Nat}
    (hs : Safe (truth (standard k)) (standard k).name t b)
    (ht : Safe (truth (switched i j)) (switched i j).name t c)
    (hf : Fresh t []) : b+c < 4 := by
  have hh := support_separation (distinct he) hs ht hf
    [(false,i),(true,i),(false,j),(true,j)] (by
      rintro ⟨dir,l⟩ _ hx
      cases dir <;> simp [truth,standard,switched,swap] at hx ⊢ <;> grind)
  exact hh

theorem two_impossible (hk : 2 ≤ k) (t : Plan k) (hf : Fresh t []) :
    ¬ ∀ p : Order k, Safe (truth p) p.name t 2 := by
  intro h
  let i : Index k := ⟨0,by omega⟩
  let j : Index k := ⟨1,by omega⟩
  have he : i ≠ j := by simp [i,j]
  have := four_questions he (h _) (h _) hf
  omega

end Referee.PermutationDesk
