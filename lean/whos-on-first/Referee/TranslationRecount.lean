import Referee.RecountOptimal
import Referee.Majority

/-! Both exact costs at the translation desk. A single position is enough
as a source of repeated questions. Its first answer to reach e+1 copies
can only be the true one. -/
namespace Referee.Translations
open Referee.Order Referee.Byline Referee.Questions Referee.Recount Referee.Majority
variable {b e t n : Nat}

def Robust (T : Plan b) (e : Nat) := ∀ y : Profile b, Safe (answer y) (names y) T e

theorem different_reply {x y : Profile b} (ne : x ≠ y) (q : Query b) : answer x q ≠ answer y q := by
  intro h
  have := congrArg (mix q.2) h
  unfold answer at this
  rw [recover,recover] at this
  contradiction

theorem other (hb : 1 ≤ b) (y : Profile b) : ∃ z : Profile b, y ≠ z := by
  let i : Fin b := ⟨0,hb⟩
  refine ⟨fun j => !(y j),?_⟩
  intro he
  have h := congrFun he i
  cases h' : y i <;> simp [h'] at h

theorem adaptive_lower (hb : 1 ≤ b) {T : Plan b} (hs : Robust T e) (y : Profile b)
    (ht : t ≤ e) (h : Limited (answer y) T t n) : e+1+t ≤ n := by
  obtain ⟨z,ne⟩ := other hb y
  have h1 := delayed_distance (different ne) (hs y) (hs z) ht h
  have := dist_le (path (answer y) (n-t) T) (answer z) (answer y)
  have := path_length (answer y) (n-t) T
  omega

theorem fixed_lower (hb : 1 ≤ b) {T : Plan b} {qs : List (Query b)}
    (hs : Robust T e) (hd : Fixed T qs) : 2*e+1 ≤ qs.length := by
  let y := word b 0
  obtain ⟨z,ne⟩ := other hb y
  have := fixed_separation (different ne) (hs y) (hs z) hd
  have := dist_le qs (answer y) (answer z)
  omega

theorem adaptive_upper (b e : Nat) :
    ∃ T : Plan b, Robust T e ∧
      ∀ (y : Profile b) t, t ≤ e → Limited (answer y) T t (e+1+t) := by
  let q : Query b := (false,word b 0)
  have h := batch (F:=@answer b) (out:=@names b) (e:=e)
    (loss:=fun _ => 0) (credit:=fun _ => 0) q (e+1) id (by
      intro r m w hw
      refine ⟨Tree.done (names (mix q.2 w)),?_⟩
      intro y hy
      have he : w = answer y q := by
        apply Classical.byContradiction
        intro hn
        have := hw.cross w (answer y q) hn
        rw [hw.won] at this
        change 0 + m (answer y q) ≤ e at hy
        omega
      change names (mix q.2 w) = names y
      rw [he,answer,recover])
  obtain ⟨T,hs⟩ := h
  simp only [Nat.sub_zero,Nat.zero_add,Nat.zero_le] at hs
  exact ⟨T,fun y => (guarantees (hs y trivial)).1,fun y => (guarantees (hs y trivial)).2⟩

theorem fixed_upper (b e : Nat) :
    ∃ (T : Plan b) (qs : List (Query b)), Robust T e ∧ Fixed T qs ∧ qs.length = 2*e+1 := by
  let q : Query b := (false,word b 0)
  let qs := List.replicate (2*e+1) q
  have sep (x y : Profile b) (ne : names x ≠ names y) : e+e < dist (answer x) (answer y) qs := by
    have h := repeated (answer x) (answer y) q (2*e+1) []
    rw [List.append_nil,ite_eq_right (different_reply (fun z => ne (congrArg names z)) q),dist] at h
    unfold qs
    omega
  obtain ⟨T,hf,hs⟩ := fixed_decode answer names id qs (fun _ => True)
    (fun _ => e) (fun x y _ _ ne => sep _ _ ne)
  exact ⟨T,qs,fun y => hs y trivial,hf,List.length_replicate⟩

end Referee.Translations
