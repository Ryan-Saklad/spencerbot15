import Referee.Pairs

/-! Counting the outstanding rulings. One chosen author suffices for the
parity check and for excluding repeated block magnitudes. -/
namespace Referee.Blocks
open Referee.Balance Referee.Pairs
variable {A Y B : Type}

theorem occurs (xs : List A) (d : A → Int) (x : A) (h : x ∈ xs) :
    0 < total xs (fun y => hit (d x) (d y)) := by
  have nonneg (ys : List A) : 0 ≤ total ys (fun y => hit (d x) (d y)) := by
    induction ys with
    | nil => exact Int.le_refl 0
    | cons t ys ih => rw [total_cons]; unfold hit at *; split <;> omega
  induction xs with
  | nil => simp at h
  | cons t xs ih =>
    rw [total_cons]
    rcases List.mem_cons.mp h with rfl | he
    · have := nonneg xs
      rw [hit,ite_eq_left rfl]
      omega
    · have := ih he
      unfold hit at *
      split <;> omega

theorem pair_step {xs : List A} {ys : List Y} {d : A → Int} (s : Slice xs ys d)
    {a k : Int} {weight : Int → Int} (hk : k=4*a) (hwt : Weights k weight)
    (p : Pair k weight) (hf : ∀ t, total xs (fun x => hit t (d x)) = p.freq t)
    (x : A) (hx : x ∈ xs) : 2*d x = weight a ∨ 2*d x = -weight a := by
  have sym : ∀ t, p.freq t = p.freq (-t) := by
    intro t
    rw [← hf,← hf]
    exact s.symmetry t
  have none : p.freq 0 = 0 := by
    rw [← hf]
    apply Eq.trans _ (total_zero xs)
    apply total_congr
    intro z hz
    exact ite_eq_right (s.step z hz)
  exact (classified hk p hwt sym none).2 (d x) (by rw [← hf]; exact occurs xs d x hx)

theorem parity (ls : List Int) (odd : ∀ z ∈ ls, ∃ r : Int, z = 2*r+1) :
    ∃ r : Int, ls.sum = 2*r + ls.length := by
  induction ls with
  | nil => exact ⟨0,rfl⟩
  | cons x xs ih =>
    obtain ⟨r,hr⟩ := odd _ List.mem_cons_self
    obtain ⟨s,hs⟩ := ih (fun y hy => odd _ (by simp [hy]))
    refine ⟨r+s,?_⟩
    rw [List.sum_cons,List.length_cons]
    omega

theorem min_size (ls : List Int) (odd : ∀ z ∈ ls, ∃ r : Int, z = 2*r+1)
    (whole : ∃ r : Int, ls.sum = 2*r) (hne : ls.sum ≠ 0) :
    ls.length = 2 ∨ 4 ≤ ls.length := by
  obtain ⟨r,hr⟩ := parity ls odd
  have hp : 0 < ls.length := by
    cases ls with
    | nil => simp at hne
    | cons x xs => simp
  omega

def count (blocks : List B) (cost : B → Nat) := (blocks.map cost).sum

theorem count_four {bs : List B} {cost : B → Nat} (h : ∀ i ∈ bs, 4 ≤ cost i) :
    4*bs.length ≤ count bs cost := by
  unfold count
  induction bs with
  | nil => simp
  | cons i bs ih =>
    have := h i List.mem_cons_self
    have := ih (fun j hj => h j (by simp [hj]))
    rw [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem count_lower {bs : List B} {cost : B → Nat} (hd : bs.Nodup)
    (sz : ∀ i ∈ bs, cost i = 2 ∨ 4 ≤ cost i)
    (one : ∀ i ∈ bs, ∀ j ∈ bs, i ≠ j → cost i = 2 → cost j ≠ 2) :
    4*bs.length ≤ count bs cost + 2 := by
  induction bs with
  | nil => simp
  | cons i bs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    have sc : ∀ j ∈ bs, cost j = 2 ∨ 4 ≤ cost j := fun j hj => sz j (by simp [hj])
    rw [count,List.map_cons,List.sum_cons,List.length_cons]
    rcases sz i List.mem_cons_self with hp | hp
    · have h := count_four (bs:=bs) (cost:=cost) (by
        intro j hj
        have he : i ≠ j := by intro e; rw [e] at hn; contradiction
        exact (sc j hj).resolve_left (one i List.mem_cons_self j (by simp [hj]) he hp))
      unfold count at h
      omega
    · have h := ih ht sc (fun i hi j hj => one i (by simp [hi]) j (by simp [hj]))
      unfold count at h
      omega

/-- A slice for each switch. For a reference author, record the
four scores on the face spanned by any two distinct switches. -/
structure Desk (xs : List A) (ys : List Y) (bs : List B) (k : Int)
    (weight : Int → Int) where
  d : B → A → Int
  member : A
  listed : member ∈ xs
  distinct : bs.Nodup
  slice : ∀ i ∈ bs, Slice xs ys (d i)
  groups : B → List Int
  odd : ∀ i ∈ bs, ∀ z ∈ groups i, ∃ r : Int, z = 2*r+1
  entire : ∀ i ∈ bs, ∃ r : Int, d i member = 2*r
  sum : ∀ i ∈ bs, (groups i).sum = d i member
  pair : ∀ i ∈ bs, (groups i).length = 2 →
    ∃ p : Pair k weight, ∀ t, total xs (fun x => hit t (d i x)) = p.freq t
  face : ∀ i ∈ bs, ∀ j ∈ bs, i ≠ j → ∃ z : Int,
    [z,z+d i member,z+d j member,z+d i member+d j member].Nodup

variable {xs : List A} {ys : List Y} {bs : List B} {k : Int} {weight : Int → Int}

theorem lower (s : Desk xs ys bs k weight) {a : Int} (hk : k = 4*a)
    (hw : Weights k weight) :
    4*bs.length-2 ≤ count bs (fun i => (s.groups i).length) := by
  have h := count_lower (cost:=fun i => (s.groups i).length) s.distinct (by
    intro i hi
    apply min_size _ (s.odd i hi)
    · rw [s.sum i hi]
      exact s.entire i hi
    · rw [s.sum i hi]
      exact (s.slice i hi).step s.member s.listed) (by
    intro i hi j hj hn hu hv
    obtain ⟨p,he⟩ := s.pair i hi hu
    obtain ⟨q,hf⟩ := s.pair j hj hv
    have := pair_step (s.slice i hi) hk hw p he s.member s.listed
    have := pair_step (s.slice j hj) hk hw q hf s.member s.listed
    obtain ⟨z,hz⟩ := s.face i hi j hj hn
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at hz
    omega)
  omega

theorem ten (s : Desk xs ys bs 1024 weight) (hb : bs.length = 10) (hw : Weights 1024 weight) :
    38 ≤ count bs (fun i => (s.groups i).length) := by
  have := lower s (a:=256) rfl hw
  omega

end Referee.Blocks
