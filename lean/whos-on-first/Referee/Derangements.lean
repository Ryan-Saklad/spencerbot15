import Referee.ExactList

/-! Lift and restrict permutations between an arbitrary list of moved
points and its finite index set. Count also a specified new destination. -/
namespace Referee.Ambiguity
open Referee.PermutationDesk
variable {k : Nat}

def Moved (p : Order k) (i : Index k) := p.name i ≠ i

def Carries (S : List (Index k)) (p : Order k) := ∀ x, Moved p x ↔ x ∈ S

def idx (S : List (Index k)) (x : Index k) (hx : x ∈ S) : Fin S.length :=
  ⟨S.idxOf x,List.idxOf_lt_length_iff.mpr hx⟩

theorem get_idx (S : List (Index k)) (x : Index k) (hx : x ∈ S) :
    S.get (idx S x hx) = x := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx)

variable {S : List (Index k)}

theorem idx_get (hd : S.Nodup) (i : Fin S.length) (h : S.get i ∈ S) :
    idx S (S.get i) h = i := by
  apply Fin.ext
  exact hd.idxOf_getElem i.val i.isLt

theorem get_inj (hd : S.Nodup) : Function.Injective S.get := by
  intro i j e
  have h := congrArg (fun x => S.idxOf x) e
  apply Fin.ext
  exact (hd.idxOf_getElem i.val i.isLt).symm.trans (h.trans (hd.idxOf_getElem j.val j.isLt))

def extend (S : List (Index k)) (r : Referee.Order.Ranking S.length) (x : Index k) :=
  if hx : x ∈ S then S.get (r.rank (idx S x hx)) else x

theorem extend_get (hd : S.Nodup) (r : Referee.Order.Ranking S.length) (i : Fin S.length) :
    extend S r (S.get i) = S.get (r.rank i) := by
  rw [extend,dite_eq_left (S.get_mem i),idx_get hd]

theorem extend_inj (hd : S.Nodup) (r : Referee.Order.Ranking S.length) :
    Function.Injective (extend S r) := by
  intro x y e
  unfold extend at e
  split at e <;> split at e
  · rename_i hx hy
    have he := r.distinct (get_inj hd e)
    have eq := congrArg S.get he
    rwa [get_idx,get_idx] at eq
  · rename_i hx hy
    exact False.elim (hy (e ▸ S.get_mem _))
  · rename_i hx hy
    exact False.elim (hx (e.symm ▸ S.get_mem _))
  · exact e

noncomputable def inflate (hd : S.Nodup) (r : Referee.Order.Ranking S.length) : Order k :=
  asOrder ⟨extend S r,extend_inj hd r⟩

theorem inflate_inj (hd : S.Nodup) : Function.Injective (inflate hd) := by
  intro r s e
  apply Referee.Order.Ranking.ext
  intro i
  have he := congrArg (fun p : Order k => p.name (S.get i)) e
  change extend S r (S.get i) = extend S s (S.get i) at he
  rw [extend_get hd,extend_get hd] at he
  exact get_inj hd he

theorem inflate_carries (hd : S.Nodup) (r : Referee.Order.Ranking S.length)
    (h : noFixed r) : Carries S (inflate hd r) := by
  intro x
  change extend S r x ≠ x ↔ x ∈ S
  by_cases hx : x ∈ S
  · refine ⟨fun _ => hx,?_⟩
    intro _ e
    rw [extend,dite_eq_left hx] at e
    exact h _ (get_inj hd (e.trans (get_idx S _ hx).symm))
  · rw [extend,dite_eq_right hx]
    simp [hx]

theorem moved_image (p : Order k) {x : Index k} (h : Moved p x) : Moved p (p.name x) :=
  fun e => h (p.injective e)

theorem restriction (hd : S.Nodup) (p : Order k) (hc : Carries S p) :
    ∃ r : Referee.Order.Ranking S.length, noFixed r ∧ inflate hd r = p := by
  have closed (i : Fin S.length) : p.name (S.get i) ∈ S :=
    (hc _).mp (moved_image p ((hc _).mpr (S.get_mem _)))
  let f (i : Fin S.length) := idx S (p.name (S.get i)) (closed i)
  have eq (i : Fin S.length) : S.get (f i) = p.name (S.get i) := get_idx _ _ _
  have inj : Function.Injective f := by
    intro i j h
    apply get_inj hd
    apply p.injective
    rw [← eq i,← eq j,h]
  let r : Referee.Order.Ranking S.length := ⟨f,inj⟩
  refine ⟨r,?_,?_⟩
  · intro i hi
    have e := eq i
    change f i = i at hi
    rw [hi] at e
    exact (hc _).mpr (S.get_mem _) e.symm
  · apply order_eq
    intro x
    change extend S r x = p.name x
    by_cases h : x ∈ S
    · rw [extend,dite_eq_left h]
      change S.get (f _) = _
      rw [eq,get_idx]
    · rw [extend,dite_eq_right h]
      exact Eq.symm (Classical.byContradiction (fun hn => h ((hc x).mp hn)))

theorem carries_count (hd : S.Nodup) : Exact (Carries S) (derange S.length) :=
  (derange_count _).image (inflate hd) (inflate_inj hd) (inflate_carries hd) (restriction hd)

/-- Relabelling by a transposition fixes the source and can send its
destination to any other element of the same moved set except the source. -/
def relabel (a b : Index k) (p : Order k) : Order k where
  name i := swap a b (p.name (swap a b i))
  pos i := swap a b (p.pos (swap a b i))
  left i := by simp only [undo,p.left]
  right i := by simp only [undo,p.right]

theorem back (a b : Index k) (p : Order k) : relabel a b (relabel a b p) = p := by
  apply order_eq
  intro i
  simp only [relabel,undo]

theorem relabel_ok {a b : Index k} (ha : a ∈ S) (hb : b ∈ S)
    {p : Order k} (hc : Carries S p) : Carries S (relabel a b p) := by
  intro i
  have e : Moved (relabel a b p) i ↔ Moved p (swap a b i) := by
    unfold Moved
    constructor
    · intro hn he
      apply hn
      simp only [relabel,he,undo]
    · intro hn he
      apply hn
      have hx := congrArg (swap a b) he
      simpa only [relabel,undo] using hx
  rw [e,hc]
  unfold swap
  split <;> first | grind | (split <;> grind)

theorem fixed_destination (hd : S.Nodup) {x y : Index k}
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
    Exact (fun p => Carries S p ∧ p.name x = y) (derange S.length / (S.length-1)) := by
  obtain ⟨n,hn⟩ := (carries_count hd).restrict (fun p => p.name x = y)
  have all (z : Index k) (hz : z ∈ S.erase x) :
      Exact (fun p => Carries S p ∧ p.name x = z) n := by
    have nx : x ≠ z := by intro e; subst z; exact hd.not_mem_erase hz
    have hzs : z ∈ S := List.erase_subset hz
    apply hn.image (relabel y z)
    · intro p q h
      have := congrArg (relabel y z) h
      simpa only [back] using this
    · rintro p ⟨hp,he⟩
      exact ⟨relabel_ok hy hzs hp,by simp [relabel,swap,ne,nx,he]⟩
    · rintro p ⟨hp,he⟩
      refine ⟨relabel y z p,⟨relabel_ok hy hzs hp,?_⟩,back _ _ _⟩
      simp [relabel,swap,ne,nx,he]
  have hh := Exact.partition (P:=Carries S) (S.erase x) (hd.erase _) (fun p => p.name x) all
  have eq : derange S.length = (S.erase x).length*n := by
    apply (carries_count hd).unique
    apply hh.congr
    intro p
    refine ⟨And.left,fun h => ⟨h,?_⟩⟩
    have moved := (h x).mpr hx
    exact (List.mem_erase_of_ne moved).mpr ((h _).mp (moved_image p moved))
  have hp : 0 < (S.erase x).length :=
    List.length_pos_of_mem ((List.mem_erase_of_ne (Ne.symm ne)).mpr hy)
  rw [List.length_erase_of_mem hx] at eq hp
  rw [eq,Nat.mul_div_cancel_left _ hp]
  exact hn

end Referee.Ambiguity
