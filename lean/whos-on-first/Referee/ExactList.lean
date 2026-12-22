import Referee.Order
import Referee.Correction

/-! Finite cardinalities by actual duplicate-free lists. The list may be
specified by a proof of existence. No enumeration of 1024! orders is needed. -/
namespace Referee.Ambiguity
open Referee.PermutationDesk
variable {X Y : Type} {m n : Nat}

/-- An exact count certifies both the size of a list without repetitions
and the equivalence between membership and the requested predicate. -/
def Exact (P : X → Prop) (n : Nat) :=
  ∃ xs : List X, xs.Nodup ∧ xs.length = n ∧ ∀ x, x ∈ xs ↔ P x

namespace Exact
variable {P Q : X → Prop}

theorem unique (hp : Exact P m) (hq : Exact P n) : m = n := by
  obtain ⟨xs,hx,rfl,ex⟩ := hp
  obtain ⟨ys,hy,rfl,ey⟩ := hq
  exact Nat.le_antisymm
    (hx.length_le_of_subset (fun {x} h => (ey x).mpr ((ex x).mp h)))
    (hy.length_le_of_subset (fun {x} h => (ex x).mpr ((ey x).mp h)))

theorem congr (hp : Exact P n) (h : ∀ x, P x ↔ Q x) : Exact Q n := by
  obtain ⟨xs,hd,hl,he⟩ := hp
  exact ⟨xs,hd,hl,fun x => (he x).trans (h x)⟩

theorem empty (h : ∀ x, ¬P x) : Exact P 0 := by
  exact ⟨[],by simp,rfl,fun x => by simp [h x]⟩

theorem add (hp : Exact P m) (hq : Exact Q n) (hd : ∀ x, P x → Q x → False) :
    Exact (fun x => P x ∨ Q x) (m+n) := by
  obtain ⟨xs,hx,rfl,ex⟩ := hp
  obtain ⟨ys,hy,rfl,ey⟩ := hq
  refine ⟨xs++ys,List.nodup_append.mpr ⟨hx,hy,?_⟩,List.length_append,?_⟩
  · intro x h y g e
    subst y
    exact hd x ((ex x).mp h) ((ey x).mp g)
  · intro x
    rw [List.mem_append,ex,ey]

theorem restrict (hp : Exact P n) (q : X → Prop) : ∃ m, Exact (fun x => P x ∧ q x) m := by
  classical
  obtain ⟨xs,hx,_,ex⟩ := hp
  let ys := xs.filter (fun x => decide (q x))
  refine ⟨ys.length,ys,List.Pairwise.filter _ hx,rfl,?_⟩
  intro x
  simp [ys,ex]

theorem image {R : Y → Prop} (hp : Exact P n) (f : X → Y)
    (inj : Function.Injective f) (good : ∀ x, P x → R (f x))
    (all : ∀ y, R y → ∃ x, P x ∧ f x = y) : Exact R n := by
  obtain ⟨xs,hx,rfl,ex⟩ := hp
  refine ⟨xs.map f,List.Pairwise.map _ (by intro x y h e; exact h (inj e)) hx,
    List.length_map f,?_⟩
  intro y
  rw [List.mem_map]
  constructor
  · rintro ⟨x,h,rfl⟩
    exact good x ((ex x).mp h)
  · intro h
    obtain ⟨x,hx,he⟩ := all y h
    exact ⟨x,(ex x).mpr hx,he⟩

theorem partition (xs : List Y) (hd : xs.Nodup) (tag : X → Y)
    (h : ∀ y ∈ xs, Exact (fun x => P x ∧ tag x = y) n) :
    Exact (fun x => P x ∧ tag x ∈ xs) (xs.length*n) := by
  induction xs with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact empty (by simp)
  | cons y ys ih =>
    obtain ⟨hn,hu⟩ := List.nodup_cons.mp hd
    have head := h _ List.mem_cons_self
    have tail := ih hu (by intro v hv; exact h v (by simp [hv]))
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply (head.add tail (by intro x hx hy; exact hn (hx.2 ▸ hy.2))).congr
    intro x
    rw [List.mem_cons]
    grind

end Exact

variable {k : Nat}

theorem order_eq {p q : Order k} (h : ∀ i, p.name i = q.name i) : p = q := by
  have hn := funext h
  have hv : p.pos = q.pos := by
    funext i
    apply p.injective
    rw [p.right,hn,q.right]
  cases p
  cases q
  simp only at hn hv
  subst_vars
  rfl

noncomputable def asOrder (r : Referee.Order.Ranking k) : Order k where
  name := r.rank
  pos j := Classical.choose (r.onto j)
  left _i := r.distinct (Classical.choose_spec (r.onto _))
  right j := Classical.choose_spec (r.onto j)

def rankings (k : Nat) :=
  (List.finRange (Referee.Order.factorial k)).map (Referee.Order.rankings k).decode

def noFixed (r : Referee.Order.Ranking k) := ∀ i, r.rank i ≠ i

def derange (k : Nat) : Nat :=
  ((rankings k).filter (fun p => decide (∀ i, p.rank i ≠ i))).length

theorem derange_count (k : Nat) : Exact (noFixed (k:=k)) (derange k) := by
  let C := Referee.Order.rankings k
  have inj : Function.Injective C.decode := by
    intro i j e
    have := congrArg C.encode e
    rwa [C.right,C.right] at this
  have nd : (rankings k).Nodup :=
    List.Pairwise.map _ (by intro i j h e; exact h (inj e)) (List.nodup_finRange _)
  refine ⟨_,List.Pairwise.filter _ nd,rfl,?_⟩
  intro p
  have hp : p ∈ rankings k :=
    List.mem_map.mpr ⟨C.encode p,List.mem_finRange _,C.left p⟩
  simp [hp,noFixed]

theorem short_counts : derange 0=1 ∧ derange 1=0 ∧ derange 2=1 ∧ derange 3=2 := by
  decide +kernel

end Referee.Ambiguity
