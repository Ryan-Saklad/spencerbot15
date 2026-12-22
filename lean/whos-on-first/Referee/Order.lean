import Std

/-!
# Author order from verified bits

A profile records which bits are positive. A ranking assigns each author a
distinct position, with larger positions earlier in the byline. We build
the binary and factorial numberings directly, then compare their sizes.
The proof is finite and independent of how profiles are obtained.
-/
namespace Referee.Order

variable {A B : Type} {m n k b : Nat}

structure Numbering (A : Type) (n : Nat) where
  encode : A → Fin n
  decode : Fin n → A
  left : ∀ a, decode (encode a) = a
  right : ∀ i, encode (decode i) = i

def Numbering.transport (C : Numbering A n) (f : B → A) (g : A → B)
    (left : ∀ x, g (f x) = x) (right : ∀ y, f (g y) = y) : Numbering B n where
  encode x := C.encode (f x)
  decode i := g (C.decode i)
  left x := by rw [C.left,left]
  right i := by rw [right,C.right]

def Numbering.product (C : Numbering A m) (D : Numbering B n) (hn : 0 < n) :
    Numbering (A × B) (m*n) where
  encode z := ⟨(D.encode z.2).val + (C.encode z.1).val * n,by
    have h := Nat.mul_le_mul_right n (show (C.encode z.1).val + 1 ≤ m from (C.encode z.1).isLt)
    rw [Nat.add_mul,Nat.one_mul] at h
    omega⟩
  decode i := (C.decode ⟨i.val/n,(Nat.div_lt_iff_lt_mul hn).mpr i.isLt⟩,
    D.decode ⟨i.val%n,Nat.mod_lt _ hn⟩)
  left z := by
    apply Prod.ext
    · apply Eq.trans _ (C.left z.1)
      apply congrArg C.decode
      apply Fin.ext
      simp only [Nat.add_mul_div_right _ _ hn,Nat.div_eq_of_lt (D.encode z.2).isLt,Nat.zero_add]
    · apply Eq.trans _ (D.left z.2)
      apply congrArg D.decode
      apply Fin.ext
      simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (D.encode z.2).isLt]
  right i := by
    apply Fin.ext
    simp only [C.right,D.right]
    rw [Nat.mul_comm (i.val/n) n,Nat.add_comm,Nat.div_add_mod]

def identity (n : Nat) : Numbering (Fin n) n := ⟨id,id,fun _ => rfl,fun _ => rfl⟩

def single (a : A) (h : ∀ x, a = x) : Numbering A 1 where
  encode _ := 0
  decode _ := a
  left := h
  right i := by omega

def binary : Numbering Bool 2 where
  encode x := if x then 1 else 0
  decode i := decide (i.val = 1)
  left x := by cases x <;> rfl
  right i := by
    by_cases h : i.val = 1
    · simp [h]
      omega
    · simp [h]
      omega

abbrev Profile (b : Nat) := Fin b → Bool

def dropBit (s : Profile (b+1)) : Profile b := fun i => s i.succ
def bits (q : Profile b × Bool) : Profile (b+1) := Fin.cases q.2 q.1

def profiles : (b : Nat) → Numbering (Profile b) (2^b)
  | 0 => single Fin.elim0 (fun s => funext fun i => Fin.elim0 i)
  | b+1 => by
    rw [Nat.pow_succ]
    exact ((profiles b).product binary (by decide)).transport
      (fun s => (dropBit s,s 0)) bits
      (by intro s; funext i; cases i using Fin.cases <;> simp [bits,dropBit])
      (by intro q; apply Prod.ext; funext i; simp [bits,dropBit]; simp [bits])

structure Ranking (k : Nat) where
  rank : Fin k → Fin k
  distinct : Function.Injective rank

theorem Ranking.ext {p q : Ranking k} (h : ∀ i, p.rank i = q.rank i) : p = q := by
  cases p
  cases q
  have eq := funext h
  simp only at eq
  cases eq
  rfl

/-- Skip the position assigned to the new author. -/
def skip (r : Fin (k+1)) (j : Fin k) : Fin (k+1) :=
  ⟨if j.val < r.val then j.val else j.val+1,by split <;> omega⟩

theorem skip_ne (r : Fin (k+1)) (j : Fin k) : skip r j ≠ r := by
  intro h
  have e := congrArg Fin.val h
  simp only [skip] at e
  split at e <;> omega

def shrink (r j : Fin (k+1)) (h : j ≠ r) : Fin k :=
  ⟨if j.val < r.val then j.val else j.val-1,by split <;> omega⟩

theorem skip_shrink (r j : Fin (k+1)) (h : j ≠ r) : skip r (shrink r j h) = j := by
  apply Fin.ext
  simp only [skip,shrink]
  split <;> first | omega | (split <;> omega)

theorem shrink_skip (r : Fin (k+1)) (j : Fin k) (h : skip r j ≠ r) :
    shrink r (skip r j) h = j := by
  apply Fin.ext
  simp only [skip,shrink]
  split <;> first | omega | (split <;> omega)

theorem skip_inj (r : Fin (k+1)) : Function.Injective (skip r) := by
  intro i j h
  have e := congrArg Fin.val h
  simp only [skip] at e
  split at e <;> split at e <;> omega

def insert (q : Ranking k × Fin (k+1)) : Ranking (k+1) where
  rank := Fin.cases q.2 (fun i => skip q.2 (q.1.rank i))
  distinct := by
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cases_zero,Fin.cases_succ] at h
    · rfl
    · exact False.elim (skip_ne _ _ h.symm)
    · exact False.elim (skip_ne _ _ h)
    · exact congrArg Fin.succ (q.1.distinct (skip_inj q.2 h))

def remove (q : Ranking (k+1)) : Ranking k where
  rank i := shrink (q.rank 0) (q.rank i.succ)
    (fun h => Fin.succ_ne_zero i (q.distinct h))
  distinct := by
    intro i j h
    have t := congrArg (skip (q.rank 0)) h
    rw [skip_shrink,skip_shrink] at t
    exact Fin.succ_inj.mp (q.distinct t)

theorem insert_remove (q : Ranking (k+1)) : insert (remove q,q.rank 0) = q := by
  apply Ranking.ext
  intro i
  cases i using Fin.cases <;> simp [insert,remove,skip_shrink]

theorem remove_insert (q : Ranking k × Fin (k+1)) :
    (remove (insert q),(insert q).rank 0) = q := by
  apply Prod.ext
  · apply Ranking.ext
    intro i
    simp [remove,insert,shrink_skip]
  · simp [insert]

def factorial : Nat → Nat
  | 0 => 1
  | k+1 => factorial k * (k+1)

theorem factorial_pos (k : Nat) : 0 < factorial k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos ih (Nat.succ_pos _)

def rankings : (k : Nat) → Numbering (Ranking k) (factorial k)
  | 0 => single ⟨id,by intro i; exact Fin.elim0 i⟩ (fun _ => Ranking.ext fun i => Fin.elim0 i)
  | k+1 => ((rankings k).product (identity (k+1)) (Nat.succ_pos _)).transport
      (fun q => (remove q,q.rank 0)) insert insert_remove remove_insert

theorem Ranking.onto (q : Ranking k) : Function.Surjective q.rank := by
  induction k with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    intro j
    by_cases h : j = q.rank 0
    · exact ⟨0,h.symm⟩
    obtain ⟨i,e⟩ := ih (remove q) (shrink (q.rank 0) j h)
    have t := congrArg (skip (q.rank 0)) e
    simp only [remove,skip_shrink] at t
    exact ⟨i.succ,t⟩

abbrev Decoder (b k : Nat) := Profile b → Ranking k

theorem lower_bound {d : Decoder b k} (h : Function.Surjective d) :
    factorial k ≤ 2^b := by
  let f := fun i => (rankings k).encode (d ((profiles b).decode i))
  have subset : List.finRange (factorial k) ⊆ (List.finRange (2^b)).map f := by
    intro j _
    obtain ⟨s,hs⟩ := h ((rankings k).decode j)
    exact List.mem_map.mpr ⟨(profiles b).encode s,List.mem_finRange _,by
      dsimp [f]
      rw [(profiles b).left,hs,(rankings k).right]⟩
  simpa using (List.nodup_finRange _).length_le_of_subset subset

def decoder (b k : Nat) : Decoder b k := fun s =>
  (rankings k).decode ⟨(profiles b).encode s % factorial k,Nat.mod_lt _ (factorial_pos k)⟩

theorem decoder_onto (h : factorial k ≤ 2^b) : Function.Surjective (decoder b k) := by
  intro q
  let j : Fin (2^b) := ⟨((rankings k).encode q).val,Nat.lt_of_lt_of_le
    ((rankings k).encode q).isLt h⟩
  refine ⟨(profiles b).decode j,?_⟩
  unfold decoder
  apply Eq.trans _ ((rankings k).left q)
  apply congrArg (rankings k).decode
  apply Fin.ext
  simp only [(profiles b).right]
  exact Nat.mod_eq_of_lt ((rankings k).encode q).isLt

/-- The ceiling of log₂(k!), including the empty and singleton bylines. -/
def width (k : Nat) :=
  if factorial k = 1 then 0 else (factorial k - 1).log2 + 1

theorem width_iff (k b : Nat) : width k ≤ b ↔ factorial k ≤ 2^b := by
  unfold width
  have hp := factorial_pos k
  have ht : 0 < 2^b := Nat.pow_pos (by decide)
  split
  · omega
  · rw [←Nat.lt_iff_add_one_le,Nat.log2_lt (by omega)]
    omega

theorem optimal (b k : Nat) :
    (∃ d : Decoder b k, Function.Surjective d) ↔ width k ≤ b :=
  ⟨fun ⟨_,h⟩ => (width_iff k b).mpr (lower_bound h),
    fun h => ⟨decoder b k,decoder_onto ((width_iff k b).mp h)⟩⟩


/-- The number of positive bits in the profile. -/
def weight : {b : Nat} → Profile b → Nat
  | 0, _ => 0
  | _+1, s => weight (dropBit s) + (s 0).toNat

def Extends (s t : Profile b) := ∀ i, s i = true → t i = true

theorem weight_order (s t : Profile b) (h : Extends s t) :
    s = t ∨ weight s < weight t := by
  induction b with
  | zero => exact .inl (funext fun i => Fin.elim0 i)
  | succ b ih =>
    have h0 := h 0
    have step : (s 0).toNat ≤ (t 0).toNat := by
      cases e : s 0 <;> cases f : t 0 <;> simp_all
    rw [weight,weight]
    rcases ih (dropBit s) (dropBit t) (fun i => h i.succ) with eq | lt
    · rw [eq]
      by_cases e : s 0 = t 0
      · left
        funext i
        cases i using Fin.cases with
        | zero => exact e
        | succ i => exact congrFun eq i
      · right
        cases a : s 0 <;> cases d : t 0 <;> simp_all
    · exact .inr (by omega)

def score (d : Decoder b k) (s : Profile b) (i : Fin k) : Nat :=
  (k-1) * weight s + ((d s).rank i).val

theorem strict_ranking (d : Decoder b k) (s : Profile b) (i j : Fin k) :
    score d s i < score d s j ↔ (d s).rank i < (d s).rank j := by
  unfold score
  exact Nat.add_lt_add_iff_left

theorem no_ties (d : Decoder b k) (s : Profile b) : Function.Injective (score d s) := by
  intro i j h
  exact (d s).distinct (Fin.ext (Nat.add_left_cancel h))

theorem monotone (d : Decoder b k) {s t : Profile b} (h : Extends s t) (i : Fin k) :
    score d s i ≤ score d t i := by
  rcases weight_order s t h with rfl | lt
  · exact Nat.le_refl _
  · have hs := Nat.mul_le_mul_left (k-1) (show weight s + 1 ≤ weight t from lt)
    rw [Nat.mul_add,Nat.mul_one] at hs
    unfold score
    omega

theorem realizes (d : Decoder b k) (hd : Function.Surjective d) (q : Ranking k) :
    ∃ s, ∀ i j, score d s i < score d s j ↔ q.rank i < q.rank j := by
  obtain ⟨s,hs⟩ := hd q
  exact ⟨s,fun i j => (strict_ranking d s i j).trans (by rw [hs])⟩

theorem all_orders (k : Nat) (q : Ranking k) :
    ∃ s, ∀ i j, score (decoder (width k) k) s i < score (decoder (width k) k) s j ↔
      q.rank i < q.rank j :=
  realizes _ (decoder_onto ((width_iff k _).mp (Nat.le_refl _))) q

/-- Each update awards an ordinary natural number of points. -/
def increment (d : Decoder b k) (s t : Profile b) (i : Fin k) :=
  score d t i - score d s i

theorem update (d : Decoder b k) {s t : Profile b} (h : Extends s t) (i : Fin k) :
    score d s i + increment d s t i = score d t i :=
  Nat.add_sub_of_le (monotone d h i)

def accumulated (d : Decoder b k) (path : Nat → Profile b) (i : Fin k) : Nat → Nat
  | 0 => score d (path 0) i
  | n+1 => accumulated d path i n + increment d (path n) (path (n+1)) i

theorem running (d : Decoder b k) (path : Nat → Profile b)
    (h : ∀ n, Extends (path n) (path (n+1))) (i : Fin k) (n : Nat) :
    accumulated d path i n = score d (path n) i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [accumulated,ih,update d (h n)]


/-! ### Lower bound for arbitrary score systems -/

theorem Ranking.rank_le (p q : Ranking k)
    (h : ∀ i j, p.rank i < p.rank j → q.rank i < q.rank j) (i : Fin k) :
    p.rank i ≤ q.rank i := by
  suffices ∀ n : Nat, ∀ j, (p.rank j).val = n → n ≤ (q.rank j).val from
    this _ i rfl
  intro n
  induction n with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ n ih =>
    intro j hj
    obtain ⟨a,ha⟩ := p.onto ⟨n,by omega⟩
    have r : (p.rank a).val = n := congrArg Fin.val ha
    have l := ih a r
    have g := h a j (by omega)
    omega

def Displays (f : Fin k → Nat) (p : Ranking k) :=
  ∀ i j, f i < f j ↔ p.rank i < p.rank j

theorem unique_order (f : Fin k → Nat) (p q : Ranking k) (hp : Displays f p)
    (hq : Displays f q) : p = q := by
  apply Ranking.ext
  intro i
  exact Fin.le_antisymm
    (p.rank_le q (fun a c h => (hq a c).mp ((hp a c).mpr h)) i)
    (q.rank_le p (fun a c h => (hp a c).mp ((hq a c).mpr h)) i)

/-- No structural assumptions on f are needed for the information bound.
Even profiles with ties are allowed on this side. -/
theorem score_lower (f : Profile b → Fin k → Nat)
    (h : ∀ p, ∃ s, Displays (f s) p) : width k ≤ b := by
  classical
  let d : Decoder b k := fun s =>
    if e : ∃ p, Displays (f s) p then Classical.choose e
    else ⟨id,by intro a c g; exact g⟩
  apply (optimal b k).mp
  refine ⟨d,?_⟩
  intro p
  obtain ⟨s,hs⟩ := h p
  have j : ∃ q, Displays (f s) q := ⟨p,hs⟩
  refine ⟨s,?_⟩
  dsimp [d]
  rw [dite_eq_left j]
  exact unique_order _ _ _ (Classical.choose_spec j) hs

theorem optimal_scores (b k : Nat) :
    (∃ f : Profile b → Fin k → Nat,
      (∀ s t, Extends s t → ∀ i, f s i ≤ f t i) ∧
      (∀ s, Function.Injective (f s)) ∧
      (∀ p, ∃ s, Displays (f s) p)) ↔ width k ≤ b := by
  constructor
  · rintro ⟨f,_,_,h⟩
    exact score_lower f h
  · intro h
    have onto := decoder_onto ((width_iff k b).mp h)
    exact ⟨score (decoder b k),fun _ _ hst => monotone _ hst,
      no_ties _,realizes _ onto⟩

/-- On a finite profile, one-sided discovery of precisely the true bits
suffices for eventual stabilization. No stopping certificate is used. -/
theorem stable_profile (path : Nat → Profile b) (s : Profile b)
    (h : ∀ n, Extends (path n) (path (n+1)))
    (exactly : ∀ i, s i = true ↔ ∃ n, path n i = true) :
    ∃ N, ∀ n, N ≤ n → path n = s := by
  induction b with
  | zero => exact ⟨0,fun _ _ => funext fun i => Fin.elim0 i⟩
  | succ b ih =>
    obtain ⟨N,hN⟩ := ih (fun n => dropBit (path n)) (dropBit s)
      (fun n i => h n i.succ) (fun i => exactly i.succ)
    have head : ∃ M, ∀ n, M ≤ n → path n 0 = s 0 := by
      cases a : s 0 with
      | true =>
        obtain ⟨M,hM⟩ := (exactly 0).mp a
        refine ⟨M,?_⟩
        intro n le
        induction le with
        | refl => exact hM
        | step _ j => exact h _ 0 j
      | false =>
        refine ⟨0,fun n _ => ?_⟩
        cases e : path n 0 with
        | false => rfl
        | true =>
          have := (exactly 0).mpr ⟨n,e⟩
          exact this.symm.trans a
    obtain ⟨M,hM⟩ := head
    refine ⟨max N M,fun n hn => ?_⟩
    funext i
    cases i using Fin.cases with
    | zero => exact hM n (by omega)
    | succ i => exact congrFun (hN n (by omega)) i

theorem eventual (d : Decoder b k) (path : Nat → Profile b) (s : Profile b)
    (h : ∀ n, Extends (path n) (path (n+1)))
    (exactly : ∀ i, s i = true ↔ ∃ n, path n i = true) :
    ∃ N, ∀ n, N ≤ n → ∀ i, accumulated d path i n = score d s i := by
  obtain ⟨N,hN⟩ := stable_profile path s h exactly
  exact ⟨N,fun n hn i => by rw [running d path h i n,hN n hn]⟩

end Referee.Order
