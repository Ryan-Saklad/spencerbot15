import Referee.Order

/-!
# The credit limit

We price the greatest final score and the total increments, using every
strict ranking as an attainable outcome. The two lower bounds hold for
any number of bits. For the matching construction we enumerate exactly
one layer of the Boolean cube and reserve its endpoints' orders.
-/
namespace Referee.Credit
open Order

variable {k b n : Nat} {α β : Type}

abbrev Scores (b k : Nat) := Profile b → Fin k → Nat

def empty (b : Nat) : Profile b := fun _ => false
def full (b : Nat) : Profile b := fun _ => true

structure Valid (f : Scores b k) : Prop where
  mono : ∀ s t, Extends s t → ∀ i, f s i ≤ f t i
  tieFree : ∀ s, Function.Injective (f s)
  all : ∀ p, ∃ s, Displays (f s) p

def cap (f : Scores b k) : Nat :=
  (((List.finRange k).map (f (full b))).max?).getD 0

def extra (f : Scores b k) : Nat :=
  ((List.finRange k).map (fun i => f (full b) i - f (empty b) i)).sum

private theorem permSum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons i _ ih => simp [ih]
  | swap x y l => simp [Nat.add_left_comm]
  | trans _ _ a b => exact a.trans b

private theorem sumSplit {l : List α} [DecidableEq α] {x : α} (hx : x ∈ l)
    (f : α → Nat) : (l.map f).sum = f x + ((l.erase x).map f).sum :=
  permSum ((List.perm_cons_erase hx).map f)

private theorem sumConst (l : List α) (f : α → Nat) (c : Nat) (h : ∀ i ∈ l, f i = c) :
    (l.map f).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,
      h x (by simp),ih (fun i hi => h i (by simp [hi]))]
    omega

private theorem sumDecomp (l : List α) (f g v : α → Nat) (c : Nat)
    (h : ∀ i ∈ l, f i = c + g i + v i) :
    (l.map f).sum = l.length * c + (l.map g).sum + (l.map v).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,
      h x (by simp),ih (fun i hi => h i (by simp [hi]))]
    omega

private theorem plainMap {l : List α} (h : l.Nodup) {f : α → β}
    (hf : ∀ i ∈ l, ∀ j ∈ l, f i = f j → i = j) : (l.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem (fun hi hj ne eq => ne (hf _ hi _ hj eq)) h

private theorem peak {l : List Nat} (h : l ≠ []) :
    ∃ x, l.max? = some x ∧ x ∈ l ∧ ∀ y ∈ l, y ≤ x := by
  cases e : l.max? with
  | none => exact False.elim (h (List.max?_eq_none_iff.mp e))
  | some x => exact ⟨x,rfl,List.max?_eq_some_iff.mp e⟩

private theorem lastRank {l : List Nat} (h : l.Nodup) (a : Nat)
    (top : ∀ x ∈ l, x ≤ a) : l.length ≤ a + 1 := by
  have sub : l ⊆ List.range (a+1) :=
    fun x hx => List.mem_range.mpr (Nat.lt_succ_of_le (top x hx))
  simpa using h.length_le_of_subset sub

/-- Twice the sum of n distinct nonnegative integers is at least n(n-1). -/
theorem spacing (l : List Nat) (h : l.Nodup) :
    l.length * (l.length-1) ≤ 2 * l.sum := by
  suffices ∀ n, ∀ q : List Nat, q.length = n → q.Nodup → n*(n-1) ≤ 2*q.sum from
    this _ l rfl h
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro q len nodup
    have qne : q ≠ [] := by intro e; simp [e] at len
    obtain ⟨x,_,mem,greatest⟩ := peak qne
    have big := lastRank nodup x greatest
    have len' : (q.erase x).length = n := by rw [List.length_erase_of_mem mem,len]; omega
    have bound := ih (q.erase x) len' (nodup.erase x)
    have split := permSum (List.perm_cons_erase mem)
    rw [split,List.sum_cons,Nat.succ_sub_one,Nat.succ_mul]
    rw [Nat.mul_sub,Nat.mul_one] at bound
    omega

private theorem argmax (l : List α) (f : α → Nat) (ne : l ≠ []) :
    ∃ i ∈ l, (l.map f).max? = some (f i) ∧ ∀ j ∈ l, f j ≤ f i := by
  obtain ⟨x,hx,h,top⟩ := peak (show l.map f ≠ [] by simpa using ne)
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact ⟨i,hi,hx,fun j hj => top _ (List.mem_map.mpr ⟨j,hj,rfl⟩)⟩

theorem cap_spec (f : Scores b k) (hk : 0 < k) :
    (∃ i, cap f = f (full b) i) ∧ ∀ i, f (full b) i ≤ cap f := by
  have ne : List.finRange k ≠ [] := by
    intro e
    have := congrArg List.length e
    simp at this
    omega
  obtain ⟨i,_,h,top⟩ := argmax (List.finRange k) (f (full b)) ne
  unfold cap
  rw [h]
  exact ⟨⟨i,rfl⟩,fun j => top j (List.mem_finRange _)⟩


/-! ### All orders require a transfer between each pair of endpoints -/

private def swap (i j a : Fin k) := if a = i then j else if a = j then i else a

private theorem swap_injective (i j : Fin k) : Function.Injective (swap i j) := by
  intro a c h
  unfold swap at h
  split at h <;> split at h <;> grind

/-- Prescribe an arbitrary last author j and distinct first author i. -/
theorem extremes (hk : 2 ≤ k) (i j : Fin k) (ne : i ≠ j) :
    ∃ p : Ranking k, (p.rank i).val = k-1 ∧ (p.rank j).val = 0 := by
  let z : Fin k := ⟨0,by omega⟩
  let t : Fin k := ⟨k-1,by omega⟩
  let a := swap j z
  have aj : a j = z := by simp [a,swap]
  have ai : a i ≠ z := fun h => ne (swap_injective _ _ (h.trans aj.symm))
  let p : Ranking k := ⟨fun x => swap (a i) t (a x),
    fun _ _ e => swap_injective _ _ (swap_injective _ _ e)⟩
  refine ⟨p,?_,?_⟩
  · change (swap (a i) t (a i)).val = k-1
    simp [swap,t]
  · change (swap (a i) t (a j)).val = 0
    rw [aj]
    have zn : z ≠ t := by simp [z,t]; omega
    simp [swap,Ne.symm ai,zn,z]

theorem spread {p : Ranking k} {g : Fin k → Nat} (shown : Displays g p)
    {j : Fin k} (low : (p.rank j).val = 0) (i : Fin k) :
    g j + (p.rank i).val ≤ g i := by
  suffices ∀ n : Nat, ∀ a, (p.rank a).val = n → g j + n ≤ g a from this _ i rfl
  intro n
  induction n with
  | zero =>
    intro a ha
    have e : j = a := p.distinct (Fin.ext (low.trans ha.symm))
    simp [e]
  | succ n ih =>
    intro a ha
    obtain ⟨c,hc⟩ := p.onto ⟨n,by omega⟩
    have nc : (p.rank c).val = n := congrArg Fin.val hc
    have := ih c nc
    have := (shown c a).mpr (by omega)
    omega

theorem endpoint_gap {f : Scores b k} (v : Valid f) (hk : 2 ≤ k)
    {i j : Fin k} (ne : i ≠ j) :
    f (empty b) j + (k-1) ≤ f (full b) i := by
  obtain ⟨p,hi,hj⟩ := extremes hk i j ne
  obtain ⟨s,shown⟩ := v.all p
  have a := spread shown hj i
  have c := v.mono (empty b) s (by simp [Extends,empty]) j
  have d := v.mono s (full b) (by simp [Extends,full]) i
  omega

private theorem bill (k A B J G V : Nat) (hk : 2 ≤ k) (sep : B < A)
    (lead : B + (k-1) ≤ A + J)
    (sg : (k-1)*((k-1)-1) ≤ 2*G) (sv : (k-1)*((k-1)-1) ≤ 2*V) :
    k*(2*k-3) ≤ J + ((k-1)*(A-B-1+k) + G + V) := by
  have d : A-B-1 ≤ (k-1)*(A-B-1) := by
    simpa using Nat.mul_le_mul_right (A-B-1) (show 1 ≤ k-1 by omega)
  have e : (k-1)*((k-1)-1) + 3*k = k*k+2 := by
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ k =>
        simp only [Nat.succ_sub_one,Nat.succ_mul,Nat.mul_succ]
        omega
  rw [Nat.mul_add (k-1) (A-B-1), Nat.sub_mul k 1 k,Nat.one_mul,
    Nat.mul_sub k (2*k), ←Nat.mul_assoc, Nat.mul_comm k 2,Nat.mul_assoc,Nat.mul_comm k 3]
  omega

/-- The credit limit, with no restriction on the number of reports. -/
theorem lower {f : Scores b k} (v : Valid f) (hk : 2 ≤ k) :
    3*k-4 ≤ cap f ∧ k*(2*k-3) ≤ extra f := by
  let a := f (empty b)
  let u := f (full b)
  let authors := List.finRange k
  have len : authors.length = k := List.length_finRange
  have nonempty : authors ≠ [] := by intro e; rw [e] at len; simp at len; omega
  obtain ⟨leader,member,_,high⟩ := argmax authors a nonempty
  let rest := authors.erase leader
  have size : rest.length = k-1 := (List.length_erase_of_mem member).trans (by rw [len])
  have rest_ne : rest ≠ [] := by intro e; simp [e] at size; omega
  obtain ⟨runner,second,_,high'⟩ := argmax rest a rest_ne
  have distinct : authors.Nodup := List.nodup_finRange k
  have few : rest.Nodup := distinct.erase leader
  have other : ∀ i ∈ rest, i ≠ leader :=
    fun _ hi => (distinct.mem_erase_iff.mp hi).1
  let A := a leader
  let B := a runner
  have sep : B < A := by
    have le : B ≤ A := high runner (List.mem_finRange _)
    exact Nat.lt_of_le_of_ne le (fun e => other runner second (v.tieFree _ e))
  have hl : B + (k-1) ≤ u leader := endpoint_gap v hk (Ne.symm (other _ second))
  have ht : ∀ i ∈ rest, A + (k-1) ≤ u i := fun _ hi => endpoint_gap v hk (other _ hi)
  let g := fun i => B - a i
  let w := fun i => u i - (A + (k-1))
  have nw : (rest.map w).Nodup := by
    apply plainMap few
    intro i hi j hj e
    have := ht i hi
    have := ht j hj
    apply v.tieFree (full b)
    change u i = u j
    unfold w at e
    omega
  constructor
  · have small : (authors.map a).Nodup := plainMap distinct (fun _ _ _ _ e => v.tieFree _ e)
    have initial := lastRank small A (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact high i hi)
    rw [List.length_map,len] at initial
    have bound : ∀ i, u i ≤ cap f := (cap_spec f (by omega)).2
    have final := lastRank nw (cap f - (A + (k-1))) (by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact Nat.sub_le_sub_right (bound i) _)
    rw [List.length_map,size] at final
    have := ht runner second
    have := bound runner
    omega
  · have ng : (rest.map g).Nodup := by
      apply plainMap few
      intro i hi j hj e
      have : a i ≤ B := high' i hi
      have : a j ≤ B := high' j hj
      apply v.tieFree (empty b)
      change a i = a j
      unfold g at e
      omega
    have sg := spacing _ ng
    have sv := spacing _ nw
    rw [List.length_map,size] at sg sv
    let gain := fun i => u i - a i
    have eq := sumDecomp rest gain g w (A-B-1+k) (by
      intro i hi
      have : a i ≤ B := high' i hi
      have := ht i hi
      unfold gain g w
      omega)
    rw [size] at eq
    change _ ≤ (authors.map gain).sum
    rw [sumSplit member gain]
    change _ ≤ gain leader + (rest.map gain).sum
    rw [eq]
    exact bill k A B (gain leader) _ _ hk sep (by
      change B+(k-1) ≤ A + (u leader - A)
      omega) sg sv


/-! ### An explicit middle layer of sufficient size -/

theorem weight_empty (b : Nat) : weight (empty b) = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => exact ih

theorem weight_full (b : Nat) : weight (full b) = b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg Nat.succ ih

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | b+1, n+1 => binom b (n+1) + binom b n

def prepend (v : Bool) (s : Profile b) : Profile (b+1) := bits (s,v)

theorem prepend_weight (v : Bool) (s : Profile b) :
    weight (prepend v s) = weight s + v.toNat := by
  have t : dropBit (prepend v s) = s := by
    funext i
    simp [dropBit,prepend,bits]
  rw [weight,t]
  simp [prepend,bits]

private theorem plainPrepend (v : Bool) (l : List (Profile b)) (h : l.Nodup) :
    (l.map (prepend v)).Nodup := by
  apply plainMap h
  intro s _ t _ e
  funext i
  have := congrFun e i.succ
  simpa [prepend,bits] using this

def layer : (b : Nat) → Nat → List (Profile b)
  | b, 0 => [empty b]
  | 0, _+1 => []
  | b+1, n+1 => (layer b (n+1)).map (prepend false) ++ (layer b n).map (prepend true)

theorem layer_length (b n : Nat) : (layer b n).length = binom b n := by
  induction b generalizing n with
  | zero => cases n <;> rfl
  | succ b ih =>
    cases n with
    | zero => rfl
    | succ n => simp [layer,binom,ih]

theorem layer_weight {s : Profile b} (h : s ∈ layer b n) : weight s = n := by
  induction b generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => simp [layer] at h
  | succ b ih =>
    cases n with
    | zero =>
      simp [layer] at h
      exact h.symm ▸ weight_empty _
    | succ n =>
      rw [layer,List.mem_append] at h
      rcases h with h | h
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
        rw [prepend_weight,ih hp]
        rfl
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
        rw [prepend_weight,ih hp]
        rfl

theorem layer_distinct (b n : Nat) : (layer b n).Nodup := by
  induction b generalizing n with
  | zero => cases n <;> simp [layer]
  | succ b ih =>
    cases n with
    | zero => simp [layer]
    | succ n =>
      rw [layer,List.nodup_append]
      refine ⟨plainPrepend _ _ (ih _),plainPrepend _ _ (ih _),?_⟩
      intro a ha c hc eq
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hc
      have := congrFun eq 0
      simp [prepend,bits] at this

private theorem encoded_inj {p q : Ranking k}
    (h : (rankings k).encode p = (rankings k).encode q) : p = q := by
  have := congrArg (rankings k).decode h
  simpa only [(rankings k).left] using this

/-- Enumerate the rankings still needed after reserving the two endpoints. -/
def unassigned (p q : Ranking k) :=
  ((List.finRange (factorial k)).erase ((rankings k).encode p)).erase ((rankings k).encode q)

theorem unassigned_length {p q : Ranking k} (h : p ≠ q) :
    (unassigned p q).length = factorial k - 2 := by
  have ne : (rankings k).encode q ≠ (rankings k).encode p :=
    fun e => h (encoded_inj e.symm)
  unfold unassigned
  rw [List.length_erase_of_mem ((List.mem_erase_of_ne ne).mpr (List.mem_finRange _)),
    List.length_erase_of_mem (List.mem_finRange _), List.length_finRange]
  omega

theorem unassigned_mem {p q r : Ranking k} (hp : r ≠ p) (hq : r ≠ q) :
    (rankings k).encode r ∈ unassigned p q :=
  (List.mem_erase_of_ne (fun e => hq (encoded_inj e))).mpr
    ((List.mem_erase_of_ne (fun e => hp (encoded_inj e))).mpr (List.mem_finRange _))

local instance : DecidableEq (Profile b) := fun s t =>
  if e : (profiles b).encode s = (profiles b).encode t then
    isTrue (by
      have := congrArg (profiles b).decode e
      simpa only [(profiles b).left] using this)
  else isFalse (fun h => e (congrArg (profiles b).encode h))

def assign (p q : Ranking k) (s : Profile b) : Ranking k :=
  let j := (layer b (b/2)).idxOf s
  (rankings k).decode (((unassigned p q)[j]?).getD ((rankings k).encode p))

theorem assigned {p q : Ranking k} (h : p ≠ q)
    (room : factorial k - 2 ≤ binom b (b/2)) {r : Ranking k} (hp : r ≠ p) (hq : r ≠ q) :
    ∃ s : Profile b, weight s = b/2 ∧ assign p q s = r := by
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp (unassigned_mem hp hq)
  have lt : j < (layer b (b/2)).length := by
    rw [layer_length]
    exact Nat.lt_of_lt_of_le hj (by rw [unassigned_length h]; exact room)
  refine ⟨(layer b (b/2))[j],layer_weight (List.getElem_mem lt),?_⟩
  simp only [assign,(layer_distinct b _).idxOf_getElem j lt,List.getElem?_eq_getElem hj,eq,
    Option.getD_some,(rankings k).left]


/-! ### A single system attaining both bounds -/

/-- Author 0 starts first. The others have scores 0,...,k-2. -/
def initial (k : Nat) : Ranking k where
  rank i := ⟨if i.val = 0 then k-1 else i.val-1, by split <;> omega⟩
  distinct := by
    intro i j h
    have e := congrArg Fin.val h
    simp only at e
    split at e <;> split at e <;> omega

def finalOrder (k : Nat) : Ranking k := ⟨id,by intro i j h; exact h⟩

theorem endpoints (hk : 2 ≤ k) : initial k ≠ finalOrder k := by
  intro h
  have e := congrArg (fun p : Ranking k => (p.rank ⟨0,by omega⟩).val) h
  simp [initial,finalOrder] at e
  omega

def base (i : Fin k) := ((initial k).rank i).val
def last (i : Fin k) := 2*k-3 + i.val

/-- A common offset k-2 suffices unless the initial leader is now last.
In that case the common offset is k-1 and the leader gets exactly k-1. -/
def middle (hk : 2 ≤ k) (p : Ranking k) (i : Fin k) :=
  (if (p.rank ⟨0,by omega⟩).val = 0 then k-1 else k-2) + (p.rank i).val

theorem fits (hk : 2 ≤ k) (p : Ranking k) (i : Fin k) :
    base i ≤ middle hk p i ∧ middle hk p i ≤ last i := by
  simp only [base,initial,middle,last]
  split
  · rename_i e
    have eq : i = ⟨0,by omega⟩ := Fin.ext e
    rw [eq]
    simp only
    split <;> omega
  · split <;> omega

theorem middle_order (hk : 2 ≤ k) (p : Ranking k) : Displays (middle hk p) p := by
  intro i j
  unfold middle
  exact Nat.add_lt_add_iff_left

theorem last_order (k : Nat) : Displays last (finalOrder k) := by
  intro i j
  unfold last
  exact Nat.add_lt_add_iff_left

def rule (b : Nat) (hk : 2 ≤ k) : Scores b k := fun s =>
  if weight s < b/2 then base
  else if b/2 < weight s then last
  else middle hk (assign (initial k) (finalOrder k) s)

theorem at_empty (hb : 2 ≤ b) (hk : 2 ≤ k) : rule b hk (empty b) = base := by
  simp [rule,weight_empty,show 0 < b/2 by omega]

theorem at_full (hb : 2 ≤ b) (hk : 2 ≤ k) : rule b hk (full b) = last := by
  simp [rule,weight_full,show ¬b < b/2 by omega,show b/2 < b by omega]

theorem never_decreases (hk : 2 ≤ k) {s t : Profile b} (h : Extends s t) (i : Fin k) :
    rule b hk s i ≤ rule b hk t i := by
  rcases weight_order s t h with rfl | lt
  · exact Nat.le_refl _
  have lo := fits hk (assign (initial k) (finalOrder k) s) i
  have hi := fits hk (assign (initial k) (finalOrder k) t) i
  unfold rule
  split <;> split <;> first | omega | (split <;> first | omega | (split <;> omega))

theorem distinct (hk : 2 ≤ k) (s : Profile b) : Function.Injective (rule b hk s) := by
  unfold rule
  intro i j h
  split at h
  · exact (initial k).distinct (Fin.ext h)
  · split at h
    · exact Fin.ext (Nat.add_left_cancel h)
    · exact Ranking.distinct _ (Fin.ext (Nat.add_left_cancel h))

theorem valid (hb : 2 ≤ b) (hk : 2 ≤ k) (room : factorial k - 2 ≤ binom b (b/2)) :
    Valid (rule b hk) where
  mono _ _ h := never_decreases hk h
  tieFree := distinct hk
  all p := by
    by_cases hp : p = initial k
    · exact ⟨empty b,by rw [at_empty hb hk,hp]; exact fun _ _ => Iff.rfl⟩
    by_cases hq : p = finalOrder k
    · exact ⟨full b,by rw [at_full hb hk,hq]; exact last_order k⟩
    obtain ⟨s,hs,eq⟩ := assigned (endpoints hk) room hp hq
    refine ⟨s,?_⟩
    simpa [rule,hs,eq] using middle_order hk p


theorem exact_cap (hb : 2 ≤ b) (hk : 2 ≤ k) :
    cap (rule b hk) = 3*k-4 := by
  obtain ⟨⟨i,hi⟩,top⟩ := cap_spec (rule b hk) (by omega)
  have large := top ⟨k-1,by omega⟩
  rw [at_full hb hk,last] at hi large
  simp only at large
  omega

theorem exact_extra (hb : 2 ≤ b) (hk : 2 ≤ k) :
    extra (rule b hk) = k*(2*k-3) := by
  let z : Fin k := ⟨0,by omega⟩
  let gain := fun i : Fin k => last i - base i
  have leader : gain z = k-2 := by simp [gain,z,last,base,initial]; omega
  have others : ∀ i ∈ (List.finRange k).erase z, gain i = 2*k-2 := by
    intro i hi
    have ne := ((List.nodup_finRange _).mem_erase_iff.mp hi).1
    have nz : i.val ≠ 0 := fun e => ne (Fin.ext e)
    simp [gain,last,base,initial,nz]
    omega
  unfold extra
  rw [at_empty hb hk,at_full hb hk]
  change ((List.finRange k).map gain).sum = _
  rw [sumSplit (List.mem_finRange z) gain,leader,sumConst _ _ _ others,
    List.length_erase_of_mem (List.mem_finRange _),List.length_finRange]
  rw [Nat.sub_mul,Nat.one_mul,Nat.mul_sub k (2*k),Nat.mul_sub k (2*k),
    Nat.mul_comm k 2,Nat.mul_comm k 3]
  have large : k * (2*k) ≥ 4*k := by
    rw [Nat.mul_comm k (2*k)]
    exact Nat.mul_le_mul_right k (by omega)
  omega

/-- Both extrema are achieved by one monotone table. -/
theorem sharp (hb : 2 ≤ b) (hk : 2 ≤ k) (room : factorial k - 2 ≤ binom b (b/2)) :
    ∃ f : Scores b k, Valid f ∧ cap f = 3*k-4 ∧ extra f = k*(2*k-3) :=
  ⟨rule b hk,valid hb hk room,exact_cap hb hk,exact_extra hb hk⟩


/-! ### Small tables attaining the score and bit minima together -/

namespace Samples

/-- Each row is stored as a decimal integer with exactly k digits after
left padding with zeroes. The first author gets the leftmost digit. -/
def table (b k : Nat) (rows : Array Nat) : Scores b k := fun s i =>
  (rows.getD ((profiles b).encode s).val 0 / 10^(k-1-i.val)) % 10

def test (f : Scores b k) : Bool :=
  let s := (profiles b).decode
  let p := (rankings k).decode
  decide (∀ u v, (∀ i, s u i = true → s v i = true) → ∀ i, f (s u) i ≤ f (s v) i) &&
  decide (∀ u i j, f (s u) i = f (s u) j → i = j) &&
  decide (∀ r, ∃ u, ∀ i j, f (s u) i < f (s u) j ↔ (p r).rank i < (p r).rank j)

theorem sound {f : Scores b k} (h : test f) : Valid f := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨mon,tie⟩,dis⟩ := h
  constructor
  · intro s t
    have e := mon ((profiles b).encode s) ((profiles b).encode t)
    simpa only [(profiles b).left,Extends] using e
  · intro s i j
    have e := tie ((profiles b).encode s) i j
    simpa only [(profiles b).left] using e
  · intro p
    obtain ⟨u,hu⟩ := dis ((rankings k).encode p)
    rw [(rankings k).left] at hu
    exact ⟨(profiles b).decode u,hu⟩

def Optimal (f : Scores b k) := Valid f ∧ b = width k ∧ cap f = 3*k-4 ∧ extra f = k*(2*k-3)

def two := table 1 2 #[1,21]

def three := table 3 3 #[12,213,32,453,12,423,432,453]

def four := table 5 4 #[
  123,143,123,4153,123,543,3124,5764,
  123,2143,4123,4563,324,7564,4325,7865,
  123,453,423,5463,2134,7654,4635,7865,
  3425,7465,7625,7865,6435,7865,7835,7865]

theorem two_optimal : Optimal two :=
  ⟨sound (by decide +kernel),by decide +kernel⟩

theorem three_optimal : Optimal three :=
  ⟨sound (by decide +kernel),by decide +kernel⟩

set_option maxHeartbeats 1000000 in
theorem four_optimal : Optimal four :=
  ⟨sound (by decide +kernel),by decide +kernel⟩

end Samples
end Referee.Credit
