import Std

/-! Directed collision bound with an actual partition, including the edit cost.
Each entry of a list is one atom. Repeated entries implement rational weights.
No symmetry of the failure predicate and no field arithmetic are required. -/
namespace Referral.Partition

variable {α : Type} (K : α → α → Bool)

def edges : List α → List α → Nat
  | [], _ => 0
  | a::as, bs => (bs.filter (K a)).length + edges as bs

def squares : List (List α) → Nat
  | [] => 0
  | c::cs => c.length * c.length + squares cs

/-- Wrong zeros inside classes and wrong ones in both directions between classes. -/
def edits : List (List α) → Nat
  | [] => 0
  | c::cs => (c.length*c.length - edges K c c) + edges K c cs.flatten +
                edges K cs.flatten c + edits cs

def Small (xs : List α) (w : Nat) : Prop :=
  ∀ ys : List α, (∀ a ∈ ys, a ∈ xs) →
    ys.Pairwise (fun i j => K i j = false) → ys.length ≤ w

theorem append_left (a b c : List α) :
    edges K (a++b) c = edges K a c + edges K b c := by
  induction a with
  | nil => simp [edges]
  | cons x a ih => simp [edges,ih,Nat.add_assoc]

theorem append_right (a b c : List α) :
    edges K a (b++c) = edges K a b + edges K a c := by
  induction a with
  | nil => simp [edges]
  | cons x a ih =>
    simp only [edges,List.filter_append,List.length_append,ih]
    omega

theorem perm_left {a b : List α} (h : a.Perm b) (c : List α) :
    edges K a c = edges K b c := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [edges,ih]
  | swap => simp only [edges]; omega
  | trans _ _ ih hj => exact ih.trans hj

theorem perm_right (a : List α) {b c : List α} (h : b.Perm c) :
    edges K a b = edges K a c := by
  induction a with
  | nil => rfl
  | cons x _ ih => simp only [edges,(h.filter (K x)).length_eq,ih]

theorem capacity (a b : List α) : edges K a b ≤ a.length*b.length := by
  induction a with
  | nil => simp [edges]
  | cons x _ ih =>
    simp only [edges,List.length_cons,Nat.succ_mul]
    have := List.length_filter_le (K x) b
    omega

def flip (i j : α) : Bool := K j i

theorem transpose (a b : List α) : edges K a b = edges (flip K) b a := by
  induction b with
  | nil =>
    induction a with
    | nil => rfl
    | cons x a ih => simp only [edges,List.filter_nil,List.length_nil,Nat.zero_add] at *; exact ih
  | cons y b ih =>
    have cut : edges K a (y::b) = edges K a [y] + edges K a b :=
      append_right K a [y] b
    have single : edges K a [y] = (a.filter (flip K y)).length := by
      clear cut ih
      induction a with
      | nil => rfl
      | cons x a h =>
        simp only [edges,h,List.filter_cons,List.filter_nil,flip]
        by_cases test : K x y = true <;> simp [test,Nat.add_comm]
    rw [cut,single,ih,edges]

theorem minimum_sum {n : Nat} {a b : List α}
    (h : ∀ x ∈ a, n ≤ (b.filter (K x)).length) :
    n*a.length ≤ edges K a b := by
  induction a with
  | nil => simp [edges]
  | cons x xs ih =>
    have ht := ih (fun y hy => h _ (List.mem_cons_of_mem _ hy))
    have hx := h x (by simp)
    simp only [List.length_cons,Nat.mul_succ,edges]
    omega

/-- Remove the support of a minimum line, a row OR a column. -/
theorem peel {xs : List α} {w : Nat} (ne : xs ≠ []) (hw : Small K xs (w+1)) :
    ∃ c rest : List α, (c++rest).Perm xs ∧ Small K rest w ∧
      c.length*c.length ≤ edges K c xs ∧ c.length*c.length ≤ edges K xs c := by
  let cost (x : α) := min (xs.filter (K x)).length (xs.filter (flip K x)).length
  let i := xs.minOn cost ne
  have hi : i ∈ xs := List.minOn_mem
  have low : ∀ j ∈ xs, cost i ≤ cost j :=
    fun _ hj => List.apply_minOn_le_of_mem hj
  let row := decide ((xs.filter (K i)).length ≤ (xs.filter (flip K i)).length)
  let p := if row then K i else flip K i
  let c := xs.filter p
  let rest := xs.filter fun x => !p x
  have hsize : c.length = cost i := by
    simp only [c,p,row,cost,decide_eq_true_eq]
    split <;> omega
  refine ⟨c,rest,List.filter_append_perm p xs,?_,?_,?_⟩
  · intro ys sub ordered
    have hy : ∀ a ∈ ys, a ∈ xs ∧ p a = false := by
      intro a ha
      have : a ∈ xs.filter (fun x => !p x) := sub a ha
      simpa using this
    by_cases h : row = true
    · have he : ∀ j ∈ ys, K i j = false := by
        intro j hj
        simpa [p,h] using (hy j hj).2
      have hp := hw (i::ys) (by
        intro a ha
        rcases List.mem_cons.mp ha with e|e
        · exact e ▸ hi
        · exact (hy _ e).1) (List.pairwise_cons.mpr ⟨he,ordered⟩)
      simpa using hp
    · have he : ∀ j ∈ ys, K j i = false := by
        intro j hj
        simpa [p,h,flip] using (hy j hj).2
      have hp := hw (ys++[i]) (by
        intro a ha
        rcases List.mem_append.mp ha with e|e
        · exact (hy _ e).1
        · simp only [List.mem_singleton] at e
          exact e ▸ hi) (List.pairwise_append.mpr
            ⟨ordered,List.pairwise_singleton _ _,by simpa using he⟩)
      simpa using hp
  · apply minimum_sum
    intro j hj
    have := low j (List.mem_filter.mp hj).1
    rw [hsize]
    exact Nat.le_trans this (Nat.min_le_left _ _)
  · rw [transpose K xs c]
    apply minimum_sum
    intro j hj
    have := low j (List.mem_filter.mp hj).1
    rw [hsize]
    exact Nat.le_trans this (Nat.min_le_right _ _)

/-- A list of at most w classes, containing each original observation with
its original multiplicity. The inequality has integer coefficients. -/
theorem stability {w : Nat} {xs : List α} (hw : Small K xs w) :
    ∃ cs : List (List α), cs.flatten.Perm xs ∧ cs.length ≤ w ∧
      3*squares cs + edits K cs ≤ 3*edges K xs xs := by
  induction w generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨[],List.Perm.refl _,Nat.le_refl _,by simp [edits,squares,edges]⟩
    | cons a xs =>
      have := hw [a] (by simp) (List.pairwise_singleton _ _)
      simp at this
  | succ w ih =>
    by_cases ne : xs = []
    · subst xs
      exact ⟨[],List.Perm.refl _,Nat.zero_le _,by simp [edits,squares,edges]⟩
    obtain ⟨c,r,h,hsmall,hrow,hcol⟩ := peel K ne hw
    obtain ⟨cs,hcs,hlen,hcost⟩ := ih hsmall
    refine ⟨c::cs,(hcs.append_left c).trans h,by simpa using hlen,?_⟩
    have hcap := capacity K c c
    rw [← perm_right K c h,append_right] at hrow
    rw [← perm_left K h c,append_left] at hcol
    rw [← perm_right K xs h,← perm_left K h,append_left,append_right,append_right]
    simp only [squares,edits,perm_left K hcs,perm_right K _ hcs]
    omega

end Referral.Partition
