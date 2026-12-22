import Std

/-! A row contains the first r deliveries to one pair, in reverse
chronological order. Slots are one-based. No geometry or randomness
is required for the lower bound. -/
namespace Referee.ReplyAll

def clipped (n : Nat) (ts : List Nat) : Nat := (ts.map (min n)).sum

def through (n : Nat) (ts : List Nat) : Nat := (ts.filter (· ≤ n)).length

theorem increment (n : Nat) (ts : List Nat) :
    clipped (n+1) ts + through n ts = clipped n ts + ts.length := by
  induction ts with
  | nil => simp [clipped, through]
  | cons i ts ih =>
    by_cases h : i ≤ n
    · simp [clipped, through, h] at ih ⊢
      omega
    · simp [clipped, through, h] at ih ⊢
      omega

theorem clip_le (n : Nat) (ts : List Nat) : clipped n ts ≤ ts.sum := by
  induction ts with
  | nil => simp [clipped]
  | cons i ts ih =>
    simp only [clipped, List.map_cons, List.sum_cons] at *
    omega

/-- Capacity is required only through the time of the nominal last slot. -/
theorem slots (ts : List Nat) (B n : Nat)
    (cap : ∀ j < n, through j ts ≤ B*j) :
    2*n*ts.length + B*n ≤ 2*clipped n ts + B*n*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun j hj => cap j (by omega))
    have now := cap n (by omega)
    have inc := increment n ts
    grind


theorem dense (ts : List Nat) (B n : Nat)
    (cap : ∀ j < n, through j ts ≤ B*j)
    (exactCost : 2*n*ts.length + B*n = 2*clipped n ts + B*n*n) :
    ∀ j < n, through j ts = B*j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have caps : ∀ j < n, through j ts ≤ B*j := fun j hj => cap j (by omega)
    have prev := slots ts B n caps
    have now := cap n (by omega)
    have inc := increment n ts
    have tight : 2*n*ts.length + B*n = 2*clipped n ts + B*n*n := by grind
    intro j hj
    by_cases eq : j = n
    · subst j; grind
    · exact ih caps tight j (by omega)

def finish (xs : List Nat) : Nat := xs.headD 0

/-- Equality forces the first r arrivals at every pair to be consecutive. -/
def Packed : List Nat → Prop
  | [] | [_] => True
  | i :: j :: xs => i = j+1 ∧ Packed (j :: xs)

def cost (xs : List Nat) := 2*xs.sum + xs.length*xs.length
def limit (xs : List Nat) := 2*xs.length*finish xs + xs.length

theorem gaps (xs : List Nat) (desc : xs.Pairwise (· > ·)) :
    cost xs ≤ limit xs ∧ (cost xs = limit xs ↔ Packed xs) := by
  induction xs with
  | nil => simp [cost, limit, Packed]
  | cons i xs ih =>
    cases xs with
    | nil => simp [cost, limit, finish, Packed]
    | cons j xs =>
      have h := List.pairwise_cons.mp desc
      have hj : j < i := h.1 j List.mem_cons_self
      have pre := ih h.2
      have step := Nat.mul_le_mul_left xs.length (show j+1 ≤ i from hj)
      simp only [cost, limit, finish, List.headD_cons, List.sum_cons, List.length_cons] at pre ⊢
      rw [Packed]
      grind


def Good (r : Nat) (xs : List Nat) : Prop :=
  xs.length = r ∧ xs.Pairwise (· > ·)

def work (rows : List (List Nat)) : Nat := (rows.map finish).sum

def total (rows : List (List Nat)) (r : Nat) :=
  2*rows.flatten.sum + rows.length*r*r
def allowance (rows : List (List Nat)) (r : Nat) :=
  2*r*work rows + rows.length*r

theorem aggregate (rows : List (List Nat)) (r : Nat)
    (ok : ∀ xs ∈ rows, Good r xs) :
    rows.flatten.length = rows.length*r ∧
    total rows r ≤ allowance rows r ∧
    (total rows r = allowance rows r ↔ ∀ xs ∈ rows, Packed xs) := by
  induction rows with
  | nil => simp [total, allowance, work]
  | cons xs rows ih =>
    obtain ⟨len, desc⟩ := ok xs List.mem_cons_self
    have h := gaps xs desc
    have pre := ih (fun ys hy => ok ys (List.mem_cons_of_mem _ hy))
    simp only [total, allowance, work, cost, limit, List.flatten_cons,
      List.length_append, List.sum_append, List.length_cons, List.map_cons, List.sum_cons,
      List.forall_mem_cons, len] at h pre ⊢
    grind

/-- The lower bound for any fixed seed. Equality requires every row
to be packed. The capacity condition bounds the cumulative number of
marked deliveries in each prefix. -/
theorem reply_all (rows : List (List Nat)) (B v r : Nat)
    (hr : 0 < r) (size : rows.length = v*B)
    (ok : ∀ xs ∈ rows, Good r xs)
    (cap : ∀ j < r*v, through j rows.flatten ≤ B*j) :
    r*(v+1)*rows.length ≤ 2*work rows ∧
    (r*(v+1)*rows.length = 2*work rows →
      (∀ xs ∈ rows, Packed xs) ∧ (∀ j < r*v, through j rows.flatten = B*j) ∧
      clipped (r*v) rows.flatten = rows.flatten.sum) := by
  obtain ⟨len, lo, tight⟩ := aggregate rows r ok
  have lb := slots rows.flatten B (r*v) cap
  rw [len, size] at lb
  have clip := clip_le (r*v) rows.flatten
  unfold total allowance at lo tight
  rw [size] at lo tight ⊢
  have mul : r*(r*(v+1)*(v*B)) ≤ r*(2*work rows) := by grind
  refine ⟨Nat.le_of_mul_le_mul_left mul hr, fun e => ?_⟩
  have m := congrArg (r * ·) e
  refine ⟨tight.mp (by grind), dense _ B _ cap ?_, by grind⟩
  rw [len, size]
  grind

theorem order_twelve : 12^2+12+1 = (157 : Nat) ∧ 157*78 = 12246 ∧
    157+1 = 2*79 ∧ 36*10000 > 29*12246 := by decide

end Referee.ReplyAll
