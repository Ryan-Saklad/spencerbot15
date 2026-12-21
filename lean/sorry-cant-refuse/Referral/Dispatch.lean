import Referral.Clock

/-!
Common tapes and the program in the opening experiment. A prefix and a
suffix distinguish one occurrence even if several files have identical
grades. Counts are on ordered files, without an independence approximation.
-/
namespace Referral.Dispatch

open Clock

def deliver (refuse fallback : Bool) (t : Row) : Row :=
  (t.1, t.2.1, if refuse then fallback && t.2.2 else xor t.1 t.2.1)

def success (r d : Bool) (t : Row) : Bool := good (deliver r d t)

theorem same_tape (r d : Bool) (x y : Row)
    (h₁ : x.1 = y.1) (h₂ : x.2.1 = y.2.1)
    (h₃ : r = true → d = true → x.2.2 = y.2.2) :
    deliver r d x = deliver r d y := by
  cases r <;> cases d <;> simp_all [deliver]

theorem contribution (r d : Bool) (t : Row) :
    success r d t = true ↔ r = true ∧ d = true ∧ good t = true := by
  rcases t with ⟨u,v,w⟩
  cases r <;> cases d <;> cases u <;> cases v <;> cases w <;> decide

theorem old_or_new (r : Bool) (t : Row) :
    deliver r true t = grades true r t := by
  cases r <;> rfl

theorem cause (t : Row) (h : success true true t = true) :
    success false true t = false ∧ success true false t = false ∧ good t = true := by
  simp only [← Bool.not_eq_true,contribution] at *
  simp_all

def score (t : List Row) : Nat := t.countP (success true true)

/-- Change a single decision. A failure on direct service is automatic. -/
def individual (left : List Row) (x : Row) (right : List Row) : Prop :=
  0 < score (left ++ x :: right) ∧
    (score left + (success false true x).toNat + score right = 0)

theorem pivotal (left : List Row) (x : Row) (right : List Row) :
    individual left x right ↔
      success true true x = true ∧ score (left ++ x :: right) = 1 := by
  have h : success false true x = false := by simp [← Bool.not_eq_true,contribution]
  unfold individual score
  rw [List.countP_append,List.countP_cons,h]
  cases success true true x <;>
    simp only [Bool.toNat_false,Bool.false_eq_true,↓reduceIte,false_and,true_and,
      iff_false] <;> omega

theorem some_individual (xs : List Row) :
    (∃ a x b, xs = a ++ x :: b ∧ individual a x b) ↔ score xs = 1 := by
  constructor
  · rintro ⟨a,x,b,rfl,h⟩
    exact ((pivotal a x b).mp h).2
  · intro h
    have pos : ∃ x ∈ xs, success true true x = true := by
      apply Classical.byContradiction
      intro hz
      have hn : score xs = 0 := List.countP_eq_zero.mpr (fun x hx he => hz ⟨x,hx,he⟩)
      omega
    obtain ⟨x,hx,hy⟩ := pos
    obtain ⟨a,b,rfl⟩ := List.append_of_mem hx
    exact ⟨a,x,b,rfl,(pivotal a x b).mpr ⟨hy,h⟩⟩

def files : Nat → List (List Row)
  | 0 => [[]]
  | n+1 => rows.flatMap fun r => (files n).map (List.cons r)

def count (n k : Nat) : Nat := (files n).countP fun x => score x == k

theorem space (n : Nat) : (files n).length = 8^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [files,List.length_flatMap,Nat.pow_succ]
    simp only [rows,List.map_cons,List.map_nil,List.length_map,List.sum_cons,List.sum_nil,ih]
    omega

private theorem fibre (xs : List (List Row)) (x : Row) (k : Nat) :
    ((xs.map (List.cons x)).countP fun t => score t == k) =
    (xs.countP fun t => score t + (success true true x).toNat == k) := by
  rw [List.countP_map]
  apply List.countP_congr
  intro t _
  cases hx : success true true x <;> simp [Function.comp,score,hx]

private theorem step (n k : Nat) : count (n+1) k =
    7*count n k + ((files n).countP fun t => score t + 1 == k) := by
  unfold count
  rw [files,List.countP_flatMap]
  simp only [rows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Function.comp_apply,
    fibre,success,good,deliver,Bool.and_self,Bool.true_and,Bool.false_and,
    Bool.toNat_false,Bool.toNat_true,Nat.add_zero,↓reduceIte]
  omega

theorem failures (n : Nat) : count n 0 = 7^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step,ih,Nat.pow_succ,List.countP_eq_zero.mpr (by simp)]
    omega

theorem sole (n : Nat) : count (n+1) 1 = (n+1)*7^n := by
  have recu (m : Nat) : count (m+1) 1 = 7*count m 1 + 7^m := by
    rw [step,← failures]
    congr 1
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [recu,ih,Nat.pow_succ]
    grind

theorem threshold (n : Nat) : 100*count n 0 ≤ (files n).length ↔ 35 ≤ n := by
  rw [space,failures]
  have step_up (m : Nat) (h : 100*7^m ≤ 8^m) : 100*7^(m+1) ≤ 8^(m+1) := by
    rw [Nat.pow_succ,Nat.pow_succ]
    omega
  have monotone (m k : Nat) (hm : m ≤ k) (h : 100*7^m ≤ 8^m) : 100*7^k ≤ 8^k := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => exact h
    | succ d ih => exact step_up (m+d) (ih (by omega))
  constructor
  · intro h
    by_cases hh : 35 ≤ n
    · exact hh
    have bad := monotone n 34 (by omega) h
    have : 8^34 < 100*7^34 := by decide
    omega
  · intro h
    exact monotone 35 n h (by decide)

/-- Frechet interval on a single eligibility cell. The third entry, n,
is a success of the handoff that needed the handoff. -/
def coupling (θ β n : Rat) : Prop :=
  ∃ a b c : Rat, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ n ∧ 0 ≤ c ∧
    a+b+n+c = 1 ∧ b+c = θ ∧ n+c = β

theorem necessity (θ β n : Rat) :
    coupling θ β n ↔ max 0 (β-θ) ≤ n ∧ n ≤ min β (1-θ) := by
  rw [Rat.max_def,Rat.min_def]
  constructor
  · rintro ⟨a,b,c,h⟩
    grind
  · intro h
    exact ⟨1-θ-n,θ-β+n,β-n,by grind⟩

end Referral.Dispatch
