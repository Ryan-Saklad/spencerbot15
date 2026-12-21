import Std

/-!
A short audit of identical files. A form can depend on every previous
answer and coin. Run the strategy on a reference oracle, collecting all
the forms on paths for which (number of questions) * 2^(coins used) ≤ K.
The list has length at most K, even when the stopping rule is adaptive.
If a single pair of opposite instances agrees on that list, every such
path contributes at least its probability to the sum of the two errors.
-/
namespace Referral.Seeds

set_option exponentiation.threshold 400

variable {F A : Type}

inductive Audit (F A : Type) where
  | stop (choice : Bool)
  | ask (form : F) (next : A → Audit F A)
  | flip (left right : Audit F A)

abbrev Oracle (F A : Type) := F → A
abbrev Reward := Bool → Nat → Nat → Rat

/-- Expected terminal payoff, with the counts of forms and private tosses. -/
def run (a : Oracle F A) : Audit F A → Reward → Rat
  | .stop b, g => g b 0 0
  | .ask f k, g => run a (k (a f)) (fun b q t => g b (q+1) t)
  | .flip x y, g =>
      (run a x (fun b q t => g b q (t+1)) +
       run a y (fun b q t => g b q (t+1))) / 2

def miss (correct : Bool) : Reward := fun b _ _ => if b = correct then 0 else 1
def brief (budget used : Nat) : Reward :=
  fun _ q t => if (q+used) * 2^t ≤ budget then 1 else 0

/-- The history is in reverse order. Splitting equally at every coin implements
the prefix bound without putting a fixed limit on the number of coin nodes. -/
def pool (a : Oracle F A) : Audit F A → Nat → List F → List F
  | .stop _, cap, past => if past.length ≤ cap then past else []
  | .ask f k, cap, past => pool a (k (a f)) cap (f :: past)
  | .flip x y, cap, past => pool a x (cap/2) past ++ pool a y (cap/2) past

theorem pool_bound (a : Oracle F A) (tree : Audit F A) (cap : Nat) (past : List F) :
    (pool a tree cap past).length ≤ cap := by
  induction tree generalizing cap past with
  | stop =>
    simp only [pool]
    split <;> simp_all
  | ask f _ ih => exact ih (a f) cap (f :: past)
  | flip _ _ l r =>
    simp only [pool, List.length_append]
    have h := l (cap/2) past
    have j := r (cap/2) past
    omega

theorem brief_ask (k n : Nat) :
    (fun b q t => brief k n b (q+1) t) = brief k (n+1) := by
  funext b q t
  simp only [brief, Nat.add_assoc, Nat.add_comm 1]

theorem brief_coin (k n : Nat) :
    (fun b q t => brief k n b q (t+1)) = brief (k/2) n := by
  funext b q t
  simp only [brief, Nat.pow_succ, ← Nat.mul_assoc, Nat.le_div_iff_mul_le (by decide : 0 < 2)]

def same (base u v : Oracle F A) (f : F) := u f = base f ∧ v f = base f

/-- An earlier query need only be matched when a short path still extends it. -/
theorem prefix_in_pool (base : Oracle F A) (tree : Audit F A) (cap : Nat)
    (past : List F) (f : F) (hf : f ∈ past) (ne : pool base tree cap past ≠ []) :
    f ∈ pool base tree cap past := by
  induction tree generalizing cap past with
  | stop =>
    simp only [pool] at *
    split <;> simp_all
  | ask i _ ih =>
    exact ih (base i) cap (i :: past) (by simp [hf]) ne
  | flip x y l r =>
    simp only [pool, List.mem_append]
    by_cases e : pool base x (cap/2) past = []
    · exact Or.inr (r _ _ hf (by simpa [pool,e] using ne))
    · exact Or.inl (l _ _ hf e)

theorem error_nonneg (u : Oracle F A) (t : Audit F A) (b : Bool) :
    0 ≤ run u t (miss b) := by
  induction t with
  | stop x => simp [run,miss]; split <;> decide
  | ask f _ h => exact h (u f)
  | flip _ _ x y =>
    change 0 ≤ (run u _ (miss b) + run u _ (miss b)) / 2
    grind

theorem empty_payoff (a : Oracle F A) (tree : Audit F A) (cap : Nat) (past : List F)
    (h : pool a tree cap past = []) (positive : 0 < past.length) :
    run a tree (brief cap past.length) = 0 := by
  induction tree generalizing cap past with
  | stop b =>
    by_cases w : past.length ≤ cap
    · simp [pool,w] at h
      simp [h] at positive
    · simp [run,brief,w]
  | ask f _ ih =>
    rw [run,brief_ask]
    exact ih (a f) _ (f :: past) h (by simp)
  | flip x y l r =>
    simp only [pool,List.append_eq_nil_iff] at h
    rw [run,brief_coin,l _ _ h.1 positive,r _ _ h.2 positive]
    grind

theorem transfer (base u v : Oracle F A) (tree : Audit F A) (cap : Nat) (past : List F)
    (agree : ∀ f ∈ pool base tree cap past, same base u v f) :
    run base tree (brief cap past.length) ≤
      run u tree (miss true) + run v tree (miss false) := by
  induction tree generalizing cap past with
  | stop x =>
    cases x <;> simp [run,brief,miss] <;> grind
  | ask f k ih =>
    by_cases e : pool base (k (base f)) cap (f :: past) = []
    · rw [run,brief_ask]
      have zero := empty_payoff base _ _ _ e (by simp)
      simp only [List.length_cons] at zero
      rw [zero]
      exact Rat.add_nonneg (error_nonneg _ _ _) (error_nonneg _ _ _)
    · have h := agree f (prefix_in_pool base (k (base f)) cap (f :: past) f (by simp) e)
      rw [run,brief_ask,run,run,h.1,h.2]
      exact ih (base f) cap (f :: past) agree
  | flip x y l r =>
    have hx := l (cap/2) past (fun f hf => agree f (by simp [pool,hf]))
    have hy := r (cap/2) past (fun f hf => agree f (by simp [pool,hf]))
    rw [run,brief_coin]
    change _ ≤ (run u x (miss true) + run u y (miss true))/2 +
               (run v x (miss false) + run v y (miss false))/2
    grind


/-- The two local tables have equal row count. The indicator 'bad' may
overestimate the forms that give different counts. 'extra' counts the
additional covered rows on replacing low by high. The numerical bounds
are the only inputs from the square-site and restriction calculations. -/
structure Family (X F : Type) where
  blocks : List X
  positive : 0 < blocks.length
  size : Nat
  many : 0 < size
  count : X → Bool → F → Nat
  bad : F → X → Bool
  rare : ∀ f, 2^343 * (blocks.filter (bad f)).length ≤ blocks.length
  match_count : ∀ f x, bad f x = false → count x true f = count x false f
  extra : X → Nat
  gap : ∀ x, 55 * size ≤ 137 * extra x

variable {X : Type}

namespace Family

/-- A request names the file and the form. Label true denotes the file
whose greater coverage favors referral. The other file favors direct service. -/
def answer (d : Family X F) (chosen : X → Bool) (side : Bool) :
    Oracle (Bool × F) Nat :=
  fun f => (d.blocks.map fun x =>
    d.count x (chosen x && (f.1 == side)) f.2).sum

def tied (d : Family X F) := d.answer (fun _ => false) false

def safe (d : Family X F) (forms : List (Bool × F)) (x : X) : Bool :=
  forms.all (fun f => !(d.bad f.2 x))

def sameAt (d : Family X F) (forms : List (Bool × F)) :=
  same d.tied (d.answer (d.safe forms) true) (d.answer (d.safe forms) false)

theorem quiet (d : Family X F) (forms : List (Bool × F)) (f : Bool × F)
    (hf : f ∈ forms) : d.sameAt forms f := by
  unfold sameAt
  have eq (b : Bool) : d.answer (d.safe forms) b f = d.tied f := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    by_cases h : d.safe forms x = true
    · have z := List.all_eq_true.mp h f hf
      simp only [Bool.not_eq_true'] at z
      cases e : f.1 == b <;> simp [h,d.match_count f.2 x z]
    · simp [h]
  exact ⟨eq true, eq false⟩

theorem cover_step (d : Family X F) (forms : List (Bool × F)) (f : Bool × F)
    (xs : List X) :
    (xs.filter (d.safe forms)).length ≤
     (xs.filter (d.safe (f :: forms))).length + (xs.filter (d.bad f.2)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have step : d.safe (f :: forms) x = (!d.bad f.2 x && d.safe forms x) := by
      simp [safe]
    cases h : d.bad f.2 x <;> cases j : d.safe forms x <;>
      simp only [List.filter_cons,step,h,j,Bool.not_false,Bool.not_true,
        Bool.true_and,Bool.false_and, Bool.false_eq_true, ↓reduceIte,List.length_cons] <;> omega

theorem survival (d : Family X F) (forms : List (Bool × F)) :
    2^343 * d.blocks.length ≤
      2^343 * (d.blocks.filter (d.safe forms)).length + forms.length * d.blocks.length := by
  induction forms with
  | nil =>
    have w (xs : List X) : xs.filter (d.safe []) = xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih => rw [List.filter_cons, ih]; simp [safe]
    simp [w]
  | cons f fs ih =>
    have t := Nat.mul_le_mul_left (2^343) (d.cover_step fs f d.blocks)
    rw [Nat.mul_add] at t
    have u := d.rare f.2
    rw [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def added (d : Family X F) (sel : X → Bool) : Nat :=
  ((d.blocks.filter sel).map d.extra).sum

theorem added_bound (d : Family X F) (xs : List X) :
    55 * (xs.length * d.size) ≤ 137 * (xs.map d.extra).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := d.gap x
    rw [List.length_cons,Nat.add_mul,Nat.one_mul,List.map_cons,List.sum_cons]
    omega

/-- The increase in coverage is four times the absolute completion gain. -/
def decisive (d : Family X F) (sel : X → Bool) :=
  4 * (d.blocks.length * d.size) < 10 * d.added sel

theorem margin (d : Family X F) (forms : List (Bool × F))
    (small : forms.length ≤ 2^334) : d.decisive (d.safe forms) := by
  have u := Nat.mul_le_mul_right d.blocks.length small
  have v := d.survival forms
  have n : 511 * d.blocks.length ≤ 512 * (d.blocks.filter (d.safe forms)).length := by
    omega
  have m := Nat.mul_le_mul_right d.size n
  rw [Nat.mul_assoc,Nat.mul_assoc] at m
  have positive := Nat.mul_pos d.positive d.many
  have gap := d.added_bound (d.blocks.filter (d.safe forms))
  unfold decisive added
  omega

/-- This hypothesis is only required on the two directions of replacement
within the test family, when a wrong choice costs more than 1/10. -/
def reliable (d : Family X F) (t : Audit (Bool × F) Nat) (δ : Rat) :=
  ∀ sel, d.decisive sel → ∀ side, run (d.answer sel side) t (miss side) ≤ δ

theorem identical (d : Family X F) (t : Audit (Bool × F) Nat) (δ : Rat)
    (h : d.reliable t δ) :
    run d.tied t (brief (2^334) 0) ≤ 2 * δ := by
  let L := pool d.tied t (2^334) []
  have cap : L.length ≤ 2^334 := pool_bound _ _ _ _
  have ok := h _ (d.margin L cap)
  have endpt := transfer d.tied _ _ t (2^334) [] (d.quiet L)
  change run d.tied t (brief (2^334) 0) ≤
    run (d.answer (d.safe L) true) t (miss true) +
    run (d.answer (d.safe L) false) t (miss false) at endpt
  have a := ok true
  have b := ok false
  grind


theorem monotone (a : Oracle F A) (tree : Audit F A) (g h : Reward)
    (order : ∀ b q t, g b q t ≤ h b q t) : run a tree g ≤ run a tree h := by
  induction tree generalizing g h with
  | stop b => exact order b _ _
  | ask f k ih => rw [run,run]; exact ih (a f) _ _ (fun _ _ _ => order _ _ _)
  | flip x y l r =>
    have left := l (fun b q t => g b q (t+1)) (fun b q t => h b q (t+1))
      (fun _ _ _ => order _ _ _)
    have right := r (fun b q t => g b q (t+1)) (fun b q t => h b q (t+1))
      (fun _ _ _ => order _ _ _)
    rw [run,run]
    grind

def under : Reward :=
  fun _ q t => if q ≤ 2^64 ∧ t < 271 then 1 else 0

theorem serial_numbers (d : Family X F) (t : Audit (Bool × F) Nat)
    (h : d.reliable t (1/100)) :
    run d.tied t under ≤ 2/100 := by
  have le : ∀ b q k, under b q k ≤ brief (2^334) 0 b q k := by
    intro b q k
    rw [under, brief, Nat.add_zero]
    split
    · rename_i small
      have r : 2^k ≤ (2:Nat)^270 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have bound : q * 2^k ≤ 2^334 := by
        apply Nat.le_trans (Nat.mul_le_mul small.1 r)
        decide
      rw [ite_eq_left bound]
      exact Rat.le_refl
    · split <;> decide
  have z := monotone d.tied t _ _ le
  have e := d.identical t (1/100) h
  grind

/-- Each filing may use a fresh serial under each seed. All the filings taken
together still agree under two file orders requiring opposite choices. -/
theorem all_seeds (d : Family X F) (L : List (Bool × F))
    (h : L.length ≤ 2^256 * 2^64) :
    ∃ sel, d.decisive sel ∧
      ∀ f ∈ L, same d.tied (d.answer sel true) (d.answer sel false) f :=
  ⟨d.safe L, d.margin L (Nat.le_trans h (by decide)), d.quiet L⟩

theorem seed_constants :
    (11:Nat)^220 * 2^343 < 4^220 * 6^257 ∧
    511 * 55 * 10 > 512 * 137 * 4 ∧
    2 + 5632 + 34 * (720896 + 1) < 3 * 8 * 2^20 := by
  decide

end Family
end Referral.Seeds
