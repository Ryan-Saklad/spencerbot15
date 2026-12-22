import Std

/-!
# An explicit, closed diagonal sentence for the proof race

The object language has a distinguished free parameter, numbered bound
variables, arithmetic comparisons, a proof predicate and function symbols for
two operations on finite strings. All coding functions below are total.
Numerals have compact syntax. Equalities for their syntax functions and the
standard equality replacement rule are the only theory interface required.
-/
namespace Referee.Diagonal

abbrev Word := List Nat

/-- Little-endian base-16 tokens. An extra unit distinguishes the empty
    word from a final token of zero. -/
def pack : Word → Nat
  | [] => 0
  | t :: w => (t + 16*pack w)+1

def unpack : Nat → Word
  | 0 => []
  | n+1 => n%16 :: unpack (n/16)
termination_by n => n
decreasing_by omega

def Bounded (w : Word) := ∀ x ∈ w, x < 16

theorem unpack_pack (w : Word) (h : Bounded w) : unpack (pack w) = w := by
  induction w with
  | nil => simp [pack, unpack]
  | cons t w ih =>
    have ht := h t (List.mem_cons_self ..)
    rw [pack, unpack, show (t+16*pack w)%16 = t by omega,
      show (t+16*pack w)/16 = pack w by omega,
      ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))]

/-- Bijective base two with digits 2,3 and terminator 1. No digit can
    collide with token 0 reserved for the formal parameter. -/
def digits : Nat → Word
  | 0 => [1]
  | n+1 => (2+n%2) :: digits (n/2)
termination_by n => n
decreasing_by omega

theorem digits_unique (i j : Nat) (xs ys : Word)
    (h : digits i ++ xs = digits j ++ ys) : i = j ∧ xs = ys := by
  cases i with
  | zero =>
    cases j with
    | zero => simp [digits] at h; exact ⟨rfl,h⟩
    | succ j =>
      rw [digits,digits] at h
      have he := (List.cons.inj h).1
      omega
  | succ i =>
    cases j with
    | zero =>
      rw [digits,digits] at h
      have he := (List.cons.inj h).1
      omega
    | succ j =>
      rw [digits,digits] at h
      obtain ⟨ha,hb⟩ := List.cons.inj h
      obtain ⟨hc,hd⟩ := digits_unique (i/2) (j/2) xs ys hb
      exact ⟨by omega,hd⟩
termination_by i
decreasing_by omega

theorem digits_bounded (i : Nat) : Bounded (digits i) := by
  cases i with
  | zero => simp [digits, Bounded]
  | succ n =>
    intro x hx
    rw [digits, List.mem_cons] at hx
    rcases hx with h|h
    · omega
    · exact digits_bounded (n/2) x h
termination_by i
decreasing_by omega

inductive Term where
  | slot
  | num (i : Nat)
  | idx (i : Nat)
  | negCode (a : Term)
  | subCode (a b : Term)
  deriving DecidableEq

inductive Formula where
  | equal (a b : Term)
  | lt (a b : Term)
  | proof (index sentence : Term)
  | neg (p : Formula)
  | both (p q : Formula)
  | ex (p : Formula)
  deriving DecidableEq

def Term.tokens : Term → Word
  | .slot => [0]
  | .num n => 4 :: digits n
  | .idx n => 5 :: digits n
  | .negCode a => 6 :: a.tokens
  | .subCode a b => 7 :: (a.tokens ++ b.tokens)

def Formula.tokens : Formula → Word
  | .equal a b => 8 :: (a.tokens ++ b.tokens)
  | .lt a b => 9 :: (a.tokens ++ b.tokens)
  | .proof a b => 10 :: (a.tokens ++ b.tokens)
  | .neg p => 11 :: p.tokens
  | .both p q => 12 :: (p.tokens ++ q.tokens)
  | .ex p => 13 :: p.tokens

theorem Term.bounded (a : Term) : Bounded a.tokens := by
  induction a <;> simp [tokens,Bounded] at * <;>
    first | exact digits_bounded _ | grind

theorem Formula.bounded (p : Formula) : Bounded p.tokens := by
  induction p with
  | equal a b | lt a b | proof a b =>
    have ha := a.bounded
    have hb := b.bounded
    simp [tokens,Bounded] at *
    grind
  | neg _ ih | ex _ ih =>
    simp [tokens,Bounded] at *
    exact ih
  | both _ _ ih jh =>
    simp [tokens,Bounded] at *
    grind

theorem Term.unique (a b : Term) (xs ys : Word) (h : a.tokens ++ xs = b.tokens ++ ys) :
    a = b ∧ xs = ys := by
  induction a generalizing b xs ys with
  | slot => cases b <;> simp [tokens] at h ⊢; exact h
  | num i | idx i =>
    cases b <;> simp [tokens] at h ⊢
    exact digits_unique _ _ _ _ h
  | negCode a ih =>
    cases b <;> simp [tokens] at h ⊢
    exact ih _ _ _ h
  | subCode a c ih jh =>
    cases b <;> simp [tokens] at h ⊢
    obtain ⟨ha,hb⟩ := ih _ _ _ h
    obtain ⟨hc,hd⟩ := jh _ _ _ hb
    exact ⟨⟨ha,hc⟩,hd⟩

theorem Formula.unique (p q : Formula) (xs ys : Word) (h : p.tokens ++ xs = q.tokens ++ ys) :
    p = q ∧ xs = ys := by
  induction p generalizing q xs ys with
  | equal a b | lt a b | proof a b =>
    cases q <;> simp [tokens] at h ⊢
    obtain ⟨ha,hb⟩ := Term.unique _ _ _ _ h
    obtain ⟨hc,hd⟩ := Term.unique _ _ _ _ hb
    exact ⟨⟨ha,hc⟩,hd⟩
  | neg p ih | ex p ih =>
    cases q <;> simp [tokens] at h ⊢
    exact ih _ _ _ h
  | both a b ih jh =>
    cases q <;> simp [tokens] at h ⊢
    obtain ⟨ha,hb⟩ := ih _ _ _ h
    obtain ⟨hc,hd⟩ := jh _ _ _ hb
    exact ⟨⟨ha,hc⟩,hd⟩

def Formula.code (p : Formula) := pack p.tokens

theorem Formula.injective {p q : Formula} (h : p.code = q.code) : p = q := by
  have he := congrArg unpack h
  unfold code at he
  rw [unpack_pack _ p.bounded, unpack_pack _ q.bounded] at he
  exact (Formula.unique p q [] [] (by simp [he])).1

/-- Substitution is capture-free for the terms used below. Those terms
    contain no bound-variable indices. -/
def Term.fill : Term → Term → Term
  | .slot, v => v
  | .num n, _ => .num n
  | .idx n, _ => .idx n
  | .negCode a, v => .negCode (a.fill v)
  | .subCode a b, v => .subCode (a.fill v) (b.fill v)

def Formula.fill : Formula → Term → Formula
  | .equal a b, v => .equal (a.fill v) (b.fill v)
  | .lt a b, v => .lt (a.fill v) (b.fill v)
  | .proof a b, v => .proof (a.fill v) (b.fill v)
  | .neg p, v => .neg (p.fill v)
  | .both p q, v => .both (p.fill v) (q.fill v)
  | .ex p, v => .ex (p.fill v)

theorem Term.compose (p u v : Term) : (p.fill u).fill v = p.fill (u.fill v) := by
  induction p <;> simp_all [fill]

theorem Formula.compose (p : Formula) (u v : Term) :
    (p.fill u).fill v = p.fill (u.fill v) := by
  induction p <;> simp_all [fill,Term.compose]

/-- The parameter is distinguished from the numbered, bound variables. -/
def Term.inScope (parameter : Bool) (depth : Nat) : Term → Prop
  | .slot => parameter = true
  | .idx n => n < depth
  | .num _ => True
  | .subCode a b => a.inScope parameter depth ∧ b.inScope parameter depth
  | .negCode t => t.inScope parameter depth

def Formula.inScope (parameter : Bool) (depth : Nat) : Formula → Prop
  | .equal a b | .lt a b | .proof a b => a.inScope parameter depth ∧ b.inScope parameter depth
  | .both p q => p.inScope parameter depth ∧ q.inScope parameter depth
  | .neg p => p.inScope parameter depth
  | .ex p => p.inScope parameter (depth+1)

def Formula.closed (p : Formula) := p.inScope false 0

theorem Term.close (t u : Term) (d : Nat)
    (h : t.inScope true d) (hu : ∀ n, u.inScope false n) :
    (t.fill u).inScope false d := by
  induction t <;> simp_all [fill,inScope]

theorem Formula.close (p : Formula) (u : Term) (d : Nat)
    (h : p.inScope true d) (hu : ∀ n, u.inScope false n) :
    (p.fill u).inScope false d := by
  induction p generalizing d with
  | equal a b | lt a b | proof a b =>
    simp only [fill,inScope] at *
    exact ⟨a.close _ _ h.1 hu,b.close _ _ h.2 hu⟩
  | neg p ih => exact ih d h
  | ex p ih => exact ih (d+1) h
  | both p q ih jh => exact ⟨ih d h.1,jh d h.2⟩

/-- Concrete syntax operations on raw naturals. They simply manipulate
    token streams, even on inputs that are not well-formed formulas. -/
def replace (n : Nat) (w : Word) := w.flatMap fun t => if t = 0 then (Term.num n).tokens else [t]

def substNumber (c n : Nat) := pack (replace n (unpack c))

def negateNumber (c : Nat) := pack (11 :: unpack c)

theorem replace_digits (n k : Nat) : replace n (digits k) = digits k := by
  cases k with
  | zero => simp [replace,digits]
  | succ k =>
    rw [digits]
    have ih := replace_digits n (k/2)
    unfold replace at *
    simp [ih]
termination_by k
decreasing_by omega

theorem replace_append (n : Nat) (xs ys : Word) :
    replace n (xs++ys) = replace n xs ++ replace n ys :=
  List.flatMap_append

theorem replace_cons (n t : Nat) (w : Word) (ht : t ≠ 0) :
    replace n (t :: w) = t :: replace n w := by simp [replace,ht]

theorem Term.replace_tokens (p : Term) (n : Nat) :
    replace n p.tokens = (p.fill (.num n)).tokens := by
  induction p with
  | slot => simp [replace,tokens,fill]
  | num i | idx i => simp [tokens,fill,replace_cons,replace_digits]
  | negCode a h => simp [tokens,fill,replace_cons,h]
  | subCode a b h k => simp [tokens,fill,replace_cons,replace_append,h,k]

theorem Formula.replace_tokens (p : Formula) (n : Nat) :
    replace n p.tokens = (p.fill (.num n)).tokens := by
  induction p <;> simp_all [tokens,fill,replace_cons,replace_append,Term.replace_tokens]

theorem subst_code (p : Formula) (n : Nat) :
    substNumber p.code n = (p.fill (.num n)).code := by
  rw [substNumber, Formula.code, unpack_pack _ p.bounded, p.replace_tokens]
  rfl

theorem neg_code (p : Formula) : negateNumber p.code = p.neg.code := by
  rw [negateNumber,Formula.code,unpack_pack _ p.bounded]
  rfl

def Formula.implies (p q : Formula) := (p.both q.neg).neg

def Formula.equiv (p q : Formula) := (p.implies q).both (q.implies p)

def either (p q : Formula) := (p.neg.both q.neg).neg

/-- Theory interface. In addition to elementary propositional rules and
    replacement of equals in a formula with a ground argument, only two
    uniform numeral computations are assumed. No fixed-point principle
    or judgment specific to the race is a field. -/
structure Theory where
  provable : Formula → Prop
  computeSub : ∀ c n,
    provable (.equal (.subCode (.num c) (.num n)) (.num (substNumber c n)))
  computeNeg : ∀ c,
    provable (.equal (.negCode (.num c)) (.num (negateNumber c)))
  congruence : ∀ (p : Formula) (a b : Term), p.inScope true 0 →
    a.inScope false 0 → b.inScope false 0 → provable (.equal a b) →
    provable ((p.fill a).equiv (p.fill b))
  trans : ∀ p q r : Formula, provable (p.equiv q) → provable (q.equiv r) → provable (p.equiv r)
  affirm : ∀ p q : Formula, provable (p.equiv q) → provable q → provable p
  deny : ∀ p q : Formula, provable (p.equiv q) → provable q.neg → provable p.neg

/-- θ(x) = F(subCode(x,x)) where x is the only free parameter. -/
def template (F : Formula) := F.fill (.subCode .slot .slot)

/-- θ(⌜θ⌝). This is a finite term construction, with no reference to its
    own output in its definition. -/
def diagonal (F : Formula) := (template F).fill (.num (template F).code)

theorem diagonal_expand (F : Formula) :
    diagonal F = F.fill (.subCode (.num (template F).code) (.num (template F).code)) := by
  unfold diagonal
  rw [show template F = F.fill (.subCode .slot .slot) from rfl, Formula.compose]
  rfl

theorem diagonal_closed (F : Formula) (h : F.inScope true 0) : (diagonal F).closed := by
  rw [diagonal_expand]
  exact F.close _ _ h (by intro i; simp [Term.inScope])

theorem diagonal_lemma (T : Theory) (F : Formula) (h : F.inScope true 0) :
    T.provable ((diagonal F).equiv (F.fill (.num (diagonal F).code))) := by
  have he := T.computeSub (template F).code (template F).code
  rw [subst_code] at he
  have hx := T.congruence F _ _ h (by simp [Term.inScope]) (by simp [Term.inScope]) he
  rw [← diagonal_expand] at hx
  exact hx

/-- A first positive proof at index i requires no smaller proof index for
    either side. In the inner quantifier, index 0 is j and index 1 is i. -/
def race (a b : Term) : Formula :=
  .neg (.ex (.both (.proof (.idx 0) a)
    (.neg (.ex (.both (.lt (.idx 0) (.idx 1))
      (either (.proof (.idx 0) a) (.proof (.idx 0) b)))))))

def target := race .slot (.negCode .slot)
def R := diagonal target
def S := race (.num R.code) (.num R.neg.code)

theorem target_scoped : target.inScope true 0 := by
  simp [target, race, either, Formula.inScope, Term.inScope]

theorem closed_R : R.closed := diagonal_closed _ target_scoped

theorem closed_S : S.closed := by
  simp [S, race, either, Formula.closed, Formula.inScope, Term.inScope]

theorem distinct_codes : R.code ≠ R.neg.code := by
  intro h
  have ht : ∀ p : Formula, p ≠ p.neg := by
    intro p he
    have hs := congrArg (fun q => q.tokens.length) he
    simp only [Formula.tokens,List.length_cons] at hs
    omega
  exact ht R (Formula.injective h)

theorem fixed_point (T : Theory) : T.provable (R.equiv S) := by
  have he := T.computeNeg R.code
  rw [neg_code] at he
  have h := T.congruence (race (.num R.code) .slot) _ _
    (by simp [race, either, Formula.inScope, Term.inScope])
    (by simp [Term.inScope]) (by simp [Term.inScope]) he
  exact T.trans _ (target.fill (.num R.code)) _ (diagonal_lemma T target target_scoped) h

theorem to_R (T : Theory) : T.provable S → T.provable R :=
  T.affirm R S (fixed_point T)

theorem to_neg_R (T : Theory) : T.provable S.neg → T.provable R.neg :=
  T.deny R S (fixed_point T)

/-- Standard natural-number interpretation with a chosen binary proof
    relation. The value of the slot is irrelevant for a closed sentence. -/
structure Interpretation where
  proof : Nat → Nat → Prop

def extend (env : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => env i

def Term.value (env : Nat → Nat) : Term → Nat
  | .slot => 0
  | .num n => n
  | .idx n => env n
  | .negCode a => negateNumber (a.value env)
  | .subCode a b => substNumber (a.value env) (b.value env)

def Formula.holds (J : Interpretation) (env : Nat → Nat) : Formula → Prop
  | .equal a b => a.value env = b.value env
  | .lt a b => a.value env < b.value env
  | .proof a b => J.proof (a.value env) (b.value env)
  | .neg p => ¬p.holds J env
  | .both p q => p.holds J env ∧ q.holds J env
  | .ex p => ∃ x : Nat, p.holds J (extend env x)

theorem race_meaning (J : Interpretation) (env : Nat → Nat) (a b : Term) (v w : Nat)
    (ha : ∀ e, a.value e = v) (hb : ∀ e, b.value e = w) :
    (race a b).holds J env ↔ ¬ ∃ i, J.proof i v ∧
      ∀ j, j < i → ¬ (J.proof j v ∨ J.proof j w) := by
  simp only [race,either,Formula.holds,ha,hb,Term.value,extend]
  apply not_congr
  refine exists_congr fun i => and_congr_right fun _ => ?_
  constructor
  · intro h j hj hj'
    exact h ⟨j,hj,fun p => hj'.elim p.1 p.2⟩
  · rintro h ⟨j,hj,z⟩
    exact z ⟨fun a => h j hj (.inl a), fun b => h j hj (.inr b)⟩

theorem holds_S (J : Interpretation) (env : Nat → Nat) :
    S.holds J env ↔ ¬ ∃ i, J.proof i R.code ∧
      ∀ j, j < i → ¬ (J.proof j R.code ∨ J.proof j R.neg.code) :=
  race_meaning J env (.num R.code) (.num R.neg.code) _ _ (fun _ => rfl) (fun _ => rfl)

theorem holds_R (J : Interpretation) (env : Nat → Nat) :
    R.holds J env ↔ S.holds J env := by
  let t := Term.subCode (.num (template target).code) (.num (template target).code)
  have ht : ∀ e, t.value e = R.code := by
    intro e
    exact subst_code (template target) (template target).code
  have hn : ∀ e, t.negCode.value e = R.neg.code := by
    intro e
    rw [Term.value, ht, neg_code]
  rw [holds_S, R, diagonal_expand]
  change (race t t.negCode).holds J env ↔ ¬ ∃ i, J.proof i R.code ∧
    ∀ j, j < i → ¬ (J.proof j R.code ∨ J.proof j R.neg.code)
  exact race_meaning J env _ _ _ _ ht hn

end Referee.Diagonal
