import Referee.Bridge

/-!
# Deriving the internal trace

The proof relation in the consequence rule is uninterpreted. Domains can
have elements beyond every standard numeral. The calculation below does
not appeal to soundness of a referee, or to an inference from all standard
instances to a universal sentence.
-/
namespace Referee.Arithmetic
open Diagonal Bridge

/-- Only the order at zero and a numeral successor, and comparison, are
required. In particular there is no assumption that every element is
denoted by a numeral. -/
structure Model where
  D : Type
  num : Nat → D
  lt : D → D → Prop
  proof : D → D → Prop
  negCode : D → D
  subCode : D → D → D
  zero : ∀ x, ¬ lt x (num 0)
  step : ∀ x n, lt x (num (n+1)) ↔ lt x (num n) ∨ x = num n
  compare : ∀ x y, lt x y ∨ x = y ∨ lt y x

namespace Model

variable (M : Model)

def term (e : Nat → M.D) : Term → M.D
  | .num n => M.num n
  | .slot => M.num 0
  | .idx n => e n
  | .negCode t => M.negCode (term e t)
  | .subCode t u => M.subCode (term e t) (term e u)

def push (e : Nat → M.D) (x : M.D) : Nat → M.D
  | 0 => x
  | i+1 => e i

def holds (e : Nat → M.D) : Formula → Prop
  | .equal a b => M.term e a = M.term e b
  | .lt a b => M.lt (M.term e a) (M.term e b)
  | .proof a b => M.proof (M.term e a) (M.term e b)
  | .both p q => holds e p ∧ holds e q
  | .neg p => ¬ holds e p
  | .ex p => ∃ x, holds (M.push e x) p

def yes (x : M.D) := M.proof x (M.num R.code)
def no (x : M.D) := M.proof x (M.num R.neg.code)
def quiet (x : M.D) := ¬∃ y, M.lt y x ∧ ¬(¬M.yes y ∧ ¬M.no y)
def winner (x : M.D) := M.yes x ∧ M.quiet x
def veto (x : M.D) := M.no x ∧ ¬M.yes x ∧ M.quiet x

def register (n : Nat) : Option Bool → Prop
  | none => M.quiet (M.num n)
  | some true => ¬¬∃ x, M.lt x (M.num n) ∧ M.winner x
  | some false => ∃ x, M.lt x (M.num n) ∧ M.veto x

def input (n : Nat) : Option Bool → Prop
  | none => ¬M.yes (M.num n) ∧ ¬M.no (M.num n)
  | some true => M.yes (M.num n)
  | some false => M.no (M.num n) ∧ ¬M.yes (M.num n)

theorem permanent {x : M.D} (h : M.veto x) : ¬∃ y, M.winner y := by
  rintro ⟨y,hy⟩
  rcases M.compare x y with l | e | g
  · exact hy.2 ⟨x,l,fun f => f.2 h.1⟩
  · exact h.2.1 (e.symm ▸ hy.1)
  · exact h.2.2 ⟨y,g,fun f => f.1 hy.1⟩

theorem advance (n : Nat) (b c : Option Bool) (hb : M.register n b) (hc : M.input n c) :
    M.register (n+1) (Race.tick b c) := by
  cases b with
  | some b =>
    cases b with
    | true =>
      intro bad
      apply hb
      rintro ⟨x,hx,win⟩
      exact bad ⟨x,(M.step x n).mpr (.inl hx),win⟩
    | false =>
      obtain ⟨x,hx,vetoed⟩ := hb
      exact ⟨x,(M.step x n).mpr (.inl hx),vetoed⟩
  | none =>
    cases c with
    | none =>
      rintro ⟨x,hx,h⟩
      rcases (M.step x n).mp hx with g | rfl'
      · exact hb ⟨x,g,h⟩
      · subst x
        exact h hc
    | some c =>
      have g := (M.step (M.num n) n).mpr (.inr rfl)
      cases c with
      | true => exact fun h => h ⟨_,g,hc,hb⟩
      | false => exact ⟨_,g,hc.1,hc.2,hb⟩

theorem through (n : Nat) (b : Option Bool) (hb : b ≠ some true) (h : M.register n b) :
    ¬∃ x, M.lt x (M.num n) ∧ M.winner x := by
  rintro ⟨x,hx,win⟩
  cases b with
  | none => exact h ⟨x,hx,fun f => f.1 win.1⟩
  | some b =>
    cases b with
    | true => exact hb rfl
    | false =>
      obtain ⟨_,_,hv⟩ := h
      exact M.permanent hv ⟨x,win⟩

end Model

def atom (n : Nat) (φ : Formula) : Formula := .proof (.num n) (.num φ.code)

def seen (n : Nat) : Option Bool → Formula
  | none => (atom n R).neg.both (atom n R.neg).neg
  | some true => atom n R
  | some false => (atom n R.neg).both (atom n R).neg

/-- The supplied argument is scoped under the existential binder. -/
def quietBefore (x : Term) : Formula :=
  .neg (.ex (.both (.lt (.idx 0) x)
    (either (.proof (.idx 0) (.num R.code)) (.proof (.idx 0) (.num R.neg.code)))))

def state (n : Nat) : Option Bool → Formula
  | none => quietBefore (.num n)
  | some true => (bounded n).neg
  | some false => .ex (.both (.lt (.idx 0) (.num n))
      (.both (.proof (.idx 0) (.num R.neg.code))
        (.both (.neg (.proof (.idx 0) (.num R.code))) (quietBefore (.idx 1)))))

theorem state_closed (n : Nat) (b : Option Bool) : (state n b).closed := by
  cases b with
  | none => simp [state,quietBefore,either,Formula.closed,Formula.inScope,Term.inScope]
  | some b =>
    cases b with
    | true => exact bounded_closed n
    | false => simp [state,quietBefore,either,Formula.closed,Formula.inScope,Term.inScope]

theorem state_read (M : Model) (e : Nat → M.D) (n : Nat) (b : Option Bool) :
    M.holds e (state n b) ↔ M.register n b := by
  cases b with
  | none => rfl
  | some b => cases b <;> rfl

theorem seen_read (M : Model) (e : Nat → M.D) (n : Nat) (b : Option Bool) :
    M.holds e (seen n b) ↔ M.input n b := by
  cases b with
  | none => rfl
  | some b => cases b <;> rfl

theorem bounded_read (M : Model) (e : Nat → M.D) (n : Nat) :
    M.holds e (bounded n) ↔ ¬∃ x, M.lt x (M.num n) ∧ M.winner x :=
  Iff.rfl

theorem S_read (M : Model) (e : Nat → M.D) :
    M.holds e S ↔ ¬∃ x, M.winner x :=
  Iff.rfl


theorem atom_closed (n : Nat) (φ : Formula) : (atom n φ).closed := by
  simp [atom, Formula.closed, Formula.inScope, Term.inScope]

theorem seen_closed (n : Nat) (b : Option Bool) : (seen n b).closed := by
  cases b with
  | none => exact And.intro (atom_closed n R) (atom_closed n R.neg)
  | some b =>
    cases b
    · exact And.intro (atom_closed n R.neg) (atom_closed n R)
    · exact atom_closed n R

/-- Generic closure under finite first-order consequences in the weak
order language. The premise list only contains closed proved formulas.
There is no soundness or omega rule in this interface. -/
def Consequence (T : Theory) : Prop :=
  ∀ (Γ : List Formula) (p : Formula),
    (∀ q ∈ Γ, q.closed ∧ T.provable q) → p.closed →
    (∀ (M : Model) (e : Nat → M.D), (∀ q ∈ Γ, M.holds e q) → M.holds e p) →
    T.provable p

variable {T : Theory} {p q r : Formula}

theorem Consequence.one (L : Consequence T)
    (pc : p.closed) (pp : T.provable p) (qc : q.closed)
    (h : ∀ (M : Model) (e : Nat → M.D), M.holds e p → M.holds e q) :
    T.provable q := by
  refine L [p] q ?_ qc (fun M e ready => h M e (ready p (by simp)))
  intro s hs
  have : s = p := by simpa using hs
  exact this.symm ▸ And.intro pc pp

theorem Consequence.two (L : Consequence T)
    (pc : p.closed) (pp : T.provable p) (qc : q.closed) (qp : T.provable q) (rc : r.closed)
    (h : ∀ (M : Model) (e : Nat → M.D), M.holds e p → M.holds e q → M.holds e r) :
    T.provable r := by
  refine L [p,q] r ?_ rc (fun M e ready => h M e (ready p (by simp)) (ready q (by simp)))
  intro s hs
  simp at hs
  rcases hs with rfl | rfl
  · exact ⟨pc,pp⟩
  · exact ⟨qc,qp⟩

/-- Each theory can verify (or refute) a *specific* scheduled check
against a *specific* conclusion. No uniform reflection of provability
into truth is assumed. -/
structure Ground (F : Family) (i : Nat) : Prop where
  accept : ∀ k φ, F.archive.output k = some φ → (F.theory i).provable (atom k φ)
  reject : ∀ k φ, F.archive.output k ≠ some φ → (F.theory i).provable (atom k φ).neg

variable {F : Family} {i : Nat}

theorem record (L : Consequence (F.theory i)) (G : Ground F i) (k : Nat) :
    (F.theory i).provable (seen k (F.code k)) := by
  cases hc : F.code k with
  | none =>
    have miss := (Race.classify_none R Formula.neg (F.archive.output k)).mp hc
    have a := G.reject k R (fun h => miss (.inl h))
    have b := G.reject k R.neg (fun h => miss (.inr h))
    exact L.two (p := (atom k R).neg) (q := (atom k R.neg).neg)
      (atom_closed k R) a (atom_closed k R.neg) b (seen_closed k none)
      (fun _ _ h j => And.intro h j)
  | some b =>
    cases b with
    | true =>
      exact G.accept k R ((Race.classify_true _ _ _).mp hc)
    | false =>
      have e := (Race.classify_false separate (F.archive.output k)).mp hc
      have a := G.accept k R.neg e
      have b := G.reject k R (fun h => separate (Option.some.inj (e.symm.trans h)))
      exact L.two (q := (atom k R).neg)
        (atom_closed k R.neg) a (atom_closed k R) b (seen_closed k (some false))
        (fun _ _ h j => And.intro h j)

/-- A negative winner before n excludes every positive winner, even one
above all numerals. We take the resulting global sentence as the stronger
'after n' invariant. -/
def derive (L : Consequence (F.theory i)) (G : Ground F i) :
    Race.Trace F.code S Formula.neg (F.theory i).provable where
  observed := seen
  state := state
  through := bounded
  beyond _ := S
  init := by
    refine L [] _ (by simp) (state_closed 0 none) ?_
    intro M e _
    apply (state_read M e 0 none).mpr
    rintro ⟨x,hx,_⟩
    exact M.zero x hx
  compute := record L G
  step n b c hb hc := by
    apply L.two (state_closed n b) hb (seen_closed n c) hc (state_closed _ _)
    intro M e h j
    exact (state_read M e _ _).mpr
      (M.advance n b c ((state_read M e _ _).mp h) ((seen_read M e _ _).mp j))
  past n b hb hs := by
    apply L.one (state_closed n b) hs (bounded_closed n)
    intro M e h
    exact (bounded_read M e n).mpr (M.through n b hb ((state_read M e n b).mp h))
  permanent n hs := by
    apply L.one (state_closed n (some false)) hs closed_S
    intro M e h
    obtain ⟨x,_,hv⟩ := (state_read M e n (some false)).mp h
    exact (S_read M e).mpr (M.permanent hv)
  combine _ _ h := h
  counterexample n hs := by
    apply L.one (q := S.neg) (state_closed n (some true)) hs closed_S
    intro M e h
    have win := (state_read M e n (some true)).mp h
    change ¬ M.holds e S
    intro bad
    apply win
    rintro ⟨x,_,hx⟩
    exact (S_read M e).mp bad ⟨x,hx⟩

def internalize (law : ∀ i, Consequence (F.theory i)) (facts : ∀ i, Ground F i) :
    Internal F where
  trace i := derive (law i) (facts i)
  finite _ _ := rfl

theorem result (F : Family) (law : ∀ i, Consequence (F.theory i)) (facts : ∀ i, Ground F i)
    (safe : SeparateConsistency F) :
    (∀ env, R.holds F.interpretation env) ∧
    (∀ i, ¬(F.theory i).provable R ∧ ¬(F.theory i).provable R.neg) ∧
    (∀ i n, Race.AtDeadline F.code n ∧ (F.theory i).provable (bounded n)) ∧
    (∀ n, Race.scan F.code n = none) ∧
    Desk.Cause (Desk.coarse F.fallback) ∧ Desk.Cause (Desk.refined F.fallback) ∧
    Desk.Filtered (Desk.refined F.fallback) ∧ Desk.Robust F.fallback :=
  desk_result F (internalize law facts) safe


/-! ### Why the weak order rule does not supply the universal conclusion

Add a point above all numerals to the domain. The binary proof relation
agrees with the actual archive on every pair of numerals and reports R at
the extra point. This exhibits a gap for the weak order and ground facts
alone, without claiming a model of a referee's full theory.
-/

def before : Option Nat → Option Nat → Prop
  | some n, some k => n < k
  | some _, none => True
  | none, _ => False

def enlarged (F : Family) : Model where
  D := Option Nat
  num := some
  lt := before
  proof x y := match x,y with
    | some k, some n => F.interpretation.proof k n
    | none, some n => n = R.code
    | _, none => False
  negCode x := x.map negateNumber
  subCode x y := x.bind fun k => y.map (substNumber k)
  zero x := by cases x <;> simp [before]
  step x n := by
    cases x <;> simp [before]
    omega
  compare x y := by
    cases x <;> cases y <;> simp [before]
    omega

theorem enlarged_ground (F : Family) (e : Nat → (enlarged F).D) (k : Nat) (φ : Formula) :
    (enlarged F).holds e (atom k φ) ↔ F.archive.output k = some φ :=
  proof_iff F k φ

theorem enlarged_R (F : Family) (e : Nat → (enlarged F).D) :
    (enlarged F).holds e R ↔ (enlarged F).holds e S := by
  let t := Term.subCode (.num (template target).code) (.num (template target).code)
  have ht : ∀ d, (enlarged F).term d t = some R.code :=
    fun _ => congrArg some (subst_code (template target) (template target).code)
  have hn : ∀ d, (enlarged F).term d t.negCode = some R.neg.code := by
    intro d
    rw [Model.term,ht]
    exact congrArg some (neg_code R)
  rw [R,diagonal_expand]
  change (enlarged F).holds e (race t t.negCode) ↔ (enlarged F).holds e S
  simp only [S,race,either,Model.holds,ht,hn]
  rfl

theorem gap (F : Family) (h : ∀ k, F.code k = none) (e : Nat → (enlarged F).D) :
    (∀ n, (enlarged F).holds e (bounded n)) ∧ ¬(enlarged F).holds e R := by
  let M := enlarged F
  have miss : ∀ k, ¬ M.yes (some k) ∧ ¬ M.no (some k) := by
    intro k
    have hn := (irrelevant F k).mpr (h k)
    exact ⟨fun a => hn (.inl a),fun b => hn (.inr b)⟩
  constructor
  · intro n
    apply (bounded_read M e n).mpr
    rintro ⟨x,hx,win⟩
    change Option Nat at x
    cases x with
    | none => exact hx
    | some j => exact (miss j).1 win.1
  · rw [enlarged_R,S_read]
    intro deny
    apply deny
    refine ⟨none,rfl,?_⟩
    rintro ⟨x,hx,report⟩
    change Option Nat at x
    cases x with
    | none => exact hx
    | some j => exact report (miss j)

end Referee.Arithmetic
