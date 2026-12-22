import Std

/-!
# A publication mechanism with a fixed proof search

Codes 0 through n−1 have been checked at stage n. Each code produces at
most one report. A positive report releases the file, a negative report
locks it permanently, and an irrelevant or malformed proof has no effect.
The first report wins. Changing the AI bit never changes the checker.

We separate the executable search from assumptions about a referee's
formal system. Individual consistency is needed only at the sentence in
question. No soundness, completeness for arithmetic truth, or consistency
of the union of the referees' theories is used.
-/
namespace Referee.Race

abbrev Code := Nat → Option Bool

def tick (state new : Option Bool) : Option Bool :=
  match state with
  | none => new
  | some verdict => some verdict

def scan (code : Code) : Nat → Option Bool
  | 0 => none
  | n+1 => tick (scan code n) (code n)

def First (code : Code) (i : Nat) (b : Bool) : Prop :=
  code i = some b ∧ ∀ j, j < i → code j = none

def Genuine (code : Code) : Prop := ∀ n, scan code n ≠ some true

theorem scan_none (code : Code) (n : Nat) :
    scan code n = none ↔ ∀ j, j < n → code j = none := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    have h : scan code (n+1) = none ↔ scan code n = none ∧ code n = none := by
      rw [scan]
      cases scan code n <;> simp [tick]
    rw [h,ih]
    constructor
    · rintro ⟨earlier,last⟩ j hj
      by_cases e : j=n
      · exact e ▸ last
      · exact earlier j (by omega)
    · exact fun all => ⟨fun j hj => all j (by omega),all n (by omega)⟩

theorem locked (code : Code) {i n : Nat} {b : Bool} (hi : scan code i = some b)
    (h : i ≤ n) : scan code n = some b := by
  induction h with
  | refl => exact hi
  | step _ ih => rw [scan,ih]; rfl

theorem hit (code : Code) {i : Nat} {b : Bool} (first : First code i b) :
    scan code (i+1) = some b := by
  rw [scan,(scan_none code i).2 first.2,tick,first.1]

theorem scan_some (code : Code) (n : Nat) (b : Bool) :
    scan code n = some b ↔ ∃ i, i < n ∧ First code i b := by
  constructor
  · induction n with
    | zero => simp [scan]
    | succ n ih =>
      rw [scan]
      cases e : scan code n with
      | none =>
        intro h
        exact ⟨n,by omega,h,(scan_none code n).1 e⟩
      | some c =>
        intro h
        change some c = some b at h
        obtain ⟨i,hi,hf⟩ := ih (e.trans h)
        exact ⟨i,by omega,hf⟩
  · rintro ⟨i,hi,hf⟩
    exact locked code (hit code hf) hi

theorem first_unique (code : Code) {i j : Nat} {b c : Bool}
    (hi : First code i b) (hj : First code j c) : i = j ∧ b = c := by
  have e : i = j := by
    by_cases h : i < j
    · have := hj.2 i h
      have := hi.1
      grind
    by_cases h' : j < i
    · have := hi.2 j h'
      have := hj.1
      grind
    omega
  subst j
  exact ⟨rfl, Option.some.inj (hi.1.symm.trans hj.1)⟩

theorem genuine_iff (code : Code) :
    Genuine code ↔ ¬∃ i, code i = some true ∧ ∀ j, j<i → code j = none := by
  constructor
  · rintro h ⟨i,hi⟩
    exact h (i+1) (hit code hi)
  · intro h n hn
    obtain ⟨i,_,hi⟩ := (scan_some code n true).1 hn
    exact h ⟨i,hi⟩

theorem reject_blocks (code : Code) {i : Nat} (h : scan code i = some false) :
    Genuine code := by
  intro j hj
  have he₁ := locked code h (Nat.le_max_left i j)
  have he₂ := locked code hj (Nat.le_max_right i j)
  grind

/-- With the AI route enabled the file is available at stage zero.
Without it, execute exactly n ticks of the same mechanism. -/
def available (code : Code) (ai : Bool) (n : Nat) : Bool :=
  ai || (scan code n == some true)

def delivered (code : Code) (ai : Bool) : Prop :=
  ∃ n, available code ai n = true

def Necessary (code : Code) : Prop := delivered code true ∧ ¬delivered code false

def AtDeadline (code : Code) (n : Nat) : Prop :=
  available code true n = true ∧ available code false n = false

theorem finite_iff (code : Code) (n : Nat) :
    AtDeadline code n ↔ scan code n ≠ some true := by
  simp [AtDeadline,available]

theorem necessary_iff (code : Code) :
    Necessary code ↔ Genuine code := by
  constructor
  · intro h n hs
    exact h.2 ⟨n,by simp [available,hs]⟩
  · intro h
    refine ⟨⟨0,rfl⟩,?_⟩
    rintro ⟨n,hn⟩
    have := ((finite_iff code n).2 (h n)).2
    grind

theorem every_deadline (code : Code) :
    Necessary code ↔ ∀ n, AtDeadline code n := by
  rw [necessary_iff]
  simp only [Genuine, finite_iff]

/-- Holding every code below n fixed determines the result through n. -/
theorem same_prefix {code other : Code} (n : Nat) (h : ∀ j, j < n → code j = other j) :
    scan code n = scan other n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan,scan,ih (by intro j hj; exact h j (by omega)),h n (by omega)]

/-- At a waiting prefix, both eventual necessity answers are still possible
if the checker outside the examined prefix is left unspecified. -/
theorem open_prefix {code : Code} {n : Nat} (h : scan code n = none) :
    ∀ b, ∃ other : Code, (∀ j, j < n → code j = other j) ∧
      scan other (n+1) = some b ∧ (Necessary other ↔ b = false) := by
  intro b
  let other : Code := fun i => if i = n then some b else code i
  have pre : ∀ j, j < n → code j = other j :=
    fun j hj => by simp [other, Nat.ne_of_lt hj]
  have hs : scan other (n+1) = some b := by
    rw [scan,← same_prefix n pre,h,tick]
    simp [other]
  refine ⟨other, pre, hs, ?_⟩
  rw [necessary_iff]
  cases b with
  | false => exact ⟨fun _ => rfl,fun _ => reject_blocks other hs⟩
  | true =>
    exact ⟨fun hg => False.elim (hg (n+1) hs),fun ht => by contradiction⟩


/-! ### Finite trace internalization and self-reference -/

variable {α I : Type}

/-- One checker for a sentence R and its syntactic negation. The two
reflection equivalences are only about enumeration of proof objects. -/
structure Scanner (R : α) (neg : α → α) (prove : α → Prop) where
  code : Code
  yes : prove R ↔ ∃ k, code k = some true
  no : prove (neg R) ↔ ∃ k, code k = some false

/-- Internal proof obligations of the ambient formalism. 'observed k o'
states the checked output of code k. 'state n b' describes the register
after n checks. 'through n' excludes release through that stage, and
'beyond n' excludes release afterwards. S is the arithmetic sentence
saying the fallback never releases. The only infinitary-looking premise
on the mechanism is the internal invariant that rejection is absorbing.
The companion syntax module supplies the diagonal implications separately. -/
structure Trace (code : Code) (S : α) (neg : α → α) (prove : α → Prop) where
  observed : Nat → Option Bool → α
  state : Nat → Option Bool → α
  through : Nat → α
  beyond : Nat → α
  init : prove (state 0 none)
  compute : ∀ k, prove (observed k (code k))
  step : ∀ k b c, prove (state k b) → prove (observed k c) →
    prove (state (k+1) (tick b c))
  past : ∀ n b, b ≠ some true → prove (state n b) → prove (through n)
  permanent : ∀ n, prove (state n (some false)) → prove (beyond n)
  combine : ∀ n, prove (through n) → prove (beyond n) → prove S
  counterexample : ∀ n, prove (state n (some true)) → prove (neg S)

/-- From a diagonal biconditional only these directions of proof transfer
are needed. No assertion that a true sentence is provable. -/
structure Links (R S : α) (neg : α → α) (prove : α → Prop) : Prop where
  yes : prove S → prove R
  no : prove (neg S) → prove (neg R)

def ConsistentAt (R : α) (neg : α → α) (prove : α → Prop) : Prop :=
  prove R → prove (neg R) → False

variable {R S : α} {neg : α → α} {prove : α → Prop} {code : Code}

theorem Trace.run (t : Trace code S neg prove) (n : Nat) :
    prove (t.state n (scan code n)) := by
  induction n with
  | zero => exact t.init
  | succ n ih => exact t.step n _ _ ih (t.compute n)

theorem Trace.finite (t : Trace code S neg prove) (n : Nat)
    (h : scan code n ≠ some true) : prove (t.through n) :=
  t.past n _ h (t.run n)

theorem Trace.on_lock (t : Trace code S neg prove) {n : Nat}
    (h : scan code n = some false) : prove S := by
  have hs := t.run n
  rw [h] at hs
  exact t.combine n (t.past n _ (by decide) hs) (t.permanent n hs)

theorem Trace.on_release (t : Trace code S neg prove) {n : Nat}
    (h : scan code n = some true) : prove (neg S) := by
  have hs := t.run n
  rw [h] at hs
  exact t.counterexample n hs

/-- A global schedule with one issuer for each code. Only reports concerning
the two designated sentences matter. The positive and negative completeness
conditions are separate. No effective enumeration of all consistent theories
is claimed. -/
structure Panel (R : α) (neg : α → α) (proves : I → α → Prop) where
  code : Code
  issuer : Nat → I
  correct : ∀ k b, code k = some b → proves (issuer k) (if b then R else neg R)
  yes : ∀ i, proves i R → ∃ k, issuer k = i ∧ code k = some true
  no : ∀ i, proves i (neg R) → ∃ k, issuer k = i ∧ code k = some false

variable {proves : I → α → Prop}

/-- The contradiction is internal to the issuer of the first report.
Other referees need not share that issuer's theory. -/
theorem Panel.first_contradicts (panel : Panel R neg proves)
    (tr : ∀ i, Trace panel.code S neg (proves i))
    (link : ∀ i, Links R S neg (proves i)) {k : Nat} {b : Bool}
    (h : First panel.code k b) :
    ¬ ConsistentAt R neg (proves (panel.issuer k)) := by
  intro consistent
  have report := panel.correct k b h.1
  have decided := hit panel.code h
  cases b with
  | true =>
    have refute := (tr (panel.issuer k)).on_release decided
    exact consistent report ((link _).no refute)
  | false =>
    have affirm := (tr (panel.issuer k)).on_lock decided
    exact consistent ((link _).yes affirm) report

theorem Panel.waits (panel : Panel R neg proves)
    (tr : ∀ i, Trace panel.code S neg (proves i))
    (link : ∀ i, Links R S neg (proves i))
    (consistent : ∀ i, ConsistentAt R neg (proves i)) :
    ∀ n, scan panel.code n = none := by
  intro n
  cases he : scan panel.code n with
  | none => rfl
  | some b =>
    obtain ⟨_,_,hf⟩ := (scan_some panel.code n b).1 he
    exact False.elim (panel.first_contradicts tr link hf (consistent _))

theorem Panel.silent (panel : Panel R neg proves)
    (tr : ∀ i, Trace panel.code S neg (proves i))
    (link : ∀ i, Links R S neg (proves i))
    (consistent : ∀ i, ConsistentAt R neg (proves i)) :
    ∀ k, panel.code k = none :=
  fun k => (scan_none panel.code (k+1)).1 (panel.waits tr link consistent (k+1)) k (by omega)

/-- Simultaneous independence, operational necessity, and provability of
every standard finite deadline in every participating theory. -/
theorem Panel.result (panel : Panel R neg proves)
    (tr : ∀ i, Trace panel.code S neg (proves i))
    (link : ∀ i, Links R S neg (proves i))
    (consistent : ∀ i, ConsistentAt R neg (proves i)) :
    Necessary panel.code ∧
    (∀ i, ¬proves i R ∧ ¬proves i (neg R)) ∧
    (∀ i n, AtDeadline panel.code n ∧ proves i ((tr i).through n)) := by
  have hs := panel.silent tr link consistent
  have hg : Genuine panel.code := by
    intro n
    rw [panel.waits tr link consistent n]
    decide
  refine ⟨(necessary_iff _).2 hg, ?_, ?_⟩
  · intro i
    constructor
    · intro h
      obtain ⟨k,_,hk⟩ := panel.yes i h
      rw [hs k] at hk
      contradiction
    · intro h
      obtain ⟨k,_,hk⟩ := panel.no i h
      rw [hs k] at hk
      contradiction
  · intro i n
    exact ⟨(finite_iff _ n).2 (hg n),(tr i).finite n (hg n)⟩

def Scanner.singleton (sc : Scanner R neg prove) :
    Panel R neg (fun _ : Unit => prove) where
  code := sc.code
  issuer _ := ()
  correct k b h := by
    cases b
    · exact sc.no.mpr ⟨k,h⟩
    · exact sc.yes.mpr ⟨k,h⟩
  yes _ h := by obtain ⟨k,hk⟩ := sc.yes.mp h; exact ⟨k,rfl,hk⟩
  no _ h := by obtain ⟨k,hk⟩ := sc.no.mp h; exact ⟨k,rfl,hk⟩

theorem single_referee (sc : Scanner R neg prove)
    (tr : Trace sc.code S neg prove) (link : Links R S neg prove)
    (consistent : ConsistentAt R neg prove) :
    Necessary sc.code ∧ ¬prove R ∧ ¬prove (neg R) ∧
      ∀ n, AtDeadline sc.code n ∧ prove (tr.through n) := by
  obtain ⟨necessity,indep,finite⟩ :=
    sc.singleton.result (fun _ => tr) (fun _ => link) (fun _ => consistent)
  exact ⟨necessity,(indep ()).1,(indep ()).2,finite ()⟩


/-! ### A fair global schedule, one candidate proof per step -/

def enumerate : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 =>
    let (i,j) := enumerate n
    if j = 0 then (0,i+1) else (i+1,j-1)

theorem walk {k n : Nat} (start : enumerate k = (0,n)) (i : Nat) (hi : i ≤ n) :
    enumerate (k+i) = (i,n-i) := by
  induction i with
  | zero => simpa using start
  | succ i ih =>
    have step := ih (by omega)
    rw [Nat.add_succ,enumerate,step]
    simp [show n-i ≠ 0 by omega]
    omega

theorem diagonal (n : Nat) : ∃ k, enumerate k = (0,n) := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    have h := walk hk n (by omega)
    exact ⟨k+n+1,by rw [enumerate,h]; simp⟩

theorem fair (i j : Nat) : ∃ k, enumerate k = (i,j) := by
  obtain ⟨k,hk⟩ := diagonal (i+j)
  have h := walk hk i (by omega)
  exact ⟨k+i,by rw [h]; simp⟩

/-- One printed conclusion per proof code. An invalid proof returns none.
'lists' states syntactic proof enumeration, not semantic soundness. -/
structure Archive (α : Type) where
  check : Nat → Nat → Option α
  proves : Nat → α → Prop
  lists : ∀ i φ, proves i φ ↔ ∃ j, check i j = some φ

def Archive.output (A : Archive α) (k : Nat) : Option α :=
  A.check (enumerate k).1 (enumerate k).2

theorem Archive.scheduled (A : Archive α) (i : Nat) (φ : α) :
    A.proves i φ ↔ ∃ k, (enumerate k).1 = i ∧ A.output k = some φ := by
  rw [A.lists]
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨k,hk⟩ := fair i j
    exact ⟨k,by rw [hk],by rw [Archive.output,hk]; exact hj⟩
  · rintro ⟨k,hi,hk⟩
    refine ⟨(enumerate k).2,?_⟩
    rw [←hi]
    exact hk

def classify [DecidableEq α] (R : α) (neg : α → α) (report : Option α) : Option Bool :=
  if report = some R then some true
  else if report = some (neg R) then some false
  else none

theorem classify_true [DecidableEq α] (R : α) (neg : α → α) (report : Option α) :
    classify R neg report = some true ↔ report = some R := by
  unfold classify
  split <;> grind

theorem classify_false [DecidableEq α] (sep : neg R ≠ R) (report : Option α) :
    classify R neg report = some false ↔ report = some (neg R) := by
  unfold classify
  split <;> grind

theorem classify_none [DecidableEq α] (R : α) (neg : α → α) (report : Option α) :
    classify R neg report = none ↔ ¬(report = some R ∨ report = some (neg R)) := by
  unfold classify
  split <;> grind

def Archive.panel [DecidableEq α] (A : Archive α) (R : α) (neg : α → α)
    (sep : neg R ≠ R) : Panel R neg A.proves where
  code k := classify R neg (A.output k)
  issuer k := (enumerate k).1
  correct k b h := by
    cases b with
    | true => exact (A.scheduled _ _).2 ⟨k,rfl,(classify_true _ _ _).1 h⟩
    | false => exact (A.scheduled _ _).2 ⟨k,rfl,(classify_false sep _).1 h⟩
  yes i h := by
    obtain ⟨k,hk,e⟩ := (A.scheduled _ _).1 h
    exact ⟨k,hk,(classify_true _ _ _).2 e⟩
  no i h := by
    obtain ⟨k,hk,e⟩ := (A.scheduled _ _).1 h
    exact ⟨k,hk,(classify_false sep _).2 e⟩

/-! ### Freezing a fallback and rebinding it -/

/-- A stronger theory can decide an old sentence without changing its old
fallback. If the new scanner enumerates the stronger theory, its code stream
must change. This assertion does not extend the theory by either sentence. -/
theorem stronger_changes_stream (sc : Scanner R neg prove)
    (tr : Trace sc.code S neg prove) (link : Links R S neg prove)
    (consistent : ConsistentAt R neg prove)
    {strong : α → Prop} (new : Scanner R neg strong)
    (decided : strong R ∨ strong (neg R)) :
    Necessary sc.code ∧ ∃ k, sc.code k ≠ new.code k := by
  have old := single_referee sc tr link consistent
  refine ⟨old.1,?_⟩
  rcases decided with pos | minus
  · obtain ⟨k,hk⟩ := new.yes.mp pos
    exact ⟨k,fun h => old.2.1 (sc.yes.mpr ⟨k,h.trans hk⟩)⟩
  · obtain ⟨k,hk⟩ := new.no.mp minus
    exact ⟨k,fun h => old.2.2.1 (sc.no.mpr ⟨k,h.trans hk⟩)⟩

/-- If a participating referee proves the old sentence, a newly bound race
for this panel yields a *different* sentence. A single archive can still
contain the proof of the old one as an irrelevant output. -/
theorem rebound_differs (panel : Panel R neg proves)
    (tr : ∀ i, Trace panel.code S neg (proves i))
    (link : ∀ i, Links R S neg (proves i))
    (consistent : ∀ i, ConsistentAt R neg (proves i))
    {old : α} {i : I} (proved : proves i old ∨ proves i (neg old)) :
    R ≠ old := by
  intro e
  subst old
  obtain ⟨hn,hp⟩ := (panel.result tr link consistent).2.1 i
  exact proved.elim hn hp

/-- A deduction-theorem instance for each of two one-sentence extensions.
Consistency here means nonderivability of an explicitly fixed contradiction. -/
theorem independent_extensions (sc : Scanner R neg prove)
    (tr : Trace sc.code S neg prove) (link : Links R S neg prove)
    (consistent : ConsistentAt R neg prove)
    (extend : α → α → Prop) (absurd : α)
    (deduct : extend R absurd → prove (neg R))
    (classicalDeduct : extend (neg R) absurd → prove R) :
    ¬ extend R absurd ∧ ¬ extend (neg R) absurd := by
  have old := single_referee sc tr link consistent
  exact ⟨fun h => old.2.2.1 (deduct h),fun h => old.2.1 (classicalDeduct h)⟩

end Referee.Race
