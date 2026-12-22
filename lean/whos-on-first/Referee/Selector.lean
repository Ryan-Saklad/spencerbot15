import Referee.Arithmetic
import Referee.Order

/-!
# A one-shot selector for a finite menu of journals

The first proof of the negation of a title selects that very title.
The absence of any decisive report selects title zero. All coalitions
use the same proof stream, including the same order of referees.

The proof predicate here takes a *tagged catalog query* as its second
argument. A catalog is a finite tuple of open formulas. Its jth query
asks for a proof of the negation of entry j filled with the catalog's
own code. This gives explicit simultaneous self-reference.
-/
namespace Referee.Selector
open Diagonal Bridge Arithmetic

abbrev Index (r : Nat) := Fin (r+1)
abbrev Stream (r : Nat) := Nat → Option (Index r)
variable {r : Nat} {C : Type}

/-! ### Finite operation and the order obstruction -/

def read (c : Stream r) : Nat → Option (Index r)
  | 0 => none
  | n+1 => match read c n with
    | none => c n
    | some i => some i

def First (c : Stream r) (n : Nat) (i : Index r) :=
  c n = some i ∧ ∀ m, m < n → c m = none

def Selects (c : Stream r) (i : Index r) :=
  (∃ n, First c n i) ∨ (i = 0 ∧ ∀ n, c n = none)

theorem waiting (c : Stream r) (n : Nat) :
    read c n = none ↔ ∀ m, m < n → c m = none := by
  induction n with
  | zero => simp [read]
  | succ n ih =>
    have eq : read c (n+1) = none ↔ read c n = none ∧ c n = none := by
      rw [read]
      cases read c n <;> simp
    rw [eq,ih]
    constructor
    · rintro ⟨h,t⟩ m hm
      by_cases e : m = n
      · exact e ▸ t
      · exact h m (by omega)
    · exact fun h => ⟨fun m hm => h m (by omega),h n (by omega)⟩

theorem at_stage (c : Stream r) (n : Nat) (i : Index r) :
    read c n = some i ↔ ∃ k, k < n ∧ First c k i := by
  induction n with
  | zero => simp [read]
  | succ n ih =>
    constructor
    · rw [read]
      cases e : read c n with
      | none => exact fun h => ⟨n,by omega,h,(waiting c n).mp e⟩
      | some j =>
        intro h
        obtain ⟨k,hk,a⟩ := ih.mp (e.trans h)
        exact ⟨k,by omega,a⟩
    · rintro ⟨k,hk,a⟩
      by_cases kn : k = n
      · subst k
        rw [read,(waiting c n).mpr a.2]
        exact a.1
      · rw [read,ih.mpr ⟨k,by omega,a⟩]

theorem first_unique {c : Stream r} {n m : Nat} {i j : Index r}
    (a : First c n i) (b : First c m j) : i = j := by
  rcases Nat.lt_trichotomy n m with lt | eq | gt
  · have := b.2 n lt
    have := a.1
    grind
  · subst m
    exact Option.some.inj (a.1.symm.trans b.1)
  · have := a.2 m gt
    have := b.1
    grind

theorem selection (c : Stream r) : ∃ i, Selects c i ∧ ∀ j, Selects c j → j = i := by
  by_cases h : ∀ n, c n = none
  · refine ⟨0,.inr ⟨rfl,h⟩,?_⟩
    rintro j (⟨n,a⟩ | b)
    · have := a.1
      rw [h n] at this
      contradiction
    · exact b.1
  · obtain ⟨n,hn⟩ := Classical.not_forall.mp h
    cases e : read c (n+1) with
    | none => exact False.elim (hn ((waiting _ _).mp e n (by omega)))
    | some i =>
      obtain ⟨k,_,a⟩ := (at_stage _ _ _).mp e
      refine ⟨i,.inl ⟨k,a⟩,?_⟩
      rintro j (⟨m,b⟩ | b)
      · exact first_unique b a
      · exact False.elim (hn (b.2 n))

abbrev Games (r : Nat) (C : Type) := Index r → C → Bool
abbrev Desk (r : Nat) (C : Type) := Stream r → Nat → C → Bool

def ExtendsDefault (g : Games r C) := ∀ i x, g 0 x = true → g i x = true

def Online (d : Desk r C) :=
  ∀ (c t : Stream r) n, (∀ m, m < n → c m = t m) → d c n = d t n

def Represents (d : Desk r C) (g : Games r C) :=
  ∀ c i, Selects c i → ∀ x, (∃ n, d c n x = true) ↔ g i x = true

def journal (g : Games r C) : Desk r C := fun c n x =>
  g 0 x || match read c n with
    | none => false
    | some i => g i x

theorem online (g : Games r C) : Online (journal g) := by
  intro c t n same
  have eq : read c n = read t n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [read,read,ih (fun m hm => same m (by omega)),same n (by omega)]
  funext x
  simp only [journal,eq]

theorem represents (g : Games r C) (h : ExtendsDefault g) :
    Represents (journal g) g := by
  intro c i hi x
  constructor
  · rintro ⟨n,pos⟩
    rcases Bool.or_eq_true_iff.mp pos with yes | yes
    · exact h i x yes
    · cases e : read c n with
      | none => simp [e] at yes
      | some j =>
        obtain ⟨k,_,a⟩ := (at_stage _ _ _).mp e
        obtain ⟨l,_,un⟩ := selection c
        have eq := (un i hi).trans (un j (.inl ⟨k,a⟩)).symm
        rw [eq]
        simpa [e] using yes
  · intro yes
    rcases hi with ⟨k,a⟩ | ⟨rfl,_⟩
    · exact ⟨k+1,by simp [journal,(at_stage c (k+1) i).mpr ⟨k,by omega,a⟩,yes]⟩
    · exact ⟨0,by simp [journal,yes]⟩

theorem online_iff (g : Games r C) :
    (∃ d, Online d ∧ Represents d g) ↔ ExtendsDefault g := by
  constructor
  · rintro ⟨d,pre,rep⟩ i x yes
    let quiet : Stream r := fun _ => none
    obtain ⟨n,seen⟩ := (rep quiet 0 (.inr ⟨rfl,fun _ => rfl⟩) x).mpr yes
    let c : Stream r := fun m => if m = n then some i else none
    have eq : ∀ m, m < n → c m = none := fun m hm => by simp [c,Nat.ne_of_lt hm]
    have first : First c n i := ⟨by simp [c],eq⟩
    exact (rep c i (.inl ⟨n,first⟩) x).mp ⟨n,by rw [pre c quiet n eq]; exact seen⟩
  · exact fun h => ⟨journal g,online g,represents g h⟩


/-! ### Explicit catalog coding and query semantics -/

def tuple : List Formula → Formula
  | [] => .equal (.num 0) (.num 0)
  | p::ps => .both p (tuple ps)

def project : Nat → Formula → Formula
  | 0, .both p _ => p
  | n+1, .both _ ps => project n ps
  | _, p => p

theorem project_tuple (ps : List Formula) (n : Nat) (h : n < ps.length) :
    project n (tuple ps) = ps[n] := by
  induction ps generalizing n with
  | nil => simp at h
  | cons p ps ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n (by simpa using h)

def tag : Nat → Formula → Formula
  | 0, p => p
  | n+1, p => .neg (tag n p)

def operand : Nat → Term
  | 0 => .slot
  | n+1 => .negCode (operand n)

/-- Catalogs begin with conjunction. The number of leading negations
therefore carries an unambiguous, unbounded index. -/
theorem tag_unique {p q a b : Formula} (i j : Nat)
    (e : (tag i (.both p q)).code = (tag j (.both a b)).code) :
    i = j ∧ p = a ∧ q = b := by
  have h := Formula.injective e
  clear e
  induction i generalizing j with
  | zero => cases j <;> simp_all [tag]
  | succ i ih =>
    cases j with
    | zero => simp [tag] at h
    | succ j =>
      have h' := ih j (Formula.neg.inj h)
      exact ⟨congrArg Nat.succ h'.1,h'.2⟩

def specialize (p : Formula) (j : Nat) := (project j p).fill (.num p.code)

/-- The same query convention works for all catalogs, independently
of which templates the particular journal will use. -/
def Query (F : Family) (n y : Nat) :=
  ∃ (a b : Formula) (j : Nat), (tag j (.both a b)).code = y ∧
    F.archive.output n = some (specialize (.both a b) j).neg

theorem query_iff (F : Family) (n j : Nat) (p q : Formula) :
    Query F n (tag j (.both p q)).code ↔
      F.archive.output n = some (specialize (.both p q) j).neg := by
  constructor
  · rintro ⟨a,b,i,e,h⟩
    obtain ⟨rfl,rfl,rfl⟩ := tag_unique i j e
    exact h
  · exact fun h => ⟨p,q,j,rfl,h⟩

def disjoin {α : Type} (f : α → Formula) : List α → Formula
  | [] => .neg (.equal (.num 0) (.num 0))
  | i::is => either (f i) (disjoin f is)

theorem disjoin_read {α : Type} (M : Model) (e : Nat → M.D) (f : α → Formula)
    (t : Term) (l : List α) :
    M.holds e ((disjoin f l).fill t) ↔ ∃ i ∈ l, M.holds e ((f i).fill t) := by
  classical
  induction l with
  | nil => simp [disjoin,Formula.fill,Model.holds]
  | cons i l ih =>
    simp only [disjoin,either,Formula.fill,Model.holds,ih]
    simp
    grind

theorem disjoin_scope {α : Type} (f : α → Formula) (l : List α) (n : Nat)
    (h : ∀ i, (f i).inScope true n) : (disjoin f l).inScope true n := by
  induction l with
  | nil => simp [disjoin,Formula.inScope,Term.inScope]
  | cons i l ih => exact And.intro (h i) ih

def report (i : Index r) := Formula.proof (.idx 0) (operand i.val)

def firstClaim (i : Index r) :=
  Formula.ex (.both (report i)
    (.both (.neg (disjoin report ((List.finRange (r+1)).erase i)))
      (.neg (.ex (.both (.lt (.idx 0) (.idx 1)) (disjoin report (List.finRange (r+1))))))))

def body (i : Index r) :=
  Formula.both (.equal (.num i.val) (.num i.val))
    (if i = 0 then .neg (disjoin firstClaim ((List.finRange (r+1)).erase 0))
     else firstClaim i)

def catalog (r : Nat) := tuple ((List.finRange (r+1)).map body)
def title (i : Index r) := (body i).fill (.num (catalog r).code)

theorem catalog_pair (r : Nat) : ∃ p q, catalog r = .both p q := by
  simp [catalog,List.finRange_succ,tuple]

theorem special (i : Index r) : specialize (catalog r) i.val = title i := by
  unfold specialize catalog title
  rw [project_tuple _ _ (by simp)]
  simp [catalog]

theorem lookup (F : Family) (n : Nat) (i : Index r) :
    Query F n (tag i.val (catalog r)).code ↔ F.archive.output n = some (title i).neg := by
  rw [←special]
  obtain ⟨p,q,e⟩ := catalog_pair r
  rw [e,query_iff]

theorem different {i j : Index r} (e : title i = title j) : i = j := by
  simp only [title,body,Formula.fill,Term.fill,Formula.both.injEq,Formula.equal.injEq,
    Term.num.injEq] at e
  exact Fin.ext e.1.1

theorem operand_scope (n d : Nat) : (operand n).inScope true d := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem report_scope (i : Index r) (d : Nat) : (report i).inScope true (d+1) :=
  ⟨Nat.zero_lt_succ _,operand_scope _ _⟩

theorem claim_scope (i : Index r) : (firstClaim i).inScope true 0 :=
  ⟨report_scope _ 0, disjoin_scope _ _ _ (fun j => report_scope j 0),
   ⟨by simp [Term.inScope],by simp [Term.inScope]⟩, disjoin_scope _ _ _ (fun j => report_scope j 1)⟩

theorem scope (i : Index r) : (body i).inScope true 0 := by
  unfold body
  split
  · exact ⟨⟨trivial,trivial⟩,disjoin_scope _ _ _ claim_scope⟩
  · exact ⟨⟨trivial,trivial⟩,claim_scope _⟩

theorem closed (i : Index r) : (title i).closed :=
  Formula.close _ _ _ (scope i) (by simp [Term.inScope])

/-! ### Model-theoretic reading of the titles -/

def payload (M : Model) (p : Formula) : Nat → M.D
  | 0 => M.num p.code
  | n+1 => M.negCode (payload M p n)

theorem operand_value (M : Model) (p : Formula) (e : Nat → M.D) (n : Nat) :
    M.term e ((operand n).fill (.num p.code)) = payload M p n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg M.negCode ih

def Hit (M : Model) (x : M.D) (i : Index r) :=
  M.proof x (payload M (catalog r) i.val)

def Wins (M : Model) (i : Index r) :=
  ∃ x, Hit M x i ∧ (∀ j : Index r, j ≠ i → ¬ Hit M x j) ∧
    ∀ y, M.lt y x → ∀ j : Index r, ¬ Hit M y j

def Outcome (M : Model) (i : Index r) :=
  if i = 0 then ∀ j : Index r, j ≠ 0 → ¬ Wins M j else Wins M i

theorem claim_read (M : Model) (e : Nat → M.D) (i : Index r) :
    M.holds e ((firstClaim i).fill (.num (catalog r).code)) ↔ Wins M i := by
  simp only [firstClaim,Formula.fill,Model.holds,disjoin_read,report,Term.fill,Model.term,
    Model.push,operand_value,List.mem_finRange,(List.nodup_finRange _).mem_erase_iff,
    and_true,true_and,not_exists,not_and]
  rfl

theorem title_read (M : Model) (e : Nat → M.D) (i : Index r) :
    M.holds e (title i) ↔ Outcome M i := by
  unfold title body Outcome
  split
  · simp only [Formula.fill,Model.holds,disjoin_read,claim_read,
      (List.nodup_finRange _).mem_erase_iff,List.mem_finRange,and_true,not_exists,not_and,
      true_and]
  · simp [Formula.fill,Model.holds,claim_read]

theorem unique_win (M : Model) {i j : Index r} (hi : Wins M i) (hj : Wins M j) : i = j := by
  obtain ⟨x,px,nx,ex⟩ := hi
  obtain ⟨y,py,_,ey⟩ := hj
  rcases M.compare x y with lt | eq | gt
  · exact False.elim (ey x lt i px)
  · subst y
    exact Classical.byContradiction (fun ne => nx j (Ne.symm ne) py)
  · exact False.elim (ex y gt j py)

theorem win_outcome (M : Model) {i : Index r} (h : Wins M i) : Outcome M i := by
  unfold Outcome
  split
  · rename_i e
    exact fun j ne hj => ne ((unique_win M hj h).trans e)
  · exact h

theorem unique_outcome (M : Model) {i j : Index r} (hi : Outcome M i) (hj : Outcome M j) :
    i = j := by
  unfold Outcome at *
  split at hi <;> split at hj
  · simp_all
  · exact False.elim (hi j (by assumption) hj)
  · exact False.elim (hj i (by assumption) hi)
  · exact unique_win M hi hj

theorem exhaustive (M : Model) (r : Nat) :
    ∃ i : Index r, Outcome M i ∧ ∀ j : Index r, Outcome M j → j = i := by
  by_cases h : ∃ i : Index r, Wins M i
  · obtain ⟨i,hi⟩ := h
    exact ⟨i,win_outcome M hi,fun _ q => unique_outcome M q (win_outcome M hi)⟩
  · have o : Outcome M (0 : Index r) := by
      simp only [Outcome, ↓reduceIte]
      exact fun j _ p => h ⟨j,p⟩
    exact ⟨0,o,fun _ q => unique_outcome M q o⟩

def partition (r : Nat) := disjoin body (List.finRange (r+1)) |>.fill (.num (catalog r).code)

theorem proves_partition (T : Theory) (L : Consequence T) (r : Nat) :
    T.provable (partition r) := by
  apply L [] _ (by simp) (Formula.close _ _ _ (disjoin_scope _ _ _ scope) (by simp [Term.inScope]))
  intro M e _
  obtain ⟨i,hi,_⟩ := exhaustive M r
  exact (disjoin_read _ _ _ _ _).mpr ⟨i,List.mem_finRange _,(title_read M e i).mpr hi⟩


/-! ### The common schedule and finite ground calculations -/

def reports (F : Family) (r : Nat) : Stream r := fun n =>
  (List.finRange (r+1)).find? (fun i => decide (F.archive.output n = some (title i).neg))

theorem reports_iff (F : Family) (n : Nat) (i : Index r) :
    reports F r n = some i ↔ F.archive.output n = some (title i).neg := by
  constructor
  · intro h
    have eq := List.find?_some h
    exact of_decide_eq_true eq
  · intro h
    cases e : reports F r n with
    | none =>
      have := List.find?_eq_none.mp e i (List.mem_finRange _)
      exact False.elim (this (decide_eq_true h))
    | some j =>
      have eq := List.find?_some e
      have hj : F.archive.output n = some (title j).neg := of_decide_eq_true eq
      exact congrArg some (different (Formula.neg.inj (Option.some.inj (hj.symm.trans h))))

theorem scheduled (F : Family) (a : Nat) (i : Index r) :
    (F.theory a).provable (title i).neg ↔
      ∃ n, (Race.enumerate n).1 = a ∧ reports F r n = some i := by
  simp only [reports_iff]
  exact F.archive.scheduled _ _

/-- Every theory can verify each tagged question with concrete arguments.
The schedule prints a syntactic proof conclusion, with no reflection rule. -/
structure Ground (F : Family) (a : Nat) : Prop where
  yes : ∀ n y, Query F n y → (F.theory a).provable (.proof (.num n) (.num y))
  no : ∀ n y, ¬ Query F n y → (F.theory a).provable (.neg (.proof (.num n) (.num y)))

/-- Finite lists of provable closed premises suffice for a calculation. -/
def Supported (T : Theory) (P : Model → Prop) :=
  ∃ Γ : List Formula, (∀ q ∈ Γ, q.closed ∧ T.provable q) ∧
    ∀ (M : Model) (e : Nat → M.D), (∀ q ∈ Γ, M.holds e q) → P M

variable {T : Theory} {P Q : Model → Prop}

theorem Supported.empty (h : ∀ M, P M) : Supported T P :=
  ⟨[],by simp,fun M _ _ => h M⟩

theorem Supported.one {p : Formula} (c : p.closed) (h : T.provable p)
    (f : ∀ (M : Model) (e : Nat → M.D), M.holds e p → P M) : Supported T P := by
  refine ⟨[p],?_,fun M e ready => f M e (ready p (by simp))⟩
  simpa using And.intro c h

theorem Supported.and (a : Supported T P) (b : Supported T Q) :
    Supported T (fun M => P M ∧ Q M) := by
  obtain ⟨l,pl,vl⟩ := a
  obtain ⟨j,pj,vj⟩ := b
  refine ⟨l++j,?_,?_⟩
  · exact fun p h => (List.mem_append.mp h).elim (pl p) (pj p)
  · exact fun M e rdy => ⟨vl M e (fun p hp => rdy p (List.mem_append_left j hp)),
      vj M e (fun p hp => rdy p (List.mem_append_right l hp))⟩

theorem Supported.map (a : Supported T P) (h : ∀ M, P M → Q M) : Supported T Q := by
  obtain ⟨l,pl,vl⟩ := a
  exact ⟨l,pl,fun M e ready => h M (vl M e ready)⟩

theorem Supported.list {α : Type} (l : List α) (p : α → Model → Prop)
    (a : ∀ i, Supported T (p i)) : Supported T (fun M => ∀ i ∈ l, p i M) := by
  induction l with
  | nil => exact Supported.empty (by simp)
  | cons i l ih =>
    apply ((a i).and ih).map
    intro M h j hj
    rcases List.mem_cons.mp hj with eq | rem
    · exact eq.symm ▸ h.1
    · exact h.2 j rem

theorem Supported.conclude (a : Supported T P) (L : Consequence T) {p : Formula}
    (c : p.closed) (h : ∀ (M : Model) (e : Nat → M.D), P M → M.holds e p) :
    T.provable p := by
  obtain ⟨l,pl,vl⟩ := a
  exact L l p pl c (fun M e ready => h M e (vl M e ready))

theorem numeral (T : Theory) (p : Formula) (n : Nat) :
    Supported T (fun M => payload M p n = M.num (tag n p).code) := by
  induction n with
  | zero => exact Supported.empty (fun _ => rfl)
  | succ n ih =>
    have eq := T.computeNeg (tag n p).code
    rw [neg_code] at eq
    have g : Supported T (fun M => M.negCode (M.num (tag n p).code) =
        M.num (tag n p).neg.code) :=
      Supported.one (by simp [Formula.closed,Formula.inScope,Term.inScope]) eq
        (fun _ _ h => h)
    exact (ih.and g).map (fun M h => (congrArg M.negCode h.1).trans h.2)

variable {F : Family} {a : Nat}

def Agrees (c : Stream r) (n : Nat) (M : Model) :=
  ∀ i : Index r, Hit M (M.num n) i ↔ c n = some i

theorem at_numeral (g : Ground F a) (n : Nat) (i : Index r) :
    Supported (F.theory a) (fun M => Hit M (M.num n) i ↔ reports F r n = some i) := by
  let y := (tag i.val (catalog r)).code
  have p : Supported (F.theory a) (fun M => M.proof (M.num n) (M.num y) ↔ Query F n y) := by
    by_cases h : Query F n y
    · exact Supported.one (by simp [Formula.closed,Formula.inScope,Term.inScope]) (g.yes n y h)
        (fun _ _ yes => ⟨fun _ => h,fun _ => yes⟩)
    · exact Supported.one (by simp [Formula.closed,Formula.inScope,Term.inScope]) (g.no n y h)
        (fun _ _ no => ⟨fun q => False.elim (no q),fun q => False.elim (h q)⟩)
  apply ((numeral (F.theory a) (catalog r) i.val).and p).map
  intro M h
  rw [Hit,h.1,reports_iff,←lookup]
  exact h.2

theorem prefix_facts (g : Ground F a) (r n : Nat) :
    Supported (F.theory a) (fun M => ∀ m, m ≤ n → Agrees (reports F r) m M) := by
  have each : ∀ m, Supported (F.theory a) (Agrees (reports F r) m) := by
    intro m
    exact (Supported.list (List.finRange (r+1))
      (fun i M => Hit M (M.num m) i ↔ reports F r m = some i) (at_numeral g m)).map
        (fun _ h i => h i (List.mem_finRange _))
  exact (Supported.list (List.range (n+1)) (Agrees (reports F r)) each).map
    (fun _ h m hm => h m (List.mem_range.mpr (by omega)))

theorem below (M : Model) (x : M.D) (n : Nat) (h : M.lt x (M.num n)) :
    ∃ m, m < n ∧ x = M.num m := by
  induction n with
  | zero => exact False.elim (M.zero x h)
  | succ n ih =>
    rcases (M.step x n).mp h with l | e
    · obtain ⟨m,hm,rfl⟩ := ih l
      exact ⟨m,by omega,rfl⟩
    · exact ⟨n,by omega,e⟩

theorem first_forces {c : Stream r} {n : Nat} {i : Index r} (f : First c n i) (M : Model)
    (agree : ∀ m, m ≤ n → Agrees c m M) : Wins M i := by
  refine ⟨M.num n,(agree n (by omega) i).mpr f.1,?_,?_⟩
  · intro j ne hit
    exact ne (Option.some.inj (((agree n (by omega) j).mp hit).symm.trans f.1))
  · intro y lt j hit
    obtain ⟨m,hm,rfl⟩ := below M y n lt
    have := (agree m (by omega) j).mp hit
    rw [f.2 m hm] at this
    contradiction

theorem forced (g : Ground F a) (L : Consequence (F.theory a)) {i : Index r} {n : Nat}
    (f : First (reports F r) n i) : (F.theory a).provable (title i) :=
  (prefix_facts g r n).conclude L (closed i)
    (fun M e h => (title_read M e i).mpr (win_outcome M (first_forces f M h)))

/-! ### Separate consistency of menu items, with no joint consistency assumption -/

def Safe (F : Family) (r : Nat) :=
  ∀ a (i : Index r), Race.ConsistentAt (title i) Formula.neg (F.theory a).provable

structure Panel (F : Family) (r : Nat) : Prop where
  law : ∀ a, Consequence (F.theory a)
  ground : ∀ a, Ground F a
  safe : Safe F r

theorem Panel.no_first (P : Panel F r) (n : Nat) (i : Index r) :
    ¬ First (reports F r) n i := by
  intro h
  let issuer := (Race.enumerate n).1
  have deny := (scheduled F issuer i).mpr ⟨n,rfl,h.1⟩
  exact P.safe issuer i (forced (P.ground issuer) (P.law issuer) h) deny

theorem Panel.silent (P : Panel F r) (n : Nat) : reports F r n = none := by
  obtain ⟨i,yes,_⟩ := selection (reports F r)
  rcases yes with ⟨k,hk⟩ | ⟨_,h⟩
  · exact False.elim (P.no_first k i hk)
  · exact h n

theorem Panel.nonrefutable (P : Panel F r) (a : Nat) (i : Index r) :
    ¬(F.theory a).provable (title i).neg := by
  intro deny
  obtain ⟨n,_,h⟩ := (scheduled F a i).mp deny
  rw [P.silent n] at h
  contradiction

theorem Panel.independent (P : Panel F r) (hr : 0 < r) (a : Nat) (i : Index r) :
    ¬ (F.theory a).provable (title i) ∧ ¬ (F.theory a).provable (title i).neg := by
  refine ⟨?_,P.nonrefutable a i⟩
  intro yes
  obtain ⟨j,hj⟩ : ∃ j : Index r, j ≠ i := by
    by_cases h : i.val = 0
    · exact ⟨⟨1,by omega⟩,fun e => by have : 1 = i.val := congrArg Fin.val e; omega⟩
    · exact ⟨0,fun e => h (congrArg Fin.val e.symm)⟩
  apply P.nonrefutable a j
  apply (P.law a).one (q := (title j).neg) (closed i) yes (closed j)
  intro M e hi
  change ¬M.holds e (title j)
  intro h
  exact hj (unique_outcome M ((title_read M e _).mp h) ((title_read M e _).mp hi))

theorem Panel.separately_consistent (P : Panel F r) (a : Nat)
    (extend : Formula → Formula → Prop) (absurd : Formula)
    (deduct : ∀ q, extend q absurd → (F.theory a).provable q.neg) (i : Index r) :
    ¬extend (title i) absurd := fun h => P.nonrefutable a i (deduct _ h)

/-- Over the natural numbers, the arithmetic titles select precisely the
state computed from the actual proof search. -/
def standard (F : Family) : Model where
  D := Nat
  num := id
  lt := fun x y => x < y
  zero _ := Nat.not_lt_zero _
  step _ _ := by simp; omega
  compare _ _ := by omega
  proof := Query F
  negCode := negateNumber
  subCode := substNumber

theorem standard_agrees (F : Family) (n r : Nat) : Agrees (reports F r) n (standard F) := by
  intro i
  have e : ∀ j, payload (standard F) (catalog r) j = (tag j (catalog r)).code := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [payload,ih]
      exact neg_code _
  rw [Hit,e,reports_iff]
  exact lookup _ _ _

theorem standard_win (F : Family) (i : Index r) :
    Wins (standard F) i ↔ ∃ n, First (reports F r) n i := by
  constructor
  · rintro ⟨n,h,_,earlier⟩
    refine ⟨n,(standard_agrees F n r i).mp h,?_⟩
    intro m hm
    cases e : reports F r m with
    | none => rfl
    | some j => exact False.elim (earlier m hm j ((standard_agrees F m r j).mpr e))
  · rintro ⟨n,f⟩
    exact first_forces f _ (fun m _ => standard_agrees F m r)

theorem standard_read (F : Family) (e : Nat → Nat) (i : Index r) :
    (standard F).holds e (title i) ↔ Selects (reports F r) i := by
  rw [title_read (standard F) e i]
  have forward : ∀ j : Index r, Selects (reports F r) j → Outcome (standard F) j := by
    rintro j (h | ⟨rfl,h⟩)
    · exact win_outcome _ ((standard_win _ _).mpr h)
    · simp only [Outcome, ↓reduceIte]
      intro l _ w
      obtain ⟨n,f⟩ := (standard_win _ _).mp w
      have := f.1
      rw [h n] at this
      contradiction
  refine ⟨?_,forward i⟩
  intro ho
  obtain ⟨j,hj,_⟩ := selection (reports F r)
  exact (unique_outcome _ (forward j hj) ho) ▸ hj

theorem Panel.actual (P : Panel F r) (e : Nat → Nat) (i : Index r) :
    (standard F).holds e (title i) ↔ i = 0 := by
  rw [standard_read]
  constructor
  · rintro (⟨n,h⟩ | ⟨h,_⟩)
    · exact False.elim (P.no_first n i h)
    · exact h
  · exact fun h => .inr ⟨h,P.silent⟩

/-! ### A single selected title controls all coalition tests -/

def Upward (le : C → C → Prop) (g : C → Bool) :=
  ∀ x y, le x y → g x = true → g y = true

theorem preserves_upsets (g : Games r C) (le : C → C → Prop) (up : ∀ i, Upward le (g i))
    (c : Stream r) (n : Nat) : Upward le (journal g c n) := by
  intro x y xy h
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp h with a | a
  · exact .inl (up 0 x y xy a)
  · right
    cases e : read c n with
    | none => simp [e] at a
    | some i => exact up i x y xy (by simpa [e] using a)

theorem irreversible (g : Games r C) (c : Stream r) (x : C) {n m : Nat}
    (h : n ≤ m) (released : journal g c n x = true) : journal g c m x = true := by
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp released with a | a
  · exact .inl a
  · right
    cases e : read c n with
    | none => simp [e] at a
    | some i =>
      obtain ⟨k,hk,f⟩ := (at_stage c n i).mp e
      rw [(at_stage c m i).mpr ⟨k,by omega,f⟩]
      simpa [e] using a

/-- Release when the default wins or a winning title has a first report.
Shared binding of the catalog in every formula fixes the same proof race. -/
def release (g : Games r C) (x : C) : Formula :=
  if g 0 x then .equal (.num 0) (.num 0)
  else (disjoin firstClaim ((List.finRange (r+1)).filter (fun i => g i x))).fill
    (.num (catalog r).code)

theorem release_closed (g : Games r C) (x : C) : (release g x).closed := by
  unfold release
  split
  · exact ⟨trivial,trivial⟩
  · exact Formula.close _ _ _ (disjoin_scope _ _ _ claim_scope) (by simp [Term.inScope])

theorem release_read (M : Model) (e : Nat → M.D) (g : Games r C) (x : C) :
    M.holds e (release g x) ↔ g 0 x = true ∨ ∃ i, g i x = true ∧ Wins M i := by
  unfold release
  split
  · rename_i h
    simp [Model.holds,h]
  · rename_i h
    simp only [disjoin_read,List.mem_filter,List.mem_finRange,true_and,claim_read,h,Bool.false_eq_true,false_or]

theorem release_outcome (M : Model) (e : Nat → M.D) {g : Games r C} (h : ExtendsDefault g)
    {i : Index r} (o : Outcome M i) (x : C) :
    M.holds e (release g x) ↔ g i x = true := by
  rw [release_read]
  constructor
  · rintro (a | ⟨j,hj,w⟩)
    · exact h i x a
    · exact (unique_outcome M (win_outcome M w) o) ▸ hj
  · intro yes
    by_cases z : i = 0
    · exact .inl (z ▸ yes)
    · exact .inr ⟨i,yes,by simpa [Outcome,z] using o⟩

theorem standard_release (F : Family) (e : Nat → Nat) (g : Games r C)
    (h : ExtendsDefault g) (x : C) :
    (standard F).holds e (release g x) ↔
      ∃ n, journal g (reports F r) n x = true := by
  obtain ⟨i,yes,_⟩ := selection (reports F r)
  have o := (title_read (standard F) e i).mp ((standard_read F e i).mpr yes)
  exact (release_outcome _ e h o x).trans (represents g h _ _ yes x).symm

theorem Panel.default_run (P : Panel F r) (g : Games r C) (n : Nat) :
    journal g (reports F r) n = g 0 := by
  have e := (waiting (reports F r) n).mpr (fun m _ => P.silent m)
  funext x
  simp [journal,e]

def literal (p : Formula) (b : Bool) := if b then p else p.neg

theorem literal_read (M : Model) (e : Nat → M.D) (p : Formula) (b : Bool) :
    M.holds e (literal p b) ↔ (M.holds e p ↔ b = true) := by
  cases b <;> simp [literal,Model.holds]

/-! ### Exact menu and the finite-witness converse -/

/-- A finite, jointly asserted table of positive and negative literals. -/
def table (out : C → Formula) (u : C → Bool) (xs : List C) :=
  tuple (xs.map (fun x => literal (out x) (u x)))

theorem table_read (M : Model) (e : Nat → M.D) (out : C → Formula)
    (u : C → Bool) (xs : List C) :
    M.holds e (table out u xs) ↔ ∀ x ∈ xs, M.holds e (out x) ↔ u x = true := by
  induction xs with
  | nil => simp [table,tuple,Model.holds]
  | cons x xs ih =>
    unfold table at *
    simp only [List.map_cons,tuple,Model.holds,literal_read,ih,List.forall_mem_cons]

theorem table_closed {out : C → Formula} (c : ∀ x, (out x).closed)
    (u : C → Bool) (xs : List C) : (table out u xs).closed := by
  induction xs with
  | nil => exact ⟨trivial,trivial⟩
  | cons x xs ih =>
    have hc : (literal (out x) (u x)).closed := by
      unfold literal
      split <;> exact c x
    exact And.intro hc ih

/-- Attainment and exclusion. The classifier also covers restrictions
to arbitrary finite sets of coalition queries, including the empty set. -/
theorem Panel.exact_menu (P : Panel F r) (a : Nat) (g : Games r C)
    (h : ExtendsDefault g) (xs : List C) (u : C → Bool) :
    (¬ (F.theory a).provable (table (release g) u xs).neg) ↔
      ∃ i : Index r, ∀ x ∈ xs, u x = g i x := by
  constructor
  · intro compatible
    apply Classical.byContradiction
    intro none
    apply compatible
    apply P.law a [] (table (release g) u xs).neg (by simp) (table_closed (release_closed _) _ _)
    intro M e _
    change ¬M.holds e (table (release g) u xs)
    intro yes
    obtain ⟨i,o,_⟩ := exhaustive M r
    apply none
    refine ⟨i,?_⟩
    intro x hx
    have q := ((table_read M e _ _ _).mp yes x hx).symm.trans (release_outcome M e h o x)
    exact Bool.eq_iff_iff.mpr q
  · rintro ⟨i,matchOn⟩ deny
    apply P.nonrefutable a i
    apply (P.law a).one (p := (table (release g) u xs).neg) (q := (title i).neg)
      (table_closed (release_closed _) _ _) deny (closed _)
    intro M e bad
    change ¬M.holds e (table (release g) u xs) at bad
    change ¬M.holds e (title i)
    intro titleHere
    apply bad
    apply (table_read M e _ _ _).mpr
    intro x hx
    rw [matchOn x hx]
    exact release_outcome M e h ((title_read M e _).mp titleHere) x

theorem Panel.pattern_possible (P : Panel F r) (a : Nat) (g : Games r C)
    (h : ExtendsDefault g) (i : Index r) (xs : List C) :
    ¬ (F.theory a).provable (table (release g) (g i) xs).neg :=
  (P.exact_menu a g h xs _).mpr ⟨i,fun _ _ => rfl⟩

theorem Panel.menu_consistent (P : Panel F r) (a : Nat) (g : Games r C)
    (h : ExtendsDefault g) (i : Index r) (xs : List C)
    (extend : Formula → Formula → Prop) (absurd : Formula)
    (deduct : ∀ q, extend q absurd → (F.theory a).provable q.neg) :
    ¬extend (table (release g) (g i) xs) absurd :=
  fun hf => P.pattern_possible a g h i xs (deduct _ hf)

/-- With the usual rules for adjoining a single closed axiom, the exact
menu also describes consistency of the corresponding extensions. -/
theorem Panel.exact_extensions (P : Panel F r) (a : Nat) (g : Games r C)
    (h : ExtendsDefault g) (extend : Formula → Formula → Prop) (absurd : Formula)
    (rules : ∀ p : Formula, p.closed →
      (extend p absurd ↔ (F.theory a).provable p.neg)) (xs : List C) (u : C → Bool) :
    (¬ extend (table (release g) u xs) absurd) ↔
      ∃ i : Index r, ∀ x ∈ xs, u x = g i x := by
  rw [rules _ (table_closed (release_closed g) u xs)]
  exact P.exact_menu a g h xs u

/-- The argument for necessity uses only the ability to prove a witnessed
positive release and elementary closure under finite consequence. -/
theorem witnessed_subset {T : Theory} (L : Consequence T) {out : C → Formula}
    (c : ∀ x, (out x).closed) (run : Nat → C → Bool)
    (verify : ∀ n x, run n x = true → T.provable (out x))
    (u : C → Bool) (xs : List C) (possible : ¬T.provable (table out u xs).neg) :
    ∀ x ∈ xs, (∃ n, run n x = true) → u x = true := by
  rintro x hx ⟨n,yes⟩
  apply Classical.byContradiction
  intro no
  apply possible
  apply L.one (q := (table out u xs).neg) (c x) (verify n x yes) (table_closed c _ _)
  intro M e yes'
  change ¬M.holds e (table out u xs)
  exact fun whole => no (((table_read M e _ _ _).mp whole x hx).mp yes')

/-- One journal is used for every coalition. The exact-menu requirement
ranges over every finite joint observation of its final truth table.
Its necessity direction applies to arbitrary witnessed output formulas.
The stream used by the construction contains no standard report. -/
def Realized (F : Family) (g : Games r C) :=
  ∃ (d : Desk r C) (out : C → Formula),
    Online d ∧
    (∀ c x n m, n ≤ m → d c n x = true → d c m x = true) ∧
    (∀ x, (out x).closed) ∧
    (∀ x, (∃ n, d (reports F r) n x = true) ↔ g 0 x = true) ∧
    (∀ e x, (standard F).holds e (out x) ↔ ∃ n, d (reports F r) n x = true) ∧
    (∀ a n x, d (reports F r) n x = true → (F.theory a).provable (out x)) ∧
    (∀ a xs u, (¬ (F.theory a).provable (table out u xs).neg) ↔
      ∃ i : Index r, ∀ x ∈ xs, u x = g i x)

theorem Panel.realization_iff (P : Panel F r) (g : Games r C) :
    Realized F g ↔ ExtendsDefault g := by
  constructor
  · rintro ⟨d,out,_,_,closed',actual,_,check,menu⟩ i x pos
    have possible := (menu 0 [x] (g i)).mpr ⟨i,fun _ _ => rfl⟩
    exact witnessed_subset (P.law 0) closed' _ (check 0) _ _ possible x (by simp)
      ((actual x).mpr pos)
  · intro h
    refine ⟨journal g,release g,online g,fun c x _ _ => irreversible g c x,
      release_closed g,?_,fun e x => standard_release F e g h x,?_,
      fun a => P.exact_menu a g h⟩
    · exact represents g h _ 0 (.inr ⟨rfl,P.silent⟩)
    · intro a n x seen
      rw [P.default_run] at seen
      apply P.law a [] _ (by simp) (release_closed g x)
      exact fun M e _ => (release_read M e g x).mpr (.inl seen)

/-- All ordinary stages before a fixed numeral contain no title report.
Each referee can prove the assertion separately for that numeral. -/
def quietUntil (r n : Nat) : Formula :=
  (Formula.neg (.ex (.both (.lt (.idx 0) (.num n))
    (disjoin report (List.finRange (r+1)))))).fill (.num (catalog r).code)

theorem Panel.deadline (P : Panel F r) (a n : Nat) :
    (F.theory a).provable (quietUntil r n) := by
  apply (prefix_facts (P.ground a) r n).conclude (P.law a)
  · apply Formula.close _ _ _ _ (by simp [Term.inScope])
    exact ⟨⟨by simp [Term.inScope],trivial⟩,disjoin_scope _ _ _ (fun j => report_scope j 0)⟩
  · intro M e facts
    simp only [quietUntil,Formula.fill,Model.holds,disjoin_read,report,Term.fill,Model.term,
      Model.push,operand_value,List.mem_finRange,true_and]
    rintro ⟨x,lt,i,h⟩
    obtain ⟨m,hm,rfl⟩ := below M x n lt
    have hit := (facts m (by omega) i).mp h
    rw [P.silent] at hit
    contradiction

/-! ### Universal finite menu of admissible supergames -/

namespace Universal
open Order
variable {n : Nat}

/-- A default plus an entry for every binary truth table. Disallowed
entries duplicate the default, which keeps the numbering simple. -/
def eligible (ok : Profile n → Bool) (base u : Profile n) :=
  ok u && decide (∀ x, base x = true → u x = true)

def menu (ok : Profile n → Bool) (base : Profile n) : Games (2^n) (Fin n) :=
  Fin.cases base (fun j =>
    let u := (profiles n).decode j
    if eligible ok base u then u else base)

theorem initial (ok : Profile n → Bool) (base : Profile n) : menu ok base 0 = base := by
  simp [menu]

theorem menu_extends (ok : Profile n → Bool) (base : Profile n) :
    ExtendsDefault (menu ok base) := by
  intro i x h
  rw [initial] at h
  cases i using Fin.cases with
  | zero => rw [initial]; exact h
  | succ j =>
    simp only [menu,Fin.cases_succ]
    split
    · rename_i e
      exact (of_decide_eq_true (Bool.and_eq_true_iff.mp e).2) x h
    · exact h

theorem accepted {ok : Profile n → Bool} {base : Profile n} (hb : ok base)
    (i : Index (2^n)) : ok (menu ok base i) := by
  cases i using Fin.cases with
  | zero => rw [initial]; exact hb
  | succ j =>
    simp only [menu,Fin.cases_succ]
    split
    · rename_i e
      exact (Bool.and_eq_true_iff.mp e).1
    · exact hb

theorem realizes {ok : Profile n → Bool} {base u : Profile n} (h : ok u)
    (he : Extends base u) : ∃ i, menu ok base i = u := by
  have e : eligible ok base u := Bool.and_eq_true_iff.mpr ⟨h,decide_eq_true he⟩
  exact ⟨((profiles n).encode u).succ,by simp [menu,(profiles n).left,e]⟩

theorem exact_tables (P : Panel F (2^n)) (a : Nat) {ok : Profile n → Bool}
    {base : Profile n} (hb : ok base) (u : Profile n) :
    (¬(F.theory a).provable (table (release (menu ok base)) u (List.finRange n)).neg) ↔
      ok u = true ∧ Extends base u := by
  rw [P.exact_menu a (menu ok base) (menu_extends ok base)]
  constructor
  · rintro ⟨i,h⟩
    have e : u = menu ok base i := funext fun x => h x (List.mem_finRange x)
    rw [e]
    refine ⟨accepted hb i,?_⟩
    intro x yes
    exact menu_extends ok base i x (by rw [initial]; exact yes)
  · rintro ⟨yes,he⟩
    obtain ⟨i,hi⟩ := realizes yes he
    exact ⟨i,fun x _ => congrFun hi.symm x⟩

def upsets (le : Fin n → Fin n → Prop) [DecidableRel le] (u : Profile n) :=
  decide (∀ x y, le x y → u x = true → u y = true)

/-- There is no restriction on the binary relation. In particular, the
indices can enumerate coalitions and the relation can be inclusion. -/
theorem all_upsets (P : Panel F (2^n)) (a : Nat) (le : Fin n → Fin n → Prop)
    [DecidableRel le] (base : Profile n) (hb : Upward le base) :
    let g := menu (upsets le) base
    (∀ c m, Upward le (journal g c m)) ∧
    (∀ m, journal g (reports F (2^n)) m = base) ∧
    (∀ u, (¬(F.theory a).provable (table (release g) u (List.finRange n)).neg) ↔
      Upward le u ∧ Extends base u) := by
  have ok : upsets le base := decide_eq_true hb
  have all : ∀ i, Upward le (menu (upsets le) base i) := by
    intro i
    have a' := accepted ok i
    simp only [upsets,decide_eq_true_eq] at a'
    exact a'
  refine ⟨preserves_upsets _ _ all,?_,?_⟩
  · exact fun m => (P.default_run _ m).trans (initial _ _)
  · intro u
    simpa only [upsets,decide_eq_true_eq,Upward] using exact_tables P a ok u

end Universal

end Referee.Selector
