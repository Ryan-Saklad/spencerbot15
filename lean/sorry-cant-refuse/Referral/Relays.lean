import Std

/-!
Switch witnesses. A relay state is its set of live components. Interventions
may force either value. The tested supports form a downward closed family.
The same theorem handles a cardinality threshold and a nonuniform checklist.
-/
namespace Referral.Relays

variable {Route Relay : Type}
abbrev State (H : Type) := H → Prop

def below (a b : State Relay) := ∀ h, a h → b h

def change (base force value : State Relay) : State Relay :=
  fun h => (force h ∧ value h) ∨ (¬ force h ∧ base h)

def meet (x y : State Relay) : State Relay := fun h => x h ∧ y h

def new (S : Route → State Relay) (i j : Route) : State Relay :=
  fun h => S j h ∧ ¬ S i h

def Increasing (f : Route → State Relay → Prop) : Prop :=
  ∀ j x y, below x y → f j x → f j y

/-- Hold any chosen relays to their factual values on i while switching to j. -/
def Witness (S : Route → State Relay) (f : Route → State Relay → Prop)
    (i j : Route) : Prop :=
  ∃ hold, ¬ f j (change (S j) hold (S i))

theorem least (S : Route → State Relay) (i j : Route) (hold : State Relay) :
    below (meet (S i) (S j)) (change (S j) hold (S i)) := by
  intro h e
  rcases e with ⟨a,b⟩
  by_cases hh : hold h
  · exact Or.inl ⟨hh,a⟩
  · exact Or.inr ⟨hh,b⟩

theorem hold_new (S : Route → State Relay) (i j : Route) :
    change (S j) (new S i j) (S i) = meet (S i) (S j) := by
  funext h
  apply propext
  simp only [change,new,meet]
  grind

theorem intersection (S : Route → State Relay) (f : Route → State Relay → Prop)
    (hf : Increasing f) (i j : Route) :
    Witness S f i j ↔ ¬ f j (meet (S i) (S j)) := by
  constructor
  · rintro ⟨hold,fail⟩ live
    exact fail (hf j _ _ (least S i j hold) live)
  · intro fail
    exact ⟨new S i j,by rw [hold_new]; exact fail⟩

def required (T : Route → State Relay) (j : Route) (A : State Relay) := below (T j) A

theorem boxes (S T : Route → State Relay) (sub : ∀ i, below (T i) (S i))
    (i j : Route) :
    Witness S (required T) i j ↔ ∃ h, ¬ S i h ∧ T j h := by
  classical
  have inc : Increasing (required T) := fun _ _ _ xy ok h ht => xy h (ok h ht)
  rw [intersection S _ inc]
  constructor
  · intro bad
    apply Classical.byContradiction
    intro none
    apply bad
    intro h ht
    exact ⟨Classical.byContradiction (fun hh => none ⟨h,hh,ht⟩),sub j h ht⟩
  · rintro ⟨h,no,yes⟩ good
    exact no (good h yes).1

/-- A Boolean matrix factorization of width d, with overlaps permitted. -/
def Rectangles (W : Route → Route → Prop) (d : Nat) :=
  ∃ L U : Fin d → Route → Prop, ∀ i j, W i j ↔ ∃ h, L h i ∧ U h j

def Realized (W : Route → Route → Prop) (d : Nat) :=
  ∃ S T : Route → State (Fin d),
    (∀ i, below (T i) (S i)) ∧ ∀ i j, W i j ↔ Witness S (required T) i j

theorem boolean_rank (W : Route → Route → Prop) (noLoops : ∀ i, ¬ W i i) (d : Nat) :
    Realized W d ↔ Rectangles W d := by
  classical
  constructor
  · rintro ⟨S,T,ok,h⟩
    exact ⟨fun r i => ¬ S i r,fun r j => T j r,fun i j => (h i j).trans (boxes S T ok i j)⟩
  · rintro ⟨L,U,cover⟩
    let S (i : Route) (r : Fin d) := ¬ L r i
    let T (i : Route) (r : Fin d) := U r i
    have ok : ∀ i, below (T i) (S i) := by
      intro i r hu hl
      exact noLoops i ((cover i i).mpr ⟨r,hl,hu⟩)
    refine ⟨S,T,ok,?_⟩
    intro i j
    rw [boxes S T ok,cover]
    simp [S,T]

def Passes (S : Route → State Relay) (test : State Relay → Prop)
    (f : Route → State Relay → Prop) : Prop :=
  ∀ j A v, test A → f j (change (S j) A v)

def Rules (S : Route → State Relay) (test : State Relay → Prop) (W : Route → Route → Prop) :=
  (∀ i j, W i j → ¬ test (new S i j)) ∧
  (∀ i r j, W i j → below (new S i j) (new S r j) → W r j)

theorem necessary (S : Route → State Relay) (test : State Relay → Prop)
    (f : Route → State Relay → Prop) (h : Passes S test f) (hf : Increasing f) :
    Rules S test (Witness S f) := by
  constructor
  · intro i j wit tried
    have a := h j _ (S i) tried
    rw [hold_new] at a
    exact (intersection S f hf i j).mp wit a
  · intro i r j wit order
    rw [intersection S f hf] at wit ⊢
    apply mt (hf j _ _ ?_)
    · exact wit
    intro x e
    exact ⟨Classical.byContradiction (fun a => (order x ⟨e.2,a⟩).2 e.1),e.2⟩

/-- Fail on j precisely when all of the new relays for at least one
desired witness into j are absent. -/
def forbid (S : Route → State Relay) (W : Route → Route → Prop)
    (j : Route) (x : State Relay) :=
  ∀ i, W i j → ∃ h, new S i j h ∧ x h

theorem increasing (S : Route → State Relay) (W : Route → Route → Prop) :
    Increasing (forbid S W) := by
  rintro j x y xy ok i w
  obtain ⟨a,n,l⟩ := ok i w
  exact ⟨a,n,xy a l⟩

theorem valid (S : Route → State Relay) (W : Route → Route → Prop)
    (test : State Relay → Prop) (down : ∀ A B, below A B → test B → test A)
    (rules : Rules S test W) : Passes S test (forbid S W) := by
  classical
  intro j A v tried i w
  apply Classical.byContradiction
  intro none
  apply rules.1 i j w
  refine down _ A ?_ tried
  intro a n
  exact Classical.byContradiction (fun out => none ⟨a,n,Or.inr ⟨out,n.1⟩⟩)

theorem realizes (S : Route → State Relay) (W : Route → Route → Prop)
    (test : State Relay → Prop) (rules : Rules S test W) :
    Witness S (forbid S W) = W := by
  classical
  funext r j
  apply propext
  rw [intersection S _ (increasing S W)]
  constructor
  · intro bad
    apply Classical.byContradiction
    intro none
    apply bad
    intro i edge
    apply Classical.byContradiction
    intro no_live
    apply none
    apply rules.2 i r j edge
    intro h e
    exact ⟨e.1,fun hr => no_live ⟨h,e,hr,e.1⟩⟩
  · intro w ok
    obtain ⟨h,e,l⟩ := ok r w
    exact e.2 l.1

theorem characterize (S : Route → State Relay) (W : Route → Route → Prop)
    (test : State Relay → Prop) (down : ∀ A B, below A B → test B → test A) :
    (∃ f, Increasing f ∧ Passes S test f ∧ Witness S f = W) ↔ Rules S test W := by
  constructor
  · rintro ⟨f,inc,pass,rfl⟩
    exact necessary S test f pass inc
  · intro h
    exact ⟨forbid S W,increasing S W,valid S W test down h,realizes S W test h⟩

/-- All ordered pairs outside the tested ideal can be witnesses at once.
The constant true verdict makes none of them witnesses on the same supports. -/
theorem extremes (S : Route → State Relay) (test : State Relay → Prop)
    (down : ∀ A B, below A B → test B → test A) :
    ∃ yes no, Increasing yes ∧ Increasing no ∧
      Passes S test yes ∧ Passes S test no ∧
      (∀ i j, Witness S yes i j ↔ ¬ test (new S i j)) ∧
      (∀ i j, ¬ Witness S no i j) := by
  have h : Rules S test (fun i j => ¬ test (new S i j)) :=
    ⟨fun _ _ a => a, fun _ _ _ bad incl check => bad (down _ _ incl check)⟩
  obtain ⟨f,inc,pass,w⟩ := (characterize S _ test down).mpr h
  refine ⟨f, fun _ _ => True,inc,fun _ _ _ _ _ => trivial,pass,fun _ _ _ _ => trivial,?_,?_⟩
  · rw [w]
    exact fun _ _ => Iff.rfl
  · rintro i j ⟨_,fail⟩
    exact fail trivial

end Referral.Relays
