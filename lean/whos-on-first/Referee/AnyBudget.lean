import Referee.Registrar

/-! Exact best completion for every transcript. The second permutation
acts on labels. Write P for checked positions, Q for their true names
and R for labels outside both. Marks lead through R to P minus Q.
A label in Q minus P can contribute one extra hit precisely when its
successor is marked. No assumption on cycle structure or budget. -/
namespace Referee.Registrar
open Referee.PermutationDesk Referee.Questions Referee.Ambiguity
variable {k : Nat} {b w o : Order k} {qs : List (Query k)}

inductive Mark (b w : Order k) (qs : List (Query k)) : Index k → Prop
  | stop (i) (p : Checked w qs i) (q : ¬Reserved w qs i) : Mark b w qs i
  | step (i) (h : Spare w qs i) (tail : Mark b w qs (b.name i)) : Mark b w qs i

theorem mark_free {i : Index k} (m : Mark b w qs i) : ¬Reserved w qs i := by
  cases m with
  | stop _ _ h => exact h
  | step _ h _ => exact h.2

def Start (b w : Order k) (qs : List (Query k)) : Region k :=
  fun i => Reserved w qs i ∧ ¬Checked w qs i ∧ Mark b w qs (b.name i)

def FixedSpare (b w : Order k) (qs : List (Query k)) : Region k :=
  fun i => Spare w qs i ∧ b.name i = i

def Twice (b o : Order k) : Region k := fun i => o.name i = i ∧ o.name i = b.name i

def OpenHit (b w o : Order k) (qs : List (Query k)) : Region k :=
  fun i => Hit b o i ∧ ¬Checked w qs i

def OpenTwice (b w o : Order k) (qs : List (Query k)) : Region k :=
  fun i => Twice b o i ∧ ¬Checked w qs i

noncomputable def earned (b w : Order k) (qs : List (Query k)) :=
  size (fun i => Hit b w i ∧ Checked w qs i) + size (fun i => Twice b w i ∧ Checked w qs i)

noncomputable def ceiling (b w : Order k) (qs : List (Query k)) :=
  earned b w qs + size (Spare w qs) + size (FixedSpare b w qs) + size (Start b w qs)

theorem open_points (b : Order k) (h : Consistent w o qs) :
    points b o = earned b w qs + size (OpenHit b w o qs) + size (OpenTwice b w o qs) := by
  have a : (fun i => Hit b o i ∧ Checked w qs i) = (fun i => Hit b w i ∧ Checked w qs i) := by
    funext i
    by_cases he : Checked w qs i
    · rw [Hit,Hit,consistent_iff.mp h _ he]
    · simp [he]
  have u : (fun i => Twice b o i ∧ Checked w qs i) = (fun i => Twice b w i ∧ Checked w qs i) := by
    funext i
    by_cases he : Checked w qs i
    · rw [Twice,Twice,consistent_iff.mp h _ he]
    · simp [he]
  rw [score_split]
  change size (Hit b o) + size (Twice b o) = _
  rw [split (Hit b o) (Checked w qs),split (Twice b o) (Checked w qs),a,u]
  unfold earned OpenHit OpenTwice
  omega

theorem unclaimed (c : Consistent w o qs) {i : Index k}
    (p : ¬Checked w qs i) : ¬Reserved w qs (o.name i) := by
  intro a
  have e := consistent_iff.mp c _ a
  rw [w.right] at e
  have he := o.injective e
  exact p (he ▸ (show Checked w qs (w.pos (o.name i)) from a))

theorem disjoint_size {A B : Region k} (hd : ∀ i, A i → B i → False) :
    size (fun i => A i ∨ B i) = size A + size B :=
  (exactSize _).unique ((exactSize A).add (exactSize B) hd)

theorem open_upper (b : Order k) (c : Consistent w o qs) :
    size (OpenHit b w o qs) ≤ size (Spare w qs) + size (Start b w qs) := by
  let M := Mark b w qs
  let A : Region k := fun i => Spare w qs i ∧ M i
  let B : Region k := fun i => Spare w qs i ∧ ¬M i
  let X := Start b w qs
  let L : Region k := fun i => M (o.name i)
  have a : size (fun i => OpenHit b w o qs i ∧ L i) ≤ size A + size X := by
    have hd (i) (hi : A i) (hx : X i) : False := hi.1.2 hx.1
    rw [← disjoint_size hd]
    apply within
    rintro i ⟨⟨hi,p⟩,m⟩
    change M (o.name i) at m
    rcases hi with e|e
    · rw [e] at m
      exact Or.inl ⟨⟨p,mark_free m⟩,m⟩
    · rw [e] at m
      by_cases q : Reserved w qs i
      · exact Or.inr ⟨q,p,m⟩
      · exact Or.inl ⟨⟨p,q⟩,.step i ⟨p,q⟩ m⟩
  have z : size (fun i => OpenHit b w o qs i ∧ ¬L i) ≤ size B := by
    rw [← pull o B]
    apply within
    rintro i ⟨⟨_,p⟩,m⟩
    have q := unclaimed c p
    exact ⟨⟨fun h => m (.stop _ h q),q⟩,m⟩
  have e : size (Spare w qs) = size A + size B := split _ M
  rw [split (OpenHit b w o qs) L]
  change _ ≤ _ + size X
  omega

theorem ceiling_upper (b : Order k) (c : Consistent w o qs) :
    points b o ≤ ceiling b w qs := by
  have h : size (OpenTwice b w o qs) ≤ size (FixedSpare b w qs) := by
    apply within
    rintro i ⟨⟨a,f⟩,p⟩
    have q := unclaimed c p
    rw [a] at q
    exact ⟨⟨p,q⟩,f.symm.trans a⟩
  rw [open_points b c,ceiling]
  have := open_upper b c
  omega


theorem ceiling_attained (b w : Order k) (qs : List (Query k)) :
    ∃ o, Consistent w o qs ∧ points b o = ceiling b w qs := by
  classical
  let M := Mark b w qs
  let H : Region k := fun i => Spare w qs i ∨ Start b w qs i
  let g := fun i => if M (b.name i) then b.name i else i
  have free (i) (hi : H i) : ¬Checked w qs i := hi.elim (fun s => s.1) (fun s => s.2.1)
  have avail (i) (hi : H i) : ¬Reserved w qs (g i) := by
    unfold g
    split
    · exact mark_free (by assumption)
    · rename_i n
      exact hi.elim (fun s => s.2) (fun x => (n x.2.2).elim)
  have back (i) (hi : H i) (m : M i) : M (b.name i) := by
    cases m with
    | stop _ p _ => exact (free _ hi p).elim
    | step _ _ a => exact a
  have inj : ∀ i j, H i → H j → g i = g j → i=j := by
    intro i j hi hj e
    unfold g at e
    split at e <;> split at e
    · exact b.injective e
    · rename_i a n
      exact False.elim (n (back j hj (e ▸ a)))
    · rename_i n a
      exact False.elim (n (back i hi (e.symm ▸ a)))
    · exact e
  obtain ⟨o,c,u⟩ := complete w qs H g free avail inj
  have all : size (Spare w qs) + size (Start b w qs) ≤ size (OpenHit b w o qs) := by
    have dis (i) (hi : Spare w qs i) (x : Start b w qs i) : False := hi.2 x.1
    rw [← disjoint_size dis]
    apply within
    intro i hi
    refine ⟨?_,free i hi⟩
    rw [Hit,u i hi]
    unfold g
    split <;> simp
  have extra : size (FixedSpare b w qs) ≤ size (OpenTwice b w o qs) := by
    apply within
    rintro i ⟨s,e⟩
    refine ⟨?_,s.1⟩
    rw [Twice,u i (Or.inl s)]
    simp [g,e]
  refine ⟨o,c,Nat.le_antisymm (ceiling_upper b c) ?_⟩
  rw [ceiling,open_points b c]
  omega

/-- Any guarantee, any two permutation forms and any length of interrogation. -/
theorem refutes_iff (b w : Order k) (qs : List (Query k)) (target : Nat) :
    Refutes b w qs target ↔ ceiling b w qs < target := by
  constructor
  · intro h
    obtain ⟨o,c,e⟩ := ceiling_attained b w qs
    rw [← e]
    exact h o c
  · intro h o c
    exact Nat.lt_of_le_of_lt (ceiling_upper b c) h

theorem attainable_iff (b w : Order k) (qs : List (Query k)) (errorsAllowed : Nat) :
    (∃ o, Consistent w o qs ∧ Candidate (forms b) errorsAllowed o) ↔
      2*k ≤ ceiling b w qs + errorsAllowed := by
  constructor
  · rintro ⟨o,c,p⟩
    have := points_errors b o
    have := ceiling_upper b c
    unfold Candidate at p
    omega
  · intro h
    obtain ⟨o,c,e⟩ := ceiling_attained b w qs
    refine ⟨o,c,?_⟩
    have := points_errors b o
    unfold Candidate
    omega

variable {d : Nat}

/-- At the exact budget the residual identity edges use all the slack.
There is no space for a repeated check or a shared label. -/
theorem tight (budget : k = 2 * qs.length + d) (h : Refutes b w qs (d+1)) :
    size (Spare w qs) = d ∧ size (Checked w qs) = qs.length ∧
    ∀ i, Checked w qs i → ¬Reserved w qs i := by
  obtain ⟨o,c,g⟩ := full_spare w qs
  have a := within (A := Spare w qs) (B := Hit b o) (fun i hi => Or.inl (g i hi))
  have := score_split b o
  have := h o c
  have := account w qs
  have := checked_le w qs
  refine ⟨by omega,by omega,?_⟩
  intro i hi hj
  have := pos (A := fun j => Checked w qs j ∧ Reserved w qs j) (i := i) ⟨hi,hj⟩
  omega

/-- The separator is a union of cycles in the second form. -/
def Separated (b w : Order k) (qs : List (Query k)) :=
  ∃ L : Region k, (∀ i, L (b.name i) ↔ L i) ∧
    (∀ i, Checked w qs i → L i) ∧ (∀ i, Reserved w qs i → ¬L i)

theorem separated (budget : k = 2 * qs.length + d) (h : Refutes b w qs (d+1)) :
    Separated b w qs := by
  let L := Mark b w qs
  have stop (i) (c : Checked w qs i) : L i := .stop i c ((tight budget h).2.2 _ c)
  have none (i) (a : Start b w qs i) : False := by
    have := (tight budget h).1
    have e := (refutes_iff _ _ _ _).mp h
    unfold ceiling at e
    have := pos a
    omega
  have back : ∀ i, L (b.name i) → L i := by
    intro i hi
    by_cases c : Checked w qs i
    · exact stop i c
    · exact .step i ⟨c,fun r => none i ⟨r,c,hi⟩⟩ hi
  refine ⟨L,fun i => ⟨back i,?_⟩,stop,?_⟩
  · intro hi
    apply Classical.byContradiction
    intro hn
    have := pos (A := fun j => L j ∧ ¬L (b.name j)) (i:=i) ⟨hi,hn⟩
    have := split L (fun j => L (b.name j))
    have := within (A := fun j => L (b.name j)) (B := fun j => L j ∧ L (b.name j))
      (fun j hj => ⟨back j hj,hj⟩)
    have := pull b L
    omega
  · intro i he hi
    exact mark_free hi he


def NoScore (b w : Order k) (qs : List (Query k)) :=
  ∀ i, Checked w qs i → ¬Hit b w i

def Covered (b w : Order k) (qs : List (Query k)) :=
  ∀ i, Spare w qs i → b.name i ≠ i

theorem covered_score (budget : k = 2 * qs.length + d) (h : Refutes b w qs (d+1)) :
    Covered b w qs ∧ NoScore b w qs := by
  have eq := (tight budget h).1
  have e := (refutes_iff _ _ _ _).mp h
  unfold ceiling earned at e
  constructor
  · intro i hi he
    have := pos (i:=i) (A:=FixedSpare b w qs) ⟨hi,he⟩
    omega
  · intro i hi he
    have := pos (i:=i) (A:=fun j => Hit b w j ∧ Checked w qs j) ⟨he,hi⟩
    omega

theorem cap (sep : Separated b w qs) (free : Covered b w qs)
    (ns : NoScore b w qs) (c : Consistent w o qs) :
    points b o ≤ size (Spare w qs) := by
  have a : earned b w qs = 0 := by
    have x : size (fun i => Hit b w i ∧ Checked w qs i) = 0 :=
      (exactSize _).unique (Exact.empty (fun i hi => ns _ hi.2 hi.1))
    have y : size (fun i => Twice b w i ∧ Checked w qs i) = 0 :=
      (exactSize _).unique (Exact.empty (fun i hi => ns _ hi.2 (Or.inl hi.1.1)))
    rw [earned,x,y]
  have f : size (FixedSpare b w qs) = 0 :=
    (exactSize _).unique (Exact.empty (fun i hi => free _ hi.1 hi.2))
  obtain ⟨L,inv,p,q⟩ := sep
  have marked (i) (h : Mark b w qs i) : L i := by
    induction h with
    | stop j r _ => exact p j r
    | step j _ _ ih => exact (inv j).mp ih
  have z : size (Start b w qs) = 0 := by
    apply (exactSize _).unique
    apply Exact.empty
    intro i h
    exact q i h.1 ((inv i).mp (marked _ h.2.2))
  have h := ceiling_upper b c
  rw [ceiling,a,f,z] at h
  omega

/-- Sharp characterization at arbitrary population size and any
number of cycles in the disagreement of the two forms. -/
theorem certificate (budget : k = 2 * qs.length + d) :
    Refutes b w qs (d+1) ↔
    size (Checked w qs) = qs.length ∧ NoScore b w qs ∧ Covered b w qs ∧ Separated b w qs := by
  constructor
  · intro h
    obtain ⟨f,g⟩ := covered_score budget h
    exact ⟨(tight budget h).2.1,g,f,separated budget h⟩
  · rintro ⟨eq,ns,free,sep⟩ o c
    have := cap sep free ns c
    have := account w qs
    obtain ⟨_,_,p,q⟩ := sep
    have z : size (fun i => Checked w qs i ∧ Reserved w qs i) = 0 :=
      (exactSize _).unique (Exact.empty (fun i hi => q i hi.2 (p i hi.1)))
    omega

/-- For one nontrivial cycle, a successful boundary audit must
check only agreeing positions, or only agreeing names. -/
def OneCycle (b : Order k) :=
  ∀ L : Region k, (∀ i, L (b.name i) ↔ L i) →
    ∀ i j, b.name i ≠ i → b.name j ≠ j → L i → L j

theorem one_cycle (budget : k = 2 * qs.length + d) (single : OneCycle b)
    (h : Refutes b w qs (d+1)) :
    (∀ i, Checked w qs i → b.name i = i) ∨ (∀ i, Reserved w qs i → b.name i = i) := by
  obtain ⟨L,inv,p,q⟩ := separated budget h
  by_cases e : ∀ i, Checked w qs i → b.name i = i
  · exact Or.inl e
  obtain ⟨i,hi⟩ := Classical.not_forall.mp e
  have ci : Checked w qs i := Classical.byContradiction (fun n => hi (fun h => (n h).elim))
  refine Or.inr ?_
  intro j hj
  apply Classical.byContradiction
  intro n
  exact q _ hj (single L inv i j (fun f => hi (fun _ => f)) n (p i ci))

end Referee.Registrar
