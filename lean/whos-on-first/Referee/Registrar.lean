import Referee.FullRecord

/-! Auditing a pair of filled-in forms. Number the authors according to
the first form. The second form can be any permutation. Each request
to the registrar fixes a single true edge, in either direction. -/
namespace Referee.Registrar
open Referee.PermutationDesk Referee.Questions Referee.Ambiguity
variable {k : Nat}

abbrev Region (k : Nat) := Index k → Prop

noncomputable def size (A : Region k) : Nat := by
  classical
  exact ((List.finRange k).filter (fun i => decide (A i))).length

theorem exactSize (A : Region k) : Exact A (size A) := by
  classical
  exact ⟨_, List.Pairwise.filter (fun i => decide (A i)) (List.nodup_finRange k),
    rfl, fun _ => by simp⟩

theorem within {A B : Region k} (h : ∀ i, A i → B i) : size A ≤ size B := by
  obtain ⟨xs,hx,ex,ax⟩ := exactSize A
  obtain ⟨ys,_,ey,by'⟩ := exactSize B
  rw [← ex,← ey]
  exact hx.length_le_of_subset (fun {i} hi => (by' i).mpr (h i ((ax i).mp hi)))

theorem split (A B : Region k) :
    size A = size (fun i => A i ∧ B i) + size (fun i => A i ∧ ¬B i) := by
  apply (exactSize A).unique
  apply ((exactSize (fun i => A i ∧ B i)).add (exactSize (fun i => A i ∧ ¬B i))
    (by intro _ h g; exact g.2 h.2)).congr
  intro i
  by_cases h : B i <;> simp [h]

theorem partition (A : Region k) : k = size A + size (fun i => ¬A i) := by
  have all : Exact (fun _ : Index k => True) k :=
    ⟨_,List.nodup_finRange _,List.length_finRange,fun _ => by simp⟩
  apply all.unique
  apply ((exactSize A).add (exactSize (fun i => ¬A i)) (by intro _ h g; exact g h)).congr
  intro i; simp [Classical.em]

theorem pos {A : Region k} {i : Index k} (hi : A i) : 0 < size A := by
  obtain ⟨xs,_,e,mem⟩ := exactSize A
  rw [← e]
  exact List.length_pos_of_mem ((mem i).mpr hi)

theorem pull (o : Order k) (A : Region k) : size (fun i => A (o.name i)) = size A := by
  apply (exactSize _).unique
  exact (exactSize A).image o.pos (reverse o).injective
    (by intro x h; rwa [o.right]) (fun i hi => ⟨o.name i,hi,o.left _⟩)

theorem extend (f : Index k → Index k) (A : Region k)
    (inj : ∀ i j, A i → A j → f i = f j → i = j) :
    ∃ o : Order k, ∀ i, A i → o.name i = f i := by
  suffices ∀ xs : List (Index k), ∃ o : Order k, ∀ i ∈ xs, A i → o.name i = f i by
    obtain ⟨o,h⟩ := this (List.finRange k)
    exact ⟨o,fun i => h i (List.mem_finRange _)⟩
  intro xs
  induction xs with
  | nil => exact ⟨standard _,by simp⟩
  | cons i xs ih =>
    obtain ⟨o,h⟩ := ih
    by_cases hi : A i
    · refine ⟨compose (switched (o.name i) (f i)) o,?_⟩
      intro j hj hj'
      change swap _ _ _ = _
      by_cases e : j = i
      · subst j; simp [swap]
      · have eq := h j ((List.mem_cons.mp hj).resolve_left e) hj'
        have ne : o.name j ≠ o.name i := fun a => e (o.injective a)
        have nf : o.name j ≠ f i := fun a => e (inj _ _ hj' hi (eq.symm.trans a))
        rw [swap,ite_eq_right ne,ite_eq_right nf,eq]
    · exact ⟨o,fun j hj hj' => h j ((List.mem_cons.mp hj).resolve_left
        (by rintro rfl; contradiction)) hj'⟩

def forms (b : Order k) : Replies k := fun q => if q.1 then b.pos q.2 else q.2

noncomputable def points (b o : Order k) :=
  size (fun i => o.name i = i) + size (fun i => o.name i = b.name i)

private theorem hit_count (f g : Index k → Index k) :
    dist f g (List.finRange k) + size (fun i => f i = g i) = k := by
  let l := List.finRange k
  have h (xs : List (Index k)) :
      dist f g xs + (xs.filter (fun i => decide (f i = g i))).length = xs.length := by
    induction xs with
    | nil => simp [dist]
    | cons i xs ih =>
      by_cases he : f i = g i <;> simp [dist,miss,he] <;> omega
  have e : size (fun i => f i = g i) = (l.filter (fun i => decide (f i = g i))).length := by
    apply (exactSize _).unique
    exact ⟨_,List.Pairwise.filter _ (List.nodup_finRange _),rfl,fun _ => by simp⟩
  rw [e]
  exact (h l).trans List.length_finRange

private theorem apply_list (r s : Replies k) (dir : Bool) (xs : List (Index k)) :
    dist r s (askFor dir xs) =
      dist (fun i => r (dir,i)) (fun i => s (dir,i)) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [show askFor dir (i::xs) = (dir,i)::askFor dir xs by rfl,
      dist,dist,ih]

theorem points_errors (b o : Order k) : points b o + errors (forms b) o = 2*k := by
  have eq : size (fun j => o.pos j = b.pos j) = size (fun i => o.name i = b.name i) := by
    rw [← pull o]
    congr 1
    funext i
    rw [o.left]
    apply propext; constructor
    · intro h
      have a := congrArg b.name h
      rwa [b.right,eq_comm] at a
    · intro h; rw [h,b.left]
  have h := hit_count o.pos b.pos
  rw [eq] at h
  have g := hit_count o.name id
  rw [errors,full,Referee.Recount.joined,positions,apply_list,apply_list]
  change points b o + (dist o.name id _ + dist o.pos b.pos _) = 2*k
  unfold points
  simp only [id_eq] at g
  omega


/-- An answer in the name-to-position direction still certifies one edge. -/
def recorded (w : Order k) (q : Query k) := if q.1 then w.pos q.2 else q.2

def Checked (w : Order k) (qs : List (Query k)) : Region k :=
  fun i => i ∈ qs.map (recorded w)

def Reserved (w : Order k) (qs : List (Query k)) : Region k :=
  fun i => Checked w qs (w.pos i)

def Spare (w : Order k) (qs : List (Query k)) : Region k :=
  fun i => ¬Checked w qs i ∧ ¬Reserved w qs i

def Consistent (w o : Order k) (qs : List (Query k)) :=
  ∀ q ∈ qs, truth o q = truth w q

def Refutes (b w : Order k) (qs : List (Query k)) (target : Nat) :=
  ∀ o, Consistent w o qs → points b o < target

variable {b w o : Order k} {qs : List (Query k)}

theorem consistent_iff :
    Consistent w o qs ↔ ∀ i, Checked w qs i → o.name i = w.name i := by
  constructor
  · intro h i hi
    obtain ⟨⟨d,j⟩,hj,rfl⟩ := List.mem_map.mp hi
    cases d
    · exact h _ hj
    · have e : o.pos j = w.pos j := h _ hj
      change o.name (w.pos j) = w.name (w.pos j)
      rw [w.right,← e,o.right]
  · rintro h ⟨d,j⟩ hj
    have a := h _ (List.mem_map.mpr ⟨(d,j),hj,rfl⟩)
    cases d
    · exact a
    · change o.pos j = w.pos j
      change o.name (w.pos j) = w.name (w.pos j) at a
      rw [w.right] at a
      rw [← a,o.left, a]

theorem checked_le (w : Order k) (qs : List (Query k)) :
    size (Checked w qs) ≤ qs.length := by
  obtain ⟨xs,hx,e,ax⟩ := exactSize (Checked w qs)
  rw [← e,← List.length_map (recorded w) (as:=qs)]
  exact hx.length_le_of_subset (fun {i} hi => (ax i).mp hi)

theorem reserved_size (w : Order k) (qs : List (Query k)) :
    size (Reserved w qs) = size (Checked w qs) := pull (reverse w) _

theorem account (w : Order k) (qs : List (Query k)) :
    size (Spare w qs) + 2 * size (Checked w qs) =
      k + size (fun i => Checked w qs i ∧ Reserved w qs i) := by
  have p := partition (Checked w qs)
  have s := split (fun i => ¬Checked w qs i) (Reserved w qs)
  have r := split (Reserved w qs) (Checked w qs)
  have h := reserved_size w qs
  rw [show (fun i => Reserved w qs i ∧ Checked w qs i) = (fun i => Checked w qs i ∧ Reserved w qs i) by funext i; exact propext and_comm,
      show (fun i => Reserved w qs i ∧ ¬Checked w qs i) = (fun i => ¬Checked w qs i ∧ Reserved w qs i) by funext i; exact propext and_comm] at r
  unfold Spare
  omega

theorem spare_le (w : Order k) (qs : List (Query k)) :
    k ≤ size (Spare w qs) + 2 * qs.length := by
  have := checked_le w qs
  have := account w qs
  omega

def Hit (b o : Order k) : Region k := fun i => o.name i = i ∨ o.name i = b.name i

theorem score_split (b o : Order k) :
    points b o = size (Hit b o) + size (fun i => o.name i = i ∧ o.name i = b.name i) := by
  let A : Region k := fun i => o.name i = i
  let B : Region k := fun i => o.name i = b.name i
  have h : size (Hit b o) = size A + size (fun i => B i ∧ ¬A i) := by
    apply (exactSize _).unique
    apply ((exactSize A).add (exactSize (fun i => B i ∧ ¬A i)) (by
      intro _ h g; exact g.2 h)).congr
    intro i
    change A i ∨ B i ∧ ¬A i ↔ A i ∨ B i
    grind
  have h' := split B A
  rw [show (fun i => B i ∧ A i) = (fun i => A i ∧ B i) by funext i; exact propext and_comm] at h'
  change size A + size B = size (Hit b o) + size (fun i => A i ∧ B i)
  omega

theorem complete (w : Order k) (qs : List (Query k))
    (H : Region k) (g : Index k → Index k)
    (free : ∀ i, H i → ¬Checked w qs i)
    (available : ∀ i, H i → ¬Reserved w qs (g i))
    (inj : ∀ i j, H i → H j → g i = g j → i=j) :
    ∃ o : Order k, Consistent w o qs ∧ ∀ i, H i → o.name i = g i := by
  classical
  let f := fun i => if H i then g i else w.name i
  have bad (i j : Index k) (hi : H i) (hj : Checked w qs j) (he : g i = w.name j) : False := by
    apply available i hi
    unfold Reserved
    rwa [he,w.left]
  have a : ∀ i j, (H i ∨ Checked w qs i) → (H j ∨ Checked w qs j) → f i = f j → i=j := by
    intro i j hi hj e
    unfold f at e
    split at e <;> split at e
    · exact inj _ _ (by assumption) (by assumption) e
    · exact False.elim (bad _ _ (by assumption) (hj.resolve_left (by assumption)) e)
    · exact False.elim (bad _ _ (by assumption) (hi.resolve_left (by assumption)) e.symm)
    · exact w.injective e
  obtain ⟨o,ho⟩ := extend f _ a
  refine ⟨o,consistent_iff.mpr ?_,?_⟩
  · intro i hi
    rw [ho i (Or.inr hi)]
    exact ite_eq_right (fun g => free i g hi)
  · intro i hi
    rw [ho i (Or.inl hi)]
    exact ite_eq_left hi

theorem full_spare (w : Order k) (qs : List (Query k)) :
    ∃ o : Order k, Consistent w o qs ∧ ∀ i, Spare w qs i → o.name i = i :=
  complete w qs (Spare w qs) id (fun _ h => h.1) (fun _ h => h.2) (fun _ _ _ _ h => h)

/-- All original and audited replies use the same mixed-question semantics.
After t inspections some completion has at least k − 2t correct answers. -/
theorem lower {target : Nat} (h : Refutes b w qs target) :
    k < target + 2 * qs.length := by
  obtain ⟨o,c,g⟩ := full_spare w qs
  have a := within (A := Spare w qs) (B := Hit b o) (fun i hi => Or.inl (g i hi))
  have := score_split b o
  have := h o c
  have := spare_le w qs
  omega


theorem journal {b w : Order 1024} {qs : List (Query 1024)} (short : qs.length ≤ 510) :
    ∃ o, Consistent w o qs ∧ Candidate (forms b) 2045 o := by
  apply Classical.byContradiction
  intro h
  have no : Refutes b w qs 3 := by
    intro o c
    have a : ¬Candidate (forms b) 2045 o := fun g => h ⟨o,c,g⟩
    unfold Candidate at a
    have := points_errors b o
    omega
  have := lower no
  omega


/-- The transcript includes the actual queries and the corresponding replies.
It ends on the same leaf for every order consistent with the first run. -/
def record {H : Type} (w : Order k) : Tree (Query k) (Index k) H → List (Query k × Index k) × H
  | .done y => ([],y)
  | .ask q next =>
    let v := record w (next (truth w q))
    ((q,truth w q)::v.1,v.2)

theorem same_record {H : Type} {T : Tree (Query k) (Index k) H} {n : Nat}
    (bound : Within T n) (c : Consistent w o (path (truth w) n T)) :
    record w T = record o T := by
  induction T generalizing n with
  | done => rfl
  | ask q next ih =>
    cases n with
    | zero => exact False.elim bound
    | succ n =>
      rw [path] at c
      have e := c q List.mem_cons_self
      have u := ih (truth w q) (bound _) (fun _ hi => c _ (List.mem_cons_of_mem q hi))
      rw [record,record,e,u]

theorem no_early_rejection {H : Type} {b w : Order 1024}
    {T : Tree (Query 1024) (Index 1024) H} (bound : Within T 510) :
    ∃ o, record w T = record o T ∧ Candidate (forms b) 2045 o := by
  obtain ⟨o,c,h⟩ := journal (w := w) (b := b) (path_length (truth w) 510 T)
  exact ⟨o,same_record bound c,h⟩

end Referee.Registrar
