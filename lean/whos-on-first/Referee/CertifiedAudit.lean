import Referee.AnyBudget

/-! A family realizing the lower bound with every original reply wrong.
For a budget t ≥ 3, check positions 0 through t−1. The true order
places names t+2 through 2t+1 in these positions. Positions t and t+1
are the only labels neither checked nor named. -/
namespace Referee.Registrar
open Referee.PermutationDesk Referee.Questions Referee.Ambiguity

abbrev Roster (t : Nat) := Index (2*t+2)
variable {t : Nat}

def advance (i : Roster t) : Roster t :=
  if h : i.val < t then i else if h : i.val+1 < 2*t then ⟨i.val+1,by omega⟩
  else if h : i.val < 2*t then ⟨t,by omega⟩ else i

def retreat (i : Roster t) : Roster t :=
  if h : i.val < t then i else if h : i.val = t then ⟨2*t-1,by omega⟩
  else if h : i.val < 2*t then ⟨i.val-1,by omega⟩ else i

def amendment (ht : 3 ≤ t) : Order (2*t+2) where
  name := advance
  pos := retreat
  left i := by
    unfold advance
    repeat' split
    all_goals unfold retreat
    repeat' split
    all_goals grind
  right i := by
    unfold retreat
    repeat' split
    all_goals unfold advance
    repeat' split
    all_goals grind

def offset (i : Roster t) : Roster t :=
  if h : i.val < t then ⟨i.val+t+2,by omega⟩ else ⟨i.val-t,by omega⟩

def undoOffset (i : Roster t) : Roster t :=
  if h : i.val < t+2 then ⟨i.val+t,by omega⟩ else ⟨i.val-(t+2),by omega⟩

def actual (t : Nat) : Order (2*t+2) where
  name := offset
  pos := undoOffset
  left i := by
    unfold offset
    split <;> unfold undoOffset <;> split <;> grind
  right i := by
    unfold undoOffset
    split <;> unfold offset <;> split <;> grind

theorem moved_iff (ht : 3 ≤ t) (i : Roster t) :
    (amendment ht).name i ≠ i ↔ t ≤ i.val ∧ i.val < 2*t := by
  change advance i ≠ i ↔ _
  unfold advance
  split <;> try split
  all_goals try split
  all_goals simp only [Ne,Fin.ext_iff]; grind

theorem sole_cycle (ht : 3 ≤ t) : OneCycle (amendment ht) := by
  intro L inv
  have same (n : Nat) (hn : t+n < 2*t) : L ⟨t+n,by omega⟩ ↔ L ⟨t,by omega⟩ := by
    induction n with
    | zero => rfl
    | succ m ih =>
      let u : Roster t := ⟨t+m,by omega⟩
      have e : (amendment ht).name u = ⟨t+(m+1),by omega⟩ := by
        change advance u = _
        simp [advance,u,show ¬t+m<t by omega,hn,Nat.add_assoc]
      rw [← e,inv]
      exact ih (by omega)
  have step (i : Roster t) (h : (amendment ht).name i ≠ i) :
      L i ↔ L ⟨t,by omega⟩ := by
    obtain ⟨_,_⟩ := (moved_iff ht _).mp h
    have r := same (i.val-t) (by omega)
    have e : (⟨t+(i.val-t),by omega⟩ : Roster t) = i := by apply Fin.ext; simp only; omega
    rwa [e] at r
  intro i j hi hj h
  exact (step j hj).mpr ((step i hi).mp h)

theorem none_right (ht : 3 ≤ t) (i : Roster t) :
    ¬Hit (amendment ht) (actual t) i := by
  change ¬(offset i = i ∨ offset i = advance i)
  unfold offset advance
  split <;> try split
  all_goals try split
  all_goals simp only [Fin.ext_iff]; grind


theorem no_correct_reply (ht : 3 ≤ t) (q : Query (2*t+2)) :
    forms (amendment ht) q ≠ truth (actual t) q := by
  rcases q with ⟨d,i⟩
  intro e
  cases d
  · exact none_right ht i (Or.inl e.symm)
  · change (amendment ht).pos i = (actual t).pos i at e
    apply none_right ht ((actual t).pos i)
    right
    rw [(actual t).right,← e,(amendment ht).right]

def low (i : Fin t) : Roster t := ⟨i.val, by omega⟩

def checks (t : Nat) : List (Query (2*t+2)) := askFor false ((List.finRange t).map low)

theorem check_length (t : Nat) : (checks t).length = t := by simp [checks,askFor]

theorem checked_iff (i : Roster t) :
    Checked (actual t) (checks t) i ↔ i.val < t := by
  constructor
  · intro hi
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hj
    exact u.isLt
  · intro hi
    let u : Fin t := ⟨i.val, hi⟩
    have e : (low u) = i := rfl
    have x : i ∈ (List.finRange t).map low := List.mem_map.mpr ⟨u,List.mem_finRange _,e⟩
    exact List.mem_map.mpr ⟨(false,i),asked false x,rfl⟩

theorem number_checked (t : Nat) :
    size (Checked (actual t) (checks t)) = (checks t).length := by
  rw [check_length]
  apply (exactSize _).unique
  have inj : Function.Injective (@low t) := fun _ _ e => Fin.ext (congrArg (fun x : Roster t => x.val) e)
  refine ⟨(List.finRange t).map low,
    List.Pairwise.map _ (by intro i j n e; exact n (inj e)) (List.nodup_finRange _),by simp,?_⟩
  intro i
  rw [checked_iff,List.mem_map]
  constructor
  · rintro ⟨x,_,rfl⟩
    exact x.isLt
  · intro hi
    exact ⟨⟨i.val,hi⟩,List.mem_finRange _,rfl⟩

theorem reserved_iff (i : Roster t) :
    Reserved (actual t) (checks t) i ↔ t+2 ≤ i.val := by
  rw [Reserved,checked_iff]
  change (undoOffset i).val < t ↔ _
  unfold undoOffset
  split <;> grind

theorem sharp (ht : 3 ≤ t) :
    Refutes (amendment ht) (actual t) (checks t) 3 := by
  apply (certificate (d:=2) (by rw [check_length])).mpr
  refine ⟨number_checked _,fun i _ => none_right ht i,?_,?_⟩
  · intro i hi
    rw [moved_iff]
    have hx := hi.1
    have hn := hi.2
    rw [checked_iff] at hx
    rw [reserved_iff] at hn
    omega
  · refine ⟨fun i => i.val < t,?_,fun i => (checked_iff i).mp,?_⟩
    · intro i
      change (advance i).val < t ↔ _
      unfold advance
      repeat' split
      all_goals grind
    · intro i hi
      have := (reserved_iff i).mp hi
      omega

theorem journal_sharp :
    ∃ (b w : Order 1024) (qs : List (Query 1024)),
      OneCycle b ∧ (∀ i, b.name i ≠ i ↔ 511 ≤ i.val ∧ i.val < 1022) ∧
      (∀ q, forms b q ≠ truth w q) ∧ qs.length = 511 ∧
      ¬∃ o, Consistent w o qs ∧ Candidate (forms b) 2045 o := by
  have ht : 3 ≤ 511 := by omega
  refine ⟨amendment ht,actual 511,checks 511,sole_cycle ht,moved_iff ht,
    no_correct_reply ht,check_length _,?_⟩
  rintro ⟨o,c,g⟩
  have a : points (amendment ht) o < 3 := sharp ht o c
  have e : points (amendment ht) o + errors (forms (amendment ht)) o = 2048 :=
    points_errors _ _
  unfold Candidate at g
  omega

end Referee.Registrar
