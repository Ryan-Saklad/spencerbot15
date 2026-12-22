import Referee.Shells
import Referee.RepeatPolicy

/-! Actual two-direction query semantics. Relabelling by the confirmed
order and exchanging the directions reduce any one typo to one edge in
the moved set of a permutation. -/
namespace Referee.Ambiguity
open Referee.PermutationDesk Referee.Questions Referee.Recount
variable {k : Nat}

def reverse (p : Order k) : Order k := ⟨p.pos,p.name,p.right,p.left⟩
def compose (p s : Order k) : Order k where
  name i := p.name (s.name i)
  pos i := s.pos (p.pos i)
  left i := by rw [p.left,s.left]
  right i := by rw [s.right,p.right]

def relative (p : Order k) (dir : Bool) (s : Order k) :=
  if dir then reverse (compose (reverse p) s) else compose p s

/-- In the affected direction the relative permutation s gives the
index of the original reply now used by the candidate. -/
theorem read_relative (p s : Order k) (dir : Bool) (i : Index k) :
    truth (relative p dir s) (dir,i) = truth p (dir,s.name i) := by
  cases dir <;> rfl

theorem reply_injective (p : Order k) (dir : Bool) {i j : Index k} :
    truth p (dir,i) = truth p (dir,j) ↔ i=j := by
  constructor
  · cases dir
    · exact fun h => p.injective h
    · intro he
      have h := congrArg p.name (show p.pos i = p.pos j from he)
      rwa [p.right,p.right] at h
  · intro h; rw [h]

theorem relative_injective (p : Order k) (dir : Bool) : Function.Injective (relative p dir) := by
  intro s t he
  apply order_eq
  intro i
  rw [← reply_injective p dir,← read_relative,← read_relative,he]

theorem relative_onto (p : Order k) (dir : Bool) : Function.Surjective (relative p dir) := by
  intro q
  cases dir
  · refine ⟨compose (reverse p) q,?_⟩
    apply order_eq
    intro i
    exact p.right _
  · refine ⟨compose p (reverse q),?_⟩
    apply order_eq
    intro i
    change q.name (p.pos (p.name i)) = q.name i
    rw [p.left]

/-- Every position is queried once and every name is queried once. -/
def full (k : Nat) := positions k ++ askFor true (List.finRange k)

theorem full_properties (k : Nat) :
    (full k).Nodup ∧ (full k).length = 2*k ∧ ∀ q : Query k, q ∈ full k := by
  refine ⟨List.nodup_append.mpr ⟨fresh_forward _,new_queries _ (List.nodup_finRange _),?_⟩,?_,?_⟩
  · intro i hi j hj he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hj
    subst i
    exact no_reverse x hi
  · simp [full,positions,askFor,Nat.two_mul]
  · rintro ⟨dir,i⟩
    cases dir
    · exact List.mem_append.mpr (Or.inl (forward i))
    · exact List.mem_append.mpr (Or.inr (asked _ (List.mem_finRange _)))

abbrev Replies (k : Nat) := Query k → Index k
def errors (r : Replies k) (q : Order k) := dist (truth q) r (full k)
def Candidate (r : Replies k) (e : Nat) (q : Order k) := errors r q ≤ e

def typo (p : Order k) (dir : Bool) (x y : Index k) : Replies k :=
  fun q => if q=(dir,x) then truth p (dir,y) else truth p q

theorem typo_wrong (p : Order k) (dir : Bool) {x y : Index k} (ne : x ≠ y) :
    typo p dir x y (dir,x) ≠ truth p (dir,x) ∧
    ∀ q, q ≠ (dir,x) → typo p dir x y q = truth p q := by
  constructor
  · rw [typo,ite_eq_left rfl,Ne,reply_injective]
    exact Ne.symm ne
  · intro q hn
    exact ite_eq_right hn

theorem all_typos (p : Order k) (dir : Bool) (x : Index k) (r : Replies k)
    (wrong : r (dir,x) ≠ truth p (dir,x))
    (rest : ∀ q, q ≠ (dir,x) → r q = truth p q) :
    ∃ y, x ≠ y ∧ r = typo p dir x y := by
  have hit : ∃ y, truth p (dir,y) = r (dir,x) := by
    cases dir
    · exact ⟨_,p.right _⟩
    · exact ⟨_,p.left _⟩
  obtain ⟨y,hy⟩ := hit
  refine ⟨y,?_,?_⟩
  · intro e; subst y; exact wrong hy.symm
  · funext q
    unfold typo
    split
    · rename_i he; rw [he,hy]
    · exact rest _ (by assumption)

theorem perm_dist {A : Type} {xs ys : List A} (f g : A → Index k) (h : xs.Perm ys) :
    dist f g xs = dist f g ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [dist,dist,ih]
  | swap x y l => simp only [dist]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem perm_all (p : Order k) : ((List.finRange k).map p.name).Perm (List.finRange k) := by
  have nd : ((List.finRange k).map p.name).Nodup :=
    List.Pairwise.map _ (by intro i j hn he; exact hn (p.injective he)) (List.nodup_finRange _)
  apply List.perm_iff_count.mpr
  intro i
  have hi : i ∈ (List.finRange k).map p.name := List.mem_map.mpr
    ⟨p.pos i,List.mem_finRange _,p.right i⟩
  rw [nd.count,(List.nodup_finRange _).count,ite_eq_left hi,ite_eq_left (List.mem_finRange _)]

theorem read_list (p q : Order k) (dir : Bool) (xs : List (Index k)) :
    dist (truth p) (truth q) (askFor dir xs) =
      dist (fun i => truth p (dir,i)) (fun i => truth q (dir,i)) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [show askFor dir (i::xs) = (dir,i)::askFor dir xs by rfl,dist,dist,ih]

theorem counted (s : Order k) (f g : Index k → Index k) (xs : List (Index k))
    (he : ∀ i, f i=g i ↔ s.name i=i) :
    dist f g xs = (xs.filter (fun i => decide (s.name i ≠ i))).length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [dist,ih]
    by_cases h : f i = g i
    · simp [miss,h,(he i).mp h]
    · have h' : s.name i ≠ i := fun e => h ((he i).mpr e)
      simp [miss,h,h',Nat.add_comm]

theorem score_compose (p s : Order k) : errors (truth p) (compose p s) = 2*moves s := by
  have ha : dist (truth (compose p s)) (truth p) (positions k) = moves s := by
    rw [positions,read_list]
    apply counted
    intro i
    exact reply_injective p false
  have hb : dist (truth (compose p s)) (truth p) (askFor true (List.finRange k)) = moves s := by
    rw [read_list]
    have eq (xs : List (Index k)) :
        dist (fun i => truth (compose p s) (true,i)) (fun i => truth p (true,i))
          (xs.map p.name) = dist s.pos id xs := by
      induction xs with
      | nil => rfl
      | cons i xs ih =>
        rw [List.map_cons,dist,dist,ih]
        simp [truth,compose,p.left]
    rw [← perm_dist _ _ (perm_all p),eq]
    apply counted
    intro i
    change s.pos i = i ↔ s.name i=i
    constructor
    · intro h; have e := s.right i; rwa [h] at e
    · intro h; have e := s.left i; rwa [h] at e
  rw [errors,full,joined,ha,hb,Nat.two_mul]

theorem score_reverse (p q : Order k) : errors (truth (reverse p)) (reverse q) =
    errors (truth p) q := by
  rw [errors,errors,full,joined,joined,positions,read_list,read_list,read_list,read_list]
  exact Nat.add_comm _ _

theorem score (p s : Order k) (dir : Bool) :
    errors (truth p) (relative p dir s) = 2*moves s := by
  cases dir
  · exact score_compose p s
  · change errors (truth (reverse (reverse p))) (reverse (compose (reverse p) s)) = _
    rw [score_reverse,score_compose]

end Referee.Ambiguity
