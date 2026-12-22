import Referee.RepeatPolicy

/-! The second schedule for a menu determined by a fixed shortlist of
forward questions. Its high thresholds are exactly those questions. -/
namespace Referee.Staircase
open Referee.PermutationDesk Referee.Questions Referee.Recount
variable {P : Type} {k : Nat}

def high (S : List (Index k)) (m : Nat) (q : Query k) :=
  m + if q.2 ∈ S then 1 else 0

theorem high_cost (S : List (Index k)) (hd : S.Nodup) (m : Nat) :
    cost (high S m) (positions k) = m*k + S.length := by
  have count (U : List (Index k)) : cost (high S m) (askFor false U) =
      m*U.length + (S.map U.count).sum := by
    induction U with
    | nil =>
      have hz : ∀ R : List (Index k), (R.map ([] : List (Index k)).count).sum = 0 := by
        intro R
        induction R with
        | nil => rfl
        | cons x R ih => rw [List.map_cons,List.sum_cons,ih]; simp
      rw [hz]; simp [cost,askFor]
    | cons i U ih =>
      have hc := tally S (false,i) (askFor false U)
      have uses_eq (V : List (Index k)) : uses (askFor false V) = V.count := by
        funext x; simp [uses,askFor,Function.comp_def]
      change ((S.map (uses (askFor false (i::U)))).sum = (S.map (uses (askFor false U))).sum + S.count i) at hc
      rw [uses_eq,uses_eq] at hc
      rw [hd.count] at hc
      rw [show cost (high S m) (askFor false (i::U)) =
          high S m (false,i) + cost (high S m) (askFor false U) by simp [cost,askFor]]
      rw [ih,List.length_cons,Nat.mul_succ]
      simp only [high]
      omega
  have h := count (List.finRange k)
  have hc : (S.map (List.finRange k).count).sum = S.length := by
    clear h hd count
    induction S with
    | nil => rfl
    | cons i S ih =>
      rw [List.map_cons,List.sum_cons,ih,(List.nodup_finRange k).count,
        ite_eq_left (List.mem_finRange _),List.length_cons]
      omega
  rw [List.length_finRange,hc] at h
  exact h

def Determines (M : P → Order k) (S : List (Index k)) :=
  ∀ p r, (∀ i ∈ S, (M p).name i = (M r).name i) → (M p).name = (M r).name

theorem high_apart {M : P → Order k} {S : List (Index k)} (hd : Determines M S)
    (m : Nat) (p r : P) (hne : (M p).name ≠ (M r).name) :
    2*m < penalty (positions k) (high S m) (truth (M p)) (truth (M r)) := by
  obtain ⟨i,hi⟩ := Classical.not_forall.mp (fun h => hne (hd p r h))
  have hmem : i ∈ S := Classical.byContradiction (fun hn => hi (fun hx => False.elim (hn hx)))
  have bad : (M p).name i ≠ (M r).name i := fun h => hi (fun _ => h)
  obtain ⟨x,y,hxy,hx,hy⟩ := differ _ _ hne
  have two : ∃ j, i ≠ j ∧ (M p).name j ≠ (M r).name j := by
    by_cases h : i=x
    · exact ⟨y,by grind,hy⟩
    · exact ⟨x,h,hx⟩
  obtain ⟨j,hij,hj⟩ := two
  have h := hit_twice (a:=high S m) (f:=truth (M p)) (g:=truth (M r))
    (forward i) (forward j) (by simp [hij]) bad hj
  simp only [high,ite_eq_left hmem] at h
  omega

def HighMiss (p : Order k) (w : Index k → Index k) (S : List (Index k)) :=
  ∃ i ∈ S, p.name i ≠ w i

theorem almost {S : List (Index k)} {m : Nat} (w : Query k → Index k)
    (p : Order k) (h : penalty (positions k) (high S m) (truth p) w ≤ 2*m)
    (bad : HighMiss p (fun i => w (false,i)) S) : Near p (fun i => w (false,i)) := by
  obtain ⟨i,hi,he⟩ := bad
  have only (j : Index k) (hj : p.name j ≠ w (false,j)) : i = j := by
    apply Classical.byContradiction
    intro hn
    have hu := hit_twice (f:=truth p) (a:=high S m) (forward i) (forward j)
      (by simp [hn]) he hj
    have low : 2*m < high S m (false,i) + high S m (false,j) := by
      simp only [high,ite_eq_left hi]
      omega
    omega
  exact fun x y hx hy => (only x hx).symm.trans (only y hy)

theorem if_matching {p r s : Order k} {w : Index k → Index k} {S : List (Index k)}
    (hp : ¬HighMiss p w S) (hr : HighMiss r w S) (hs : HighMiss s w S)
    (nr : Near r w) (ns : Near s w) : r.name = s.name := by
  obtain ⟨i,hi,he⟩ := hr
  obtain ⟨j,hj,hf⟩ := hs
  by_cases e : i=j
  · subst j; exact same_error nr ns he hf
  have hw : w i ≠ w j := by
    have h1 : p.name i = w i := Classical.byContradiction (fun h => hp ⟨i,hi,h⟩)
    have h2 : p.name j = w j := Classical.byContradiction (fun h => hp ⟨j,hj,h⟩)
    rw [← h1,← h2]
    exact fun h => e (p.injective h)
  let z := r.pos (w i)
  have hz : r.name z = w i := r.right _
  have nzi : z ≠ i := fun h => he (by rw [← h]; rw [hz]; rw [h])
  have ww : w z = w i := by
    by_cases h : r.name z = w z
    · exact h.symm.trans hz
    · exact False.elim (nzi (nr z i h he))
  have nzj : z ≠ j := by intro h; subst j; exact hw ww.symm
  have hit : s.name z = w z := by
    apply Classical.byContradiction
    intro h
    exact nzj (ns z j h hf)
  have si : s.name i = w i := by
    apply Classical.byContradiction
    intro h
    exact e (ns i j h hf)
  exact False.elim (nzi (s.injective (hit.trans (ww.trans si.symm))))


theorem high_few {M : P → Order k} {S : List (Index k)} (hd : Determines M S)
    (m : Nat) (w : Query k → Index k) :
    Few (fun p => (M p).name)
      (fun p => penalty (positions k) (high S m) (truth (M p)) w) (2*m) := by
  intro p r s hp hr hs
  let v := fun i => w (false,i)
  have unique {i j : P} (hi : ¬HighMiss (M i) v S) (hj : ¬HighMiss (M j) v S) :
      (M i).name = (M j).name := by
    apply hd
    intro x hx
    have eq : (M i).name x = v x := Classical.byContradiction (fun h => hi ⟨x,hx,h⟩)
    rw [eq]
    exact Eq.symm (Classical.byContradiction (fun h => hj ⟨x,hx,h⟩))
  by_cases a : HighMiss (M p) v S <;>
    by_cases b : HighMiss (M r) v S <;>
    by_cases c : HighMiss (M s) v S
  · exact two_repairs (almost w _ hp a) (almost w _ hr b) (almost w _ hs c)
  · exact Or.inl (if_matching c a b (almost w _ hp a) (almost w _ hr b))
  · exact Or.inr (Or.inl (if_matching b a c (almost w _ hp a) (almost w _ hs c)))
  · exact Or.inr (Or.inr (unique b c))
  · exact Or.inr (Or.inr (if_matching a b c (almost w _ hr b) (almost w _ hs c)))
  · exact Or.inr (Or.inl (unique a c))
  · exact Or.inl (unique a b)
  · exact Or.inl (unique a b)

theorem shortlist (hk : 2 ≤ k) {M : P → Order k} {S : List (Index k)}
    (hd : Determines M S) (hn : S.Nodup) (m : Nat) :
    ∃ T : Plan k, ∀ p, Safe (truth (M p)) (M p).name T (2*m) ∧
      ∀ t, t ≤ 2*m → Limited (truth (M p)) T t (m*k + S.length + t) := by
  obtain ⟨T,h⟩ := threshold_tree (fun p => truth (M p)) (fun p => (M p).name)
    (2*m) id (⟨0,by omega⟩ : Index k) (high S m) (positions k) (fresh_forward k)
    (fun p r => inverse_agree _ _) (fun p r => distinguished _ _)
    (high_apart hd m) (high_few hd m)
  rw [high_cost S hn] at h
  exact ⟨T,fun p => guarantees (h p)⟩

end Referee.Staircase
