import Referee.Staircase
import Referee.Thresholds

/-! The direct position batches for the permutation desk leave at most
two possible orders. This includes the zero threshold in the noiseless case. -/
namespace Referee.Staircase
open Referee.PermutationDesk Referee.Questions Referee.Recount
variable {k : Nat}

theorem differ (p r : Order k) (hne : p.name ≠ r.name) :
    ∃ i j, i ≠ j ∧ p.name i ≠ r.name i ∧ p.name j ≠ r.name j := by
  have hn : ¬∀ i, p.name i = r.name i := fun h => hne (funext h)
  obtain ⟨i,hi⟩ := Classical.not_forall.mp hn
  let j := p.pos (r.name i)
  have hj : p.name j = r.name i := p.right _
  have nij : i ≠ j := fun he => hi ((congrArg p.name he).trans hj)
  refine ⟨i,j,nij,hi,?_⟩
  intro he
  exact nij (r.injective (hj.symm.trans he))

theorem inverse_agree (p r : Order k) (he : p.name = r.name) : truth p = truth r := by
  have e : p.pos = r.pos := by
    funext i
    apply p.injective
    rw [p.right,he,r.right]
  funext q
  simp only [truth,e,he]

theorem distinguished (p r : Order k) (hne : p.name ≠ r.name) :
    ∃ q, truth p q ≠ truth r q := by
  obtain ⟨i,_,_,h,_⟩ := differ p r hne
  exact ⟨(false,i),h⟩

def Near (p : Order k) (w : Index k → Index k) :=
  ∀ i j, p.name i ≠ w i → p.name j ≠ w j → i = j

theorem same_error {p r : Order k} {w : Index k → Index k}
    (hp : Near p w) (hr : Near r w) {i : Index k}
    (he : p.name i ≠ w i) (hg : r.name i ≠ w i) : p.name = r.name := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨j,l,hjl,hj,hl⟩ := differ p r hn
  have one : ∀ x, p.name x ≠ r.name x → i=x := by
    intro x hx
    by_cases hw : p.name x = w x
    · exact hr _ _ hg (by grind)
    · exact hp _ _ he hw
  exact hjl ((one j hj).symm.trans (one l hl))

theorem two_repairs {p r s : Order k} {w : Index k → Index k}
    (hp : Near p w) (hr : Near r w) (hs : Near s w) :
    p.name = r.name ∨ p.name = s.name ∨ r.name = s.name := by
  by_cases he : p.name = w
  · left
    apply Classical.byContradiction
    intro hn
    obtain ⟨i,j,hij,hi,hj⟩ := differ p r hn
    rw [← he] at hr
    exact hij (hr i j (Ne.symm hi) (Ne.symm hj))
  have hn : ¬∀ i, p.name i = w i := fun h => he (funext h)
  obtain ⟨i,hi⟩ := Classical.not_forall.mp hn
  let j := p.pos (w i)
  have hj : p.name j = w i := p.right _
  have hij : i ≠ j := fun e => hi ((congrArg p.name e).trans hj)
  have hw : w j = w i := by
    by_cases h : p.name j = w j
    · exact h.symm.trans hj
    · exact False.elim (hij (hp i j hi h))
  by_cases er : r.name i = w i
  · by_cases es : s.name i = w i
    · right; right
      exact same_error hr hs (i:=j)
        (fun h => hij (r.injective (by rw [er,h,hw])))
        (fun h => hij (s.injective (by rw [es,h,hw])))
    · exact Or.inr (Or.inl (same_error hp hs hi es))
  · exact Or.inl (same_error hp hr hi er)

def PairCover (k e : Nat) (a : Query k → Nat) :=
  ∀ i j, i ≠ j → e < a (false,i) + a (false,j)

theorem list_decode {a : Query k → Nat} {e : Nat} (ha : PairCover k e a)
    (w : Query k → Index k) (p : Order k)
    (h : penalty (positions k) a (truth p) w ≤ e) :
    Near p (fun i => w (false,i)) := by
  intro i j h1 h2
  apply Classical.byContradiction
  intro hn
  have low := hit_twice (a:=a) (f:=truth p) (g:=w) (forward i) (forward j)
    (by simp [hn]) h1 h2
  have := ha i j hn
  omega

theorem permutation_tree {e : Nat} {a : Query k → Nat} (ha : PairCover k e a)
    (i : Index k) : ∃ T, ∀ p : Order k, Good (truth p) p.name T e (cost a (positions k)) := by
  apply threshold_tree truth Order.name e id i a _ (fresh_forward k) inverse_agree distinguished
  · intro p r ne
    obtain ⟨x,y,hxy,hx,hy⟩ := differ p r ne
    exact Nat.lt_of_lt_of_le (ha x y hxy)
      (hit_twice (forward x) (forward y) (by simp [hxy]) hx hy)
  · intro w p r s hp hr hs
    exact two_repairs (list_decode ha w p hp) (list_decode ha w r hr) (list_decode ha w s hs)

end Referee.Staircase
