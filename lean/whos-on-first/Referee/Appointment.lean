import Referee.Correction

/-! A fixed list and a direct decoder. If the duplicated name was the
one omitted from the reverse questions, consult the missing name instead.
Its true position is precisely the location of the false forward answer. -/
namespace Referee.PermutationDesk
open Referee.Questions Referee.Questions.Tree

variable {k : Nat}

def slate (omitName : Index k) :=
  positions k ++ askFor true ((List.finRange k).erase omitName)

theorem slate_length (o : Index k) : (slate o).length = 2*k-1 := by
  simp only [slate,positions,askFor,List.length_append,List.length_map,
    List.length_erase_of_mem (List.mem_finRange o),List.length_finRange]
  have := o.isLt
  omega

theorem slate_unique (o : Index k) : (slate o).Nodup := by
  rw [slate,List.nodup_append]
  refine ⟨fresh_forward _,new_queries _ ((List.nodup_finRange _).erase o),?_⟩
  intro a ha b hb he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
  subst a
  exact no_reverse i ha

theorem all_positions (o i : Index k) : (false,i) ∈ slate o :=
  List.mem_append.mpr (Or.inl (forward _))

theorem other_names {o i : Index k} (h : i ≠ o) : (true,i) ∈ slate o :=
  List.mem_append.mpr (Or.inr (asked true ((List.mem_erase_of_ne h).mpr (List.mem_finRange i))))

def decode (o : Index k) (w : Query k → Index k) : Index k → Index k :=
  let v := fun i => w (false,i)
  match duplicate v, absent v with
  | some dup,some missing =>
    if dup = o then fun j => if j = w (true,missing) then missing else v j
    else repair v dup missing (w (true,dup))
  | _,_ => v

def appointments (o : Index k) : Plan k :=
  collect (fun w => done (decode o w)) (slate o) Prod.snd

theorem fixed_decode (p : Order k) (o : Index k) (w : Query k → Index k)
    (h : dist (truth p) w (slate o) ≤ 1) : decode o w = p.name := by
  let v := fun i => w (false,i)
  by_cases he : ∀ i, p.name i = v i
  · have e : (fun i => w (false,i)) = p.name := (funext he).symm
    simp only [decode,e,clean]
  obtain ⟨i,hi⟩ := Classical.not_forall.mp he
  have bad : truth p (false,i) ≠ w (false,i) := hi
  have all : ∀ q ∈ slate o, q ≠ (false,i) → w q = truth p q := by
    intro q hq hn
    apply Classical.byContradiction
    intro hd
    have := two_errors hq (all_positions o i) hn (Ne.symm hd) bad
    omega
  have hc : Corrupted p v i :=
    ⟨hi,fun j hj => all _ (all_positions o j) (by simp [hj])⟩
  have rev : ∀ a, a ≠ o → w (true,a) = p.pos a :=
    fun a hne => all _ (other_names hne) (by simp)
  unfold decode
  simp only [show (fun i => w (false,i)) = v from rfl,hc.repeated,hc.missing]
  split
  · rename_i hdup
    have hmo : p.name i ≠ o := by rw [← hdup]; exact hi
    rw [rev _ hmo,p.left]
    funext j
    split
    · rename_i e; rw [e]
    · exact hc.rest _ (by assumption)
  · rename_i hdup
    rw [rev _ hdup]
    exact hc.restored

theorem fixed_correct (o : Index k) : Solves (appointments o) := by
  intro p
  apply collect_safe _ _ (slate_unique _)
  intro w _ left h
  exact fixed_decode p o w (by omega)

theorem fixed_schedule (o : Index k) : Fixed (appointments o) (slate o) :=
  collect_fixed _ _ _

theorem fixed_fresh (o : Index k) : Fresh (appointments o) [] := by
  apply collect_fresh _ _ _ _ (slate_unique _) (by simp)
  intro w past _
  trivial

theorem optimal_adaptive (hk : 2 ≤ k) (n : Nat) :
    (∃ t : Plan k, Solves t ∧ Fresh t [] ∧ Within t n) ↔ k+1 ≤ n := by
  constructor
  · rintro ⟨t,hs,_,hd⟩
    exact adaptive_lower hk hs hd
  · intro hn
    have mono : ∀ (t : Plan k) (a b : Nat), Within t a → a ≤ b → Within t b := by
      intro t a
      induction a generalizing t with
      | zero =>
        intro b h _
        cases t with
        | done _ => trivial
        | ask _ _ => exact False.elim h
      | succ a ih =>
        intro b ha hb
        cases b with
        | zero => omega
        | succ b =>
          cases t with
          | done _ => trivial
          | ask _ _ => exact fun x => ih _ _ (ha x) (by omega)
    exact ⟨adaptive k,adaptive_correct _,adaptive_fresh _,mono _ _ _ (adaptive_within _) hn⟩

theorem optimal_fixed (hk : 2 ≤ k) (n : Nat) :
    (∃ (t : Plan k) (qs : List (Query k)), Solves t ∧ Fresh t [] ∧ Fixed t qs ∧ qs.length ≤ n) ↔
      2*k-1 ≤ n := by
  constructor
  · rintro ⟨t,qs,hs,_,hd,hl⟩
    exact Nat.le_trans (fixed_lower hk hs hd) hl
  · intro hn
    let o : Index k := ⟨0,by omega⟩
    exact ⟨appointments o,slate o,fixed_correct _,fixed_fresh _,fixed_schedule _,
      by rw [slate_length]; exact hn⟩

end Referee.PermutationDesk
