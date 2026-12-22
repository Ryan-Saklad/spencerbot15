import Referee.SupportCounts

/-! Hamming shells on permutations and the two boundary terms for a
spoiled record. All counts include the smaller and empty populations
whenever their required indices exist. -/
namespace Referee.Ambiguity
open Referee.PermutationDesk
variable {k : Nat}

theorem shell (k r : Nat) : Exact (fun p : Order k => moves p = r) (choose k r * derange r) := by
  have h := count_shapes (fun _ => True) derange [] (List.finRange k)
    (List.nodup_finRange _) (fun _ hd _ => (carries_count hd).congr (by simp)) r
  simp only [List.length_finRange,List.length_nil,Nat.zero_add] at h
  apply h.congr
  intro p
  simp [Shape]

theorem shell_moving (x : Index k) (r : Nat) :
    Exact (fun p : Order k => moves p = r+1 ∧ Moved p x) (choose (k-1) r * derange (r+1)) := by
  let B := (List.finRange k).erase x
  have hd : ([x]++B).Nodup := by
    simp only [List.cons_append,List.nil_append,List.nodup_cons]
    exact ⟨(List.nodup_finRange k).not_mem_erase,(List.nodup_finRange k).erase _⟩
  have h := count_shapes (fun _ => True) derange [x] B hd
    (fun _ hu _ => (carries_count hu).congr (by simp)) r
  have bl : B.length = k-1 := by
    unfold B
    rw [List.length_erase_of_mem (List.mem_finRange _),List.length_finRange]
  rw [bl,show [x].length+r=r+1 by simp [Nat.add_comm]] at h
  apply h.congr
  intro p
  have cover : ∀ z, Moved p z → z ∈ [x] ∨ z ∈ B := by
    intro z _
    by_cases he : z=x
    · exact Or.inl (by simp [he])
    · exact Or.inr ((List.mem_erase_of_ne he).mpr (List.mem_finRange _))
  simp [Shape,Nat.add_comm,and_comm]
  intro _ _; simpa using cover

theorem shell_edge {x y : Index k} (ne : x ≠ y) (r : Nat) :
    Exact (fun p : Order k => moves p = r+2 ∧ p.name x = y)
      (choose (k-2) r * (derange (r+2)/(r+1))) := by
  let U := (List.finRange k).erase x
  let B := U.erase y
  have hy : y ∈ U := (List.mem_erase_of_ne (Ne.symm ne)).mpr (List.mem_finRange _)
  have hu : U.Nodup := (List.nodup_finRange _).erase x
  have hd : ([x,y]++B).Nodup := by
    have hx : x ∉ U := (List.nodup_finRange k).not_mem_erase
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨ne,fun h => hx (List.erase_subset h)⟩,hu.not_mem_erase,hu.erase _⟩
  have h := count_shapes (fun p => p.name x = y) (fun i => derange i/(i-1)) [x,y] B hd
    (fun _ hc hs => fixed_destination hc (hs (by simp)) (hs (by simp)) ne) r
  have bl : B.length = k-2 := by
    unfold B
    rw [List.length_erase_of_mem hy]
    unfold U
    rw [List.length_erase_of_mem (List.mem_finRange _),List.length_finRange]
    omega
  rw [bl,show [x,y].length+r=r+2 by simp; omega,show r+2-1=r+1 by omega] at h
  apply h.congr
  intro p
  constructor
  · rintro ⟨hs,he⟩
    exact ⟨by have := hs.2.2; simp at this; omega,he⟩
  · rintro ⟨hm,he⟩
    have hx : Moved p x := by unfold Moved; rw [he]; exact Ne.symm ne
    have hmy := moved_image p hx
    rw [he] at hmy
    refine ⟨⟨?_,?_,by simp; omega⟩,he⟩
    · intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl <;> assumption
    · intro i _
      by_cases nx : i=x
      · exact Or.inl (by simp [nx])
      by_cases ny : i=y
      · exact Or.inl (by simp [ny])
      exact Or.inr ((List.mem_erase_of_ne ny).mpr
        ((List.mem_erase_of_ne nx).mpr (List.mem_finRange _)))

def ball (k : Nat) : Nat → Nat
  | 0 => choose k 0 * derange 0
  | r+1 => ball k r + choose k (r+1)*derange (r+1)

theorem within (k r : Nat) : Exact (fun p : Order k => moves p ≤ r) (ball k r) := by
  induction r with
  | zero => exact (shell k 0).congr (by intro; simp)
  | succ r ih =>
    apply (ih.add (shell k (r+1)) (by intro p h g; omega)).congr
    intro p
    omega

theorem ball_two (k : Nat) : ball k 2 = 1+k*(k-1)/2 := by
  obtain ⟨h0,h1,h2,_⟩ := short_counts
  simp [ball,choose_zero,choose_two,h0,h1,h2]

end Referee.Ambiguity
