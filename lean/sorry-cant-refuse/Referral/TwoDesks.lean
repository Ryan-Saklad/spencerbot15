import Referral.Partition
/-! Probability inequalities for empirical files, stated after clearing
all denominators. Use repetitions to represent positive rational mass.
The geometric ordered-list bound is an explicit input to the general
theorem. A separate proof covers files that fill their common pool. -/
namespace Referral.Partition
variable {α : Type}

private theorem two_prod (x y : Nat) : 2*x*y ≤ x*x + y*y := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have he : x*x+(x+d)*(x+d)=2*x*(x+d)+d*d := by grind
    omega
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have he : (y+d)*(y+d)+y*y=2*(y+d)*y+d*d := by grind
    omega

private theorem one_row (x : Nat) (cs : List (List α)) :
    2*x*cs.flatten.length ≤ cs.length*(x*x)+squares cs := by
  induction cs with
  | nil => simp [squares]
  | cons c cs ih =>
    have h := two_prod x c.length
    rw [List.flatten_cons,List.length_append,List.length_cons,squares,
      Nat.succ_mul cs.length,Nat.mul_add]
    omega

private theorem two_rows (cs ds : List (List α)) :
    2*cs.flatten.length*ds.flatten.length ≤
      ds.length*squares cs+cs.length*squares ds := by
  induction cs with
  | nil => simp [squares]
  | cons c cs ih =>
    have h := one_row c.length ds
    rw [List.flatten_cons,List.length_append,List.length_cons,squares,
      Nat.succ_mul cs.length,Nat.mul_add 2,Nat.add_mul,Nat.mul_add ds.length]
    omega

theorem squares_bound (cs : List (List α)) :
    cs.flatten.length*cs.flatten.length ≤ cs.length*squares cs := by
  have h := two_rows cs cs
  rw [Nat.mul_assoc] at h
  omega

variable (K : α → α → Bool)

theorem ordered_bound {w : Nat} {xs : List α} (hw : Small K xs w) :
    ∃ cs : List (List α), cs.flatten.Perm xs ∧ cs.length ≤ w ∧
      3*(xs.length*xs.length) + w*edits K cs ≤ 3*(w*edges K xs xs) ∧
      3*squares cs + edits K cs ≤ 3*edges K xs xs := by
  obtain ⟨cs,h,hlen,hed⟩ := stability K hw
  refine ⟨cs,h,hlen,?_,hed⟩
  have hsq := Nat.le_trans (squares_bound cs) (Nat.mul_le_mul_right _ hlen)
  rw [h.length_eq] at hsq
  have mul := Nat.mul_le_mul_left w hed
  rw [Nat.mul_add,Nat.mul_left_comm w 3,Nat.mul_left_comm w 3] at mul
  omega

def failures (xs : List α) := xs.filter (fun x => K x x)

theorem diag_small (xs : List α) : (failures K xs).length ≤ xs.length :=
  List.length_filter_le _ _

theorem failure_block (xs : List α) :
    edges K (failures K xs) (failures K xs) ≤ edges K xs xs := by
  let u := failures K xs
  let v := xs.filter fun x => !K x x
  have h : (u++v).Perm xs := List.filter_append_perm (fun x => K x x) xs
  have he : edges K xs xs =
      edges K u u + edges K u v + edges K v (u++v) := by
    rw [← perm_left K h xs,← perm_right K (u++v) h,append_left,append_right K u]
  rw [he]
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem desk_failure {xs : List α} {w : Nat} (hw : Small K (failures K xs) w) :
    (failures K xs).length*(failures K xs).length ≤ w*edges K xs xs := by
  obtain ⟨_,_,_,hed,_⟩ := ordered_bound K hw
  have h := Nat.mul_le_mul_left w (failure_block K xs)
  omega

/-- The loss from the ideal gain 1-1/w is the sum of two nonnegative
terms in the article. In counts, w*edges ≥ b² for b diagonal failures. -/
theorem desk_gain {xs : List α} {w : Nat} (hw : Small K (failures K xs) w)
    (hw2 : 2 ≤ w) :
    w*(failures K xs).length*xs.length + xs.length*xs.length ≤
      w*(xs.length*xs.length)+w*edges K xs xs := by
  have h := desk_failure K hw
  have hb := diag_small K xs
  generalize (failures K xs).length = b at *
  generalize xs.length = n at *
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hw2
  have eq : (2+c)*b*(b+d)+(b+d)*(b+d) + (d*d+c*d*(b+d)) =
      (2+c)*((b+d)*(b+d))+b*b := by grind
  omega

/-- Finite keys suffice when each directly failing file has a label,
equal labels guarantee cross failure, and at most w distinct labels exist. -/
theorem of_colors {xs : List α} {β : Type} (key : α → β)
    (keys : List β) (hkey : ∀ x ∈ xs, key x ∈ keys)
    (hmiss : ∀ x ∈ xs, ∀ y ∈ xs, key x = key y → K x y = true) :
    Small K xs keys.length := by
  classical
  intro ys hy ord
  have uniq : (ys.map key).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact ord.imp_of_mem (by
      intro a b ha hb hab hsame
      have hx := hmiss a (hy a ha) b (hy b hb) hsame
      simp [hx] at hab)
  have sub : ys.map key ⊆ keys := by
    intro y h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact hkey x (hy _ hx)
  simpa using uniq.length_le_of_subset sub

end Referral.Partition
