import Std

/-! Adaptive decision trees with a budget of false answers. A question is
one position or one name. Leaves carry the entire decoded answer. -/
namespace Referee.Questions

inductive Tree (Q A H : Type) where
  | done (result : H)
  | ask (q : Q) (next : A → Tree Q A H)

open Tree
variable {Q A H : Type}

def Within : Tree Q A H → Nat → Prop
  | .done _, _ => True
  | .ask _ _, 0 => False
  | .ask _ f, n+1 => ∀ a, Within (f a) n

def Fixed : Tree Q A H → List Q → Prop
  | .done _, [] => True
  | .ask q f, r::rs => q=r ∧ ∀ a, Fixed (f a) rs
  | _, _ => False

def Fresh : Tree Q A H → List Q → Prop
  | .done _, _ => True
  | .ask q f, seen => q ∉ seen ∧ ∀ a, Fresh (f a) (q::seen)

def path (truth : Q → A) : Nat → Tree Q A H → List Q
  | 0, _ => []
  | _+1, .done _ => []
  | n+1, .ask q f => q::path truth n (f (truth q))

theorem path_length (truth : Q → A) (n : Nat) (t : Tree Q A H) :
    (path truth n t).length ≤ n := by
  induction n generalizing t with
  | zero => simp [path]
  | succ n ih =>
    cases t with
    | done _ => simp [path]
    | ask q f => simpa [path] using ih (f (truth q))

variable [DecidableEq A]

def miss (a b : A) := if a=b then 0 else 1

def Safe (truth : Q → A) (target : H) : Tree Q A H → Nat → Prop
  | .done g, _ => g = target
  | .ask q f, b => ∀ a, miss (truth q) a ≤ b → Safe truth target (f a) (b - miss (truth q) a)

def dist (h g : Q → A) : List Q → Nat
  | [] => 0
  | q::qs => miss (h q) (g q) + dist h g qs

theorem triangle (qs : List Q) (h g r : Q → A) :
    dist h g qs ≤ dist h r qs + dist g r qs := by
  induction qs with
  | nil => simp [dist]
  | cons q qs ih =>
    simp only [dist,miss]
    split <;> split <;> split <;> grind

theorem dist_le (qs : List Q) (h g : Q → A) : dist h g qs ≤ qs.length := by
  induction qs with
  | nil => simp [dist]
  | cons q qs ih => simp only [dist,miss,List.length_cons]; split <;> omega

variable {f g : Q → A} {u v : H} {t : Tree Q A H} {b c n : Nat}

/-- Even with early stopping, before the last slot on the truthful path
the other order must have spent more than its whole error budget. -/
theorem adaptive_separation (hne : u ≠ v) (hs : Safe f u t 1) (ht : Safe g v t b)
    (hd : Within t (n+1)) : b < dist g f (path f n t) := by
  induction n generalizing b t with
  | zero =>
    cases t with
    | done r => simp [Safe] at hs ht; grind
    | ask q next =>
      have hu := hs (g q) (by unfold miss; split <;> omega)
      have hv := ht (g q) (by simp [miss])
      have hz := hd (g q)
      cases hh : next (g q) with
      | done r => rw [hh] at hu hv; simp only [Safe] at hu hv; grind
      | ask s k => rw [hh] at hz; exact False.elim hz
  | succ n ih =>
    cases t with
    | done r => simp [Safe] at hs ht; grind
    | ask q next =>
      rw [path,dist]
      by_cases h : miss (g q) (f q) ≤ b
      · have hu := hs (f q) (by simp [miss])
        simp only [miss,ite_true,Nat.sub_zero] at hu
        have := ih hu (ht (f q) h) (hd (f q))
        omega
      · omega

/-- Fixed lists require the sum of the two error budgets plus one. -/
theorem fixed_separation {qs : List Q} (hne : u ≠ v) (hs : Safe f u t b)
    (ht : Safe g v t c) (hd : Fixed t qs) : b+c < dist f g qs := by
  induction qs generalizing b c t with
  | nil =>
    cases t <;> simp [Fixed,Safe] at * <;> grind
  | cons q qs ih =>
    cases t with
    | done r => exact False.elim hd
    | ask z next =>
      obtain ⟨rfl,hx⟩ := hd
      rw [dist]
      by_cases h : miss (f z) (g z) ≤ b
      · have hv := ht (g z) (by simp [miss])
        simp only [miss,ite_true,Nat.sub_zero] at hv
        have := ih (hs (g z) h) hv (hx _)
        omega
      · by_cases h' : miss (g z) (f z) ≤ c
        · have hu := hs (f z) (by simp [miss])
          simp only [miss,ite_true,Nat.sub_zero] at hu
          have := ih hu (ht (f z) h') (hx _)
          have he : miss (g z) (f z) = miss (f z) (g z) := by unfold miss; split <;> split <;> grind
          omega
        · have e : miss (g z) (f z) ≤ 1 := by unfold miss; split <;> omega
          have d : miss (f z) (g z) ≤ 1 := by unfold miss; split <;> omega
          omega

theorem adaptive_three (hne : u ≠ v) (hs : Safe f u t 1) (ht : Safe g v t 1)
    (hd : Within t n) : 3 ≤ n := by
  cases n with
  | zero =>
    cases t <;> simp [Within,Safe] at * <;> grind
  | succ n =>
    have := adaptive_separation hne hs ht hd
    have := dist_le (path f n t) g f
    have := path_length f n t
    omega

variable [DecidableEq Q]

def collect (finish : (Q → A) → Tree Q A H) : List Q → (Q → A) → Tree Q A H
  | [], r => finish r
  | q::qs,r => ask q (fun a => collect finish qs (fun i => if i = q then a else r i))

theorem collect_safe (finish : (Q → A) → Tree Q A H) (qs : List Q) (uniq : qs.Nodup)
    (r : Q → A) (h : ∀ (w : Q → A), (∀ i, i ∉ qs → w i = r i) →
      ∀ left, dist f w qs + left ≤ b → Safe f u (finish w) left) :
    Safe f u (collect finish qs r) b := by
  induction qs generalizing b r with
  | nil =>
    rw [collect]
    exact h r (by simp) b (by simp [dist])
  | cons q qs ih =>
    obtain ⟨hq,ht⟩ := List.nodup_cons.mp uniq
    rw [collect,Safe]
    intro a he
    apply ih ht
    intro w hw left hleft
    apply h w
    · intro i hi
      simp only [List.mem_cons,not_or] at hi
      rw [hw i hi.2,ite_eq_right hi.1]
    · have hwq : w q = a := by rw [hw _ hq]; simp
      rw [dist,hwq]
      omega

omit [DecidableEq A] in
theorem collect_within (finish : (Q → A) → Tree Q A H) (qs : List Q) (r : Q → A)
    (h : ∀ w, Within (finish w) n) : Within (collect finish qs r) (qs.length+n) := by
  induction qs generalizing r with
  | nil => simpa [collect] using h r
  | cons q qs ih =>
    rw [collect,List.length_cons,Nat.succ_add,Within]
    intro a
    exact ih _

omit [DecidableEq A] in
theorem collect_fresh (finish : (Q → A) → Tree Q A H) (qs : List Q) (r : Q → A)
    (seen : List Q) (uniq : qs.Nodup) (newq : ∀ q ∈ qs, q ∉ seen)
    (h : ∀ w past, (∀ q ∈ past, q ∈ qs ∨ q ∈ seen) → Fresh (finish w) past) :
    Fresh (collect finish qs r) seen := by
  induction qs generalizing seen r with
  | nil => exact h r seen (by simp)
  | cons q qs ih =>
    obtain ⟨hn,hu⟩ := List.nodup_cons.mp uniq
    rw [collect,Fresh]
    refine ⟨newq q List.mem_cons_self,fun _ => ih _ _ hu ?_ ?_⟩
    · intro i hi
      have := newq i (by simp [hi])
      simp only [List.mem_cons]
      grind
    · intro w past hp
      apply h w past
      intro i hi
      have := hp i hi
      simp only [List.mem_cons] at *
      grind

omit [DecidableEq A] in
theorem collect_fixed (decode : (Q → A) → H) (qs : List Q) (r : Q → A) :
    Fixed (collect (fun w => done (decode w)) qs r) qs := by
  induction qs generalizing r with
  | nil => trivial
  | cons q qs ih => exact ⟨rfl,fun _ => ih _⟩

end Referee.Questions
