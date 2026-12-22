import Referee.Questions
import Referee.Byline

/-! The translation desk. Each answer gives a candidate switch word
because XOR is its own inverse in either direction. -/
namespace Referee.Majority
open Referee.Questions Referee.Questions.Tree Referee.Order Referee.Byline

variable {b : Nat}
abbrev Query (b : Nat) := Bool × Profile b
abbrev Plan (b : Nat) := Tree (Query b) (Profile b) (Profile b → Profile b)

instance eqWord (b : Nat) : DecidableEq (Profile b) := fun x y =>
  if h : number b x = number b y then isTrue (unique h)
  else isFalse (fun he => h (congrArg (number b) he))

def names (y i : Profile b) := mix i y

def answer (y : Profile b) (q : Query b) := mix q.2 y

def Solves (t : Plan b) := ∀ y : Profile b, Safe (answer y) (names y) t 1

theorem directions (y i : Profile b) :
    answer y (false,i) = occupant y (number b i) ∧
    number b (answer y (true,i)) = rank i y ∧ names y (names y i) = i := by
  rw [occupant,restore]
  exact ⟨rfl,rfl,cancel _ _⟩

def ballot (x y z : Profile b) := if x=y then x else z

def vote (p q r : Profile b) : Plan b :=
  ask (false,p) fun i =>
  ask (false,q) fun j =>
  ask (false,r) fun k =>
    done (names (ballot (mix p i) (mix q j) (mix r k)))

theorem correct (p q r : Profile b) : Solves (vote p q r) := by
  intro y
  unfold vote
  intro i hi j hj k hk
  change names (ballot (mix p i) (mix q j) (mix r k)) = names y
  apply congrArg names
  change miss (mix p y) i ≤ 1 at hi
  change miss (mix q y) j ≤ 1 - miss (mix p y) i at hj
  change miss (mix r y) k ≤ 1 - miss (mix p y) i - miss (mix q y) j at hk
  have hp : mix p i ≠ y → miss (mix p y) i = 1 := by
    intro h
    unfold miss
    split
    · rename_i e; rw [← e,recover] at h; contradiction
    · rfl
  have hq : mix q j ≠ y → miss (mix q y) j = 1 := by
    intro h
    unfold miss
    split
    · rename_i e; rw [← e,recover] at h; contradiction
    · rfl
  have hr : mix r k ≠ y → miss (mix r y) k = 1 := by
    intro h
    unfold miss
    split
    · rename_i e; rw [← e,recover] at h; contradiction
    · rfl
  unfold ballot
  split
  · rename_i e
    apply Classical.byContradiction
    intro hn
    have := hp hn
    have := hq (by rw [← e]; exact hn)
    omega
  · rename_i e
    apply Classical.byContradiction
    intro hn
    have := hr hn
    by_cases h : mix p i = y
    · have := hq (by rw [← h]; exact Ne.symm e)
      omega
    · have := hp h
      omega

theorem scheduled (p q r : Profile b) :
    Fixed (vote p q r) [(false,p),(false,q),(false,r)] ∧ Within (vote p q r) 3 := by
  simp [Fixed,Within,vote]

theorem distinct_queries {p q r : Profile b} (h1 : p ≠ q) (h2 : p ≠ r) (h3 : q ≠ r) :
    Fresh (vote p q r) [] := by
  simp [Fresh,vote,Ne.symm h1,Ne.symm h2,Ne.symm h3]

theorem different {p q : Profile b} (hp : p ≠ q) : names p ≠ names q := by
  intro h
  have := congrArg (mix p) (congrFun h p)
  unfold names at this
  rw [recover,recover] at this
  exact hp this

theorem lower (hb : 2 ≤ b) {n : Nat} {t : Plan b} (hs : Solves t) (hd : Within t n) : 3 ≤ n := by
  have hm : 4 ≤ 2^b := Nat.pow_le_pow_right (show 0 < 2 by decide) hb
  have he : word b 0 ≠ word b 1 := by
    intro h
    have hx := congrArg (number b) h
    rw [numbered _ (by omega),numbered _ (by omega)] at hx
    omega
  exact adaptive_three (different he) (hs _) (hs _) hd

theorem three_questions (hb : 2 ≤ b) :
    ∃ (t : Plan b) (qs : List (Query b)), Solves t ∧ Fresh t [] ∧ Within t 3 ∧
      Fixed t qs ∧ qs.length = 3 := by
  have hm : 4 ≤ 2^b := Nat.pow_le_pow_right (show 0 < 2 by decide) hb
  have diff : ∀ i j, i < j → j < 4 → word b i ≠ word b j := by
    intro i j h k e
    have he := congrArg (number b) e
    rw [numbered _ (by omega),numbered _ (by omega)] at he
    omega
  let p := word b 0
  let q := word b 1
  let r := word b 2
  exact ⟨vote p q r,[(false,p),(false,q),(false,r)],correct _ _ _,
    distinct_queries (diff 0 1 (by decide) (by decide)) (diff 0 2 (by decide) (by decide))
      (diff 1 2 (by decide) (by decide)),(scheduled _ _ _).2,(scheduled _ _ _).1,rfl⟩

end Referee.Majority
