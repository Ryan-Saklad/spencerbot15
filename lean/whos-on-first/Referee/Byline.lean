import Referee.Order

/-! Name recovery. The first bit is the most significant. Scores here are
centered and doubled, then scaled to integers. Earlier positions score more. -/
namespace Referee.Byline
open Referee.Order
variable {n : Nat}

def mix (x y : Profile n) : Profile n := fun i => xor (x i) (y i)

theorem cancel (x y : Profile n) : mix (mix x y) y = x := by
  funext i
  simp [mix]

theorem recover (x y : Profile n) : mix x (mix x y) = y := by
  funext i
  simp [mix]

def number : (n : Nat) → Profile n → Nat
  | 0,_ => 0
  | b+1,x => (if x 0 then 2^b else 0) + number b (dropBit x)

def word : (n : Nat) → Nat → Profile n
  | 0,_ => Fin.elim0
  | b+1,m => Fin.cases (decide (2^b ≤ m)) (word b (m % (2^b)))

theorem below (x : Profile n) : number n x < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ b ih =>
    have := ih (dropBit x)
    rw [number,Nat.pow_succ]
    split <;> omega

theorem restore (x : Profile n) : word n (number n x) = x := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ b ih =>
    have h := below (dropBit x)
    have left : decide (2^b ≤ number (b+1) x) = x 0 := by
      rw [number]
      cases x 0 <;> simp <;> omega
    have right : number (b+1) x % 2^b = number b (dropBit x) := by
      rw [number]
      cases x 0 <;> simp [Nat.add_mod_left,Nat.mod_eq_of_lt h]
    rw [word,left,right,ih]
    funext i
    cases i using Fin.cases <;> simp [dropBit]

theorem numbered (m : Nat) (hm : m < 2^n) : number n (word n m) = m := by
  induction n generalizing m with
  | zero => rw [number]; omega
  | succ b ih =>
    have hp : 0 < 2^b := Nat.pow_pos (by decide)
    have drop : dropBit (word (b+1) m) = word b (m % 2^b) := by
      funext i
      rw [word]
      simp [dropBit]
    have first : word (b+1) m 0 = decide (2^b ≤ m) := by rw [word]; simp
    rw [number,drop,first]
    rw [ih _ (Nat.mod_lt m hp)]
    rw [Nat.pow_succ] at hm
    by_cases h : m < 2^b
    · rw [Nat.mod_eq_of_lt h]
      simp [Nat.not_le.mpr h]
    · have e : m % 2^b = m - 2^b := by
        rw [Nat.mod_eq_sub_mod (show 2^b ≤ m by omega),Nat.mod_eq_of_lt (by omega)]
      rw [e]
      split <;> simp_all <;> omega

theorem unique {x y : Profile n} (h : number n x = number n y) : x = y := by
  rw [← restore x,← restore y,h]

def sign (x : Bool) : Int := if x then 1 else -1

def start : (cs : List Int) → Profile cs.length → Int
  | [],_ => 0
  | c::cs,x => -(c*sign (x 0)) + start cs (dropBit x)

def gains : (cs : List Int) → Profile cs.length → Profile cs.length → Int
  | [],_,_ => 0
  | c::cs,x,y => (if y 0 then 2*c*sign (x 0) else 0) + gains cs (dropBit x) (dropBit y)

def score (cs : List Int) (x y : Profile cs.length) := start cs x + gains cs x y

theorem score_xor (cs : List Int) (x y : Profile cs.length) :
    score cs x y = start cs (mix x y) := by
  unfold score
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [start,gains,start]
    have e : dropBit (mix x y) = mix (dropBit x) (dropBit y) := rfl
    rw [e,← ih]
    have hs : -(c*sign (x 0)) + (if y 0 then 2*c*sign (x 0) else 0) =
        -(c*sign (mix x y 0)) := by
      unfold mix sign
      cases x 0 <;> cases y 0 <;> simp <;> omega
    omega

def Dominates : List Int → Prop
  | [] => True
  | c::cs => cs.sum < c ∧ Dominates cs

theorem bounds {cs : List Int} (h : Dominates cs) (x : Profile cs.length) :
    -cs.sum ≤ start cs x ∧ start cs x ≤ cs.sum := by
  induction cs with
  | nil => simp [start]
  | cons c cs ih =>
    obtain ⟨hc,ht⟩ := h
    have := ih ht (dropBit x)
    rw [start,List.sum_cons]
    unfold sign
    split <;> omega

theorem sorted {cs : List Int} (h : Dominates cs) (x y : Profile cs.length)
    (e : number cs.length x < number cs.length y) : start cs y < start cs x := by
  induction cs with
  | nil => simp [number] at e
  | cons c cs ih =>
    obtain ⟨hc,ht⟩ := h
    have := bounds ht (dropBit x)
    have := bounds ht (dropBit y)
    have := below (dropBit x)
    have := below (dropBit y)
    rw [start,start]
    change number (cs.length+1) x < number (cs.length+1) y at e
    rw [number,number] at e
    have hi := ih ht (dropBit x) (dropBit y)
    unfold sign
    cases hx : x 0 <;> cases hy : y 0 <;> simp [hx,hy] at e ⊢ <;> omega


/-- Positions and IDs in the formal development are zero based. -/
def rank (x y : Profile n) := number n (mix x y)
def occupant (y : Profile n) (p : Nat) := mix (word n p) y
def infer (x : Profile n) (p : Nat) := mix x (word n p)

theorem earlier {cs : List Int} (hc : Dominates cs) (x z y : Profile cs.length) :
    score cs z y < score cs x y ↔ rank x y < rank z y := by
  rw [score_xor,score_xor]
  constructor
  · intro h
    unfold rank
    rcases Nat.lt_trichotomy (number cs.length (mix x y)) (number cs.length (mix z y)) with e|e|e
    · exact e
    · rw [unique e] at h
      omega
    · have := sorted hc _ _ e
      omega
  · exact sorted hc _ _

theorem at_position (y : Profile n) (p : Nat) (hp : p < 2^n) :
    rank (occupant y p) y = p := by rw [rank,occupant,cancel,numbered _ hp]

theorem assigned (x y : Profile n) : occupant y (rank x y) = x := by
  rw [occupant,rank,restore,cancel]

theorem published (cs : List Int) (y : Profile cs.length) (p : Nat) :
    score cs (occupant y p) y = start cs (word cs.length p) := by
  rw [score_xor,occupant,cancel]

theorem every_rank (x : Profile n) (p : Nat) (hp : p < 2^n) :
    rank x (infer x p) = p := by rw [rank,infer,recover,numbered _ hp]

theorem switch_recovery {x y : Profile n} {p : Nat} (h : rank x y = p) : y = infer x p := by
  rw [← h,infer,rank,restore,recover]

theorem whole_byline {x y : Profile n} {p : Nat} (h : rank x y = p) (q : Nat) :
    occupant y q = mix (word n q) (mix x (word n p)) := by rw [switch_recovery h]; rfl

theorem any_name {cs : List Int} (hc : Dominates cs) (x : Profile cs.length)
    (p : Nat) (hp : p < 2^cs.length) :
    (∀ u v y, score cs v y < score cs u y ↔ rank u y < rank v y) ∧
    (∃ y, rank x y = p ∧ ∀ z, rank x z = p → z = y) ∧
    (∀ y q, score cs (occupant y q) y = start cs (word cs.length q)) :=
  ⟨earlier hc,⟨_,every_rank x p hp,fun _ h => switch_recovery h⟩,published cs⟩

/-- The fourth row of the manuscript's example, with one-based labels. -/
theorem seven_thirteen (y : Profile 10) (h : rank (word 10 14) y + 1 = 713) :
    number 10 y = 710 ∧ number 10 (occupant y 0) + 1 = 711 ∧
    number 10 (occupant y 1) + 1 = 712 ∧ number 10 (occupant y 1023) + 1 = 314 := by
  rw [switch_recovery (show rank (word 10 14) y = 712 by omega)]
  decide +kernel

/-- A membership contribution multiplied by the population size.
Both a group and its complement use the same weight. -/
def term (k r c : Int) (member : Bool) := c*((if member then k else 0)-r)

def flag (x : Bool) : Int := if x then 1 else 0

theorem first_pair (a c : Int) (letter bit : Bool) :
    term (4*a) a c (letter && bit) + term (4*a) a c (!letter && bit)
      = 2*a*c*sign bit := by
  cases letter <;> cases bit <;> simp [term,sign] <;> grind

/-- A name in cell A may also be included as an extra in the B pair,
and conversely. The extra flag cancels for every name individually. -/
def cell (letter extra bit : Bool) := (letter && bit) || (!letter && extra)

theorem quartet (k r c : Int) (letter extra bit : Bool) :
    term k r c (cell letter extra bit) +
    term k r c (cell (!letter) extra bit) +
    term k (k-r) c (!(cell letter extra (!bit))) +
    term k (k-r) c (!(cell (!letter) extra (!bit))) =
    k*c*sign bit := by
  cases letter <;> cases extra <;> cases bit <;> simp [term,sign,cell] <;> grind

def rulingCount : Nat → Nat
  | 0 => 0
  | b+1 => 2+4*b

theorem matches_lower (b : Nat) : rulingCount b = 4*b-2 := by
  cases b <;> simp only [rulingCount] <;> omega

def Rapid : List Int → Prop
  | [] => True
  | [c] => 0 < c
  | c::d::ds => 2*d ≤ c ∧ Rapid (d::ds)

theorem dominates {cs : List Int} (h : Rapid cs) : Dominates cs := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    cases cs with
    | nil =>
      change 0 < c at h
      exact ⟨by simpa using h,trivial⟩
    | cons d ds =>
      obtain ⟨hh,ht⟩ := h
      have e := ih ht
      have ed := e.1
      exact ⟨by rw [List.sum_cons]; omega,e⟩

/-- One person's cell and extra-membership data, with group sizes. -/
structure Detail where
  r : Int
  letter : Bool
  extra : Bool

def four (k c : Int) (u : Detail) (b : Bool) :=
  term k u.r c (cell u.letter u.extra b) +
  term k u.r c (cell (!u.letter) u.extra b) +
  term k (k-u.r) c (!(cell u.letter u.extra (!b))) +
  term k (k-u.r) c (!(cell (!u.letter) u.extra (!b)))

def quads (k : Int) : (cs : List Int) → (Fin cs.length → Detail) →
    Profile cs.length → Profile cs.length → Int
  | [],_,_,_ => 0
  | c::cs,u,x,y => (if y 0 then 2*four k c (u 0) (x 0) else 0) +
    quads k cs (fun i => u i.succ) (dropBit x) (dropBit y)

theorem quad_sum (k : Int) (cs : List Int) (u : Fin cs.length → Detail)
    (x y : Profile cs.length) : quads k cs u x y = k*gains cs x y := by
  induction cs with
  | nil => simp [quads,gains]
  | cons c cs ih =>
    rw [quads,gains,ih,four,quartet]
    split <;> grind

def file (a c : Int) (cs : List Int) (u : Fin cs.length → Detail) (letter : Bool)
    (x y : Profile (c::cs).length) :=
  4*a*start (c::cs) x +
    (if y 0 then 2*(term (4*a) a (2*c) (letter && x 0) +
      term (4*a) a (2*c) (!letter && x 0)) else 0) +
    quads (4*a) cs u (dropBit x) (dropBit y)

theorem filing_system (a c : Int) (cs : List Int) (u : Fin cs.length → Detail)
    (letter : Bool) (x y : Profile (c::cs).length) :
    file a c cs u letter x y = 4*a*start (c::cs) (mix x y) := by
  rw [file,first_pair,quad_sum,← score_xor,score,gains]
  split <;> grind

end Referee.Byline
