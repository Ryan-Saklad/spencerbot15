import Referral.Panels

/-!
A dual certificate for a designated face of the Boolean cube.
Every comparison is on finite rational sums. We construct a radial flow by its
divergence equations instead of using a distribution on random permutations.
-/
namespace Referral.Flow
open Cube Panels

variable {n : Nat}

def wt : {n : Nat} → File n → Nat
  | _,.empty => 0
  | _,.bit false x => wt x
  | _,.bit true x => wt x + 1

theorem level (x : File n) : wt x ≤ n := by
  induction x with
  | empty => simp [wt]
  | bit b _ _ => cases b <;> simp only [wt] <;> omega

theorem zero (x : File n) : wt x = 0 ↔ x = emptyFile n := by
  induction x with
  | empty => simp [wt,emptyFile]
  | bit b x ih => cases b <;> simp [wt,emptyFile,ih]

def sign : Nat → Rat
  | 0 => 1
  | n+1 => -sign n

theorem alt (j : Nat) : sign j = 1 ∨ sign j = -1 := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j h => rw [sign]; grind

theorem sign_odd (x : File n) : sign (wt x) = if odd x then -1 else 1 := by
  induction x with
  | empty => rfl
  | bit b x ih =>
    cases b <;> cases h : odd x <;> simp [wt,odd,sign,ih,h] <;> grind

def balance (f : File n → Rat) : Rat := total fun x => sign (wt x)*f x

theorem signed (f : File n → Rat) : balance (twist f) = total f := by
  unfold balance
  congr 1
  funext x
  rw [sign_odd,twist]
  split <;> grind

theorem split_balance (f : File (n+1) → Rat) :
    balance f = balance (sub false f)-balance (sub true f) := by
  have ne : ∀ g : File n → Rat, total (fun x => -g x) = -total g := by
    intro g
    have h := total_scale g (-1)
    have he : (fun x => -1*g x) = (fun x => -g x) := by funext; grind
    rw [he] at h
    grind
  unfold balance
  rw [total]
  have h : sub true (fun x => sign (wt x)*f x) =
       (fun x => -(sign (wt x)*sub true f x)) := by
    funext x
    simp only [sub,wt,sign,Rat.neg_mul]
  rw [h,ne]
  change balance (sub false f) + -balance (sub true f) = balance _ - balance _
  grind

/-- An edge whose upper endpoint has weight j uses coefficient w j.
The offset a allows folding the two subcubes separately. -/
def div (w : Nat → Rat) (a : Nat) (x : File n) :=
  ((n:Rat)-wt x)*w (a+wt x+1) - wt x*w (a+wt x)

def flow (w : Nat → Rat) (a : Nat) (f : File n → Rat) :=
  total fun x => div w a x * f x

theorem slice (w : Nat → Rat) (a : Nat) (f : File (n+1) → Rat) :
    flow w a f = flow w a (sub false f) + flow w (a+1) (sub true f) +
    total (fun z => w (a+wt z+1) * (sub false f z-sub true f z)) := by
  unfold flow
  rw [← total_plus,← total_plus,split_total]
  congr 1
  funext z
  simp only [sub,div,wt]
  have he : a+1+wt z=a+(wt z+1) := by omega
  rw [he, Nat.add_assoc a (wt z) 1]
  grind

theorem no_net (w : Nat → Rat) (a : Nat) :
    flow (n:=n) w a (fun _ => 1) = 0 := by
  induction n generalizing a with
  | zero => unfold flow div; rw [total,wt]; grind
  | succ n ih =>
    have eq : (fun z : File n => w (a+wt z+1)*((1:Rat)-1)) = fun _ => 0 := by
      funext; grind
    rw [slice]
    change flow w a (n:=n) (fun _ => 1) + flow w (a+1) (n:=n) (fun _ => 1) +
      total (fun z : File n => w (a+wt z+1)*(1-1)) = 0
    rw [ih,ih,eq,total_const]
    grind

private theorem product (x y a A : Rat)
    (hi : a ≤ A) (lo : -A ≤ a) :
    a*(x-y) ≤ A*Gate.mag x y := by
  unfold Gate.mag
  split
  · have := Rat.mul_le_mul_of_nonneg_right lo (show 0 ≤ y-x by grind)
    grind
  · have := Rat.mul_le_mul_of_nonneg_right hi (show 0 ≤ x-y by grind)
    grind

theorem bounded (w : Nat → Rat) (a : Nat) (f : File n → Rat) (A : Rat)
    (hw : ∀ j, a < j → j ≤ a+n → -A ≤ w j ∧ w j ≤ A) :
    flow w a f ≤ A*energy f := by
  induction n generalizing a with
  | zero =>
    unfold flow div
    rw [total,wt,energy]
    grind
  | succ n ih =>
    have l := ih a (sub false f) (fun j h h' => hw j h (by omega))
    have r := ih (a+1) (sub true f) (fun j h h' => hw j (by omega) (by omega))
    have edge_bound : ∀ z : File n, w (a+wt z+1)*(sub false f z-sub true f z) ≤
        A * edge (sub false f) (sub true f) z := by
      intro z
      have := level z
      have hh := hw (a+wt z+1) (by omega) (by omega)
      exact product _ _ _ _ hh.2 hh.1
    have hv := Cube.compare edge_bound
    rw [total_scale] at hv
    rw [slice,energy]
    grind

theorem tilt (w : Nat → Rat) (s : Rat) (f : File n → Rat) :
    flow (fun j => w j + sign j*s) 0 f =
      flow w 0 f - (n:Rat)*s*balance f := by
  have he : ∀ x : File n, div (fun j => w j+sign j*s) 0 x * f x =
    div w 0 x * f x + -((n:Rat)*s)*(sign (wt x)*f x) := by
    intro x
    simp only [div,Nat.zero_add,sign]
    grind
  unfold flow balance
  rw [funext he,total_plus,total_scale]
  grind

/-- The alternating sum of a face is charged once to each direction. -/
theorem pay (s A : Rat) (f : File n → Rat) (hs : 0 ≤ s) (ha : s ≤ A) :
    - (A*energy f) ≤ (n:Rat)*s*balance f ∧
    (n:Rat)*s*balance f ≤ A*energy f := by
  have z : flow (fun _ => 0) 0 f = 0 := by
    unfold flow
    have e : (fun x => div (fun _ => 0) 0 x * f x) = (fun _ => 0) := by
      funext x
      unfold div
      grind
    rw [e,total_const]
    grind
  have l := bounded (fun j => 0 + sign j*s) 0 f A (by
    intro j _ _
    rcases alt j with h | h <;> rw [h] <;> grind)
  have r := bounded (fun j => 0 + sign j*(-s)) 0 f A (by
    intro j _ _
    rcases alt j with h | h <;> rw [h] <;> grind)
  rw [tilt,z] at l r
  grind

/-- In reverse order the edge charges are increasing. Set j = n-r. -/
def share (n : Nat) : Nat → Rat
  | 0 => 1/(n:Rat)
  | r+1 => (1+((r:Rat)+1)*share n r)/((n:Rat)-((r:Rat)+1))

theorem price (r : Nat) (hr : r < n) :
    ((n:Rat)-r)*share n r = 1+(r:Rat)*share n (r-1) := by
  have h : (r:Rat) < n := Rat.natCast_lt_natCast.mpr hr
  cases r with
  | zero =>
    have hn : (n:Rat) ≠ 0 := by grind
    rw [share]
    have t := Rat.div_mul_cancel (a:=1) hn
    grind
  | succ r =>
    have hn : (n:Rat)-((r:Rat)+1) ≠ 0 := by grind
    have t := Rat.div_mul_cancel (a:=1+((r:Rat)+1)*share n r) hn
    rw [Nat.succ_sub_one,share]
    grind

theorem share_props (r : Nat) (hr : r < n) :
    0 ≤ share n r ∧ share n (r-1) ≤ share n r := by
  induction r with
  | zero =>
    have t := price 0 hr
    have h : 0 < (n:Rat) := Rat.natCast_pos.mpr hr
    have h' : 0 ≤ share n 0 := Rat.le_of_mul_le_mul_left (by grind) h
    exact ⟨h',Rat.le_refl⟩
  | succ r ih =>
    obtain ⟨hn,step⟩ := ih (by omega)
    have t := price (r+1) hr
    have prev := price r (n:=n) (by omega)
    have h : ((r+1:Nat):Rat) < n := Rat.natCast_lt_natCast.mpr hr
    have mul := Rat.mul_le_mul_of_nonneg_left step (Rat.natCast_nonneg (a:=r))
    have he : share n r ≤ share n (r+1) :=
      Rat.le_of_mul_le_mul_left (c:=(n:Rat)-((r:Rat)+1)) (by grind) (by grind)
    rw [Nat.succ_sub_one]
    exact ⟨Rat.le_trans hn he,he⟩

theorem rising (a b : Nat) (hab : a ≤ b) (hb : b < n) : share n a ≤ share n b := by
  induction b with
  | zero =>
    rw [show a = 0 by omega]
    exact Rat.le_refl
  | succ b ih =>
    by_cases e : a = b+1
    · rw [e]
      exact Rat.le_refl
    · have h := (share_props _ hb).2
      rw [Nat.succ_sub_one] at h
      exact Rat.le_trans (ih (by omega) (by omega)) h

def tariff (n j : Nat) := share n (n-j)

theorem request (j : Nat) (hj : 0 < j) (ht : j ≤ n) :
    ((n:Rat)-j)*tariff n (j+1) - j*tariff n j = -1 := by
  have h := price (n-j) (n:=n) (by omega)
  have e : ((n-j:Nat):Rat)+j = (n:Rat) := by
    have eq : n-j+j=n := by omega
    exact (show ((n-j:Nat):Rat)+j = ((n-j+j:Nat):Rat) by grind).trans
      (congrArg Nat.cast eq)
  unfold tariff
  rw [show n-(j+1)=n-j-1 by omega]
  grind

/-- The sink at every nonempty vertex has unit charge. -/
theorem root (f : File n → Rat) :
    flow (tariff n) 0 f =
    (1+(n:Rat)*tariff n 1) * f (emptyFile n) - total f := by
  let a := (1+(n:Rat)*tariff n 1) * f (emptyFile n)
  have he : ∀ x : File n, div (tariff n) 0 x * f x =
      atPoint (emptyFile n) a x + (-1)*f x := by
    intro x
    simp only [div,Nat.zero_add,atPoint]
    by_cases hx : x = emptyFile n
    · rw [(zero x).mpr hx]
      simp only [hx,↓reduceIte]
      unfold a
      grind
    · rw [ite_eq_right hx]
      have h : 0 < wt x := Nat.pos_of_ne_zero fun u => hx ((zero x).mp u)
      rw [request _ h (level x)]
      grind
  unfold flow
  rw [funext he,total_plus,total_point,total_scale]
  unfold a
  grind

theorem normalization (n : Nat) : 1+(n:Rat)*tariff n 1 = size n := by
  have t := no_net (n:=n) (tariff n) 0
  rw [root,total_const] at t
  grind

def slope (n : Nat) := (tariff n 1 + tariff n 2)/2
def bias (n : Nat) := (tariff n 1 - tariff n 2)/2

theorem ratio (hn : 2 ≤ n) : 2*((n:Rat)-1)*slope n = size n - 2 := by
  have f := request 1 (n:=n) (by omega) (by omega)
  have t := normalization n
  unfold slope
  grind

theorem sign_bounds (hn : 2 ≤ n) : 0 ≤ bias n ∧ bias n ≤ slope n := by
  have h := (share_props (n-2) (n:=n) (by omega)).1
  have a := rising (n-2) (n-1) (n:=n) (by omega) (by omega)
  unfold bias slope tariff
  grind

theorem initial (f : File n → Rat) (hn : 2 ≤ n) :
    size n*f (emptyFile n) ≤
      total f + slope n * energy f + (n:Rat)*bias n * balance f := by
  have hb := sign_bounds hn
  have w := bounded (fun j => tariff n j+sign j*bias n) 0 f (slope n) (by
    intro j hj ht
    by_cases e : j = 1
    · rw [e,sign,sign]
      unfold slope bias at *
      grind
    · have a : 0 ≤ tariff n j := (share_props (n-j) (n:=n) (by omega)).1
      have b : tariff n j ≤ tariff n 2 := rising _ _ (by omega) (by omega)
      rcases alt j with h | h <;> rw [h] <;> unfold slope bias at * <;> grind)
  rw [tilt,root,normalization] at w
  grind

end Referral.Flow
