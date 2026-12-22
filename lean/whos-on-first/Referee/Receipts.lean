import Std

/-! The feedback identifies the successful list. The identity and
order of the two signatories are hidden. -/
namespace Referee.Receipts

variable {α : Type} [DecidableEq α]

/-- Fix all coins. A policy can choose any list from the previous answers. -/
def transcript (ask : List Bool → List α) (x y : α) : Nat → List Bool
  | 0 => []
  | n+1 =>
    let prev := transcript ask x y n
    let names := ask prev
    ((x ∈ names) && (y ∈ names)) :: prev

theorem exchange (ask : List Bool → List α) (x y : α) (n : Nat) :
    transcript ask x y n = transcript ask y x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [transcript, ih, Bool.and_comm]

theorem cannot_name (ask : List Bool → List α) {x y : α} (different : x ≠ y)
    (read : (Nat → List Bool) → α) :
    read (transcript ask x y) ≠ x ∨ read (transcript ask y x) ≠ y := by
  rw [show transcript ask x y = transcript ask y x from funext (exchange ask x y)]
  grind

/-- Use the digits of the reported triple as a symbol, in increasing order.
Indices of the five planes are 10, 0, 9, 14, 21, starting from zero. -/
def planes : List (List Nat) :=
  [[124, 137, 156, 235, 267, 346, 457],
   [123, 145, 167, 246, 257, 347, 356],
   [124, 136, 157, 237, 256, 345, 467],
   [125, 136, 147, 234, 267, 357, 456],
   [126, 135, 147, 237, 245, 346, 567]]

def contains (name t : Nat) : Bool :=
  name == t / 100 || name == t / 10 % 10 || name == t % 10

def matchesPair (p : Nat × Nat) (t : Nat) : Bool :=
  contains p.1 t && contains p.2 t

def pairs : List (Nat × Nat) :=
  (List.range' 1 7).flatMap fun i =>
    ((List.range' 1 7).filter (i < ·)).map fun j => (i, j)

def record (p : Nat × Nat) : List Nat :=
  planes.map fun lines => (lines.find? (matchesPair p)).getD 0

def decode (received : List Nat) : List (Nat × Nat) :=
  pairs.filter fun p => ((List.zip (record p) received).filter fun q => q.1 == q.2).length ≥ 4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem each_coordinate : pairs.length = 21 ∧
    (pairs.all fun p => planes.all fun lines => (lines.filter (matchesPair p)).length == 1) :=
  by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem five_rounds :
    record (2,5) = [235,257,256,125,245] ∧
    decode [235,257,136,125,245] = [(2,5)] ∧
    decode [235,257,256,125,245] = [(2,5)] := by decide

end Referee.Receipts
