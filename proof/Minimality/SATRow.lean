module

public import Mathlib.Util.CompileInductive

@[expose] public section

/-!
# SAT certificates: the packed rows

A certificate row is one natural number, with 16 bit digits, low digit first: family + 1, the number `k` of parameters up
to the last non-zero one, those `k` parameters, then the literal codes `2 idx + (1 if negative)`.

No theorem about `decRow` or `lget` is needed: whatever clause comes out is checked by the caller.  The definitions use shifts, masks
and the recursor directly because the kernel evaluates them (four times cheaper than division and `brecOn`).
-/

namespace Minimality.SATRow

/-- The `i`-th digit. -/
def dig (n i : Nat) : Nat := Nat.land (Nat.shiftRight n (Nat.mul 16 i)) 65535

/-- All digits, at most `f`. -/
def digs (f : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih n => bif Nat.beq n 0 then [] else (Nat.land n 65535) :: ih (Nat.shiftRight n 16)) f

/-- Parameter `i` of a row with `k` parameters, zero from `k` on. -/
def param (n k i : Nat) : Nat := bif Nat.blt i k then dig n (Nat.add 2 i) else 0

/-- A packed row: the family, eight parameters, the literal codes (at most 128). -/
def decRow (n : Nat) : Nat × List Nat × List Nat :=
  let k := dig n 1
  (Nat.sub (dig n 0) 1,
    [param n k 0, param n k 1, param n k 2, param n k 3, param n k 4, param n k 5, param n k 6, param n k 7],
    digs 128 (Nat.shiftRight n (Nat.mul 16 (Nat.add 2 k))))

/-! ### List lookup

`lget l n d` is `l.getD n d`.  It walks the list eight at a time, with the recursors directly. -/

/-- Drop eight elements. -/
def drop8 {α : Type} : List α → List α
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: r => r
  | _ => []

/-- `drop8`, `q` times. -/
def skip8 {α : Type} (q : Nat) : List α → List α :=
  Nat.rec (motive := fun _ => List α → List α) (fun l => l) (fun _ ih l => ih (drop8 l)) q

/-- Lookup, one element at a time. -/
def lget1 {α : Type} (l : List α) : Nat → α → α :=
  List.rec (motive := fun _ => Nat → α → α) (fun _ d => d)
    (fun a _ ih n d => bif Nat.beq n 0 then a else ih (Nat.sub n 1) d) l

/-- List lookup. -/
def lget {α : Type} (l : List α) (n : Nat) (d : α) : α :=
  lget1 (skip8 (Nat.div n 8) l) (Nat.mod n 8) d

end Minimality.SATRow
