module

public import Minimality.Type21SAT.DataA
public import Minimality.Type21SAT.Shape
public import Minimality.SATRow

@[expose] public section

/-!
# L3, part 15: core A, the decoded rows and their check
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Minimality.SignSAT
attribute [local instance] Minimality.H21.SAT.shape
namespace Minimality.H21.SAT
open Minimality.H29.SAT

export SATRow (decRow lget)

/-- The name chunks of core A (200 names each). -/
def chunksA : List (List V) :=
  [namesA0, namesA1, namesA2, namesA3, namesA4, namesA5, namesA6, namesA7, namesA8, namesA9, namesA10,
   namesA11, namesA12, namesA13, namesA14, namesA15, namesA16, namesA17]

/-- The name of variable number `i` of core A (`i = 0` is the constant true). -/
def nmA (i : Nat) : Lit :=
  match i with
  | 0 => ltrue
  | j + 1 => (true, lget (lget chunksA (j / 200) []) (j % 200) V.tru)

/-- The literal of a code. -/
def litOfA (c : Nat) : Lit := if c % 2 == 0 then nmA (c / 2) else (nmA (c / 2)).neg

/-- A row passes the check, or is a rule (17), witness (19) or case clause (30) row. -/
def rowD (n : Nat) : Bool :=
  let r := decRow n
  r.1 == 17 || r.1 == 19 || r.1 == 30 || rowOK3 r.1 r.2.1 (r.2.2.map litOfA)

end Minimality.H21.SAT
