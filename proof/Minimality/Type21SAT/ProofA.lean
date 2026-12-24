-- Generated; do not edit by hand.
module

public import Minimality.Type21SAT.LratA
public import Minimality.Type21SAT.DataA
public import Minimality.SAT.Mask
public import Minimality.SATRow

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Minimality.SignSAT
attribute [local instance] Minimality.H21.SAT.shape
namespace Minimality.H21.SAT.Lrat
open Minimality.SAT.Checker
/-- The clauses of core A: the literal codes of its rows. -/
noncomputable def ACnf : List Cl := rowsA.flatMap fun ch => ch.map fun n => (Minimality.SATRow.decRow n).2.2
noncomputable def AC0 : List Step :=
  AS0 ++ AS1 ++ AS2 ++ AS3 ++ AS4 ++ AS5 ++ AS6 ++ AS7 ++ AS8 ++ AS9
noncomputable def AC1 : List Step :=
  AS10 ++ AS11 ++ AS12 ++ AS13 ++ AS14 ++ AS15 ++ AS16 ++ AS17 ++ AS18 ++ AS19
noncomputable def AC2 : List Step :=
  AS20 ++ AS21 ++ AS22 ++ AS23 ++ AS24 ++ AS25 ++ AS26 ++ AS27 ++ AS28 ++ AS29
private theorem Aok0 : chkM 15 ACnf ([]) AC0 = true := by decide +kernel
private theorem Aok1 : chkM 15 ACnf (AC0) AC1 = true := by decide +kernel
private theorem Aok2 : chkM 15 ACnf (AC0 ++ AC1) AC2 = true := by decide +kernel
private theorem Afinal : OKsM 15 ACnf [] [AC0, AC1, AC2] :=
  ⟨Aok0, Aok1, Aok2, trivial⟩
private theorem Aempty : [AC0, AC1, AC2].flatten.any (fun s => s.2.1.isEmpty) = true := by decide +kernel
theorem Aunsat : ∀ ρ : Nat → Bool, ¬ ∀ c ∈ ACnf, SatCl ρ c := chunksM_sound 15 ACnf _ Afinal Aempty
end Minimality.H21.SAT.Lrat
