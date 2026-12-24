-- Generated; do not edit by hand.
module

public import Minimality.Type24SAT.K24.LratALL
public import Minimality.Type24SAT.K24.DataALL
public import Minimality.SAT.Mask
public import Minimality.SATRow

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Minimality.SAT.Checker
namespace Minimality.H24.SAT.Lrat
/-- The clauses of core ALL: the literal codes of its rows. -/
noncomputable def ALLCnf : List Cl := Minimality.H24T.SAT.rowsALL.flatMap fun ch => ch.map fun n => (Minimality.SATRow.decRow n).2.2
noncomputable def ALLC0 : List Step :=
  ALLS0 ++ ALLS1 ++ ALLS2 ++ ALLS3 ++ ALLS4
theorem ALLok0 : chkM 15 ALLCnf ([]) ALLC0 = true := by decide +kernel
theorem ALLfinal : OKsM 15 ALLCnf [] [ALLC0] :=
  ⟨ALLok0, trivial⟩
theorem ALLempty : [ALLC0].flatten.any (fun s => s.2.1.isEmpty) = true := by decide +kernel
theorem ALLunsat : ∀ ρ : Nat → Bool, ¬ ∀ c ∈ ALLCnf, SatCl ρ c := chunksM_sound 15 ALLCnf _ ALLfinal ALLempty
end Minimality.H24.SAT.Lrat
