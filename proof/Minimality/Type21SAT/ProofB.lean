-- Generated; do not edit by hand.
module

public import Minimality.Type21SAT.LratB
public import Minimality.Type21SAT.DataB
public import Minimality.SAT.Mask
public import Minimality.SATRow

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Minimality.SignSAT
attribute [local instance] Minimality.H21.SAT.shape
namespace Minimality.H21.SAT.Lrat
open Minimality.SAT.Checker
/-- The clauses of core B: the literal codes of its rows. -/
noncomputable def BCnf : List Cl := rowsB.flatMap fun ch => ch.map fun n => (Minimality.SATRow.decRow n).2.2
noncomputable def BC0 : List Step :=
  BS0 ++ BS1 ++ BS2 ++ BS3
private theorem Bok0 : chkM 15 BCnf ([]) BC0 = true := by decide +kernel
private theorem Bfinal : OKsM 15 BCnf [] [BC0] :=
  ⟨Bok0, trivial⟩
private theorem Bempty : [BC0].flatten.any (fun s => s.2.1.isEmpty) = true := by decide +kernel
theorem Bunsat : ∀ ρ : Nat → Bool, ¬ ∀ c ∈ BCnf, SatCl ρ c := chunksM_sound 15 BCnf _ Bfinal Bempty
end Minimality.H21.SAT.Lrat
