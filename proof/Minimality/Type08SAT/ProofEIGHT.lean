-- Generated; do not edit by hand.
module

public import Minimality.Type08SAT.LratEIGHT
public import Minimality.Type08SAT.DataEIGHT
public import Minimality.SAT.Mask
public import Minimality.SATRow

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Minimality.SAT.Checker
open Minimality.SignSAT
attribute [local instance] Minimality.H08.SAT.shape Minimality.H08.SAT.ruleData Minimality.H08.SAT.tieData
namespace Minimality.H08.SAT.Lrat
/-- The clauses of core EIGHT: the literal codes of its rows. -/
noncomputable def EIGHTCnf : List Cl := Minimality.H08K.SAT.rowsEIGHT.flatMap fun ch => ch.map fun n => (Minimality.SATRow.decRow n).2.2
noncomputable def EIGHTC0 : List Step :=
  EIGHTS0 ++ EIGHTS1 ++ EIGHTS2 ++ EIGHTS3 ++ EIGHTS4 ++ EIGHTS5 ++ EIGHTS6 ++ EIGHTS7 ++ EIGHTS8 ++ EIGHTS9 ++
  EIGHTS10 ++ EIGHTS11 ++ EIGHTS12
private theorem EIGHTok0 : chkM 15 EIGHTCnf ([]) EIGHTC0 = true := by decide +kernel
private theorem EIGHTfinal : OKsM 15 EIGHTCnf [] [EIGHTC0] :=
  ⟨EIGHTok0, trivial⟩
private theorem EIGHTempty : [EIGHTC0].flatten.any (fun s => s.2.1.isEmpty) = true := by decide +kernel
theorem EIGHTunsat : ∀ ρ : Nat → Bool, ¬ ∀ c ∈ EIGHTCnf, SatCl ρ c := chunksM_sound 15 EIGHTCnf _ EIGHTfinal EIGHTempty
end Minimality.H08.SAT.Lrat
