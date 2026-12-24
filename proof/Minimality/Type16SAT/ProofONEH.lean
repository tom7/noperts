-- Generated; do not edit by hand.
module

public import Minimality.Type16SAT.LratONEH
public import Minimality.Type16SAT.DataONEH
public import Minimality.SAT.Mask
public import Minimality.SATRow

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Minimality.SAT.Checker
open Minimality.SignSAT
attribute [local instance] Minimality.H16.SAT.shape Minimality.H16.SAT.ruleData Minimality.H16.SAT.tieData
namespace Minimality.H29.SAT.Lrat
/-- The clauses of core ONEH: the literal codes of its rows. -/
noncomputable def ONEHCnf : List Cl := Minimality.H16K.SAT.rowsONEH.flatMap fun ch => ch.map fun n => (Minimality.SATRow.decRow n).2.2
noncomputable def ONEHC0 : List Step :=
  ONEHS0 ++ ONEHS1 ++ ONEHS2 ++ ONEHS3 ++ ONEHS4
private theorem ONEHok0 : chkM 15 ONEHCnf ([]) ONEHC0 = true := by decide +kernel
private theorem ONEHfinal : OKsM 15 ONEHCnf [] [ONEHC0] :=
  ⟨ONEHok0, trivial⟩
private theorem ONEHempty : [ONEHC0].flatten.any (fun s => s.2.1.isEmpty) = true := by decide +kernel
theorem ONEHunsat : ∀ ρ : Nat → Bool, ¬ ∀ c ∈ ONEHCnf, SatCl ρ c := chunksM_sound 15 ONEHCnf _ ONEHfinal ONEHempty
end Minimality.H29.SAT.Lrat
