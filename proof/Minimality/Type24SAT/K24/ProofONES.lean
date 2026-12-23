module

public import Minimality.Type24SAT.K24.LratONES
public import Minimality.SAT.Mask

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Minimality.SAT.Checker
namespace Minimality.H24.SAT.Lrat
noncomputable def ONESC0 : List Step := ONESS0 ++ ONESS1 ++ ONESS2 ++ ONESS3
noncomputable def ONESC1 : List Step := ONESS4 ++ ONESS5 ++ ONESS6 ++ ONESS7
theorem ONESok0 : chkM 15 ONESCnf ([]) ONESC0 = true := by decide +kernel
theorem ONESok1 : chkM 15 ONESCnf (ONESC0) ONESC1 = true := by decide +kernel
theorem ONESfinal : OKsM 15 ONESCnf [] [ONESC0,ONESC1] :=
  ⟨ONESok0, ⟨ONESok1, trivial⟩⟩
theorem ONESempty : [ONESC0,ONESC1].flatten.any (fun s => s.2.1.isEmpty) = true := by decide +kernel
theorem ONESunsat : ∀ ρ : Nat → Bool, ¬ ∀ c ∈ ONESCnf, SatCl ρ c := chunksM_sound 15 ONESCnf _ ONESfinal ONESempty
end Minimality.H24.SAT.Lrat
