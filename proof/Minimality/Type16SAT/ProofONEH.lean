module

public import Minimality.Type16SAT.LratONEH
public import Minimality.SAT.Mask

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Minimality.SAT.Checker
namespace Minimality.H29.SAT.Lrat
noncomputable def ONEHC0 : List Step := ONEHS0 ++ ONEHS1 ++ ONEHS2 ++ ONEHS3
noncomputable def ONEHC1 : List Step := ONEHS4 ++ ONEHS5 ++ ONEHS6 ++ ONEHS7
noncomputable def ONEHC2 : List Step := ONEHS8 ++ ONEHS9
theorem ONEHok0 : chkM 15 ONEHCnf ([]) ONEHC0 = true := by decide +kernel
theorem ONEHok1 : chkM 15 ONEHCnf (ONEHC0) ONEHC1 = true := by decide +kernel
theorem ONEHok2 : chkM 15 ONEHCnf (ONEHC0 ++ ONEHC1) ONEHC2 = true := by decide +kernel
theorem ONEHfinal : OKsM 15 ONEHCnf [] [ONEHC0,ONEHC1,ONEHC2] :=
  ⟨ONEHok0, ⟨ONEHok1, ⟨ONEHok2, trivial⟩⟩⟩
theorem ONEHempty : [ONEHC0,ONEHC1,ONEHC2].flatten.any (fun s => s.2.1.isEmpty) = true := by decide +kernel
theorem ONEHunsat : ∀ ρ : Nat → Bool, ¬ ∀ c ∈ ONEHCnf, SatCl ρ c := chunksM_sound 15 ONEHCnf _ ONEHfinal ONEHempty
end Minimality.H29.SAT.Lrat
