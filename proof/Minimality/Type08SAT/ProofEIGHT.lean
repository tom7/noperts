module

public import Minimality.Type08SAT.LratEIGHT
public import Minimality.SAT.Mask

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Minimality.SAT.Checker
namespace Minimality.H08.SAT.Lrat
noncomputable def EIGHTC0 : List Step := EIGHTS0 ++ EIGHTS1 ++ EIGHTS2 ++ EIGHTS3
noncomputable def EIGHTC1 : List Step := EIGHTS4 ++ EIGHTS5 ++ EIGHTS6 ++ EIGHTS7
noncomputable def EIGHTC2 : List Step := EIGHTS8 ++ EIGHTS9 ++ EIGHTS10 ++ EIGHTS11
noncomputable def EIGHTC3 : List Step := EIGHTS12 ++ EIGHTS13 ++ EIGHTS14 ++ EIGHTS15
theorem EIGHTok0 : chkM 15 EIGHTCnf ([]) EIGHTC0 = true := by decide +kernel
theorem EIGHTok1 : chkM 15 EIGHTCnf (EIGHTC0) EIGHTC1 = true := by decide +kernel
theorem EIGHTok2 : chkM 15 EIGHTCnf (EIGHTC0 ++ EIGHTC1) EIGHTC2 = true := by decide +kernel
theorem EIGHTok3 : chkM 15 EIGHTCnf (EIGHTC0 ++ EIGHTC1 ++ EIGHTC2) EIGHTC3 = true := by decide +kernel
theorem EIGHTfinal : OKsM 15 EIGHTCnf [] [EIGHTC0,EIGHTC1,EIGHTC2,EIGHTC3] :=
  ⟨EIGHTok0, ⟨EIGHTok1, ⟨EIGHTok2, ⟨EIGHTok3, trivial⟩⟩⟩⟩
theorem EIGHTempty : [EIGHTC0,EIGHTC1,EIGHTC2,EIGHTC3].flatten.any (fun s => s.2.1.isEmpty) = true := by decide +kernel
theorem EIGHTunsat : ∀ ρ : Nat → Bool, ¬ ∀ c ∈ EIGHTCnf, SatCl ρ c := chunksM_sound 15 EIGHTCnf _ EIGHTfinal EIGHTempty
end Minimality.H08.SAT.Lrat
