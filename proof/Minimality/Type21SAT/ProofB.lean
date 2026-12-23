module

public import Minimality.Type21SAT.LratB
public import Minimality.SAT.Mask

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Minimality.H21.SAT.Lrat
open Minimality.SAT.Checker
noncomputable def BC0 : List Step := BS0 ++ BS1 ++ BS2
noncomputable def BC1 : List Step := BS3 ++ BS4 ++ BS5
noncomputable def BC2 : List Step := BS6 ++ BS7 ++ BS8
noncomputable def BC3 : List Step := BS9 ++ BS10 ++ BS11
theorem Bok0 : chkM 15 BCnf ([]) BC0 = true := by decide +kernel
theorem Bok1 : chkM 15 BCnf (BC0) BC1 = true := by decide +kernel
theorem Bok2 : chkM 15 BCnf (BC0 ++ BC1) BC2 = true := by decide +kernel
theorem Bok3 : chkM 15 BCnf (BC0 ++ BC1 ++ BC2) BC3 = true := by decide +kernel
theorem Bfinal : OKsM 15 BCnf [] [BC0,BC1,BC2,BC3] :=
  ⟨Bok0, ⟨Bok1, ⟨Bok2, ⟨Bok3, trivial⟩⟩⟩⟩
theorem Bempty : [BC0,BC1,BC2,BC3].flatten.any (fun s => s.2.1.isEmpty) = true := by decide +kernel
theorem Bunsat : ∀ ρ : Nat → Bool, ¬ ∀ c ∈ BCnf, SatCl ρ c := chunksM_sound 15 BCnf _ Bfinal Bempty
end Minimality.H21.SAT.Lrat
