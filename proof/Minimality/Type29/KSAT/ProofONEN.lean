module

public import Minimality.Type29.KSAT.LratONEN
public import Minimality.Type29.KSAT.DataONEN
public import Minimality.SAT.Mask
public import Minimality.SATRow

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Minimality.SAT.Checker
namespace Minimality.H29.SAT.Lrat
/-- The clauses of core ONEN: the literal codes of its rows. -/
noncomputable def ONENCnf : List Cl :=
  Minimality.H29T.SAT.rowsONEN.flatMap fun ch => ch.map fun n => (Minimality.SATRow.decRow n).2.2
noncomputable def ONENC0 : List Step := ONENS0 ++ ONENS1 ++ ONENS2 ++ ONENS3 ++ ONENS4 ++ ONENS5 ++ ONENS6 ++ ONENS7 ++ ONENS8 ++ ONENS9 ++ ONENS10 ++ ONENS11 ++ ONENS12 ++ ONENS13 ++ ONENS14 ++ ONENS15
noncomputable def ONENC1 : List Step := ONENS16 ++ ONENS17 ++ ONENS18 ++ ONENS19 ++ ONENS20 ++ ONENS21 ++ ONENS22 ++ ONENS23 ++ ONENS24 ++ ONENS25 ++ ONENS26 ++ ONENS27 ++ ONENS28 ++ ONENS29 ++ ONENS30 ++ ONENS31
noncomputable def ONENC2 : List Step := ONENS32 ++ ONENS33 ++ ONENS34 ++ ONENS35 ++ ONENS36 ++ ONENS37 ++ ONENS38 ++ ONENS39 ++ ONENS40 ++ ONENS41 ++ ONENS42 ++ ONENS43 ++ ONENS44 ++ ONENS45 ++ ONENS46 ++ ONENS47
private theorem ONENok0 : chkM 15 ONENCnf ([]) ONENC0 = true := by decide +kernel
private theorem ONENok1 : chkM 15 ONENCnf (ONENC0) ONENC1 = true := by decide +kernel
private theorem ONENok2 : chkM 15 ONENCnf (ONENC0 ++ ONENC1) ONENC2 = true := by decide +kernel
private theorem ONENfinal : OKsM 15 ONENCnf [] [ONENC0,ONENC1,ONENC2] :=
  ⟨ONENok0, ⟨ONENok1, ⟨ONENok2, trivial⟩⟩⟩
private theorem ONENempty : [ONENC0,ONENC1,ONENC2].flatten.any (fun s => s.2.1.isEmpty) = true := by decide +kernel
theorem ONENunsat : ∀ ρ : Nat → Bool, ¬ ∀ c ∈ ONENCnf, SatCl ρ c := chunksM_sound 15 ONENCnf _ ONENfinal ONENempty
end Minimality.H29.SAT.Lrat
