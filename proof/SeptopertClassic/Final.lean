module

public import SeptopertClassic.Cert
public import SeptopertClassic.LocalCert
public import Compact.Main
public import Compact.Similar
public import Compact.SpecialViews

@[expose] public section

/-!
# Septopert Classic is a nopert

The proof uses the kernel only (`decide +kernel`, no `native_decide`). Everything it needs is in this directory, in `Compact`, Mathlib, and
the files with the statements (`Nopert.lean`, `MainTheorem.lean`).
-/

namespace SeptopertClassic

open Compact

/-- In the regions, the identity is the only fit. -/
theorem regionOK : ∀ R ∈ regions, RegionOK solid.vert R := List.forall_iff_forall_mem.mp ⟨testsM.regionOK, testsE.regionOK, testsG.regionOK, testsW0.regionOK, testsW1.regionOK⟩

theorem covered : ∀ c < 4, Covered solid.vert .s3 regions c root := covered_of_checks check_0 check_1 check_2 check_3

/-- **Septopert Classic does not have Rupert's property.** -/
theorem isNopert_septopertClassic : IsNopert septopertClassic := by
  refine isNopert_of_smul_image septopertClassic (s := 2 ^ 20) (by norm_num) ?_
  rw [image_vertices]
  exact isNopert_of_covered _ (by decide) regionOK covered

end SeptopertClassic

end

/--
info: 'SeptopertClassic.isNopert_septopertClassic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SeptopertClassic.isNopert_septopertClassic
