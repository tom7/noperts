module

public import CompactSeptopertClassic.Cert
public import CompactSeptopertClassic.LocalCert
public import Compact.Similar
public import Compact.SpecialViews

@[expose] public section

/-!
# Septopert Classic is a nopert

The proof uses the kernel only (`decide +kernel`, no `native_decide`). Everything it needs is in this directory, in `Compact`, Mathlib, and
the files with the statements (`Nopert.lean`, `MainTheorem.lean`). `Bridge.lean` has the theorem for the vertex set of `SeptopertClassic/Vertices.lean`.
-/

namespace CompactSeptopertClassic

open Compact

/-- **Septopert Classic does not have Rupert's property.** -/
theorem isNopert_septopertClassic : IsNopert vertices := by
  refine isNopert_of_smul_image vertices (s := 2 ^ 20) (by norm_num) ?_
  rw [image_vertices]
  exact isNopert_of_checks (T := regions) (by decide) ⟨testsM.regionOK, testsE.regionOK, testsG.regionOK, testsW0.regionOK, testsW1.regionOK⟩ check_0 check_1 check_2 check_3

end CompactSeptopertClassic

end

/--
info: 'CompactSeptopertClassic.isNopert_septopertClassic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompactSeptopertClassic.isNopert_septopertClassic
