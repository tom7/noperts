module

public import Septopert.Cert
public import Septopert.LocalCert
public import Compact.Main
public import Compact.SpecialViews

@[expose] public section

/-!
# The Septopert is a nopert

The proof uses the kernel only (`decide +kernel`, no `native_decide`). Everything it needs is in this directory, in `Compact`, Mathlib, and
the files with the statements (`Nopert.lean`, `MainTheorem.lean`).
-/

namespace Septopert

open Compact

/-- In the regions, the identity is the only fit. -/
theorem regionOK : ∀ R ∈ regions, RegionOK solid.vert R := List.forall_iff_forall_mem.mp ⟨testsM.regionOK, testsA.regionOK, testsU.regionOK, testsP.regionOK⟩

theorem covered : ∀ c < 4, Covered solid.vert .s3 regions c root := covered_of_checks check_0 check_1 check_2 check_3

/-- **The Septopert does not have Rupert's property.** -/
theorem isNopert_septopert : IsNopert septopert :=
  verts_solid ▸ isNopert_of_covered _ (by decide) regionOK covered

end Septopert

end

/--
info: 'Septopert.isNopert_septopert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Septopert.isNopert_septopert
