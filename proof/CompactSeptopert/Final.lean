module

public import CompactSeptopert.Cert
public import CompactSeptopert.LocalCert
public import Compact.SpecialViews

@[expose] public section

/-!
# The Septopert is a nopert

The proof uses the kernel only (`decide +kernel`, no `native_decide`). Everything it needs is in this directory, in `Compact`, Mathlib, and
the files with the statements (`Nopert.lean`, `MainTheorem.lean`). `Bridge.lean` has the theorem for the vertex set of `Septopert/Vertices.lean`.
-/

namespace CompactSeptopert

open Compact

/-- **The Septopert does not have Rupert's property.** -/
theorem isNopert_septopert : IsNopert septopert.verts :=
  isNopert_of_checks (T := regions) (by decide) ⟨testsM.regionOK, testsA.regionOK, testsU.regionOK, testsP.regionOK⟩ check_0 check_1 check_2 check_3

end CompactSeptopert

end

/--
info: 'CompactSeptopert.isNopert_septopert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompactSeptopert.isNopert_septopert
