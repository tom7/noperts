module

public import ChippedM18.Cert
public import ChippedM18.LocalCert
public import Compact.Main
public import Compact.Similar
public import Compact.SpecialViews

@[expose] public section

/-!
# The Chipped M18 is a nopert

The proof uses the kernel only (`decide +kernel`, no `native_decide`). Everything it needs is in this directory, in `Compact`, Mathlib, and
the files with the statements (`Nopert.lean`, `MainTheorem.lean`).
-/

namespace ChippedM18

open Compact

/-- In the regions, the identity is the only fit. -/
theorem regionOK : ∀ R ∈ regions, RegionOK solid.vert R := List.forall_iff_forall_mem.mp ⟨testsM.regionOK, testsU.regionOK⟩

theorem covered : ∀ c < 4, Covered solid.vert .s3 regions c root := covered_of_checks check_0 check_1 check_2 check_3

/-- **The Chipped M18 does not have Rupert's property.** -/
theorem isNopert_chippedM18 : IsNopert chippedM18 := by
  refine isNopert_of_axisReflection chippedM18 594 (s := 4224) (by norm_num) ?_
  rw [image_vertices]
  exact isNopert_of_covered _ (by decide) regionOK covered

end ChippedM18

end

/--
info: 'ChippedM18.isNopert_chippedM18' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ChippedM18.isNopert_chippedM18
