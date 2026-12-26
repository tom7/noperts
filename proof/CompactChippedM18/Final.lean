module

public import CompactChippedM18.Cert
public import CompactChippedM18.LocalCert
public import Compact.Main
public import Compact.Similar
public import Compact.SpecialViews

@[expose] public section

/-!
# The Chipped M18 is a nopert

The proof uses the kernel only (`decide +kernel`, no `native_decide`). Everything it needs is in this directory, in `Compact`, Mathlib, and
the files with the statements (`Nopert.lean`, `MainTheorem.lean`). `Bridge.lean` has the theorem for the vertex set of the older proof.
-/

namespace CompactChippedM18

open Compact

/-- In the regions, the identity is the only fit. -/
theorem regionOK : ∀ R ∈ regions, RegionOK chippedM18.vert R := List.forall_iff_forall_mem.mp ⟨testsM.regionOK, testsU.regionOK⟩

theorem covered : ∀ c < 4, Covered chippedM18.vert .s3 regions c root := covered_of_checks check_0 check_1 check_2 check_3

/-- **The Chipped M18 does not have Rupert's property.** -/
theorem isNopert_chippedM18 : IsNopert vertices := by
  refine isNopert_of_axisReflection vertices 594 (s := 4224) (by norm_num) ?_
  rw [image_vertices]
  exact isNopert_of_covered _ (by decide) regionOK covered

end CompactChippedM18

end

/--
info: 'CompactChippedM18.isNopert_chippedM18' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompactChippedM18.isNopert_chippedM18
