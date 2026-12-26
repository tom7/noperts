module

public import CompactSeptopertM18.Cert
public import CompactSeptopertM18.LocalCert
public import Compact.Main
public import Compact.Similar
public import Compact.SpecialViews

@[expose] public section

/-!
# SeptopertM18 is a nopert

The proof uses the kernel only (`decide +kernel`, no `native_decide`). Everything it needs is in this directory, in `Compact`, Mathlib, and
the files with the statements (`Nopert.lean`, `MainTheorem.lean`). `Bridge.lean` has the theorem for the vertex set of `SeptopertM18/Vertices.lean`.
-/

namespace CompactSeptopertM18

open Compact

/-- In the regions, the identity is the only fit. -/
theorem regionOK : ∀ R ∈ regions, RegionOK septopertM18.vert R := List.forall_iff_forall_mem.mp ⟨testsM.regionOK, testsU.regionOK⟩

theorem covered : ∀ c < 4, Covered septopertM18.vert .s3 regions c root := covered_of_checks check_0 check_1 check_2 check_3

/-- **SeptopertM18 does not have Rupert's property.** -/
theorem isNopert_septopertM18 : IsNopert vertices := by
  refine isNopert_of_axisReflection vertices 27 (s := 192) (by norm_num) ?_
  rw [image_vertices]
  exact isNopert_of_covered _ (by decide) regionOK covered

end CompactSeptopertM18

end

/--
info: 'CompactSeptopertM18.isNopert_septopertM18' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompactSeptopertM18.isNopert_septopertM18
