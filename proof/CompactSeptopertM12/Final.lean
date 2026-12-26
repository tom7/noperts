module

public import CompactSeptopertM12.Cert
public import CompactSeptopertM12.LocalCert
public import Compact.Main
public import Compact.Similar
public import Compact.SpecialViews

@[expose] public section

/-!
# SeptopertM12 is a nopert

The proof uses the kernel only (`decide +kernel`, no `native_decide`). Everything it needs is in this directory, in `Compact`, Mathlib, and
the files with the statements (`Nopert.lean`, `MainTheorem.lean`). `Bridge.lean` has the theorem for the vertex set of `SeptopertM12/Vertices.lean`.
-/

namespace CompactSeptopertM12

open Compact

/-- In the regions, the identity is the only fit. -/
theorem regionOK : ∀ R ∈ regions, RegionOK septopertM12.vert R := List.forall_iff_forall_mem.mp ⟨testsM.regionOK, testsA.regionOK, testsU.regionOK, testsP.regionOK⟩

theorem covered : ∀ c < 4, Covered septopertM12.vert .s3 regions c root := covered_of_checks check_0 check_1 check_2 check_3

/-- **SeptopertM12 does not have Rupert's property.** -/
theorem isNopert_septopertM12 : IsNopert vertices := by
  refine isNopert_of_axisReflection vertices 4 (s := 16) (by norm_num) ?_
  rw [image_vertices]
  exact isNopert_of_covered _ (by decide) regionOK covered

end CompactSeptopertM12

end

/--
info: 'CompactSeptopertM12.isNopert_septopertM12' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompactSeptopertM12.isNopert_septopertM12
