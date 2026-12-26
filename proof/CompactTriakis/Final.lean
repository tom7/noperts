module

public import Compact.Main
public import CompactTriakis.Cert
public import CompactTriakis.Near
public import CompactTriakis.RegionM

@[expose] public section

/-!
# The triakis tetrahedron, except for the region M

The kernel checks the main cover and the certificates for small rotations. What is left for a proof that the solid is a nopert are the certificates of the local charts for the
region M, that is, a proof of `TestsM`.
-/

namespace CompactTriakis

open Compact

/-- **The triakis tetrahedron is a nopert, if the tests for the region M succeed.** -/
theorem isNopert_of_tests (h : TestsM) : IsNopert triakis.verts :=
  isNopert_of_covered_td triakis hasSymmetry_triakis (by simpa [regions] using ⟨h.regionOK, near_regionOK h.regionOK⟩) (check_sound check_0)

end CompactTriakis

end

/--
info: 'CompactTriakis.isNopert_of_tests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompactTriakis.isNopert_of_tests
