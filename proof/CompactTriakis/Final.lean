module

public import Compact.Main
public import CompactTriakis.Cert
public import CompactTriakis.LocalCert
public import CompactTriakis.Near
public import CompactTriakis.RegionM

@[expose] public section

/-!
# The triakis tetrahedron is a nopert

The proof uses the kernel only (`decide +kernel`, no `native_decide`): it checks the main cover, the certificates for small rotations, and those of the local charts for the
region M.
-/

namespace CompactTriakis

open Compact

/-- In the region M, the identity is the only fit. -/
theorem regionOK_M : RegionOK triakis.vert regionM .td := testsM.regionOK

/-- **The triakis tetrahedron does not have Rupert's property.** -/
theorem isNopert_triakis : IsNopert triakis.verts :=
  isNopert_of_covered_td triakis hasSymmetry_triakis (by simpa [regions] using ⟨regionOK_M, near_regionOK regionOK_M⟩) (check_sound check_0)

end CompactTriakis

end

/--
info: 'CompactTriakis.isNopert_triakis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompactTriakis.isNopert_triakis
