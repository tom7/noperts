module

public import CompactSeptopert.Cert
public import CompactSeptopert.LocalCert
public import Compact.SpecialViews

@[expose] public section

/-!
# The Septopert is a nopert

The proof uses the kernel only (`decide +kernel`, no `native_decide`). Everything it needs is in this directory, in `Compact`, Mathlib, and
the files with the statements (`Nopert.lean`, `MainTheorem.lean`). `Bridge.lean` has the theorem for the vertex set of the older proof.
-/

namespace CompactSeptopert

open Compact Compact.Local

/-- No pose of the regions is a passage. -/
theorem regionOK : ∀ R ∈ regions, RegionOK septopert.vert R := by
  simp only [regions, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨TestsM.regionOK ⟨cM_1, cM_20, cM_21, cM_22⟩, TestsA.regionOK ⟨cA1_1, cA1_20, cA1_22, cA2_1, cA2_20, cA2_22⟩,
    TestsU.regionOK ⟨cR_1, cR_20, cR_21, cR0_1, cR0_20, cR0_21, cU_1, cU_20, cU_23⟩, TestsP.regionOK ⟨cP_1, cP_20, cP_21⟩,
    TestsPoint.regionOK (by decide) (by decide) ⟨cG_1, cG_20, cG_21, cG_22, cG_23⟩⟩

/-- **The Septopert does not have Rupert's property.** -/
theorem isNopert_septopert : IsNopert septopert.verts := isNopert_of_regions regionOK

end CompactSeptopert

end

/--
info: 'CompactSeptopert.isNopert_septopert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompactSeptopert.isNopert_septopert
