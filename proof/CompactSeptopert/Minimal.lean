module

public import CompactSeptopert.Final
public import Minimality

@[expose] public section

/-!
# Seven vertices is the smallest a nopert can be

The statements of `MainTheorem.lean`, without hypotheses: the nopert is the Septopert, by the compact certificate, and the kernel
checks everything. (`ProofOfMainTheorem.lean` has the same theorem from the hypothesis `CertificatesValid`.)
-/

namespace CompactSeptopert

attribute [local instance] septopert

/-- **There is a nontrivial 7-vertex polyhedron that is not Rupert.** -/
theorem existsNonRupertPolyhedronSizeSeven : ExistsNonRupertPolyhedronSizeSeven :=
  ⟨verts, Finset.card_image_le.trans (by simp), isNopert_septopert.interior_nonempty, isNopert_septopert.2⟩

/-- **Seven vertices is the smallest a nopert can be.** -/
theorem minimalNopert : MinimalNopert :=
  ⟨existsNonRupertPolyhedronSizeSeven, by
    rintro ⟨V, hcard, hint, hnR⟩
    exact hnR (isRupert_of_card_le_six V (by omega) ((not_coplanar_iff_interior_convexHull_nonempty _).mpr hint))⟩

end CompactSeptopert

end

/--
info: 'CompactSeptopert.minimalNopert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompactSeptopert.minimalNopert
