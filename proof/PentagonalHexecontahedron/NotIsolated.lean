module

public import PentagonalHexecontahedron
public import Pipeline.IcoNear

@[expose] public section

/-!
# The pentagonal hexecontahedron is not an isolated nopert

Scale the orbit of 60 vertices radially: its distances grow, those within another orbit stay.
-/

namespace PentagonalHexecontahedron

open Noperts Noperts.Pipeline Noperts.Pipeline.WikipediaSnub
open scoped Matrix

theorem phClose_strict : ∀ i : VertexIndex, ∑ r, sqDistBound (imageLo (vElem i.val) (phV0Box (vOrbit i.val)) r)
    (imageHi (vElem i.val) (phV0Box (vOrbit i.val)) r) (rationalVertex i r) ≤ (5 / 10 ^ 16 : ℚ) ^ 2 := by
  decide +kernel

/-- **The pentagonal hexecontahedron is not an isolated nopert.**  Given valid certificate data, within every `ε` of
the pentagonal hexecontahedron (vertex by vertex) there are noperts that are not similar to it. -/
theorem not_isolated_of_certificatesValid (hS : CertificatesValid) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v v' : Fin 100 → ℝ³), Finset.univ.image v = phPoles ∧ IsNopert (Finset.univ.image v') ∧
      (∀ i, dist (v' i) (v i) < ε) ∧ ¬ Similar (Finset.univ.image v') phPoles := by
  set v : VertexIndex → ℝ³ := fun a => (wiki (slotWikiOf a.val)).toEuclideanLin (basePole (vOrbit a.val).val)
    with hvdef
  have hq : (0 : ℝ) < (phScale : ℝ) := phScale_pos
  have hv : ∀ a : VertexIndex, phIModel.orbit a.val = (phScale : ℝ) • snubFrame.toEuclideanLin (v a) := by
    intro a
    rw [← IModel.toC5_vertex, phIModel_vertex]
  have himg : Finset.univ.image v = phPoles := by
    have hA : Function.Injective fun x : ℝ³ => (phScale : ℝ) • snubFrame.toEuclideanLin x := by
      intro x y h
      have h' := smul_right_injective ℝ³ hq.ne' h
      have hBA : ∀ z : ℝ³, (snubFrameᵀ).toEuclideanLin (snubFrame.toEuclideanLin z) = z := fun z => by
        rw [← IModel.toEuclideanLin_mul,
          (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp snubFrame_orthogonal]
        simp
      have := congrArg (snubFrameᵀ).toEuclideanLin h'
      rwa [hBA, hBA] at this
    apply Finset.coe_injective
    apply (Set.image_injective.mpr hA)
    rw [← phIModel_verts]
    simp only [CyclicModel.verts, Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
    congr 1
    funext a
    rw [Function.comp_apply, ← hv, IModel.toC5_vertex]
  have herr : modelErrorQ = 6 / 10 ^ 16 := rfl
  have hR : ∀ Q : IModel, ¬ IsRupert Q.toC5.verts := by
    obtain ⟨⟨table, hchart, hvalid⟩, hcover⟩ := hS
    exact fun Q => AtlasProjectiveSolutionTree.not_rupert_of_valid_tables Q table hchart hvalid hcover
  set d : IOrbitIndex → ℝ³ := fun o => if o.val = 1 then phIModel.v0 o else 0 with hd
  have hmoved : ∀ a : VertexIndex, (ico (vElem a.val)).toEuclideanLin (d (vOrbit a.val)) =
      if (vOrbit a.val).val = 1 then phIModel.orbit a.val else 0 := by
    intro a
    simp only [hd]
    split
    · rfl
    · exact map_zero _
  have o1 : (vOrbit (1 : VertexIndex).val).val = 1 ∧ (vOrbit (3 : VertexIndex).val).val = 1 := by decide +kernel
  have o0 : (vOrbit (0 : VertexIndex).val).val ≠ 1 ∧ (vOrbit (5 : VertexIndex).val).val ≠ 1 := by decide +kernel
  have ne05 : phIModel.orbit (0 : VertexIndex).val ≠ phIModel.orbit (5 : VertexIndex).val :=
    IModel.orbit_ne phIModel herr 0 5 (by decide +kernel)
  have ne13 : phIModel.orbit (1 : VertexIndex).val ≠ phIModel.orbit (3 : VertexIndex).val :=
    IModel.orbit_ne phIModel herr 1 3 (by decide +kernel)
  obtain ⟨v', h1, h2, h3⟩ := IModel.exists_nopert_not_similar_near phIModel
    (IModel.norm_orbit_sub_lt phIModel phV0Box phV0_mem phClose_strict herr) hR d
    (fun o g hg => by
      simp only [hd]
      split
      · exact phIModel.fixed o g hg
      · exact map_zero _)
    (phScale : ℝ) hq snubFrame snubFrame_orthogonal v hv 1 3 0 5 ne05
    (by rw [hmoved, hmoved, ite_eq_right o0.1, ite_eq_right o0.2])
    (by
      rw [hmoved, hmoved, ite_eq_left o1.1, ite_eq_left o1.2]
      exact ne13)
    (himg ▸ pentagonalHexecontahedron_eq ▸ not_coplanar_pentagonalHexecontahedron) hε
  exact ⟨v, v', himg, h1, h2, himg ▸ h3⟩

end PentagonalHexecontahedron
