module

public import CompactPentagonalHexecontahedron.Final

@[expose] public section

/-!
# The pentagonal hexecontahedron is not an isolated nopert

The root box is also covered for the solids near it with the same rotations (`Solid.IsExact.isNopert_near`). In these solids the twelve vertices on the axes of order 5 stay in place, and
the others move.
-/

namespace CompactPentagonalHexecontahedron

open Compact PentagonalHexecontahedron

theorem isNear : solid.IsNear weights factor (10 ^ 8) := by
  constructor <;> decide +kernel

theorem similar_of_smul {A B : Finset ℝ³} {c : ℝ} (hc : c ≠ 0) (h : Noperts.Similar (A.image fun v => c • v) (B.image fun v => c • v)) : Noperts.Similar A B := by
  obtain ⟨f, s, hs, hf, e⟩ := h
  have hc' : ‖c⁻¹‖ * ‖c‖ = 1 := by rw [← norm_mul, inv_mul_cancel₀ hc, norm_one]
  refine ⟨fun x => c⁻¹ • f (c • x), s, hs, fun x y => ?_, ?_⟩
  · rw [dist_smul₀, hf, dist_smul₀]
    linear_combination s * dist x y * hc'
  · have := congrArg (Finset.image fun v => c⁻¹ • v) e
    simpa [Finset.image_image, Function.comp_def, smul_smul, inv_mul_cancel₀ hc] using this

/-- **The pentagonal hexecontahedron is not an isolated nopert.** Within every `ε` of the pentagonal hexecontahedron (vertex by vertex) there are noperts that are not similar to it. -/
theorem not_isolated {ε : ℝ} (hε : 0 < ε) :
    ∃ v v' : Fin 92 → ℝ³, Finset.univ.image v = phPoles ∧ IsNopert (Finset.univ.image v') ∧ (∀ i, dist (v' i) (v i) < ε) ∧
      ¬ Noperts.Similar (Finset.univ.image v') phPoles := by
  have D : solid.Changes weights factor ![0, 1, 0] ⟨0, by decide⟩ ⟨30, by decide⟩ ⟨72, by decide⟩ ⟨74, by decide⟩ := by constructor <;> decide +kernel
  -- `phPoles` is smaller by the factor 31.
  have image : ∀ u : Fin solid.pts.length → ℝ³, (Finset.univ.image fun a => (1 / 31 : ℝ) • u a) = (Finset.univ.image u).image fun v => (1 / 31 : ℝ) • v := fun u => by
    rw [Finset.image_image]; rfl
  suffices h : ∃ v v' : Fin solid.pts.length → ℝ³, Finset.univ.image v = phPoles ∧ IsNopert (Finset.univ.image v') ∧ (∀ i, dist (v' i) (v i) < ε) ∧
      ¬ Noperts.Similar (Finset.univ.image v') phPoles from h
  obtain ⟨w, h1, h2, h3⟩ := isExact.exists_nopert_not_similar isNear (by norm_num) covered D hε
  refine ⟨fun a => (1 / 31 : ℝ) • WithLp.toLp 2 (solid.realVert weights factor a), fun a => (1 / 31 : ℝ) • w a, (image _).trans verts_eq, ?_, fun a => ?_, ?_⟩
  · rw [image]
    simpa using isNopert_image h1 0 (show (1 / 31 : ℝ) ≠ 0 by norm_num) (one_mem _)
  · rw [dist_smul₀, Real.norm_of_nonneg (by norm_num)]
    linarith [h2 a, dist_nonneg (x := w a) (y := WithLp.toLp 2 (solid.realVert weights factor a))]
  · rw [image, ← verts_eq]
    exact fun h => h3 (similar_of_smul (by norm_num) h)

end CompactPentagonalHexecontahedron

end

/-- info: 'CompactPentagonalHexecontahedron.not_isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactPentagonalHexecontahedron.not_isolated
