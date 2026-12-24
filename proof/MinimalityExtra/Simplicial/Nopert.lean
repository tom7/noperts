module

public import Minimality
public import MinimalityExtra.Simplicial.Classify

@[expose] public section

/-!
# A 7-vertex nopert has one of the five simplicial types

`IsNopert.exists_simplicialType`: every nopert with at most 7 points has exactly 7, and they can
be labelled so that they or their mirror images are in the normal form of one of the five
simplicial types. This joins `anySevenVertexNopertIsSimplicial` (`Minimality.lean`) to the
classification `Simplicial.exists_simplicialType`. `IsLocalNopert.exists_simplicialType` is the same
for a solid with triangular faces that is not locally Rupert.
-/

namespace Simplicial

open Minimality
open scoped RealInnerProductSpace

/-- An affine functional that is `≤ 0` on `V` and zero on the points `F` cuts out an extreme set of
the hull. -/
theorem isExtreme_zeroSet {V F : Finset ℝ³} {f : ℝ³ →ᵃ[ℝ] ℝ} (hF : ∀ x ∈ F, f x = 0)
    (hV : ∀ x ∈ V, x ∉ F → f x < 0) :
    IsExtreme ℝ (convexHull ℝ (V : Set ℝ³)) {z | z ∈ convexHull ℝ (V : Set ℝ³) ∧ f z = 0} := by
  classical
  have hle : ∀ z ∈ convexHull ℝ (V : Set ℝ³), f z ≤ 0 := by
    intro z hz
    refine convexHull_min (t := f ⁻¹' Set.Iic 0) (fun v hv => ?_)
      ((convex_Iic (0 : ℝ)).affine_preimage f) hz
    by_cases h : v ∈ F
    · exact (hF v h).le
    · exact (hV v (Finset.mem_coe.mp hv) h).le
  refine ⟨fun z hz => hz.1, fun x hx y hy z hz hseg => ⟨hx, ?_⟩⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
  have h1 : f (a • x + b • y) = a * f x + b * f y := Convex.combo_affine_apply hab
  have h2 : a * f x + b * f y = 0 := by rw [← h1]; exact hz.2
  have h3 := mul_nonpos_of_nonneg_of_nonpos ha.le (hle x hx)
  have h4 := mul_nonpos_of_nonneg_of_nonpos hb.le (hle y hy)
  have h5 : a * f x = 0 := by linarith
  exact (mul_eq_zero.mp h5).resolve_left ha.ne'

/-- Every face of the hull of `V` is a triangle. The faces are described as in
`AnySevenVertexNopertIsSimplicial`. -/
def TriangularFaces (V : Finset ℝ³) : Prop :=
  ∀ face : Set ℝ³, IsExtreme ℝ (convexHull ℝ (V : Set ℝ³)) face ∧
    (affineSpan ℝ face).finDim = 2 ∧ Convex ℝ face → (face.extremePoints ℝ).ncard = 3

/-- If the faces of a 7-point local nopert are triangles, then a facet contains at most three of the
points. -/
theorem facet_card_le_three (V F : Finset ℝ³) (hN : IsLocalNopert V) (hT : TriangularFaces V)
    (hV : V.card = 7) (hFV : F ⊂ V) (hfacet : IsFacet V F) : F.card ≤ 3 := by
  classical
  have h4 := facet_card_le_four_of_isFirstOrderNopert V F hN.isFirstOrderNopert hV hFV hfacet
  by_contra hlt
  have hF4 : F.card = 4 := by omega
  have hsol := hN.interior_nonempty
  have hvert : ∀ v ∈ V, v ∉ convexHull ℝ ((V.erase v : Finset ℝ³) : Set ℝ³) :=
    fun v hv hin => hN.2 (hasInwardMotion_of_mem_convexHull_erase hV hsol hv hin).isLocallyRupert
  obtain ⟨f, hf0, hfneg⟩ := hfacet
  set face : Set ℝ³ := {z | z ∈ convexHull ℝ (V : Set ℝ³) ∧ f z = 0} with hface
  have hext : IsExtreme ℝ (convexHull ℝ (V : Set ℝ³)) face := isExtreme_zeroSet hf0 hfneg
  have hconv : Convex ℝ face :=
    (convex_convexHull ℝ _).inter ((convex_singleton (0 : ℝ)).affine_preimage f)
  have hFface : (F : Set ℝ³) ⊆ face := fun v hv =>
    ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr (hFV.subset (Finset.mem_coe.mp hv))),
      hf0 v (Finset.mem_coe.mp hv)⟩
  obtain ⟨v0, hv0V, hv0F⟩ := Finset.exists_of_ssubset hFV
  have hv0 : f v0 < 0 := hfneg v0 hv0V hv0F
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  -- the face is two-dimensional
  have hne : affineSpan ℝ face ≠ ⊥ := fun h =>
    ((affineSpan_eq_bot ℝ).mp h ▸ hFface (Finset.mem_coe.mpr hw) : w ∈ (∅ : Set ℝ³))
  have hker : (affineSpan ℝ face).direction ≤ LinearMap.ker f.linear := by
    rw [direction_affineSpan, vectorSpan, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change f.linear (a -ᵥ b) = 0
    rw [AffineMap.linear_apply_vsub, ha.2, hb.2, vsub_self]
  have hup : Module.finrank ℝ (affineSpan ℝ face).direction ≤ 2 := by
    have hlt3 : Module.finrank ℝ (LinearMap.ker f.linear) < 3 := by
      refine lt_of_lt_of_eq (Submodule.finrank_lt fun htop => hv0.ne ?_)
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
      have h1 : f.linear (v0 -ᵥ w) = 0 := by
        rw [← LinearMap.mem_ker, htop]; exact Submodule.mem_top
      rw [AffineMap.linear_apply_vsub, hf0 w hw, vsub_eq_sub, sub_zero] at h1
      exact h1
    have := Submodule.finrank_mono hker
    omega
  have hlow : 2 ≤ Module.finrank ℝ (affineSpan ℝ face).direction := by
    by_contra hlt2
    have hcol : Collinear ℝ face := by
      rw [collinear_iff_finrank_le_one, ← direction_affineSpan]
      omega
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
      Finset.two_lt_card_iff.mp (by omega : 2 < F.card)
    have hcolF := hcol.subset hFface
    obtain ⟨u, hu⟩ := (collinear_iff_of_mem (Finset.mem_coe.mpr ha)).mp hcolF
    obtain ⟨r, hr⟩ := hu b (Finset.mem_coe.mpr hb)
    obtain ⟨s, hs⟩ := hu c (Finset.mem_coe.mpr hc)
    rw [vadd_eq_add] at hr hs
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_smul, zero_add] at hr
      exact hab hr.symm
    have hca : c - a = (s / r) • (b - a) := by
      rw [hr, hs, add_sub_cancel_right, add_sub_cancel_right, smul_smul, div_mul_cancel₀ _ hr0]
    obtain ⟨p, hp, hph⟩ := exists_mem_convexHull_erase_of_collinear (hFV.subset ha)
      (hFV.subset hb) (hFV.subset hc) hab hac hbc hca
    exact hvert p hp hph
  have hdim : (affineSpan ℝ face).finDim = 2 := by
    rw [AffineSubspace.finDim_eq_finrank hne, le_antisymm hup hlow]
    rfl
  -- so it has three extreme points, but the four points of `F` are extreme
  have h3 := hT face ⟨hext, hdim, hconv⟩
  obtain ⟨F', hF'V, -, ⟨g, hg0, hgneg⟩, hF'ext⟩ :=
    exists_facet_of_isExtreme V hsol hvert face hext hdim hconv
  rw [hF'ext, Set.ncard_coe_finset] at h3
  have hsubF : F ⊆ F' := by
    intro v hv
    by_contra hvF'
    -- `face` is in the hull of its extreme points `F'`, which lie in `V.erase v`
    have hcomp : IsCompact face :=
      ((V.finite_toSet.isCompact_convexHull ℝ)).inter_right
        (isClosed_singleton.preimage f.continuous_of_finiteDimensional)
    have hKM := closure_convexHull_extremePoints hcomp hconv
    rw [hF'ext, (F'.finite_toSet.isClosed_convexHull ℝ).closure_eq] at hKM
    have hvh : v ∈ convexHull ℝ (F' : Set ℝ³) := by
      rw [hKM]; exact hFface (Finset.mem_coe.mpr hv)
    refine hvert v (hFV.subset hv) (convexHull_mono (fun p hp => ?_) hvh)
    exact Finset.mem_coe.mpr (Finset.mem_erase.mpr
      ⟨fun h => hvF' (h ▸ Finset.mem_coe.mp hp), hF'V.subset (Finset.mem_coe.mp hp)⟩)
  have := Finset.card_le_card hsubF
  omega

end Simplicial

/-- **A solid with at most 7 points and triangular faces that is not locally Rupert has one of the
five simplicial types**, up to labelling and mirror image. -/
theorem IsLocalNopert.exists_simplicialType {V : Finset ℝ³} (hN : IsLocalNopert V)
    (hT : Simplicial.TriangularFaces V) (hcard : V.card ≤ 7) :
    ∃ k : Fin 5, ∃ x : Fin 7 → ℝ³, Function.Injective x ∧ Finset.univ.image x = V ∧
      Simplicial.HasType k x := by
  have hsol := hN.interior_nonempty
  have h7 : V.card = 7 := by
    by_contra hne
    exact hN.2 (Minimality.hasInwardMotion_of_card_le_six V (by omega) hsol).isLocallyRupert
  exact Simplicial.exists_simplicialType V h7 hsol
    (fun v hv hin => hN.2 (Minimality.hasInwardMotion_of_mem_convexHull_erase h7 hsol hv hin).isLocallyRupert)
    (fun F hFV hF => Simplicial.facet_card_le_three V F hN hT h7 hFV hF)

/-- **Every nopert with at most 7 points has one of the five simplicial types**, up to labelling
and mirror image. -/
theorem IsNopert.exists_simplicialType {V : Finset ℝ³} (hN : IsNopert V) (hcard : V.card ≤ 7) :
    ∃ k : Fin 5, ∃ x : Fin 7 → ℝ³, Function.Injective x ∧ Finset.univ.image x = V ∧
      Simplicial.HasType k x :=
  hN.isLocalNopert.exists_simplicialType
    (anySevenVertexNopertIsSimplicial V hcard hN.interior_nonempty hN.2) hcard

end
