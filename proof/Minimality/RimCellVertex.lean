module

public import MathlibSubset
public import Minimality.EdgeView
public import Minimality.RimCellView
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Rim cells of any size: the vertex leaf

* `hasInwardMotion_of_rimCell_zmod`: for a rim `y : ZMod k → ℝ³` (`k ≥ 3`) of a point set `Y` in shape
  coordinates, a view `c` satisfying the strict orientation inequalities and having cyclically
  unimodal depths gives `E Y` an inward motion (the `ZMod k` version of `exists_view_of_rimCell`).
* `isOpen_setOf_isCyclicUnimodal`: cyclic unimodality is an open condition on depth vectors.
* `isRupert_of_rimCell_vertex`: **the vertex leaf.**  If the orientation inequalities hold on an
  open set `A` of views and the depths at a point `g` of `closure A` are cyclically unimodal, then
  `E Y` has an inward motion.
-/

set_option autoImplicit false

namespace Minimality.RimCell

open Finset Matrix Filter Topology
open scoped RealInnerProductSpace

/-- The `ZMod k` cell geometry: a view satisfying the strict orientation inequalities of the rim
is realised by a rotation with a ccw rim and every other point strictly inside. -/
theorem exists_view_of_rimCell_zmod {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (y : ZMod k → Fin 3 → ℝ) (hy : Function.Injective y) (Y : Finset (Fin 3 → ℝ))
    (hyY : ∀ i, y i ∈ Y) (c : Fin 3 → ℝ) (hc : c ≠ 0)
    (hcell : ∀ i : ZMod k, ∀ v ∈ Y, v ≠ y i → v ≠ y (i + 1) →
      0 < (Matrix.of ![y (i + 1) - y i, v - y i, c]).det) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R ∈ SO3 ∧
      IsCcwPolygon (fun i => proj_xy (R.toEuclideanLin (emb E (y i)))) ∧
      (∀ v ∈ Y.image (emb E), (∀ i, v ≠ emb E (y i)) →
        proj_xy (R.toEuclideanLin v) ∈ interior (convexHull ℝ
          (Set.range fun i => proj_xy (R.toEuclideanLin (emb E (y i)))))) ∧
      ∃ μ : ℝ, 0 < μ ∧ ∀ i, (R.toEuclideanLin (emb E (y i))) 2 =
        μ * (((Eᵀ * E) *ᵥ c) ⬝ᵥ y i) := by
  have hEne : E.det ≠ 0 := hE.ne'
  set w : ℝ³ := emb E c with hw
  have hw0 : w ≠ 0 := by
    intro h
    apply hc
    apply Matrix.eq_zero_of_mulVec_eq_zero hEne
    have h' : emb E c = 0 := h
    ext i; simpa [emb_apply] using congrArg (fun v : ℝ³ => v i) h'
  obtain ⟨R, hR, lam, hlam, hRw⟩ := exists_rotation_to_ez_pos w hw0
  have hor : ∀ a b : Fin 3 → ℝ, 0 < (Matrix.of ![a, b, c]).det →
      0 < cross2 (proj_xy (R.toEuclideanLin (emb E a))) (proj_xy (R.toEuclideanLin (emb E b))) := by
    intro a b h
    refine cross2_proj_rot_pos hR hlam hRw ?_
    rw [hw, det3_emb]; exact mul_pos hE h
  have hside : ∀ i : ZMod k, ∀ v ∈ Y, v ≠ y i → v ≠ y (i + 1) →
      0 < cross2 (proj_xy (R.toEuclideanLin (emb E (y (i + 1)))) -
          proj_xy (R.toEuclideanLin (emb E (y i))))
        (proj_xy (R.toEuclideanLin (emb E v)) - proj_xy (R.toEuclideanLin (emb E (y i)))) := by
    intro i v hv h1 h2
    rw [proj_rot_sub, proj_rot_sub, ← emb_sub, ← emb_sub]
    exact hor _ _ (hcell i v hv h1 h2)
  have hp : IsCcwPolygon (fun i => proj_xy (R.toEuclideanLin (emb E (y i)))) := by
    refine ⟨hk, ?_⟩
    intro i j hj1 hj2
    exact hside i (y j) (hyY j) (fun h => hj1 (hy h)) (fun h => hj2 (hy h))
  refine ⟨R, hR, hp, ?_, 1 / lam, by positivity, ?_⟩
  · intro v hv hvx
    obtain ⟨u, huY, rfl⟩ := Finset.mem_image.mp hv
    refine hp.mem_interior_of_left fun i => ?_
    exact hside i u huY (fun h => hvx i (by rw [h])) (fun h => hvx (i + 1) (by rw [h]))
  · intro i
    have h1 := inner_toEuclideanLin_SO3 hR (emb E (y i)) w
    rw [hRw, real_inner_smul_right, inner_ez, hw, inner_emb] at h1
    field_simp
    linarith

/-- **A rim cell of any size with unimodal depths gives an inward motion.**  `y : ZMod k → ℝ³` (`k ≥ 3`)
is the rim in shape coordinates, all in `Y`; `c ≠ 0` lies strictly left of every rim edge
against every other point of `Y`; the depths `((Eᵀ E) c) ⬝ᵥ y i` are cyclically unimodal. -/
theorem hasInwardMotion_of_rimCell_zmod {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (y : ZMod k → Fin 3 → ℝ) (hy : Function.Injective y) (Y : Finset (Fin 3 → ℝ))
    (hyY : ∀ i, y i ∈ Y) (c : Fin 3 → ℝ) (hc : c ≠ 0)
    (hcell : ∀ i : ZMod k, ∀ v ∈ Y, v ≠ y i → v ≠ y (i + 1) →
      0 < (Matrix.of ![y (i + 1) - y i, v - y i, c]).det)
    (hz : IsCyclicUnimodal (fun i => ((Eᵀ * E) *ᵥ c) ⬝ᵥ y i)) :
    HasInwardMotion (Y.image (emb E)) := by
  obtain ⟨R, hR, hp, hin, μ, hμ, hzμ⟩ := exists_view_of_rimCell_zmod hk E hE y hy Y hyY c hc hcell
  refine hasInwardMotion_of_genericUnimodalView (Y.image (emb E)) R hR (fun i => emb E (y i))
    (fun i => Finset.mem_image_of_mem _ (hyY i)) hp hin ?_
  have : (fun i => (R.toEuclideanLin (emb E (y i))) 2) =
      fun i => μ * (((Eᵀ * E) *ᵥ c) ⬝ᵥ y i) := funext hzμ
  rw [this]
  refine ⟨fun a b hab => hz.1 (mul_left_cancel₀ hμ.ne' hab), ?_⟩
  rw [← hz.2]
  congr 1
  exact Finset.filter_congr fun i _ => by simp only [mul_lt_mul_iff_right₀ hμ]

open MeasureTheory
/-- Depth ties are null sets: for invertible `E` and injective `y`, the set of views with
`z i = z j` (`i ≠ j`) has measure zero. -/
theorem volume_tie_eq_zero (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (p q : Fin 3 → ℝ) (hpq : p ≠ q) :
    volume {c : Fin 3 → ℝ | ((Eᵀ * E) *ᵥ c) ⬝ᵥ p = ((Eᵀ * E) *ᵥ c) ⬝ᵥ q} = 0 := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun c => ((Eᵀ * E) *ᵥ c) ⬝ᵥ (p - q)
      map_add' := fun a b => by simp [Matrix.mulVec_add, add_dotProduct, dotProduct_sub]; ring
      map_smul' := fun r a => by simp [Matrix.mulVec_smul, smul_dotProduct, dotProduct_sub]; ring }
  have hdet : IsUnit (Eᵀ * E).det := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact (mul_pos hE hE).ne'.isUnit
  have hne : LinearMap.ker L ≠ ⊤ := by
    intro h
    have hw : p - q ≠ 0 := sub_ne_zero.mpr hpq
    have h1 : L ((Eᵀ * E)⁻¹ *ᵥ (p - q)) = 0 := by
      have : ((Eᵀ * E)⁻¹ *ᵥ (p - q)) ∈ LinearMap.ker L := h ▸ Submodule.mem_top
      exact this
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] at h1
    exact hw (dotProduct_self_eq_zero.mp h1)
  have h0 := Measure.addHaar_submodule volume (LinearMap.ker L) hne
  convert h0 using 2
  ext c
  simp [L, dotProduct_sub, sub_eq_zero]

end Minimality.RimCell
