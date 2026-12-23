module

public import NopertND
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Duopyramid.DuopyramidNypert
import Duopyramid.TriangularDuopyramid

/-!
# Every 4-simplex is Rupert

`isRupert_of_simplex4`: five points of ℝ⁴ whose hull has nonempty interior
have the Rupert property.

## The argument

Let `v k` be the vertices and `G k` the gradient of the `k`-th barycentric
coordinate. Take as *apex* `a` the vertex with `‖G a‖` largest (the one with
the largest opposite facet). Its foot in the opposite facet has barycentric
coordinates `β j = -⟪G j, G a⟫ / ‖G a‖²`, and so every `β j < 1`.

Look along `u = v a - p` with `p` in the relative interior of the facet. Then
the facet is the whole silhouette (a tetrahedron) and the apex projects inside
it, so we only need to move the four facet vertices inward: we need a skew `A`
and a shift `τ` with `A (v x) + τ ≡ (positive combination of edges at x)`
modulo `u`.

Because `β j < 1`, `p` can be chosen so that the part of `u` lying in the
facet is `±d`, where `d` points from a facet vertex `i` into the facet.

* A rotation in the plane spanned by `G i` and the facet normal moves vertex
  `i` along `d` and does not move the other three at all (`A₀` below).
* It remains to find a motion that moves those other three strictly inward.
  Order them by height along `u`: `lo`, `mid`, `hi`. A skew `A₁` with the
  required values exists iff one linear equation holds among the three
  velocities, and sliding `lo` or `hi` along the edge joining them solves it,
  provided `d` avoids finitely many hyperplanes.
* `A₀ + ε A₁` is then strictly inward at all four vertices.
-/

@[expose] public section

namespace Nopert4D

open scoped RealInnerProductSpace Matrix Topology
open NopertND Filter Finset

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- The skew map `x ↦ ⟪b, x⟫ a - ⟪a, x⟫ b`. -/
noncomputable def wedge (a b : E4) : E4 →ₗ[ℝ] E4 where
  toFun x := ⟪b, x⟫ • a - ⟪a, x⟫ • b
  map_add' x y := by simp only [inner_add_right]; module
  map_smul' c x := by simp only [real_inner_smul_right, RingHom.id_apply]; module

theorem wedge_apply (a b x : E4) : wedge a b x = ⟪b, x⟫ • a - ⟪a, x⟫ • b := rfl

def IsSkew (A : E4 →ₗ[ℝ] E4) : Prop := ∀ x y, ⟪A x, y⟫ = -⟪x, A y⟫

theorem isSkew_wedge (a b : E4) : IsSkew (wedge a b) := by
  intro x y
  simp only [wedge_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x]
  ring

theorem IsSkew.add {A B : E4 →ₗ[ℝ] E4} (hA : IsSkew A) (hB : IsSkew B) : IsSkew (A + B) := by
  intro x y
  simp only [LinearMap.add_apply, inner_add_left, inner_add_right, hA x y, hB x y]
  ring

theorem IsSkew.smul {A : E4 →ₗ[ℝ] E4} (hA : IsSkew A) (c : ℝ) : IsSkew (c • A) := by
  intro x y
  simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, hA x y]
  ring

/-- A rotation whose last row is parallel to `u`, so that the view it gives
looks along `u`. -/
theorem exists_view (u : E4) (hu : u ≠ 0) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      proj (n := 3) (R.toEuclideanLin u) = 0 ∧
      ∀ x : E4, proj (n := 3) (R.toEuclideanLin x) = 0 → ∃ c : ℝ, x = c • u := by
  set w : E4 := ‖u‖⁻¹ • u with hw
  have hw1 : ‖w‖ = 1 := norm_smul_inv_norm hu
  have hon : Orthonormal ℝ (({3} : Set (Fin 4)).domRestrict fun _ => w) := by
    refine ⟨fun _ => hw1, fun i j hij => absurd ?_ hij⟩
    exact Subtype.ext (i.2.trans j.2.symm)
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb3 : b 3 = w := hb 3 rfl
  set M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => b i j with hM
  have hMapp : ∀ (x : E4) (i : Fin 4), M.toEuclideanLin x i = ⟪b i, x⟫ := by
    intro x i
    simp [hM, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]
  have hMorth : M * Mᵀ = 1 := by
    ext i j
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
    simp only [hM, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hdet : M.det = 1 ∨ M.det = -1 := by
    have := congrArg Matrix.det hMorth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    exact mul_self_eq_one_iff.mp this
  -- flip the first row if necessary
  obtain ⟨s, hs, hsdet⟩ : ∃ s : Fin 4 → ℝ, (∀ i, s i * s i = 1) ∧ (∏ i, s i) * M.det = 1 := by
    rcases hdet with h | h
    · exact ⟨fun _ => 1, fun _ => by ring, by simp [h]⟩
    · refine ⟨fun i => if i = 0 then -1 else 1, fun i => by dsimp only; split <;> ring, ?_⟩
      simp [h]
  set R := Matrix.diagonal s * M with hR
  have hRapp : ∀ (x : E4) (i : Fin 4), R.toEuclideanLin x i = s i * ⟪b i, x⟫ := by
    intro x i
    have h : R.toEuclideanLin x i = s i * M.toEuclideanLin x i := by
      simp only [hR, Matrix.toLpLin_apply, PiLp.toLp_apply, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_diagonal]
    rw [h, hMapp]
  have hs0 : ∀ i, s i ≠ 0 := fun i h => by simpa [h] using hs i
  refine ⟨R, ?_, ?_, ?_⟩
  · rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · rw [hR, Matrix.transpose_mul, Matrix.diagonal_transpose,
        Matrix.mul_assoc, ← Matrix.mul_assoc M, hMorth, Matrix.one_mul,
        Matrix.diagonal_mul_diagonal]
      simp [hs]
    · rw [hR, Matrix.det_mul, Matrix.det_diagonal, hsdet]
  · ext i
    change R.toEuclideanLin u i.castSucc = 0
    have huw : u = ‖u‖ • b 3 := by
      rw [hb3, hw, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]
    have h0 : ⟪b i.castSucc, b 3⟫ = 0 :=
      b.orthonormal.2 (Fin.ne_of_lt (Fin.castSucc_lt_last i))
    rw [hRapp]
    conv_lhs => rw [huw]
    rw [real_inner_smul_right, h0, mul_zero, mul_zero]
  · intro x hx
    have h0 : ∀ i : Fin 3, ⟪b i.castSucc, x⟫ = 0 := by
      intro i
      have h : R.toEuclideanLin x i.castSucc = 0 := congrArg (fun y => y i) hx
      rw [hRapp] at h
      exact (mul_eq_zero.mp h).resolve_left (hs0 _)
    refine ⟨⟪b 3, x⟫ * ‖u‖⁻¹, ?_⟩
    conv_lhs => rw [← b.sum_repr' x]
    rw [Fin.sum_univ_four, show ⟪b 0, x⟫ = 0 from h0 0, show ⟪b 1, x⟫ = 0 from h0 1,
      show ⟪b 2, x⟫ = 0 from h0 2, hb3, hw]
    simp [smul_smul]

/-- Finitely many nonzero linear forms `c ↦ ∑ m, c m * k m` can be made nonzero
simultaneously by an arbitrarily small perturbation of `c`. -/
theorem exists_perturb {ι : Type*} (Z : Finset ι) (k : ι → Fin 3 → ℝ)
    (hk : ∀ z ∈ Z, ∃ m, k z m ≠ 0) (c : Fin 3 → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s ∈ Set.Ioo 0 δ, ∀ z ∈ Z, ∑ m : Fin 3, (c m + s ^ (m.val + 1)) * k z m ≠ 0 := by
  classical
  set P : ι → Polynomial ℝ := fun z =>
    ∑ m : Fin 3, (Polynomial.C (c m) + Polynomial.X ^ (m.val + 1)) * Polynomial.C (k z m)
    with hP
  have hP0 : ∀ z ∈ Z, P z ≠ 0 := by
    intro z hz h
    obtain ⟨m, hm⟩ := hk z hz
    apply hm
    have := congrArg (fun p => p.coeff (m.val + 1)) h
    fin_cases m <;>
      simpa [hP, Fin.sum_univ_three, add_mul, Polynomial.coeff_C,
        Polynomial.coeff_X_pow, Polynomial.coeff_mul_C] using this
  have hfin : (⋃ z ∈ Z, {s : ℝ | (P z).IsRoot s}).Finite :=
    Z.finite_toSet.biUnion fun z hz => Polynomial.finite_setOfPred_isRoot (hP0 z hz)
  obtain ⟨s, hs, hsn⟩ := ((Set.Ioo_infinite hδ).sdiff hfin).nonempty
  refine ⟨s, hs, fun z hz h => hsn (Set.mem_biUnion hz ?_)⟩
  simpa [hP, Polynomial.eval_finsetSum] using h

/-- The choice of the facet vertex `i`, the sign `σ`, and the facet part of the
view direction (coefficients `c`), from the fact that every `β j < 1`. -/
theorem exists_vertex_sign (J : Finset (Fin 5)) (hJ : J.card = 4) (β : Fin 5 → ℝ)
    (hsum : ∑ j ∈ J, β j = 1) (hlt : ∀ j ∈ J, β j < 1) :
    ∃ i ∈ J, ∃ σ : ℝ, σ * σ = 1 ∧ ∃ c : Fin 5 → ℝ,
      (∀ j ∈ J.erase i, 0 < c j) ∧ (∀ j ∈ J.erase i, 0 < β j - σ * c j) ∧
      0 < 1 - ∑ j ∈ J.erase i, (β j - σ * c j) := by
  by_cases h : ∃ i ∈ J, ∀ j ∈ J.erase i, 0 < β j
  · obtain ⟨i, hi, hpos⟩ := h
    refine ⟨i, hi, 1, by ring, fun j => β j - min (β j) (1 / 4) / 2, fun j hj => ?_,
      fun j hj => ?_, ?_⟩
    · have := min_le_left (β j) (1 / 4)
      linarith [hpos j hj]
    · have := lt_min (hpos j hj) (show (0 : ℝ) < 1 / 4 by norm_num)
      linarith
    · have hle : ∑ j ∈ J.erase i, (β j - 1 * (β j - min (β j) (1 / 4) / 2)) ≤
          ∑ _j ∈ J.erase i, (1 / 8 : ℝ) :=
        Finset.sum_le_sum fun j _ => by linarith [min_le_right (β j) (1 / 4)]
      rw [Finset.sum_const, Finset.card_erase_of_mem hi, hJ] at hle
      norm_num at hle ⊢
      linarith
  · push Not at h
    obtain ⟨j0, hj0⟩ : J.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z, hz, hz0⟩ := h j0 hj0
    have hzJ := Finset.mem_of_mem_erase hz
    obtain ⟨w, hw, hw0⟩ := h z hzJ
    obtain ⟨hwz, hwJ⟩ := Finset.mem_erase.mp hw
    have h2 : ((J.erase z).erase w).card = 2 := by
      rw [Finset.card_erase_of_mem hw, Finset.card_erase_of_mem hzJ, hJ]
    obtain ⟨x, y, hxy, hxyeq⟩ := Finset.card_eq_two.mp h2
    have hx : x ∈ (J.erase z).erase w := by rw [hxyeq]; simp
    have hy : y ∈ (J.erase z).erase w := by rw [hxyeq]; simp
    simp only [Finset.mem_erase] at hx hy
    obtain ⟨hxw, hxz, hxJ⟩ := hx
    obtain ⟨hyw, hyz, hyJ⟩ := hy
    have herase : J.erase x = {y, z, w} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · exact Finset.mem_erase.mpr ⟨hxy.symm, hyJ⟩
        · exact Finset.mem_erase.mpr ⟨hxz.symm, hzJ⟩
        · exact Finset.mem_erase.mpr ⟨hxw.symm, hwJ⟩
      · rw [Finset.card_erase_of_mem hxJ, hJ,
          Finset.card_eq_three.mpr ⟨y, z, w, hyz, hyw, hwz.symm, rfl⟩]
    set e := (1 - β y) / 4 with he
    have he0 : 0 < e := by have := hlt y hyJ; rw [he]; linarith
    set π : Fin 5 → ℝ := fun j => if j = y then β y + e else e with hπ
    have hπy : π y = β y + e := by simp [hπ]
    have hπz : π z = e := by simp [hπ, Ne.symm hyz]
    have hπw : π w = e := by simp [hπ, Ne.symm hyw]
    have hc : ∀ j ∈ J.erase x, 0 < π j - β j ∧ 0 < π j := by
      intro j hj
      rw [herase] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · rw [hπy]
        refine ⟨by linarith, ?_⟩
        have h4 : ∑ k ∈ J, β k = β x + β j + β z + β w := by
          rw [← Finset.add_sum_erase J β hxJ, herase, Finset.sum_insert (by simp [hyz, hyw]),
            Finset.sum_insert (by simp [hwz.symm]), Finset.sum_singleton]
          ring
        have := hlt x hxJ
        linarith
      · rw [hπz]; exact ⟨by linarith, he0⟩
      · rw [hπw]; exact ⟨by linarith, he0⟩
    refine ⟨x, hxJ, -1, by ring, fun j => π j - β j, fun j hj => (hc j hj).1,
      fun j hj => by have := (hc j hj).2; linarith, ?_⟩
    have hs : ∑ j ∈ J.erase x, (β j - -1 * (π j - β j)) = β y + 3 * e := by
      rw [Finset.sum_congr rfl (g := π) (fun j _ => by ring), herase,
        Finset.sum_insert (by simp [hyz, hyw]), Finset.sum_insert (by simp [hwz.symm]),
        Finset.sum_singleton]
      change π y + (π z + π w) = _
      rw [hπy, hπz, hπw]
      ring
    rw [hs]
    linarith

/-- **Every 4-simplex is Rupert.** -/
theorem isRupert_of_simplex4 (V : Finset E4) (hcard : V.card = 5)
    (hsolid : (interior (convexHull ℝ (V : Set E4))).Nonempty) :
    IsRupertND (n := 3) V := by
  classical
  -- the vertices, as an affine basis
  set v : Fin 5 → E4 := fun k => (V.equivFinOfCardEq hcard).symm k with hv
  have hrange : Set.range v = (V : Set E4) := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩; exact ((V.equivFinOfCardEq hcard).symm k).2
    · intro hx
      exact ⟨V.equivFinOfCardEq hcard ⟨x, hx⟩, by simp [hv]⟩
  have htot : affineSpan ℝ (Set.range v) = ⊤ := by
    rw [hrange]; exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mp hsolid
  have hind : AffineIndependent ℝ v := by
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ v (n := 4) (by simp),
      ← direction_affineSpan, htot, AffineSubspace.direction_top, finrank_top,
      finrank_euclideanSpace_fin]
  set b : AffineBasis (Fin 5) ℝ E4 := ⟨v, hind, htot⟩ with hb
  have hbv : ∀ k, b k = v k := fun _ => rfl
  -- gradients of the barycentric coordinates
  set G : Fin 5 → E4 := fun k =>
    (InnerProductSpace.toDual ℝ E4).symm (LinearMap.toContinuousLinearMap (b.coord k).linear)
    with hGdef
  have hGlin : ∀ k x, ⟪G k, x⟫ = (b.coord k).linear x := by
    intro k x
    rw [hGdef]
    exact InnerProductSpace.toDual_symm_apply
  have hGco : ∀ k x, ⟪G k, x⟫ = b.coord k (x + v 0) - b.coord k (v 0) := by
    intro k x
    rw [hGlin]
    have := (b.coord k).linear_apply_vsub (x + v 0) (v 0)
    simpa using this
  have hG : ∀ k l m, ⟪G k, v l - v m⟫ =
      (if k = l then (1 : ℝ) else 0) - (if k = m then 1 else 0) := by
    intro k l m
    rw [hGlin, ← vsub_eq_sub, (b.coord k).linear_apply_vsub, ← hbv, ← hbv, b.coord_apply,
      b.coord_apply, vsub_eq_sub]
  have hGsum : ∑ k, G k = 0 := by
    apply ext_inner_right ℝ
    intro x
    rw [sum_inner, inner_zero_left]
    simp only [hGco, Finset.sum_sub_distrib, b.sum_coord_apply_eq_one, sub_self]
  have hrec : ∀ x : E4, ∑ k, ⟪G k, x⟫ • v k = x := by
    intro x
    simp only [hGco, sub_smul, Finset.sum_sub_distrib]
    have h1 := b.linear_combination_coord_eq_self (x + v 0)
    have h2 := b.linear_combination_coord_eq_self (v 0)
    simp only [hbv] at h1 h2
    rw [h1, h2, add_sub_cancel_right]
  have hGs : ∀ x : E4, ∑ k, ⟪G k, x⟫ = 0 := by
    intro x
    rw [← sum_inner, hGsum, inner_zero_left]
  -- the apex
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 5))
    (fun k => ‖G k‖) ⟨0, by simp⟩
  set J : Finset (Fin 5) := Finset.univ.erase a with hJdef
  have hJ : J.card = 4 := by simp [hJdef]
  have hJa : ∀ j ∈ J, j ≠ a := fun j hj => (Finset.mem_erase.mp hj).1
  have hother : ∀ j : Fin 5, ∃ m, m ≠ a ∧ m ≠ j := by
    intro j
    obtain ⟨m, hm⟩ : ((Finset.univ.erase a).erase j).Nonempty := by
      apply Finset.card_pos.mp
      have := Finset.pred_card_le_card_erase (s := Finset.univ.erase a) (a := j)
      rw [← hJdef] at this ⊢
      omega
    simp only [Finset.mem_erase] at hm
    exact ⟨m, hm.2.1, hm.1⟩
  have hGa : G a ≠ 0 := by
    intro h
    obtain ⟨m, hm, -⟩ := hother a
    have := hG a a m
    rw [h, inner_zero_left, ite_eq_left rfl, ite_eq_right hm.symm] at this
    norm_num at this
  set q2 : ℝ := ‖G a‖ ^ 2 with hq2
  have hq : 0 < q2 := by have := norm_pos_iff.mpr hGa; positivity
  set N : E4 := q2⁻¹ • G a with hNdef
  have hNedge : ∀ j ∈ J, ∀ k ∈ J, ⟪N, v j - v k⟫ = 0 := by
    intro j hj k hk
    rw [hNdef, real_inner_smul_left, hG, ite_eq_right (hJa j hj).symm, ite_eq_right (hJa k hk).symm,
      sub_self, mul_zero]
  have hNN : ⟪N, N⟫ = q2⁻¹ := by
    rw [hNdef, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hq2]
    field_simp
  set β : Fin 5 → ℝ := fun j => -(⟪G j, N⟫) with hβ
  have hGaN : ⟪G a, N⟫ = 1 := by
    rw [hNdef, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hq2, inv_mul_cancel₀ hq.ne']
  have hβsum : ∑ j ∈ J, β j = 1 := by
    have h := hGs N
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← hJdef, hGaN] at h
    simp only [hβ, Finset.sum_neg_distrib]
    linarith
  have hapex : v a = N + ∑ j ∈ J, β j • v j := by
    have h := hrec N
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← hJdef, hGaN, one_smul] at h
    simp only [hβ, neg_smul, Finset.sum_neg_distrib]
    rw [eq_add_neg_iff_add_eq]
    exact h
  have hβlt : ∀ j ∈ J, β j < 1 := by
    intro j hj
    by_contra hge
    push Not at hge
    have h1 : q2 ≤ -⟪G j, G a⟫ := by
      have : β j = q2⁻¹ * -⟪G j, G a⟫ := by
        simp only [hβ, hNdef, real_inner_smul_right]; ring
      rw [this, inv_mul_eq_div, le_div_iff₀ hq] at hge
      linarith
    have h2 : ‖G j‖ ^ 2 ≤ q2 := by
      rw [hq2]; exact pow_le_pow_left₀ (norm_nonneg _) (ha j (Finset.mem_univ _)) 2
    have h3 : ‖G j + G a‖ ^ 2 ≤ 0 := by
      rw [norm_add_sq_real, ← hq2]; linarith
    have h4 : G j + G a = 0 := by
      have := sq_nonneg ‖G j + G a‖
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h3 this))
    obtain ⟨m, hma, hmj⟩ := hother j
    have h5 := congrArg (fun y => ⟪y, v j - v m⟫) h4
    simp only [inner_add_left, inner_zero_left, hG] at h5
    rw [ite_eq_left trivial, ite_eq_right hmj.symm, ite_eq_right (hJa j hj).symm, ite_eq_right hma.symm] at h5
    norm_num at h5
  -- the facet vertex `i`, and a generic facet direction
  obtain ⟨i, hi, σ, hσ, c0, hc0, hπ0, hπi0⟩ := exists_vertex_sign J hJ β hβsum hβlt
  set T := J.erase i with hT
  have hTcard : T.card = 3 := by rw [hT, Finset.card_erase_of_mem hi, hJ]
  have hTJ : T ⊆ J := Finset.erase_subset _ _
  set w : Fin 3 → Fin 5 := fun m => (T.equivFinOfCardEq hTcard).symm m with hw
  have hwT : ∀ m, w m ∈ T := fun m => ((T.equivFinOfCardEq hTcard).symm m).2
  have hwsurj : ∀ j ∈ T, ∃ m, w m = j := fun j hj =>
    ⟨T.equivFinOfCardEq hTcard ⟨j, hj⟩, by simp [hw]⟩
  have hwinj : Function.Injective w := fun m n h =>
    (T.equivFinOfCardEq hTcard).symm.injective (Subtype.ext h)
  have hsumw : ∀ f : Fin 5 → ℝ, ∑ j ∈ T, f j = ∑ m, f (w m) := by
    intro f
    rw [← Finset.sum_coe_sort T f]
    exact (Equiv.sum_comp (T.equivFinOfCardEq hTcard).symm (fun x : T => f x)).symm
  -- the vectors that the facet direction must not be orthogonal to
  let zz : Fin 5 × Fin 5 × Fin 5 → E4 := fun t =>
    if t.1 = t.2.1 then v t.2.2 - v t.1
    else ⟪v t.1 - v t.2.1, v t.2.2 - v t.1⟫ • (v t.2.2 - v t.2.1) -
      ⟪v t.2.2 - v t.2.1, v t.2.2 - v t.1⟫ • (v t.1 - v t.2.1)
  set Z : Finset (Fin 5 × Fin 5 × Fin 5) :=
    (T ×ˢ T ×ˢ T).filter fun t => t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 with hZ
  have hvinj : Function.Injective v := hind.injective
  have hzz : ∀ t ∈ Z, ∃ m : Fin 3, ⟪v (w m) - v i, zz t⟫ ≠ 0 := by
    rintro ⟨lo, mid, hi'⟩ ht
    simp only [hZ, Finset.mem_filter, Finset.mem_product] at ht
    obtain ⟨⟨hloT, hmidT, hhiT⟩, hlohi, hmidhi⟩ := ht
    have hne : ∀ j ∈ T, i ≠ j := fun j hj => (Finset.mem_erase.mp hj).1.symm
    -- `zz` is a nonzero vector spanned by the edges from `i`
    have hz0 : zz (lo, mid, hi') ≠ 0 := by
      simp only [zz]
      split
      · exact sub_ne_zero.mpr fun h => hlohi (hvinj h).symm
      · rename_i hlomid
        intro h
        have h1 := congrArg (fun y => ⟪G lo, y⟫) h
        have h2 := congrArg (fun y => ⟪G hi', y⟫) h
        simp only [inner_sub_right (G _) (_ • _), real_inner_smul_right, hG,
          inner_zero_right, ite_eq_right hlohi, ite_eq_right hlomid, ite_eq_right (Ne.symm hlohi),
          ite_eq_right (Ne.symm hmidhi), ite_eq_left] at h1 h2
        have h3 : ⟪v hi' - v lo, v hi' - v lo⟫ = 0 := by
          have e : v hi' - v lo = (v hi' - v mid) - (v lo - v mid) := by abel
          nth_rewrite 1 [e]
          rw [inner_sub_left]
          linarith
        exact hlohi (hvinj (sub_eq_zero.mp (inner_self_eq_zero.mp h3))).symm
    have hspan : zz (lo, mid, hi') ∈
        Submodule.span ℝ (Set.range fun m => v (w m) - v i) := by
      have hmem : ∀ j ∈ T, v j - v i ∈
          Submodule.span ℝ (Set.range fun m => v (w m) - v i) := by
        intro j hj
        obtain ⟨m, rfl⟩ := hwsurj j hj
        exact Submodule.subset_span ⟨m, rfl⟩
      have hmem2 : ∀ j ∈ T, ∀ k ∈ T, v j - v k ∈
          Submodule.span ℝ (Set.range fun m => v (w m) - v i) := by
        intro j hj k hk
        have := sub_mem (hmem j hj) (hmem k hk)
        rwa [sub_sub_sub_cancel_right] at this
      simp only [zz]
      split
      · exact hmem2 _ hhiT _ hloT
      · exact sub_mem (Submodule.smul_mem _ _ (hmem2 _ hhiT _ hmidT))
          (Submodule.smul_mem _ _ (hmem2 _ hloT _ hmidT))
    by_contra hall
    push Not at hall
    apply hz0
    have : Submodule.span ℝ (Set.range fun m => v (w m) - v i) ≤
        (ℝ ∙ zz (lo, mid, hi'))ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact hall m
    exact inner_self_eq_zero.mp
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (this hspan))
  -- perturb the facet direction
  have hopen : ∀ᶠ s in 𝓝 (0 : ℝ),
      (∀ m : Fin 3, 0 < c0 (w m) + s ^ (m.val + 1)) ∧
      (∀ m : Fin 3, 0 < β (w m) - σ * (c0 (w m) + s ^ (m.val + 1))) ∧
      0 < 1 - ∑ m : Fin 3, (β (w m) - σ * (c0 (w m) + s ^ (m.val + 1))) := by
    have hcont : ∀ m : Fin 3, Continuous fun s : ℝ => c0 (w m) + s ^ (m.val + 1) :=
      fun m => by fun_prop
    have h0 : ∀ m : Fin 3, c0 (w m) + (0 : ℝ) ^ (m.val + 1) = c0 (w m) := by simp
    refine (eventually_all.mpr fun m => ?_).and ((eventually_all.mpr fun m => ?_).and ?_)
    · exact (hcont m).continuousAt.eventually (lt_mem_nhds (by simpa using hc0 _ (hwT m)))
    · refine (continuous_const.sub (continuous_const.mul (hcont m))).continuousAt.eventually
        (lt_mem_nhds ?_)
      simpa using hπ0 _ (hwT m)
    · have : Continuous fun s : ℝ =>
          1 - ∑ m : Fin 3, (β (w m) - σ * (c0 (w m) + s ^ (m.val + 1))) := by fun_prop
      refine this.continuousAt.eventually (lt_mem_nhds ?_)
      simp only [h0]
      rw [← hsumw fun j => β j - σ * c0 j]
      exact hπi0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hopen
  obtain ⟨s, hs, hgen⟩ := exists_perturb Z (fun t m => ⟪v (w m) - v i, zz t⟫) hzz
    (fun m => c0 (w m)) hδ
  obtain ⟨hcpos, hπpos, hπipos⟩ := hball (y := s) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2)
  -- the final coefficients
  set c : Fin 5 → ℝ := fun j => if h : j ∈ T then
    c0 j + s ^ (((T.equivFinOfCardEq hTcard) ⟨j, h⟩).val + 1) else 0 with hc
  have hcw : ∀ m, c (w m) = c0 (w m) + s ^ (m.val + 1) := by
    intro m
    simp only [hc, dite_eq_left (hwT m)]
    congr
    simp [hw]
  have hcT : ∀ j ∈ T, 0 < c j ∧ 0 < β j - σ * c j := by
    intro j hj
    obtain ⟨m, rfl⟩ := hwsurj j hj
    rw [hcw]
    exact ⟨hcpos m, hπpos m⟩
  set π : Fin 5 → ℝ := fun j =>
    if j = i then 1 - ∑ k ∈ T, (β k - σ * c k) else β j - σ * c j with hπ
  have hπT : ∀ j ∈ T, π j = β j - σ * c j := fun j hj => by
    simp only [hπ, ite_eq_right (Finset.mem_erase.mp hj).1]
  have hπpos' : ∀ j ∈ J, 0 < π j := by
    intro j hj
    by_cases h : j = i
    · simp only [hπ, ite_eq_left h]
      rw [hsumw]
      simp only [hcw]
      exact hπipos
    · have hjT : j ∈ T := Finset.mem_erase.mpr ⟨h, hj⟩
      rw [hπT j hjT]; exact (hcT j hjT).2
  have hπsum : ∑ j ∈ J, π j = 1 := by
    rw [← Finset.add_sum_erase J π hi, ← hT, Finset.sum_congr rfl hπT]
    simp only [hπ, ite_eq_left]
    ring
  set d : E4 := ∑ j ∈ T, c j • (v j - v i) with hd
  set u : E4 := v a - ∑ j ∈ J, π j • v j with hu
  have huN : u = N + σ • d := by
    have h1 : ∑ j ∈ J, (β j - π j) • v j = σ • d := by
      have h0 : ∑ j ∈ J, (β j - π j) = 0 := by
        rw [Finset.sum_sub_distrib, hβsum, hπsum, sub_self]
      have h2 : ∑ j ∈ J, (β j - π j) • v j = ∑ j ∈ J, (β j - π j) • (v j - v i) := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        rw [← Finset.sum_sub_distrib, h0, zero_smul, sub_zero]
      rw [h2, ← Finset.add_sum_erase J _ hi, ← hT, sub_self, smul_zero, zero_add, hd,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hπT j hj, smul_smul]
      congr 1
      ring
    rw [hu, hapex, ← h1]
    simp only [sub_smul, Finset.sum_sub_distrib]
    abel
  have huedge : ∀ j ∈ J, ∀ k ∈ J, ⟪u, v j - v k⟫ = σ * ⟪d, v j - v k⟫ := by
    intro j hj k hk
    rw [huN, inner_add_left, hNedge j hj k hk, zero_add, real_inner_smul_left]
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  have hdz : ∀ t ∈ Z, ⟪d, zz t⟫ ≠ 0 := by
    intro t ht
    have : ⟪d, zz t⟫ = ∑ m : Fin 3, (c0 (w m) + s ^ (m.val + 1)) * ⟪v (w m) - v i, zz t⟫ := by
      rw [hd, sum_inner]
      simp only [real_inner_smul_left]
      rw [hsumw fun j => c j * ⟪v j - v i, zz t⟫]
      simp only [hcw]
    rw [this]
    exact hgen t ht
  -- heights of the three other facet vertices
  have hheight : ∀ j ∈ T, ∀ k ∈ T, j ≠ k → ⟪u, v j⟫ ≠ ⟪u, v k⟫ := by
    intro j hj k hk hjk h
    have ht : (k, k, j) ∈ Z := by
      simp only [hZ, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hk, hk, hj⟩, hjk.symm, hjk.symm⟩
    have h1 := hdz _ ht
    simp only [zz, ite_eq_left] at h1
    have h2 := huedge j (hTJ hj) k (hTJ hk)
    rw [inner_sub_right, h, sub_self] at h2
    exact h1 ((mul_eq_zero.mp h2.symm).resolve_left hσ0)
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨lo, hlo, hlomin⟩ := Finset.exists_min_image T (fun j => ⟪u, v j⟫) hTne
  obtain ⟨hi', hhi, hhimax⟩ := Finset.exists_max_image T (fun j => ⟪u, v j⟫) hTne
  have hlohi : lo ≠ hi' := by
    intro h
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
    apply hheight x hx y hy hxy
    have h1 := hlomin x hx
    have h2 := hhimax x hx
    have h3 := hlomin y hy
    have h4 := hhimax y hy
    rw [← h] at h2 h4
    linarith
  have hhiE : hi' ∈ T.erase lo := Finset.mem_erase.mpr ⟨hlohi.symm, hhi⟩
  obtain ⟨mid, hmidE⟩ : ((T.erase lo).erase hi').Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hhiE, Finset.card_erase_of_mem hlo]
    omega
  obtain ⟨hmidhi, hmidE'⟩ := Finset.mem_erase.mp hmidE
  obtain ⟨hmidlo, hmid⟩ := Finset.mem_erase.mp hmidE'
  have hTeq : ∀ j ∈ T, j = lo ∨ j = mid ∨ j = hi' := by
    intro j hj
    by_contra h
    push Not at h
    have h4 : ({j, lo, mid, hi'} : Finset (Fin 5)) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card h4
    rw [Finset.card_insert_of_notMem (by simp [h.1, h.2.1, h.2.2]),
      Finset.card_insert_of_notMem (by simp [hmidlo.symm, hlohi]),
      Finset.card_pair hmidhi, hTcard] at this
    omega
  set f : E4 := v lo - v mid with hf
  set g : E4 := v hi' - v mid with hg
  set α : ℝ := -⟪u, f⟫ with hα
  set γ : ℝ := ⟪u, g⟫ with hγ
  have hαpos : 0 < α := by
    have h := lt_of_le_of_ne (hlomin mid hmid) (hheight lo hlo mid hmid hmidlo.symm)
    rw [hα, hf, inner_sub_right]; linarith
  have hγpos : 0 < γ := by
    have h := lt_of_le_of_ne (hhimax mid hmid) (hheight mid hmid hi' hhi hmidhi)
    rw [hγ, hg, inner_sub_right]; linarith
  set t : E4 := γ • f + α • g with ht
  have hut : ⟪u, t⟫ = 0 := by
    rw [ht, inner_add_right, real_inner_smul_right, real_inner_smul_right, hα, hγ]; ring
  set κ : ℝ := ⟪t, g - f⟫ with hκ
  have hκ0 : κ ≠ 0 := by
    have hZt : (lo, mid, hi') ∈ Z := by
      simp only [hZ, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hlo, hmid, hhi⟩, hlohi, hmidhi⟩
    have hgf : g - f = v hi' - v lo := by rw [hf, hg]; abel
    have hz : zz (lo, mid, hi') = ⟪f, g - f⟫ • g - ⟪g, g - f⟫ • f := by
      simp only [zz, ite_eq_right hmidlo.symm, hgf, ← hf, ← hg]
    have h1 : κ = ⟪u, zz (lo, mid, hi')⟫ := by
      rw [hκ, ht, inner_add_left, real_inner_smul_left, real_inner_smul_left, hz,
        inner_sub_right u (⟪f, g - f⟫ • g), real_inner_smul_right u g,
        real_inner_smul_right u f, hα, hγ]
      ring
    have h2 : ⟪u, zz (lo, mid, hi')⟫ = σ * ⟪d, zz (lo, mid, hi')⟫ := by
      rw [hz]
      simp only [inner_sub_right u, inner_sub_right d, real_inner_smul_right]
      rw [hf, hg, huedge _ (hTJ hhi) _ (hTJ hmid), huedge _ (hTJ hlo) _ (hTJ hmid)]
      ring
    rw [h1, h2]
    exact mul_ne_zero hσ0 (hdz _ hZt)
  -- inward velocities at `lo`, `mid`, `hi` satisfying the compatibility equation
  set V0 : Fin 5 → E4 := fun x => ∑ k ∈ J, (v k - v x) with hV0
  set Δ : ℝ := ⟪t, γ • (V0 lo - V0 mid) + α • (V0 hi' - V0 mid)⟫ with hΔ
  obtain ⟨M1, M2, hM1, hM2, hM⟩ : ∃ M1 M2 : ℝ, 0 ≤ M1 ∧ 0 ≤ M2 ∧
      Δ + (γ * M1 - α * M2) * κ = 0 := by
    rcases le_total 0 (-Δ / κ) with h | h
    · refine ⟨-Δ / κ / γ, 0, div_nonneg h hγpos.le, le_rfl, ?_⟩
      field_simp
      ring
    · refine ⟨0, -(-Δ / κ) / α, le_rfl, div_nonneg (neg_nonneg.mpr h) hαpos.le, ?_⟩
      field_simp
      ring
  set extra : Fin 5 → Fin 5 → ℝ := fun x k =>
    (if x = lo ∧ k = hi' then M1 else 0) + (if x = hi' ∧ k = lo then M2 else 0) with hextra
  set rate : Fin 5 → Fin 5 → ℝ := fun x k => 1 + extra x k with hrate
  have hratepos : ∀ x k, 0 < rate x k := by
    intro x k
    have : 0 ≤ extra x k := by
      simp only [hextra]
      apply add_nonneg <;> split <;> first | assumption | exact le_rfl
    simp only [hrate]; linarith
  set W : Fin 5 → E4 := fun x => ∑ k ∈ J, rate x k • (v k - v x) with hW
  have hWx : ∀ x, W x = V0 x + ∑ k ∈ J, extra x k • (v k - v x) := by
    intro x
    simp only [hW, hV0, hrate, add_smul, one_smul, Finset.sum_add_distrib]
  have hWlo : W lo = V0 lo + M1 • (g - f) := by
    rw [hWx]
    congr 1
    rw [Finset.sum_eq_single hi']
    · simp only [hextra, true_and, ite_eq_left, hlohi, false_and, ite_false, add_zero]
      rw [hf, hg]; congr 1; abel
    · intro k _ hk
      simp [hextra, hk, hlohi]
    · exact fun h => absurd (hTJ hhi) h
  have hWmid : W mid = V0 mid := by
    rw [hWx, add_eq_left]
    exact Finset.sum_eq_zero fun k _ => by simp [hextra, hmidlo, hmidhi]
  have hWhi : W hi' = V0 hi' - M2 • (g - f) := by
    rw [hWx, sub_eq_add_neg]
    congr 1
    rw [Finset.sum_eq_single lo]
    · simp only [hextra, hlohi.symm, false_and, ite_false, zero_add, and_self, ite_eq_left]
      rw [hf, hg, ← smul_neg]; congr 1; abel
    · intro k _ hk
      simp [hextra, hk, hlohi.symm]
    · exact fun h => absurd (hTJ hlo) h
  set D1 : E4 := W lo - W mid with hD1
  set D2 : E4 := W hi' - W mid with hD2
  have hcompat : ⟪t, γ • D1 + α • D2⟫ = 0 := by
    have : γ • D1 + α • D2 = (γ • (V0 lo - V0 mid) + α • (V0 hi' - V0 mid)) +
        (γ * M1 - α * M2) • (g - f) := by
      rw [hD1, hD2, hWlo, hWmid, hWhi]; module
    rw [this, inner_add_right, real_inner_smul_right, ← hΔ, ← hκ]
    exact hM
  set s1 : ℝ := ⟪f, D1⟫ / α with hs1
  set s2 : ℝ := -⟪g, D2⟫ / γ with hs2
  set X : E4 := D1 + s1 • u with hX
  set Y : E4 := D2 + s2 • u with hY
  have hfX : ⟪f, X⟫ = 0 := by
    have : ⟪f, u⟫ = -α := by rw [real_inner_comm, hα, neg_neg]
    rw [hX, inner_add_right, real_inner_smul_right, this, hs1]
    field_simp
    ring
  have hgY : ⟪g, Y⟫ = 0 := by
    have : ⟪g, u⟫ = γ := by rw [real_inner_comm, hγ]
    rw [hY, inner_add_right, real_inner_smul_right, this, hs2]
    field_simp
    ring
  have hfYgX : ⟪f, Y⟫ + ⟪g, X⟫ = 0 := by
    have h1 : ⟪t, γ • X + α • Y⟫ = 0 := by
      have : γ • X + α • Y = (γ • D1 + α • D2) + (γ * s1 + α * s2) • u := by
        rw [hX, hY]; module
      rw [this, inner_add_right, real_inner_smul_right, real_inner_comm u t, hut, mul_zero,
        add_zero, hcompat]
    rw [ht] at h1
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hfX, hgY, mul_zero, zero_add, add_zero] at h1
    have : α * γ * (⟪f, Y⟫ + ⟪g, X⟫) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left (mul_pos hαpos hγpos).ne'
  -- the motion of `lo`, `mid`, `hi`
  set A1 : E4 →ₗ[ℝ] E4 := wedge X (G lo) + wedge Y (G hi') + ⟪f, Y⟫ • wedge (G hi') (G lo)
    with hA1
  have hA1s : IsSkew A1 :=
    ((isSkew_wedge _ _).add (isSkew_wedge _ _)).add ((isSkew_wedge _ _).smul _)
  have hGlof : ⟪G lo, f⟫ = 1 := by rw [hf, hG, ite_eq_left rfl, ite_eq_right hmidlo.symm, sub_zero]
  have hGlog : ⟪G lo, g⟫ = 0 := by
    rw [hg, hG, ite_eq_right hlohi, ite_eq_right hmidlo.symm, sub_zero]
  have hGhif : ⟪G hi', f⟫ = 0 := by
    rw [hf, hG, ite_eq_right hlohi.symm, ite_eq_right hmidhi.symm, sub_zero]
  have hGhig : ⟪G hi', g⟫ = 1 := by rw [hg, hG, ite_eq_left rfl, ite_eq_right hmidhi.symm, sub_zero]
  have hA1f : A1 f = X := by
    simp only [hA1, LinearMap.add_apply, LinearMap.smul_apply, wedge_apply, hGlof, hGhif,
      real_inner_comm f X, real_inner_comm f Y, hfX]
    module
  have hA1g : A1 g = Y := by
    have h : ⟪g, X⟫ = -⟪f, Y⟫ := by linarith
    simp only [hA1, LinearMap.add_apply, LinearMap.smul_apply, wedge_apply, hGlog, hGhig,
      real_inner_comm g X, real_inner_comm g Y, hgY, h]
    module
  set τ1 : E4 := W mid - A1 (v mid) with hτ1
  have hmove : ∀ j ∈ T, ∃ s' : ℝ, A1 (v j) + τ1 - s' • u = W j := by
    intro j hj
    have hrw : ∀ x, A1 (v x) + τ1 = A1 (v x - v mid) + W mid := by
      intro x; rw [hτ1, map_sub]; abel
    rcases hTeq j hj with rfl | rfl | rfl
    · refine ⟨s1, ?_⟩
      rw [hrw, ← hf, hA1f, hX, hD1]; abel
    · refine ⟨0, ?_⟩
      rw [hrw, sub_self, map_zero, zero_add, zero_smul, sub_zero]
    · refine ⟨s2, ?_⟩
      rw [hrw, ← hg, hA1g, hY, hD2]; abel
  -- the motion of `i`
  set A0 : E4 →ₗ[ℝ] E4 := σ • wedge (G i) N with hA0
  have hA0s : IsSkew A0 := (isSkew_wedge _ _).smul _
  set τ0 : E4 := -A0 (v i) - σ • N with hτ0
  have hA0T : ∀ j ∈ T, A0 (v j) + τ0 = 0 := by
    intro j hj
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have h : A0 (v j - v i) = σ • N := by
      simp only [hA0, LinearMap.smul_apply, wedge_apply, hNedge j (hTJ hj) i hi, hG,
        ite_eq_right hij, ite_eq_left]
      module
    rw [hτ0, ← h, map_sub]; abel
  have hA0i : A0 (v i) + τ0 = d - σ • u := by
    have hN : N = u - σ • d := by rw [huN]; abel
    rw [hτ0, hN, smul_sub, smul_smul, hσ, one_smul]
    abel
  set Wi : E4 := A1 (v i) + τ1 with hWi
  have hdecomp : Wi = ∑ k ∈ J, (⟪G k, Wi⟫ + ⟪G a, Wi⟫ * π k) • (v k - v i) +
      ⟪G a, Wi⟫ • u := by
    have h1 : ∑ k, ⟪G k, Wi⟫ • (v k - v i) = Wi := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hGs, zero_smul,
        sub_zero, hrec]
    have h2 : v a - v i = u + ∑ k ∈ J, π k • (v k - v i) := by
      simp only [hu, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hπsum, one_smul]
      abel
    conv_lhs => rw [← h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← hJdef, h2]
    simp only [add_smul, Finset.sum_add_distrib, mul_smul, smul_add, Finset.smul_sum]
    abel
  -- a small multiple of the second motion
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k ∈ T,
      0 < c k + ε * (⟪G k, Wi⟫ + ⟪G a, Wi⟫ * π k) := by
    rw [eventually_all_finset]
    intro k hk
    refine nhdsWithin_le_nhds ?_
    have : Continuous fun ε : ℝ => c k + ε * (⟪G k, Wi⟫ + ⟪G a, Wi⟫ * π k) := by fun_prop
    exact this.continuousAt.eventually (lt_mem_nhds (by simpa using (hcT k hk).1))
  obtain ⟨ε, hε, hε0⟩ := (hsmall.and self_mem_nhdsWithin).exists
  replace hε0 : (0 : ℝ) < ε := hε0
  set A : E4 →ₗ[ℝ] E4 := A0 + ε • A1 with hA
  set τ : E4 := τ0 + ε • τ1 with hτ
  have hAx : ∀ x, A (v x) + τ = (A0 (v x) + τ0) + ε • (A1 (v x) + τ1) := by
    intro x
    simp only [hA, hτ, LinearMap.add_apply, LinearMap.smul_apply]
    module
  have hinward : ∀ x ∈ J, ∃ s' : ℝ, ∃ r : Fin 5 → ℝ, (∀ k ∈ J, 0 < r k) ∧
      A (v x) + τ - s' • u = ∑ k ∈ J, r k • (v k - v x) := by
    intro x hx
    by_cases hxi : x = i
    · subst hxi
      refine ⟨-σ + ε * ⟪G a, Wi⟫,
        fun k => if k = x then 1 else c k + ε * (⟪G k, Wi⟫ + ⟪G a, Wi⟫ * π k),
        fun k hk => ?_, ?_⟩
      · dsimp only
        split
        · exact one_pos
        · rename_i h
          exact hε k (Finset.mem_erase.mpr ⟨h, hk⟩)
      · have h1 : ∑ k ∈ J, (if k = x then (1 : ℝ) else
              c k + ε * (⟪G k, Wi⟫ + ⟪G a, Wi⟫ * π k)) • (v k - v x) =
            d + ε • ∑ k ∈ J, (⟪G k, Wi⟫ + ⟪G a, Wi⟫ * π k) • (v k - v x) := by
          rw [← Finset.add_sum_erase J _ hx, ← Finset.add_sum_erase J (fun k =>
            (⟪G k, Wi⟫ + ⟪G a, Wi⟫ * π k) • (v k - v x)) hx, ← hT]
          simp only [sub_self, smul_zero, zero_add]
          rw [hd, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [ite_eq_right (Finset.mem_erase.mp hk).1, add_smul, mul_smul]
        rw [h1, hAx, hA0i, ← hWi]
        linear_combination (norm := module) ε • hdecomp
    · have hxT : x ∈ T := Finset.mem_erase.mpr ⟨hxi, hx⟩
      obtain ⟨s', hs'⟩ := hmove x hxT
      refine ⟨ε * s', fun k => ε * rate x k, fun k _ => mul_pos hε0 (hratepos x k), ?_⟩
      have h1 : ∑ k ∈ J, (ε * rate x k) • (v k - v x) = ε • W x := by
        simp only [hW, Finset.smul_sum, mul_smul]
      rw [h1, hAx, hA0T x hxT, zero_add, ← hs']
      module
  -- the view along `u`
  have hNu : ⟪N, u⟫ = q2⁻¹ := by
    have h : ⟪N, d⟫ = 0 := by
      rw [hd, inner_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [real_inner_smul_right, hNedge j (hTJ hj) i hi, mul_zero]
    rw [huN, inner_add_right, real_inner_smul_right N d, h, mul_zero, add_zero, hNN]
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, inner_zero_right] at hNu
    exact (inv_pos.mpr hq).ne hNu
  obtain ⟨R, hR, hRu, hRker⟩ := exists_view u hu0
  set L : E4 →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := proj (n := 3) ∘ₗ R.toEuclideanLin with hL
  have hLu : L u = 0 := hRu
  -- the shadows of the facet vertices form an affine basis of the screen
  set y : J → EuclideanSpace ℝ (Fin 3) := fun j => L (v j) with hy
  have hyind : AffineIndependent ℝ y := by
    rw [affineIndependent_iff]
    intro S μ hμ0 hμ j hj
    have hker : L (∑ k ∈ S, μ k • v k) = 0 := by
      rw [map_sum]
      simp only [map_smul]
      exact hμ
    obtain ⟨cc, hcc⟩ := hRker _ hker
    have hN0 : ⟪N, ∑ k ∈ S, μ k • v k⟫ = 0 := by
      have h : ∑ k ∈ S, μ k • v k = ∑ k ∈ S, μ k • (v k - v i) := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hμ0, zero_smul,
          sub_zero]
      rw [h, inner_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [real_inner_smul_right, hNedge k k.2 i hi, mul_zero]
    have hcc0 : cc = 0 := by
      rw [hcc, real_inner_smul_right, hNu] at hN0
      exact (mul_eq_zero.mp hN0).resolve_right (inv_pos.mpr hq).ne'
    rw [hcc0, zero_smul] at hcc
    exact (affineIndependent_iff.mp (hind.comp_embedding
      (Function.Embedding.subtype (· ∈ J)))) S μ hμ0 hcc j hj
  have hytot : affineSpan ℝ (Set.range y) = ⊤ := by
    rw [AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one hyind,
      finrank_euclideanSpace_fin,
      Fintype.card_coe, hJ]
  set yb : AffineBasis J ℝ (EuclideanSpace ℝ (Fin 3)) := ⟨y, hyind, hytot⟩ with hyb
  set S := (fun p => proj (n := 3) (R.toEuclideanLin p)) '' convexHull ℝ (V : Set E4) with hS
  have hSL : S = L '' convexHull ℝ (V : Set E4) := rfl
  have hsub : convexHull ℝ (Set.range y) ⊆ S := by
    rw [hSL, L.image_convexHull]
    apply convexHull_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨v j, by rw [← hrange]; exact ⟨j, rfl⟩, rfl⟩
  have hint : ∀ μ : Fin 5 → ℝ, (∀ k ∈ J, 0 < μ k) → ∑ k ∈ J, μ k = 1 →
      L (∑ k ∈ J, μ k • v k) ∈ interior S := by
    intro μ hμ hμ1
    apply interior_mono hsub
    change _ ∈ interior (convexHull ℝ (Set.range yb))
    rw [yb.interior_convexHull]
    intro j
    have hsum1 : ∑ k : J, μ k = 1 := by rw [Finset.sum_coe_sort J μ]; exact hμ1
    have hcomb : L (∑ k ∈ J, μ k • v k) =
        Finset.univ.affineCombination ℝ yb (fun k : J => μ k) := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum1, map_sum,
        ← Finset.sum_coe_sort J]
      simp only [map_smul]
      rfl
    rw [hcomb, yb.coord_apply_combination_of_mem (Finset.mem_univ j) hsum1]
    exact hμ j j.2
  -- assemble
  set Am : Matrix (Fin 4) (Fin 4) ℝ := Matrix.toEuclideanLin.symm A with hAm
  have hAmA : ∀ z, Am.toEuclideanLin z = A z := by
    intro z; rw [hAm, LinearEquiv.apply_symm_apply]
  have hAskew : IsSkew A := hA0s.add (hA1s.smul ε)
  have hAmt : Amᵀ = -Am := by
    have hent : ∀ k l : Fin 4, Am k l =
        ⟪EuclideanSpace.single k (1 : ℝ), A (EuclideanSpace.single l 1)⟫ := by
      intro k l
      rw [← hAmA, EuclideanSpace.inner_single_left]
      simp [Matrix.toLpLin_apply]
    ext k l
    rw [Matrix.transpose_apply, Matrix.neg_apply, hent, hent, real_inner_comm, hAskew]
  have hRorth : Rᵀ * R = 1 := by
    have h := (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
    exact (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp h
  set A' := R * Am * Rᵀ with hA'
  have hA't : A'ᵀ = -A' := by
    rw [hA', Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hAmt]
    simp [Matrix.mul_assoc]
  have hA'R : ∀ z : E4, A'.toEuclideanLin (R.toEuclideanLin z) = R.toEuclideanLin (A z) := by
    intro z
    have h : A' * R = R * Am := by
      rw [hA', Matrix.mul_assoc, hRorth, Matrix.mul_one]
    rw [← hAmA]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, h]
  apply isRupert_of_inward V R A' hR hA't (L τ)
  intro z hz
  obtain ⟨x, rfl⟩ : z ∈ Set.range v := by rw [hrange]; exact hz
  have hvel : L τ + proj (n := 3) (A'.toEuclideanLin (R.toEuclideanLin (v x))) =
      L (A (v x) + τ) := by
    rw [hA'R, map_add L (A (v x)) τ, add_comm]
    rfl
  rw [hvel]
  change ∃ ε' > (0 : ℝ), L (v x) + ε' • L (A (v x) + τ) ∈ interior S
  by_cases hxa : x = a
  · -- the apex projects into the interior
    have hLa : L (v x) = L (∑ k ∈ J, π k • v k) := by
      have h : v x = u + ∑ k ∈ J, π k • v k := by rw [hxa, hu]; abel
      rw [h, map_add, hLu, zero_add]
    have hin : L (v x) ∈ interior S := hLa ▸ hint π hπpos' hπsum
    have hev : ∀ᶠ e in 𝓝 (0 : ℝ), L (v x) + e • L (A (v x) + τ) ∈ interior S := by
      have : Continuous fun e : ℝ => L (v x) + e • L (A (v x) + τ) := by fun_prop
      exact this.continuousAt.eventually (isOpen_interior.mem_nhds (by simpa using hin))
    have hev' : ∀ᶠ e in 𝓝[>] (0 : ℝ), L (v x) + e • L (A (v x) + τ) ∈ interior S :=
      nhdsWithin_le_nhds hev
    obtain ⟨e, he, he0⟩ := (hev'.and self_mem_nhdsWithin).exists
    exact ⟨e, he0, he⟩
  · have hxJ : x ∈ J := Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ _⟩
    obtain ⟨s', r, hr, heq⟩ := hinward x hxJ
    set Sr : ℝ := ∑ k ∈ J, r k with hSr
    have hSpos : 0 < Sr := Finset.sum_pos hr ⟨x, hxJ⟩
    set e : ℝ := 1 / (2 * Sr) with he
    have he0 : 0 < e := by positivity
    have heS : e * Sr = 1 / 2 := by rw [he]; field_simp
    set μ : Fin 5 → ℝ := fun k => e * r k + if k = x then 1 / 2 else 0 with hμ
    refine ⟨e, he0, ?_⟩
    have hμpos : ∀ k ∈ J, 0 < μ k := by
      intro k hk
      have := mul_pos he0 (hr k hk)
      simp only [hμ]
      split <;> linarith
    have hμsum : ∑ k ∈ J, μ k = 1 := by
      simp only [hμ, Finset.sum_add_distrib, ← Finset.mul_sum, ← hSr, heS,
        Finset.sum_ite_eq' J x, ite_eq_left hxJ]
      norm_num
    have hpt : L (v x) + e • L (A (v x) + τ) = L (∑ k ∈ J, μ k • v k) := by
      have h1 : L (A (v x) + τ) = L (∑ k ∈ J, r k • (v k - v x)) := by
        rw [← heq, map_sub, map_smul, hLu, smul_zero, sub_zero]
      have h2 : ∑ k ∈ J, μ k • v k = v x + e • ∑ k ∈ J, r k • (v k - v x) := by
        simp only [hμ, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
          Finset.sum_ite_eq' J x, ite_eq_left hxJ, smul_sub, Finset.sum_sub_distrib,
          ← Finset.sum_smul, ← hSr, mul_smul, ← Finset.smul_sum]
        rw [smul_smul e Sr, heS]
        module
      rw [h1, h2, map_add, map_smul]
    rw [hpt]
    exact hint μ hμpos hμsum

/-- There exists a 6-vertex 4D Nopert ("Nypert"),
    namely the triangular Duopyramid. -/
theorem ExistsNypertSizeSix : ∃ (V : Finset E4),
    V.card = 6 ∧
    (interior (convexHull ℝ (V : Set E4))).Nonempty ∧
    ¬ IsRupertND (n := 3) V := by
  let vs := TriangularDuopyramid.vertices
  use vs
  let hcount : vs.card = 6 := TriangularDuopyramid.card_vertices
  let hconvex : (interior (convexHull ℝ (vs : Set E4))).Nonempty :=
    TriangularDuopyramid.solid
  let hnypert := TriangularDuopyramid.isNypert
  refine ⟨?_, ?_, ?_⟩
  · exact hcount
  · exact hconvex
  · exact hnypert

end Nopert4D
