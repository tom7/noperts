module

public import MinimalityExtra.HalfTurnBipyramid
public import MinimalityExtra.SymmetricTricapped
public import MinimalityExtra.SevenVertexTypes
public import MinimalityExtra.LocallyRupert
import MinimalityExtra.CoplanarIff
import Minimality.Crossing
public import MinimalityExtra.CappedOctahedron.Statements1

/-!
# A symmetric pentagonal bipyramid is locally Rupert

The pentagon is `01234` and the apexes are `5` and `6`. The segment between the apexes runs through the interior
(`not_edge_apexes`). So the pairs that are not edges are the diagonals of the pentagon and `56`, and a symmetry permutes
them (`table`): It maps the apexes to each other, and it turns or reflects the pentagon.

- Turns, and the exchange of the apexes alone: The pentagon is flat and perpendicular to `56` (`isLocallyRupert_of_flat`).
- Reflections that fix the apexes are mirrors (`SymmetricTricapped.isLocallyRupert_of_swap`).
- Reflections that exchange the apexes are half-turns (`isLocallyRupert_of_pairs`).
-/

@[expose] public section

namespace MinimalityExtra.SymmetricBipyramid

open scoped RealInnerProductSpace
open Finset Equiv Minimality
open MinimalityExtra.SymmetricTricapped (Face Edge convexIndependent_of_vertex smul_eq_of_perp cross_ne_zero
  midpoint_mem_interior isLocallyRupert_of_swap)
open MinimalityExtra.HalfTurn (bfs Diag edge_of_not_diag not_edge_of_diag exists_coord)

/-- The vertices of the pentagon, with labels modulo 5. -/
abbrev pt (i : Fin 5) : Fin 7 := i.castLE (by decide)

variable {x : Fin 7 → ℝ³}

theorem lin_sub (φ : ℝ³ →ᵃ[ℝ] ℝ) (y z : ℝ³) : φ.linear (y - z) = φ y - φ z := φ.linear_apply_vsub y z

/-- The faces near the vertex `i` of the pentagon. -/
theorem faces_near (i : Fin 5) : ({pt i, pt (i + 1), 5} ∈ bfs ∧ {pt i, pt (i + 4), 5} ∈ bfs ∧
    {pt (i + 1), pt (i + 2), 5} ∈ bfs ∧ {pt i, pt (i + 1), 6} ∈ bfs) ∧
    (pt (i + 4) ∉ ({pt i, pt (i + 1), 5} : Finset (Fin 7)) ∧ 6 ∉ ({pt i, pt (i + 1), 5} : Finset (Fin 7))) ∧
    (pt (i + 1) ∉ ({pt i, pt (i + 4), 5} : Finset (Fin 7)) ∧ 6 ∉ ({pt i, pt (i + 4), 5} : Finset (Fin 7))) ∧
    pt i ∉ ({pt (i + 1), pt (i + 2), 5} : Finset (Fin 7)) ∧
    (pt (i + 4) ∉ ({pt i, pt (i + 1), 6} : Finset (Fin 7)) ∧ 5 ∉ ({pt i, pt (i + 1), 6} : Finset (Fin 7))) := by
  revert i; decide

/-- The edges at an apex are not in one plane. -/
theorem det_ne_zero (H : ∀ f ∈ bfs, Face x f) (i : Fin 5) :
    Minimality.det3 (x (pt (i + 1)) - x 5) (x (pt (i + 4)) - x 5) (x (pt i) - x 5) ≠ 0 := by
  obtain ⟨⟨F1, F2, F3, -⟩, ⟨n1, -⟩, ⟨n2, -⟩, n3, -⟩ := faces_near i
  obtain ⟨φ₁, h1⟩ := H _ F1
  obtain ⟨φ₂, h2⟩ := H _ F2
  obtain ⟨φ₃, h3⟩ := H _ F3
  apply Minimality.EdgeShadow.det3_ne_zero_of_linearIndependent
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  have g1 := congrArg φ₁.linear hc
  have g2 := congrArg φ₂.linear hc
  have g3 := congrArg φ₃.linear hc
  simp only [map_add, map_smul, smul_eq_mul, map_zero, lin_sub] at g1 g2 g3
  rw [(h1 5).1 (by simp), (h1 (pt i)).1 (by simp), (h1 (pt (i + 1))).1 (by simp)] at g1
  rw [(h2 5).1 (by simp), (h2 (pt i)).1 (by simp), (h2 (pt (i + 4))).1 (by simp)] at g2
  rw [(h3 5).1 (by simp), (h3 (pt (i + 1))).1 (by simp)] at g3
  have c1 : c 1 = 0 := (mul_eq_zero.1 (by linarith : c 1 * φ₁ (x (pt (i + 4))) = 0)).resolve_right ((h1 _).2 n1).ne
  have c0 : c 0 = 0 := (mul_eq_zero.1 (by linarith : c 0 * φ₂ (x (pt (i + 1))) = 0)).resolve_right ((h2 _).2 n2).ne
  rw [c1] at g3
  have c2 : c 2 = 0 := (mul_eq_zero.1 (by linarith : c 2 * φ₃ (x (pt i)) = 0)).resolve_right ((h3 _).2 n3).ne
  intro j; fin_cases j
  exacts [c0, c1, c2]

/-- The segment between the apexes is not an edge. Take a supporting function that is zero at the apexes, and the vertex `i` of the pentagon
where it is largest. The point `6` is `5` plus a combination of the edges from `5` to `i`, `i + 1`, `i - 1`. The coefficients of the last two
are positive, and the sum of all three is more than `1`. So the function is zero at all these points. -/
theorem not_edge_apexes (H : ∀ f ∈ bfs, Face x f) : ¬ Edge x 5 6 := by
  rintro ⟨ψ, hψ, z5, z6, l, hl⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i : Fin 5 => ψ (x (pt i))
  obtain ⟨⟨F1, F2, -, F4⟩, ⟨n1, n1'⟩, ⟨n2, n2'⟩, -, n4, n4'⟩ := faces_near i
  obtain ⟨φ₁, h1⟩ := H _ F1
  obtain ⟨φ₂, h2⟩ := H _ F2
  obtain ⟨φ₄, h4⟩ := H _ F4
  obtain ⟨α, β, γ, h⟩ := exists_coord (det_ne_zero H i) (x 6 - x 5)
  have g1 := congrArg φ₁.linear h
  have g2 := congrArg φ₂.linear h
  have g4 := congrArg φ₄.linear h
  have g := congrArg ψ.linear h
  simp only [map_add, map_smul, smul_eq_mul, lin_sub] at g1 g2 g4 g
  rw [(h1 5).1 (by simp), (h1 (pt i)).1 (by simp), (h1 (pt (i + 1))).1 (by simp)] at g1
  rw [(h2 5).1 (by simp), (h2 (pt i)).1 (by simp), (h2 (pt (i + 4))).1 (by simp)] at g2
  rw [(h4 6).1 (by simp), (h4 (pt i)).1 (by simp), (h4 (pt (i + 1))).1 (by simp)] at g4
  rw [z5, z6] at g
  have m1 := (h1 _).2 n1
  have m1' := (h1 _).2 n1'
  have m2 := (h2 _).2 n2
  have m2' := (h2 _).2 n2'
  have m4 := (h4 _).2 n4
  have m4' := (h4 _).2 n4'
  have hβ : 0 < β := by by_contra hc; nlinarith only [g1, m1, m1', hc]
  have hα : 0 < α := by by_contra hc; nlinarith only [g2, m2, m2', hc]
  have hs : 0 < α + β + γ - 1 := by
    have : (α + β + γ - 1) * φ₄ (x 5) < 0 := by
      have := mul_neg_of_pos_of_neg hβ m4
      linarith
    by_contra hc; nlinarith only [m4', this, hc]
  have i1 := hi (i + 1)
  have i4 := hi (i + 4)
  have hM := hψ (pt i)
  have k1 := mul_le_mul_of_nonneg_left i1 hα.le
  have k4 := mul_le_mul_of_nonneg_left i4 hβ.le
  have M0 : ψ (x (pt i)) = 0 := by
    by_contra hc
    have := mul_neg_of_pos_of_neg (by linarith : 0 < α + β + γ) (lt_of_le_of_ne hM hc)
    linarith
  have l1 := hψ (pt (i + 1))
  have l4 := hψ (pt (i + 4))
  have t1 := mul_nonpos_of_nonneg_of_nonpos hα.le l1
  have t4 := mul_nonpos_of_nonneg_of_nonpos hβ.le l4
  rw [M0] at g
  have M1 : ψ (x (pt (i + 1))) = 0 := (mul_eq_zero.1 (by linarith : α * ψ (x (pt (i + 1))) = 0)).resolve_left hα.ne'
  have M4 : ψ (x (pt (i + 4))) = 0 := (mul_eq_zero.1 (by linarith : β * ψ (x (pt (i + 4))) = 0)).resolve_left hβ.ne'
  obtain ⟨a, b, c, e⟩ := exists_coord (det_ne_zero H i) (x l - x 5)
  have e := congrArg ψ.linear e
  simp only [map_add, map_smul, smul_eq_mul, lin_sub, z5, M0, M1, M4] at e
  linarith

theorem interior_nonempty (H : ∀ f ∈ bfs, Face x f) : (interior (convexHull ℝ (Set.range x))).Nonempty := by
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top, eq_top_iff]
  intro y _
  obtain ⟨a, b, c, e⟩ := exists_coord (det_ne_zero H 0) (y - x 5)
  have m : ∀ i, x i ∈ affineSpan ℝ (Set.range x) := fun i => subset_affineSpan ℝ _ ⟨i, rfl⟩
  have t1 := (affineSpan ℝ (Set.range x)).smul_vsub_vadd_mem c (m (pt 0)) (m 5) (m 5)
  have t2 := (affineSpan ℝ (Set.range x)).smul_vsub_vadd_mem b (m (pt (0 + 4))) (m 5) t1
  have t3 := (affineSpan ℝ (Set.range x)).smul_vsub_vadd_mem a (m (pt (0 + 1))) (m 5) t2
  convert t3 using 1
  simp only [vsub_eq_sub, vadd_eq_add]
  rw [← sub_add_cancel y (x 5), e]
  module

theorem vertex (H : ∀ f ∈ bfs, Face x f) (i : Fin 7) : ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, φ (x i) = 0 ∧ ∀ j, j ≠ i → φ (x j) < 0 := by
  have key : ∀ i : Fin 7, ∃ f₁ ∈ bfs, ∃ f₂ ∈ bfs, ∃ f₃ ∈ bfs, (i ∈ f₁ ∧ i ∈ f₂ ∧ i ∈ f₃) ∧
      ∀ j, j ≠ i → j ∉ f₁ ∨ j ∉ f₂ ∨ j ∉ f₃ := by decide
  obtain ⟨f₁, h₁, f₂, h₂, f₃, h₃, hi, hj⟩ := key i
  exact (H f₁ h₁).vertex (H f₂ h₂) (H f₃ h₃) hi hj

/-! ### A flat pentagon -/

/-- A line in the direction `u` through `v` meets the relative interior of a flat convex hull if no line in the plane separates. -/
theorem exists_mem_intrinsicInterior {W : Set ℝ³} (hnc : ¬ Collinear ℝ W) (hcp : Coplanar ℝ W) {u : ℝ³}
    (hu : u ∉ (affineSpan ℝ W).direction) (v : ℝ³)
    (hsep : ∀ φ : ℝ³ →ₗ[ℝ] ℝ, φ u = 0 → (∀ w ∈ W, φ w ≤ φ v) → ∀ w ∈ W, φ w = φ v) :
    ∃ t : ℝ, v + t • u ∈ intrinsicInterior ℝ (convexHull ℝ W) := by
  have hu0 : u ≠ 0 := by rintro rfl; exact hu (Submodule.zero_mem _)
  obtain ⟨π, hπ⟩ := CoplanarIff.exists_ker (E := EuclideanSpace ℝ (Fin 2)) (Submodule.span ℝ {u})
    (by rw [finrank_span_singleton hu0, finrank_euclideanSpace_fin])
  obtain ⟨q, hq, e⟩ := CoplanarIff.exists_point W hnc hcp π u hπ hu (π v)
  have hk : q - v ∈ LinearMap.ker π := by rw [LinearMap.mem_ker, map_sub, e, sub_self]
  rw [hπ, Submodule.mem_span_singleton] at hk
  obtain ⟨t, ht⟩ := hk
  refine ⟨t, ?_⟩
  rw [ht, add_sub_cancel]
  have iff := CoplanarIff.mem_intrinsicInterior_iff' W hnc hcp π u hπ hu
  rw [iff q hq, e]
  have hconv : Convex ℝ (π '' convexHull ℝ W) := (convex_convexHull ℝ W).linear_image π
  obtain ⟨p, hp⟩ : (interior (π '' convexHull ℝ W)).Nonempty := by
    obtain ⟨p, hp⟩ := (intrinsicInterior_nonempty (convex_convexHull ℝ W)).2
      (CoplanarIff.nonempty_of_not_collinear hnc).convexHull
    exact ⟨π p, (iff p (convexHull_subset_affineSpan _ (intrinsicInterior_subset hp))).1 hp⟩
  by_contra hm
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hm
  have le : ∀ y ∈ π '' convexHull ℝ W, f y ≤ f (π v) := by
    intro y hy
    have h1 : y ∈ closure (interior (π '' convexHull ℝ W)) := by
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior ⟨p, hp⟩]; exact subset_closure hy
    exact closure_minimal (fun a ha => (hf a ha).le) (isClosed_le f.continuous continuous_const) h1
  have hπu : π u = 0 := by
    rw [← LinearMap.mem_ker, hπ]; exact Submodule.mem_span_singleton_self u
  have eq := hsep (f.toLinearMap ∘ₗ π) (by simp [hπu]) fun w hw => le _ ⟨w, subset_convexHull ℝ _ hw, rfl⟩
  obtain ⟨y, hy, rfl⟩ := interior_subset hp
  have ge : convexHull ℝ W ⊆ {y | (f.toLinearMap ∘ₗ π) v ≤ (f.toLinearMap ∘ₗ π) y} :=
    convexHull_min (fun w hw => (eq w hw).ge) (convex_halfSpace_ge (f.toLinearMap ∘ₗ π).isLinear _)
  exact absurd (hf _ hp) (not_lt.2 (ge hy))

/-- If the pentagon is flat and perpendicular to the segment between the apexes, look along this segment. -/
theorem isLocallyRupert_of_flat (H : ∀ f ∈ bfs, Face x f) (hx : ConvexIndependent ℝ x) (h : ℝ)
    (hh : ∀ i : Fin 5, ⟪x 6 - x 5, x (pt i)⟫ = h) : IsLocallyRupert (univ.image x) := by
  classical
  have hu0 : x 6 - x 5 ≠ 0 := fun h => absurd (hx.injective (sub_eq_zero.1 h)) (by decide)
  obtain ⟨W, hW⟩ : ∃ W : Finset ℝ³, W = univ.image fun i : Fin 5 => x (pt i) := ⟨_, rfl⟩
  have mW : ∀ i : Fin 5, x (pt i) ∈ W := fun i => hW ▸ mem_image_of_mem _ (mem_univ i)
  have hle : vectorSpan ℝ (W : Set ℝ³) ≤ (ℝ ∙ (x 6 - x 5))ᗮ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨y, hy, z, hz, rfl⟩
    rw [hW] at hy hz
    obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    obtain ⟨j, -, rfl⟩ := mem_image.1 (mem_coe.1 hz)
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    change ⟪x 6 - x 5, x (pt i) - x (pt j)⟫ = 0
    rw [inner_sub_right, hh, hh, sub_self]
  have hu : x 6 - x 5 ∉ (affineSpan ℝ (W : Set ℝ³)).direction := by
    rw [direction_affineSpan]
    intro hm
    exact hu0 (inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hm)))
  have hcp : Coplanar ℝ (W : Set ℝ³) := by
    have : Fact (Module.finrank ℝ ℝ³ = 2 + 1) := ⟨by simp⟩
    have h2 : Module.finrank ℝ (ℝ ∙ (x 6 - x 5))ᗮ = 2 := Submodule.finrank_orthogonal_span_singleton hu0
    have := Submodule.finrank_mono hle
    unfold Coplanar; rw [← Module.finrank_eq_rank]; exact_mod_cast this.trans h2.le
  have hnc : ¬ Collinear ℝ (W : Set ℝ³) := by
    intro hc
    refine affineIndependent_iff_not_collinear_set.1 (affineIndependent_of_cross_ne_zero (cross_ne_zero hx))
      (hc.subset ?_)
    rintro y (rfl | rfl | rfl)
    exacts [mW 0, mW 1, mW 2]
  refine (hasInwardMotion_of_admissibleViews_nonempty (univ.image x) W ?_ hnc
    ⟨x 6 - x 5, hu, fun v hv hvW => exists_mem_intrinsicInterior hnc hcp hu v ?_⟩).isLocallyRupert
  · rw [hW]; intro y hy
    obtain ⟨i, -, rfl⟩ := mem_image.1 hy
    exact mem_image_of_mem x (mem_univ _)
  · intro φ hφ hle' w hw
    by_contra hne
    have cov : ∀ i : Fin 7, (∃ j, i = pt j) ∨ i = 5 ∨ i = 6 := by decide
    have e56 : φ (x 6) = φ (x 5) := by rw [map_sub] at hφ; linarith
    have ev : φ v = φ (x 5) := by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hv
      rcases cov i with ⟨j, rfl⟩ | rfl | rfl
      exacts [absurd (mW j) hvW, rfl, e56]
    have val : ∀ y, (φ.toAffineMap - AffineMap.const ℝ ℝ³ (φ (x 5))) y = φ y - φ (x 5) := fun y => rfl
    refine not_edge_apexes H ⟨φ.toAffineMap - AffineMap.const ℝ ℝ³ (φ (x 5)), fun k => ?_, ?_, ?_, ?_⟩
    · rw [val, sub_nonpos]
      rcases cov k with ⟨j, rfl⟩ | rfl | rfl
      exacts [ev ▸ hle' _ (mW j), le_rfl, e56.le]
    · rw [val, sub_self]
    · rw [val, e56, sub_self]
    · rw [hW] at hw
      obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hw)
      refine ⟨pt i, ?_⟩
      rw [val, sub_neg, ← ev]
      exact lt_of_le_of_ne (hle' _ (mW i)) hne

/-! ### Half-turns -/

theorem eq_zero_of_perp {A B n z : ℝ³} (hC : Minimality.cross A B ≠ 0) (hA : ⟪z, A⟫ = 0) (hB : ⟪z, B⟫ = 0) (nA : ⟪n, A⟫ = 0)
    (nB : ⟪n, B⟫ = 0) (nn : ⟪n, n⟫ = 1) (hn : ⟪z, n⟫ = 0) : z = 0 := by
  have hp := real_inner_self_pos.2 hC
  obtain ⟨C, hCe⟩ : ∃ C, C = Minimality.cross A B := ⟨_, rfl⟩
  rw [← hCe] at hp
  have e1 : ⟪C, C⟫ • z = ⟪z, C⟫ • C := hCe ▸ smul_eq_of_perp (a := A) (b := B) hA hB
  have e2 : ⟪C, C⟫ • n = ⟪n, C⟫ • C := hCe ▸ smul_eq_of_perp (a := A) (b := B) nA nB
  have h1 : ⟪n, C⟫ * ⟪z, C⟫ = 0 := by
    have := congrArg (fun y => ⟪z, y⟫) e2
    simp only [real_inner_smul_right, hn, mul_zero] at this
    exact this.symm
  have h2 : ⟪n, C⟫ ≠ 0 := by
    intro h
    rw [h, zero_smul] at e2
    have : n = 0 := (smul_eq_zero.1 e2).resolve_left hp.ne'
    rw [this, inner_zero_left] at nn
    exact zero_ne_one nn
  rw [(mul_eq_zero.1 h1).resolve_left h2, zero_smul] at e1
  exact (smul_eq_zero.1 e1).resolve_left hp.ne'

/-- An isometry fixes the vertex `c` and exchanges `a`, `b` and `p`, `q`. The point `q` is not in the plane of a face `abp`.
Then the isometry is a half-turn. -/
theorem isLocallyRupert_of_pairs {V : Finset ℝ³} (hV : IsPentagonalBipyramid V) (g : ℝ³ →ᵃⁱ[ℝ] ℝ³)
    (hg : ∀ v ∈ V, g v ∈ V) {a b c p q : ℝ³} (gc : g c = c) (ga : g a = b) (gb : g b = a) (gp : g p = q) (gq : g q = p)
    (hab : a ≠ b) (hφ : ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, φ a = 0 ∧ φ b = 0 ∧ φ p = 0 ∧ φ q < 0)
    (hψ : ∃ ψ : ℝ³ →ᵃ[ℝ] ℝ, ψ c = 0 ∧ ψ p < 0 ∧ ψ q < 0) : IsLocallyRupert V := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ³ →ₗᵢ[ℝ] ℝ³, ∀ y z, L (y - z) = g y - g z := ⟨g.linearIsometry, fun y z => g.map_vsub y z⟩
  have LL : ∀ y z, ⟪L y, L z⟫ = ⟪y, z⟫ := L.inner_map_map
  have LA : L (a - b) = -(a - b) := by rw [hL, ga, gb]; abel
  have LB : L (p - q) = -(p - q) := by rw [hL, gp, gq]; abel
  have hC : Minimality.cross (a - b) (p - q) ≠ 0 := by
    intro h0
    have ht := eq_smul_of_cross_eq_zero (sub_ne_zero.2 hab) h0
    obtain ⟨φ, f1, f2, f3, f4⟩ := hφ
    have := congrArg φ.linear ht
    rw [map_smul, lin_sub, lin_sub, f1, f2, f3, sub_self, smul_zero] at this
    linarith
  obtain ⟨n, nA, nB, nn⟩ : ∃ n : ℝ³, ⟪n, a - b⟫ = 0 ∧ ⟪n, p - q⟫ = 0 ∧ ⟪n, n⟫ = 1 := by
    refine ⟨‖Minimality.cross (a - b) (p - q)‖⁻¹ • Minimality.cross (a - b) (p - q), ?_, ?_, ?_⟩
    · rw [real_inner_smul_left, Minimality.inner_cross_left, mul_zero]
    · rw [real_inner_smul_left, Minimality.inner_cross_right, mul_zero]
    · rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hC), one_pow]
  have anti : ∀ y A, L A = -A → ⟪L y, A⟫ = -⟪y, A⟫ := fun y A h => by
    rw [← LL y A, h, inner_neg_right, neg_neg]
  obtain ⟨t, ht⟩ : ∃ t, t = ⟪L n, n⟫ := ⟨_, rfl⟩
  have Ln : L n = t • n := by
    refine sub_eq_zero.1 (eq_zero_of_perp hC ?_ ?_ nA nB nn ?_)
    · rw [inner_sub_left, real_inner_smul_left, anti _ _ LA, nA]; ring
    · rw [inner_sub_left, real_inner_smul_left, anti _ _ LB, nB]; ring
    · rw [inner_sub_left, real_inner_smul_left, nn, ht]; ring
  have t2 : t * t = 1 := by
    have := LL n n
    rwa [Ln, real_inner_smul_left, real_inner_smul_right, nn, mul_one] at this
  rcases mul_self_eq_one_iff.1 t2 with rfl | rfl
  · rw [one_smul] at Ln
    refine HalfTurn.isLocallyRupert_of_halfTurn V c n hV ?_ fun w hw => ?_
    · have := real_inner_self_eq_norm_sq n
      rw [nn] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg n) two_ne_zero).1 this.symm
    · have key : L (w - c) + (w - c) - (2 * ⟪n, w - c⟫) • n = 0 := by
        refine eq_zero_of_perp hC ?_ ?_ nA nB nn ?_
        · rw [inner_sub_left, inner_add_left, real_inner_smul_left, anti _ _ LA, nA]; ring
        · rw [inner_sub_left, inner_add_left, real_inner_smul_left, anti _ _ LB, nB]; ring
        · have : ⟪L (w - c), n⟫ = ⟪w - c, n⟫ := by rw [← LL (w - c) n, Ln]
          rw [inner_sub_left, inner_add_left, real_inner_smul_left, this, nn, real_inner_comm n (w - c)]; ring
      have e : (2 : ℝ) • (c + ⟪n, w - c⟫ • n) - w = g w := by
        rw [hL, gc] at key
        rw [← sub_eq_zero, ← neg_eq_zero, ← key]
        module
      rw [e]; exact hg w hw
  · -- the point reflection
    exfalso
    have key : L (p - c) + (p - c) = 0 := by
      refine eq_zero_of_perp hC ?_ ?_ nA nB nn ?_
      · rw [inner_add_left, anti _ _ LA]; ring
      · rw [inner_add_left, anti _ _ LB]; ring
      · rw [inner_add_left, anti _ n (by rw [Ln, neg_one_smul])]; ring
    obtain ⟨ψ, h1, h2, h3⟩ := hψ
    rw [hL, gc, gp] at key
    have := congrArg ψ.linear key
    rw [map_add, lin_sub, lin_sub, map_zero, h1] at this
    linarith

/-! ### The symmetries -/

/-- The pairs that are not edges. -/
def M (i j : Fin 7) : Prop := Diag i j ∨ (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5)

instance : DecidableRel M := fun i j => by unfold M; infer_instance

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
/-- The symmetries of the list of pairs that are not edges. -/
theorem table : ∀ p q : Fin 7, M p q → ∀ a : Fin 7, a ≠ p → a ≠ q → ∀ c : Fin 7, M a c → c ≠ p → c ≠ q →
    ∀ e : Fin 7, M c e → e ≠ a → e ≠ p → e ≠ q → ∀ b : Fin 7, M e b → b ≠ c → b ≠ p → b ≠ q →
    ∀ d : Fin 7, M b d → d ≠ e →
    (p = 5 ∧ q = 6 ∨ p = 6 ∧ q = 5) ∧ ∃ k : Fin 5, (∀ i, ![a, b, c, d, e] i = pt (k + i)) ∨
      ∀ i, ![a, b, c, d, e] i = pt (k - i) := by
  decide

theorem const_of_turn {e : Fin 5 → ℝ} {k : Fin 5} (hk : k ≠ 0) (h : ∀ i, e (k + i) = e i) (i : Fin 5) : e i = e 0 := by
  have key : ∀ k i : Fin 5, k ≠ 0 → i = 0 ∨ i = k + 0 ∨ i = k + (k + 0) ∨ i = k + (k + (k + 0)) ∨
      i = k + (k + (k + (k + 0))) := by decide
  rcases key k i hk with h' | h' | h' | h' | h' <;> rw [h'] <;> simp only [h]

theorem zero_of_turn {e : Fin 5 → ℝ} {k : Fin 5} (h : ∀ i, e (k + i) = -e i) (i : Fin 5) : e i = 0 := by
  have key : ∀ k i : Fin 5, k + (k + (k + (k + (k + i)))) = i := by decide
  have := congrArg e (key k i)
  simp only [h] at this
  linarith

theorem isLocallyRupert_of_isometry (H : ∀ f ∈ bfs, Face x f) (hinj : Function.Injective x) (g : ℝ³ →ᵃⁱ[ℝ] ℝ³)
    (hg : ∀ i, ∃ j, g (x i) = x j) (hne : ∃ i, g (x i) ≠ x i) : IsLocallyRupert (univ.image x) := by
  have hx : ConvexIndependent ℝ x := convexIndependent_of_vertex (vertex H)
  choose s hs using hg
  have sinj : Function.Injective s := fun i j h => hinj (g.injective (by rw [hs, hs, h]))
  have hM : ∀ {i j}, M i j → ¬ Edge x i j := by
    rintro i j (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [not_edge_of_diag H h, not_edge_apexes H, fun h => not_edge_apexes H h.symm]
  have sM : ∀ i j, M i j → M (s i) (s j) := by
    intro i j h
    by_contra h'
    simp only [M, not_or] at h'
    obtain ⟨φ, h1, h2, h3, k, hk⟩ := edge_of_not_diag H h'.1 h'.2.1 h'.2.2
    obtain ⟨l, rfl⟩ := (Finite.injective_iff_surjective.1 sinj) k
    refine hM h ⟨φ.comp g.toAffineMap, fun k => ?_, ?_, ?_, l, ?_⟩ <;>
      simpa [hs] using by first | exact h1 _ | assumption
  have ne : ∀ i j : Fin 7, i ≠ j → s i ≠ s j := fun i j h => sinj.ne h
  obtain ⟨apex, k, hk⟩ := table _ _ (sM 5 6 (by decide)) (s 0) (ne _ _ (by decide)) (ne _ _ (by decide))
    (s 2) (sM _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
    (s 4) (sM _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
    (s 1) (sM _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
    (s 3) (sM _ _ (by decide)) (ne _ _ (by decide))
  have hvec : ∀ i : Fin 5, ![s 0, s 1, s 2, s 3, s 4] i = s (pt i) := by intro i; fin_cases i <;> rfl
  simp only [hvec] at hk
  have gg : ∀ i j, ⟪x (s i) - x (s j), x (s i) - x (s j)⟫ = ⟪x i - x j, x i - x j⟫ := fun i j => by
    have := g.dist_map (x i) (x j)
    rw [hs, hs, dist_eq_norm, dist_eq_norm] at this
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, this]
  rcases hk with hk | hk
  · -- turns of the pentagon
    obtain ⟨e, he⟩ : ∃ e : Fin 5 → ℝ, ∀ i, e i = ⟪x (pt i) - x 5, x (pt i) - x 5⟫ - ⟪x (pt i) - x 6, x (pt i) - x 6⟫ :=
      ⟨_, fun _ => rfl⟩
    have hc : ∀ i, e i = e 0 := by
      rcases apex with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · refine const_of_turn (k := k) ?_ fun i => ?_
        · rintro rfl
          obtain ⟨i, hi⟩ := hne
          have cov : ∀ i : Fin 7, (∃ j, i = pt j) ∨ i = 5 ∨ i = 6 := by decide
          apply hi
          rw [hs]
          rcases cov i with ⟨j, rfl⟩ | rfl | rfl
          exacts [by rw [hk, zero_add], congrArg x h5, congrArg x h6]
        · have h1 := gg (pt i) 5
          have h2 := gg (pt i) 6
          rw [hk, h5] at h1
          rw [hk, h6] at h2
          rw [he, he, h1, h2]
      · have h0 := zero_of_turn (e := e) (k := k) fun i => by
          have h1 := gg (pt i) 5
          have h2 := gg (pt i) 6
          rw [hk, h5] at h1
          rw [hk, h6] at h2
          rw [he, he, h1, h2]; ring
        intro i; rw [h0, h0]
    refine isLocallyRupert_of_flat H hx ((e 0 - ⟪x 5, x 5⟫ + ⟪x 6, x 6⟫) / 2) fun i => ?_
    rw [← hc i, he]
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm (x 5) (x (pt i)), real_inner_comm (x 6) (x (pt i))]
    ring
  · -- the vertex `3 * k` is fixed
    have r : ∀ i j : Fin 5, k - i = j → g (x (pt i)) = x (pt j) := fun i j h => by rw [hs, hk, h]
    have ar : ∀ k : Fin 5, k - 3 * k = 3 * k ∧ k - (3 * k + 2) = 3 * k + 3 ∧ k - (3 * k + 3) = 3 * k + 2 ∧
        k - (3 * k + 1) = 3 * k + 4 := by decide
    obtain ⟨a0, a2, a3, a1⟩ := ar k
    generalize 3 * k = v at a0 a1 a2 a3
    rcases apex with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · have inj : ∀ v : Fin 5, Function.Injective ![(5 : Fin 7), 6, pt v, pt (v + 2), pt (v + 3), pt (v + 1), pt (v + 4)] := by
        decide
      have dg : ∀ v : Fin 5, M (pt (v + 1)) (pt (v + 4)) := by decide
      obtain ⟨t, ht⟩ : ∃ t : Perm (Fin 7), ⇑t = ![(5 : Fin 7), 6, pt v, pt (v + 2), pt (v + 3), pt (v + 1), pt (v + 4)] :=
        ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (inj v)), rfl⟩
      have R1 : Set.range (x ∘ t) = Set.range x := t.surjective.range_comp x
      have R2 : univ.image (x ∘ t) = univ.image x := by rw [← image_image, image_univ_equiv]
      rw [← R2]
      refine isLocallyRupert_of_swap (hx.comp_embedding t.toEmbedding) g ?_ ?_ ?_ ?_ ?_ ?_
      · change g (x (t 0)) = x (t 0); rw [ht]; exact (hs 5).trans (congrArg x h5)
      · change g (x (t 1)) = x (t 1); rw [ht]; exact (hs 6).trans (congrArg x h6)
      · change g (x (t 2)) = x (t 2); rw [ht]; exact r _ _ a0
      · change g (x (t 3)) = x (t 4); rw [ht]; exact r _ _ a2
      · change g (x (t 5)) = x (t 6); rw [ht]; exact r _ _ a1
      · change midpoint ℝ (x (t 5)) (x (t 6)) ∈ interior (convexHull ℝ (Set.range (x ∘ t)))
        rw [R1, ht]
        exact midpoint_mem_interior (interior_nonempty H) (hM (dg v))
    · have fc : ∀ v : Fin 5, ({pt (v + 2), pt (v + 3), 5} ∈ bfs ∧ 6 ∉ ({pt (v + 2), pt (v + 3), 5} : Finset (Fin 7))) ∧
          pt (v + 2) ≠ pt (v + 3) ∧ 5 ≠ pt v ∧ 6 ≠ pt v := by decide
      obtain ⟨⟨F, n6⟩, n23, n5, n6'⟩ := fc v
      obtain ⟨φ, hφ⟩ := H _ F
      obtain ⟨ψ, h0, h1⟩ := vertex H (pt v)
      refine isLocallyRupert_of_pairs ⟨x, hinj, rfl, H⟩ g (fun w hw => ?_) (r _ _ a0) (r _ _ a2) (r _ _ a3)
        ((hs 5).trans (congrArg x h5)) ((hs 6).trans (congrArg x h6)) (hinj.ne n23)
        ⟨φ, (hφ _).1 (by simp), (hφ _).1 (by simp), (hφ _).1 (by simp), (hφ _).2 n6⟩ ⟨ψ, h0, h1 _ n5, h1 _ n6'⟩
      obtain ⟨i, -, rfl⟩ := mem_image.1 hw
      rw [hs]; exact mem_image_of_mem x (mem_univ _)

theorem _root_.MinimalityExtra.symmetricBipyramidLocally :
    MinimalityExtra.SymmetricBipyramidLocally := by
  rintro V g ⟨x, hinj, rfl, H⟩ hg ⟨v, hv, h⟩
  refine isLocallyRupert_of_isometry H hinj g (fun i => ?_) ?_
  · obtain ⟨j, -, hj⟩ := mem_image.1 (hg _ (mem_image_of_mem x (mem_univ i)))
    exact ⟨j, hj.symm⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    exact ⟨i, h⟩

theorem _root_.MinimalityExtra.symmSevenVertexNopertIsCappedOctahedron :
    MinimalityExtra.SymmSevenVertexNopertIsCappedOctahedron := by
  intro V g hcard hsol hL hg hne
  rcases sevenVertexLocalNopertTypes V hcard hsol hL with h | h | h
  exacts [absurd (symmetricTricappedTetrahedronLocally V g h hg hne) hL,
    absurd (symmetricBipyramidLocally V g h hg hne) hL, h]

end MinimalityExtra.SymmetricBipyramid
