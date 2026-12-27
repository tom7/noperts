module

public import Minimality.PlateRule
public import Minimality.ThinBox
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Convex.Intrinsic

@[expose] public section

/-!
# A rectangle in a triangle

If the shadow of a solid contains a triangle that is wide enough for a box around the edge-on shadow, then the
solid is Rupert (`boxApplies_of_triangle`). The corners of the triangle are the shadows of any points of the solid.
-/

namespace MinimalityExtra.FlatRupert

open Minimality

open scoped RealInnerProductSpace
open Finset

/-- The vertices of a solid are not on a line. -/
theorem not_collinear_of_interior_nonempty (V : Finset ℝ³)
    (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) :
    ¬ Collinear ℝ (V : Set ℝ³) := by
  intro hc
  have h1 := (interior_convexHull_nonempty_iff_affineSpan_eq_top (s := (V : Set ℝ³))).1 hsol
  have h2 : vectorSpan ℝ (V : Set ℝ³) = ⊤ := by
    rw [← direction_affineSpan, h1, AffineSubspace.direction_top]
  have h3 := hc.finrank_le_one
  rw [h2, finrank_top, finrank_euclideanSpace_fin] at h3
  omega

/-- A point of the segment from `p` to `q` is a convex combination of the points of `V`. -/
theorem hullComb_segment {V : Finset ℝ³} {p q : ℝ³} (hp : p ∈ V) (hq : q ∈ V) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : HullComb V ((1 - θ) • p + θ • q) := by
  classical
  refine ⟨fun v => (1 - θ) * (if v = p then 1 else 0) + θ * (if v = q then 1 else 0), ?_, ?_, ?_⟩
  · intro v _
    have : 0 ≤ 1 - θ := by linarith
    dsimp only
    split_ifs <;> nlinarith
  · simp [Finset.sum_add_distrib, hp, hq]
  · simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', hp, hq, ite_true]

/-- The corners of an explicit rectangle `μ × w` have positive barycentric coordinates in the triangle with the
base `D` and the height `h`. -/
theorem triangle_corner_pos (μ w D h x₃ s t : ℝ) (hμ : 0 < μ) (hw : 0 < w)
    (hh : 0 < h) (hs : 0 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1)
    (hsmall : μ * h + w * (|x₃| + |D - x₃|) < D * h) :
    let A := |x₃|; let B := |D - x₃|; let γ := D * h - μ * h - w * (A + B)
    let σ := γ / (2 * (A + B + 1)); let X := ((σ + w) * A + γ / 4) / h
    let ξ := X + s * μ; let η := σ + t * w
    0 < η ∧ 0 < ξ * h - η * x₃ ∧ 0 < D * h - ξ * h - η * (D - x₃) := by
  intro A B γ σ X ξ η
  have hA : 0 ≤ A := abs_nonneg _
  have hB : 0 ≤ B := abs_nonneg _
  have hγ : 0 < γ := by simp only [γ, A, B]; linarith
  have hσ : 0 < σ := by positivity
  have hσAB : σ * (A + B) ≤ γ / 2 := by
    simp only [σ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith only [hsmall]
  have hx1 : x₃ ≤ A := le_abs_self _
  have hx2 : D - x₃ ≤ B := le_abs_self _
  have hXh : X * h = (σ + w) * A + γ / 4 := by simp only [X]; field_simp
  have hη0 : 0 < η := by simp only [η]; nlinarith only [hw, hσ, ht.1]
  have hηw : η ≤ σ + w := by simp only [η]; nlinarith only [hw, ht.2]
  refine ⟨hη0, ?_, ?_⟩
  · have : ξ * h = X * h + s * μ * h := by simp only [ξ]; ring
    linarith only [hsmall, hXh, mul_nonneg (mul_nonneg hs.1 hμ.le) hh.le, mul_le_mul_of_nonneg_right hηw hA,
      mul_le_mul_of_nonneg_left hx1 hη0.le]
  · have : ξ * h = X * h + s * μ * h := by simp only [ξ]; ring
    linarith only [hsmall, hσAB, hXh, mul_nonneg (mul_nonneg (sub_nonneg.2 hs.2) hμ.le) hh.le, mul_le_mul_of_nonneg_right hηw hB,
      mul_le_mul_of_nonneg_left hx2 hη0.le]

/-- All points of `V` are in a box `μ × w` in the directions `e`, `n`. In the directions `u`, `u'` the points
`P₁ P₂ P₃` form a triangle with the base `D` and the height `h`, and the foot of the height may be outside the
base. If `hsmall` holds, the box lemma applies. -/
theorem boxApplies_of_triangle (V : Finset ℝ³)
    (e n u u' : ℝ³) (hee : ⟪e, e⟫ = 1) (hnn : ⟪n, n⟫ = 1) (hen : ⟪e, n⟫ = 0)
    (huu : ⟪u, u⟫ = 1) (hu'u' : ⟪u', u'⟫ = 1) (huu' : ⟪u, u'⟫ = 0)
    (a b μ w D h x₀ y₀ x₃ : ℝ) (hμ : 0 < μ) (hw : 0 < w) (hh : 0 < h)
    (hbox : ∀ v ∈ V, a ≤ ⟪e, v⟫ ∧ ⟪e, v⟫ ≤ a + μ ∧ b ≤ ⟪n, v⟫ ∧ ⟪n, v⟫ ≤ b + w)
    (P₁ P₂ P₃ : ℝ³) (h₁ : HullComb V P₁) (h₂ : HullComb V P₂) (h₃ : HullComb V P₃)
    (hp₁ : ⟪u, P₁⟫ = x₀ ∧ ⟪u', P₁⟫ = y₀)
    (hp₂ : ⟪u, P₂⟫ = x₀ + D ∧ ⟪u', P₂⟫ = y₀)
    (hp₃ : ⟪u, P₃⟫ = x₃ ∧ ⟪u', P₃⟫ = y₀ + h)
    (hsmall : μ * h + w * (|x₃ - x₀| + |x₀ + D - x₃|) < D * h) :
    BoxApplies V := by
  have hR₂ := frameMat_mem_SO3 u u' huu hu'u' huu'
  have hDpos : 0 < D := by
    have : 0 ≤ w * (|x₃ - x₀| + |x₀ + D - x₃|) := by positivity
    by_contra hD
    push Not at hD
    linarith only [hsmall, this, mul_pos hμ hh, mul_nonneg (neg_nonneg.2 hD) hh.le]
  have hsm : μ * h + w * (|x₃ - x₀| + |D - (x₃ - x₀)|) < D * h := by
    have : D - (x₃ - x₀) = x₀ + D - x₃ := by ring
    rw [this]; exact hsmall
  set A := |x₃ - x₀| with hA
  set B := |D - (x₃ - x₀)| with hB
  set γ := D * h - μ * h - w * (A + B) with hγ
  set σ := γ / (2 * (A + B + 1)) with hσ
  set X := ((σ + w) * A + γ / 4) / h with hX
  let l₃ : ℝ² → ℝ := fun z => (z 1 - y₀) / h
  let l₂ : ℝ² → ℝ := fun z => (z 0 - x₀ - l₃ z * (x₃ - x₀)) / D
  let l₁ : ℝ² → ℝ := fun z => 1 - l₂ z - l₃ z
  refine ⟨e, n, hee, hnn, hen, frameMat u u', hR₂, a, b, μ, w, x₀ + X, y₀ + σ, μ, w, hμ, hw,
    le_rfl, le_rfl, hbox, ?_⟩
  intro s t hs ht
  have hs' : 0 ≤ s ∧ s ≤ 1 := by rcases hs with rfl | rfl <;> norm_num
  have ht' : 0 ≤ t ∧ t ≤ 1 := by rcases ht with rfl | rfl <;> norm_num
  obtain ⟨c1, c2, c3⟩ := triangle_corner_pos μ w D h (x₃ - x₀) s t hμ hw hh hs' ht' hsm
  have hz1 : (!₂[x₀ + X + s * μ, y₀ + σ + t * w] : ℝ²) 1 = y₀ + (σ + t * w) := by
    simp; ring
  have hz0 : (!₂[x₀ + X + s * μ, y₀ + σ + t * w] : ℝ²) 0 = x₀ + (X + s * μ) := by simp; ring
  refine posComb_of_bary_hull V (frameMat u u') P₁ P₂ P₃ h₁ h₂ h₃ l₁ l₂ l₃ ?_ ?_ _ ?_ ?_ ?_
  · intro z; simp only [l₁]; ring
  · intro z
    rw [proj_frameMat, proj_frameMat, proj_frameMat, hp₁.1, hp₁.2, hp₂.1, hp₂.2, hp₃.1, hp₃.2]
    ext i
    fin_cases i
    · simp only [l₁, l₂, l₃]
      simp
      field_simp
      ring
    · simp only [l₁, l₂, l₃]
      simp
      field_simp
      ring
  · simp only [l₁, l₂, l₃]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have : 0 < (D * h - (X + s * μ) * h - (σ + t * w) * (D - (x₃ - x₀))) / (D * h) :=
      div_pos c3 (by positivity)
    convert this using 1
    field_simp
    ring
  · simp only [l₂, l₃]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have : 0 < ((X + s * μ) * h - (σ + t * w) * (x₃ - x₀)) / (D * h) :=
      div_pos c2 (by positivity)
    convert this using 1
    field_simp
    ring
  · simp only [l₃]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have := div_pos c1 hh
    convert this using 2; ring

/-- Two points of `V` with the largest distance. -/
theorem exists_diam_pair (V : Finset ℝ³) (hV : V.Nonempty) :
    ∃ p ∈ V, ∃ q ∈ V, ∀ x ∈ V, ∀ y ∈ V, ‖x - y‖ ≤ ‖q - p‖ := by
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image (V ×ˢ V) (fun z : ℝ³ × ℝ³ => ‖z.2 - z.1‖)
    (hV.product hV)
  rw [Finset.mem_product] at hz
  refine ⟨z.1, hz.1, z.2, hz.2, fun x hx y hy => ?_⟩
  exact hmax (y, x) (Finset.mem_product.2 ⟨hy, hx⟩)

/-- All points are between the two planes through the ends of a diameter that are orthogonal to it. -/
theorem inner_mem_of_diam {V : Finset ℝ³} {p q : ℝ³} (hp : p ∈ V) (hq : q ∈ V)
    (hdiam : ∀ x ∈ V, ∀ y ∈ V, ‖x - y‖ ≤ ‖q - p‖) :
    ∀ v ∈ V, 0 ≤ ⟪q - p, v - p⟫ ∧ ⟪q - p, v - p⟫ ≤ ‖q - p‖ ^ 2 := by
  intro v hv
  have h1 := hdiam v hv q hq
  have h2 := hdiam v hv p hp
  have e : v - q = (v - p) - (q - p) := by abel
  rw [e] at h1
  have n1 : ‖(v - p) - (q - p)‖ ^ 2 ≤ ‖q - p‖ ^ 2 := by gcongr
  have n2 : ‖v - p‖ ^ 2 ≤ ‖q - p‖ ^ 2 := by gcongr
  rw [norm_sub_sq_real] at n1
  have cs := real_inner_le_norm (q - p) (v - p)
  have c0 : 0 ≤ ‖q - p‖ := norm_nonneg _
  have c1 : 0 ≤ ‖v - p‖ := norm_nonneg _
  rw [real_inner_comm] at n1
  refine ⟨by linarith only [n1, sq_nonneg ‖v - p‖], ?_⟩
  have : ‖v - p‖ ≤ ‖q - p‖ := by linarith only [h2]
  linarith only [cs, mul_le_mul_of_nonneg_left this c0]

end MinimalityExtra.FlatRupert

end
