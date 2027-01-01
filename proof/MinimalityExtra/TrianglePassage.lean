module

public import MinimalityExtra.SkewMirror
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import MinimalityExtra.TricappedInequalities.Statements1
public import MinimalityExtra.TricappedInequalities.Statements2

/-!
# A triangle in the solid against the triangle seen along a line

Look at a solid along the line through two points `a` and `e`, and suppose that the other vertices are seen in the triangle of `a`, `c`, `d`. If the
solid contains a triangle `o, y, z` which is larger than this view, then the affine map which takes `a` and `e` to `o`, `c` to `y` and `d` to `z`
takes the solid into itself and gives a passage.

- `isRupert_of_view_along_line`: the general statement, with the condition on the images of the vertices.
- `isRupert_of_triangle`: the same, when all vertices are seen in the triangle.
- `isRupert_of_mL`, `isRupert_of_lM`: the maps of this kind for a tetrahedron with three caps, two views with two orders each.
- `Caps.isRupert_of_triangle_maps`: the four maps together; `caps_of_numbers` gives `Caps` from the numbers of the caps.
- `solidsWithTriangleLargerThanViewRupert`, `tricappedTriangleLargerThanViewRupert`: the statements of `MinimalityExtra.lean`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra

namespace TrianglePassage

/-- The two sides `U`, `V` of one triangle are longer than the two sides `h`, `k` of the other: the map taking `h` to `U` and `k` to `V` makes all
segments of the plane longer. -/
def Longer (U V h k : ℝ³) : Prop :=
  ‖h‖ ^ 2 < ‖U‖ ^ 2 ∧ (⟪U, V⟫ - ⟪h, k⟫) ^ 2 < (‖U‖ ^ 2 - ‖h‖ ^ 2) * (‖V‖ ^ 2 - ‖k‖ ^ 2)

/-- **A passage from a view along a line.** The points `a`, `e`, `c`, `d` are the corners of a tetrahedron. Let `T` be the affine map which takes
`a` and `e` to `o`, `c` to `y` and `d` to `z`: it is the projection along the line `ae` onto the plane, followed by the map of the triangle `acd` to
the triangle `oyz`. Suppose that `T` takes every vertex into the solid (`hin`: a vertex is written in the coordinates `ξ`, `α`, `β`), and that `T`
makes all segments parallel to the plane `acd` longer. Then the solid is Rupert. -/
theorem isRupert_of_view_along_line {V : Finset ℝ³} (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) {a e c d o y z : ℝ³}
    (hli : LinearIndependent ℝ ![e - a, c - a, d - a])
    (hin : ∀ v ∈ V, ∃ ξ α β : ℝ, v = a + ξ • (e - a) + α • (c - a) + β • (d - a) ∧ o + α • (y - o) + β • (z - o) ∈ convexHull ℝ (V : Set ℝ³))
    (hm : Longer (y - o) (z - o) (c - a) (d - a)) : IsRupert V := by
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin 3) ℝ ℝ³, ⇑b = ![e - a, c - a, d - a] :=
    ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp), coe_basisOfLinearIndependentOfCardEqFinrank _ _⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ³ →ₗ[ℝ] ℝ³, L = b.constr ℝ ![0, y - o, z - o] := ⟨_, rfl⟩
  have Lb : ∀ i, L (![e - a, c - a, d - a] i) = ![0, y - o, z - o] i := fun i => by
    rw [hL, ← hb, Module.Basis.constr_basis]
  have L0 : L (e - a) = 0 := Lb 0
  have L1 : L (c - a) = y - o := Lb 1
  have L2 : L (d - a) = z - o := Lb 2
  obtain ⟨T, hT⟩ : ∃ T : ℝ³ →ᵃ[ℝ] ℝ³, T = L.toAffineMap + AffineMap.const ℝ ℝ³ (o - L a) := ⟨_, rfl⟩
  have Tl : T.linear = L := by rw [hT]; simp
  have Tv : ∀ v, T v = o + L (v - a) := fun v => by
    rw [hT, map_sub]
    change L v + (o - L a) = _
    abel
  refine SkewMirror.isRupert_of_two_vectors hV T (fun v hv => ?_) (c - a) (d - a) ?_ ?_
  · obtain ⟨ξ, α, β, hv', h⟩ := hin v hv
    have : v - a = ξ • (e - a) + α • (c - a) + β • (d - a) := by
      conv_lhs => rw [hv']
      module
    rw [Tv, this, map_add, map_add, map_smul, map_smul, map_smul, L0, L1, L2, smul_zero, zero_add, ← add_assoc]
    exact h
  · rw [Tl, L1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact sub_pos.2 hm.1
  · rw [Tl, L1, L2]
    simp only [real_inner_self_eq_norm_sq]
    exact hm.2

/-- **A larger triangle.** All vertices are seen along the line `ae` in the triangle `acd`, and the triangle `oyz` of points of the solid is larger.
-/
theorem isRupert_of_triangle {V : Finset ℝ³} (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) {a e c d o y z : ℝ³}
    (hli : LinearIndependent ℝ ![e - a, c - a, d - a])
    (ho : o ∈ convexHull ℝ (V : Set ℝ³)) (hy : y ∈ convexHull ℝ (V : Set ℝ³)) (hz : z ∈ convexHull ℝ (V : Set ℝ³))
    (hin : ∀ v ∈ V, ∃ ξ α β : ℝ, v = a + ξ • (e - a) + α • (c - a) + β • (d - a) ∧ 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1)
    (hm : Longer (y - o) (z - o) (c - a) (d - a)) : IsRupert V := by
  refine isRupert_of_view_along_line hV hli (fun v hv => ?_) hm
  obtain ⟨ξ, α, β, h, hα, hβ, hαβ⟩ := hin v hv
  refine ⟨ξ, α, β, h, ?_⟩
  have key := (convex_convexHull ℝ (V : Set ℝ³)).sum_mem (t := Finset.univ) (w := ![1 - α - β, α, β]) (z := ![o, y, z])
    (fun i _ => by fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_three]; ring) (fun i _ => by fin_cases i <;> assumption)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at key
  convert key using 1
  module

/-! ## A tetrahedron with three caps

The hub `x 0` and the corners `x 1`, `x 2`, `x 3` of the base span a tetrahedron, with the edges `l`, `m`, `w` from the hub. The caps are `x 5`, `x
6`, `x 4`. -/

section Caps

variable (x : Fin 7 → ℝ³)

/-- The point with the coordinates `a`, `b`, `c` in the frame of the edges at the hub. -/
def pt (a b c : ℝ) : ℝ³ := x 0 + a • (x 1 - x 0) + b • (x 2 - x 0) + c • (x 3 - x 0)

/-- The ten inequalities of the faces, in the coordinates of `pt`: six faces at the hub and four others. Here `p`, `q`, `r`, `s`, `t`, `u` are the
shape numbers of the caps and `e₁`, `e₂`, `e₃` are `1 - 1 / d₁`, `1 - 1 / d₂`, `1 - 1 / d₃`. -/
def Inside (p q r s t u e₁ e₂ e₃ a b c : ℝ) : Prop :=
  0 ≤ q * a + c ∧ 0 ≤ p * a + b ∧ 0 ≤ r * b + c ∧ 0 ≤ s * a + b ∧ 0 ≤ t * b + u * c ∧ 0 ≤ t * a + c ∧
    e₁ * a + b + c ≤ 1 ∧ a + e₂ * b + c ≤ 1 ∧ a + b + e₃ * c ≤ 1 ∧ a + b + c ≤ 1

/-- The caps in the coordinates of `pt`. -/
structure Caps (p q r s t u e₁ e₂ e₃ : ℝ) : Prop where
  s0 : 0 < s
  t0 : 0 < t
  P0 : 0 < p + q - e₁
  D0 : 0 < 1 - s + s * r + s * (1 - e₂)
  R0 : 0 < 1 + u - t + t * (1 - e₃)
  eL : x 5 = pt x (-1 / (p + q - e₁)) (p / (p + q - e₁)) (q / (p + q - e₁))
  eM : x 6 = pt x (1 / (1 - s + s * r + s * (1 - e₂))) (-s / (1 - s + s * r + s * (1 - e₂))) (s * r / (1 - s + s * r + s * (1 - e₂)))
  eW : x 4 = pt x (1 / (1 + u - t + t * (1 - e₃))) (u / (1 + u - t + t * (1 - e₃))) (-t / (1 + u - t + t * (1 - e₃)))

variable {x} {p q r s t u e₁ e₂ e₃ : ℝ}

theorem pt_hub : pt x 0 0 0 = x 0 := by simp [pt]
theorem pt_l : pt x 1 0 0 = x 1 := by simp [pt]
theorem pt_m : pt x 0 1 0 = x 2 := by simp [pt]
theorem pt_w : pt x 0 0 1 = x 3 := by simp [pt]

/-- Each vertex has coordinates. -/
theorem Caps.vertex (C : Caps x p q r s t u e₁ e₂ e₃) (i : Fin 7) : ∃ a b c, x i = pt x a b c := by
  fin_cases i
  exacts [⟨_, _, _, pt_hub.symm⟩, ⟨_, _, _, pt_l.symm⟩, ⟨_, _, _, pt_m.symm⟩, ⟨_, _, _, pt_w.symm⟩, ⟨_, _, _, C.eW⟩, ⟨_, _, _, C.eL⟩,
    ⟨_, _, _, C.eM⟩]

/-- The edges at the hub are independent. -/
theorem Caps.independent (C : Caps x p q r s t u e₁ e₂ e₃) (hV : (interior (convexHull ℝ (Set.range x))).Nonempty) :
    LinearIndependent ℝ ![x 1 - x 0, x 2 - x 0, x 3 - x 0] := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank (fun y _ => ?_) (by simp)
  obtain ⟨S, hS⟩ : ∃ S, S = Submodule.span ℝ (Set.range ![x 1 - x 0, x 2 - x 0, x 3 - x 0]) := ⟨_, rfl⟩
  rw [← hS]
  have mS : ∀ i, x i - x 0 ∈ S := fun i => by
    obtain ⟨a, b, c, h⟩ := C.vertex i
    have : x i - x 0 = a • (x 1 - x 0) + b • (x 2 - x 0) + c • (x 3 - x 0) := by
      conv_lhs => rw [h, pt]
      module
    rw [this, hS]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  have h1 : affineSpan ℝ (Set.range x) ≤ AffineSubspace.mk' (x 0) S := by
    refine affineSpan_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact AffineSubspace.mem_mk'.2 (mS i)
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top] at hV
  rw [hV] at h1
  have h2 := AffineSubspace.mem_mk'.1 (h1 (AffineSubspace.mem_top ℝ ℝ³ (y + x 0)))
  simpa using h2

/-- A point that satisfies the inequalities of the faces is in the solid. -/
theorem Caps.mem_hull (C : Caps x p q r s t u e₁ e₂ e₃) {a b c : ℝ} (h : Inside p q r s t u e₁ e₂ e₃ a b c) :
    pt x a b c ∈ convexHull ℝ (Set.range x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have key : ∀ (i j k : Fin 7) (α β γ : ℝ), 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ ≤ 1 →
      pt x a b c = x 0 + α • (x i - x 0) + β • (x j - x 0) + γ • (x k - x 0) → pt x a b c ∈ convexHull ℝ (Set.range x) := by
    intro i j k α β γ hα hβ hγ hs e
    have m : ∀ n, x n ∈ convexHull ℝ (Set.range x) := fun n => subset_convexHull ℝ _ ⟨n, rfl⟩
    have := (convex_convexHull ℝ (Set.range x)).sum_mem (t := Finset.univ) (w := ![1 - α - β - γ, α, β, γ]) (z := ![x 0, x i, x j, x k])
      (fun n _ => by fin_cases n <;> simp <;> linarith) (by simp [Fin.sum_univ_four]; ring) (fun n _ => by fin_cases n <;> exact m _)
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    rw [e]
    convert this using 1
    module
  have s0 := C.s0
  have t0 := C.t0
  have P0 := C.P0.ne'
  have D0 := C.D0
  have R0 := C.R0
  have sn := s0.ne'
  have tn := t0.ne'
  have Dn := D0.ne'
  have Rn := R0.ne'
  rcases lt_or_ge a 0 with ha | ha
  · refine key 5 2 3 (-a * (p + q - e₁)) (p * a + b) (q * a + c) (mul_nonneg (by linarith) C.P0.le) h2 h1 (by linarith) ?_
    rw [C.eL]
    simp only [pt]
    match_scalars <;> field_simp <;> ring
  rcases lt_or_ge b 0 with hb | hb
  · refine key 6 1 3 (-b * (1 - s + s * r + s * (1 - e₂)) / s) ((s * a + b) / s) (r * b + c)
      (div_nonneg (mul_nonneg (by linarith) D0.le) s0.le) (div_nonneg h4 s0.le) h3 ?_ ?_
    · refine le_trans (le_of_eq ?_) h8
      field_simp
      ring
    · rw [C.eM]
      simp only [pt]
      match_scalars <;> field_simp <;> ring
  rcases lt_or_ge c 0 with hc | hc
  · refine key 4 1 2 (-c * (1 + u - t + t * (1 - e₃)) / t) ((t * a + c) / t) ((t * b + u * c) / t)
      (div_nonneg (mul_nonneg (by linarith) R0.le) t0.le) (div_nonneg h6 t0.le) (div_nonneg h5 t0.le) ?_ ?_
    · refine le_trans (le_of_eq ?_) h9
      field_simp
      ring
    · rw [C.eW]
      simp only [pt]
      match_scalars <;> field_simp <;> ring
  · refine key 1 2 3 a b c ha hb hc h10 ?_
    rfl

/-- The common part of the four maps. The line of sight goes from the point with the coordinates `A` to the one with `E`, and the triangle of the
view has the further corners `x 0` and `x 3`; the images are `x 1`, `Y` and `Z`. -/
theorem isRupert_of_coordinates (C : Caps x p q r s t u e₁ e₂ e₃) (hV : (interior (convexHull ℝ (Set.range x))).Nonempty)
    {a e : ℝ³} {Y₁ Y₂ Y₃ Z₁ Z₂ Z₃ : ℝ} (hli : LinearIndependent ℝ ![e - a, x 0 - a, x 3 - a])
    (hY : pt x Y₁ Y₂ Y₃ ∈ convexHull ℝ (Set.range x)) (hZ : pt x Z₁ Z₂ Z₃ ∈ convexHull ℝ (Set.range x))
    (ξ α β : ℝ → ℝ → ℝ → ℝ) (hco : ∀ v₁ v₂ v₃, pt x v₁ v₂ v₃ =
      a + ξ v₁ v₂ v₃ • (e - a) + α v₁ v₂ v₃ • (x 0 - a) + β v₁ v₂ v₃ • (x 3 - a))
    (hin : ∀ i, ∃ v₁ v₂ v₃, x i = pt x v₁ v₂ v₃ ∧ 0 ≤ α v₁ v₂ v₃ ∧ 0 ≤ β v₁ v₂ v₃ ∧ (1 < α v₁ v₂ v₃ + β v₁ v₂ v₃ →
      Inside p q r s t u e₁ e₂ e₃ (1 - α v₁ v₂ v₃ - β v₁ v₂ v₃ + α v₁ v₂ v₃ * Y₁ + β v₁ v₂ v₃ * Z₁)
        (α v₁ v₂ v₃ * Y₂ + β v₁ v₂ v₃ * Z₂) (α v₁ v₂ v₃ * Y₃ + β v₁ v₂ v₃ * Z₃)))
    (hm : Longer (pt x Y₁ Y₂ Y₃ - x 1) (pt x Z₁ Z₂ Z₃ - x 1) (x 0 - a) (x 3 - a)) : IsRupert (Finset.univ.image x) := by
  have e : ((Finset.univ.image x : Finset ℝ³) : Set ℝ³) = Set.range x := by simp
  refine isRupert_of_view_along_line (e ▸ hV) hli (fun v hv => ?_) hm
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨v₁, v₂, v₃, hx, hα, hβ, h⟩ := hin i
  refine ⟨ξ v₁ v₂ v₃, α v₁ v₂ v₃, β v₁ v₂ v₃, hx.trans (hco _ _ _), ?_⟩
  rw [e]
  generalize α v₁ v₂ v₃ = A at *
  generalize β v₁ v₂ v₃ = B at *
  have m1 : x 1 ∈ convexHull ℝ (Set.range x) := subset_convexHull ℝ _ ⟨1, rfl⟩
  rcases le_or_gt (A + B) 1 with hAB | hAB
  · have key := (convex_convexHull ℝ (Set.range x)).sum_mem (t := Finset.univ) (w := ![1 - A - B, A, B])
      (z := ![x 1, pt x Y₁ Y₂ Y₃, pt x Z₁ Z₂ Z₃])
      (fun i _ => by fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_three]; ring) (fun i _ => by fin_cases i <;> assumption)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at key
    convert key using 1
    module
  · convert C.mem_hull (h hAB) using 1
    simp only [pt]
    module

/-- The point `pm` of the edge from the hub to `x 2` is in the solid. -/
theorem pm_mem {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) : pt x 0 p 0 ∈ convexHull ℝ (Set.range x) := by
  have h := convex_convexHull ℝ (Set.range x) (subset_convexHull ℝ _ ⟨0, rfl⟩) (subset_convexHull ℝ _ ⟨2, rfl⟩) (sub_nonneg.2 p1) p0
    (by ring)
  convert h using 1
  simp only [pt]
  module

/-- The condition on the images in the view along `mL`, for one order: `Y` is the image of the hub and `Z` that of `x 3`. A vertex with the
coordinates `v₁`, `v₂`, `v₃` is seen at `α = 1 - (e₁ v₁ + v₂ + v₃)`, `β = q v₁ + v₃`; only `x 1`, `x 6` and `x 4` can be seen beyond the side `α + β
= 1`. -/
def InclusionML (p q r s t u e₁ e₂ e₃ Y₁ Y₂ Y₃ Z₁ Z₂ Z₃ : ℝ) : Prop :=
  let D := 1 - s + s * r + s * (1 - e₂)
  let R := 1 + u - t + t * (1 - e₃)
  let img := fun α β : ℝ => 1 < α + β → Inside p q r s t u e₁ e₂ e₃ (1 - α - β + α * Y₁ + β * Z₁) (α * Y₂ + β * Z₂) (α * Y₃ + β * Z₃)
  img (1 - e₁) q ∧ img (1 - (e₁ - s + s * r) / D) ((q + s * r) / D) ∧ img (1 - (e₁ + u - t) / R) ((q - t) / R)

/-- The same for the view along `lM`: `α = 1 - (v₁ + e₂ v₂ + v₃)`, `β = r v₂ + v₃`; only `x 5`, `x 2` and `x 4` can be seen beyond the side. -/
def InclusionLM (p q r s t u e₁ e₂ e₃ Y₁ Y₂ Y₃ Z₁ Z₂ Z₃ : ℝ) : Prop :=
  let P := p + q - e₁
  let R := 1 + u - t + t * (1 - e₃)
  let img := fun α β : ℝ => 1 < α + β → Inside p q r s t u e₁ e₂ e₃ (1 - α - β + α * Y₁ + β * Z₁) (α * Y₂ + β * Z₂) (α * Y₃ + β * Z₃)
  img (1 - (-1 + e₂ * p + q) / P) ((r * p + q) / P) ∧ img (1 - e₂) r ∧ img (1 - (1 + e₂ * u - t) / R) ((r * u - t) / R)

/-- The view along `mL`, with `Y`, `Z` among `M` and `pm`. -/
theorem isRupert_of_mL (C : Caps x p q r s t u e₁ e₂ e₃) (hV : (interior (convexHull ℝ (Set.range x))).Nonempty)
    (q0 : 0 ≤ q) (r0 : 0 ≤ r) (tq : t ≤ q) (h1 : e₁ < 1) (h2 : e₂ < 1) (h3 : e₃ < 1) {Y₁ Y₂ Y₃ Z₁ Z₂ Z₃ : ℝ}
    (hY : pt x Y₁ Y₂ Y₃ ∈ convexHull ℝ (Set.range x)) (hZ : pt x Z₁ Z₂ Z₃ ∈ convexHull ℝ (Set.range x))
    (hin : InclusionML p q r s t u e₁ e₂ e₃ Y₁ Y₂ Y₃ Z₁ Z₂ Z₃)
    (hm : Longer (pt x Y₁ Y₂ Y₃ - x 1) (pt x Z₁ Z₂ Z₃ - x 1) (x 0 - x 5) (x 3 - x 5)) : IsRupert (Finset.univ.image x) := by
  have s0 := C.s0
  have t0 := C.t0
  have Pn := C.P0.ne'
  have D0 := C.D0
  have R0 := C.R0
  have Dn := D0.ne'
  have Rn := R0.ne'
  refine isRupert_of_coordinates C hV (a := x 5) (e := x 2) ?_ hY hZ (fun v₁ v₂ _ => v₂ + p * v₁)
    (fun v₁ v₂ v₃ => 1 - (e₁ * v₁ + v₂ + v₃)) (fun v₁ _ v₃ => q * v₁ + v₃) (fun v₁ v₂ v₃ => ?_) (fun i => ?_) hm
  · have li := Fintype.linearIndependent_iff.1 (C.independent hV)
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    rw [C.eL] at hg
    have h := li ![(g 0 + g 1 + g 2) / (p + q - e₁), g 0 - (g 0 + g 1 + g 2) * (p / (p + q - e₁)),
      g 2 - (g 0 + g 1 + g 2) * (q / (p + q - e₁))] (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [← hg]
        simp only [pt]
        match_scalars <;> ring)
    have k0 : g 0 + g 1 + g 2 = 0 := by
      have := h 0
      simpa [Pn] using this
    have k1 := h 1
    have k2 := h 2
    simp [k0] at k1 k2
    intro i
    fin_cases i
    · exact k1
    · change g 1 = 0
      linarith
    · exact k2
  · rw [C.eL]
    simp only [pt]
    match_scalars <;> field_simp <;> ring
  · have n1 : 0 ≤ 1 - e₁ := by linarith
    have n2 : 0 ≤ 1 - e₂ := by linarith
    have n3 : 0 ≤ 1 - e₃ := by linarith
    obtain ⟨i1, i6, i4⟩ := hin
    fin_cases i
    · exact ⟨0, 0, 0, pt_hub.symm, by simp, by simp, fun h => absurd h (by simp)⟩
    · refine ⟨1, 0, 0, pt_l.symm, by simpa using h1.le, by simpa using q0, ?_⟩
      simpa using i1
    · exact ⟨0, 1, 0, pt_m.symm, by simp, by simp, fun h => absurd h (by simp)⟩
    · exact ⟨0, 0, 1, pt_w.symm, by simp, by simp, fun h => absurd h (by simp)⟩
    · have a4 : 1 - (e₁ * (1 / (1 + u - t + t * (1 - e₃))) + u / (1 + u - t + t * (1 - e₃)) + -t / (1 + u - t + t * (1 - e₃))) =
          1 - (e₁ + u - t) / (1 + u - t + t * (1 - e₃)) := by ring
      have b4 : q * (1 / (1 + u - t + t * (1 - e₃))) + -t / (1 + u - t + t * (1 - e₃)) = (q - t) / (1 + u - t + t * (1 - e₃)) := by ring
      refine ⟨_, _, _, C.eW, ?_, ?_, ?_⟩
      · rw [a4, sub_nonneg, div_le_one R0]
        linarith [mul_nonneg t0.le n3]
      · rw [b4]
        exact div_nonneg (by linarith) R0.le
      · rw [a4, b4]
        exact i4
    · have a5 : 1 - (e₁ * (-1 / (p + q - e₁)) + p / (p + q - e₁) + q / (p + q - e₁)) = 0 := by
        field_simp
        ring
      have b5 : q * (-1 / (p + q - e₁)) + q / (p + q - e₁) = 0 := by ring
      refine ⟨_, _, _, C.eL, ?_, ?_, fun h => ?_⟩
      · rw [a5]
      · rw [b5]
      · rw [a5, b5] at h
        norm_num at h
    · have a6 : 1 - (e₁ * (1 / (1 - s + s * r + s * (1 - e₂))) + -s / (1 - s + s * r + s * (1 - e₂)) + s * r / (1 - s + s * r + s * (1 - e₂))) =
          1 - (e₁ - s + s * r) / (1 - s + s * r + s * (1 - e₂)) := by ring
      have b6 : q * (1 / (1 - s + s * r + s * (1 - e₂))) + s * r / (1 - s + s * r + s * (1 - e₂)) =
          (q + s * r) / (1 - s + s * r + s * (1 - e₂)) := by ring
      refine ⟨_, _, _, C.eM, ?_, ?_, ?_⟩
      · rw [a6, sub_nonneg, div_le_one D0]
        linarith [mul_nonneg s0.le n2]
      · rw [b6]
        exact div_nonneg (add_nonneg q0 (mul_nonneg s0.le r0)) D0.le
      · rw [a6, b6]
        exact i6

/-- The view along `lM`, with `Y`, `Z` among `M` and `pm`. -/
theorem isRupert_of_lM (C : Caps x p q r s t u e₁ e₂ e₃) (hV : (interior (convexHull ℝ (Set.range x))).Nonempty)
    (p0 : 0 ≤ p) (q0 : 0 ≤ q) (r0 : 0 ≤ r) (tu : t ≤ r * u) (h1 : e₁ < 1) (h2 : e₂ < 1) (h3 : e₃ < 1) {Y₁ Y₂ Y₃ Z₁ Z₂ Z₃ : ℝ}
    (hY : pt x Y₁ Y₂ Y₃ ∈ convexHull ℝ (Set.range x)) (hZ : pt x Z₁ Z₂ Z₃ ∈ convexHull ℝ (Set.range x))
    (hin : InclusionLM p q r s t u e₁ e₂ e₃ Y₁ Y₂ Y₃ Z₁ Z₂ Z₃)
    (hm : Longer (pt x Y₁ Y₂ Y₃ - x 1) (pt x Z₁ Z₂ Z₃ - x 1) (x 0 - x 6) (x 3 - x 6)) : IsRupert (Finset.univ.image x) := by
  have s0 := C.s0
  have t0 := C.t0
  have P0 := C.P0
  have Pn := C.P0.ne'
  have D0 := C.D0
  have R0 := C.R0
  have sn := s0.ne'
  have Dn := D0.ne'
  have Rn := R0.ne'
  have u0 : 0 ≤ u := by
    by_contra h
    linarith [mul_nonpos_of_nonneg_of_nonpos r0 (le_of_lt (not_le.1 h))]
  refine isRupert_of_coordinates C hV (a := x 6) (e := x 1) ?_ hY hZ (fun v₁ v₂ _ => v₁ + v₂ / s)
    (fun v₁ v₂ v₃ => 1 - (v₁ + e₂ * v₂ + v₃)) (fun _ v₂ v₃ => r * v₂ + v₃) (fun v₁ v₂ v₃ => ?_) (fun i => ?_) hm
  · have li := Fintype.linearIndependent_iff.1 (C.independent hV)
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    rw [C.eM] at hg
    have h := li ![g 0 - (g 0 + g 1 + g 2) * (1 / (1 - s + s * r + s * (1 - e₂))),
      (g 0 + g 1 + g 2) * (s / (1 - s + s * r + s * (1 - e₂))),
      g 2 - (g 0 + g 1 + g 2) * (s * r / (1 - s + s * r + s * (1 - e₂)))] (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [← hg]
        simp only [pt]
        match_scalars <;> ring)
    have k0 : g 0 + g 1 + g 2 = 0 := by
      have := h 1
      simpa [sn, Dn] using this
    have k1 := h 0
    have k2 := h 2
    simp [k0] at k1 k2
    intro i
    fin_cases i
    · exact k1
    · change g 1 = 0
      linarith
    · exact k2
  · rw [C.eM]
    simp only [pt]
    match_scalars <;> field_simp <;> ring
  · have n1 : 0 ≤ 1 - e₁ := by linarith
    have n2 : 0 ≤ 1 - e₂ := by linarith
    have n3 : 0 ≤ 1 - e₃ := by linarith
    obtain ⟨i5, i2, i4⟩ := hin
    fin_cases i
    · exact ⟨0, 0, 0, pt_hub.symm, by simp, by simp, fun h => absurd h (by simp)⟩
    · exact ⟨1, 0, 0, pt_l.symm, by simp, by simp, fun h => absurd h (by simp)⟩
    · refine ⟨0, 1, 0, pt_m.symm, by simpa using h2.le, by simpa using r0, ?_⟩
      simpa using i2
    · exact ⟨0, 0, 1, pt_w.symm, by simp, by simp, fun h => absurd h (by simp)⟩
    · have a4 : 1 - (1 / (1 + u - t + t * (1 - e₃)) + e₂ * (u / (1 + u - t + t * (1 - e₃))) + -t / (1 + u - t + t * (1 - e₃))) =
          1 - (1 + e₂ * u - t) / (1 + u - t + t * (1 - e₃)) := by ring
      have b4 : r * (u / (1 + u - t + t * (1 - e₃))) + -t / (1 + u - t + t * (1 - e₃)) = (r * u - t) / (1 + u - t + t * (1 - e₃)) := by ring
      refine ⟨_, _, _, C.eW, ?_, ?_, ?_⟩
      · rw [a4, sub_nonneg, div_le_one R0]
        linarith [mul_nonneg t0.le n3, mul_nonneg u0 n2]
      · rw [b4]
        exact div_nonneg (by linarith) R0.le
      · rw [a4, b4]
        exact i4
    · have a5 : 1 - (-1 / (p + q - e₁) + e₂ * (p / (p + q - e₁)) + q / (p + q - e₁)) = 1 - (-1 + e₂ * p + q) / (p + q - e₁) := by ring
      have b5 : r * (p / (p + q - e₁)) + q / (p + q - e₁) = (r * p + q) / (p + q - e₁) := by ring
      refine ⟨_, _, _, C.eL, ?_, ?_, ?_⟩
      · rw [a5, sub_nonneg, div_le_one P0]
        linarith [mul_nonneg p0 n2]
      · rw [b5]
        exact div_nonneg (add_nonneg (mul_nonneg r0 p0) q0) P0.le
      · rw [a5, b5]
        exact i5
    · have a6 : 1 - (1 / (1 - s + s * r + s * (1 - e₂)) + e₂ * (-s / (1 - s + s * r + s * (1 - e₂))) + s * r / (1 - s + s * r + s * (1 - e₂))) =
          0 := by
        field_simp
        ring
      have b6 : r * (-s / (1 - s + s * r + s * (1 - e₂))) + s * r / (1 - s + s * r + s * (1 - e₂)) = 0 := by ring
      refine ⟨_, _, _, C.eM, ?_, ?_, fun h => ?_⟩
      · rw [a6]
      · rw [b6]
      · rw [a6, b6] at h
        norm_num at h

/-- The shape numbers of the caps, from their numbers in `IsCapWithNumbers`: `p = b₁₂ / d₁`, `q = b₁₃ / d₁`, `s = d₂ / b₂₁`, `r = b₂₃ / d₂`, 
`t = d₃ / b₃₁`,
`u = b₃₂ / b₃₁`. -/
theorem caps_of_numbers {p q r s t u d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ} (cL : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃)
    (cM : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃) (cW : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂) (n1 : d₁ ≠ 0) (n2 : b₂₁ ≠ 0) (n4 : b₃₁ ≠ 0)
    (hp : b₁₂ = p * d₁) (hq : b₁₃ = q * d₁) (hs : d₂ = s * b₂₁) (hr : b₂₃ = r * d₂) (ht : d₃ = t * b₃₁) (hu : b₃₂ = u * b₃₁) (s0 : 0 < s)
    (t0 : 0 < t) (P0 : 0 < p + q - (1 - 1 / d₁)) (D0 : 0 < 1 - s + s * r + s * (1 - (1 - 1 / d₂)))
    (R0 : 0 < 1 + u - t + t * (1 - (1 - 1 / d₃))) : Caps x p q r s t u (1 - 1 / d₁) (1 - 1 / d₂) (1 - 1 / d₃) := by
  have vec : ∀ (i : Fin 7) (a b c k n₀ n₁ n₂ n₃ : ℝ), k ≠ 0 → k • x i = n₀ • x 0 + n₁ • x 1 + n₂ • x 2 + n₃ • x 3 →
      n₀ = k * (1 - a - b - c) → n₁ = k * a → n₂ = k * b → n₃ = k * c → x i = pt x a b c := by
    intro i a b c k n₀ n₁ n₂ n₃ hk h e0 e1 e2 e3
    refine smul_right_injective ℝ³ hk (h.trans ?_)
    simp only [pt, e0, e1, e2, e3]
    module
  refine ⟨s0, t0, P0, D0, R0, ?_, ?_, ?_⟩
  · obtain ⟨P, eP⟩ : ∃ P, P = p + q - (1 - 1 / d₁) := ⟨_, rfl⟩
    have Pn : P ≠ 0 := eP ▸ P0.ne'
    rw [← eP]
    have k : 1 + b₁₂ + b₁₃ - d₁ = d₁ * P := by
      rw [eP, hp, hq]
      field_simp
      ring
    refine vec 5 _ _ _ _ 1 (-d₁) b₁₂ b₁₃ (mul_ne_zero n1 Pn) (k ▸ ?_) ?_ ?_ ?_ ?_
    · have h : x 0 + b₁₂ • x 2 + b₁₃ • x 3 = d₁ • x 1 + (1 + b₁₂ + b₁₃ - d₁) • x 5 := cL
      rw [eq_sub_of_add_eq' h.symm]
      module
    · have : d₁ * P * (1 - -1 / P - p / P - q / P) = d₁ * (P + 1 - p - q) := by
        field_simp
        ring
      rw [this, eP]
      field_simp
      ring
    · field_simp
    · rw [hp]
      field_simp
    · rw [hq]
      field_simp
  · obtain ⟨D, eD⟩ : ∃ D, D = 1 - s + s * r + s * (1 - (1 - 1 / d₂)) := ⟨_, rfl⟩
    have Dn : D ≠ 0 := eD ▸ D0.ne'
    rw [← eD]
    have k : 1 + b₂₁ + b₂₃ - d₂ = b₂₁ * D := by
      rw [eD, hr, hs]
      have : s ≠ 0 := s0.ne'
      field_simp
      ring
    refine vec 6 _ _ _ _ 1 b₂₁ (-d₂) b₂₃ (mul_ne_zero n2 Dn) (k ▸ ?_) ?_ ?_ ?_ ?_
    · have h : x 0 + b₂₁ • x 1 + b₂₃ • x 3 = d₂ • x 2 + (1 + b₂₁ + b₂₃ - d₂) • x 6 := cM
      rw [eq_sub_of_add_eq' h.symm]
      module
    · have : b₂₁ * D * (1 - 1 / D - -s / D - s * r / D) = b₂₁ * (D - 1 + s - s * r) := by
        field_simp
        ring
      rw [this, eD, hs]
      have : s ≠ 0 := s0.ne'
      field_simp
      ring
    · field_simp
    · rw [hs]
      field_simp
    · rw [hr, hs]
      field_simp
  · obtain ⟨R, eR⟩ : ∃ R, R = 1 + u - t + t * (1 - (1 - 1 / d₃)) := ⟨_, rfl⟩
    have Rn : R ≠ 0 := eR ▸ R0.ne'
    rw [← eR]
    have k : 1 + b₃₁ + b₃₂ - d₃ = b₃₁ * R := by
      rw [eR, hu, ht]
      have : t ≠ 0 := t0.ne'
      field_simp
      ring
    refine vec 4 _ _ _ _ 1 b₃₁ b₃₂ (-d₃) (mul_ne_zero n4 Rn) (k ▸ ?_) ?_ ?_ ?_ ?_
    · have h : x 0 + b₃₁ • x 1 + b₃₂ • x 2 = d₃ • x 3 + (1 + b₃₁ + b₃₂ - d₃) • x 4 := cW
      rw [eq_sub_of_add_eq' h.symm]
      module
    · have : b₃₁ * R * (1 - 1 / R - u / R - -t / R) = b₃₁ * (R - 1 - u + t) := by
        field_simp
        ring
      rw [this, eR, ht]
      have : t ≠ 0 := t0.ne'
      field_simp
      ring
    · field_simp
    · rw [hu]
      field_simp
    · rw [ht]
      field_simp

/-- **The four maps.** The target is the triangle of `x 1`, the cap `x 6` and the point `x 0 + p (x 2 - x 0)` of an edge at the hub; the line of
sight is the edge from `x 5` to `x 2` or the edge from `x 6` to `x 1`; the hub and `x 3` go to the cap and the point, in either order. -/
theorem Caps.isRupert_of_triangle_maps (C : Caps x p q r s t u e₁ e₂ e₃) (hV : (interior (convexHull ℝ (Set.range x))).Nonempty)
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (r0 : 0 ≤ r) (tq : t ≤ q) (tu : t ≤ r * u) (h1 : e₁ < 1) (h2 : e₂ < 1) (h3 : e₃ < 1) :
    let D := 1 - s + s * r + s * (1 - e₂)
    let U := x 6 - x 1
    let V := pt x 0 p 0 - x 1
    (InclusionML p q r s t u e₁ e₂ e₃ (1 / D) (-s / D) (s * r / D) 0 p 0 ∧ Longer U V (x 0 - x 5) (x 3 - x 5)) ∨
    (InclusionML p q r s t u e₁ e₂ e₃ 0 p 0 (1 / D) (-s / D) (s * r / D) ∧ Longer V U (x 0 - x 5) (x 3 - x 5)) ∨
    (InclusionLM p q r s t u e₁ e₂ e₃ (1 / D) (-s / D) (s * r / D) 0 p 0 ∧ Longer U V (x 0 - x 6) (x 3 - x 6)) ∨
    (InclusionLM p q r s t u e₁ e₂ e₃ 0 p 0 (1 / D) (-s / D) (s * r / D) ∧ Longer V U (x 0 - x 6) (x 3 - x 6)) →
    IsRupert (Finset.univ.image x) := by
  intro D U V H
  have m6 : x 6 ∈ convexHull ℝ (Set.range x) := subset_convexHull ℝ _ ⟨6, rfl⟩
  have eM : x 6 = pt x (1 / D) (-s / D) (s * r / D) := C.eM
  have mM : pt x (1 / D) (-s / D) (s * r / D) ∈ convexHull ℝ (Set.range x) := eM ▸ m6
  have mp := pm_mem (x := x) p0 p1
  rcases H with ⟨i, m⟩ | ⟨i, m⟩ | ⟨i, m⟩ | ⟨i, m⟩
  · exact isRupert_of_mL C hV q0 r0 tq h1 h2 h3 mM mp i (by rw [← eM]; exact m)
  · exact isRupert_of_mL C hV q0 r0 tq h1 h2 h3 mp mM i (by rw [← eM]; exact m)
  · exact isRupert_of_lM C hV p0 q0 r0 tu h1 h2 h3 mM mp i (by rw [← eM]; exact m)
  · exact isRupert_of_lM C hV p0 q0 r0 tu h1 h2 h3 mp mM i (by rw [← eM]; exact m)

end Caps

end TrianglePassage

/-! ## The statements of `MinimalityExtra.lean` -/

theorem solidsWithTriangleLargerThanViewRupert : SolidsWithTriangleLargerThanViewRupert :=
  fun _ _ _ _ _ _ _ _ hV hli ho hy hz hin h1 h2 => TrianglePassage.isRupert_of_triangle hV hli ho hy hz hin ⟨h1, h2⟩

theorem tricappedTriangleLargerThanViewRupert : TricappedTriangleLargerThanViewRupert := by
  intro x p q r s t u d₁ d₂ d₃ hV cL cM cW d10 d20 d30 s0 t0 p0 p1 q0 r0 tq tu P D R P0 D0 R0 face img viewML viewLM longer M m U V H
  have C : TrianglePassage.Caps x p q r s t u (1 - 1 / d₁) (1 - 1 / d₂) (1 - 1 / d₃) :=
    TrianglePassage.caps_of_numbers cL cM cW d10.ne' (div_pos d20 s0).ne' (div_pos d30 t0).ne' rfl rfl (mul_div_cancel₀ _ s0.ne').symm rfl
      (mul_div_cancel₀ _ t0.ne').symm (mul_div_assoc _ _ _) s0 t0 P0 (by rwa [sub_sub_cancel]) (by rwa [sub_sub_cancel])
  have lt1 : ∀ d : ℝ, 0 < d → 1 - 1 / d < 1 := fun d h => sub_lt_self _ (one_div_pos.2 h)
  have k := C.isRupert_of_triangle_maps hV p0 p1 q0 r0 tq tu (lt1 _ d10) (lt1 _ d20) (lt1 _ d30)
  simp only [TrianglePassage.InclusionML, TrianglePassage.InclusionLM, TrianglePassage.Inside, TrianglePassage.Longer, TrianglePassage.pt,
    zero_smul, add_zero, sub_sub_cancel] at k
  refine k ?_
  simpa only [face, img, viewML, viewLM, longer, M, m, U, V, P, D, R, sub_sub_cancel] using H

namespace TrianglePassage

/-! ## An example -/

/-- A solid with the numbers `d = 7/6`, `p = q = r = 5/6`, `s = 2/3`, `t = 1/3`, `u = 1/2`: the hub is the origin. -/
noncomputable def example₀ : Fin 7 → ℝ³ :=
  let o : ℝ³ := 0
  let l : ℝ³ := !₂[6, 0, 0]
  let m : ℝ³ := !₂[6, 4, 0]
  let w : ℝ³ := !₂[2, -1, 4]
  ![o, l, m, w, (42 / 61 : ℝ) • (l + (1 / 2 : ℝ) • m - (1 / 3 : ℝ) • w), (21 / 32 : ℝ) • (-l + (5 / 6 : ℝ) • m + (5 / 6 : ℝ) • w),
    (63 / 92 : ℝ) • (l - (2 / 3 : ℝ) • m + (5 / 9 : ℝ) • w)]

local macro "numbers" : tactic => `(tactic| (
  simp only [example₀, IsCapWithNumbers, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ext i
  fin_cases i <;> simp <;> norm_num))

theorem caps_example₀ : Caps example₀ (5 / 6) (5 / 6) (5 / 6) (2 / 3) (1 / 3) (1 / 2) (1 - 1 / (7 / 6)) (1 - 1 / (7 / 6)) (1 - 1 / (7 / 6)) := by
  exact caps_of_numbers (x := example₀) (p := 5 / 6) (q := 5 / 6) (r := 5 / 6) (s := 2 / 3) (t := 1 / 3) (u := 1 / 2)
    (d₁ := 7 / 6) (b₁₂ := 35 / 36) (b₁₃ := 35 / 36) (d₂ := 7 / 6) (b₂₁ := 7 / 4) (b₂₃ := 35 / 36) (d₃ := 7 / 6) (b₃₁ := 7 / 2) (b₃₂ := 7 / 4)
    (by numbers) (by numbers) (by numbers) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem interior_example₀ : (interior (convexHull ℝ (Set.range example₀))).Nonempty := by
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top, eq_top_iff]
  intro y _
  have m : ∀ i, example₀ i ∈ affineSpan ℝ (Set.range example₀) := fun i => subset_affineSpan ℝ _ ⟨i, rfl⟩
  have t1 := (affineSpan ℝ (Set.range example₀)).smul_vsub_vadd_mem ((y 0 - 6 * ((y 1 + y 2 / 4) / 4) - 2 * (y 2 / 4)) / 6) (m 1) (m 0) (m 0)
  have t2 := (affineSpan ℝ (Set.range example₀)).smul_vsub_vadd_mem ((y 1 + y 2 / 4) / 4) (m 2) (m 0) t1
  have t3 := (affineSpan ℝ (Set.range example₀)).smul_vsub_vadd_mem (y 2 / 4) (m 3) (m 0) t2
  convert t3 using 1
  simp only [example₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, vsub_eq_sub, vadd_eq_add]
  ext i
  fin_cases i <;> simp; ring

/-- The hypotheses of the maps are satisfiable: one map of each of the two views applies to this solid. -/
example : IsRupert (Finset.univ.image example₀) := by
  refine caps_example₀.isRupert_of_triangle_maps interior_example₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (Or.inr (Or.inl ⟨?_, ?_⟩))
  · norm_num [InclusionML, Inside]
  · simp only [Longer, pt, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp [example₀]
    norm_num

example : IsRupert (Finset.univ.image example₀) := by
  refine caps_example₀.isRupert_of_triangle_maps interior_example₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)))
  · norm_num [InclusionLM, Inside]
  · simp only [Longer, pt, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp [example₀]
    norm_num

/-- An example for `isRupert_of_triangle`: a triangular prism of height `20`. -/
example : IsRupert ({!₂[0, 0, -10], !₂[0, 0, 10], !₂[1, 0, -10], !₂[1, 0, 10], !₂[0, 1, -10], !₂[0, 1, 10]} : Finset ℝ³) := by
  obtain ⟨V, hV⟩ : ∃ V : Finset ℝ³, V = {!₂[0, 0, -10], !₂[0, 0, 10], !₂[1, 0, -10], !₂[1, 0, 10], !₂[0, 1, -10], !₂[0, 1, 10]} := ⟨_, rfl⟩
  rw [← hV]
  have m : ∀ v ∈ V, v ∈ convexHull ℝ (V : Set ℝ³) := fun v hv => subset_convexHull ℝ _ hv
  have ha : !₂[(0 : ℝ), 0, -10] ∈ V := by simp [hV]
  have he : !₂[(0 : ℝ), 0, 10] ∈ V := by simp [hV]
  have hc : !₂[(1 : ℝ), 0, -10] ∈ V := by simp [hV]
  have hf : !₂[(1 : ℝ), 0, 10] ∈ V := by simp [hV]
  have hd : !₂[(0 : ℝ), 1, -10] ∈ V := by simp [hV]
  have ho : !₂[(1 : ℝ), 0, 0] ∈ convexHull ℝ (V : Set ℝ³) := by
    have h := convex_convexHull ℝ (V : Set ℝ³) (m _ hc) (m _ hf) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1
    ext i
    fin_cases i <;> simp; norm_num
  have hint : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty := by
    rw [interior_convexHull_nonempty_iff_affineSpan_eq_top, eq_top_iff]
    intro y _
    have mA : ∀ v ∈ V, v ∈ affineSpan ℝ (V : Set ℝ³) := fun v hv => subset_affineSpan ℝ _ hv
    have t1 := (affineSpan ℝ (V : Set ℝ³)).smul_vsub_vadd_mem (y 0) (mA _ hc) (mA _ ha) (mA _ ha)
    have t2 := (affineSpan ℝ (V : Set ℝ³)).smul_vsub_vadd_mem (y 1) (mA _ hd) (mA _ ha) t1
    have t3 := (affineSpan ℝ (V : Set ℝ³)).smul_vsub_vadd_mem ((y 2 + 10) / 20) (mA _ he) (mA _ ha) t2
    convert t3 using 1
    ext i
    fin_cases i <;> simp; ring
  refine isRupert_of_triangle hint (a := !₂[0, 0, -10]) (e := !₂[0, 0, 10]) (c := !₂[1, 0, -10]) (d := !₂[0, 1, -10]) (o := !₂[1, 0, 0])
    (y := !₂[0, 0, 10]) (z := !₂[0, 1, -10]) ?_ ho (m _ he) (m _ hd) (fun v hv => ?_) ?_
  · refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have h0 := congrArg (fun v : ℝ³ => v 0) hg
    have h1 := congrArg (fun v : ℝ³ => v 1) hg
    have h2 := congrArg (fun v : ℝ³ => v 2) hg
    simp [Fin.sum_univ_three] at h0 h1 h2
    fin_cases i
    · change g 0 = 0
      linarith
    · exact h0
    · exact h1
  · have co : ∀ (α β z : ℝ), 0 ≤ α → 0 ≤ β → α + β ≤ 1 → ∃ ξ α' β' : ℝ, !₂[α, β, z] =
        !₂[0, 0, -10] + ξ • (!₂[0, 0, 10] - !₂[0, 0, -10]) +
        α' • (!₂[1, 0, -10] - !₂[0, 0, -10]) + β' • (!₂[0, 1, -10] - !₂[0, 0, -10]) ∧ 0 ≤ α' ∧ 0 ≤ β' ∧ α' + β' ≤ 1 := by
      intro α β z hα hβ h
      refine ⟨(z + 10) / 20, α, β, ?_, hα, hβ, h⟩
      ext i
      fin_cases i <;> simp; ring
    rw [hV] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact co _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · simp only [Longer, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp
    norm_num

end TrianglePassage

end MinimalityExtra
