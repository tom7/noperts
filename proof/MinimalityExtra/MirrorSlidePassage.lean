module

public import MinimalityExtra.MirrorSlideCore
public import MinimalityExtra.SkewAxes

/-!
# Two sliding sides: the passage

The solid has the vertices `p 0`, `p 1`, `p 2` (perpendicular, of the same length), the tip `τ (p 0 + p 1 + p 2)` and the points `∑ j, q i j • p j`. All computations are in the coordinates with respect to `p`.

* `isRupert_of_two_screens`: A passage in coordinates. The inner copy is seen after a permutation of the axes, so it can be a mirror image.
* `mem_interior_of_pentagon`: A point on the left of the five sides is an inner point.
* `screen`: The two screens of the slide. They have the parameters `t` (the slide) and `ε` (a small last turn). The screens for `(t, ε)` and `(-t, -ε)` have the same products, so no square roots are needed.
* `Enters`: A point of the inner copy is on the left of a side, or it is on the line of the side and moves to the left when `ε` grows from zero.
* `inside_tip` and so on: This is true for all seven points and all five sides.
* `isRupert_of_slideTest`: If the slide passes the test, then the solid is Rupert.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Matrix Minimality Filter

namespace SlideCore

/-! ## A passage in coordinates -/

/-- **A passage in coordinates.** The rows of `P₁` and `P₂` have the same products. The solid is seen on the first screen, and its image under the permutation `σ` of the axes is seen strictly inside on the second one. -/
theorem isRupert_of_two_screens {ι : Type*} [Fintype ι] {p : Fin 3 → ℝ³} {L : ℝ} (hL : L ≠ 0) (hp : ∀ i j, ⟪p i, p j⟫ = if i = j then L ^ 2 else 0) (c : ι → Fin 3 → ℝ)
    {P₁ P₂ : Matrix (Fin 2) (Fin 3) ℝ} (hP : P₁ * P₁ᵀ = P₂ * P₂ᵀ) (σ : Equiv.Perm (Fin 3)) (b : Fin 2 → ℝ)
    (h : ∀ i, P₂ *ᵥ (c i ∘ σ) + b ∈ interior (convexHull ℝ (Set.range fun j => P₁ *ᵥ c j))) : IsRupert (univ.image fun i => ∑ k, c i k • p k) := by
  refine MinimalityExtra.SkewAxes.isRupert_of_gram (P₁ := P₁) (P₂ := P₂.submatrix id σ.symm) (N := (L ^ 2)⁻¹ • 1) c b ?_ ?_ fun i => ?_
  · ext i j
    have h2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, of_apply, hp, smul_eq_mul, Matrix.one_apply]
    split_ifs
    · exact inv_mul_cancel₀ h2
    · exact mul_zero _
  · simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, transpose_submatrix, hP]
    rw [submatrix_mul_equiv, submatrix_id_id]
  · have e : P₂.submatrix id σ.symm *ᵥ c i = P₂ *ᵥ (c i ∘ σ) := by
      rw [submatrix_mulVec_equiv]; rfl
    rw [e]
    exact h i

/-! ## The inside of a pentagon -/

/-- Twice the area of the triangle `a`, `b`, `s`. It is positive if `s` is on the left of the side from `a` to `b`. -/
def area (a b s : Fin 2 → ℝ) : ℝ := (b 0 - a 0) * (s 1 - a 1) - (b 1 - a 1) * (s 0 - a 0)

theorem mem_of_triangle {K : Set (Fin 2 → ℝ)} (hK : Convex ℝ K) {x y z s : Fin 2 → ℝ} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) (h1 : 0 ≤ area x y s) (h2 : 0 < area y z s)
    (h3 : 0 ≤ area z x s) : s ∈ K := by
  have hD : 0 < area y z s + area z x s + area x y s := by linarith
  have hs : s = (area y z s / (area y z s + area z x s + area x y s)) • x + (area z x s / (area y z s + area z x s + area x y s)) • y +
      (area x y s / (area y z s + area z x s + area x y s)) • z := by
    have hD' := hD.ne'
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    fin_cases k <;> simp only [area, Fin.zero_eta, Fin.mk_one] <;> ring
  rw [hs]
  exact MinimalityExtra.SkewAxes.convex_three hK hx hy hz (by positivity) (by positivity) (by positivity) (by field_simp)

/-- A point strictly on the left of the five sides of a closed polygon is in the interior of each convex set that contains the corners. The diagonals from the first corner cut the polygon into three triangles, and one of them contains the point. -/
theorem mem_interior_of_pentagon {K : Set (Fin 2 → ℝ)} (hK : Convex ℝ K) {v0 v1 v2 v3 v4 s : Fin 2 → ℝ} (h0 : v0 ∈ K) (h1 : v1 ∈ K) (h2 : v2 ∈ K) (h3 : v3 ∈ K) (h4 : v4 ∈ K)
    (s0 : 0 < area v0 v1 s) (s1 : 0 < area v1 v2 s) (s2 : 0 < area v2 v3 s) (s3 : 0 < area v3 v4 s) (s4 : 0 < area v4 v0 s) : s ∈ interior K := by
  let U : Set (Fin 2 → ℝ) := {s | 0 < area v0 v1 s ∧ 0 < area v1 v2 s ∧ 0 < area v2 v3 s ∧ 0 < area v3 v4 s ∧ 0 < area v4 v0 s}
  have ho : ∀ a b, IsOpen {s : Fin 2 → ℝ | 0 < area a b s} := fun a b => isOpen_lt (by fun_prop) (by unfold area; fun_prop)
  have hU : IsOpen U := (ho _ _).inter ((ho _ _).inter ((ho _ _).inter ((ho _ _).inter (ho _ _))))
  refine interior_maximal (t := U) ?_ hU ⟨s0, s1, s2, s3, s4⟩
  rintro s ⟨s0, s1, s2, s3, s4⟩
  have flip : ∀ a b, area a b s = -area b a s := fun a b => by simp only [area]; ring
  rcases le_total (area v0 v2 s) 0 with a | a
  · exact mem_of_triangle hK h0 h1 h2 s0.le s1 (by rw [flip]; linarith)
  rcases le_total (area v0 v3 s) 0 with b | b
  · exact mem_of_triangle hK h0 h2 h3 a s2 (by rw [flip]; linarith)
  · exact mem_of_triangle hK h0 h3 h4 b s3 s4.le

/-! ## The two screens -/

/-- The screen of the slide. The first two terms of the rows are the view, the terms with `t` are the slide, and the terms with `ε` are the last turn. -/
noncomputable def screen (r t ε : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  !![1 + 137 / 50 * t, 117 / 100 * t + 137 / 50 * ε, 137 / 50 - t; -(137 / 50 * (r * t)), 1 - 117 / 100 * (r * t) + 117 / 100 * ε, 117 / 100 + r * t - ε]

theorem screen_products (r t ε : ℝ) : screen r t ε * (screen r t ε)ᵀ = screen r (-t) (-ε) * (screen r (-t) (-ε))ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [screen, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The picture of the point `w` of the solid, before the last turn. -/
noncomputable def outer (r t : ℝ) (w : Fin 3 → ℝ) : Fin 2 → ℝ := ![sx w - t * sf w, sy w + r * (t * sf w)]
/-- Its velocity. -/
noncomputable def outerV (w : Fin 3 → ℝ) : Fin 2 → ℝ := ![137 / 50 * w 1, 117 / 100 * w 1 - w 2]
/-- The picture of the point `w` of the copy, before the last turn. -/
noncomputable def inner (r t : ℝ) (w : Fin 3 → ℝ) : Fin 2 → ℝ := ![sx w + t * sf w, sy w - r * (t * sf w)]
/-- Its velocity, together with a small shift. -/
noncomputable def innerV (r : ℝ) (w : Fin 3 → ℝ) : Fin 2 → ℝ := ![34 / 5 - 137 / 50 * w 1, 1 / 10 - 34 / 5 * r - 117 / 100 * w 1 + w 2]

/-- The point `w` of the copy is on the left of the side from `a` to `b`, or it moves to the left. -/
def Enters (r t : ℝ) (a b w : Fin 3 → ℝ) : Prop :=
  0 < area (outer r t a) (outer r t b) (inner r t w) ∨ (area (outer r t a) (outer r t b) (inner r t w) = 0 ∧
    0 < (outerV b 0 - outerV a 0) * (inner r t w 1 - outer r t a 1) - (outerV b 1 - outerV a 1) * (inner r t w 0 - outer r t a 0) +
      ((outer r t b 0 - outer r t a 0) * (innerV r w 1 - outerV a 1) - (outer r t b 1 - outer r t a 1) * (innerV r w 0 - outerV a 0)))

theorem eventually_quadratic {a b c : ℝ} (h : 0 < a ∨ a = 0 ∧ 0 < b) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a + ε * (b + ε * c) := by
  rcases h with h | ⟨rfl, h⟩
  · have hc : Continuous fun ε : ℝ => a + ε * (b + ε * c) := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (a := 0) (by simpa using h))).filter_mono nhdsWithin_le_nhds
  · have hc : Continuous fun ε : ℝ => b + ε * c := by fun_prop
    have h1 := (hc.continuousAt.eventually (lt_mem_nhds (a := 0) (b := b + 0 * c) (by simpa using h))).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    filter_upwards [h1, self_mem_nhdsWithin] with ε h2 h3
    rw [zero_add]
    exact mul_pos h3 h2

theorem Enters.eventually {r t : ℝ} {a b w : Fin 3 → ℝ} (h : Enters r t a b w) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < area (outer r t a + ε • outerV a) (outer r t b + ε • outerV b) (inner r t w + ε • innerV r w) := by
  filter_upwards [eventually_quadratic (c := (outerV b 0 - outerV a 0) * (innerV r w 1 - outerV a 1) - (outerV b 1 - outerV a 1) * (innerV r w 0 - outerV a 0)) h] with ε h1
  refine h1.trans_eq ?_
  simp only [area, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The shift between the two pictures. -/
noncomputable def shift (r t ε : ℝ) : Fin 2 → ℝ := ![117 / 50 * t + 34 / 5 * ε, -(117 / 50 * (r * t)) + ε * (1 / 10 - 34 / 5 * r)]

theorem area_screen (r t ε : ℝ) (a b w : Fin 3 → ℝ) : area (screen r t ε *ᵥ a) (screen r t ε *ᵥ b) (screen r (-t) (-ε) *ᵥ w + shift r t ε) =
    area (outer r t a + ε • outerV a) (outer r t b + ε • outerV b) (inner r t w + ε • innerV r w) := by
  simp [area, screen, outer, outerV, inner, innerV, shift, sx, sy, sf, mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- The point `w` of the copy enters all sides of the pentagon with the corners `v0`, ..., `v4`. -/
structure EntersAll (r t : ℝ) (v0 v1 v2 v3 v4 w : Fin 3 → ℝ) : Prop where
  h0 : Enters r t v0 v1 w
  h1 : Enters r t v1 v2 w
  h2 : Enters r t v2 v3 w
  h3 : Enters r t v3 v4 w
  h4 : Enters r t v4 v0 w

/-- If all points of the copy enter the pentagon, then the solid is Rupert. -/
theorem isRupert_of_enters {ι : Type*} [Fintype ι] {p : Fin 3 → ℝ³} {L : ℝ} (hL : L ≠ 0) (hp : ∀ i j, ⟪p i, p j⟫ = if i = j then L ^ 2 else 0) (c : ι → Fin 3 → ℝ)
    (σ : Equiv.Perm (Fin 3)) {r t : ℝ} (j0 j1 j2 j3 j4 : ι) (h : ∀ i, EntersAll r t (c j0) (c j1) (c j2) (c j3) (c j4) (c i ∘ σ)) : IsRupert (univ.image fun i => ∑ k, c i k • p k) := by
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, screen r (-t) (-ε) *ᵥ (c i ∘ σ) + shift r t ε ∈ interior (convexHull ℝ (Set.range fun j => screen r t ε *ᵥ c j)) := by
    refine eventually_all.2 fun i => ?_
    obtain ⟨g0, g1, g2, g3, g4⟩ := h i
    filter_upwards [g0.eventually, g1.eventually, g2.eventually, g3.eventually, g4.eventually] with ε k0 k1 k2 k3 k4
    rw [← area_screen] at k0 k1 k2 k3 k4
    have hm : ∀ j, screen r t ε *ᵥ c j ∈ convexHull ℝ (Set.range fun j => screen r t ε *ᵥ c j) := fun j => subset_convexHull ℝ _ ⟨j, rfl⟩
    exact mem_interior_of_pentagon (convex_convexHull ℝ _) (hm j0) (hm j1) (hm j2) (hm j3) (hm j4) k0 k1 k2 k3 k4
  obtain ⟨ε, h2⟩ := h1.exists
  exact isRupert_of_two_screens hL hp c (screen_products r t ε) σ _ h2

/-! ## The coordinates of the tip and of the axes -/

/-- The first coordinate of the tip on the outer screen. On the inner one it is `tipX τ (-t)`. -/
noncomputable def tipX (τ t : ℝ) : ℝ := 187 / 50 * τ - t * (117 / 100 - 291 / 100 * τ)

section Points

variable {r t τ : ℝ}

theorem outer_tip (hr : r * (1 - 187 / 50 * τ) = 217 / 100 * τ) : outer r t (fun _ => τ) = ![tipX τ t, r - r * tipX τ t] := by
  ext k; fin_cases k <;> simp [outer, tipX, sx, sy, sf]
  · ring
  · linear_combination -hr
theorem inner_tip (hr : r * (1 - 187 / 50 * τ) = 217 / 100 * τ) : inner r t (fun _ => τ) = ![tipX τ (-t), r - r * tipX τ (-t)] := by
  ext k; fin_cases k <;> simp [inner, tipX, sx, sy, sf]
  · ring
  · linear_combination -hr
theorem outer_i : outer r t (Pi.single 0 1) = ![1 + 157 / 100 * t, -(157 / 100 * (r * t))] := by
  ext k; fin_cases k <;> simp [outer, sx, sy, sf] <;> ring
theorem inner_i : inner r t (Pi.single 0 1) = ![1 - 157 / 100 * t, 157 / 100 * (r * t)] := by
  ext k; fin_cases k <;> simp [inner, sx, sy, sf] <;> ring
theorem outer_j : outer r t (Pi.single 1 1) = ![0, 1] := by
  ext k; fin_cases k <;> simp [outer, sx, sy, sf]
theorem inner_j : inner r t (Pi.single 1 1) = ![0, 1] := by
  ext k; fin_cases k <;> simp [inner, sx, sy, sf]
theorem inner_k : inner r t (Pi.single 2 1) = ![137 / 50 + 217 / 100 * t, 117 / 100 - 217 / 100 * (r * t)] := by
  ext k; fin_cases k <;> simp [inner, sx, sy, sf] <;> ring

theorem abs_tipX (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 24) (ht : 0 ≤ t) (ht1 : t ≤ 17 / 250) : |tipX τ t| ≤ 1 / 5 := by
  have := mul_nonneg ht h0
  have : t * τ ≤ 17 / 250 * (1 / 24) := by gcongr
  rw [abs_le]; unfold tipX; constructor <;> linarith

theorem tipX_lt (h1 : τ ≤ 1 / 24) (ht : 0 < t) : tipX τ t < tipX τ (-t) := by
  have : 0 < t * (117 / 100 - 291 / 100 * τ) := mul_pos ht (by linarith only [h1])
  unfold tipX; linarith

theorem tipX_neg_bounds (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 24) (ht : 0 ≤ t) (ht1 : t ≤ 17 / 250) : 0 ≤ tipX τ (-t) ∧ tipX τ (-t) ≤ 6 / 25 := by
  have := mul_nonneg ht h0
  have : t * τ ≤ t * (1 / 24) := by gcongr
  unfold tipX; constructor <;> linarith

end Points

/-! ## The rows of the pentagon -/

/-- The outer pentagon: `(0, 1)`, the tip, the axis `i`, `A j`, `A i`. The numbers are the coordinates on the screen, with bounds. -/
structure Pentagon (Xi Yi Xj Yj r t τ : ℝ) : Prop where
  S : Slopes Xi Yi Xj Yj (1 + 157 / 100 * t) (-(157 / 100 * (r * t)))
  T : Times τ r t
  hr : r * (1 - 187 / 50 * τ) = 217 / 100 * τ
  xj : 283 / 100 ≤ Xj
  yj : 57 / 50 ≤ Yj
  yj' : Yj ≤ 5 / 4

section

variable {u v w : Fin 3 → ℝ} {Xi Yi Xj Yj r t τ X Y : ℝ}

theorem Pentagon.t0 (H : Pentagon Xi Yi Xj Yj r t τ) : 0 < t := H.T.t0
theorem Pentagon.t1 (H : Pentagon Xi Yi Xj Yj r t τ) : t ≤ 17 / 250 := by linarith [H.T.t1, H.T.τ0]
theorem Pentagon.τ0 (H : Pentagon Xi Yi Xj Yj r t τ) : 0 ≤ τ := H.T.τ0
theorem Pentagon.τ1 (H : Pentagon Xi Yi Xj Yj r t τ) : τ ≤ 1 / 24 := H.T.τ1
theorem Pentagon.r0 (H : Pentagon Xi Yi Xj Yj r t τ) : 0 ≤ r := H.T.r0
theorem Pentagon.r1 (H : Pentagon Xi Yi Xj Yj r t τ) : r ≤ 11 / 100 := H.T.r2

theorem Pentagon.tip_lt (H : Pentagon Xi Yi Xj Yj r t τ) : tipX τ t < 1 := by
  have := (abs_le.1 (abs_tipX H.τ0 H.τ1 H.t0.le H.t1)).2; linarith

/-- The five rows give the five sides. -/
theorem Pentagon.entersAll (H : Pentagon Xi Yi Xj Yj r t τ) (hu : outer r t u = ![Xi, Yi]) (hv : outer r t v = ![Xj, Yj]) (hw : inner r t w = ![X, Y])
    (h0 : tipX τ t * (1 - Y - r * X) < (1 - r) * X ∨ Enters r t (Pi.single 1 1) (fun _ => τ) w) (h1 : r < Y + r * X ∨ Enters r t (fun _ => τ) (Pi.single 0 1) w)
    (h2 : (Yj - -(157 / 100 * (r * t))) * (X - Xj) - (Xj - (1 + 157 / 100 * t)) * (Y - Yj) < 0) (h3 : (Yi - Yj) * (X - Xj) + (Xj - Xi) * (Y - Yj) < 0)
    (h4 : Xi * (Y - 1) - (Yi - 1) * X < 0 ∨ Enters r t u (Pi.single 1 1) w) :
    EntersAll r t (Pi.single 1 1) (fun _ => τ) (Pi.single 0 1) v u w := by
  refine ⟨h0.elim (fun h => .inl ?_) id, h1.elim (fun h => .inl ?_) id, .inl ?_, .inl ?_, h4.elim (fun h => .inl ?_) id⟩
  · rw [outer_j, outer_tip H.hr, hw]; simp only [area, cons_val_zero, cons_val_one]; linarith only [h]
  · rw [outer_i, outer_tip H.hr, hw]; simp only [area, cons_val_zero, cons_val_one]
    have h5 : 0 < 1 + 157 / 100 * t - tipX τ t := by linarith only [H.tip_lt, H.t0]
    linarith only [mul_pos h5 (sub_pos.2 h)]
  · rw [outer_i, hv, hw]; simp only [area, cons_val_zero, cons_val_one]; linarith
  · rw [hu, hv, hw]; simp only [area, cons_val_zero, cons_val_one]; linarith only [h3]
  · rw [hu, outer_j, hw]; simp only [area, cons_val_zero, cons_val_one]; linarith only [h]

theorem Pentagon.of_rows (H : Pentagon Xi Yi Xj Yj r t τ) (hu : outer r t u = ![Xi, Yi]) (hv : outer r t v = ![Xj, Yj]) (hw : inner r t w = ![X, Y])
    (R : Rows Xi Yi Xj Yj (1 + 157 / 100 * t) (-(157 / 100 * (r * t))) (tipX τ t) r X Y) : EntersAll r t (Pi.single 1 1) (fun _ => τ) (Pi.single 0 1) v u w :=
  H.entersAll hu hv hw (.inl R.tip) (.inl R.lower) R.right R.upper (.inl R.left)

/-- The side at the tip, for a point far to the right. -/
theorem Pentagon.row_tip (H : Pentagon Xi Yi Xj Yj r t τ) (hX : 1 ≤ X) (h1 : 1 ≤ Y) (h2 : Y ≤ 2) : tipX τ t * (1 - Y - r * X) < (1 - r) * X := by
  have hT := (abs_le.1 (abs_tipX H.τ0 H.τ1 H.t0.le H.t1)).1
  have h0 := mul_nonneg H.r0 (by linarith only [hX] : 0 ≤ X)
  have h7 : 0 ≤ Y + r * X - 1 := by linarith only [h1, h0]
  have h8 : r * X ≤ 11 / 100 * X := mul_le_mul_of_nonneg_right H.r1 (by linarith)
  nlinarith [mul_nonneg (by linarith only [hT] : (0 : ℝ) ≤ tipX τ t + 1 / 5) h7]

theorem Pentagon.row_lower (H : Pentagon Xi Yi Xj Yj r t τ) (hX : 0 ≤ X) (h1 : 1 ≤ Y) : r < Y + r * X := by
  linarith [mul_nonneg H.r0 hX, H.r1]

/-- The point `A i` of the copy. The two sides at `A i` are hypotheses. -/
theorem Pentagon.corner_i (H : Pentagon Xi Yi Xj Yj r t τ) (hu : outer r t u = ![Xi, Yi]) (hv : outer r t v = ![Xj, Yj]) (hw : inner r t w = ![X, Y])
    (x0 : 1 ≤ X) (x1 : X ≤ 13 / 5) (y0 : 8 / 5 ≤ Y) (y1 : Y ≤ 2)
    (h3 : (Yi - Yj) * (X - Xj) + (Xj - Xi) * (Y - Yj) < 0) (h4 : Xi * (Y - 1) - (Yi - 1) * X < 0) : EntersAll r t (Pi.single 1 1) (fun _ => τ) (Pi.single 0 1) v u w := by
  have := H.xj; have := H.yj'; have := H.S.e; have := H.S.g
  exact H.entersAll hu hv hw (.inl (H.row_tip x0 (by linarith only [y0]) y1)) (.inl (H.row_lower (by linarith only [x0])
    (by linarith only [y0])))
    (row_right H.S.g (by linarith) H.S.e' (by linarith) (by linarith)) h3 (.inl h4)

/-- The point `A j` of the copy. The two sides at `A j` are hypotheses. -/
theorem Pentagon.corner_j (H : Pentagon Xi Yi Xj Yj r t τ) (hu : outer r t u = ![Xi, Yi]) (hv : outer r t v = ![Xj, Yj]) (hw : inner r t w = ![X, Y])
    (x0 : 14 / 5 ≤ X) (y0 : 1 ≤ Y) (y1 : Y ≤ 13 / 10)
    (h2 : (Yj - -(157 / 100 * (r * t))) * (X - Xj) - (Xj - (1 + 157 / 100 * t)) * (Y - Yj) < 0) (h3 : (Yi - Yj) * (X - Xj) + (Xj - Xi) * (Y - Yj) < 0) :
    EntersAll r t (Pi.single 1 1) (fun _ => τ) (Pi.single 0 1) v u w := by
  refine H.entersAll hu hv hw (.inl (H.row_tip (by linarith only [x0]) y0 (by linarith only [y1])))
    (.inl (H.row_lower (by linarith only [x0]) y0)) h2 h3 (.inl ?_)
  linarith only [mul_pos H.S.q (by linarith only [x0, y1] : 0 < 1 / 4 * X - (Y - 1)),
    mul_nonneg (sub_nonneg.2 H.S.s) (by linarith only [x0] : 0 ≤ X)]

/-- The points of the lower side. -/
theorem Pentagon.on_lower (H : Pentagon Xi Yi Xj Yj r t τ) (hu : outer r t u = ![Xi, Yi]) (hv : outer r t v = ![Xj, Yj]) (hw : inner r t w = ![X, r - r * X])
    (x0 : 0 ≤ X) (x1 : tipX τ t < X) (x2 : X < 1 + 157 / 100 * t) (h : Enters r t (fun _ => τ) (Pi.single 0 1) w) : EntersAll r t (Pi.single 1 1) (fun _ => τ) (Pi.single 0 1) v u w := by
  have := H.xj; have := H.yj; have := H.yj'; have := H.S.b; have := H.S.a; have := H.S.e; have := H.S.g; have := H.t1; have := H.r0; have := H.r1
  have h1 := mul_nonneg H.r0 x0
  have h2 : r * X ≤ 11 / 100 * X := mul_le_mul_of_nonneg_right H.r1 x0
  refine H.entersAll hu hv hw (.inl ?_) (.inr h) ?_ (row_upper H.S.a (by linarith) H.S.b' (by linarith) (by linarith)) (.inl ?_)
  · linarith only [mul_pos (by linarith only [this] : 0 < 1 - r) (sub_pos.2 x1)]
  · have h3 : 0 ≤ (Xj - (1 + 157 / 100 * t)) * (r * (1 + 157 / 100 * t - X)) := mul_nonneg (by linarith)
      (mul_nonneg H.r0 (by linarith only [x2]))
    linarith only [h3, mul_pos H.S.g (sub_pos.2 x2)]
  · have h3 : 0 ≤ (Yi - 1) * X := mul_nonneg (by linarith [H.S.q, H.S.s]) x0
    linarith only [h3, mul_pos H.S.q (by linarith only [this, h1] : 0 < 1 - (r - r * X))]

theorem Pentagon.inside_tip (H : Pentagon Xi Yi Xj Yj r t τ) (hu : outer r t u = ![Xi, Yi]) (hv : outer r t v = ![Xj, Yj]) :
    EntersAll r t (Pi.single 1 1) (fun _ => τ) (Pi.single 0 1) v u (fun _ => τ) := by
  obtain ⟨b1, b2⟩ := tipX_neg_bounds H.τ0 H.τ1 H.t0.le H.t1
  have h1 := tipX_lt H.τ1 H.t0
  refine H.on_lower hu hv (inner_tip H.hr) b1 h1 (by linarith [H.t0]) (.inr ⟨?_, ?_⟩)
  · rw [outer_tip H.hr, outer_i, inner_tip H.hr]; simp only [area, cons_val_zero, cons_val_one]; ring
  · rw [outer_tip H.hr, outer_i, inner_tip H.hr]
    simp only [outerV, innerV, cons_val_zero, cons_val_one, Pi.single_apply]
    have k0 := mul_nonneg H.τ0 H.r0
    have k1 : τ * r ≤ 1 / 24 * (11 / 100) := mul_le_mul H.τ1 H.r1 H.r0 (by norm_num)
    have k2 : 0 ≤ (tipX τ (-t) - tipX τ t) * (137 / 50 * (τ * r) + 17 / 100 * τ) := mul_nonneg (by linarith only [h1])
      (by linarith only [k0, H.τ0])
    have k3 : 0 < (1 + 157 / 100 * t - tipX τ t) * (1 / 10 - 17 / 50 * τ - 137 / 25 * (τ * r)) := mul_pos (by linarith only [b2, h1, H.t0])
      (by linarith only [k1, H.τ1])
    simp
    linarith only [k2, k3]

theorem Pentagon.inside_i (H : Pentagon Xi Yi Xj Yj r t τ) (hu : outer r t u = ![Xi, Yi]) (hv : outer r t v = ![Xj, Yj]) :
    EntersAll r t (Pi.single 1 1) (fun _ => τ) (Pi.single 0 1) v u (Pi.single 0 1) := by
  have h1 := (abs_le.1 (abs_tipX H.τ0 H.τ1 H.t0.le H.t1)).2
  have ht := H.t0
  have ht1 := H.t1
  have e : inner r t (Pi.single 0 1) = ![1 - 157 / 100 * t, r - r * (1 - 157 / 100 * t)] := by rw [inner_i]; congr 2; ring
  refine H.on_lower hu hv e (by linarith only [ht, ht1]) (by linarith) (by linarith only [ht]) (.inr ⟨?_, ?_⟩)
  · rw [outer_tip H.hr, outer_i, inner_i]; simp only [area, cons_val_zero, cons_val_one]; ring
  · rw [outer_tip H.hr, outer_i, inner_i]
    have k0 := mul_nonneg H.τ0 H.r0
    have k1 : τ * r ≤ 1 / 24 * (11 / 100) := mul_le_mul H.τ1 H.r1 H.r0 (by norm_num)
    have k2 : 0 ≤ (1 - 157 / 100 * t - tipX τ t) * (137 / 50 * (τ * r) + 17 / 100 * τ) := mul_nonneg (by linarith only [h1, ht, ht1])
      (by linarith only [k0, H.τ0])
    have k3 : 0 < (1 + 157 / 100 * t - tipX τ t) * (1 / 10 - 17 / 100 * τ - 137 / 50 * (τ * r)) := mul_pos (by linarith only [h1, ht, ht1])
      (by linarith only [ht, ht1, k1, H.τ1])
    simp [outerV, innerV]
    linarith

theorem Pentagon.inside_j (H : Pentagon Xi Yi Xj Yj r t τ) (hu : outer r t u = ![Xi, Yi]) (hv : outer r t v = ![Xj, Yj]) :
    EntersAll r t (Pi.single 1 1) (fun _ => τ) (Pi.single 0 1) v u (Pi.single 1 1) := by
  have h1 := (abs_le.1 (abs_tipX H.τ0 H.τ1 H.t0.le H.t1)).2
  have := H.xj; have := H.yj; have := H.yj'; have := H.S.b; have := H.S.a; have := H.S.e; have := H.S.g; have := H.r0; have := H.r1
  refine H.entersAll hu hv inner_j (.inr (.inr ⟨?_, ?_⟩)) (.inl (by linarith only [this]))
    (row_right H.S.g (by linarith) H.S.e' (by linarith) (by linarith))
    (row_upper H.S.a (by linarith) H.S.b' (by linarith) (by linarith)) (.inr (.inr ⟨?_, ?_⟩))
  · rw [outer_tip H.hr, outer_j, inner_j]; simp only [area, cons_val_zero, cons_val_one]; ring
  · rw [outer_tip H.hr, outer_j, inner_j]
    simp [outerV, innerV]
    linarith only [this, mul_nonneg (sub_nonneg.2 h1) (by linarith : 0 ≤ 56 / 25 + 137 / 25 * r)]
  · rw [hu, outer_j, inner_j]; simp only [area, cons_val_zero, cons_val_one]; ring
  · rw [hu, outer_j, inner_j]
    have k := H.S.q
    have k1 := H.S.s
    have k2 := mul_nonneg k.le H.r0
    simp [outerV, innerV]
    linarith

end

/-! ## The slide -/

/-- The coordinates of the seven vertices: the tip, the axes, and the points `A i`. -/
noncomputable def coords (q : Fin 3 → Fin 3 → ℝ) (τ : ℝ) : Unit ⊕ Fin 3 ⊕ Fin 3 → Fin 3 → ℝ :=
  Sum.elim (fun _ _ => τ) (Sum.elim (fun l => Pi.single l 1) q)

/-- The seven points of the copy. The four points that depend on `q` or that are hidden are hypotheses. -/
theorem Pentagon.isRupert {p : Fin 3 → ℝ³} {L : ℝ} (hL : L ≠ 0) (hp : ∀ i j, ⟪p i, p j⟫ = if i = j then L ^ 2 else 0) {q : Fin 3 → Fin 3 → ℝ} {Xi Yi Xj Yj r t τ : ℝ}
    (H : Pentagon Xi Yi Xj Yj r t τ) (hu : outer r t (q 0) = ![Xi, Yi]) (hv : outer r t (q 1) = ![Xj, Yj]) (σ : Equiv.Perm (Fin 3))
    (hB : EntersAll r t (Pi.single 1 1) (fun _ => τ) (Pi.single 0 1) (q 1) (q 0) (Pi.single 2 1))
    (h0 : EntersAll r t (Pi.single 1 1) (fun _ => τ) (Pi.single 0 1) (q 1) (q 0) (q (σ 0) ∘ σ))
    (h1 : EntersAll r t (Pi.single 1 1) (fun _ => τ) (Pi.single 0 1) (q 1) (q 0) (q (σ 1) ∘ σ))
    (h2 : EntersAll r t (Pi.single 1 1) (fun _ => τ) (Pi.single 0 1) (q 1) (q 0) (q (σ 2) ∘ σ)) : IsRupert (univ.image fun i => ∑ k, coords q τ i k • p k) := by
  refine isRupert_of_enters hL hp (coords q τ) σ (r := r) (t := t) (.inr (.inl 1)) (.inl ()) (.inr (.inl 0)) (.inr (.inr 1)) (.inr (.inr 0)) ?_
  change ∀ i, EntersAll r t (Pi.single 1 1) (fun _ => τ) (Pi.single 0 1) (q 1) (q 0) (coords q τ i ∘ σ)
  have cases3 : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide
  rintro (- | l | l)
  · exact H.inside_tip hu hv
  · obtain ⟨m, rfl⟩ := σ.surjective l
    have e : (coords q τ (.inr (.inl (σ m))) ∘ σ) = Pi.single m 1 := by
      ext k; simp [coords, Pi.single_apply]
    rw [e]
    rcases cases3 m with rfl | rfl | rfl
    exacts [H.inside_i hu hv, H.inside_j hu hv, hB]
  · obtain ⟨m, rfl⟩ := σ.surjective l
    change EntersAll r t (Pi.single 1 1) (fun _ => τ) (Pi.single 0 1) (q 1) (q 0) (q (σ m) ∘ σ)
    rcases cases3 m with rfl | rfl | rfl
    exacts [h0, h1, h2]

/-- The matrix `q` is close to the matrix with `z` on the diagonal and `x` elsewhere. -/
def Close (e : ℝ) (q : Fin 3 → Fin 3 → ℝ) (z x : ℝ) : Prop := ∀ i j, |q i j - if i = j then z else x| ≤ e

/-- Where the point `A i` of the copy is. -/
theorem inner_i_bounds {z x τ r t : ℝ} (h : Tri z x) (H : Times τ r t) {w : Fin 3 → ℝ} (hw : Near (radius τ) w z x x) :
    1 ≤ sx w + t * sf w ∧ sx w + t * sf w ≤ 13 / 5 ∧ 8 / 5 ≤ sy w - r * (t * sf w) ∧ sy w - r * (t * sf w) ≤ 2 := by
  obtain ⟨-, f3, f4⟩ := bounds_i hw
  obtain ⟨f1, f2⟩ := speed_i h H.τ0 hw
  obtain ⟨d1, d2, d3, d4⟩ := H.products f1 f2
  obtain ⟨m1, -, m3⟩ := H.rt
  have h4 := H.τ0
  have h5 := H.t0
  have h6 := H.t1
  rw [abs_le] at f3 f4
  unfold radius at f3 f4
  obtain ⟨T1, T2, T3⟩ := h
  clear hw H
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Where the point `A j` of the copy is. -/
theorem inner_j_bounds {z x τ r t : ℝ} (h : Tri z x) (H : Times τ r t) {w : Fin 3 → ℝ} (hw : Near (radius τ) w x z x) :
    14 / 5 ≤ sx w + t * sf w ∧ 1 ≤ sy w - r * (t * sf w) ∧ sy w - r * (t * sf w) ≤ 13 / 10 := by
  obtain ⟨-, g3, g4⟩ := bounds_j hw
  obtain ⟨g1, g2⟩ := speed_j h H.τ0 hw
  obtain ⟨d1, d2, d3, d4⟩ := H.products g1 g2
  obtain ⟨m1, -, m3⟩ := H.rt
  have h4 := H.τ0
  have h5 := H.t0
  have h6 := H.t1
  rw [abs_le] at g3 g4
  unfold radius at g3 g4
  obtain ⟨T1, T2, T3⟩ := h
  clear hw H
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The outer pentagon near the family. -/
theorem pentagon_near {z x r t τ : ℝ} (h : Tri z x) (H : Times τ r t) (hr : r * (1 - 187 / 50 * τ) = 217 / 100 * τ) {u v : Fin 3 → ℝ} (hu : Near (radius τ) u z x x) (hv : Near (radius τ) v x z x) :
    Pentagon (sx u - t * sf u) (sy u + r * (t * sf u)) (sx v - t * sf v) (sy v + r * (t * sf v)) r t τ := by
  have hS := slopes h H hu hv
  obtain ⟨-, g3, g4⟩ := bounds_j hv
  obtain ⟨g1, g2⟩ := speed_j h H.τ0 hv
  obtain ⟨d1, d2, d3, d4⟩ := H.products g1 g2
  obtain ⟨m1, -, m3⟩ := H.rt
  have h4 := H.τ0
  have h5 := H.t0
  have h6 := H.t1
  rw [abs_le] at g3 g4
  unfold radius at g3 g4
  obtain ⟨T1, T2, T3⟩ := h
  refine ⟨hS, H, hr, ?_, ?_, ?_⟩ <;> clear hS hr hu hv H <;> linarith

/-- The two sides at the corner `A i`, for the point `A i` of the copy. -/
theorem moving_i {r t τ U V : ℝ} {u v u' : Fin 3 → ℝ} (H : Pentagon (sx u - t * sf u) (sy u + r * (t * sf u)) (sx v - t * sf v) (sy v + r * (t * sf v)) r t τ)
    (hU : (sx u - sx u') / 2 = U) (hV : (sy u - sy u') / 2 = V) (hV0 : 0 < V) (hF : 0 ≤ (sf u + sf u') / 2) (h1 : U - 29 / 10 * V < t * ((sf u + sf u') / 2)) (h2 : t * ((sf u + sf u') / 2) < U + 17 / 20 * V) :
    ((sy u + r * (t * sf u)) - (sy v + r * (t * sf v))) * ((sx u' + t * sf u') - (sx v - t * sf v)) +
        ((sx v - t * sf v) - (sx u - t * sf u)) * ((sy u' - r * (t * sf u')) - (sy v + r * (t * sf v))) < 0 ∧
      (sx u - t * sf u) * ((sy u' - r * (t * sf u')) - 1) - ((sy u + r * (t * sf u)) - 1) * (sx u' + t * sf u') < 0 := by
  have k0 := mul_nonneg H.t0.le hF
  have k1 := corner_i_upper H.S.a H.S.b hV0 H.r0 k0 h2
  have k2 := corner_i_left (S := sy u + r * (t * sf u) - 1) (by linarith only [H.S.q, H.S.s]) H.S.s' hV0 H.r0 k0 h1
  subst hU hV
  exact ⟨by linear_combination 2 * k1, by linear_combination 2 * k2⟩

/-- The two sides at the corner `A j`, for the point `A j` of the copy. -/
theorem moving_j {r t τ W Z : ℝ} {u v v' : Fin 3 → ℝ} (H : Pentagon (sx u - t * sf u) (sy u + r * (t * sf u)) (sx v - t * sf v) (sy v + r * (t * sf v)) r t τ)
    (hW : (sx v' - sx v) / 2 = W) (hZ : (sy v' - sy v) / 2 = Z) (hH : 0 ≤ -(sf v + sf v') / 2)
    (h1 : W + 32 / 25 * Z < t * ((1 - 32 / 25 * r) * (-(sf v + sf v') / 2))) (h2 : W - 7 / 4 * Z < t * ((1 - 32 / 25 * r) * (-(sf v + sf v') / 2))) :
    ((sy v + r * (t * sf v)) - -(157 / 100 * (r * t))) * ((sx v' + t * sf v') - (sx v - t * sf v)) -
        ((sx v - t * sf v) - (1 + 157 / 100 * t)) * ((sy v' - r * (t * sf v')) - (sy v + r * (t * sf v))) < 0 ∧
      ((sy u + r * (t * sf u)) - (sy v + r * (t * sf v))) * ((sx v' + t * sf v') - (sx v - t * sf v)) +
        ((sx v - t * sf v) - (sx u - t * sf u)) * ((sy v' - r * (t * sf v')) - (sy v + r * (t * sf v))) < 0 := by
  have k0 := mul_nonneg H.t0.le hH
  have k3 := corner_j_upper H.S.a (by linarith only [H.S.a, H.S.b]) H.S.b' H.r0 k0 h1 h2
  have k4 := corner_j_right H.S.g (by linarith only [H.S.g, H.S.e]) H.S.e' H.r0 k0 h1 h2
  subst hW hZ
  exact ⟨by linear_combination 2 * k4, by linear_combination 2 * k3⟩

/-- **The slide.** The outer copy is the solid. The inner copy is its image under the permutation `σ` of the axes. The point `A 0` moves by `(-U, -V)` and `A 1` by `(W, Z)`. -/
theorem isRupert_of_test {p : Fin 3 → ℝ³} {L : ℝ} (hL : L ≠ 0) (hp : ∀ i j, ⟪p i, p j⟫ = if i = j then L ^ 2 else 0) {q : Fin 3 → Fin 3 → ℝ} {z x τ m M κ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 24)
    (h : Tri z x) (hm : Range z m M κ) (hq : Close (radius τ) q z x) (σ : Equiv.Perm (Fin 3)) (hT : Test ((sx (q 0) - sx (q (σ 0) ∘ σ)) / 2) ((sy (q 0) - sy (q (σ 0) ∘ σ)) / 2)
      ((sx (q (σ 1) ∘ σ) - sx (q 1)) / 2) ((sy (q (σ 1) ∘ σ) - sy (q 1)) / 2))
    (hQ : Quick κ (radius τ) ((sx (q 0) - sx (q (σ 0) ∘ σ)) / 2) ((sy (q 0) - sy (q (σ 0) ∘ σ)) / 2) ((sx (q (σ 1) ∘ σ) - sx (q 1)) / 2) ((sy (q (σ 1) ∘ σ) - sy (q 1)) / 2)
      (137 / 50 * |((q (σ 0) ∘ σ) 0 - q 0 0) / 2| + 117 / 100 * |((q (σ 0) ∘ σ) 1 - q 0 1) / 2| + |((q (σ 0) ∘ σ) 2 - q 0 2) / 2|)) :
    IsRupert (univ.image fun i => ∑ k, coords q τ i k • p k) := by
  have hd : 0 < 1 - 187 / 50 * τ := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r * (1 - 187 / 50 * τ) = 217 / 100 * τ := ⟨217 / 100 * τ / (1 - 187 / 50 * τ), div_mul_cancel₀ _ hd.ne'⟩
  have r0 : 0 ≤ r := nonneg_of_mul_nonneg_left (by rw [hr]; positivity) hd
  have r1 : r ≤ 643 / 250 * τ := by
    refine le_of_mul_le_mul_right ?_ hd
    rw [hr]; linarith only [h0, mul_nonneg h0 (sub_nonneg.2 h1)]
  have hq' : Close (radius τ) (fun i => q (σ i) ∘ σ) z x := fun i j => by simpa only [Function.comp, EmbeddingLike.apply_eq_iff_eq] using hq (σ i) (σ j)
  have n0 : ∀ {q : Fin 3 → Fin 3 → ℝ}, Close (radius τ) q z x → Near (radius τ) (q 0) z x x := fun hq => ⟨by simpa using hq 0 0, by simpa using hq 0 1, by simpa using hq 0 2⟩
  have n1 : ∀ {q : Fin 3 → Fin 3 → ℝ}, Close (radius τ) q z x → Near (radius τ) (q 1) x z x := fun hq => ⟨by simpa using hq 1 0, by simpa using hq 1 1, by simpa using hq 1 2⟩
  have n2 : ∀ {q : Fin 3 → Fin 3 → ℝ}, Close (radius τ) q z x → Near (radius τ) (q 2) x x z := fun hq => ⟨by simpa using hq 2 0, by simpa using hq 2 1, by simpa using hq 2 2⟩
  have nu := n0 hq
  have nv := n1 hq
  have nu' : Near (radius τ) (q (σ 0) ∘ σ) z x x := n0 hq'
  have nv' : Near (radius τ) (q (σ 1) ∘ σ) x z x := n1 hq'
  have nw' : Near (radius τ) (q (σ 2) ∘ σ) x x z := n2 hq'
  obtain ⟨t, t0, t1, a1, a2, a3, a4⟩ := exists_time_near h hm h0 h1 r1 nu nv nu' nv' hT hQ
  have HT : Times τ r t := ⟨h0, h1, r0, r1, t0, t1.le⟩
  have f1 := (speed_i h h0 nu).1
  have g1 := (speed_j h h0 nv).1
  have f1' := (speed_i h h0 nu').1
  have g1' := (speed_j h h0 nv').1
  have H := pentagon_near h HT hr nu nv
  have hX := abs_tipX h0 h1 t0.le H.t1
  obtain ⟨k1, k2⟩ := moving_i H rfl rfl hT.2.1 (by linarith only [h0, t0, t1, f1, f1']) a1 a2
  obtain ⟨k3, k4⟩ := moving_j H rfl rfl (by linarith only [h0, t0, t1, g1, g1']) a3 a4
  obtain ⟨b1, b2, b3, b4⟩ := inner_i_bounds h HT nu'
  obtain ⟨c1, c2, c3⟩ := inner_j_bounds h HT nv'
  exact H.isRupert hL hp rfl rfl σ (H.of_rows rfl rfl inner_k (rows_hidden h HT hX nu nv)) (H.corner_i rfl rfl rfl b1 b2 b3 b4 k1 k2)
    (H.corner_j rfl rfl rfl c1 c2 c3 k3 k4) (H.of_rows rfl rfl rfl (rows_k h HT hX nu nv nw'))

end SlideCore
