module

public import MinimalityExtra.FourViews
public import MinimalityExtra.CapAgainstBase

/-!
# A tetrahedron with three caps and one outer face close to the hub

Proofs of `HeightsInFiveViewsOfTricappedNoperts`, `TricappedWithAcuteAngleBetweenTwoCapsIsLocallyRupert`, `TricappedWithImpossibleProductsIsLocallyRupert` and `TricappedWithHiddenHubIsLocallyRupert`. The notation is that of `MinimalityExtra.HubInFront` and `MinimalityExtra.FourViews`:
The numbers of the caps are `d` and `b`, and `e`, `f`, `g` are the coordinates of a view. A view is `dir x p q r = p l + q m + r w`, where `l`, `m`, `w` are the vectors from the hub to `1`, `2`, `3`.

* `Ranked`, `ranked`: The inequalities between the numbers of the caps, if the solid is not locally Rupert.
* `Above`: Two vertices are at least as high as two others. `above_23`, `above_56`, `above_26`: The views in which the outline is a quadrilateral.
* `first`, `second`, `third`, `fourth`, `fifth`: The five views. Each is a limit of such views.
* `Prods`, `prods`: The inequalities from the views along an edge and in the plane of the base.
* `isLocallyRupert_of_acute`: The theorem for the angle between two caps.
* `pair`, `sum_pair`: The table of the products of `l`, `m`, `w`.
* `hidden_outline`, `hidden_strict`, `hidden_weak`: The view in which the hub is hidden.
* `exA`, `exW`, `exB`, `exH`: Examples.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace Minimality.OneCloseOuterFace

open Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.ViewsAlongAHubFace Minimality.FourViews

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g : ℝ³} {p q r y z : ℝ}

/-! ### The numbers of the caps -/

/-- Inequalities between the numbers of the caps. -/
structure Ranked (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) : Prop where
  d2 : 1 ≤ d 2
  d3 : Close d b
  h12 : b 1 2 ≤ d 1
  h13 : b 1 3 < d 1
  h23 : b 2 3 ≤ d 2
  lt : b 2 3 < b 1 3
  h21 : d 2 < b 2 1
  h31 : d 3 < b 3 1
  fold : 1 ≤ d 2 / b 2 1 + d 3 / b 3 1
  guard : d 2 * d 3 < b 3 1

theorem ranked (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : Close d b) (ne : b 1 3 < d 1 ∨ 1 < d 2) : Ranked d b := by
  have h21 := lt_of_fold F h12
  have h13 : b 1 3 < d 1 := by
    refine lt_of_le_of_ne (LevelOfACorner.ranking hS F hN h12 h23).1 fun h => hN ?_
    exact FaceParallelToABaseEdge.isLocallyRupert_of_parallel F.T.rot.rot.swap hS.injective h (Or.inl (by rcases ne with k | k <;> [exact absurd h k.ne; exact k.ne']))
  obtain ⟨lt, G⟩ := guard hS F hN h12 h23 h3.le h3.lt_or
  exact ⟨h3.d2 hS F hN h12 h23, h3, h12, h13, h23, lt, h21, one_lt_of_fold F.T.ik h13.le F.T.ci.b1 F.T.ck.b0, folds F.T.rot.swap hS.injective hN, G⟩

/-! ### Views -/

/-- The view `p l + q m + r w`. -/
noncomputable def dir (x : Fin 7 → ℝ³) (p q r : ℝ) : ℝ³ := p • (x 1 - x 0) + q • (x 2 - x 0) + r • (x 3 - x 0)

theorem inner_dir (m : ℝ³) (p q r : ℝ) : ⟪m, dir x p q r⟫ = p * ⟪m, x 1 - x 0⟫ + q * ⟪m, x 2 - x 0⟫ + r * ⟪m, x 3 - x 0⟫ := by
  simp only [dir, inner_add_right, real_inner_smul_right]

theorem dir_coords (F : Frame x d b e f g) (p q r : ℝ) : ⟪e, dir x p q r⟫ = p ∧ ⟪f, dir x p q r⟫ = q ∧ ⟪g, dir x p q r⟫ = r := by
  simp only [inner_dir, F.e1, F.e2, F.e3, F.f1, F.f2, F.f3, F.g1, F.g2, F.g3]
  exact ⟨by ring, by ring, by ring⟩

theorem dir_eq_ray (y z : ℝ) : dir x (-1) y z = ray x y z := by rw [dir, ray]; module

/-- The vertices `i` and `j` are at least as high as `a` and `c`. -/
def Above (x : Fin 7 → ℝ³) (u : ℝ³) (a c i j : Fin 7) : Prop := (0 ≤ ⟪x i - x a, u⟫ ∧ 0 ≤ ⟪x i - x c, u⟫) ∧ 0 ≤ ⟪x j - x a, u⟫ ∧ 0 ≤ ⟪x j - x c, u⟫

theorem Above.max_le_min {u : ℝ³} {a c i j : Fin 7} (h : Above x u a c i j) : max ⟪u, x a⟫ ⟪u, x c⟫ ≤ min ⟪u, x i⟫ ⟪u, x j⟫ := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  simp only [real_inner_comm, inner_sub_right] at h1 h2 h3 h4
  exact max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))

/-- The limit of views. -/
theorem Above.lim {a c i j : Fin 7} {P Q R : ℝ} (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Above x (dir x (p + ε * P) (q + ε * Q) (r + ε * R)) a c i j) : Above x (dir x p q r) a c i j := by
  have k : ∀ m : ℝ³, (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ⟪m, dir x (p + ε * P) (q + ε * Q) (r + ε * R)⟫) → 0 ≤ ⟪m, dir x p q r⟫ := fun m hm => by
    have := lim0 (f := fun ε => ⟪m, dir x (p + ε * P) (q + ε * Q) (r + ε * R)⟫) (by simp only [inner_dir]; fun_prop) hm
    simpa using this
  exact ⟨⟨k _ (h.mono fun _ h => h.1.1), k _ (h.mono fun _ h => h.1.2)⟩, k _ (h.mono fun _ h => h.2.1), k _ (h.mono fun _ h => h.2.2)⟩

/-- The heights from `ViewAlongAHubEdge.front`. -/
theorem above_of_front {u : ℝ³} {i j k l : Fin 7} (h : (0 ≤ ⟪u, x k - x j⟫ ∧ 0 ≤ ⟪u, x i - x j⟫) ∧ 0 ≤ ⟪u, x k - x l⟫ ∧ 0 ≤ ⟪u, x i - x l⟫) : Above x u j l i k := by
  simp only [Above, real_inner_comm u]
  exact ⟨⟨h.1.2, h.2.2⟩, h.1.1, h.2.1⟩

/-- The outline `2 0 3 1`: The segment `23` is in front. -/
theorem above_23 (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (s : 0 < y + z - 1) (h035 : d 1 * y < b 1 2) (h025 : d 1 * z < b 1 3) (h036 : d 2 < b 2 1 * y)
    (h024 : d 3 < b 3 1 * z) (h136 : d 2 * (y + z - 1) < y) (h124 : d 3 * (y + z - 1) < z) : Above x (dir x (-1) y z) 0 1 2 3 := by
  rw [dir_eq_ray]
  obtain ⟨⟨s123, s035, s025, s036, -⟩, s024, -, -, s136, s124⟩ := face_signs hS F y z
  have O : HasOutline x (ray x y z) ![2, 0, 3, 1] := QuadOutline.outline4 (ray_ne F y z)
    (side_of_signs s025 s024 (by linarith) (by linarith) 2 0) (side_of_signs s035 s036 (by linarith) (by linarith) 0 3)
    (side_of_signs s123 s136 s (by linarith) 3 1) (side_of_signs s123 s124 s (by linarith) 1 2)
  have y0 : 0 < y := pos_of_mul_pos_right (F.T.cj.d0.trans h036) F.T.cj.b0.le
  have z0 : 0 < z := pos_of_mul_pos_right (F.T.ck.d0.trans h024) F.T.ck.b0.le
  have uu := real_inner_self_pos.2 O.1
  rw [inner_ray] at uu
  refine above_of_front (ViewAlongAHubEdge.front hS.injective hN (by decide) O (A := y) (B := z) (C := y + z - 1) (E := 1) y0 z0 s one_pos (by ring) ?_)
  simp only [sub_self, inner_zero_right]
  linarith

/-- The outline `2 0 6 1`: The segment `26` is in front. -/
theorem above_26 (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (s : 0 < y + z - 1) (h025 : d 1 * z < b 1 3) (h036 : b 2 1 * y < d 2)
    (h024 : d 3 < b 3 1 * z) (h136 : y < d 2 * (y + z - 1)) (h124 : d 3 * (y + z - 1) < z) (y0 : 0 < y) : Above x (dir x (-1) y z) 0 1 2 6 := by
  rw [dir_eq_ray]
  obtain ⟨⟨s123, -, s025, s036, s016⟩, s024, -, -, s136, s124⟩ := face_signs hS F y z
  have z0 : 0 < z := pos_of_mul_pos_right (F.T.ck.d0.trans h024) F.T.ck.b0.le
  have t := add_pos (mul_pos F.T.cj.d0 z0) (mul_pos F.T.cj.b1 y0)
  have O : HasOutline x (ray x y z) ![2, 0, 6, 1] := QuadOutline.outline4 (ray_ne F y z)
    (side_of_signs s025 s024 (by linarith) (by linarith) 2 0) (side_of_signs s036 s016 (by linarith) (by linarith) 0 6)
    (side_of_signs s136 s016 (by linarith) (by linarith) 6 1) (side_of_signs s123 s124 s (by linarith) 1 2)
  have uu := mul_pos F.T.cj.b1 (real_inner_self_pos.2 O.1)
  rw [inner_ray] at uu
  have cap := F.T.cj.inner (ray x y z)
  refine above_of_front (ViewAlongAHubEdge.front hS.injective hN (by decide) O (A := b 2 3 * y + z * d 2) (B := z * D d b 2 1 3) (C := b 2 3 * (y + z - 1) + z) (E := b 2 3 + z * b 2 1)
    (by linarith) (mul_pos z0 F.T.cj.D0) (by linarith [mul_pos F.T.cj.b1 s]) (by linarith [F.T.cj.b1, mul_pos z0 F.T.cj.b0]) (by simp only [D]; ring) ?_)
  simp only [sub_self, inner_zero_right]
  rw [mul_assoc, cap]
  linarith

/-- The outline `0 6 3 5`: The segment `56` is in front. -/
theorem above_56 (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (s : 0 < p + q + r) (r0 : r < 0) (h1 : d 2 * r + b 2 3 * q < 0) (h2 : q < d 2 * (p + q + r))
    (h3 : p < d 1 * (p + q + r)) (h4 : d 1 * r + b 1 3 * p < 0) (h5 : 0 < d 2 * p + b 2 1 * q) (h6 : 0 < d 1 * q + b 1 2 * p) : Above x (dir x p q r) 0 3 5 6 := by
  obtain ⟨ce, cf, cg⟩ := dir_coords F p q r
  have O : HasOutline x (dir x p q r) ![0, 6, 3, 5] := by
    apply LevelOfACorner.outline_cap hS F <;> simp only [ce, cf, cg] <;> assumption
  have O' : HasOutline x (dir x p q r) ![5, 0, 6, 3] := QuadOutline.outline4 O.1 (O.2 3) (O.2 0) (O.2 1) (O.2 2)
  have Δ := sub_pos.2 F.T.ij
  have uu := mul_pos Δ (real_inner_self_pos.2 O.1)
  rw [inner_dir] at uu
  have cap5 := F.T.ci.inner (dir x p q r)
  have cap6 := F.T.cj.inner (dir x p q r)
  refine above_of_front (ViewAlongAHubEdge.front hS.injective hN (by decide) O' (A := (d 2 * p + b 2 1 * q) * D d b 1 2 3) (B := (d 1 * q + b 1 2 * p) * D d b 2 1 3)
    (C := (d 2 * p + b 2 1 * q) + (d 1 * q + b 1 2 * p) + (b 1 2 * b 2 1 - d 1 * d 2) * (p + q + r))
    (E := (d 1 * q + b 1 2 * p) * b 2 3 + (d 2 * p + b 2 1 * q) * b 1 3 - (b 1 2 * b 2 1 - d 1 * d 2) * r)
    (mul_pos h5 F.T.ci.D0) (mul_pos h6 F.T.cj.D0) (by linarith [mul_pos Δ s])
    (by linarith [mul_pos h6 F.T.cj.b1, mul_pos h5 F.T.ci.b1, mul_pos Δ (neg_pos.2 r0)]) (by simp only [D]; ring) ?_)
  simp only [sub_self, inner_zero_right]
  rw [mul_assoc, mul_assoc, cap5, cap6]
  linarith

/-! ### The five views -/

theorem pos_right : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin

/-- The product of `d 3` with the third coordinate. -/
theorem small {d₃ y z : ℝ} (h0 : 0 < d₃) (h3 : d₃ ≤ 1) (y1 : y < 1) (z0 : 0 < z) : d₃ * (y + z - 1) < z := by
  have := mul_pos h0 (sub_pos.2 y1)
  have := mul_nonneg (sub_nonneg.2 h3) z0.le
  linarith

/-- **The first view**, in the planes of `036` and `024`. -/
theorem first (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (R : Ranked d b) (hy : b 2 1 * y = d 2) (hz : b 3 1 * z = d 3) : Above x (dir x (-1) y z) 0 1 2 3 := by
  have b21 := F.T.cj.b0
  have b31 := F.T.ck.b0
  have d1 := F.T.ci.d0
  have y0 : 0 < y := pos_of_mul_pos_right (hy ▸ F.T.cj.d0) b21.le
  have z0 : 0 < z := pos_of_mul_pos_right (hz ▸ F.T.ck.d0) b31.le
  have y1 : y < 1 := lt_of_mul_lt_mul_left (a := b 2 1) (by linarith [R.h21]) b21.le
  have s : 1 ≤ y + z := by
    have := R.fold
    rwa [← hy, ← hz, mul_div_cancel_left₀ _ b21.ne', mul_div_cancel_left₀ _ b31.ne'] at this
  have a1 : d 1 * y < b 1 2 := by
    refine lt_of_mul_lt_mul_left (a := b 2 1) ?_ b21.le
    linear_combination F.T.ij + d 1 * hy
  have a2 : d 1 * z < b 1 3 := by
    refine lt_of_mul_lt_mul_left (a := b 3 1) ?_ b31.le
    linear_combination F.T.ik + d 1 * hz
  have a3 : d 2 * z < 1 := by
    refine lt_of_mul_lt_mul_left (a := b 3 1) ?_ b31.le
    linear_combination R.guard + d 2 * hz
  have a4 : 0 < y - d 2 * (y + z - 1) := by
    have := mul_nonneg (sub_nonneg.2 R.d2) (sub_pos.2 y1).le
    linarith
  refine Above.lim (P := 0) (Q := 1) (R := 1) ?_
  filter_upwards [pos_right, ev0 (f := fun ε => b 1 2 - d 1 * (y + ε)) (by fun_prop) (by simpa using a1), ev0 (f := fun ε => b 1 3 - d 1 * (z + ε)) (by fun_prop) (by simpa using a2),
    ev0 (f := fun ε => y + ε - d 2 * (y + ε + (z + ε) - 1)) (by fun_prop) (by simpa using a4), ev0 (f := fun ε => 1 - (y + ε)) (by fun_prop) (by simpa using y1)] with ε e0 e1 e2 e3 e4
  rw [mul_zero, add_zero, mul_one]
  exact above_23 hS F hN (by linarith) (by linarith) (by linarith) (by linarith [mul_pos b21 e0]) (by linarith [mul_pos b31 e0]) (by linarith) (small F.T.ck.d0 R.d3.le (by linarith) (by linarith))

/-- **The second view**, in the planes of `025` and `016`. -/
theorem second (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (R : Ranked d b) (hz : d 1 * z = b 1 3) (hq : b 2 3 * q = d 2 * z) : Above x (dir x 1 q (-z)) 0 3 5 6 := by
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have b23 := F.T.cj.b1
  have z0 : 0 < z := pos_of_mul_pos_right (hz ▸ F.T.ci.b1) d1.le
  have z1 : z < 1 := lt_of_mul_lt_mul_left (a := d 1) (by linarith [R.h13]) d1.le
  have q0 : 0 < q := pos_of_mul_pos_right (hq ▸ mul_pos d2 z0) b23.le
  have qz : z ≤ q := by
    refine le_of_mul_le_mul_left (a := b 2 3) ?_ b23
    rw [hq]; exact mul_le_mul_of_nonneg_right R.h23 z0.le
  have a1 : d 2 < d 1 * q := by
    refine lt_of_mul_lt_mul_left (a := b 2 3) ?_ b23.le
    have := mul_lt_mul_of_pos_left R.lt d2
    linear_combination this - d 1 * hq - d 2 * hz
  have a2 : 0 < d 2 * (1 + q - z) - q := by
    have := mul_nonneg (sub_nonneg.2 R.d2) q0.le
    have := mul_pos d2 (sub_pos.2 z1)
    linarith
  have a3 : 0 < d 1 * (1 + q - z) - 1 := by
    have := mul_pos d1 (sub_pos.2 z1)
    linarith [R.d2]
  refine Above.lim (P := 0) (Q := 0) (R := -1) ?_
  filter_upwards [pos_right, ev0 (f := fun ε => d 2 * (1 + q + (-z + -ε)) - q) (by fun_prop) (by simpa [← sub_eq_add_neg] using a2),
    ev0 (f := fun ε => d 1 * (1 + q + (-z + -ε)) - 1) (by fun_prop) (by simpa [← sub_eq_add_neg] using a3),
    ev0 (f := fun ε => 1 + q + (-z + -ε)) (by fun_prop) (by simp only [neg_zero, add_zero]; linarith)] with ε e0 e1 e2 e3
  rw [mul_zero, add_zero, add_zero, mul_neg_one]
  have k1 := mul_pos d1 e0
  have k2 := mul_pos d2 e0
  exact above_56 hS F hN e3 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith [mul_pos F.T.cj.b0 q0]) (by linarith [mul_pos d1 q0, F.T.ci.b0])

/-- **The third view**, in the planes of `136` and `235`. -/
theorem third (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (R : Ranked d b) : Above x (dir x (d 1) (d 2) (1 - d 1 - d 2)) 0 3 5 6 := by
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have a1 : 0 < -(d 2 * (1 - d 1 - d 2) + b 2 3 * d 2) := by
    have := mul_pos d2 (by linarith [R.lt, R.h13, R.d2] : 0 < d 1 + d 2 - 1 - b 2 3)
    linarith
  have a2 : 0 < -(d 1 * (1 - d 1 - d 2) + b 1 3 * d 1) := by
    have := mul_pos d1 (by linarith [R.h13, R.d2] : 0 < d 1 + d 2 - 1 - b 1 3)
    linarith
  refine Above.lim (P := -1) (Q := -1) (R := 2) ?_
  filter_upwards [pos_right, ev0 (f := fun ε => d 1 + ε * -1) (by fun_prop) (by simpa using d1), ev0 (f := fun ε => d 2 + ε * -1) (by fun_prop) (by simpa using d2),
    ev0 (f := fun ε => -(d 2 * (1 - d 1 - d 2 + ε * 2) + b 2 3 * (d 2 + ε * -1))) (by fun_prop) (by simpa using a1),
    ev0 (f := fun ε => -(d 1 * (1 - d 1 - d 2 + ε * 2) + b 1 3 * (d 1 + ε * -1))) (by fun_prop) (by simpa using a2),
    ev0 (f := fun ε => -(1 - d 1 - d 2 + ε * 2)) (by fun_prop) (by simp only [zero_mul, add_zero]; linarith [R.d2])] with ε e0 e1 e2 e3 e4 e5
  have s : d 1 + ε * -1 + (d 2 + ε * -1) + (1 - d 1 - d 2 + ε * 2) = 1 := by ring
  exact above_56 hS F hN (by rw [s]; exact one_pos) (by linarith) (by linarith) (by rw [s]; linarith) (by rw [s]; linarith) (by linarith)
    (by linarith [mul_pos d2 e1, mul_pos F.T.cj.b0 e2]) (by linarith [mul_pos d1 e2, mul_pos F.T.ci.b0 e1])

/-- **The fourth view**, in the planes of `025` and `136`. -/
theorem fourth (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (R : Ranked d b) (hz : d 1 * z = b 1 3) (hy : (d 2 - 1) * y = d 2 * (1 - z)) (h : b 2 1 * y < d 2) :
    Above x (dir x (-1) y z) 0 1 2 6 := by
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have z0 : 0 < z := pos_of_mul_pos_right (hz ▸ F.T.ci.b1) d1.le
  have z1 : z < 1 := lt_of_mul_lt_mul_left (a := d 1) (by linarith [R.h13]) d1.le
  have k := hy ▸ mul_pos d2 (sub_pos.2 z1)
  have y0 : 0 < y := pos_of_mul_pos_right k (sub_nonneg.2 R.d2)
  have c0 : 0 < d 2 - 1 := pos_of_mul_pos_left k y0.le
  have y1 : y < 1 := lt_of_mul_lt_mul_left (a := b 2 1) (by linarith [R.h21]) F.T.cj.b0.le
  obtain ⟨t, ht⟩ : ∃ t, (d 2 - 1) * t = d 2 + 1 := ⟨_, mul_div_cancel₀ _ c0.ne'⟩
  have s : 0 < y + z - 1 := pos_of_mul_pos_right (a := d 2) (by linarith) d2.le
  have a1 : d 3 < b 3 1 * z := by
    refine lt_of_mul_lt_mul_left (a := d 1) ?_ d1.le
    linear_combination F.T.ik - b 3 1 * hz
  have t0 : 0 < t := pos_of_mul_pos_right (by rw [ht]; linarith) c0.le
  refine Above.lim (P := 0) (Q := t) (R := -1) ?_
  filter_upwards [pos_right, ev0 (f := fun ε => y + ε * t + (z + ε * -1) - 1) (by fun_prop) (by simpa using s), ev0 (f := fun ε => d 2 - b 2 1 * (y + ε * t)) (by fun_prop) (by simpa using h),
    ev0 (f := fun ε => b 3 1 * (z + ε * -1) - d 3) (by fun_prop) (by simpa using a1), ev0 (f := fun ε => 1 - (y + ε * t)) (by fun_prop) (by simpa using y1),
    ev0 (f := fun ε => z + ε * -1) (by fun_prop) (by simpa using z0)] with ε e0 e1 e2 e3 e4 e5
  rw [mul_zero, add_zero]
  exact above_26 hS F hN e1 (by linarith [mul_pos d1 e0]) (by linarith) (by linarith) (by linear_combination e0 - hy - ε * ht) (small F.T.ck.d0 R.d3.le (by linarith) e5)
    (by linarith [mul_pos e0 t0])

/-- **The fifth view**, in the plane of `025`. -/
theorem fifth (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (R : Ranked d b) (hz : d 1 * z = b 1 3) (h1 : b 1 2 < d 1 * y) (h2 : (d 2 - 1) * y ≤ d 2 * (1 - z))
    (h3 : d 3 * (y - 1) ≤ (1 - d 3) * z) : Above x (dir x (-1) y z) 1 5 2 3 := by
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have d3 := F.T.ck.d0
  have z0 : 0 < z := pos_of_mul_pos_right (hz ▸ F.T.ci.b1) d1.le
  have z1 : z < 1 := lt_of_mul_lt_mul_left (a := d 1) (by linarith [R.h13]) d1.le
  refine Above.lim (P := 0) (Q := -y) (R := (1 - z) / 2) ?_
  filter_upwards [pos_right, ev0 (f := fun ε => 1 - ε) (by fun_prop) (by simp), ev0 (f := fun ε => d 1 * (y + ε * -y) - b 1 2) (by fun_prop) (by simpa using h1)] with ε e0 e1 e2
  rw [mul_zero, add_zero]
  have w0 := mul_pos e0 (sub_pos.2 z1)
  have a1 : b 1 3 < d 1 * (z + ε * ((1 - z) / 2)) := by linarith [mul_pos d1 w0]
  have a2 : d 2 < b 2 1 * (y + ε * -y) := by
    refine lt_of_mul_lt_mul_left (a := d 1) ?_ d1.le
    linarith [F.T.ij, mul_pos F.T.cj.b0 e2]
  have a3 : d 3 < b 3 1 * (z + ε * ((1 - z) / 2)) := by
    refine lt_of_mul_lt_mul_left (a := d 1) ?_ d1.le
    linarith [F.T.ik, mul_pos F.T.ck.b0 (sub_pos.2 a1)]
  have s := sum_pos hS F hN a2 a3
  have a4 := mul_nonneg e1.le (sub_nonneg.2 h2)
  have a5 := mul_nonneg e1.le (sub_nonneg.2 h3)
  have a6 := mul_pos d2 w0
  have a7 := mul_nonneg (sub_nonneg.2 R.d3.le) w0.le
  have a8 := mul_pos e0 d3
  have a9 := mul_nonneg (sub_nonneg.2 R.d3.le) (mul_pos e0 z0).le
  have a10 := mul_pos a8 (pos_of_mul_pos_right (F.T.ci.b0.trans h1) d1.le)
  obtain ⟨ce, cf, cg⟩ := dir_coords F (-1) (y + ε * -y) (z + ε * ((1 - z) / 2))
  have s' : -1 + (y + ε * -y) + (z + ε * ((1 - z) / 2)) = y + ε * -y + (z + ε * ((1 - z) / 2)) - 1 := by ring
  have k := ViewAlongAHubEdge.heights_3125 (u := dir x (-1) (y + ε * -y) (z + ε * ((1 - z) / 2))) hS F hN (by rw [ce, cf, cg]; linarith)
    (by rw [ce, cf, cg, s']; linarith [mul_pos d1 (sub_pos.2 s)]) (by rw [ce, cf, cg]; linarith [mul_nonneg e0.le (sub_nonneg.2 R.d3.le)]) (by rw [ce, cf, cg]; linarith [mul_pos e0 d2])
    (by rw [ce, cf]; linarith) (by rw [ce, cg]; linarith)
  simp only [Above, real_inner_comm (dir x _ _ _)]
  exact ⟨⟨k.1.1, k.2.1⟩, k.1.2, k.2.2⟩

/-! ### Views along an edge and in the plane of the base -/

/-- Inequalities between the products. -/
structure Prods (x : Fin 7 → ℝ³) (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) : Prop where
  N0 : 0 < ⟪x 2 - x 0, x 3 - x 0⟫
  a0 : ⟪x 2 - x 0, x 3 - x 0⟫ < ⟪x 1 - x 0, x 3 - x 0⟫
  V0 : ⟪x 1 - x 0, x 3 - x 0⟫ < ⟪x 3 - x 0, x 3 - x 0⟫
  A0 : ⟪x 1 - x 0, x 3 - x 0⟫ < ⟪x 1 - x 0, x 2 - x 0⟫
  L0 : ⟪x 1 - x 0, x 3 - x 0⟫ < ⟪x 1 - x 0, x 1 - x 0⟫
  E0 : ⟪x 2 - x 0, x 3 - x 0⟫ < ⟪x 2 - x 0, x 2 - x 0⟫
  low : 0 ≤ ⟪x 2 - x 0, dir x 1 (-(1 - d 3 / b 3 1)) (-(d 3 / b 3 1))⟫
  cap : 0 ≤ ⟪x 4 - x 0, dir x 1 (-(b 1 2 / d 1)) (-(1 - b 1 2 / d 1))⟫
  side : 0 ≤ ⟪x 6 - x 0, dir x (-1) 0 1⟫

theorem prods (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (R : Ranked d b) : Prods x d b := by
  have d1 := F.T.ci.d0
  have b31 := F.T.ck.b0
  obtain ⟨N0, a0, V0, -⟩ := products hS F hN R.h12 R.h23 R.d3 (Or.inl R.h13)
  obtain ⟨⟨L0, E0⟩, ⟨A0, -⟩, -⟩ := PathInTheBasePlane.order F.T hS.injective hN R.h12 R.h13.le R.h23
  have e1 : b 3 1 * (d 3 / b 3 1) = d 3 := mul_div_cancel₀ _ b31.ne'
  have e2 : d 1 * (b 1 2 / d 1) = b 1 2 := mul_div_cancel₀ _ d1.ne'
  obtain ⟨o1, -, -, -⟩ := interval F.T.rot.swap hS.injective hN R.h31 (s := d 3 / b 3 1) e1.ge ((div_le_one b31).2 R.h31.le) (by
    rw [← mul_div_assoc, div_le_iff₀ b31]; exact F.T.ik.le)
  obtain ⟨-, o2, -, -⟩ := interval F.T.rot hS.injective hN R.h21 (s := b 1 2 / d 1) (by
    rw [← mul_div_assoc, le_div_iff₀ d1]; linarith [F.T.ij]) ((div_le_one d1).2 R.h12) e2.le
  have o3 := Minimality.TricappedInterval.inner_cap_nonneg F.T.rot.rot hS.injective hN R.h31.le
  refine ⟨N0, a0, V0, A0, L0, E0, ?_, ?_, ?_⟩
  · convert o1 using 2; rw [view, dir]; module
  · convert o2 using 2; rw [view, dir]; module
  · convert o3 using 2; rw [dir]; module

/-! ### The angle between two caps -/

/-- The test for one view: `ray x y z` is perpendicular to `x 2 - x 0` and parallel to `025`. If the cap `6` is higher than the hub, then the solid is locally Rupert. -/
theorem isLocallyRupert_of_height (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : Close d b) (ne : b 1 3 < d 1 ∨ 1 < d 2) (hz : d 1 * z = b 1 3)
    (hy : ⟪x 2 - x 0, ray x y z⟫ = 0) (h6 : 0 < ⟪x 6 - x 0, ray x y z⟫) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  have R := ranked hS F hN h12 h23 h3 ne
  have P := prods hS F hN R
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have d3 := F.T.ck.d0
  have b21 := F.T.cj.b0
  have b31 := F.T.ck.b0
  have mm := P.N0.trans P.E0
  have N0 := P.N0
  have E0 := P.E0
  have c12 := real_inner_comm (x 1 - x 0) (x 2 - x 0)
  have c13 := real_inner_comm (x 1 - x 0) (x 3 - x 0)
  have c23 := real_inner_comm (x 2 - x 0) (x 3 - x 0)
  obtain ⟨u, hu⟩ : ∃ u, b 2 1 * u = d 2 := ⟨_, mul_div_cancel₀ _ b21.ne'⟩
  obtain ⟨v, hv⟩ : ∃ v, b 3 1 * v = d 3 := ⟨_, mul_div_cancel₀ _ b31.ne'⟩
  have hv' : d 3 / b 3 1 = v := by rw [div_eq_iff b31.ne', ← hv, mul_comm]
  have z1 : z < 1 := lt_of_mul_lt_mul_left (a := d 1) (by linarith [R.h13]) d1.le
  have z0 : 0 < z := pos_of_mul_pos_right (hz ▸ F.T.ci.b1) d1.le
  have u1 : u < 1 := lt_of_mul_lt_mul_left (a := b 2 1) (by linarith [R.h21]) b21.le
  have a1 : d 3 < b 3 1 * z := by
    refine lt_of_mul_lt_mul_left (a := d 1) ?_ d1.le
    linear_combination F.T.ik - b 3 1 * hz
  have vz : v < z := lt_of_mul_lt_mul_left (a := b 3 1) (by linarith) b31.le
  obtain ⟨⟨r1, -⟩, -, r4⟩ := first hS F hN R hu hv
  rw [dir_eq_ray] at r1 r4
  have low := P.low
  rw [hv', inner_dir] at low
  rw [inner_ray] at hy r1
  -- the view is before the plane of `036`
  have yu : y < u := by
    refine lt_of_mul_lt_mul_right (a := ⟪x 2 - x 0, x 2 - x 0⟫) ?_ mm.le
    linarith [mul_pos (sub_pos.2 vz) N0]
  -- the base is visible
  have s : 0 < y + z - 1 := by
    refine pos_of_mul_pos_left (b := ⟪x 2 - x 0, x 2 - x 0⟫) ?_ mm.le
    linarith [mul_pos (sub_pos.2 vz) (sub_pos.2 E0)]
  -- the face `136` is not visible
  have h136 : (d 2 - 1) * y ≤ d 2 * (1 - z) := by
    by_contra hn
    have hn := not_le.1 hn
    have c0 : 0 < d 2 - 1 := by
      refine lt_of_le_of_ne (sub_nonneg.2 R.d2) fun h => ?_
      rw [← h] at hn
      linarith [mul_pos d2 (sub_pos.2 z1)]
    obtain ⟨t, ht⟩ : ∃ t, (d 2 - 1) * t = d 2 * (1 - z) := ⟨_, mul_div_cancel₀ _ c0.ne'⟩
    have ty : t < y := lt_of_mul_lt_mul_left (a := d 2 - 1) (by linarith) c0.le
    obtain ⟨⟨r, -⟩, -⟩ := fourth hS F hN R hz ht (by linarith [mul_pos b21 (sub_pos.2 (ty.trans yu))])
    rw [dir_eq_ray, inner_ray] at r
    linarith [mul_pos (sub_pos.2 ty) mm]
  -- `3` is higher than `1`
  have h13 : 0 < ⟪x 3 - x 1, ray x y z⟫ := by
    rw [inner_ray, split (x := x) 3 1 (x 2 - x 0), split (x := x) 3 1 (x 1 - x 0), split (x := x) 3 1 (x 3 - x 0), c13, c23] at r4 ⊢
    linarith [mul_pos (sub_pos.2 yu) (sub_pos.2 P.A0), mul_pos (sub_pos.2 vz) (sub_pos.2 P.V0), mul_pos (sub_pos.2 yu) (sub_pos.2 P.a0), mul_pos (sub_pos.2 yu) N0]
  obtain ⟨ε, ⟨e0, e1⟩, k1, k2⟩ := ((pos_right.and (ev0 (f := fun ε => y + z - 1 - ε * 1) (by fun_prop) (by simpa using s))).and
    ((ev_height (y' := y - 1) (z' := z) h6).and (ev_height (y' := y - 1) (z' := z) h13))).exists
  have ey : (1 - ε) * y + ε * (y - 1) = y - ε := by ring
  have ez : (1 - ε) * z + ε * z = z := by ring
  rw [ey, ez] at k1 k2
  have g1 := mul_nonneg (sub_nonneg.2 R.d2) e0.le
  have g2 := mul_pos b21 (sub_pos.2 yu)
  have g3 := mul_pos b21 e0
  refine hN (hub_closed hS F R.h31 (y := y - ε) (z := z) (by linarith) (by linarith) a1.le hz.le (by linarith) (small d3 h3.le (by linarith) z0).le ?_ k1 k2)
  have : ⟪x 0 - x 2, ray x (y - ε) z⟫ = ε * ⟪x 2 - x 0, x 2 - x 0⟫ := by
    rw [show x 0 - x 2 = -(x 2 - x 0) by abel, inner_neg_left, inner_ray]; linear_combination -hy
  rw [this]; exact mul_pos e0 mm

theorem isLocallyRupert_of_acute (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : Close d b) (ne : b 1 3 < d 1 ∨ 1 < d 2)
    (h : ⟪x 2 - x 0, x 5 - x 0⟫ * ⟪x 2 - x 0, x 6 - x 0⟫ < ⟪x 2 - x 0, x 2 - x 0⟫ * ⟪x 5 - x 0, x 6 - x 0⟫) : IsLocallyRupert (univ.image x) := by
  have d1 := F.T.ci.d0
  have mm : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hS.injective.ne (by decide)))
  obtain ⟨z, hz⟩ : ∃ z, d 1 * z = b 1 3 := ⟨_, mul_div_cancel₀ _ d1.ne'⟩
  obtain ⟨y, hy⟩ : ∃ y, ⟪x 2 - x 0, x 2 - x 0⟫ * y = ⟪x 2 - x 0, x 1 - x 0⟫ - z * ⟪x 2 - x 0, x 3 - x 0⟫ := ⟨_, mul_div_cancel₀ _ mm.ne'⟩
  refine isLocallyRupert_of_height hS F h12 h23 h3 ne hz (y := y) (by rw [inner_ray]; linarith) ?_
  have c2 := F.T.ci.inner (x 2 - x 0)
  have c6 := F.T.ci.inner (x 6 - x 0)
  have k := mul_pos F.T.ci.D0 (sub_pos.2 h)
  rw [real_inner_comm (x 6 - x 0) (x 2 - x 0), real_inner_comm (x 6 - x 0) (x 5 - x 0)] at k
  refine pos_of_mul_pos_right (a := d 1 * ⟪x 2 - x 0, x 2 - x 0⟫) ?_ (mul_pos d1 mm).le
  rw [inner_ray]
  linear_combination k + ⟪x 2 - x 0, x 2 - x 0⟫ * c6 - ⟪x 6 - x 0, x 2 - x 0⟫ * c2 - ⟪x 2 - x 0, x 2 - x 0⟫ * ⟪x 6 - x 0, x 3 - x 0⟫ * hz
    - d 1 * ⟪x 6 - x 0, x 2 - x 0⟫ * hy + ⟪x 6 - x 0, x 2 - x 0⟫ * ⟪x 2 - x 0, x 3 - x 0⟫ * hz

/-! ### The table of the products -/

/-- The point with the coordinates `v`. -/
noncomputable def point (x : Fin 7 → ℝ³) (v : Fin 3 → ℝ) : ℝ³ := v 0 • (x 1 - x 0) + v 1 • (x 2 - x 0) + v 2 • (x 3 - x 0)

/-- The table of the products of the edges at the hub. -/
noncomputable def table (x : Fin 7 → ℝ³) (i j : Fin 3) : ℝ := ⟪x i.succ.castSucc.castSucc.castSucc - x 0, x j.succ.castSucc.castSucc.castSucc - x 0⟫

theorem sum_table (v p : Fin 3 → ℝ) : ∑ i, ∑ j, v i * p j * table x i j = ⟪point x p, point x v⟫ := by
  have t : ∀ i j, table x i j = ⟪(![x 1 - x 0, x 2 - x 0, x 3 - x 0] : Fin 3 → ℝ³) i, (![x 1 - x 0, x 2 - x 0, x 3 - x 0] : Fin 3 → ℝ³) j⟫ := fun i j => by
    fin_cases i <;> fin_cases j <;> rfl
  simp only [t, Fin.sum_univ_three, point, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [real_inner_comm (x 1 - x 0) (x 2 - x 0), real_inner_comm (x 1 - x 0) (x 3 - x 0), real_inner_comm (x 2 - x 0) (x 3 - x 0)]
  ring

theorem Above.table {u : ℝ³} {a c i j : Fin 7} {A C I J : ℝ} (h : Above x u a c i j) (ha : A = ⟪x a - x 0, u⟫) (hc : C = ⟪x c - x 0, u⟫) (hi : I = ⟪x i - x 0, u⟫) (hj : J = ⟪x j - x 0, u⟫) :
    max A C ≤ min I J := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  rw [split] at h1 h2 h3 h4
  exact max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))

/-! ### The hidden hub -/

/-- The conditions on the view for the outline `1 2 5 3 6`, except that the base is visible. -/
structure HiddenCell (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (y z : ℝ) : Prop where
  h035 : 0 < d 1 * y - b 1 2
  h025 : 0 < d 1 * z - b 1 3
  h136 : 0 < d 2 * (y + z - 1) - y
  h124 : 0 < z - d 3 * (y + z - 1)

/-- The outline `1 2 5 3 6`. -/
theorem hidden_outline (hS : Solid x) (F : Frame x d b e f g) (C : HiddenCell d b y z) : HasOutline x (ray x y z) ![1, 2, 5, 3, 6] := by
  obtain ⟨⟨s123, s035, s025, s036, s016⟩, -, -, s235, s136, s124⟩ := face_signs hS F y z
  have d1 := F.T.ci.d0
  have y0 : 0 < y := pos_of_mul_pos_right (by linarith [C.h035, F.T.ci.b0]) d1.le
  have z0 : 0 < z := pos_of_mul_pos_right (by linarith [C.h025, F.T.ci.b1]) d1.le
  have s : 0 < y + z - 1 := pos_of_mul_pos_right (by linarith [C.h136]) F.T.cj.d0.le
  have h036 : d 2 < b 2 1 * y := by
    refine lt_of_mul_lt_mul_left (a := d 1) ?_ d1.le
    linarith [F.T.ij, mul_pos F.T.cj.b0 C.h035]
  have k := add_pos (mul_pos F.T.cj.d0 z0) (mul_pos F.T.cj.b1 y0)
  have k' := mul_pos d1 s
  refine ⟨ray_ne F y z, fun l => ?_⟩
  fin_cases l
  exacts [side_of_signs s123 s124 s (by linarith [C.h124]) 1 2, side_of_signs s235 s025 (by linarith) (by linarith [C.h025]) 2 5, side_of_signs s235 s035 (by linarith) (by linarith [C.h035]) 5 3,
    side_of_signs s136 s036 C.h136 (by linarith) 3 6, side_of_signs s136 s016 C.h136 (by linarith) 6 1]

/-- **Unimodal.** Only `5` and `3` can be peaks. -/
theorem hidden_strict (hS : Solid x) (F : Frame x d b e f g) (C : HiddenCell d b y z) (h1 : 0 < ⟪x 2 - x 1, ray x y z⟫) (h2 : 0 < ⟪x 5 - x 2, ray x y z⟫) (h3 : 0 < ⟪x 3 - x 6, ray x y z⟫) :
    IsLocallyRupert (univ.image x) := by
  refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) (hidden_outline hS F C) 2 fun l l1 l2 => ?_
  fin_cases l
  exacts [Or.inr (height_lt h1), Or.inr (height_lt h2), absurd rfl l1, absurd rfl l2, Or.inl (height_lt h3)]

theorem isOpen_hiddenCell : IsOpen {p : ℝ × ℝ | HiddenCell d b p.1 p.2} := by
  have h : {p : ℝ × ℝ | HiddenCell d b p.1 p.2} = {p | 0 < d 1 * p.1 - b 1 2} ∩ ({p | 0 < d 1 * p.2 - b 1 3} ∩
      ({p | 0 < d 2 * (p.1 + p.2 - 1) - p.1} ∩ {p | 0 < p.2 - d 3 * (p.1 + p.2 - 1)})) := by
    ext p; exact ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
  rw [h]
  repeat' apply IsOpen.inter
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

/-- Equal heights are allowed. In the direction of the tilt, `1` is much lower than the hub, `2` has its height, and `3` is a little higher. -/
theorem hidden_weak (hS : Solid x) (F : Frame x d b e f g) (C : HiddenCell d b y z) (h1 : 0 ≤ ⟪x 2 - x 1, ray x y z⟫) (h2 : 0 ≤ ⟪x 5 - x 2, ray x y z⟫) (h3 : 0 ≤ ⟪x 3 - x 6, ray x y z⟫) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨t, t1, t2, t3⟩ := exists_dir F (-1) 0 0
  obtain ⟨y', z', C', H⟩ := exists_tilt_ray F isOpen_hiddenCell C t
  refine hidden_strict hS F C' (H _ h1 ?_) (H _ h2 ?_) (H _ h3 ?_)
  · rw [split, t2, t1]; norm_num
  · refine pos_of_mul_pos_right (a := D d b 1 2 3) ?_ F.T.ci.D0.le
    have k := F.T.ci.inner t
    simp only [real_inner_comm _ t] at k
    rw [split, t2, sub_zero, k, t1, t2, t3]
    linarith [F.T.ci.d0]
  · refine pos_of_mul_pos_right (a := D d b 2 1 3) ?_ F.T.cj.D0.le
    have k := F.T.cj.inner t
    simp only [real_inner_comm _ t] at k
    rw [split, t3, zero_sub, mul_neg, k, t1, t2, t3]
    linarith [F.T.cj.b0]

/-! ### The theorems -/

theorem _root_.MinimalityExtra.heightsInFiveViewsOfTricappedNoperts : HeightsInFiveViewsOfTricappedNoperts := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 h12 h23 h3 ne hN height
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  have R := ranked hS F hN h12 h23 h3 ne
  have d1 := F.T.ci.d0
  have b23 := F.T.cj.b1
  have hz : d 1 * (b 1 3 / d 1) = b 1 3 := mul_div_cancel₀ _ d1.ne'
  exact ⟨(first hS F hN R (mul_div_cancel₀ _ F.T.cj.b0.ne') (mul_div_cancel₀ _ F.T.ck.b0.ne')).max_le_min, (second hS F hN R hz (by field_simp)).max_le_min, (third hS F hN R).max_le_min,
    fun y hy h => (fourth hS F hN R hz hy h).max_le_min, fun y h1 h2 h3 => (fifth hS F hN R hz h1 h2 h3).max_le_min⟩

theorem _root_.MinimalityExtra.tricappedWithAcuteAngleBetweenTwoCapsIsLocallyRupert : TricappedWithAcuteAngleBetweenTwoCapsIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 h12 h23 h3 ne m s t h
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  exact isLocallyRupert_of_acute hS F h12 h23 h3 ne h

theorem _root_.MinimalityExtra.tricappedWithImpossibleProductsIsLocallyRupert : TricappedWithImpossibleProductsIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 h12 h23 h3 ne l m w L M W D₁ D₂ H
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  by_contra hN
  have R := ranked hS F hN h12 h23 h3 ne
  have P := prods hS F hN R
  have hz : d 1 * (b 1 3 / d 1) = b 1 3 := mul_div_cancel₀ _ F.T.ci.d0.ne'
  have pl : point x l = x 1 - x 0 := by simp [point, l]
  have pm : point x m = x 2 - x 0 := by simp [point, m]
  have pw : point x w = x 3 - x 0 := by simp [point, w]
  have pL : point x L = D₁ • (x 5 - x 0) := by
    rw [show D₁ = D d b 1 2 3 from rfl, F.T.ci.eq]; simp [point, L]
  have pM : point x M = D₂ • (x 6 - x 0) := by
    rw [show D₂ = D d b 2 1 3 from rfl, F.T.cj.eq]; simp [point, M]; abel
  have pW : point x W = D d b 3 1 2 • (x 4 - x 0) := by
    rw [F.T.ck.eq]; simp [point, W]; abel
  have pv : ∀ p q r : ℝ, point x ![p, q, r] = dir x p q r := fun p q r => by simp [point, dir]
  have pwl : point x (w - l) = dir x (-1) 0 1 := by simp [point, dir, w, l]
  have D10 : 0 < D₁ := F.T.ci.D0
  have D20 : 0 < D₂ := F.T.cj.D0
  have z0 : ∀ u : ℝ³, (0 : ℝ) = ⟪x 0 - x 0, u⟫ := fun u => by simp
  have q5 : ∀ u : ℝ³, D₁ * ⟪x 5 - x 0, u⟫ / D₁ = ⟪x 5 - x 0, u⟫ := fun u => mul_div_cancel_left₀ _ D10.ne'
  have q6 : ∀ u : ℝ³, D₂ * ⟪x 6 - x 0, u⟫ / D₂ = ⟪x 6 - x 0, u⟫ := fun u => mul_div_cancel_left₀ _ D20.ne'
  have r5 : ⟪x 2 - x 0, x 3 - x 0⟫ ≤ ⟪x 5 - x 0, x 3 - x 0⟫ := by
    rw [real_inner_comm (x 3 - x 0), real_inner_comm (x 3 - x 0)]; exact cap_not_below hS F hN R.d3.le R.h21
  have r6 : ⟪x 6 - x 0, x 3 - x 0⟫ ≤ ⟪x 1 - x 0, x 3 - x 0⟫ := by
    rw [real_inner_comm (x 3 - x 0), real_inner_comm (x 3 - x 0), inner_sub_right, inner_sub_right]
    linarith [(cap_not_above_of_le hS F hN R.d3.le R.d3.lt_or R.h21).1]
  refine H (table x) (fun i j => real_inner_comm _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [sum_table, pl, pm, pw, pL, pM, pW, pv, pwl, real_inner_smul_left, q5, q6]
  · rw [real_inner_comm (x 1 - x 0) (x 2 - x 0), real_inner_comm (x 1 - x 0) (x 3 - x 0), real_inner_comm (x 2 - x 0) (x 3 - x 0)]
    exact ⟨P.N0, P.a0, P.V0, P.A0, P.L0, P.E0⟩
  · exact ⟨mul_le_mul_of_nonneg_left r5 D10.le, mul_le_mul_of_nonneg_left r6 D20.le⟩
  · exact mul_nonneg D20.le P.side
  · exact ⟨mul_nonneg F.T.ck.D0.le P.cap, P.low⟩
  · exact (first hS F hN R (mul_div_cancel₀ _ F.T.cj.b0.ne') (mul_div_cancel₀ _ F.T.ck.b0.ne')).table (z0 _) rfl rfl rfl
  · exact (second hS F hN R hz (by have := F.T.cj.b1.ne'; field_simp)).table (z0 _) rfl rfl rfl
  · exact (third hS F hN R).table (z0 _) rfl rfl rfl
  · exact fun y hy h => (fourth hS F hN R hz hy h).table (z0 _) rfl rfl rfl
  · exact fun y h1 h2 h3 => (fifth hS F hN R hz h1 h2 h3).table rfl rfl rfl rfl

theorem _root_.MinimalityExtra.tricappedWithHiddenHubIsLocallyRupert : TricappedWithHiddenHubIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 y z h1 h2 h3 h4 u h k1 k2 k3
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  have H : ∀ a c : Fin 7, h a ≤ h c → 0 ≤ ⟪x c - x a, ray x y z⟫ := fun a c k => by
    rw [real_inner_comm, inner_sub_right]; exact sub_nonneg.2 k
  exact hidden_weak hS F ⟨by linarith, by linarith, by linarith, by linarith⟩ (H 1 2 k1) (H 2 5 k2) (H 6 3 k3)

/-! ### Examples -/

/-- An example for `TricappedWithAcuteAngleBetweenTwoCapsIsLocallyRupert`. -/
noncomputable def exA : Fin 7 → ℝ³ :=
  ![0, !₂[-1, -2, 2], !₂[0, -3, 1], !₂[0, 0, 3], !₂[-30 / 49, -114 / 49, 51 / 49], !₂[3 / 5, -2 / 5, 14 / 15], !₂[-2 / 3, 1 / 3, 16 / 9]]

theorem exA_solid : Solid exA := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], exA j⟫ = ⟪!₂[a, c, e], exA i⟫) ∧ (j ∉ t → ⟪!₂[a, c, e], exA j⟫ < ⟪!₂[a, c, e], exA i⟫)) →
      ∃ m, IsOuterNormal exA t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ (-14) 1 (-6) ?_
  on_goal 2 => refine key _ (-38) 4 (-15) ?_
  on_goal 3 => refine key _ (-13) (-10) (-30) ?_
  on_goal 4 => refine key _ 4 (-1) (-3) ?_
  on_goal 5 => refine key _ 2 3 0 ?_
  on_goal 6 => refine key _ 1 2 0 ?_
  on_goal 7 => refine key _ 1 (-2) 3 ?_
  on_goal 8 => refine key _ (-31) (-28) (-3) ?_
  on_goal 9 => refine key _ (-5) 1 3 ?_
  on_goal 10 => refine key _ 9 (-2) 3 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [exA, inner3] <;> norm_num)

theorem exA_numbers : IsCapWithNumbers exA 1 2 3 5 (9 / 8) 1 1 ∧ IsCapWithNumbers exA 2 1 3 6 1 (6 / 5) (3 / 5) ∧ IsCapWithNumbers exA 3 1 2 4 (9 / 10) 3 (9 / 5) := by
  refine ⟨?_, ?_, ?_⟩ <;> · unfold IsCapWithNumbers; ext l; fin_cases l <;> norm_num [exA]

theorem exA_isLocallyRupert : IsLocallyRupert (univ.image exA) := by
  obtain ⟨n1, n2, n3⟩ := exA_numbers
  refine tricappedWithAcuteAngleBetweenTwoCapsIsLocallyRupert exA _ _ _ _ _ _ _ _ _ exA_solid n1 n2 n3 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (Or.inl (by norm_num)) ?_
  simp only [inner3]; norm_num [exA]

/-- An example with `d 3 = 1`, for `TricappedWithAcuteAngleBetweenTwoCapsIsLocallyRupert` and for the theorems in `MinimalityExtra.NineInequalities`. -/
noncomputable def exW : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, -1], !₂[2, 3, -2], !₂[0, 0, 3], !₂[5 / 4, 3 / 4, -31 / 20], !₂[4 / 9, 2, 17 / 9], !₂[-1 / 4, -3 / 2, 1]]

theorem exW_solid : Solid exW := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], exW j⟫ = ⟪!₂[a, c, e], exW i⟫) ∧ (j ∉ t → ⟪!₂[a, c, e], exW j⟫ < ⟪!₂[a, c, e], exW i⟫)) →
      ∃ m, IsOuterNormal exW t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ (-5) (-2) (-5) ?_
  on_goal 2 => refine key _ (-2) (-1) (-2) ?_
  on_goal 3 => refine key _ (-21) 4 (-15) ?_
  on_goal 4 => refine key _ (-29) 14 (-8) ?_
  on_goal 5 => refine key _ (-9) 2 0 ?_
  on_goal 6 => refine key _ (-6) 1 0 ?_
  on_goal 7 => refine key _ 4 (-1) 1 ?_
  on_goal 8 => refine key _ 3 (-1) 0 ?_
  on_goal 9 => refine key _ 4 (-2) 1 ?_
  on_goal 10 => refine key _ 5 0 2 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [exW, inner3] <;> norm_num)

theorem exW_numbers : IsCapWithNumbers exW 1 2 3 5 2 (3 / 2) (7 / 4) ∧ IsCapWithNumbers exW 2 1 3 6 1 (3 / 2) (1 / 2) ∧ IsCapWithNumbers exW 3 1 2 4 1 (15 / 2) (5 / 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> · unfold IsCapWithNumbers; ext l; fin_cases l <;> norm_num [exW]

theorem exW_isLocallyRupert : IsLocallyRupert (univ.image exW) := by
  obtain ⟨n1, n2, n3⟩ := exW_numbers
  refine tricappedWithAcuteAngleBetweenTwoCapsIsLocallyRupert exW _ _ _ _ _ _ _ _ _ exW_solid n1 n2 n3 (by norm_num) (by norm_num) (Or.inr (by norm_num)) (Or.inl (by norm_num)) ?_
  simp only [inner3]; norm_num [exW]

/-- An example for `TricappedWithImpossibleProductsIsLocallyRupert`. -/
noncomputable def exB : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[1 / 2, 1 / 3, -1 / 18], !₂[-8 / 13, 15 / 26, 15 / 26], !₂[9 / 7, -8 / 7, 2 / 7]]

theorem exB_solid : Solid exB := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], exB j⟫ = ⟪!₂[a, c, e], exB i⟫) ∧ (j ∉ t → ⟪!₂[a, c, e], exB j⟫ < ⟪!₂[a, c, e], exB i⟫)) →
      ∃ m, IsOuterNormal exB t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 0 (-1) (-6) ?_
  on_goal 2 => refine key _ 0 (-1) (-4) ?_
  on_goal 3 => refine key _ (-1) 0 (-9) ?_
  on_goal 4 => refine key _ (-15) 0 (-16) ?_
  on_goal 5 => refine key _ (-15) (-16) 0 ?_
  on_goal 6 => refine key _ (-8) (-9) 0 ?_
  on_goal 7 => refine key _ 1 1 1 ?_
  on_goal 8 => refine key _ 1 1 (-3) ?_
  on_goal 9 => refine key _ 2 1 2 ?_
  on_goal 10 => refine key _ 1 4 4 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [exB, inner3] <;> norm_num)

theorem exB_numbers : IsCapWithNumbers exB 1 2 3 5 (4 / 3) (5 / 4) (5 / 4) ∧ IsCapWithNumbers exB 2 1 3 6 2 (9 / 4) (1 / 2) ∧ IsCapWithNumbers exB 3 1 2 4 (1 / 4) (9 / 4) (3 / 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> · unfold IsCapWithNumbers; ext l; fin_cases l <;> norm_num [exB]

/-- No table of products satisfies the inequalities for these numbers. This is the sum with the weights in `TricappedWithImpossibleProductsIsLocallyRupert`. -/
theorem exB_isLocallyRupert : IsLocallyRupert (univ.image exB) := by
  obtain ⟨n1, n2, n3⟩ := exB_numbers
  refine tricappedWithImpossibleProductsIsLocallyRupert exB _ _ _ _ _ _ _ _ _ exB_solid n1 n2 n3 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (Or.inl (by norm_num)) ?_
  rintro g sym B ⟨-, h1, -⟩ ⟨-, h2⟩ h3 - h4 h5 - - -
  replace h4 := le_min_iff.1 ((le_max_left _ _).trans h4)
  replace h5 := (le_min_iff.1 ((le_max_right _ _).trans h5)).2
  obtain ⟨h4, h4'⟩ := h4
  simp only [B, Fin.sum_univ_three, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4 h4' h5
  rw [sym 1 0, sym 2 0, sym 2 1] at *
  have : (0 : ℝ) < 0 := by linear_combination h1 + 61 / 90 * h2 + 8 / 45 * h3 + 3 / 2 * h4 + 3 / 8 * h4' + 14 / 45 * h5
  exact this.false

/-- An example for `TricappedWithHiddenHubIsLocallyRupert`. -/
noncomputable def exH : Fin 7 → ℝ³ :=
  ![0, !₂[0, 1, 0], !₂[-4, 0, 1], !₂[0, 0, 2], !₂[-2, 2 / 7, 5 / 14], !₂[-4, -3 / 2, 2], !₂[4 / 3, 5 / 6, 0]]

theorem exH_solid : Solid exH := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], exH j⟫ = ⟪!₂[a, c, e], exH i⟫) ∧ (j ∉ t → ⟪!₂[a, c, e], exH j⟫ < ⟪!₂[a, c, e], exH i⟫)) →
      ∃ m, IsOuterNormal exH t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ (-5) 0 (-28) ?_
  on_goal 2 => refine key _ 0 0 (-1) ?_
  on_goal 3 => refine key _ (-1) (-2) (-4) ?_
  on_goal 4 => refine key _ (-3) (-8) (-12) ?_
  on_goal 5 => refine key _ 3 (-8) 0 ?_
  on_goal 6 => refine key _ 5 (-8) 0 ?_
  on_goal 7 => refine key _ (-1) 8 4 ?_
  on_goal 8 => refine key _ (-5) 8 (-12) ?_
  on_goal 9 => refine key _ 1 8 4 ?_
  on_goal 10 => refine key _ (-3) 8 12 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [exH, inner3] <;> norm_num)

theorem exH_numbers : IsCapWithNumbers exH 1 2 3 5 (3 / 2) 1 (1 / 2) ∧ IsCapWithNumbers exH 2 1 3 6 1 (5 / 2) (1 / 2) ∧ IsCapWithNumbers exH 3 1 2 4 (1 / 4) 1 (7 / 4) := by
  refine ⟨?_, ?_, ?_⟩ <;> · unfold IsCapWithNumbers; ext l; fin_cases l <;> norm_num [exH]

theorem exH_isLocallyRupert : IsLocallyRupert (univ.image exH) := by
  obtain ⟨n1, n2, n3⟩ := exH_numbers
  have v : (3 : ℝ) • (exH 2 - exH 0) - (exH 1 - exH 0) + (3 : ℝ) • (exH 3 - exH 0) = !₂[-12, -1, 9] := by
    ext l; fin_cases l <;> simp [exH] <;> norm_num
  refine tricappedWithHiddenHubIsLocallyRupert exH _ _ _ _ _ _ _ _ _ exH_solid n1 n2 n3 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
  all_goals simp only [v, inner3]; norm_num [exH]

end Minimality.OneCloseOuterFace
