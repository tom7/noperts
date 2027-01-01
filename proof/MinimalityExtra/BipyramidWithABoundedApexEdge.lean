module

public import MinimalityExtra
public import MinimalityExtra.ApexEdgeHeights
public import MinimalityExtra.BipyramidWithAPentagonView
public import MinimalityExtra.BipyramidWithApexEdgeHeights
public import MinimalityExtra.PentagonalBipyramid.Statements3

/-!
# A bipyramid over a pentagon with a bounded apex edge

The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices `P`, `Q`. With `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`.
`T`, `X`, `M`, `Y`, `S` are `p·p`, `p·g`, `p·e`, `e·e`, `e·g` divided by `g·g`, for an arbitrary scalar product.

- `apexRow`: a view with the outline `0 5 3 4` gives `z X ≤ M + x T`.
- `tiltedRow`, `tiltedRow'`: a view `e - t p - z g` with the outline `0 5 3 6` or `0 5 2 6` compares `0` with `6`.
- `edgeRow`: the limit of such views at `t = 1/b`, `z = 0`.
- `heightRow`: the limit of such views at `t = 0`, `z = s₀`, which gives `M ≤ s₀ X`.
- `solid`: these give `T ≤ B X`, and the theorem follows for one image of the solid.
- `bipyramidWithBoundedApexEdgeLocally`: the theorem.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace BoundedApexEdge

open StoppedWall (Ring outline_of ringFaces)
open SweepThroughAFace (view small view_pos view_neg ne_zero_of_pos)
open SweepThroughAFace (ValuesAnyG)
open BipyramidOutlineRows (form row row_lim back faces)
open PentagonView (rows_bpeq)
open ApexEdgeHeights (Numbers heights)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 R G N t z : ℝ}

/-- The view `e + p t - z g` with the outline `0 5 3 4`: the direction `p` rises. -/
theorem apexRow (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (t0 : 0 < t) (z0 : 0 < z) (zr : b * z < m) (h0 : R * t + s1 < z) (h4 : 0 < 1 + t - (1 - J - c) / k * z) (h9 : 1 + (1 - c - k) / J * t < z) :
    0 ≤ ⟪view x t 1 (-z), view x 1 0 0⟫ := by
  obtain ⟨-, b0, -, k0, -, -, -, -⟩ := W.pos
  have zr' : z < m / b := by rw [lt_div_iff₀ b0]; linarith
  have P3 : 0 < ⟪U 3, view x t 1 (-z)⟫ := view_pos Vs.u3 (by linarith)
  have ho : HasOutline x (view x t 1 (-z)) ![0, 5, 3, 4] := by
    refine outline_of W (ne_zero_of_pos P3) _ ![4, 3, 3, 4] ![0, 2, 8, 9] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · have P4 : 0 < ⟪U 4, view x t 1 (-z)⟫ := view_pos Vs.u4 (by linarith)
      fin_cases j
      exacts [P4, P3, P3, P4]
    · fin_cases j
      exacts [view_neg Vs.u0 (by linarith), view_neg Vs.u2 (by linarith), view_neg Vs.v3 (by linarith), view_neg Vs.v4 (by linarith)]
  refine row (r := ![0, 5, 3, 4]) (by decide) hL ![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 1, 0]] (fun j => ?_) ho 1 (by simp [form]; linarith)
    (fun j => ?_)
  · fin_cases j <;> simp [view, W.hA]
  · fin_cases j <;> simp [form] <;> linarith

/-- The view `e - t p - z g` with the outline `0 5 3 6`: the direction from `6` to `0` rises. -/
theorem tiltedRow (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (t0 : 0 < t) (bt : b * t < 1) (z0 : 0 < z) (zr : b * z < m) (h0 : s1 - R * t < z) (h4 : 0 < 1 - t - (1 - J - c) / k * z) (h5 : s0 - H * t < z)
    (h9 : 0 < 1 - (1 - c - k) / J * t - z) : 0 ≤ ⟪view x (-t) 1 (-z), view x J c (k - 1)⟫ := by
  obtain ⟨-, b0, -, k0, -, -, -, -⟩ := W.pos
  have c0 := W.c0
  have zr' : z < m / b := by rw [lt_div_iff₀ b0]; linarith
  have bt' : t < 1 / b := by rw [lt_div_iff₀ b0]; linarith
  have P3 : 0 < ⟪U 3, view x (-t) 1 (-z)⟫ := view_pos Vs.u3 (by linarith)
  have ho : HasOutline x (view x (-t) 1 (-z)) ![0, 5, 3, 6] := by
    refine outline_of W (ne_zero_of_pos P3) _ ![4, 3, 8, 9] ![0, 2, 7, 5] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [view_pos Vs.u4 (by linarith), P3, view_pos Vs.v3 (by linarith), view_pos Vs.v4 (by linarith)]
    · fin_cases j
      exacts [view_neg Vs.u0 (by linarith), view_neg Vs.u2 (by linarith), view_neg Vs.v2 (by rw [neg_neg]; linarith), view_neg Vs.v0 (by linarith)]
  refine row (r := ![0, 5, 3, 6]) (by decide) hL ![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] (fun j => ?_) ho 1 (by simp [form])
    (fun j => ?_)
  · fin_cases j <;> simp [view, W.hA]
  · fin_cases j <;> simp [form] <;> linarith

/-- The view `e - t p - z g` with the outline `0 5 2 6`: the direction from `6` to `0` rises. -/
theorem tiltedRow' (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (bt : 1 < b * t) (zr : m < b * z) (Δ : b * (J + k - 1) ≤ c * (a - 1 - m)) (h0 : s1 - R * t < z) (h4 : 0 < 1 - t - (1 - J - c) / k * z)
    (h5 : s0 - H * t < z) (h9 : 0 < 1 - (1 - c - k) / J * t - z) (h1 : -t + (m * G + 1 - a) / b - G * z < 0) (h6 : -N * t + (N + m - a) / b - z < 0) :
    0 ≤ ⟪view x (-t) 1 (-z), view x J c (k - 1)⟫ := by
  obtain ⟨a0, b0, m0, k0, -, -, -, -⟩ := W.pos
  have c0 := W.c0
  have zr' : m / b < z := by rw [div_lt_iff₀ b0]; linarith
  have bt' : 1 / b < t := by rw [div_lt_iff₀ b0]; linarith
  have t0 : 0 < t := (one_div_pos.2 b0).trans bt'
  have P2 : 0 < ⟪U 2, view x (-t) 1 (-z)⟫ := view_pos Vs.u2 (by linarith)
  have ho : HasOutline x (view x (-t) 1 (-z)) ![0, 5, 2, 6] := by
    refine outline_of W (ne_zero_of_pos P2) _ ![4, 2, 7, 9] ![0, 1, 6, 5] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [view_pos Vs.u4 (by linarith), P2, view_pos Vs.v2 (by rw [neg_neg]; linarith), view_pos Vs.v4 (by linarith)]
    · fin_cases j
      exacts [view_neg Vs.u0 (by linarith), view_neg Vs.u1 (by linarith), view_neg Vs.v1 (by linarith), view_neg Vs.v0 (by linarith)]
  have pos : 0 < a - 1 - m + b * (t + z) := by
    have e : b * (t + z) = b * t + b * z := by ring
    linarith
  have D : 0 ≤ (c * (a - 1 - m) + b * (1 - J - k)) / a := div_nonneg (by linarith) a0.le
  refine row (r := ![0, 5, 2, 6]) (by decide) hL ![![J, c, k], ![1, 0, 0], ![1 / a, -b / a, m / a], ![0, 0, 1]] (fun j => ?_) ho 1 ?_ (fun j => ?_)
  · fin_cases j
    · simp [view, W.hA]
    · simp [view]
    · exact back W
    · simp [view]
  · have e : form ![![J, c, k], ![1, 0, 0], ![1 / a, -b / a, m / a], ![0, 0, 1]] 1 (-t) 1 (-z) = (a - 1 - m + b * (t + z)) / a := by
      simp [form]; field_simp; ring
    exact (div_pos pos a0).trans_eq e.symm
  · have e0 : form ![![J, c, k], ![1, 0, 0], ![1 / a, -b / a, m / a], ![0, 0, 1]] 0 J c (k - 1) = (c * (a - 1 - m) + b * (1 - J - k)) / a := by
      simp [form]; field_simp; ring
    have e1 : form ![![J, c, k], ![1, 0, 0], ![1 / a, -b / a, m / a], ![0, 0, 1]] 1 J c (k - 1) = (c * (a - 1 - m) + b * (1 - J - k)) / a := by
      simp [form]; field_simp; ring
    have e2 : form ![![J, c, k], ![1, 0, 0], ![1 / a, -b / a, m / a], ![0, 0, 1]] 2 J c (k - 1) = 0 := by
      simp [form]; ring
    have e3 : form ![![J, c, k], ![1, 0, 0], ![1 / a, -b / a, m / a], ![0, 0, 1]] 3 J c (k - 1) = 0 := by
      simp [form]; ring
    fin_cases j
    exacts [D.trans_eq e0.symm, D.trans_eq e1.symm, e2.symm.le, e3.symm.le]

/-- The limit of the views with the outline `0 5 3 6` at `t = 1/b`, `z = 0`. -/
theorem edgeRow (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (b1 : 1 ≤ b) (R0 : b * s1 < R) (bs : b * s0 < H) (Ib : 1 - c - k < b * J) : 0 ≤ ⟪view x (-(1 / b)) 1 0, view x J c (k - 1)⟫ := by
  obtain ⟨-, b0, m0, k0, i0, -, -, -⟩ := W.pos
  have c0 := W.c0
  have J0 : 0 < J := i0.trans W.iJ
  have binv : 0 < 1 / b := one_div_pos.2 b0
  have b1' : 1 / b ≤ 1 := by rw [div_le_one b0]; exact b1
  have Ib' : (1 - c - k) / J < b := by rwa [div_lt_iff₀ J0]
  have key := row_lim (r := ![0, 5, 3, 6]) (by decide) hL ![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] (fun j => ?_)
    (u0 := fun ε => -(1 / b - ε)) (u1 := fun _ => 1) (u2 := fun ε => -ε ^ 2) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 1
    (by simp [form]) (z0 := J) (z1 := c) (z2 := k - 1) (fun j => ?_)
  · simpa using key
  · fin_cases j <;> simp [view, W.hA]
  · have p0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(R * -(1 / b - ε) + s1 * 1 + -ε ^ 2) := small (by fun_prop) (by
      have h : s1 < R * (1 / b) := by rw [mul_one_div, lt_div_iff₀ b0]; linarith
      simp; simp at h; linarith)
    have p4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 - (1 - J - c) / k * ε := small (by fun_prop) (by simp)
    have p5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(H * -(1 / b - ε) + s0 * 1 + -ε ^ 2) := small (by fun_prop) (by
      have h : s0 < H * (1 / b) := by rw [mul_one_div, lt_div_iff₀ b0]; linarith
      simp; simp at h; linarith)
    have p9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 - c - k) / J * -(1 / b - ε) + 1 + -ε ^ 2 := small (by fun_prop) (by
      have h : (1 - c - k) / J * (1 / b) < 1 := by rw [mul_one_div, div_lt_one b0]; exact Ib'
      simp; simp at h; linarith)
    have p2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < m / b - ε ^ 2 := small (by fun_prop) (by simpa using div_pos m0 b0)
    have pb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 / b - ε := small (by fun_prop) (by simpa using b0)
    filter_upwards [p0, p4, p5, p9, p2, pb, self_mem_nhdsWithin] with ε q0 q4 q5 q9 q2 qb (ε0 : 0 < ε)
    have e2 := pow_pos ε0 2
    have v4 : 0 < -(1 / b - ε) + 1 + (1 - J - c) / k * -ε ^ 2 := by
      have := mul_pos ε0 q4
      linear_combination this + b1'
    have P3 := view_pos Vs.u3 (vp := -(1 / b - ε)) (ve := 1) (vg := -ε ^ 2) (by linarith)
    refine outline_of W (ne_zero_of_pos P3) _ ![4, 3, 8, 9] ![0, 2, 7, 5] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [view_pos Vs.u4 v4, P3, view_pos Vs.v3 (by linarith), view_pos Vs.v4 q9]
    · fin_cases j
      exacts [view_neg Vs.u0 (by linarith), view_neg Vs.u2 (by linarith), view_neg Vs.v2 (by rw [neg_neg]; linarith), view_neg Vs.v0 (by linarith)]
  · fin_cases j <;> simp [form] <;> linarith [W.c0]

/-- The limit of the views with the outline `0 5 3 6` at `t = 0`, `z = s₀`: the direction from `5` to `3` rises. -/
theorem heightRow (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (s10 : 0 ≤ s1) (F1 : (1 - J - c) / k < 1) (zr : b * s0 < m) (H1 : -1 < H) : 0 ≤ ⟪view x 0 1 (-s0), view x (-1) 0 0⟫ := by
  obtain ⟨-, b0, -, k0, -, -, -, -⟩ := W.pos
  have c0 := W.c0
  have ss := Vs.ss
  have s01 := Vs.s01
  have s00 : 0 < s0 := s10.trans_lt ss
  have zr' : s0 < m / b := by rw [lt_div_iff₀ b0]; linarith
  have binv : 0 < 1 / b := one_div_pos.2 b0
  have Fs : (1 - J - c) / k * s0 < 1 := by
    have := mul_lt_mul_of_pos_right F1 s00
    linarith
  have key := row_lim (r := ![0, 5, 3, 6]) (by decide) hL ![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] (fun j => ?_)
    (u0 := fun ε => -ε) (u1 := fun _ => 1) (u2 := fun ε => -(s0 + ε)) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 1
    (by simp [form]) (z0 := -1) (z1 := 0) (z2 := 0) (fun j => ?_)
  · simpa using key
  · fin_cases j <;> simp [view, W.hA]
  · have p0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(R * -ε + s1 * 1 + -(s0 + ε)) := small (by fun_prop) (by simp; linarith)
    have p2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < m / b - (s0 + ε) := small (by fun_prop) (by simp; linarith)
    have p4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -ε + 1 + (1 - J - c) / k * -(s0 + ε) := small (by fun_prop) (by simp; linarith)
    have p9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 - c - k) / J * -ε + 1 + -(s0 + ε) := small (by fun_prop) (by simp; linarith)
    have pb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 / b - ε := small (by fun_prop) (by simpa using b0)
    filter_upwards [p0, p2, p4, p9, pb, self_mem_nhdsWithin] with ε q0 q2 q4 q9 qb (ε0 : 0 < ε)
    have v5 : H * -ε + s0 * 1 + -(s0 + ε) < 0 := by
      have := mul_pos ε0 (show 0 < H + 1 by linarith)
      linarith
    have P3 := view_pos Vs.u3 (vp := -ε) (ve := 1) (vg := -(s0 + ε)) (by linarith)
    refine outline_of W (ne_zero_of_pos P3) _ ![4, 3, 8, 9] ![0, 2, 7, 5] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [view_pos Vs.u4 q4, P3, view_pos Vs.v3 (by linarith), view_pos Vs.v4 q9]
    · fin_cases j
      exacts [view_neg Vs.u0 (by linarith), view_neg Vs.u2 (by linarith), view_neg Vs.v2 (by rw [neg_neg]; linarith), view_neg Vs.v0 v5]
  · fin_cases j <;> simp [form] <;> linarith [W.c0]

/-- The scalar product of two vectors in the basis `p`, `e`, `g`. -/
theorem inner_views {T X M Y S : ℝ} (hT : ⟪x 5 - x 3, x 5 - x 3⟫ = T * ⟪x 6 - x 3, x 6 - x 3⟫) (hX : ⟪x 5 - x 3, x 6 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫)
    (hM : ⟪x 4 - x 3, x 5 - x 3⟫ = M * ⟪x 6 - x 3, x 6 - x 3⟫) (hY : ⟪x 4 - x 3, x 4 - x 3⟫ = Y * ⟪x 6 - x 3, x 6 - x 3⟫)
    (hS : ⟪x 4 - x 3, x 6 - x 3⟫ = S * ⟪x 6 - x 3, x 6 - x 3⟫) (u0 u1 u2 v0 v1 v2 : ℝ) :
    ⟪view x u0 u1 u2, view x v0 v1 v2⟫ = (u0 * v0 * T + (u0 * v1 + u1 * v0) * M + (u0 * v2 + u2 * v0) * X + u1 * v1 * Y + (u1 * v2 + u2 * v1) * S + u2 * v2)
      * ⟪x 6 - x 3, x 6 - x 3⟫ := by
  have hM' : ⟪x 5 - x 3, x 4 - x 3⟫ = M * ⟪x 6 - x 3, x 6 - x 3⟫ := by rw [real_inner_comm, hM]
  have hX' : ⟪x 6 - x 3, x 5 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫ := by rw [real_inner_comm, hX]
  have hS' : ⟪x 6 - x 3, x 4 - x 3⟫ = S * ⟪x 6 - x 3, x 6 - x 3⟫ := by rw [real_inner_comm, hS]
  simp only [view, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [hT, hX, hM, hY, hS, hM', hX', hS']
  ring

/-- The theorem for one solid, without the linear map. -/
theorem solid (W : Ring x U V a b m i d f J c k) (hA : J * H + c * s0 + k = 1) (hH : i * H - d * s0 + f = 1)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) {w y h B : ℝ}
    (w0 : 0 < w) (yr : b * y < m) (a0' : (f - d * s1) / (1 - i) * w + s1 < y) (a4' : 0 < 1 + w - (1 - J - c) / k * y)
    (a9' : 1 + (1 - c - k) / J * w < y) (bd : BoundOfTheApexEdge a b m i d f J c k H s0 s1 B) (ht : HeightAlongTheApexDirection a b m i d J c k H s0 s1 h)
    (main : h + w * B < y) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have J0 : 0 < J := i0.trans W.iJ
  have j0 : 0 < 1 - i := by linarith [W.iJ]
  obtain ⟨s10, uu, vv, fd, bd⟩ := bd
  obtain ⟨R, hR⟩ : ∃ R, R = (f - d * s1) / (1 - i) := ⟨_, rfl⟩
  have hR' : (1 - i) * R = f - d * s1 := by rw [hR]; field_simp
  obtain ⟨G, hGd⟩ : ∃ G, G = (b * (1 - i) - d * (a - 1)) / (b * f - d * m) := ⟨_, rfl⟩
  have hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := by rw [hGd]; exact div_mul_cancel₀ _ L0.ne'
  obtain ⟨N, hNd⟩ : ∃ N, N = (b * (1 - f) + d * (m - a)) / (i * b - d) := ⟨_, rfl⟩
  have hN : N * (i * b - d) = b * (1 - f) + d * (m - a) := by rw [hNd]; exact div_mul_cancel₀ _ (sub_pos.2 di).ne'
  obtain ⟨R1, Vs, F1⟩ := faces W es hR' hH hA hG hN
  have u0 : (m * G + 1 - a) / b < 0 := by
    have e : (b * f - d * m) * (m * G + 1 - a) = b * (m * (1 - i) - (a - 1) * f) := by linear_combination m * hG
    have h := neg_of_mul_neg_right (e ▸ mul_neg_of_pos_of_neg b0 (by linarith)) L0.le
    exact div_neg_of_neg_of_pos h b0
  have v0 : (N + m - a) / b < 0 := by
    have e : (i * b - d) * (N + m - a) = b * (1 - f - i * (a - m)) := by linear_combination hN
    have h := neg_of_mul_neg_right (e ▸ mul_neg_of_pos_of_neg b0 (sub_neg.2 vv)) (sub_pos.2 di).le
    exact div_neg_of_neg_of_pos h b0
  have ss := Vs.ss
  have s00 : 0 < s0 := s10.trans_lt ss
  -- the letters of the metric
  have Δg : x 6 - x 3 ≠ 0 := fun h => Δ (by rw [h]; simp [det3])
  have Δp : x 5 - x 3 ≠ 0 := fun h => Δ (by rw [h]; simp [det3])
  have n0 : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := real_inner_self_pos.2 Δg
  obtain ⟨T, hT⟩ : ∃ T, ⟪x 5 - x 3, x 5 - x 3⟫ = T * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ n0.ne').symm⟩
  obtain ⟨X, hX⟩ : ∃ T, ⟪x 5 - x 3, x 6 - x 3⟫ = T * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ n0.ne').symm⟩
  obtain ⟨M, hM⟩ : ∃ T, ⟪x 4 - x 3, x 5 - x 3⟫ = T * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ n0.ne').symm⟩
  obtain ⟨Y, hY⟩ : ∃ T, ⟪x 4 - x 3, x 4 - x 3⟫ = T * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ n0.ne').symm⟩
  obtain ⟨S, hS⟩ : ∃ T, ⟪x 4 - x 3, x 6 - x 3⟫ = T * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ n0.ne').symm⟩
  have iv := inner_views hT hX hM hY hS
  have nn : ∀ q : ℝ, 0 ≤ q * ⟪x 6 - x 3, x 6 - x 3⟫ → 0 ≤ q := fun q h => nonneg_of_mul_nonneg_left h n0
  have y0 : 0 < y := by
    have h1 : 0 ≤ (f - d * s1) / (1 - i) * w := mul_nonneg (hR ▸ (zero_lt_one.trans R1).le) w0.le
    linarith
  have T0 : 0 < T := pos_of_mul_pos_left (hT ▸ real_inner_self_pos.2 Δp) n0.le
  have Y0 : 0 ≤ Y := nn _ (hY ▸ real_inner_self_nonneg)
  -- the view `e`
  have bp : ∀ z0 z1 z2 : ℝ, (∀ j, 0 ≤ form ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] j z0 z1 z2) → 0 ≤ z0 * M + z1 * Y + z2 * S := by
    intro z0 z1 z2 hz
    have r := rows_bpeq W hL Vs s10 R1 (y := 0) (g := fun ε => ε) (by fun_prop) rfl (fun _ h => h) (by linarith) (by linarith) (by simp) le_rfl hz
    rw [iv] at r
    have := nn _ r
    linarith
  have YM : Y ≤ M := by
    have := bp 1 (-1) 0 (fun j => by fin_cases j <;> simp [form] <;> linarith)
    linarith
  have YS : Y ≤ S := by
    have := bp 0 (-1) 1 (fun j => by fin_cases j <;> simp [form] <;> linarith)
    linarith
  have fS : f * S ≤ (1 - i) * M + d * Y := by
    have e0 : form ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 0 (1 - i) d (-f) = 0 := by
      simp [form]; ring
    have e1 : form ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 1 (1 - i) d (-f) = 1 + d - i - f := by
      simp [form]; ring
    have e2 : form ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 2 (1 - i) d (-f) = 1 + d - i - f := by
      simp [form]; ring
    have e3 : form ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 3 (1 - i) d (-f) = 0 := by
      simp [form]; ring
    have q : 0 ≤ 1 + d - i - f := by linarith
    have := bp (1 - i) d (-f) (fun j => by
      fin_cases j
      exacts [e0.symm.le, q.trans_eq e1.symm, q.trans_eq e2.symm, e3.symm.le])
    linarith
  -- the bound of the apex edge
  have key : 0 < X ∧ T ≤ B * X ∧ (b * s0 < m → -1 < H → M ≤ s0 * X) := by
    have dp : b * s0 < m → -1 < H → M ≤ s0 * X := fun zr H1 => by
      have r := heightRow W hL Vs s10 F1 zr H1
      rw [iv] at r
      have := nn _ r
      linarith
    rcases bd with ⟨b1, bs, bm, Ib, cases⟩ | ⟨s1p, mb, K, k1, t, z, ct, views, main'⟩
    · have H0 : 0 < H := (mul_pos b0 s00).trans bs
      have Ms := dp bm (by linarith)
      have R0 : b * s1 < R := by
        have h1 := mul_lt_mul_of_pos_left ss b0
        have h2 : 0 < J * (R - H) := by
          rw [Vs.HR]
          have := mul_pos c0 (sub_pos.2 ss)
          linarith
        have := pos_of_mul_pos_right h2 J0.le
        have H1 : H < R := by linarith
        linarith
      have r := edgeRow W hL Vs b1 R0 bs Ib
      rw [iv] at r
      have r' := nn _ r
      have row : J * T ≤ (b * J - c) * M + b * c * Y + (1 - k) * X - b * (1 - k) * S := by
        have h := mul_nonneg b0.le r'
        have e : b * (1 / b) = 1 := mul_one_div_cancel b0.ne'
        linear_combination h - (J * T + c * M + (k - 1) * X) * e
      have k1 : 0 < 1 - k := by
        have h1 := mul_pos J0 H0
        have h2 := mul_pos c0 s00
        linarith
      have SY : b * (1 - k) * Y ≤ b * (1 - k) * S := mul_le_mul_of_nonneg_left YS (mul_pos b0 k1).le
      have M0 : 0 ≤ M := Y0.trans YM
      obtain ⟨C, C0, JT, CB⟩ : ∃ C, 0 < C ∧ J * T ≤ C * X ∧ C ≤ J * B := by
        rcases cases with h | ⟨ck, h⟩
        · have q : 0 ≤ b * J + (b - 1) * c := add_nonneg (mul_pos b0 J0).le (mul_nonneg (by linarith) c0.le)
          refine ⟨_, add_pos_of_pos_of_nonneg k1 (mul_nonneg q s00.le), ?_, h⟩
          have h1 := mul_le_mul_of_nonneg_left YM (mul_pos b0 c0).le
          have h2 := mul_le_mul_of_nonneg_left Ms q
          have h3 : 0 ≤ b * (1 - k) * S := mul_nonneg (mul_pos b0 k1).le (Y0.trans YS)
          linear_combination row + h1 + h2 + h3
        · have q := le_max_left (0 : ℝ) (b * J - c + b * (c + k - 1))
          refine ⟨_, add_pos_of_pos_of_nonneg k1 (mul_nonneg q s00.le), ?_, h⟩
          have h1 := mul_le_mul_of_nonneg_left YM (show 0 ≤ b * (c + k - 1) from mul_nonneg b0.le (by linarith))
          have h2 := mul_le_mul_of_nonneg_left Ms q
          have h3 := mul_le_mul_of_nonneg_right (le_max_right (0 : ℝ) (b * J - c + b * (c + k - 1))) M0
          linear_combination row + SY + h1 + h2 + h3
      have X0 : 0 < X := pos_of_mul_pos_right ((mul_pos J0 T0).trans_le JT) C0.le
      refine ⟨X0, le_of_mul_le_mul_left ?_ J0, dp⟩
      have := mul_le_mul_of_nonneg_right CB X0.le
      linarith
    · have Lb : Numbers a b m i d f J c k H s0 s1 := ⟨hA, hH, es, s1p, mb, by
        have := mul_pos (sub_pos.2 di) s1p
        linarith, K⟩
      obtain ⟨-, -, -, -, sS, Ss, h6⟩ := heights W Lb hL (X := X) (Z := ⟪x 2 - x 3, x 6 - x 3⟫ / ⟪x 6 - x 3, x 6 - x 3⟫) (S := S) hX (div_mul_cancel₀ _ n0.ne').symm hS
      rw [hM, hX, ← mul_assoc] at h6
      have MS : M ≤ S * X := le_of_mul_le_mul_right h6 n0
      have S0 : 0 < S := s1p.trans_le sS
      have f0 : 0 < f := pos_of_mul_pos_right (lt_trans (mul_pos d0 m0) (sub_pos.1 L0)) b0.le
      have jd : 0 < 1 - i + d := add_pos j0 d0
      have fX : f ≤ (1 - i + d) * X := by
        refine le_of_mul_le_mul_right ?_ S0
        have h1 := mul_le_mul_of_nonneg_left YM d0.le
        have h2 := mul_le_mul_of_nonneg_left MS jd.le
        linear_combination fS + h1 + h2
      have X0 : 0 < X := pos_of_mul_pos_right (f0.trans_le fX) jd.le
      have Ms : M ≤ s0 * X := MS.trans (mul_le_mul_of_nonneg_right Ss X0.le)
      have view_row : 0 < t ∧ 0 < z ∧ 0 ≤ ⟪view x (-t) 1 (-z), view x J c (k - 1)⟫ := by
        rcases views with ⟨t0, bt, z0, zr, h0, h4, h5, h9⟩ | ⟨bt, zr, D, h0, h4, h5, h9, h1, h6⟩
        · exact ⟨t0, z0, tiltedRow W hL Vs t0 bt z0 zr (hR ▸ h0) h4 h5 h9⟩
        · have t0 : 0 < t := pos_of_mul_pos_right (one_pos.trans bt) b0.le
          have z0 : 0 < z := pos_of_mul_pos_right (m0.trans zr) b0.le
          exact ⟨t0, z0, tiltedRow' W hL Vs bt zr D (hR ▸ h0) h4 h5 h9 (hGd ▸ h1) (hNd ▸ h6)⟩
      obtain ⟨t0, z0, r⟩ := view_row
      rw [iv] at r
      have r' := nn _ r
      refine ⟨X0, le_of_mul_le_mul_left ?_ (mul_pos (mul_pos J0 t0) f0), dp⟩
      have q : 0 ≤ J + c - c * t := by linarith
      have h1 := mul_le_mul_of_nonneg_left YM c0.le
      have h2 := mul_le_mul_of_nonneg_left Ms q
      have h3 : 0 ≤ (1 - k + c * z) * S := mul_nonneg (add_nonneg (by linarith) (mul_pos c0 z0).le) S0.le
      have row : J * t * T ≤ ((J + c - c * t) * s0 + (1 - k) * t - J * z) * X + (1 - k) * z := by
        linear_combination r' + h1 + h2 + h3
      have h4 := mul_le_mul_of_nonneg_left fX (mul_nonneg (sub_nonneg.2 k1) z0.le)
      have h5 := mul_le_mul_of_nonneg_left row f0.le
      have h6 := mul_le_mul_of_nonneg_right main' X0.le
      linear_combination h4 + h5 + h6
  obtain ⟨X0, TB, dp⟩ := key
  have Mh : M ≤ h * X := by
    rcases ht with ⟨rfl, zr, H1⟩ | ⟨s1p, mb, K, C⟩
    · exact dp zr H1
    · have Lb : Numbers a b m i d f J c k H s0 s1 := ⟨hA, hH, es, s1p, mb, by
        have := mul_pos (sub_pos.2 di) s1p
        linarith, K⟩
      have hZ : ⟪x 2 - x 3, x 6 - x 3⟫ = ⟪x 2 - x 3, x 6 - x 3⟫ / ⟪x 6 - x 3, x 6 - x 3⟫ * ⟪x 6 - x 3, x 6 - x 3⟫ := (div_mul_cancel₀ _ n0.ne').symm
      obtain ⟨-, -, -, -, -, -, h6⟩ := heights W Lb hL (X := X) (S := S) hX hZ hS
      have Sh := ApexEdges.ceiling W Lb hL C hX hZ hS
      rw [hM, hX, ← mul_assoc] at h6
      exact (le_of_mul_le_mul_right h6 n0).trans (mul_le_mul_of_nonneg_right Sh X0.le)
  have r := apexRow W hL Vs w0 y0 yr (hR ▸ a0') a4' a9'
  rw [iv] at r
  have r' := nn _ r
  have h1 := mul_le_mul_of_nonneg_left TB w0.le
  have h2 := mul_lt_mul_of_pos_right main X0
  linarith

/-- The hypotheses of the first kind hold together: the first example of the theorem. -/
example : ∃ H s0 s1 : ℝ, (8/25 : ℝ) * H + 39/50 * s0 + 63/100 = 1 ∧ 4/25 * H - 31/200 * s0 + 43/50 = 1 ∧
    s1 * (39/50 * (1 - 4/25) + 31/200 * (1 - 8/25)) = (1 - 8/25) * (43/50) - (1 - 4/25) * (63/100) ∧ (23/20) * (18/25) < (9/10 : ℝ) ∧
    (43/50 - 31/200 * s1) / (1 - 4/25) * (8/25) + s1 < 18/25 ∧ (0 : ℝ) < 1 + 8/25 - (1 - 8/25 - 39/50) / (63/100) * (18/25) ∧
    1 + (1 - 39/50 - 63/100) / (8/25) * (8/25) < (18/25 : ℝ) ∧ BoundOfTheApexEdge (19/10) (23/20) (9/10) (4/25) (31/200) (43/50) (8/25) (39/50) (63/100) H s0 s1 (13/10) ∧
    HeightAlongTheApexDirection (19/10) (23/20) (9/10) (4/25) (31/200) (8/25) (39/50) (63/100) H s0 s1 s0 ∧ s0 + 8/25 * (13/10) < (18/25 : ℝ) := by
  refine ⟨(37/100 - 39/50 * (9/109)) / (8/25), 9/109, 278/3803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, .inl ⟨by norm_num, by norm_num, by norm_num, by norm_num, .inl (by norm_num)⟩⟩,
    .inl ⟨rfl, by norm_num, by norm_num⟩, by norm_num⟩

/-- The hypotheses of the second kind hold together: the second example of the theorem. -/
example : ∃ (i d f k H s0 : ℝ), (1/4 : ℝ) * H + 3/4 * s0 + k = 1 ∧ i * H - d * s0 + f = 1 ∧
    1/1000 * (3/4 * (1 - i) + d * (1 - 1/4)) = (1 - 1/4) * f - (1 - i) * k ∧ (8 : ℝ) * (338/1000) < 203/75 ∧
    (f - d * (1/1000)) / (1 - i) * (332/1000) + 1/1000 < 338/1000 ∧ 1 + (1 - 3/4 - k) / (1/4) * (332/1000) < (338/1000 : ℝ) ∧
    BoundOfTheApexEdge (278/75) 8 (203/75) i d f (1/4) (3/4) k H s0 (1/1000) (1014/1000) ∧ s0 + 332/1000 * (1014/1000) < (338/1000 : ℝ) := by
  refine ⟨66483/22066483, 528000/22066483, 220005313/220664830, 59940009/80000000, 151549763/151551875, 4871460551/4849660000000,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, .inr ⟨by norm_num, by norm_num, by norm_num, by norm_num, 99/100, 34/100, by norm_num, .inr ?_,
      by norm_num⟩⟩, by norm_num⟩
  unfold OutlineThroughTheMiddleVertex
  norm_num

end BoundedApexEdge

open StoppedWall (Ring) in
theorem bipyramidWithBoundedApexEdgeLocally : BipyramidWithBoundedApexEdgeLocally := by
  intro y U V a b m i d f J c k H s0 s1 x z h B a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 e1 e2 es x0 zr h0 h4 h9 bd ht main A
  have W : Ring y U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact BoundedApexEdge.solid (W.map A) e1 e2 es x0 zr h0 h4 h9 bd ht main

end MinimalityExtra
