module

public import MinimalityExtra
public import MinimalityExtra.OneLabelViews
public import MinimalityExtra.CommonDiagonal

/-!
# A bipyramid over a pentagon with room for two quadrilateral outlines: the proof

Proof of `BipyramidWithRoomForTwoQuadrilateralsIsLocallyRupert`, from `TwoQuadrilateralsWithACommonDiagonalAreLocallyRupert`.

- The values of the face normals on a view are `OneLabel.faces`.
- `side_eq`: the side of a vertex with respect to the diagonal `56`.
- `outline_C`: the outline `1 5 3 6` near the view `e - r g`.
- `outline_D`: the outline `2 5 4 6` in the view `lam p - e + (T - lam) g`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace TwoQuadrilateralRoom

open Minimality.TricappedViews (off)
open Minimality.TricappedViews (on off')
open StoppedWall (Ring outline_of)
open SweepThroughAFace (view inner_view ValuesAnyG)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k s1 R H s0 G N : ℝ}

private theorem side_eq (z : Fin 7) (α β γ vp ve vg : ℝ) (h : x z - x 3 = α • (x 5 - x 3) + β • (x 4 - x 3) + γ • (x 6 - x 3)) :
    det3 (x 6 - x 5) (x z - x 5) (view x vp ve vg) = (ve * (α - 1 + γ) - β * (vp + vg)) * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
  have e1 : x 6 - x 5 = (x 6 - x 3) - (x 5 - x 3) := by abel
  have e2 : x z - x 5 = (x z - x 3) - (x 5 - x 3) := by abel
  rw [e1, e2, h]
  unfold view
  generalize x 5 - x 3 = p, x 4 - x 3 = e, x 6 - x 3 = g
  simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem outline_C (W : Ring x U V a b m i d f J c k) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N) {u ε r : ℝ} (hu : u = (m * G + 1 - a) / b)
    (ε0 : 0 < ε) (r0 : 0 < r) (ur : u < G * r) (U0 : R * ε < s1 - r) (U2 : r < m / b)
    (V0 : H * ε < s0 - r) (V1 : (N + m - a) / b - r - N * ε < 0) (V2 : ε < 1 / b) :
    HasOutline x (view x (-ε) 1 (-r)) ![1, 5, 3, 6] := by
  have p3 : 0 < ⟪U 3, view x (-ε) 1 (-r)⟫ := by
    obtain ⟨t, t0, h⟩ := Vs.u3
    rw [h]; exact mul_pos t0 (by linarith)
  have p0 : 0 < ⟪U 0, view x (-ε) 1 (-r)⟫ := by
    obtain ⟨t, t0, h⟩ := Vs.u0
    rw [h]; exact mul_pos t0 (by linarith)
  have n1 : ⟪U 1, view x (-ε) 1 (-r)⟫ < 0 := by
    obtain ⟨t, t0, h⟩ := Vs.u1
    rw [h, ← hu]; exact mul_neg_of_pos_of_neg t0 (by linarith)
  have n2 : ⟪U 2, view x (-ε) 1 (-r)⟫ < 0 := by
    obtain ⟨t, t0, h⟩ := Vs.u2
    rw [h]; exact mul_neg_of_pos_of_neg t0 (by linarith)
  have p4 : 0 < ⟪V 0, view x (-ε) 1 (-r)⟫ := by
    obtain ⟨t, t0, h⟩ := Vs.v0
    rw [h]; exact mul_pos t0 (by linarith)
  have n6 : ⟪V 1, view x (-ε) 1 (-r)⟫ < 0 := by
    obtain ⟨t, t0, h⟩ := Vs.v1
    rw [h]; exact mul_neg_of_pos_of_neg t0 (by linarith)
  have n7 : ⟪V 2, view x (-ε) 1 (-r)⟫ < 0 := by
    obtain ⟨t, t0, h⟩ := Vs.v2
    rw [h]; exact mul_neg_of_pos_of_neg t0 (by linarith)
  have p8 : 0 < ⟪V 3, view x (-ε) 1 (-r)⟫ := by
    obtain ⟨t, t0, h⟩ := Vs.v3
    rw [h]; exact mul_pos t0 (by linarith)
  have u0 : view x (-ε) 1 (-r) ≠ 0 := fun h => by rw [h, inner_zero_right] at p3; exact lt_irrefl _ p3
  refine outline_of W u0 _ ![0, 3, 8, 5] ![1, 2, 7, 6] (fun j => ?_) (fun j => ?_) (by decide)
  · fin_cases j
    exacts [p0, p3, p8, p4]
  · fin_cases j
    exacts [n1, n2, n7, n6]

private theorem outline_D (W : Ring x U V a b m i d f J c k) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N) {u lam μ : ℝ} (hu : u = (m * G + 1 - a) / b)
    (l0 : 0 < lam) (μ0 : 0 < μ) (U1 : 0 < lam - u + G * μ) (U2 : m / b < μ) (U4 : 0 < lam - 1 + (1 - J - c) / k * μ)
    (V1 : 0 < N * lam - (N + m - a) / b + μ) (V2 : 1 / b < lam) (V4 : 0 < (1 - c - k) / J * lam - 1 + μ) :
    HasOutline x (view x lam (-1) μ) ![2, 5, 4, 6] := by
  have p1 : 0 < ⟪U 1, view x lam (-1) μ⟫ := by
    obtain ⟨t, t0, h⟩ := Vs.u1
    rw [h, ← hu]; exact mul_pos t0 (by linarith)
  have n2 : ⟪U 2, view x lam (-1) μ⟫ < 0 := by
    obtain ⟨t, t0, h⟩ := Vs.u2
    rw [h]; exact mul_neg_of_pos_of_neg t0 (by linarith)
  have n3 : ⟪U 3, view x lam (-1) μ⟫ < 0 := by
    obtain ⟨t, t0, h⟩ := Vs.u3
    rw [h]; exact mul_neg_of_pos_of_neg t0 (by linarith)
  have p4 : 0 < ⟪U 4, view x lam (-1) μ⟫ := by
    obtain ⟨t, t0, h⟩ := Vs.u4
    rw [h]; exact mul_pos t0 (by linarith)
  have p6 : 0 < ⟪V 1, view x lam (-1) μ⟫ := by
    obtain ⟨t, t0, h⟩ := Vs.v1
    rw [h]; exact mul_pos t0 (by linarith)
  have n7 : ⟪V 2, view x lam (-1) μ⟫ < 0 := by
    obtain ⟨t, t0, h⟩ := Vs.v2
    have e : -1 / b = -(1 / b) := by ring
    rw [h, e]; exact mul_neg_of_pos_of_neg t0 (by linarith)
  have n8 : ⟪V 3, view x lam (-1) μ⟫ < 0 := by
    obtain ⟨t, t0, h⟩ := Vs.v3
    rw [h]; exact mul_neg_of_pos_of_neg t0 (by linarith)
  have p9 : 0 < ⟪V 4, view x lam (-1) μ⟫ := by
    obtain ⟨t, t0, h⟩ := Vs.v4
    rw [h]; exact mul_pos t0 (by linarith)
  have u0 : view x lam (-1) μ ≠ 0 := fun h => by rw [h, inner_zero_right] at p1; exact lt_irrefl _ p1
  refine outline_of W u0 _ ![1, 4, 9, 6] ![2, 3, 8, 7] (fun j => ?_) (fun j => ?_) (by decide)
  · fin_cases j
    exacts [p1, p4, p9, p6]
  · fin_cases j
    exacts [n2, n3, n8, n7]

end TwoQuadrilateralRoom

open TwoQuadrilateralRoom StoppedWall SweepThroughAFace Minimality.TricappedViews in
theorem bipyramidWithRoomForTwoQuadrilateralsIsLocallyRupert : BipyramidWithRoomForTwoQuadrilateralsIsLocallyRupert := by
  intro x U V a b m i d f J c k s1 T F I lam U0 U1 U2 U3 U4 V0 V1 V2 V3 V4 hm hA hB c0 d0 iJ J1 es s10 mb am v1 hT hF hI l1 l2 l3 l4 l5
  have W : Ring x U V a b m i d f J c k := ⟨U0, U1, U2, U3, U4, V0, V1, V2, V3, V4, hm, hA, hB, c0, d0, iJ, J1⟩
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have j0 : 0 < 1 - i := by linarith
  obtain ⟨R, hR⟩ : ∃ R, (1 - i) * R = f - d * s1 := ⟨(f - d * s1) / (1 - i), by field_simp⟩
  obtain ⟨R1, nR, H, s0, G, N, A2, B2, Vs, -⟩ := OneLabel.faces W es hR
  have G1 := Vs.G1
  have N1 := Vs.N1
  have s01 := Vs.s01
  have ss := Vs.ss
  have R0 : 0 < R := one_pos.trans R1
  have a1 : 1 < a := by
    have h : 0 < (a - 1) * R := lt_trans (by linarith) nR
    linarith [pos_of_mul_pos_left h R0.le]
  have H1 : H < 1 := by
    obtain ⟨t, t0, h⟩ := Vs.v0
    have h1 : ⟪V 0, x 5 - x 6⟫ < 0 := off W.b0 5 6
    have e : x 5 - x 6 = view x 1 0 0 - view x 0 0 1 := by unfold view; module
    rw [e, inner_sub_right, h, h] at h1
    exact lt_of_mul_lt_mul_left (by linarith : t * H < t * 1) t0.le
  have eF : (1 - J - c) / k = F := by rw [div_eq_iff k0.ne', ← hF, mul_comm]
  have eI : (1 - c - k) / J = I := by rw [div_eq_iff (i0.trans iJ).ne', ← hI, mul_comm]
  -- the faces `125` and `126`
  obtain ⟨u, hu⟩ : ∃ u, u = (m * G + 1 - a) / b := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (N + m - a) / b := ⟨_, rfl⟩
  have bu : b * u = m * G + 1 - a := by rw [hu]; field_simp
  have bv : b * v = N + m - a := by rw [hv]; field_simp
  have eU : i - d * u + f * G = 1 := by
    obtain ⟨t, t0, h⟩ := Vs.u1
    have h1 : ⟪U 1, x 1 - x 5⟫ = 0 := Minimality.TricappedViews.on W.a1 1 5
    have e : x 1 - x 5 = view x i (-d) f - view x 1 0 0 := by
      have e : x 1 - x 5 = (x 1 - x 3) - (x 5 - x 3) := by abel
      rw [e, hB]; unfold view; module
    rw [e, inner_sub_right, h, h, ← hu] at h1
    have h2 : t * (i - d * u + f * G - 1) = 0 := by linear_combination h1
    linarith [(mul_eq_zero.1 h2).resolve_left t0.ne']
  have eV : i * N - d * v + f = 1 := by
    obtain ⟨t, t0, h⟩ := Vs.v1
    have h1 : ⟪V 1, x 1 - x 6⟫ = 0 := Minimality.TricappedViews.on W.b1 1 6
    have e : x 1 - x 6 = view x i (-d) f - view x 0 0 1 := by
      have e : x 1 - x 6 = (x 1 - x 3) - (x 6 - x 3) := by abel
      rw [e, hB]; unfold view; module
    rw [e, inner_sub_right, h, h, ← hv] at h1
    have h2 : t * (i * N - d * v + f - 1) = 0 := by linear_combination h1
    linarith [(mul_eq_zero.1 h2).resolve_left t0.ne']
  have GR : G * R < 1 := by
    have h : (b * f - d * m) * (G * R - 1) = d * (m - b * s1 - (a - 1) * R) := by
      linear_combination b * R * eU + d * R * bu + b * hR
    have h1 : (b * f - d * m) * (G * R - 1) < 0 := h ▸ mul_neg_of_pos_of_neg d0 (sub_neg.2 nR)
    exact sub_neg.1 (neg_of_mul_neg_right h1 L0.le)
  have us : u < G * s1 := by
    have h1 : G * (f - d * s1) < 1 - i := by
      have h2 := mul_lt_mul_of_pos_left GR j0
      rw [← hR]; linarith
    have h3 : d * u < d * (G * s1) := by linarith
    exact lt_of_mul_lt_mul_left h3 d0.le
  have vs : v < s1 := by
    have e : (i * b - d) * v = 1 - f - i * (a - m) := by linear_combination i * bv + eV
    exact lt_of_mul_lt_mul_left (e ▸ v1) (sub_pos.2 di).le
  -- the two bounds of `r`
  obtain ⟨q, hq⟩ : ∃ q, q = (m - a + 1) / b := ⟨_, rfl⟩
  have bq : b * q = m - a + 1 := by rw [hq]; field_simp
  have q0 : 0 < q := hq ▸ div_pos (by linarith) b0
  have uq : u < G * q := by
    have h : b * u < b * (G * q) := by
      have e : b * (G * q) - b * u = (a - 1) * (1 - G) := by linear_combination G * bq - bu
      linarith [mul_pos (sub_pos.2 a1) (sub_pos.2 G1)]
    exact lt_of_mul_lt_mul_left h b0.le
  have vq : v < q := lt_of_mul_lt_mul_left (by linarith : b * v < b * q) b0.le
  have qm : q < m / b := hq ▸ (div_lt_div_iff_of_pos_right b0).2 (by linarith)
  -- a value `r` just below both bounds
  have u1 : u < G * min s1 q := by
    rcases min_cases s1 q with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; exact us
    · rw [h]; exact uq
  have v1' : v < min s1 q := lt_min vs vq
  have left : ∀ g : ℝ → ℝ, Continuous g → 0 < g (min s1 q) → ∀ᶠ r in 𝓝[<] (min s1 q), 0 < g r := fun g c h =>
    ((c.tendsto _).eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hi, r0, vr, ur⟩ : ∃ r : ℝ, r < min s1 q ∧ 0 < r ∧ 0 < r - v ∧ 0 < G * r - u :=
    (Eventually.and (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[<] (min s1 q), r ∈ Set.Iio (min s1 q)) <|
      (left (fun r => r) continuous_id (lt_min s10 q0)).and <|
      (left (fun r => r - v) (by fun_prop) (sub_pos.2 v1')).and (left (fun r => G * r - u) (by fun_prop) (sub_pos.2 u1))).exists
  have vr : v < r := sub_pos.1 vr
  have ur : u < G * r := sub_pos.1 ur
  have rs : r < s1 := hi.trans_le (min_le_left _ _)
  have rq : r < q := hi.trans_le (min_le_right _ _)
  have r1 : r < 1 := rs.trans (ss.trans s01)
  -- the number `T`
  have Ts : d * (T - s0) = i * (1 - H) := by linear_combination hT + B2
  have Tv : d * (T - v) = i * (1 - N) := by linear_combination hT + eV
  have sT : s0 < T := sub_pos.1 (pos_of_mul_pos_right (Ts ▸ mul_pos i0 (sub_pos.2 H1)) d0.le)
  have rT : r < T := rs.trans (ss.trans sT)
  -- the view near `e - r g`
  have ev : ∀ g : ℝ → ℝ, Continuous g → 0 < g 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < g ε := fun g c h =>
    ((c.tendsto 0).eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, ε0, e0, e5, e6, e7, eq, e1⟩ : ∃ ε : ℝ, 0 < ε ∧ 0 < s1 - r - R * ε ∧ 0 < s0 - r - H * ε ∧
      0 < r - v + N * ε ∧ 0 < 1 / b - ε ∧ 0 < q - r - ε ∧ 0 < 1 - r - ε := by
    refine (Eventually.and (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioi 0) <|
      (ev (fun ε => s1 - r - R * ε) (by fun_prop) (by simpa using rs)).and <|
      (ev (fun ε => s0 - r - H * ε) (by fun_prop) (by simpa using rs.trans ss)).and <|
      (ev (fun ε => r - v + N * ε) (by fun_prop) (by simpa using vr)).and <|
      (ev (fun ε => 1 / b - ε) (by fun_prop) (by simpa using b0)).and <|
      (ev (fun ε => q - r - ε) (by fun_prop) (by simpa using rq)).and <|
      (ev (fun ε => 1 - r - ε) (by fun_prop) (by simpa using r1))).exists
  have o1 : HasOutline x (view x (-ε) 1 (-r)) ![1, 5, 3, 6] :=
    outline_C W Vs hu ε0 r0 ur (by linarith) (rq.trans qm) (by linarith) (by rw [← hv]; linarith) (by linarith)
  -- the view `lam p - e + (T - lam) g`
  have l0 : 0 < lam := pos_of_mul_pos_right (one_pos.trans l1) b0.le
  have μm : m / b < T - lam := (div_lt_iff₀' b0).2 (by linarith)
  have μ0 : 0 < T - lam := (div_pos m0 b0).trans μm
  have lb : 1 / b < lam := (div_lt_iff₀' b0).2 l1
  have o2 : HasOutline x (view x lam (-1) (T - lam)) ![2, 5, 4, 6] := by
    refine outline_D W Vs hu l0 μ0 ?_ μm (by rw [eF]; linarith) ?_ lb (by rw [eI]; linarith)
    · have h : d * (lam - u + G * (T - lam)) = (1 - G) * (d * lam + (1 - i)) := by linear_combination G * hT + eU
      have h1 : 0 < d * lam + (1 - i) := add_pos (mul_pos d0 l0) j0
      exact pos_of_mul_pos_right (h ▸ mul_pos (sub_pos.2 G1) h1) d0.le
    · rw [← hv]
      have h : d * (N * lam - v + (T - lam)) = (1 - N) * (i - d * lam) := by linear_combination Tv
      exact pos_of_mul_pos_right (h ▸ mul_pos (sub_pos.2 N1) (sub_pos.2 l5)) d0.le
  -- the sides of the diagonal `56`
  obtain ⟨Δ0, hΔ⟩ : ∃ z, z = det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := ⟨_, rfl⟩
  have pair : ∀ s t : ℝ, 0 ≤ s * t → 0 ≤ s * Δ0 * (t * Δ0) := fun s t h => by
    have e : s * Δ0 * (t * Δ0) = s * t * (Δ0 * Δ0) := by ring
    rw [e]; exact mul_nonneg h (mul_self_nonneg _)
  have h2 : x 2 - x 3 = (1 / a) • (x 5 - x 3) + (-(b / a)) • (x 4 - x 3) + (m / a) • (x 6 - x 3) := by
    have e : x 2 - x 3 = a⁻¹ • (a • (x 2 - x 3)) := by rw [inv_smul_smul₀ a0.ne']
    have e' : a • (x 2 - x 3) = (x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3) := by rw [hm]; module
    rw [e, e']; module
  have h1 : x 1 - x 3 = i • (x 5 - x 3) + (-d) • (x 4 - x 3) + f • (x 6 - x 3) := by rw [hB]; module
  have h3 : x 3 - x 3 = (0 : ℝ) • (x 5 - x 3) + (0 : ℝ) • (x 4 - x 3) + (0 : ℝ) • (x 6 - x 3) := by module
  have h4 : x 4 - x 3 = (0 : ℝ) • (x 5 - x 3) + (1 : ℝ) • (x 4 - x 3) + (0 : ℝ) • (x 6 - x 3) := by module
  have S : ∀ vp ve vg : ℝ,
      det3 (x 6 - x 5) (x 1 - x 5) (view x vp ve vg) = (ve * (i - 1 + f) - -d * (vp + vg)) * Δ0 ∧
      det3 (x 6 - x 5) (x 2 - x 5) (view x vp ve vg) = (ve * (1 / a - 1 + m / a) - -(b / a) * (vp + vg)) * Δ0 ∧
      det3 (x 6 - x 5) (x 3 - x 5) (view x vp ve vg) = (ve * (0 - 1 + 0) - 0 * (vp + vg)) * Δ0 ∧
      det3 (x 6 - x 5) (x 4 - x 5) (view x vp ve vg) = (ve * (0 - 1 + 0) - 1 * (vp + vg)) * Δ0 := fun vp ve vg => by
    rw [hΔ]
    exact ⟨side_eq 1 _ _ _ _ _ _ h1, side_eq 2 _ _ _ _ _ _ h2, side_eq 3 _ _ _ _ _ _ h3, side_eq 4 _ _ _ _ _ _ h4⟩
  obtain ⟨y1, y2, y3, y4⟩ := S (-ε) 1 (-r)
  obtain ⟨w1, w2, w3, w4⟩ := S lam (-1) (T - lam)
  have s1y : 0 ≤ 1 * (i - 1 + f) - -d * (-ε + -r) := by
    have h : 0 < d * (T - r - ε) := mul_pos d0 (by
      have : r + ε < T := by
        have h1 : r + ε < s1 := by
          have := mul_le_mul_of_nonneg_right R1.le ε0.le
          linarith
        exact h1.trans (ss.trans sT)
      linarith)
    linarith
  have s2y : 0 ≤ 1 * (1 / a - 1 + m / a) - -(b / a) * (-ε + -r) := by
    have e : 1 * (1 / a - 1 + m / a) - -(b / a) * (-ε + -r) = b * (q - r - ε) / a := by
      rw [hq]; field_simp; ring
    rw [e]
    exact (div_pos (mul_pos b0 eq) a0).le
  have s1w : -1 * (i - 1 + f) - -d * (lam + (T - lam)) = 0 := by linear_combination hT
  have s2w : 0 ≤ -1 * (1 / a - 1 + m / a) - -(b / a) * (lam + (T - lam)) := by
    have e : -1 * (1 / a - 1 + m / a) - -(b / a) * (lam + (T - lam)) = (b * T - m - 1 + a) / a := by
      field_simp; ring
    rw [e]
    exact (div_pos (by linarith) a0).le
  refine twoQuadrilateralsWithACommonDiagonalAreLocallyRupert 7 x 1 3 2 4 5 6 _ _ (by decide) (by decide) o1 o2 ?_ ?_ ?_ ?_
  · change 0 ≤ det3 (x 6 - x 5) (x 1 - x 5) (view x (-ε) 1 (-r)) * det3 (x 6 - x 5) (x 2 - x 5) (view x (-ε) 1 (-r))
    rw [y1, y2]; exact pair _ _ (mul_nonneg s1y s2y)
  · change 0 ≤ det3 (x 6 - x 5) (x 3 - x 5) (view x (-ε) 1 (-r)) * det3 (x 6 - x 5) (x 4 - x 5) (view x (-ε) 1 (-r))
    rw [y3, y4]; exact pair _ _ (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
  · change 0 ≤ det3 (x 6 - x 5) (x 2 - x 5) (view x lam (-1) (T - lam)) * det3 (x 6 - x 5) (x 3 - x 5) (view x lam (-1) (T - lam))
    rw [w2, w3]; exact pair _ _ (mul_nonneg s2w (by linarith))
  · change 0 ≤ det3 (x 6 - x 5) (x 4 - x 5) (view x lam (-1) (T - lam)) * det3 (x 6 - x 5) (x 1 - x 5) (view x lam (-1) (T - lam))
    rw [w4, w1, s1w, zero_mul, mul_zero]

end MinimalityExtra
