module

public import MinimalityExtra.BipyramidShortEdge
public import MinimalityExtra.ApexEdgeHeights

/-!
# A bipyramid over a pentagon: a sharper test from the short edge

The pentagon is `0 1 2 3 4`, the apices are `5` and `6`. `p`, `e`, `g` are the vectors from `3` to `5`, `4`, `6`, and `C` is the vector from `3` to
  `2`.

- `row_of_visible`: the row from the view along `23`, if the faces `046` and `045` are both not hidden.
- `sharp_count`: the computation with the heights and the three rows.
- `sharp_isLocallyRupert`: the theorem for one solid.
- `bipyramidWithASharperShortEdgeTestIsLocallyRupert`: the theorem for every linear image.
- `of_shortEdge_test`: the second test of `BipyramidWithAShortEdgeTestIsLocallyRupert` is a special case.
- `sharpEx_isLocallyRupert`, `sharpEx2_isLocallyRupert`: two solids that satisfy all hypotheses.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace ShortEdge

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring)
open SweepThroughAFace (Core Values view limit small continuous_view)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k s1 R : ℝ}

/-- The row `0 ≤ ⟪C, p - C⟫` from the view along `C = x 2 - x 3`, if the faces `046` and `045` are both not hidden in this view. The case that both
are hidden is `ApexEdgeHeights.lower_than`. -/
theorem row_of_visible {H s0 : ℝ} (W : Ring x U V a b m i d f J c k) (Lb : ApexEdgeHeights.Numbers a b m i d f J c k H s0 s1)
    (hL : ¬ IsLocallyRupert (univ.image x)) (V4C : 0 ≤ ⟪V 4, x 2 - x 3⟫) (U4C : 0 ≤ ⟪U 4, x 2 - x 3⟫) (fr : 0 < a - 1 + b - m) :
    0 ≤ ⟪x 2 - x 3, (x 5 - x 3) - (x 2 - x 3)⟫ := by
  obtain ⟨y, α, σ, hy, E, B, hLy, v4n, -⟩ := ApexEdgeHeights.setup W Lb hL
  obtain ⟨a0, b0, -, -, -, -, -, Δ⟩ := W.pos
  have y0 : y 0 = x 2 := by rw [hy]; rfl
  have y1 : y 1 = x 3 := by rw [hy]; rfl
  have y2 : y 2 = x 4 := by rw [hy]; rfl
  have y5 : y 5 = x 6 := by rw [hy]; rfl
  have y6 : y 6 = x 5 := by rw [hy]; rfl
  have eC : x 2 - x 3 = a⁻¹ • ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) := by
    rw [eq_inv_smul_iff₀ a0.ne']
    conv_rhs => rw [W.hm]
    module
  have o : 0 < det3 (y 1 - y 0) (y 5 - y 0) (y 6 - y 0) * det3 (y 2 - y 0) (y 5 - y 0) (y 6 - y 0) := by
    have s : ∀ u v : ℝ³, u - v = (u - x 3) - (v - x 3) := fun u v => (sub_sub_sub_cancel_right _ _ _).symm
    have d1 : det3 (x 3 - x 2) (x 6 - x 2) (x 5 - x 2) = b / a * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
      have e : x 3 - x 2 = -(x 2 - x 3) := by abel
      rw [e, s (x 6) (x 2), s (x 5) (x 2), eC]
      simp only [det3, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
    have d2 : det3 (x 4 - x 2) (x 6 - x 2) (x 5 - x 2) = (a - 1 + b - m) / a * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
      rw [s (x 4) (x 2), s (x 6) (x 2), s (x 5) (x 2), eC]
      simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
    rw [y0, y1, y2, y5, y6, d1, d2]
    have h1 := mul_pos (div_pos b0 a0) (div_pos fr a0)
    have := mul_pos h1 (mul_self_pos.2 Δ)
    linarith
  have sd : FourWalls.side y 0 = x 2 - x 3 := by rw [FourWalls.side, zero_smul, add_zero, y0, y1]
  have C : FourWalls.Cell y ![V 2, V 3, V 4, V 0, V 1] ![U 2, U 3, U 4, U 0, U 1] (FourWalls.side y 0) := by
    rw [sd]
    exact .inr ⟨V4C, U4C, o⟩
  have R := (E.row_side B v4n le_rfl C hLy).2
  rw [sd, y0, y6] at R
  rwa [← sub_sub_sub_cancel_right (x 5) (x 2) (x 3)] at R

/-- The contradiction from the heights and the rows. `β = a - 1`, `n = m - b s1`, `B = b s1`, `ρ = d / (b (1 - i))`. -/
theorem sharp_count {β n B R h ρ x D A B0 C0 : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (hcase : h * R = R ∨ h * R = B) (n0 : 0 ≤ n) (nβ : n < β) (D0 : 0 ≤ D)
    (ax : β * x ≤ n - D) (R1 : 1 < R) (ρ0 : 0 < ρ) (ρβ : ρ * β < 1) (test : ρ * n < B) (A0 : 0 ≤ A) (C00 : 0 ≤ C0) (row3 : B0 ≤ β * A)
    (row8 : h * A + (1 - h) * C0 ≤ x * (D + h * (R - x))) (row9 : h * A + (D + h * (R - x)) * ((R - x) - ρ * D) + (1 - h) * (1 + ρ) * C0 ≤ ρ * B0) :
    False := by
  have β0 : 0 < β := n0.trans_lt nβ
  have x1 : x < 1 := by
    have h2 : β * x < β * 1 := by linarith
    exact lt_of_mul_lt_mul_left h2 β0.le
  have X0 : 0 < R - x := by linarith
  have L0 : 0 < D + h * (R - x) := add_pos_of_nonneg_of_pos D0 (mul_pos h0 X0)
  have H0 : 0 < (R - x) - ρ * D := by
    have h2 : D < β * (R - x) := by
      have := mul_le_mul_of_nonneg_left (show 1 - x ≤ R - x by linarith) β0.le
      linarith
    have h3 := mul_lt_mul_of_pos_left h2 ρ0
    have h4 := mul_le_mul_of_nonneg_right ρβ.le X0.le
    linarith
  have h2 : (D + h * (R - x)) * ((R - x) - ρ * D) ≤ (ρ * β - h) * A := by
    have h3 := mul_le_mul_of_nonneg_left row3 ρ0.le
    have h4 := mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (add_pos one_pos ρ0).le) C00
    linarith
  have h3 : 0 < ρ * β - h := by
    by_contra! k
    exact absurd ((mul_pos L0 H0).trans_le h2) (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg k A0))
  have h4 : h * A ≤ x * (D + h * (R - x)) := by linarith [mul_nonneg (sub_nonneg.2 h1) C00]
  have h5 : h * ((R - x) - ρ * D) ≤ (ρ * β - h) * x := by
    refine le_of_mul_le_mul_left ?_ L0
    have h6 := mul_le_mul_of_nonneg_left h2 h0.le
    have h7 := mul_le_mul_of_nonneg_left h4 h3.le
    linarith
  have h6 : h * R ≤ ρ * n := by
    have h7 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left D0 h1) ρ0.le
    have h8 := mul_le_mul_of_nonneg_left ax ρ0.le
    linarith
  rcases hcase with e | e
  · have h7 := mul_lt_mul_of_pos_left nβ ρ0
    linarith
  · linarith

/-- The theorem for one solid. -/
theorem sharp_isLocallyRupert (W : Core x U V a b m i d f J c k s1 R) (s10 : 0 < s1) (n0 : b * s1 < m)
    (side : (k * (1 - b) + m * (1 - J - c) < 0 ∧ 1 - c - k < J * (b - m) ∧
        ∃ H s0 : ℝ, J * H + c * s0 + k = 1 ∧ i * H - d * s0 + f = 1 ∧ b * s0 ≤ H + m) ∨
      (0 ≤ k * (1 - b) + m * (1 - J - c) ∧ J * (b - m) ≤ 1 - c - k))
    (test : d * (m - b * s1) < b ^ 2 * s1 * (1 - i)) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  have Wr := W.toRing
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := Wr.pos
  obtain ⟨R1, an, _, _, G, N, Vl⟩ := W.values
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have J0 : 0 < J := i0.trans W.iJ
  have i1 : i < 1 := W.iJ.trans J1
  have j0 : 0 < 1 - i := sub_pos.2 i1
  have bb : b ≠ 0 := b0.ne'
  have R0 : 0 < R := one_pos.trans R1
  have s1l : s1 < 1 := Vl.ss.trans Vl.s01
  have eR : (1 - J) * R - k = c * s1 := by
    have h : (1 - i) * ((1 - J) * R - k - c * s1) = 0 := by linear_combination (1 - J) * W.hR - W.es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left j0.ne')
  -- the face `016`
  have D0 : 0 < J * d + c * i := add_pos (mul_pos J0 d0) (mul_pos c0 i0)
  obtain ⟨H, hH⟩ : ∃ z, z = (d * (1 - k) + c * (1 - f)) / (J * d + c * i) := ⟨_, rfl⟩
  obtain ⟨s0, hs⟩ : ∃ z, z = (i * (1 - k) - J * (1 - f)) / (J * d + c * i) := ⟨_, rfl⟩
  have e1 : J * H + c * s0 + k = 1 := by rw [hH, hs]; field_simp; ring
  have e2 : i * H - d * s0 + f = 1 := by rw [hH, hs]; field_simp; ring
  have La : 0 < (1 - J) * f - (1 - i) * k := W.es ▸ mul_pos s10 (add_pos (mul_pos c0 j0) (mul_pos d0 (sub_pos.2 J1)))
  have v1 : 1 - f - i * (a - m) < (i * b - d) * s1 := by
    have e : (i * b - d) * s1 - (1 - f - i * (a - m)) = (1 - i) * (R - 1) + i * (a - 1 - (m - b * s1)) := by linear_combination -W.hR
    have h := add_pos (mul_pos j0 (sub_pos.2 R1)) (mul_pos i0 (sub_pos.2 an))
    linarith
  -- the letters
  obtain ⟨p, hp⟩ : ∃ z, z = x 5 - x 3 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ z, z = x 4 - x 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ z, z = x 6 - x 3 := ⟨_, rfl⟩
  have vw : ∀ vp ve vg : ℝ, view x vp ve vg = vp • p + ve • e + vg • g := fun _ _ _ => by rw [view, hp, he, hg]
  have eB : x 1 - x 3 = i • p - d • e + f • g := by rw [hp, he, hg]; exact W.hB
  have eC : x 2 - x 3 = a⁻¹ • (p - b • e + m • g) := by
    rw [eq_inv_smul_iff₀ a0.ne', hp, he, hg]
    conv_rhs => rw [W.hm]
    module
  have eCv : x 2 - x 3 = view x a⁻¹ (-(b * a⁻¹)) (m * a⁻¹) := by rw [eC, vw]; module
  have g0 : g ≠ 0 := fun h => Δ (by rw [← hg, h]; simp [det3])
  have G0 : 0 < ⟪g, g⟫ := real_inner_self_pos.2 g0
  obtain ⟨u, hu⟩ : ∃ z, z = ⟪p, g⟫ / ⟪g, g⟫ := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ z, z = ⟪e, g⟫ / ⟪g, g⟫ := ⟨_, rfl⟩
  obtain ⟨pp, hpp⟩ : ∃ z, z = ⟪p, p⟫ / ⟪g, g⟫ := ⟨_, rfl⟩
  obtain ⟨pe, hpe⟩ : ∃ z, z = ⟪p, e⟫ / ⟪g, g⟫ := ⟨_, rfl⟩
  obtain ⟨ee, hee⟩ : ∃ z, z = ⟪e, e⟫ / ⟪g, g⟫ := ⟨_, rfl⟩
  have pg : ⟪p, g⟫ = u * ⟪g, g⟫ := by rw [hu, div_mul_cancel₀ _ G0.ne']
  have eg : ⟪e, g⟫ = S * ⟪g, g⟫ := by rw [hS, div_mul_cancel₀ _ G0.ne']
  have PP : ⟪p, p⟫ = pp * ⟪g, g⟫ := by rw [hpp, div_mul_cancel₀ _ G0.ne']
  have PE : ⟪p, e⟫ = pe * ⟪g, g⟫ := by rw [hpe, div_mul_cancel₀ _ G0.ne']
  have EE : ⟪e, e⟫ = ee * ⟪g, g⟫ := by rw [hee, div_mul_cancel₀ _ G0.ne']
  have scale : ∀ t : ℝ, 0 ≤ ⟪g, g⟫ * t → 0 ≤ t := fun t h => nonneg_of_mul_nonneg_right h G0
  obtain ⟨Zc, hZc⟩ : ∃ z, z = a⁻¹ * (u - b * S + m) := ⟨_, rfl⟩
  have CG : ⟪x 2 - x 3, g⟫ = Zc * ⟪g, g⟫ := by
    rw [eC, hZc]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, pg, eg]; ring
  have Lb : ApexEdgeHeights.Numbers a b m i d f J c k H s0 s1 := ⟨e1, e2, W.es, s10, n0, v1, sub_pos.2 W.K⟩
  -- the row from the view along `23`
  have row : 0 ≤ ⟪x 2 - x 3, (x 5 - x 3) - (x 2 - x 3)⟫ := by
    rcases side with ⟨u4, v4, H', s0', f1, f2, f3⟩ | ⟨u4, v4⟩
    · have es0 : s0' = s0 := by
        have h : (s0' - s0) * (J * d + c * i) = 0 := by linear_combination i * f1 - i * e1 - J * f2 + J * e2
        exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right D0.ne')
      have eH : H' = H := by
        have h : J * (H' - H) = 0 := by rw [es0] at f1; linear_combination f1 - e1
        exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left J0.ne')
      rw [es0, eH] at f3
      have l : b * (J + c + k - 1) < c * (a - 1 + b - m) := by
        have e : c * (a - 1 + b - m) - b * (J + c + k - 1) = c * (a - 1 - (m - b * s1)) - b * (1 - J) * (R - 1) := by
          linear_combination b * eR
        linarith [W.last]
      exact (ApexEdgeHeights.lower_than Wr Lb hL (by linarith) (by linarith) l f3).2
    · obtain ⟨t4, t40, h4⟩ := Vl.u4
      obtain ⟨t9, t90, h9⟩ := Vl.v4
      have eCv : x 2 - x 3 = view x a⁻¹ (-(b * a⁻¹)) (m * a⁻¹) := by rw [eC, vw]; module
      have U4C : ⟪U 4, x 2 - x 3⟫ = t4 / (a * k) * (k * (1 - b) + m * (1 - J - c)) := by rw [eCv, h4]; field_simp; ring
      have V4C : ⟪V 4, x 2 - x 3⟫ = t9 / (a * J) * (1 - c - k - J * (b - m)) := by rw [eCv, h9]; field_simp; ring
      refine row_of_visible Wr Lb hL ?_ ?_ (by linarith [mul_pos b0 (sub_pos.2 s1l)])
      · rw [V4C]; exact mul_nonneg (div_pos t90 (mul_pos a0 J0)).le (by linarith)
      · rw [U4C]; exact mul_nonneg (div_pos t40 (mul_pos a0 k0)).le u4
  obtain ⟨_, au', uZ, Z0, sS, -, ang⟩ := ApexEdgeHeights.heights Wr Lb hL (X := u) (Z := Zc) (S := S) (by rw [← hp, ← hg]; exact pg)
    (by rw [← hg]; exact CG) (by rw [← he, ← hg]; exact eg)
  have aZ : a * Zc = u - b * S + m := by rw [hZc, mul_inv_cancel_left₀ a0.ne']
  have au : (a - 1) * u ≤ m - b * s1 - (b * S - b * s1) := by linarith
  have ang' : pe ≤ S * u := by
    rw [← he, ← hp, ← hg, real_inner_comm p e, PE, pg] at ang
    exact le_of_mul_le_mul_right (by linarith) G0
  have uu : u * u ≤ pp := by
    have h := real_inner_self_nonneg (x := p - u • g)
    have e' : ⟪p - u • g, p - u • g⟫ = ⟪g, g⟫ * (pp - u * u) := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm p g, pg, PP]; ring
    rw [e'] at h
    exact sub_nonneg.1 (scale _ h)
  -- the same row in the letters
  have r3 : -b * (pe - b * ee + m * S - S * (u - b * S + m)) ≤ (a - 1) * (pp - b * pe + m * u - u * (u - b * S + m)) := by
    rw [← hp, eC] at row
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm p e, real_inner_comm p g, real_inner_comm e g, pg, eg, PP, PE, EE] at row
    have h6 : 0 ≤ a⁻¹ * a⁻¹ * (⟪g, g⟫ * (a * (pp - b * pe + m * u) -
        (pp + b * b * ee + m * m - 2 * b * pe + 2 * m * u - 2 * b * m * S))) := by
      refine row.trans_eq ?_
      field_simp; ring
    have h7 := scale _ (nonneg_of_mul_nonneg_right h6 (mul_pos (inv_pos.2 a0) (inv_pos.2 a0)))
    have h8 : 0 ≤ (u - b * S + m) * (u - b * S + m - a * u) := by
      refine mul_nonneg ?_ (by linarith [mul_le_mul_of_nonneg_left uZ a0.le])
      exact aZ ▸ (mul_pos a0 Z0).le
    linarith
  -- the two rows next to `e - (h / b) p`
  obtain ⟨h, hh⟩ : ∃ z, z = min (b * s1 / R) 1 := ⟨_, rfl⟩
  have h0 : 0 < h := hh ▸ lt_min (div_pos (mul_pos b0 s10) R0) one_pos
  have h1 : h ≤ 1 := hh ▸ min_le_right _ _
  have hR' : h * R ≤ b * s1 := by
    have := min_le_left (b * s1 / R) 1
    rw [← hh, le_div_iff₀ R0] at this; exact this
  have hcase : h * R = R ∨ h * R = b * s1 := by
    rcases le_total (b * s1 / R) 1 with k | k
    · right; rw [hh, min_eq_left k, div_mul_cancel₀ _ R0.ne']
    · left; rw [hh, min_eq_right k, one_mul]
  have n1 : 0 < m - b * s1 + h * R := add_pos (sub_pos.2 n0) (mul_pos h0 R0)
  have T : h * (R - 1) < a - 1 - (m - b * s1) := by
    have h2 : c * h < b * (1 - J) := by
      have h3 : c * h * R < b * (1 - J) * R := by
        have e : b * (1 - J) * R - c * (b * s1) = b * k := by linear_combination b * eR
        have h4 := mul_le_mul_of_nonneg_left hR' c0.le
        have := mul_pos b0 k0
        linarith
      exact lt_of_mul_lt_mul_right h3 R0.le
    have h3 := mul_le_mul_of_nonneg_right h2.le (sub_pos.2 R1).le
    have h4 : c * (h * (R - 1)) < c * (a - 1 - (m - b * s1)) := by linarith [W.last]
    exact lt_of_mul_lt_mul_left h4 c0.le
  have c1 : -h + (m * G + 1 - a) + G * (h * R - b * s1) < 0 := by
    have h2 := mul_lt_mul_of_pos_left Vl.G1 n1
    linarith
  have c6 : N * -h + (N + m - a) + (h * R - b * s1) < 0 := by
    have h2 := mul_le_mul_of_nonneg_left Vl.N1.le (sub_nonneg.2 h1)
    linarith
  have two : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), 0 ≤ ⟪view x (-(h - ξ)) b ((h - ξ) * R + ξ - b * s1), x 5 - x 1⟫ ∧
      0 ≤ ⟪view x (-(h - ξ)) b ((h - ξ) * R + ξ - b * s1), x 5 - x 3⟫ := by
    have A1 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), 0 < h - ξ := small (by fun_prop) (by simpa using h0)
    have A2 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), 0 < -(-(h - ξ) + (m * G + 1 - a) + G * ((h - ξ) * R + ξ - b * s1)) := by
      refine small (by fun_prop) ?_
      rw [sub_zero, add_zero]; exact neg_pos.2 c1
    have A6 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), 0 < -(N * -(h - ξ) + (N + m - a) + ((h - ξ) * R + ξ - b * s1)) := by
      refine small (by fun_prop) ?_
      rw [sub_zero, add_zero]; exact neg_pos.2 c6
    filter_upwards [A1, A2, A6, self_mem_nhdsWithin] with ξ a1 a2 a6 (ξ0 : 0 < ξ)
    have E1 : (m * G + 1 - a) / b * b = m * G + 1 - a := div_mul_cancel₀ _ bb
    have E6 : (N + m - a) / b * b = N + m - a := div_mul_cancel₀ _ bb
    refine rows_side W n0 Vl R1 hL a1 ξ0 (by rw [E1]; linarith) ?_ (by rw [E6]; linarith) (by linarith) ?_
    · have := mul_pos ξ0 (sub_pos.2 R1)
      linarith
    · have h2 : d / b < i := (div_lt_iff₀ b0).2 di
      have h3 := mul_le_mul_of_nonneg_left (show h - ξ ≤ 1 by linarith) (div_pos d0 b0).le
      linarith
  have cont : Continuous fun ξ => view x (-(h - ξ)) b ((h - ξ) * R + ξ - b * s1) := continuous_view (by fun_prop) (by fun_prop) (by fun_prop)
  have l1 := limit cont (two.mono fun _ h => h.1)
  have l2 := limit cont (two.mono fun _ h => h.2)
  rw [sub_zero, add_zero] at l1 l2
  have r8 : 0 ≤ -(h * pp) + b * pe + (h * R - b * s1) * u := by
    rw [vw, ← hp] at l2
    simp only [inner_add_left, real_inner_smul_left, real_inner_comm p e, real_inner_comm p g, PP, PE, pg] at l2
    refine scale _ (l2.trans_eq ?_)
    ring
  have r9 : 0 ≤ -(h * ((1 - i) * pp + d * pe - f * u)) + b * ((1 - i) * pe + d * ee - f * S) +
      (h * R - b * s1) * ((1 - i) * u + d * S - f) := by
    have e1 : x 5 - x 1 = p - (x 1 - x 3) := by rw [hp, sub_sub_sub_cancel_right]
    rw [vw, e1, eB] at l1
    simp only [inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm p e, real_inner_comm p g, real_inner_comm e g, pg, eg, PP, PE, EE] at l1
    refine scale _ (l1.trans_eq ?_)
    ring
  obtain ⟨ρ, hρ⟩ : ∃ z, z = d / (b * (1 - i)) := ⟨_, rfl⟩
  have bi : 0 < b * (1 - i) := mul_pos b0 j0
  have eρ : ρ * (b * (1 - i)) = d := by rw [hρ, div_mul_cancel₀ _ bi.ne']
  refine sharp_count (β := a - 1) (n := m - b * s1) (B := b * s1) (R := R) (h := h) (ρ := ρ) (x := u) (D := b * S - b * s1)
    (A := pp - b * pe + m * u - u * (u - b * S + m)) (B0 := -b * (pe - b * ee + m * S - S * (u - b * S + m))) (C0 := b * S * u - b * pe)
    h0 h1 hcase (sub_pos.2 n0).le an (sub_nonneg.2 (mul_le_mul_of_nonneg_left sS b0.le)) au R1 ?_ ?_ ?_ ?_ ?_ r3 ?_ ?_
  · exact hρ ▸ div_pos d0 bi
  · rw [hρ, div_mul_eq_mul_div, div_lt_one bi]; exact W.K
  · rw [hρ, div_mul_eq_mul_div, div_lt_iff₀ bi]
    linear_combination test
  · have h2 := mul_le_mul_of_nonneg_left ang' b0.le
    have e : pp - b * pe + m * u - u * (u - b * S + m) = (pp - u * u) + (b * (S * u) - b * pe) := by ring
    rw [e]; exact add_nonneg (sub_nonneg.2 uu) (sub_nonneg.2 h2)
  · have h2 := mul_le_mul_of_nonneg_left ang' b0.le
    linarith
  · linear_combination r8
  · have hf : f = (1 - i) * R + d * s1 := by linear_combination -W.hR
    have hd : d = ρ * (b * (1 - i)) := eρ.symm
    refine sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := 1 - i) (r9.trans_eq ?_) j0)
    rw [hf, hd]; ring

end ShortEdge

theorem bipyramidWithASharperShortEdgeTestIsLocallyRupert : BipyramidWithASharperShortEdgeTestIsLocallyRupert := by
  intro x U V a b m i d f J c k s1 R a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 es s10 n0 K hR last side test A
  have Wr : StoppedWall.Ring x U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact ShortEdge.sharp_isLocallyRupert (x := fun j => A (x j)) (U := fun j => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U j))
    (V := fun j => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V j)) { toRing := Wr.map A, es := es, K := K, hR := hR, last := last } s10 n0 side test

/-- With `1 < b`, `1 ≤ J + c` and `J m < k`, the inequalities of the second test of `BipyramidWithAShortEdgeTestIsLocallyRupert` imply those of
`BipyramidWithASharperShortEdgeTestIsLocallyRupert`. -/
theorem of_shortEdge_test {b m i d J c k s1 H s0 f : ℝ} (b1 : 1 < b) (Jc : 1 ≤ J + c) (km : J * m < k) (J0 : 0 < J) (m0 : 0 < m) (i1 : i < 1) (d0 : 0
  < d)
    (n0 : b * s1 < m) (test : d * (m - b * s1) * (1 - i + d) < b ^ 2 * s1 * (1 - i) ^ 2) (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1)
    (S : b * s0 < H + m) :
    ((k * (1 - b) + m * (1 - J - c) < 0 ∧ 1 - c - k < J * (b - m) ∧
        ∃ H s0 : ℝ, J * H + c * s0 + k = 1 ∧ i * H - d * s0 + f = 1 ∧ b * s0 ≤ H + m) ∨
      (0 ≤ k * (1 - b) + m * (1 - J - c) ∧ J * (b - m) ≤ 1 - c - k)) ∧
    d * (m - b * s1) < b ^ 2 * s1 * (1 - i) := by
  have k0 : 0 < k := (mul_pos J0 m0).trans km
  refine ⟨.inl ⟨?_, ?_, H, s0, e1, e2, S.le⟩, ?_⟩
  · have h1 := mul_neg_of_pos_of_neg k0 (sub_neg.2 b1)
    have h2 := mul_nonpos_of_nonneg_of_nonpos m0.le (show 1 - J - c ≤ 0 by linarith)
    linarith
  · have h1 := mul_lt_mul_of_pos_left b1 J0
    linarith
  · have j0 : 0 < 1 - i := sub_pos.2 i1
    refine lt_of_mul_lt_mul_right (a := 1 - i) ?_ j0.le
    have h1 := mul_nonneg (mul_nonneg d0.le (sub_nonneg.2 n0.le)) d0.le
    linarith

namespace ShortEdge

/-! ### Two examples

Both solids have `p`, `e`, `g` the unit vectors. They are given by `J`, `i`, `b`, `c`, `q = d / b`, `R`, `s1`, `n = m - b s1` and `a`. -/

/-- The corners. -/
noncomputable def sharpX (J i b c q R s1 n a : ℝ) : Fin 7 → ℝ³ :=
  ![!₂[J, c, (1 - J) * R - c * s1], !₂[i, -(q * b), (1 - i) * R + q * b * s1], !₂[a⁻¹, -(b * a⁻¹), (n + b * s1) * a⁻¹], !₂[0, 0, 0], !₂[0, 1, 0],
    !₂[1, 0, 0], !₂[0, 0, 1]]

/-- The outer normals at the apex `5`. `G` belongs to the face `125`. -/
noncomputable def sharpU (J b c R s1 n k G a : ℝ) : Fin 5 → ℝ³ :=
  ![!₂[R, s1, 1], !₂[1, ((n + b * s1) * G + 1 - a) / b, G], !₂[0, -((n + b * s1) / b), -1], !₂[0, 0, -1], !₂[1, 1, (1 - J - c) / k]]

/-- The outer normals at the apex `6`. `H`, `s0` belong to the face `016` and `N` to the face `126`. -/
noncomputable def sharpV (J b c s1 n k H s0 N a : ℝ) : Fin 5 → ℝ³ :=
  ![!₂[H, s0, 1], !₂[N, (N + (n + b * s1) - a) / b, 1], !₂[-1, -b⁻¹, 0], !₂[-1, 0, 0], !₂[(1 - c - k) / J, 1, 1]]

theorem sharp_normal {x : Fin 7 → ℝ³} {t : Finset (Fin 7)} {n : ℝ³} {v : ℝ} (h : ∀ j, (j ∈ t → ⟪n, x j⟫ = v) ∧ (j ∉ t → ⟪n, x j⟫ < v)) :
    IsOuterNormal x t n := fun i hi j => by
  rw [(h i).1 hi]; exact h j

/-- The first example: `b > 33` and the faces `046` and `045` are both hidden in the view along `C`. -/
theorem sharpEx_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun j => A
    (sharpX (905238499/17179869184) (225911167/4294967296) (69396749/2097152) (695780263/536870912) (128239699/8589934592)
      (70369633223425/70368744177664) (669090159/35184372088832) (612361755/34359738368) (279861047667/274877906944) j)) := by
  refine bipyramidWithASharperShortEdgeTestIsLocallyRupert
    (sharpX (905238499/17179869184) (225911167/4294967296) (69396749/2097152) (695780263/536870912) (128239699/8589934592)
      (70369633223425/70368744177664) (669090159/35184372088832) (612361755/34359738368) (279861047667/274877906944))
    (sharpU (905238499/17179869184) (69396749/2097152) (695780263/536870912) (70369633223425/70368744177664) (669090159/35184372088832)
      (612361755/34359738368) ((1 - (905238499/17179869184)) * (70369633223425/70368744177664) - (695780263/536870912) * (669090159/35184372088832))
      (57250514623691713463680/57251514715605568678989) (279861047667/274877906944))
    (sharpV (905238499/17179869184) (69396749/2097152) (695780263/536870912) (669090159/35184372088832) (612361755/34359738368) ((1 -
      (905238499/17179869184)) * (70369633223425/70368744177664) - (695780263/536870912) * (669090159/35184372088832))
      (2050996684327176265095803686863963403717/2051463280264924218396753652124030599168)
      (19518779704122024444736507757237355/1025731640132462109198376826062015299584) (2276010274351087311155/2277010366264942526464)
      (279861047667/274877906944))
    (279861047667/274877906944) (69396749/2097152) ((612361755/34359738368) + (69396749/2097152) * (669090159/35184372088832)) (225911167/4294967296)
      ((128239699/8589934592) * (69396749/2097152)) ((1 - (225911167/4294967296)) * (70369633223425/70368744177664) + ((128239699/8589934592) *
      (69396749/2097152)) * (669090159/35184372088832)) (905238499/17179869184) (695780263/536870912) ((1 - (905238499/17179869184)) *
      (70369633223425/70368744177664) - (695780263/536870912) * (669090159/35184372088832)) (669090159/35184372088832) (70369633223425/70368744177664)
    ?u0 ?u1 ?u2 ?u3 ?u4 ?v0 ?v1 ?v2 ?v3 ?v4 ?hm ?hA ?hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (.inl ⟨by norm_num, by norm_num,
      (2050996684327176265095803686863963403717/2051463280264924218396753652124030599168),
      (19518779704122024444736507757237355/1025731640132462109198376826062015299584), by norm_num, by norm_num, by norm_num⟩) (by norm_num) A
  case u0 =>
    refine sharp_normal (v := (70369633223425/70368744177664)) fun j => ?_
    fin_cases j <;> norm_num [sharpX, sharpU, PiLp.inner_apply, Fin.sum_univ_three]
  case u1 =>
    refine sharp_normal (v := 1) fun j => ?_
    fin_cases j <;> norm_num [sharpX, sharpU, PiLp.inner_apply, Fin.sum_univ_three]
  case u2 =>
    refine sharp_normal (v := 0) fun j => ?_
    fin_cases j <;> norm_num [sharpX, sharpU, PiLp.inner_apply, Fin.sum_univ_three]
  case u3 =>
    refine sharp_normal (v := 0) fun j => ?_
    fin_cases j <;> norm_num [sharpX, sharpU, PiLp.inner_apply, Fin.sum_univ_three]
  case u4 =>
    refine sharp_normal (v := 1) fun j => ?_
    fin_cases j <;> norm_num [sharpX, sharpU, PiLp.inner_apply, Fin.sum_univ_three]
  case v0 =>
    refine sharp_normal (v := 1) fun j => ?_
    fin_cases j <;> norm_num [sharpX, sharpV, PiLp.inner_apply, Fin.sum_univ_three]
  case v1 =>
    refine sharp_normal (v := 1) fun j => ?_
    fin_cases j <;> norm_num [sharpX, sharpV, PiLp.inner_apply, Fin.sum_univ_three]
  case v2 =>
    refine sharp_normal (v := 0) fun j => ?_
    fin_cases j <;> norm_num [sharpX, sharpV, PiLp.inner_apply, Fin.sum_univ_three]
  case v3 =>
    refine sharp_normal (v := 0) fun j => ?_
    fin_cases j <;> norm_num [sharpX, sharpV, PiLp.inner_apply, Fin.sum_univ_three]
  case v4 =>
    refine sharp_normal (v := 1) fun j => ?_
    fin_cases j <;> norm_num [sharpX, sharpV, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals
    ext l
    fin_cases l <;> norm_num [sharpX]

/-- The second example: `b < 0.07` and `J + c < 1`, and both faces are not hidden. `BipyramidWithAShortEdgeTestIsLocallyRupert` does not apply. -/
theorem sharpEx2_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun j => A
    (sharpX (46480883/67108864) (624895949/1073741824) (147300931/2147483648) (72127231/268435456) (8385699/268435456)
      (562951013788643/562949953421312) (915790493/2147483648) (1054183561/34359738368) (290110890094343/281474976710656) j)) := by
  refine bipyramidWithASharperShortEdgeTestIsLocallyRupert
    (sharpX (46480883/67108864) (624895949/1073741824) (147300931/2147483648) (72127231/268435456) (8385699/268435456)
      (562951013788643/562949953421312) (915790493/2147483648) (1054183561/34359738368) (290110890094343/281474976710656))
    (sharpU (46480883/67108864) (147300931/2147483648) (72127231/268435456) (562951013788643/562949953421312) (915790493/2147483648)
      (1054183561/34359738368) ((1 - (46480883/67108864)) * (562951013788643/562949953421312) - (72127231/268435456) * (915790493/2147483648))
      (252098419062792662750296/252098897798542567704121) (290110890094343/281474976710656))
    (sharpV (46480883/67108864) (147300931/2147483648) (72127231/268435456) (915790493/2147483648) (1054183561/34359738368) ((1 - (46480883/67108864))
      * (562951013788643/562949953421312) - (72127231/268435456) * (915790493/2147483648))
      (3437861799591844846705174149833843700449/3437866434082294962487980422974782046208)
      (5592637718213310596378945517126815/13114419685677699899627610866450432) (332901751201146083642911/332902229936895988596736)
      (290110890094343/281474976710656))
    (290110890094343/281474976710656) (147300931/2147483648) ((1054183561/34359738368) + (147300931/2147483648) * (915790493/2147483648))
      (624895949/1073741824) ((8385699/268435456) * (147300931/2147483648)) ((1 - (624895949/1073741824)) * (562951013788643/562949953421312) +
      ((8385699/268435456) * (147300931/2147483648)) * (915790493/2147483648)) (46480883/67108864) (72127231/268435456) ((1 - (46480883/67108864)) *
      (562951013788643/562949953421312) - (72127231/268435456) * (915790493/2147483648)) (915790493/2147483648) (562951013788643/562949953421312)
    ?u0 ?u1 ?u2 ?u3 ?u4 ?v0 ?v1 ?v2 ?v3 ?v4 ?hm ?hA ?hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (.inr ⟨by norm_num, by norm_num⟩) (by norm_num) A
  case u0 =>
    refine sharp_normal (v := (562951013788643/562949953421312)) fun j => ?_
    fin_cases j <;> norm_num [sharpX, sharpU, PiLp.inner_apply, Fin.sum_univ_three]
  case u1 =>
    refine sharp_normal (v := 1) fun j => ?_
    fin_cases j <;> norm_num [sharpX, sharpU, PiLp.inner_apply, Fin.sum_univ_three]
  case u2 =>
    refine sharp_normal (v := 0) fun j => ?_
    fin_cases j <;> norm_num [sharpX, sharpU, PiLp.inner_apply, Fin.sum_univ_three]
  case u3 =>
    refine sharp_normal (v := 0) fun j => ?_
    fin_cases j <;> norm_num [sharpX, sharpU, PiLp.inner_apply, Fin.sum_univ_three]
  case u4 =>
    refine sharp_normal (v := 1) fun j => ?_
    fin_cases j <;> norm_num [sharpX, sharpU, PiLp.inner_apply, Fin.sum_univ_three]
  case v0 =>
    refine sharp_normal (v := 1) fun j => ?_
    fin_cases j <;> norm_num [sharpX, sharpV, PiLp.inner_apply, Fin.sum_univ_three]
  case v1 =>
    refine sharp_normal (v := 1) fun j => ?_
    fin_cases j <;> norm_num [sharpX, sharpV, PiLp.inner_apply, Fin.sum_univ_three]
  case v2 =>
    refine sharp_normal (v := 0) fun j => ?_
    fin_cases j <;> norm_num [sharpX, sharpV, PiLp.inner_apply, Fin.sum_univ_three]
  case v3 =>
    refine sharp_normal (v := 0) fun j => ?_
    fin_cases j <;> norm_num [sharpX, sharpV, PiLp.inner_apply, Fin.sum_univ_three]
  case v4 =>
    refine sharp_normal (v := 1) fun j => ?_
    fin_cases j <;> norm_num [sharpX, sharpV, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals
    ext l
    fin_cases l <;> norm_num [sharpX]

end ShortEdge

end MinimalityExtra
