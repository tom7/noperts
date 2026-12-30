module

public import MinimalityExtra.BipyramidShortEdge
public import MinimalityExtra.ApexEdgeHeights
public import MinimalityExtra.BipyramidWithTwoScalarTests

/-!
# A bipyramid over a pentagon: tests by the heights along the short edge

The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices `P`, `Q`. With `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`.

- `shortEdgeRows`: the three rows at the short edge for a solid which is not locally Rupert.
- `lengths`: the facts on the lengths and angles of `p`, `e`, `g` at a solid which is not locally Rupert.
- `belowEdge`, `twoViews`: the two theorems for one solid.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace ShortHeights

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring ring_rows apices_v)
open SweepThroughAFace (Core view view_pos view_neg continuous_view small limit)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k s1 R H s0 : ℝ}

/-- The algebra of the three rows. `X S M Y P` are `p·g`, `e·g`, `p·e`, `e·e`, `p·p` divided by `g·g`, `r = d / (b (1 - i))`, `h = b s / R`. -/
theorem rows_algebra {X S M Y P a b m s r h R : ℝ} (b0 : 0 < b) (m0 : 0 < m) (h0 : 0 < h) (h1 : h ≤ 1) (r0 : 0 < r) (R1 : 1 < R)
    (n0 : b * s < m) (an : m - b * s < a - 1) (K : r * (a - 1) < 1) (sS : s ≤ S) (au : (a - 1) * X ≤ m - b * S)
    (row : 0 ≤ (P + r * b * M - (R + r * (b * s)) * X) - b * (M + r * b * Y - (R + r * (b * s)) * S) + m * (X + r * b * S - (R + r * (b * s))))
    (two : 0 ≤ b * (M + r * b * Y - (R + r * (b * s)) * S) - h * (P + r * b * M - (R + r * (b * s)) * X)) :
    X < 1 ∧ 0 < P + r * b * M - (R + r * (b * s)) * X ∧ 0 < M + r * b * Y - (R + r * (b * s)) * S := by
  have b1 : 0 < a - 1 := (sub_pos.2 n0).trans an
  have D : b * s ≤ b * S := mul_le_mul_of_nonneg_left sS b0.le
  have X1 : X < 1 := by
    refine lt_of_mul_lt_mul_left (a := a - 1) ?_ b1.le
    linarith
  have g : X + r * b * S - (R + r * (b * s)) < 0 := by
    have h2 : r * (b * S - b * s) ≤ r * ((a - 1) * (1 - X)) := mul_le_mul_of_nonneg_left (by linarith) r0.le
    have h3 : r * (a - 1) * (1 - X) < 1 * (1 - X) := mul_lt_mul_of_pos_right K (sub_pos.2 X1)
    linarith
  have p : 0 < P + r * b * M - (R + r * (b * s)) * X := by
    refine pos_of_mul_pos_right (a := 1 - h) ?_ (sub_nonneg.2 h1)
    have := mul_neg_of_pos_of_neg m0 g
    linarith
  refine ⟨X1, p, pos_of_mul_pos_right (a := b) ?_ b0.le⟩
  have := mul_pos h0 p
  linarith

/-- The three rows at the short edge, with `g·g = 1`: `X = p·g`, `S = e·g`, `M = p·e`, `Y = e·e`, `P = p·p`. -/
theorem shortEdgeRows {p : ℝ} (W : Core x U V a b m i d f J c k s1 R) (er : p * (b * (1 - i)) = d) (s10 : 0 < s1) (n0 : b * s1 < m) (sR : b * s1 ≤ R) (km : J * m < k) (Jc : 1 ≤ J + c)
    (bJ : 1 ≤ b * J + c) (fd : (1 - i) * (1 - c - k) < J * (f - d)) (hL : ¬ IsLocallyRupert (univ.image x)) {X S M Y P : ℝ}
    (hX : ⟪x 5 - x 3, x 6 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫) (hS : ⟪x 4 - x 3, x 6 - x 3⟫ = S * ⟪x 6 - x 3, x 6 - x 3⟫)
    (hM : ⟪x 5 - x 3, x 4 - x 3⟫ = M * ⟪x 6 - x 3, x 6 - x 3⟫) (hY : ⟪x 4 - x 3, x 4 - x 3⟫ = Y * ⟪x 6 - x 3, x 6 - x 3⟫)
    (hP : ⟪x 5 - x 3, x 5 - x 3⟫ = P * ⟪x 6 - x 3, x 6 - x 3⟫) :
    0 ≤ (P + p * b * M - (R + p * (b * s1)) * X) - b * (M + p * b * Y - (R + p * (b * s1)) * S) + m * (X + p * b * S - (R + p * (b * s1))) ∧
      0 ≤ b * (M + p * b * Y - (R + p * (b * s1)) * S) - b * s1 / R * (P + p * b * M - (R + p * (b * s1)) * X) ∧
      b * s1 / R * P ≤ b * M := by
  obtain ⟨r, rfl⟩ : ∃ r, r = p := ⟨_, rfl⟩
  have Wr := W.toRing
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := Wr.pos
  obtain ⟨R1, an, H', s0', G, N, Vl⟩ := W.values
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have J0 : 0 < J := i0.trans W.iJ
  have i1 : i < 1 := W.iJ.trans J1
  have j0 : 0 < 1 - i := sub_pos.2 i1
  have bb : b ≠ 0 := b0.ne'
  have R0 : 0 < R := one_pos.trans R1
  have La : 0 < (1 - J) * f - (1 - i) * k := W.es ▸ mul_pos s10 (add_pos (mul_pos c0 j0) (mul_pos d0 (sub_pos.2 J1)))
  have eR : (1 - J) * R - k = c * s1 := by
    have h : (1 - i) * ((1 - J) * R - k - c * s1) = 0 := by linear_combination (1 - J) * W.hR - W.es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left j0.ne')
  -- the ring row
  have row : 0 ≤ ⟪x 1 - x 5, x 3 - x 2⟫ := by
    have U0z : ⟪U 0, x 1 - x 5⟫ = 0 := on Wr.a0 1 5
    have U1z : ⟪U 1, x 1 - x 5⟫ = 0 := on Wr.a1 1 5
    have U2n : ⟪U 2, x 1 - x 5⟫ < 0 := off Wr.a2 1 5
    have U3n : ⟪U 3, x 1 - x 5⟫ < 0 := off Wr.a3 1 5
    have U4n : ⟪U 4, x 1 - x 5⟫ < 0 := off Wr.a4 1 5
    refine (ring_rows Wr La km Jc bJ fd hL (fun n => ?_) fun n => (apices_v Wr fd n).le).1
    fin_cases n
    exacts [U0z.le, U1z.le, U2n.le, U3n.le, U4n.le]
  obtain ⟨p, hp⟩ : ∃ z, z = x 5 - x 3 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ z, z = x 4 - x 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ z, z = x 6 - x 3 := ⟨_, rfl⟩
  rw [← hp, ← hg] at hX
  rw [← he, ← hg] at hS
  rw [← hp, ← he, ← hg] at hM
  rw [← he, ← hg] at hY
  rw [← hp, ← hg] at hP
  have vw : ∀ vp ve vg : ℝ, view x vp ve vg = vp • p + ve • e + vg • g := fun _ _ _ => by rw [view, hp, he, hg]
  have eB : x 1 - x 3 = i • p - d • e + f • g := by rw [hp, he, hg]; exact W.hB
  have eC : x 2 - x 3 = a⁻¹ • (p - b • e + m • g) := by
    rw [eq_inv_smul_iff₀ a0.ne', hp, he, hg]
    conv_rhs => rw [W.hm]
    module
  have g0 : g ≠ 0 := fun h => Δ (by rw [← hg, h]; simp [det3])
  have G0 : 0 < ⟪g, g⟫ := real_inner_self_pos.2 g0
  have scale : ∀ t : ℝ, 0 ≤ ⟪g, g⟫ * t → 0 ≤ t := fun t h => nonneg_of_mul_nonneg_right h G0
  -- the row at the apices
  have r0 : 0 < r := pos_of_mul_pos_left (er.symm ▸ d0) (mul_pos b0 j0).le
  have ef : f = (1 - i) * R + d * s1 := by linear_combination -W.hR
  have r2 : 0 ≤ (P + r * b * M - (R + r * (b * s1)) * X) - b * (M + r * b * Y - (R + r * (b * s1)) * S) + m * (X + r * b * S - (R + r * (b * s1))) := by
    have e1 : x 1 - x 5 = (x 1 - x 3) - p := by rw [hp, sub_sub_sub_cancel_right]
    have e2 : x 3 - x 2 = -(x 2 - x 3) := by abel
    rw [e1, e2, eB, eC] at row
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm p e, real_inner_comm p g, real_inner_comm e g, hX, hS, hP, hM, hY] at row
    have hrow : 0 ≤ a⁻¹ * (⟪g, g⟫ * ((1 - i) * ((P + r * b * M - (R + r * (b * s1)) * X) - b * (M + r * b * Y - (R + r * (b * s1)) * S) +
        m * (X + r * b * S - (R + r * (b * s1)))))) := by
      refine row.trans_eq ?_
      rw [ef, ← er]; field_simp; ring
    have h := scale _ (nonneg_of_mul_nonneg_right hrow (inv_pos.2 a0))
    exact nonneg_of_mul_nonneg_right h j0
  -- the rows next to `e - (h / b) p`
  obtain ⟨h, hh⟩ : ∃ z, z = b * s1 / R := ⟨_, rfl⟩
  have h0 : 0 < h := hh ▸ div_pos (mul_pos b0 s10) R0
  have h1 : h ≤ 1 := hh ▸ (div_le_one R0).2 sR
  have hR' : h * R = b * s1 := by rw [hh, div_mul_cancel₀ _ R0.ne']
  have G1 := Vl.G1
  have hGR : G * R < 1 := by
    have eR2 : R * (c * (1 - i) + d * (1 - J)) = c * f + d * k := by linear_combination c * W.hR + d * eR
    obtain ⟨t, t0, hv⟩ := Vl.u1
    have z1 : ⟪U 1, x 1 - x 5⟫ = 0 := on W.a1 1 5
    have z0 : ⟪U 1, x 0 - x 5⟫ < 0 := off W.a1 0 5
    have e : (c * (1 - i) + d * (1 - J)) • view x (-1) 0 R = d • (x 0 - x 5) + c • (x 1 - x 5) := by
      have e0 : x 0 - x 5 = (x 0 - x 3) - p := by rw [hp, sub_sub_sub_cancel_right]
      have e1 : x 1 - x 5 = (x 1 - x 3) - p := by rw [hp, sub_sub_sub_cancel_right]
      rw [e0, e1, eB, show x 0 - x 3 = J • p + c • e + k • g by rw [hp, he, hg]; exact W.hA, vw]
      match_scalars
      · ring
      · ring
      · linear_combination eR2
    have h := congrArg (fun z => ⟪U 1, z⟫) e
    simp only [real_inner_smul_right, inner_add_right, z1, mul_zero, add_zero, hv] at h
    have D0 : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 j0) (mul_pos d0 (sub_pos.2 J1))
    have h2 := h ▸ mul_neg_of_pos_of_neg d0 z0
    have h3 := neg_of_mul_neg_right h2 D0.le
    have h4 := neg_of_mul_neg_right h3 t0.le
    linarith
  have bu : m * G + 1 - a - h < 0 := by
    have hn := mul_lt_mul_of_pos_left G1 (sub_pos.2 n0)
    have h2 := mul_le_mul_of_nonneg_left hGR.le h0.le
    have h3 : b * s1 * G = h * (G * R) := by rw [← hR']; ring
    linarith
  have v6 : N * (1 - h) + m - a ≤ 0 := by
    have N1 := Vl.N1
    have T : h * (R - 1) < a - 1 - (m - b * s1) := by
      have h2 : c * h < b * (1 - J) := by
        have h3 : c * h * R < b * (1 - J) * R := by
          have e : b * (1 - J) * R - c * h * R = b * k := by linear_combination b * eR - c * hR'
          have := mul_pos b0 k0
          linarith
        exact lt_of_mul_lt_mul_right h3 R0.le
      have h3 := mul_le_mul_of_nonneg_right h2.le (sub_pos.2 R1).le
      have h4 : c * (h * (R - 1)) < c * (a - 1 - (m - b * s1)) := by linarith [W.last]
      exact lt_of_mul_lt_mul_left h4 c0.le
    have h2 := mul_le_mul_of_nonneg_left N1.le (sub_nonneg.2 h1)
    linarith
  have two : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), 0 ≤ ⟪view x (-(h - ξ)) b (-ξ), x 5 - x 1⟫ ∧ 0 ≤ ⟪view x (-(h - ξ)) b (-ξ), x 5 - x 3⟫ := by
    have A1 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), 0 < h - ξ := small (by fun_prop) (by simpa using h0)
    have A2 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), 0 < -(-(h - ξ) + (m * G + 1 - a) + G * -ξ) := by
      refine small (by fun_prop) ?_
      norm_num; linarith
    filter_upwards [A1, A2, self_mem_nhdsWithin] with ξ a1 a2 (ξ0 : 0 < ξ)
    have vg : (h - ξ) * R + ξ * (R - 1) - b * s1 = -ξ := by rw [← hR']; ring
    have E1 : (m * G + 1 - a) / b * b = m * G + 1 - a := div_mul_cancel₀ _ bb
    have E6 : (N + m - a) / b * b = N + m - a := div_mul_cancel₀ _ bb
    have key := ShortEdge.rows_side W n0 Vl R1 hL (ε := h - ξ) (δ := ξ * (R - 1)) a1 (mul_pos ξ0 (sub_pos.2 R1)) (by rw [vg, E1]; linarith) (by linarith)
      (by
        rw [vg, E6]
        have := mul_pos ξ0 (sub_pos.2 Vl.N1)
        linarith)
      (by linarith)
      (by
        have h2 : d / b < i := (div_lt_iff₀ b0).2 di
        have h3 := mul_le_mul_of_nonneg_left (show h - ξ ≤ 1 by linarith) (div_pos d0 b0).le
        linarith)
    rwa [vg] at key
  have cont : Continuous fun ξ => view x (-(h - ξ)) b (-ξ) := continuous_view (by fun_prop) (by fun_prop) (by fun_prop)
  have l1 := limit cont (two.mono fun _ h => h.1)
  have l2 := limit cont (two.mono fun _ h => h.2)
  rw [sub_zero, neg_zero] at l1 l2
  have r3 : 0 ≤ b * (M + r * b * Y - (R + r * (b * s1)) * S) - h * (P + r * b * M - (R + r * (b * s1)) * X) := by
    have e1 : x 5 - x 1 = p - (x 1 - x 3) := by rw [hp, sub_sub_sub_cancel_right]
    rw [vw, e1, eB] at l1
    simp only [inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm p e, hX, hS, hP, hM, hY, zero_smul, add_zero] at l1
    have h2 : 0 ≤ ⟪g, g⟫ * ((1 - i) * (b * (M + r * b * Y - (R + r * (b * s1)) * S) - h * (P + r * b * M - (R + r * (b * s1)) * X))) := by
      refine l1.trans_eq ?_
      rw [ef, ← er]; ring
    exact nonneg_of_mul_nonneg_right (scale _ h2) j0
  have r4 : h * P ≤ b * M := by
    rw [vw, ← hp] at l2
    simp only [inner_add_left, real_inner_smul_left, real_inner_comm p e, hP, hM, zero_smul, add_zero] at l2
    have h2 : 0 ≤ ⟪g, g⟫ * (b * M - h * P) := by
      refine l2.trans_eq ?_
      ring
    exact sub_nonneg.1 (scale _ h2)
  exact ⟨r2, hh ▸ r3, hh ▸ r4⟩

/-- **The lengths and angles at a solid which is not locally Rupert.** No inequality `1 ≤ b` is used. -/
theorem lengths (W : Core x U V a b m i d f J c k s1 R) (s10 : 0 < s1) (n0 : b * s1 < m) (sR : b * s1 ≤ R) (km : J * m < k) (Jc : 1 ≤ J + c) (bJ : 1 ≤ b * J + c)
    (fd : (1 - i) * (1 - c - k) < J * (f - d)) (hA : J * H + c * s0 + k = 1) (hH : i * H - d * s0 + f = 1) (hL : ¬ IsLocallyRupert (univ.image x)) {X S M Y P : ℝ}
    (hX : ⟪x 5 - x 3, x 6 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫) (hS : ⟪x 4 - x 3, x 6 - x 3⟫ = S * ⟪x 6 - x 3, x 6 - x 3⟫)
    (hM : ⟪x 5 - x 3, x 4 - x 3⟫ = M * ⟪x 6 - x 3, x 6 - x 3⟫) (hY : ⟪x 4 - x 3, x 4 - x 3⟫ = Y * ⟪x 6 - x 3, x 6 - x 3⟫)
    (hP : ⟪x 5 - x 3, x 5 - x 3⟫ = P * ⟪x 6 - x 3, x 6 - x 3⟫) :
    0 < X ∧ X < 1 ∧ (a - 1) * X ≤ m - b * S ∧ m - b * s1 < a - 1 ∧ s1 ≤ S ∧ S ≤ s0 ∧ Y ≤ M ∧ M ≤ S * X ∧ b * s1 / R * P ≤ b * M ∧ f < X * (1 - i + d) := by
  have Wr := W.toRing
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := Wr.pos
  obtain ⟨R1, an, H', s0', G, N, Vl⟩ := W.values
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have J0 : 0 < J := i0.trans W.iJ
  have i1 : i < 1 := W.iJ.trans J1
  have j0 : 0 < 1 - i := sub_pos.2 i1
  have bb : b ≠ 0 := b0.ne'
  have R0 : 0 < R := one_pos.trans R1
  have La : 0 < (1 - J) * f - (1 - i) * k := W.es ▸ mul_pos s10 (add_pos (mul_pos c0 j0) (mul_pos d0 (sub_pos.2 J1)))
  have eR : (1 - J) * R - k = c * s1 := by
    have h : (1 - i) * ((1 - J) * R - k - c * s1) = 0 := by linear_combination (1 - J) * W.hR - W.es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left j0.ne')
  have v1 : 1 - f - i * (a - m) < (i * b - d) * s1 := by
    have e : (i * b - d) * s1 - (1 - f - i * (a - m)) = (1 - i) * (R - 1) + i * (a - 1 - (m - b * s1)) := by linear_combination -W.hR
    have h := add_pos (mul_pos j0 (sub_pos.2 R1)) (mul_pos i0 (sub_pos.2 an))
    linarith
  have Lb : ApexEdgeHeights.Numbers a b m i d f J c k H s0 s1 := ⟨hA, hH, W.es, s10, n0, v1, sub_pos.2 W.K⟩
  -- the rows at the short edge
  obtain ⟨r, hr⟩ : ∃ z, z = d / (b * (1 - i)) := ⟨_, rfl⟩
  have er : r * (b * (1 - i)) = d := by rw [hr, div_mul_cancel₀ _ (mul_pos b0 j0).ne']
  have r0 : 0 < r := hr ▸ div_pos d0 (mul_pos b0 j0)
  obtain ⟨r2, r3, r4⟩ := shortEdgeRows W er s10 n0 sR km Jc bJ fd hL hX hS hM hY hP
  obtain ⟨h, hh⟩ : ∃ z, z = b * s1 / R := ⟨_, rfl⟩
  rw [← hh] at r3 r4
  have h0 : 0 < h := hh ▸ div_pos (mul_pos b0 s10) R0
  have h1 : h ≤ 1 := hh ▸ (div_le_one R0).2 sR
  obtain ⟨p, hp⟩ : ∃ z, z = x 5 - x 3 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ z, z = x 4 - x 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ z, z = x 6 - x 3 := ⟨_, rfl⟩
  rw [← hp, ← hg] at hX
  rw [← he, ← hg] at hS
  rw [← hp, ← he, ← hg] at hM
  rw [← he, ← hg] at hY
  rw [← hp, ← hg] at hP
  have vw : ∀ vp ve vg : ℝ, view x vp ve vg = vp • p + ve • e + vg • g := fun _ _ _ => by rw [view, hp, he, hg]
  have eB : x 1 - x 3 = i • p - d • e + f • g := by rw [hp, he, hg]; exact W.hB
  have eC : x 2 - x 3 = a⁻¹ • (p - b • e + m • g) := by
    rw [eq_inv_smul_iff₀ a0.ne', hp, he, hg]
    conv_rhs => rw [W.hm]
    module
  have g0 : g ≠ 0 := fun h => Δ (by rw [← hg, h]; simp [det3])
  have G0 : 0 < ⟪g, g⟫ := real_inner_self_pos.2 g0
  have scale : ∀ t : ℝ, 0 ≤ ⟪g, g⟫ * t → 0 ≤ t := fun t h => nonneg_of_mul_nonneg_right h G0
  -- the heights along `36`
  obtain ⟨Z, hZ⟩ : ∃ z, ⟪x 2 - x 3, x 6 - x 3⟫ = z * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ (hg ▸ G0.ne')).symm⟩
  obtain ⟨-, au, -, -, sS, Ss, ang⟩ := ApexEdgeHeights.heights Wr Lb hL (X := X) (Z := Z) (S := S) (by rw [← hp, ← hg]; exact hX) hZ (by rw [← he, ← hg]; exact hS)
  have ang' : M ≤ S * X := by
    rw [← he, ← hp, ← hg, real_inner_comm p e, hM, hX] at ang
    exact le_of_mul_le_mul_right (by linarith) G0
  have pp0 : 0 < P := by
    have p0 : p ≠ 0 := fun h => Δ (by rw [← hp, h]; simp [det3])
    have h := real_inner_self_pos.2 p0
    rw [hP] at h
    exact pos_of_mul_pos_left h G0.le
  have ef : f = (1 - i) * R + d * s1 := by linear_combination -W.hR
  have Kr : r * (a - 1) < 1 := by
    refine lt_of_mul_lt_mul_right (a := b * (1 - i)) ?_ (mul_pos b0 j0).le
    have e : r * (a - 1) * (b * (1 - i)) = d * (a - 1) := by rw [← er]; ring
    rw [e, one_mul]; exact W.K
  obtain ⟨X1, pB, eB0⟩ := rows_algebra b0 m0 h0 h1 r0 R1 n0 an Kr sS au r2 r3
  have M0 : 0 < M := by
    have := mul_pos h0 pp0
    exact pos_of_mul_pos_right (this.trans_le r4) b0.le
  have X0 : 0 < X := pos_of_mul_pos_right (M0.trans_le ang') (s10.le.trans sS)
  have MS : M < S := by
    have := mul_lt_mul_of_pos_left X1 (s10.trans_le sS)
    linarith
  -- `B·e < p·e`
  have Be : i * M - d * Y + f * S < M := by
    have h := mul_pos j0 eB0
    have e : (1 - i) * (M + r * b * Y - (R + r * (b * s1)) * S) = M - (i * M - d * Y + f * S) := by rw [ef, ← er]; ring
    linarith
  -- the view along `34`
  have YM : Y ≤ M := by
    by_contra! hE
    have S0 : 0 < S := s10.trans_le sS
    have Ce : M - b * Y + m * S < a * M := by
      by_contra! hC
      have key : b * (i * M - d * Y + f * S) = (b * i - d) * M + d * (M - b * Y + m * S) + (b * f - d * m) * S := by ring
      have h1 := mul_le_mul_of_nonneg_left hC d0.le
      have h2 := mul_lt_mul_of_pos_left MS L0
      have h3 : 0 < b * f - d * m - (b * (1 - i) - d * (a - 1)) := by
        have e : b * f - d * m - (b * (1 - i) - d * (a - 1)) = b * (1 - i) * (R - 1) + d * (a - 1 - (m - b * s1)) := by rw [ef]; ring
        rw [e]
        exact add_pos (mul_pos (mul_pos b0 j0) (sub_pos.2 R1)) (mul_pos d0 (sub_pos.2 an))
      have h4 := mul_pos h3 M0
      have h5 := mul_lt_mul_of_pos_left Be b0
      linarith
    have hBe : ⟪x 1 - x 3, e⟫ = (i * M - d * Y + f * S) * ⟪g, g⟫ := by
      rw [eB]
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_comm e g, hS, hM, hY]; ring
    have hCe : ⟪x 2 - x 3, e⟫ = a⁻¹ * (M - b * Y + m * S) * ⟪g, g⟫ := by
      rw [eC]
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_comm e g, hS, hM, hY]; ring
    have hPe : ⟪x 5 - x 3, e⟫ = M * ⟪g, g⟫ := by rw [← hp]; exact hM
    have hQe : ⟪x 6 - x 3, e⟫ = S * ⟪g, g⟫ := by rw [← hg, real_inner_comm]; exact hS
    have hEe : ⟪x 4 - x 3, e⟫ = Y * ⟪g, g⟫ := by rw [← he]; exact hY
    have e3 : x 4 - x 3 = view x 0 1 0 := by rw [vw, he]; module
    have ev : e = view x 0 1 0 := he.trans e3
    have pos : ∀ {n : ℝ³} {q : ℝ → ℝ → ℝ → ℝ}, (∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪n, view x vp ve vg⟫ = t * q vp ve vg) → 0 < q 0 1 0 → 0 < ⟪n, e⟫ :=
      fun hn h => ev ▸ view_pos hn h
    have neg : ∀ {n : ℝ³} {q : ℝ → ℝ → ℝ → ℝ}, (∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪n, view x vp ve vg⟫ = t * q vp ve vg) → q 0 1 0 < 0 → ⟪n, e⟫ < 0 :=
      fun hn h => ev ▸ view_neg hn h
    have mb : 0 < m / b := div_pos m0 b0
    have bi : 0 < 1 / b := one_div_pos.2 b0
    refine ShortEdge.not_tilted Wr hL he ?_ ?_ ?_ ?_ (pos Vl.u0 (by linarith)) (neg Vl.u2 (by linarith)) (pos Vl.u4 (by norm_num))
      (pos Vl.v0 (by linarith [Vl.ss])) (neg Vl.v2 (by linarith)) (pos Vl.v4 (by norm_num))
    · rw [hBe, hPe]; exact mul_lt_mul_of_pos_right Be G0
    · rw [hCe, hPe]
      refine mul_lt_mul_of_pos_right ?_ G0
      rw [inv_mul_lt_iff₀ a0]; exact Ce
    · rw [hPe, hQe]; exact mul_lt_mul_of_pos_right MS G0
    · rw [hPe, hEe]; exact mul_lt_mul_of_pos_right hE G0
  refine ⟨X0, X1, au, an, sS, Ss, YM, ang', hh ▸ r4, ?_⟩
  -- `f < X (1 - i + d)`
  have S0 : 0 < S := s10.trans_le sS
  have h2 : (R + r * (b * s1)) * S < (1 + r * b) * (S * X) := by
    have h3 := mul_le_mul_of_nonneg_left YM (mul_pos r0 b0).le
    have h4 := mul_le_mul_of_nonneg_left ang' (show 0 ≤ 1 + r * b by linarith [mul_pos r0 b0])
    linarith
  have h3 : R + r * (b * s1) < (1 + r * b) * X := lt_of_mul_lt_mul_right (by linarith) S0.le
  have h4 := mul_lt_mul_of_pos_left h3 j0
  have e1 : (1 - i) * (R + r * (b * s1)) = f := by rw [ef, ← er]; ring
  have e2 : (1 - i) * ((1 + r * b) * X) = X * (1 - i + d) := by rw [← er]; ring
  rwa [e1, e2] at h4

/-- `Core` from the letters, and the last inequality of `Core` without `R`. -/
theorem core (Wr : Ring x U V a b m i d f J c k) (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (hR : (1 - i) * R = f - d * s1)
    (K : d * (a - 1) < b * (1 - i)) (last : b * (J + c + k - 1) < c * (a - 1 + b - m)) : Core x U V a b m i d f J c k s1 R := by
  have eR : (1 - J) * R - k = c * s1 := by
    have h : (1 - i) * ((1 - J) * R - k - c * s1) = 0 := by linear_combination (1 - J) * hR - es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sub_pos.2 (Wr.iJ.trans Wr.J1)).ne')
  refine { toRing := Wr, es := es, K := K, hR := hR, last := ?_ }
  have e : c * (a - 1 - (m - b * s1)) - b * (1 - J) * (R - 1) = c * (a - 1 + b - m) - b * (J + c + k - 1) := by linear_combination (-b) * eR
  linarith

/-- The first theorem for one solid. -/
theorem belowEdge (W : Core x U V a b m i d f J c k s1 R) (s10 : 0 < s1) (n0 : b * s1 < m) (sR : b * s1 ≤ R) (km : J * m < k) (Jc : 1 ≤ J + c) (bJ : 1 ≤ b * J + c)
    (fd : (1 - i) * (1 - c - k) < J * (f - d)) (test : (m - b * s1) * (1 - i + d) ≤ (a - 1) * f) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  have Wr := W.toRing
  obtain ⟨-, b0, -, -, i0, -, -, Δ⟩ := Wr.pos
  have d0 := W.d0
  have c0 := W.c0
  have J0 : 0 < J := i0.trans W.iJ
  have i1 : i < 1 := W.iJ.trans W.J1
  have G0 : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := real_inner_self_pos.2 fun h => Δ (by rw [h]; simp [det3])
  have D0 : 0 < J * d + c * i := add_pos (mul_pos J0 d0) (mul_pos c0 i0)
  -- the face `016`
  obtain ⟨H, hH⟩ : ∃ z, z = (d * (1 - k) + c * (1 - f)) / (J * d + c * i) := ⟨_, rfl⟩
  obtain ⟨s0, hs⟩ : ∃ z, z = (i * (1 - k) - J * (1 - f)) / (J * d + c * i) := ⟨_, rfl⟩
  have e1 : J * H + c * s0 + k = 1 := by rw [hH, hs]; field_simp; ring
  have e2 : i * H - d * s0 + f = 1 := by rw [hH, hs]; field_simp; ring
  have q : ∀ v : ℝ, ∃ z : ℝ, v = z * ⟪x 6 - x 3, x 6 - x 3⟫ := fun v => ⟨_, (div_mul_cancel₀ v G0.ne').symm⟩
  obtain ⟨X, hX⟩ := q ⟪x 5 - x 3, x 6 - x 3⟫
  obtain ⟨S, hS⟩ := q ⟪x 4 - x 3, x 6 - x 3⟫
  obtain ⟨M, hM⟩ := q ⟪x 5 - x 3, x 4 - x 3⟫
  obtain ⟨Y, hY⟩ := q ⟪x 4 - x 3, x 4 - x 3⟫
  obtain ⟨P, hP⟩ := q ⟪x 5 - x 3, x 5 - x 3⟫
  obtain ⟨X0, -, au, an, sS, -, -, -, -, low⟩ := lengths W s10 n0 sR km Jc bJ fd e1 e2 hL hX hS hM hY hP
  have h1 : (a - 1) * X ≤ m - b * s1 := au.trans (by linarith [mul_le_mul_of_nonneg_left sS b0.le])
  have j : 0 < 1 - i + d := by linarith
  have h2 := mul_le_mul_of_nonneg_right h1 j.le
  have h3 := mul_lt_mul_of_pos_left low ((sub_pos.2 n0).trans an)
  linarith

/-- The algebra of the view. `t = b s`. -/
theorem view_algebra {X S M P a b m s s0 R l f q : ℝ} (b0 : 0 < b) (s00 : 0 < s) (R0 : 0 < R) (l0 : 0 ≤ l) (X0 : 0 < X) (q0 : 0 < q) (a1 : 0 < a - 1)
    (au : (a - 1) * X ≤ m - b * S) (Ss : S ≤ s0) (MS : M ≤ S * X) (r4 : b * s / R * P ≤ b * M) (low : f < X * q) (w : 0 ≤ l * P + b * M - m * X)
    (test : s0 * (b * s + R * l) < m * s ∨ m * R * l * q ≤ (a - 1) * f * (b * s + R * l)) : False := by
  have T0 : 0 < b * s + R * l := add_pos_of_pos_of_nonneg (mul_pos b0 s00) (mul_nonneg R0.le l0)
  have h1 : s * P ≤ R * M := by
    have h := mul_le_mul_of_nonneg_left r4 R0.le
    have e : R * (b * s / R * P) = b * (s * P) := by field_simp
    exact le_of_mul_le_mul_left (by linarith) b0
  have h2 : m * s ≤ S * (b * s + R * l) := by
    have h3 := mul_nonneg s00.le w
    have h4 := mul_le_mul_of_nonneg_left h1 l0
    have h5 := mul_le_mul_of_nonneg_left MS T0.le
    refine le_of_mul_le_mul_right ?_ X0
    linarith
  rcases test with t | t
  · have := mul_le_mul_of_nonneg_right Ss T0.le
    linarith
  · have h3 := mul_lt_mul_of_pos_left low (mul_pos a1 T0)
    have h4 := mul_le_mul_of_nonneg_left au (mul_nonneg q0.le T0.le)
    have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg q0.le b0.le)
    linarith

/-- The second theorem for one solid. -/
theorem twoViews (W : Core x U V a b m i d f J c k s1 R) {l : ℝ} (s10 : 0 < s1) (sR : b * s1 ≤ R) (km : J * m < k) (Jc : 1 ≤ J + c) (bJ : 1 ≤ b * J + c)
    (fd : (1 - i) * (1 - c - k) < J * (f - d)) (hA : J * H + c * s0 + k = 1) (hH : i * H - d * s0 + f = 1) (ck : 1 < c + k) (l0 : 0 ≤ l)
    (hl : (b - m) * J ≤ l * (c + k - 1)) (lR : R * l < m - b * s1)
    (test : s0 * (b * s1 + R * l) < m * s1 ∨ m * R * l * (1 - i + d) ≤ (a - 1) * f * (b * s1 + R * l)) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  have Wr := W.toRing
  obtain ⟨-, b0, m0, k0, i0, -, -, Δ⟩ := Wr.pos
  obtain ⟨R1, -, H', s0', G, N, Vl⟩ := W.values
  have J0 : 0 < J := i0.trans W.iJ
  have i1 : i < 1 := W.iJ.trans W.J1
  have R0 : 0 < R := one_pos.trans R1
  have n0 : b * s1 < m := by linarith [mul_nonneg R0.le l0]
  have G0 : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := real_inner_self_pos.2 fun h => Δ (by rw [h]; simp [det3])
  have q : ∀ v : ℝ, ∃ z : ℝ, v = z * ⟪x 6 - x 3, x 6 - x 3⟫ := fun v => ⟨_, (div_mul_cancel₀ v G0.ne').symm⟩
  obtain ⟨X, hX⟩ := q ⟪x 5 - x 3, x 6 - x 3⟫
  obtain ⟨S, hS⟩ := q ⟪x 4 - x 3, x 6 - x 3⟫
  obtain ⟨M, hM⟩ := q ⟪x 5 - x 3, x 4 - x 3⟫
  obtain ⟨Y, hY⟩ := q ⟪x 4 - x 3, x 4 - x 3⟫
  obtain ⟨P, hP⟩ := q ⟪x 5 - x 3, x 5 - x 3⟫
  obtain ⟨X0, -, au, an, -, Ss, -, MS, r4, low⟩ := lengths W s10 n0 sR km Jc bJ fd hA hH hL hX hS hM hY hP
  -- the view `l p + b e - m g`
  have eI : 1 + (1 - c - k) / J * (l / b) ≤ m / b := by
    have e : m / b - (1 + (1 - c - k) / J * (l / b)) = (l * (c + k - 1) - (b - m) * J) / (J * b) := by field_simp; ring
    exact sub_nonneg.1 (e ▸ div_nonneg (sub_nonneg.2 hl) (mul_pos J0 b0).le)
  have I0 : (1 - c - k) / J < 0 := div_neg_of_neg_of_pos (by linarith) J0
  have F0 : (1 - J - c) / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) k0.le
  have row := (ScalarTests.rowsAEDP Wr hL Vl.toValuesAnyG (l := l / b) I0 (div_nonneg l0 b0.le) eI
    (by
      rw [lt_div_iff₀ b0]
      have e : (R * (l / b) + s1) * b = R * l + b * s1 := by field_simp
      linarith)
    (by
      have h := mul_nonpos_of_nonpos_of_nonneg F0 (div_pos m0 b0).le
      linarith [div_nonneg l0 b0.le])).1
  have w : 0 ≤ l * P + b * M - m * X := by
    rw [SweepThroughAFace.view] at row
    simp only [inner_add_left, real_inner_smul_left, real_inner_comm (x 5 - x 3) (x 4 - x 3), real_inner_comm (x 5 - x 3) (x 6 - x 3), hX, hM, hP] at row
    have h : 0 ≤ ⟪x 6 - x 3, x 6 - x 3⟫ * (l * P + b * M - m * X) := by
      have h2 := mul_nonneg b0.le row
      refine h2.trans_eq ?_
      field_simp; ring
    exact nonneg_of_mul_nonneg_right h G0
  have j : 0 < 1 - i + d := by linarith [W.d0]
  exact view_algebra b0 s10 R0 l0 X0 j ((sub_pos.2 n0).trans an) au Ss MS r4 low w test

end ShortHeights

open ShortHeights in
theorem bipyramidWithAHeightTestAtAShortEdgeIsLocallyRupert : BipyramidWithAHeightTestAtAShortEdgeIsLocallyRupert := by
  intro x U V a b m i d f J c k s1 R a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 es hR s10 n0 sR km Jc bJ K last fd test A
  have Wr : StoppedWall.Ring x U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact belowEdge (core (Wr.map A) es hR K last) s10 n0 sR km Jc bJ fd test

open ShortHeights in
theorem bipyramidWithTwoHeightTestsAndAViewAtAShortEdgeIsLocallyRupert : BipyramidWithTwoHeightTestsAndAViewAtAShortEdgeIsLocallyRupert := by
  intro x U V a b m i d f J c k H s0 s1 R l a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 e1 e2 es hR s10 sR km Jc bJ K last fd ck l0 hl lR test A
  have Wr : StoppedWall.Ring x U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact twoViews (core (Wr.map A) es hR K last) s10 sR km Jc bJ fd e1 e2 ck l0 hl lR test

end MinimalityExtra
