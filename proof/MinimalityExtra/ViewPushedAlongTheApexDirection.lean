module

public import MinimalityExtra
public import MinimalityExtra.TwoQuadrilateralsAtALabel
public import MinimalityExtra.BipyramidSweepRows

/-!
# A view pushed along the apex direction: the proof

Proof of `BipyramidWithAViewPushedAlongTheApexDirectionIsLocallyRupert` and of its strict form.

- `rows_n`: the outline `1 5 3 6` near `n = e - s1 g`.
- `rows_w`: the outline `0 5 2 6` near `w = p + s g`.
- `rows_contradict`: the four comparisons of heights contradict each other.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace PushedApexView

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring outline_of ringFaces)
open SweepThroughAFace (view inner_view small limit injective quad_front continuous_view view_pos view_neg ne_zero_of_pos rise)
open SweepThroughAFace (ValuesAnyG)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 R F I G N s : ℝ}

/-- The outline `1 5 3 6` near `b (e - s1 g)`: there `5` and `6` are at least as high as `3`. -/
private theorem rows_n (W : Ring x U V a b m i d f J c k) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (R1 : 1 < R) (hR : (1 - i) * R = f - d * s1) (s10 : 0 < s1) (mb : b * s1 < m) (nG : (m - b * s1) * G < a - 1) (vs : N + m - a < b * s1)
    (hL : ¬ IsLocallyRupert (univ.image x)) :
    0 ≤ ⟪view x 0 b (-(b * s1)), x 5 - x 3⟫ ∧ 0 ≤ ⟪view x 0 b (-(b * s1)), x 6 - x 3⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have d0 := W.d0
  have bb : b ≠ 0 := b0.ne'
  have i1 : i < 1 := W.iJ.trans W.J1
  have E1 : (m * G + 1 - a) / b * b = m * G + 1 - a := div_mul_cancel₀ _ bb
  have E6 : (N + m - a) / b * b = N + m - a := div_mul_cancel₀ _ bb
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ³, w = fun ε => view x (-ε) b (ε * R + ε * ε - b * s1) := ⟨_, rfl⟩
  have A1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(-ε + (m * G + 1 - a) / b * b + G * (ε * R + ε * ε - b * s1)) := by
    refine small (by fun_prop) ?_
    rw [E1]; linarith
  have A2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < b * s1 - (ε * R + ε * ε) := small (by fun_prop) (by simpa using mul_pos b0 s10)
  have A5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < H * (-ε) + s0 * b + (ε * R + ε * ε - b * s1) := by
    refine small (by fun_prop) ?_
    have := mul_pos b0 (sub_pos.2 Vs.ss)
    norm_num; linarith
  have A6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(N * (-ε) + (N + m - a) / b * b + (ε * R + ε * ε - b * s1)) := by
    refine small (by fun_prop) ?_
    rw [E6]; norm_num; linarith
  have A7 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 - ε := small (by fun_prop) (by norm_num)
  have Ai : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < i - d / b * ε := small (by fun_prop) (by simpa using i0)
  have all : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ⟪w ε, x 5 - x 3⟫ ∧ 0 ≤ ⟪w ε, x 6 - x 3⟫ := by
    filter_upwards [A1, A2, A5, A6, A7, Ai, self_mem_nhdsWithin] with ε h1 h2 h5 h6 h7 hi (ε0 : 0 < ε)
    have e2 := mul_pos ε0 ε0
    have eR := mul_pos ε0 (one_pos.trans R1)
    have p0 : 0 < ⟪U 0, w ε⟫ := by rw [hw]; exact view_pos Vs.u0 (by linarith)
    have p1 : ⟪U 1, w ε⟫ < 0 := by rw [hw]; exact view_neg Vs.u1 (neg_pos.1 h1)
    have p2 : ⟪U 2, w ε⟫ < 0 := by
      rw [hw]; refine view_neg Vs.u2 ?_
      rw [neg_mul, div_mul_cancel₀ _ bb]; linarith
    have p3 : 0 < ⟪U 3, w ε⟫ := by rw [hw]; exact view_pos Vs.u3 (by linarith)
    have p5 : 0 < ⟪V 0, w ε⟫ := by rw [hw]; exact view_pos Vs.v0 h5
    have p6 : ⟪V 1, w ε⟫ < 0 := by rw [hw]; exact view_neg Vs.v1 (neg_pos.1 h6)
    have p7 : ⟪V 2, w ε⟫ < 0 := by
      rw [hw]; refine view_neg Vs.v2 ?_
      rw [div_self bb]; linarith
    have p8 : 0 < ⟪V 3, w ε⟫ := by rw [hw]; exact view_pos Vs.v3 (by linarith)
    have ho : HasOutline x (w ε) ![1, 5, 3, 6] := by
      refine outline_of W (ne_zero_of_pos p0) _ ![0, 3, 8, 5] ![1, 2, 7, 6] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
      · fin_cases j
        exacts [p0, p3, p8, p5]
      · fin_cases j
        exacts [p1, p2, p7, p6]
    obtain ⟨D, hD⟩ : ∃ D, D = i + (1 - i) * R + d / b * (ε * (R - 1) + ε * ε) := ⟨_, rfl⟩
    have D1 : 1 ≤ D := by
      have h1 := mul_le_mul_of_nonneg_left R1.le (sub_nonneg.2 i1.le)
      have h2 := mul_nonneg (div_pos d0 b0).le (add_pos (mul_pos ε0 (sub_pos.2 R1)) e2).le
      linarith
    have D0 : 0 < D := one_pos.trans_le D1
    obtain ⟨u, hu⟩ : ∃ u, u = D⁻¹ := ⟨_, rfl⟩
    have u0 : 0 < u := hu ▸ inv_pos.2 D0
    have u1 : u ≤ 1 := hu ▸ inv_le_one_of_one_le₀ D1
    have uD : u * D = 1 := by rw [hu, inv_mul_cancel₀ D0.ne']
    have l0 : 0 ≤ u * (i - d / b * ε) := mul_nonneg u0.le hi.le
    have l1 : u * (i - d / b * ε) ≤ 1 := by
      have h1 : i - d / b * ε ≤ 1 := by linarith [mul_pos (div_pos d0 b0) ε0]
      exact (mul_le_mul_of_nonneg_left h1 u0.le).trans (by rwa [mul_one])
    have cross : (u * (i - d / b * ε)) • x (![1, 5, 3, 6] 1) + (1 - u * (i - d / b * ε)) • x (![1, 5, 3, 6] 3) -
        (u • x (![1, 5, 3, 6] 0) + (1 - u) • x (![1, 5, 3, 6] 2)) = (u * (d / b)) • w ε := by
      change (u * (i - d / b * ε)) • x 5 + (1 - u * (i - d / b * ε)) • x 6 - (u • x 1 + (1 - u) • x 3) = (u * (d / b)) • w ε
      have e1 : x 1 = x 3 + (x 1 - x 3) := by abel
      have e5 : x 5 = x 3 + (x 5 - x 3) := by abel
      have e6 : x 6 = x 3 + (x 6 - x 3) := by abel
      have key : u * (i + f - d * s1 + d / b * (ε * (R - 1) + ε * ε)) = 1 := by
        have e : i + f - d * s1 = i + (1 - i) * R := by linear_combination -hR
        rw [e, ← hD, uD]
      rw [e1, e5, e6, W.hB, hw]
      simp only [view]
      generalize x 5 - x 3 = p
      generalize x 4 - x 3 = e
      generalize x 6 - x 3 = g
      match_scalars
      all_goals first
        | ring1
        | (field_simp; done)
        | (field_simp at key ⊢; linear_combination -key)
    have h := quad_front (injective W) (by decide) ho hL l0 l1 u0.le u1 (mul_pos u0 (div_pos d0 b0)) cross
    change max ⟪x 1, w ε⟫ ⟪x 3, w ε⟫ ≤ min ⟪x 5, w ε⟫ ⟪x 6, w ε⟫ at h
    obtain ⟨-, h3⟩ := max_le_iff.1 h
    obtain ⟨h35, h36⟩ := le_min_iff.1 h3
    exact ⟨rise h35, rise h36⟩
  have cw : Continuous w := by
    rw [hw]; exact continuous_view (by fun_prop) (by fun_prop) (by fun_prop)
  have e0 : w 0 = view x 0 b (-(b * s1)) := by simp [hw]
  rw [← e0]
  exact ⟨limit cw (all.mono fun _ h => h.1), limit cw (all.mono fun _ h => h.2)⟩

/-- The outline `0 5 2 6` near `w = p + s g`: there `5` and `6` are at least as high as `0`. The eight faces at the four sides of the
outline must be strictly visible or hidden in the views `w + ε z` with small `ε > 0`, where `z` has the coefficients `zp`, `ze`, `zg`. -/
private theorem rows_w (W : Ring x U V a b m i d f J c k) (s0' : 0 < s) (front : b * (J + c + k - 1) < c * (a - 1 + b - m)) {zp ze zg : ℝ}
    (sg : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      let v := view x (1 + ε * zp) (ε * ze) (s + ε * zg)
      0 < ⟪U 0, v⟫ ∧ 0 < ⟪U 1, v⟫ ∧ ⟪U 2, v⟫ < 0 ∧ ⟪U 4, v⟫ < 0 ∧ 0 < ⟪V 0, v⟫ ∧ 0 < ⟪V 1, v⟫ ∧ ⟪V 2, v⟫ < 0 ∧ ⟪V 4, v⟫ < 0)
    (hL : ¬ IsLocallyRupert (univ.image x)) :
    0 ≤ ⟪view x 1 0 s, x 5 - x 0⟫ ∧ 0 ≤ ⟪view x 1 0 s, x 6 - x 0⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have J0 : 0 < J := i0.trans W.iJ
  have aa : a ≠ 0 := a0.ne'
  obtain ⟨X, hX⟩ : ∃ X, X = c * (a - 1 - m) + b * (1 - J - k) := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; linarith
  have acb : 0 < a * c + b := add_pos (mul_pos a0 c0) b0
  -- the determinant and the coefficients of the crossing point
  obtain ⟨Δf, hΔ⟩ : ∃ q : ℝ → ℝ, q = fun ε => (a * c + b) * ((1 + ε * zp) + (s + ε * zg)) - ε * ze * (a * (J + k) - 1 - m) := ⟨_, rfl⟩
  obtain ⟨nu, hnu⟩ : ∃ q : ℝ → ℝ, q = fun ε => b * ((1 + ε * zp) + (s + ε * zg)) - ε * ze * (a - 1 - m) := ⟨_, rfl⟩
  have cΔ : Continuous Δf := by rw [hΔ]; fun_prop
  have cnu : Continuous nu := by rw [hnu]; fun_prop
  have Δ0 : Δf 0 = (a * c + b) * (1 + s) := by simp [hΔ]
  have n0 : nu 0 = b * (1 + s) := by simp [hnu]
  have s1' : 0 < 1 + s := by linarith
  have D : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Δf ε := small cΔ (Δ0 ▸ mul_pos acb s1')
  have N1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < nu ε := small cnu (n0 ▸ mul_pos b0 s1')
  have N2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Δf ε - nu ε := by
    refine small (by fun_prop) ?_
    rw [Δ0, n0]
    have := mul_pos (mul_pos a0 c0) s1'
    linarith
  -- `lam`, times `a Δ`
  obtain ⟨lm, hlm⟩ : ∃ q : ℝ → ℝ, q = fun ε => a * J * nu ε + (Δf ε - nu ε) + a * X * (1 + ε * zp) := ⟨_, rfl⟩
  have clm : Continuous lm := by rw [hlm]; fun_prop
  have L1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < lm ε := by
    refine small clm ?_
    have e : lm 0 = a * (J * (b * (1 + s)) + c * (1 + s) + X) := by
      simp only [hlm, Δ0, n0]; ring
    rw [e]
    exact mul_pos a0 (add_pos (add_pos (mul_pos J0 (mul_pos b0 s1')) (mul_pos c0 s1')) X0)
  have L2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a * Δf ε - lm ε := by
    refine small (by fun_prop) ?_
    have e : a * Δf 0 - lm 0 = a * ((b * k + c * m) * (1 + s) + X * s) := by
      simp only [hlm, Δ0, n0, hX]; ring
    rw [e]
    exact mul_pos a0 (add_pos (mul_pos (add_pos (mul_pos b0 k0) (mul_pos c0 m0)) s1') (mul_pos X0 s0'))
  have all : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ⟪view x (1 + ε * zp) (ε * ze) (s + ε * zg), x 5 - x 0⟫ ∧
      0 ≤ ⟪view x (1 + ε * zp) (ε * ze) (s + ε * zg), x 6 - x 0⟫ := by
    filter_upwards [sg, D, N1, N2, L1, L2] with ε h hD h1 h2 h3 h4
    obtain ⟨p0, p1, p2, p4, p5, p6, p7, p9⟩ := h
    obtain ⟨v, hv⟩ : ∃ v, v = view x (1 + ε * zp) (ε * ze) (s + ε * zg) := ⟨_, rfl⟩
    rw [← hv] at p0 p1 p2 p4 p5 p6 p7 p9 ⊢
    have ho : HasOutline x v ![0, 5, 2, 6] := by
      refine outline_of W (ne_zero_of_pos p0) _ ![0, 1, 6, 5] ![4, 2, 7, 9] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
      · fin_cases j
        exacts [p0, p1, p6, p5]
      · fin_cases j
        exacts [p4, p2, p7, p9]
    obtain ⟨u, hu⟩ : ∃ u, u = nu ε / Δf ε := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = X / Δf ε := ⟨_, rfl⟩
    obtain ⟨l, hl⟩ : ∃ l, l = lm ε / (a * Δf ε) := ⟨_, rfl⟩
    have u0 : 0 ≤ u := hu ▸ (div_pos h1 hD).le
    have u1 : u ≤ 1 := by rw [hu, div_le_one hD]; linarith
    have t0 : 0 < t := ht ▸ div_pos X0 hD
    have l0 : 0 ≤ l := hl ▸ (div_pos h3 (mul_pos a0 hD)).le
    have l1 : l ≤ 1 := by rw [hl, div_le_one (mul_pos a0 hD)]; linarith
    have cross : l • x (![0, 5, 2, 6] 1) + (1 - l) • x (![0, 5, 2, 6] 3) - (u • x (![0, 5, 2, 6] 0) + (1 - u) • x (![0, 5, 2, 6] 2)) = t • v := by
      change l • x 5 + (1 - l) • x 6 - (u • x 0 + (1 - u) • x 2) = t • v
      have e0 : x 0 = x 3 + (x 0 - x 3) := by abel
      have e2 : x 2 = x 3 + a⁻¹ • (a • (x 2 - x 3)) := by rw [inv_smul_smul₀ aa]; abel
      have e2' : a • (x 2 - x 3) = (x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3) := by rw [W.hm]; module
      have e5 : x 5 = x 3 + (x 5 - x 3) := by abel
      have e6 : x 6 = x 3 + (x 6 - x 3) := by abel
      rw [e0, e2, e2', e5, e6, W.hA, hv]
      simp only [view]
      generalize x 5 - x 3 = p
      generalize x 4 - x 3 = e
      generalize x 6 - x 3 = g
      obtain ⟨q, hq⟩ : ∃ q, q = Δf ε := ⟨_, rfl⟩
      have q0 : q ≠ 0 := hq ▸ hD.ne'
      simp only [hl, hu, ht, hlm]
      rw [← hq]
      match_scalars
      all_goals
        field_simp
        simp only [hq, hnu, hΔ, hX]
        ring
    have h := quad_front (injective W) (by decide) ho hL l0 l1 u0 u1 t0 cross
    change max ⟪x 0, v⟫ ⟪x 2, v⟫ ≤ min ⟪x 5, v⟫ ⟪x 6, v⟫ at h
    obtain ⟨h0, -⟩ := max_le_iff.1 h
    obtain ⟨h05, h06⟩ := le_min_iff.1 h0
    exact ⟨rise h05, rise h06⟩
  have cw : Continuous fun ε => view x (1 + ε * zp) (ε * ze) (s + ε * zg) := continuous_view (by fun_prop) (by fun_prop) (by fun_prop)
  have h1 := limit cw (all.mono fun _ h => h.1)
  have h2 := limit cw (all.mono fun _ h => h.2)
  simp only [zero_mul, add_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- The four comparisons of heights contradict each other. Here `P`, `E`, `Q` are the heights of `5`, `4`, `6` above `3` in the view
`p + s g`, so that `P + s Q` is the squared length of the view. -/
private theorem rows_contradict {P E Q b : ℝ} (b0 : 0 < b) (c0 : 0 < c) (J0 : 0 < J) (J1 : J < 1) (R1 : 1 < R) (eR : (1 - J) * R - k = c * s1)
    (e1 : J * H + c * s0 + k = 1) (ss : s1 < s0) (Hs : 0 ≤ H + s) (ww : 0 < P + s * Q) (n : 0 ≤ b * E - b * s1 * Q)
    (A : J * P + c * E + k * Q ≤ P) (B : J * P + c * E + k * Q ≤ Q) : False := by
  have Z : 0 ≤ E - s1 * Q := nonneg_of_mul_nonneg_right (show 0 ≤ b * (E - s1 * Q) by linear_combination n) b0
  have cZ := mul_nonneg c0.le Z
  have Q0 : 0 < Q := by
    by_contra hQ
    have coef : 0 ≤ J * (H + s) + c * (s0 - s1) := add_nonneg (mul_nonneg J0.le Hs) (mul_nonneg c0.le (sub_pos.2 ss).le)
    have h1 := mul_nonpos_of_nonneg_of_nonpos coef (not_lt.1 hQ)
    have h2 := mul_pos J0 ww
    have e : (J * (H + s) + c * (s0 - s1)) * Q = (Q - (J * P + c * E + k * Q)) + J * (P + s * Q) + c * (E - s1 * Q) := by
      linear_combination Q * e1
    linarith
  have h1 := mul_nonneg J0.le (sub_nonneg.2 A)
  have h2 := mul_nonneg (sub_pos.2 J1).le (sub_nonneg.2 B)
  have h3 := mul_pos (mul_pos (sub_pos.2 J1) (sub_pos.2 R1)) Q0
  have e : J * (P - (J * P + c * E + k * Q)) + (1 - J) * (Q - (J * P + c * E + k * Q)) = -((1 - J) * (R - 1) * Q) - c * (E - s1 * Q) := by
    linear_combination Q * eR
  linarith

/-- The theorem, for the solid itself. The views near `w = p + s g` are taken as a hypothesis: whatever the faces say, there is a
direction `z` such that the views `w + ε z` show the outline. -/
theorem main (W : Ring x U V a b m i d f J c k) (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (s10 : 0 < s1) (mb : b * s1 < m)
    (v1 : 1 - f - i * (a - m) < (i * b - d) * s1)
    (hF : k * F = 1 - J - c) (hI : J * I = 1 - c - k) (hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1))
    (hN : N * (i * b - d) = b * (1 - f) + d * (m - a))
    (front : b * (J + c + k - 1) < c * (a - 1 + b - m))
    (sF : 1 + s * F ≤ 0) (Hs : 0 ≤ H + s)
    (sg : 0 < s → ∀ R : ℝ, 1 < R → ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N →
      (∀ vp ve vg, ∃ t : ℝ, 0 < t ∧ ⟪U 4, view x vp ve vg⟫ = t * (vp + ve + F * vg)) →
      (∀ vp ve vg, ∃ t : ℝ, 0 < t ∧ ⟪V 4, view x vp ve vg⟫ = t * (I * vp + ve + vg)) →
      ∃ zp ze zg : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        let v := view x (1 + ε * zp) (ε * ze) (s + ε * zg)
        0 < ⟪U 0, v⟫ ∧ 0 < ⟪U 1, v⟫ ∧ ⟪U 2, v⟫ < 0 ∧ ⟪U 4, v⟫ < 0 ∧ 0 < ⟪V 0, v⟫ ∧ 0 < ⟪V 1, v⟫ ∧ ⟪V 2, v⟫ < 0 ∧ ⟪V 4, v⟫ < 0) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have J0 : 0 < J := i0.trans W.iJ
  have j0 : 0 < 1 - i := by linarith [W.iJ]
  obtain ⟨R, hR⟩ : ∃ R, (1 - i) * R = f - d * s1 := ⟨(f - d * s1) / (1 - i), by field_simp⟩
  obtain ⟨R1, nR, H', s0', G', N', A2, B2, Vs, -⟩ := OneLabel.faces W es hR
  have R0 : 0 < R := one_pos.trans R1
  have D0 : 0 < J * d + c * i := add_pos (mul_pos J0 d0) (mul_pos c0 i0)
  -- the numbers of the faces are those of the statement
  have eH : H' = H := by
    have h : (J * d + c * i) * (H' - H) = 0 := by linear_combination d * A2 + c * B2 - d * e1 - c * e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left D0.ne')
  subst H'
  have es0 : s0' = s0 := by
    have h : c * (s0' - s0) = 0 := by linear_combination A2 - e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left c0.ne')
  subst s0'
  have eG : G' = G := by
    obtain ⟨t, t0, h⟩ := Vs.u1
    have h1 : ⟪U 1, x 1 - x 5⟫ = 0 := on W.a1 1 5
    have e : x 1 - x 5 = view x i (-d) f - view x 1 0 0 := by
      have e : x 1 - x 5 = (x 1 - x 3) - (x 5 - x 3) := by abel
      rw [e, W.hB]; unfold view; module
    rw [e, inner_sub_right, h, h] at h1
    have h2 : t * (i - d * ((m * G' + 1 - a) / b) + f * G' - 1) = 0 := by linear_combination h1
    have h3 := (mul_eq_zero.1 h2).resolve_left t0.ne'
    have h4 : (b * f - d * m) * (G' - G) = 0 := by
      field_simp at h3
      linear_combination h3 - hG
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left L0.ne')
  subst G'
  have eN : N' = N := by
    obtain ⟨t, t0, h⟩ := Vs.v1
    have h1 : ⟪V 1, x 1 - x 6⟫ = 0 := on W.b1 1 6
    have e : x 1 - x 6 = view x i (-d) f - view x 0 0 1 := by
      have e : x 1 - x 6 = (x 1 - x 3) - (x 6 - x 3) := by abel
      rw [e, W.hB]; unfold view; module
    rw [e, inner_sub_right, h, h] at h1
    have h2 : t * (i * N' - d * ((N' + m - a) / b) + f - 1) = 0 := by linear_combination h1
    have h3 := (mul_eq_zero.1 h2).resolve_left t0.ne'
    have h4 : (i * b - d) * (N' - N) = 0 := by
      field_simp at h3
      linear_combination h3 - hN
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (sub_pos.2 di).ne')
  subst N'
  have eF : (1 - J - c) / k = F := by rw [div_eq_iff k0.ne', ← hF, mul_comm]
  have eI : (1 - c - k) / J = I := by rw [div_eq_iff J0.ne', ← hI, mul_comm]
  have U4 : ∀ vp ve vg, ∃ t : ℝ, 0 < t ∧ ⟪U 4, view x vp ve vg⟫ = t * (vp + ve + F * vg) := fun vp ve vg => by
    obtain ⟨t, t0, h⟩ := Vs.u4
    exact ⟨t, t0, eF ▸ h vp ve vg⟩
  have V4 : ∀ vp ve vg, ∃ t : ℝ, 0 < t ∧ ⟪V 4, view x vp ve vg⟫ = t * (I * vp + ve + vg) := fun vp ve vg => by
    obtain ⟨t, t0, h⟩ := Vs.v4
    exact ⟨t, t0, eI ▸ h vp ve vg⟩
  -- `s` is positive, because `F < 1` and `H < 1`
  have s0p : 0 < s := by
    have F1 : F < 1 := by
      have h1 : ⟪U 4, x 6 - x 5⟫ < 0 := off W.a4 6 5
      have e : x 6 - x 5 = view x 0 0 1 - view x 1 0 0 := by unfold view; module
      obtain ⟨t, t0, h⟩ := Vs.u4
      rw [e, inner_sub_right, h, h, eF] at h1
      exact lt_of_mul_lt_mul_left (by linarith : t * F < t * 1) t0.le
    have H1 : H < 1 := by
      have h1 : ⟪V 0, x 5 - x 6⟫ < 0 := off W.b0 5 6
      have e : x 5 - x 6 = view x 1 0 0 - view x 0 0 1 := by unfold view; module
      obtain ⟨t, t0, h⟩ := Vs.v0
      rw [e, inner_sub_right, h, h] at h1
      exact lt_of_mul_lt_mul_left (by linarith : t * H < t * 1) t0.le
    by_contra h
    push Not at h
    rcases h.lt_or_eq with h | h
    · have h1 := mul_le_mul_of_nonpos_left F1.le h.le
      linarith
    · rw [h, zero_mul] at sF
      linarith
  -- `G R < 1`
  have GR : G * R < 1 := by
    have hu : b * ((m * G + 1 - a) / b) = m * G + 1 - a := by field_simp
    have eU : i - d * ((m * G + 1 - a) / b) + f * G = 1 := by
      field_simp
      linear_combination hG
    have h : (b * f - d * m) * (G * R - 1) = d * (m - b * s1 - (a - 1) * R) := by
      linear_combination b * R * eU + d * R * hu + b * hR
    have h1 : (b * f - d * m) * (G * R - 1) < 0 := h ▸ mul_neg_of_pos_of_neg d0 (sub_neg.2 nR)
    exact sub_neg.1 (neg_of_mul_neg_right h1 L0.le)
  have nG : (m - b * s1) * G < a - 1 := by
    have n0 : 0 < m - b * s1 := sub_pos.2 mb
    have h : R * ((m - b * s1) * G) < R * (a - 1) := by
      have := mul_lt_mul_of_pos_left GR n0
      linarith
    exact lt_of_mul_lt_mul_left h R0.le
  have vs : N + m - a < b * s1 := by
    have e : (i * b - d) * (N + m - a) = b * (1 - f - i * (a - m)) := by linear_combination hN
    have h : (i * b - d) * (N + m - a) < (i * b - d) * (b * s1) := by
      have := mul_lt_mul_of_pos_left v1 b0
      linarith
    exact lt_of_mul_lt_mul_left h (sub_pos.2 di).le
  obtain ⟨zp, ze, zg, hz⟩ := sg s0p R R1 Vs U4 V4
  obtain ⟨n5, n6⟩ := rows_n W Vs R1 hR s10 mb nG vs hL
  obtain ⟨w5, w6⟩ := rows_w W s0p front hz hL
  have eR : (1 - J) * R - k = c * s1 := by
    have h : (1 - i) * ((1 - J) * R - k - c * s1) = 0 := by linear_combination (1 - J) * hR - es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left j0.ne')
  obtain ⟨w, hw⟩ : ∃ w, w = view x 1 0 s := ⟨_, rfl⟩
  have pos : 0 < ⟪U 0, w⟫ := hw ▸ view_pos Vs.u0 (by linarith)
  have ww := real_inner_self_pos.2 (ne_zero_of_pos pos)
  have eww : ⟪w, w⟫ = ⟪w, x 5 - x 3⟫ + s * ⟪w, x 6 - x 3⟫ := by
    conv_lhs => arg 3; rw [hw, view]
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]; ring
  have en : b * ⟪w, x 4 - x 3⟫ - b * s1 * ⟪w, x 6 - x 3⟫ = ⟪view x 0 b (-(b * s1)), x 5 - x 3⟫ + s * ⟪view x 0 b (-(b * s1)), x 6 - x 3⟫ := by
    have h : ⟪w, view x 0 b (-(b * s1))⟫ = ⟪view x 0 b (-(b * s1)), w⟫ := real_inner_comm _ _
    conv_rhs at h => arg 3; rw [hw, view]
    rw [inner_view, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right] at h
    linear_combination h
  have hA : ⟪w, x 0 - x 3⟫ = J * ⟪w, x 5 - x 3⟫ + c * ⟪w, x 4 - x 3⟫ + k * ⟪w, x 6 - x 3⟫ := by
    rw [W.hA]; simp only [inner_add_right, real_inner_smul_right]
  have sub : ∀ q : Fin 7, ⟪w, x q - x 0⟫ = ⟪w, x q - x 3⟫ - ⟪w, x 0 - x 3⟫ := fun q => by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  rw [← hw, sub] at w5 w6
  refine rows_contradict b0 c0 J0 J1 R1 eR e1 Vs.ss Hs (eww ▸ ww) (en ▸ add_nonneg n5 (mul_nonneg s0p.le n6)) (by linarith) (by linarith)

end PushedApexView

open PushedApexView StoppedWall SweepThroughAFace TwoQuadrilateralRoom in
theorem bipyramidWithAViewPushedAlongTheApexDirectionIsLocallyRupert : BipyramidWithAViewPushedAlongTheApexDirectionIsLocallyRupert := by
  intro x U V a b m i d f J c k H s0 s1 F I G N s U0 U1 U2 U3 U4 V0 V1 V2 V3 V4 hm hA hB c0 d0 iJ J1 e1 e2 es s10 mb v1 hF hI hG hN A1 A2 A3 A4
    sF sI Hs Ns sG A
  have W : Ring x U V a b m i d f J c k := ⟨U0, U1, U2, U3, U4, V0, V1, V2, V3, V4, hm, hA, hB, c0, d0, iJ, J1⟩
  have WA := W.map A
  refine main WA e1 e2 es s10 mb v1 hF hI hG hN A4 sF Hs fun s0p R R1 Vs u4 v4 => ?_
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have J0 : 0 < J := i0.trans iJ
  have S : 0 ≤ H + m - b * s0 := by linarith
  have FA : 1 - b + m * F < 0 := by
    have h : k * (1 - b + m * F) < k * 0 := by
      have e : k * (1 - b + m * F) = (1 - b) * k + m * (1 - J - c) := by linear_combination m * hF
      rw [e, mul_zero]; exact A1
    exact lt_of_mul_lt_mul_left h k0.le
  have IA : I - b + m < 0 := by
    have h : J * (I - b + m) < J * 0 := by
      have e : J * (I - b + m) = 1 - c - k + J * (m - b) := by linear_combination hI
      rw [e, mul_zero]; exact A2
    exact lt_of_mul_lt_mul_left h J0.le
  have R0 : 0 < R := one_pos.trans R1
  -- the direction `(1 + η) p - b e + (m + κ) g`, with small `η` and `κ`
  obtain ⟨κ, κ0, kF, kI, kG⟩ : ∃ κ : ℝ, 0 < κ ∧ 1 - b + F * (m + κ) < 0 ∧ I - b + m + κ < 0 ∧ 0 < a + G * κ := by
    have h1 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 0 < -(1 - b + F * (m + κ)) := small (by fun_prop) (by simp only [add_zero]; linarith)
    have h2 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 0 < -(I - b + m + κ) := small (by fun_prop) (by simp only [add_zero]; linarith)
    have h3 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 0 < a + G * κ := small (by fun_prop) (by simpa only [mul_zero, add_zero] using a0)
    obtain ⟨κ, k1, k2, k3, k0'⟩ := (h1.and (h2.and (h3.and self_mem_nhdsWithin))).exists
    exact ⟨κ, k0', neg_pos.1 k1, neg_pos.1 k2, k3⟩
  obtain ⟨η, η0, h0, h5, h6, h4, h9⟩ : ∃ η : ℝ, 0 < η ∧ 0 < R * (1 + η) - s1 * b + (m + κ) ∧ 0 < H * (1 + η) - s0 * b + (m + κ) ∧
      0 < N * (1 + η) - (N + m - a) + (m + κ) ∧ (1 + η) - b + F * (m + κ) < 0 ∧ I * (1 + η) - b + (m + κ) < 0 := by
    have g0 : 0 < R * 1 - s1 * b + (m + κ) := by linarith [mul_comm s1 b]
    have g5 : 0 < H * 1 - s0 * b + (m + κ) := by linarith [mul_comm s0 b]
    have g6 : 0 < N * 1 - (N + m - a) + (m + κ) := by linarith
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < R * (1 + η) - s1 * b + (m + κ) := small (by fun_prop) (by simpa only [add_zero] using g0)
    have h5 : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < H * (1 + η) - s0 * b + (m + κ) := small (by fun_prop) (by simpa only [add_zero] using g5)
    have h6 : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < N * (1 + η) - (N + m - a) + (m + κ) := small (by fun_prop) (by simpa only [add_zero] using g6)
    have h4 : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < -((1 + η) - b + F * (m + κ)) := small (by fun_prop) (by simp only [add_zero]; linarith)
    have h9 : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < -(I * (1 + η) - b + (m + κ)) := small (by fun_prop) (by simp only [add_zero, mul_one]; linarith)
    obtain ⟨η, k1, k5, k6, k4, k9, k0'⟩ := (h1.and (h5.and (h6.and (h4.and (h9.and self_mem_nhdsWithin))))).exists
    exact ⟨η, k0', k1, k5, k6, neg_pos.1 k4, neg_pos.1 k9⟩
  refine ⟨1 + η, -b, m + κ, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε (ε0 : 0 < ε)
  intro v
  have bb : b ≠ 0 := b0.ne'
  -- a face is strict if its value at `w` has the right sign or vanishes, and the value at the direction has this sign
  have mix : ∀ p q : ℝ, 0 ≤ p → 0 < q → 0 < p + ε * q := fun p q hp hq => add_pos_of_nonneg_of_pos hp (mul_pos ε0 hq)
  refine ⟨view_pos Vs.u0 ?_, view_pos Vs.u1 ?_, view_neg Vs.u2 ?_, ?_, view_pos Vs.v0 ?_, view_pos Vs.v1 ?_, view_neg Vs.v2 ?_, ?_⟩
  · have := mix (R + s) _ (add_pos R0 s0p).le h0
    linear_combination this
  · have e : (m * G + 1 - a) / b * (ε * -b) = -(ε * (m * G + 1 - a)) := by field_simp
    have := mix (1 + s * G) (a + G * κ + η) sG (add_pos kG η0)
    rw [e]; linear_combination this
  · have e : -(m / b) * (ε * -b) = ε * m := by field_simp
    rw [e]; linarith [mul_pos ε0 κ0]
  · obtain ⟨t, t0, h⟩ := u4 (1 + ε * (1 + η)) (ε * -b) (s + ε * (m + κ))
    rw [h]; refine mul_neg_of_pos_of_neg t0 ?_
    have := mix (-(1 + s * F)) (-((1 + η) - b + F * (m + κ))) (by linarith) (neg_pos.2 h4)
    linarith
  · have := mix (H + s) _ Hs h5
    linear_combination this
  · have e : (N + m - a) / b * (ε * -b) = -(ε * (N + m - a)) := by field_simp
    have := mix (N + s) _ Ns h6
    rw [e]; linear_combination this
  · have e : ε * -b / b = -ε := by field_simp
    rw [e]; linarith [mul_pos ε0 η0]
  · obtain ⟨t, t0, h⟩ := v4 (1 + ε * (1 + η)) (ε * -b) (s + ε * (m + κ))
    rw [h]; refine mul_neg_of_pos_of_neg t0 ?_
    have := mix (-(I + s)) (-(I * (1 + η) - b + (m + κ))) (by linarith) (neg_pos.2 h9)
    linarith

open PushedApexView StoppedWall SweepThroughAFace TwoQuadrilateralRoom in
theorem bipyramidWithAStrictViewPushedAlongTheApexDirectionIsLocallyRupert :
    BipyramidWithAStrictViewPushedAlongTheApexDirectionIsLocallyRupert := by
  intro x U V a b m i d f J c k H s0 s1 F I G N s U0 U1 U2 U3 U4 V0 V1 V2 V3 V4 hm hA hB c0 d0 iJ J1 e1 e2 es s10 mb v1 hF hI hG hN A4
    sF sI Hs Ns sG A
  have W : Ring x U V a b m i d f J c k := ⟨U0, U1, U2, U3, U4, V0, V1, V2, V3, V4, hm, hA, hB, c0, d0, iJ, J1⟩
  refine main (W.map A) e1 e2 es s10 mb v1 hF hI hG hN A4 sF.le Hs.le fun s0p R R1 Vs u4 v4 => ⟨0, 0, 0, Eventually.of_forall fun ε => ?_⟩
  intro v
  have R0 : 0 < R := one_pos.trans R1
  have ev : v = view (fun j => A (x j)) 1 0 s := by simp only [v, mul_zero, add_zero]
  rw [ev]
  refine ⟨view_pos Vs.u0 (by linarith), view_pos Vs.u1 (by linarith), view_neg Vs.u2 (by linarith), ?_, view_pos Vs.v0 (by linarith),
    view_pos Vs.v1 (by linarith), view_neg Vs.v2 (by norm_num), ?_⟩
  · obtain ⟨t, t0, h⟩ := u4 1 0 s
    rw [h]; exact mul_neg_of_pos_of_neg t0 (by linarith)
  · obtain ⟨t, t0, h⟩ := v4 1 0 s
    rw [h]; exact mul_neg_of_pos_of_neg t0 (by linarith)

end MinimalityExtra
