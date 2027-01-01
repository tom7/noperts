module

public import MinimalityExtra
public import MinimalityExtra.ApexEdgeHeights
public import MinimalityExtra.BipyramidWithAPentagonView
public import MinimalityExtra.BipyramidWithFourRows
public import MinimalityExtra.BipyramidWithTwoOrThreeQuadrilateralOutlines
public import MinimalityExtra.PentagonalBipyramid.Statements3

/-!
# A bipyramid over a pentagon with a far view along an apex edge

The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices `P`, `Q`. With `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`.

- `cut_of_rows`: three rows of two views bound the component of `p - b e` along `g`.
- `cut`: these rows hold if the solid is not locally Rupert, so the bound does.
- `solid`: with the heights at the edge `DQ` and two rows of the view `e` this contradicts the test of the theorem.
- `bipyramidWithFarViewAlongApexEdgeLocally`: the theorem.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace FarView

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring outline_of ringFaces)
open SweepThroughAFace (Core Values ValuesAnyG view small limit view_pos view_neg ne_zero_of_pos continuous_view)
open BipyramidOutlineRows (form row_lim back faces)
open PentagonView (rows_bpeq)
open ApexEdgeHeights (Numbers heights)
open FourRows (rows_apcq)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 z R G N : ℝ}

/-- **Three rows bound the component of `p - b e` along `g`.** The rows compare `g` with `(p - b e + m g) / a` in the view `p - b e + m g`, and `p` and `0` with `e` in the view `p - b e - z g`. -/
theorem cut_of_rows {p e g : ℝ³} (a0 : 0 < a) (b1 : 1 ≤ b) (hW : 0 ≤ ⟪p - b • e + m • g, g - a⁻¹ • (p - b • e + m • g)⟫)
    (h1 : 0 ≤ ⟪p - b • e - z • g, p - e⟫) (h2 : 0 ≤ ⟪p - b • e - z • g, -e⟫) :
    (z + 2 * m - a) * ⟪p - b • e, g⟫ ≤ m * (a - m) * ⟪g, g⟫ := by
  obtain ⟨v, hv⟩ : ∃ v, v = p - b • e := ⟨_, rfl⟩
  have h3 : 0 ≤ ⟪v - z • g, v⟫ := by
    have e' : ⟪v - z • g, v⟫ = ⟪v - z • g, p - e⟫ + (b - 1) * ⟪v - z • g, -e⟫ := by
      rw [← real_inner_smul_right, ← inner_add_right]
      congr 1
      rw [hv]; module
    rw [e', hv]
    exact add_nonneg h1 (mul_nonneg (sub_nonneg.2 b1) h2)
  rw [← hv] at hW ⊢
  have h4 : ⟪v + m • g, v + m • g⟫ ≤ a * ⟪v + m • g, g⟫ := by
    rw [inner_sub_right, real_inner_smul_right] at hW
    have := mul_nonneg a0.le hW
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ a0.ne', one_mul] at this
    linarith
  simp only [inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right, real_inner_comm v g] at h3 h4
  linear_combination h3 + h4

/-- The hypotheses of `cut_of_rows` hold together: `p = e = 0`, `b = 1`, `m = 1`, `a = 2`, `z = 1`. -/
example (g : ℝ³) :
    let v : ℝ³ := (0 : ℝ³) - (1 : ℝ) • (0 : ℝ³)
    0 ≤ ⟪v + (1 : ℝ) • g, g - (2 : ℝ)⁻¹ • (v + (1 : ℝ) • g)⟫ ∧ 0 ≤ ⟪v - (1 : ℝ) • g, (0 : ℝ³) - 0⟫ ∧ 0 ≤ ⟪v - (1 : ℝ) • g, -(0 : ℝ³)⟫ := by
  have e' : g - (2 : ℝ)⁻¹ • g = (2 : ℝ)⁻¹ • g := by module
  refine ⟨?_, by simp, by simp⟩
  rw [smul_zero, sub_zero, zero_add, one_smul, e', real_inner_smul_right]
  exact mul_nonneg (by norm_num) real_inner_self_nonneg

/-- **The bound.** If the two views have their signs and the solid is not locally Rupert, then `(z + 2 m - a) (X - b S) ≤ m (a - m)`. -/
theorem cut (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (hA : J * H + c * s0 + k = 1) (hH : i * H - d * s0 + f = 1)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (n0 : b * s1 < m)
    (front : b * (J + k - 1) < c * (a - 1 - m)) (w4 : 1 - b + (1 - J - c) / k * m < 0) (w0 : b * s0 ≤ H + m) (eq : b * s0 = H + m → 1 < c + k ∧ m ≤ b) (w9 : (1 - c - k) / J + m < b)
    (z0 : 0 < z) (zR : (f - d * s1) / (1 - i) - b * s1 < z) (zG : a < (m + z) * ((b * (1 - i) - d * (a - 1)) / (b * f - d * m)))
    (zH : H - b * s0 < z) (z4 : 1 - b - (1 - J - c) / k * z < 0) :
    (z + 2 * m - a) * ⟪(x 5 - x 3) - b • (x 4 - x 3), x 6 - x 3⟫ ≤ m * (a - m) * ⟪x 6 - x 3, x 6 - x 3⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have c0 := W.c0
  have J1 := W.J1
  have iJ := W.iJ
  have J0 : 0 < J := i0.trans iJ
  have j0 : 0 < 1 - i := by linarith
  -- `b > 1` from the two signs of the face `045`, and `K > 0` from the sign of the face `125`
  have b1 : 1 ≤ b := by
    have h1 := mul_neg_of_pos_of_neg z0 w4
    have h2 := mul_neg_of_pos_of_neg m0 z4
    have h : (m + z) * (1 - b) < 0 := by linear_combination h1 + h2
    have := neg_of_mul_neg_right h (by linarith)
    linarith
  have K : 0 < b * (1 - i) - d * (a - 1) := by
    have G0 := pos_of_mul_pos_right (a0.trans zG) (by linarith)
    have := mul_pos G0 L0
    rwa [div_mul_cancel₀ _ L0.ne'] at this
  obtain ⟨R, hR⟩ : ∃ R, R = (f - d * s1) / (1 - i) := ⟨_, rfl⟩
  have hR' : (1 - i) * R = f - d * s1 := by rw [hR]; field_simp
  obtain ⟨G, hGd⟩ : ∃ G, G = (b * (1 - i) - d * (a - 1)) / (b * f - d * m) := ⟨_, rfl⟩
  have hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := by rw [hGd]; exact div_mul_cancel₀ _ L0.ne'
  obtain ⟨N, hNd⟩ : ∃ N, N = (b * (1 - f) + d * (m - a)) / (i * b - d) := ⟨_, rfl⟩
  have hN : N * (i * b - d) = b * (1 - f) + d * (m - a) := by rw [hNd]; exact div_mul_cancel₀ _ (sub_pos.2 di).ne'
  obtain ⟨R1, Vs, -⟩ := faces W es hR' hH hA hG hN
  have G0 : 0 < G := hGd ▸ div_pos K L0
  rw [← hR] at zR
  rw [← hGd] at zG
  have G1 := Vs.G1
  have am : a < m + z := by
    have h : (m + z) * G ≤ (m + z) * 1 := mul_le_mul_of_nonneg_left G1.le (by linarith)
    linarith
  have binv : 0 < 1 / b := one_div_pos.2 b0
  -- the view `p - b e + m g`
  have C : Core x U V a b m i d f J c k s1 R := by
    refine ⟨W, es, by linarith, hR', ?_⟩
    have eR : (1 - J) * R - k = c * s1 := by
      have h : (1 - i) * ((1 - J) * R - k - c * s1) = 0 := by linear_combination (1 - J) * hR' - es
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left j0.ne')
    have e : b * (1 - J) * (R - 1) = c * (b * s1) + b * (J + k - 1) := by linear_combination b * eR
    linarith
  have Vl : Values x U V a b m i d f J c k s1 R H s0 G N := ⟨Vs, G0⟩
  have hW : 0 ≤ ⟪view x 1 (-b) m, x 6 - x 2⟫ := by
    rcases w0.eq_or_lt with we | w0
    · obtain ⟨ck, mb⟩ := eq we
      have z4m : k * (1 - b) + (1 - J - c) * m < 0 := by
        have h : k * (1 - b + (1 - J - c) / k * m) < 0 := mul_neg_of_pos_of_neg k0 w4
        have e : k * (1 - b + (1 - J - c) / k * m) = k * (1 - b) + (1 - J - c) * m := by field_simp
        rwa [e] at h
      have rO := FlatOutlines.rowsAtTheClosedRim W hL Vs R1 ck n0 mb z4m (by linarith) (by linarith)
      have ao : a • (x 2 - x 3) = (x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3) := by rw [W.hm]; module
      have VQ : view x (-1) b (a - m) = a • (x 6 - x 2) := by
        have e : x 6 - x 2 = (x 6 - x 3) - (x 2 - x 3) := by abel
        rw [e, smul_sub, ao]; unfold view; module
      have h := rO.2.1
      rw [VQ, real_inner_smul_right] at h
      exact nonneg_of_mul_nonneg_right h a0
    have two : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ⟪view x (1 + ε) (-b) (m + ε), x 6 - x 2⟫ := by
      have A1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(1 + ε - b + (1 - J - c) / k * (m + ε)) := small (by fun_prop) (by simp; linarith)
      have A2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < N * ε + a + ε := small (by fun_prop) (by simpa using a0)
      have A3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < H * (1 + ε) - s0 * b + (m + ε) := small (by fun_prop) (by simp; linarith)
      have A4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -((1 - c - k) / J * (1 + ε) - b + (m + ε)) := small (by fun_prop) (by simp; linarith)
      filter_upwards [A1, A2, A3, A4, self_mem_nhdsWithin] with ε a1 a2 a3 a4 (ε0 : 0 < ε)
      exact (rows_apcq C Vl hL n0 ε0 ε0 (by linarith) a2 a3 (by linarith)).2
    have cont : Continuous fun ε : ℝ => view x (1 + ε) (-b) (m + ε) := continuous_view (by fun_prop) (by fun_prop) (by fun_prop)
    have := limit cont two
    simpa only [add_zero] using this
  -- the view `p - b e - z g`
  have U0 : R * 1 + s1 * -b + -z < 0 := by linarith
  have U1 : 1 + (m * G + 1 - a) / b * -b + G * -z < 0 := by
    have e : (m * G + 1 - a) / b * -b = -(m * G + 1 - a) := by rw [mul_neg, div_mul_cancel₀ _ b0.ne']
    rw [e]; linarith
  have key : ∀ z0 z1 z2 : ℝ, (∀ j, 0 ≤ form ![![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![1, 0, 0]] j z0 z1 z2) →
      0 ≤ ⟪view x 1 (-b) (-z), view x z0 z1 z2⟫ := by
    intro y0 y1 y2 hz
    have key := row_lim (r := ![2, 3, 4, 5]) (by decide) hL ![![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![1, 0, 0]] (fun j => ?_)
      (u0 := fun ε => 1 + ε) (u1 := fun _ => -b) (u2 := fun _ => -z) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 1
      (by simp [form]; linarith) hz
    · simpa only [add_zero] using key
    · fin_cases j
      · exact back W
      · simp [view]
      · simp [view]
      · simp [view]
    · have p0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(R * (1 + ε) + s1 * -b + -z) := small (by fun_prop) (by simp; linarith)
      have p1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(1 + ε + (m * G + 1 - a) / b * -b + G * -z) := small (by fun_prop) (by rw [add_zero]; linarith)
      have p2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(m / b) * -b - -z := small (by fun_prop) (by
        rw [neg_mul_neg, div_mul_cancel₀ _ b0.ne']; linarith)
      have p4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(1 + ε + -b + (1 - J - c) / k * -z) := small (by fun_prop) (by simp; linarith)
      have p5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(H * (1 + ε) + s0 * -b + -z) := small (by fun_prop) (by simp; linarith)
      have p6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(N * (1 + ε) + (N + m - a) / b * -b + -z) := small (by fun_prop) (by
        have e : (N + m - a) / b * -b = -(N + m - a) := by rw [mul_neg, div_mul_cancel₀ _ b0.ne']
        rw [add_zero, e]; linarith)
      have p9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -((1 - c - k) / J * (1 + ε) + -b + -z) := small (by fun_prop) (by simp; linarith)
      filter_upwards [p0, p1, p2, p4, p5, p6, p9, self_mem_nhdsWithin] with ε q0 q1 q2 q4 q5 q6 q9 (ε0 : 0 < ε)
      have v7 : -(1 + ε) - -b / b < 0 := by
        rw [neg_div, div_self b0.ne']; linarith
      have P2 := view_pos Vs.u2 (vp := 1 + ε) (ve := -b) (vg := -z) q2
      refine outline_of W (ne_zero_of_pos P2) _ ![2, 3, 3, 2] ![7, 8, 4, 1] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
      · fin_cases j
        exacts [P2, view_pos Vs.u3 (by linarith), view_pos Vs.u3 (by linarith), P2]
      · fin_cases j
        exacts [view_neg Vs.v2 v7, view_neg Vs.v3 (by linarith), view_neg Vs.u4 (by linarith), view_neg Vs.u1 (by linarith)]
  have r1 := key 1 (-1) 0 (fun j => by fin_cases j <;> simp [form] <;> field_simp <;> nlinarith [mul_pos m0 a0])
  have r2 := key 0 (-1) 0 (fun j => by fin_cases j <;> simp [form] <;> field_simp <;> nlinarith [mul_pos m0 a0])
  have eW : view x 1 (-b) m = (x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3) := by simp only [view]; module
  have eU : view x 1 (-b) (-z) = (x 5 - x 3) - b • (x 4 - x 3) - z • (x 6 - x 3) := by simp only [view]; module
  have e1 : view x 1 (-1) 0 = (x 5 - x 3) - (x 4 - x 3) := by simp only [view]; module
  have e2 : view x 0 (-1) 0 = -(x 4 - x 3) := by simp only [view]; module
  have eC : x 6 - x 2 = (x 6 - x 3) - a⁻¹ • ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) := by
    have e : x 2 - x 3 = a⁻¹ • ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) := by
      rw [eq_inv_smul_iff₀ a0.ne', W.hm]; module
    rw [← e]; abel
  rw [eW, eC] at hW
  rw [eU, e1] at r1
  rw [eU, e2] at r2
  exact cut_of_rows a0 b1 hW r1 r2

/-- The theorem for one solid, without the linear map. -/
theorem solid (W : Ring x U V a b m i d f J c k) (hA : J * H + c * s0 + k = 1) (hH : i * H - d * s0 + f = 1)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (s10 : 0 < s1) (n0 : b * s1 < m)
    (front : b * (J + k - 1) < c * (a - 1 - m)) (hu : (1 - i) * m < (a - 1) * f) (hv : 1 - f < i * (a - m)) (fd : i + f ≤ 1 + d)
    (w4 : 1 - b + (1 - J - c) / k * m < 0) (w0 : b * s0 ≤ H + m) (eq : b * s0 = H + m → 1 < c + k ∧ m ≤ b) (w9 : (1 - c - k) / J + m < b)
    (z0 : 0 < z) (zR : (f - d * s1) / (1 - i) - b * s1 < z) (zG : a < (m + z) * ((b * (1 - i) - d * (a - 1)) / (b * f - d * m)))
    (zH : H - b * s0 < z) (z4 : 1 - b - (1 - J - c) / k * z < 0) (main : b * s0 + m * (a - m) / (z + 2 * m - a) < f / (1 - i + d)) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have iJ := W.iJ
  have J0 : 0 < J := i0.trans iJ
  have j0 : 0 < 1 - i := by linarith
  have hcut := cut W hL hA hH es n0 front w4 w0 eq w9 z0 zR zG zH z4
  have K : 0 < b * (1 - i) - d * (a - 1) := by
    have G0 := pos_of_mul_pos_right (a0.trans zG) (by linarith)
    have := mul_pos G0 L0
    rwa [div_mul_cancel₀ _ L0.ne'] at this
  obtain ⟨R, hR⟩ : ∃ R, R = (f - d * s1) / (1 - i) := ⟨_, rfl⟩
  have hR' : (1 - i) * R = f - d * s1 := by rw [hR]; field_simp
  obtain ⟨G, hGd⟩ : ∃ G, G = (b * (1 - i) - d * (a - 1)) / (b * f - d * m) := ⟨_, rfl⟩
  have hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := by rw [hGd]; exact div_mul_cancel₀ _ L0.ne'
  obtain ⟨N, hNd⟩ : ∃ N, N = (b * (1 - f) + d * (m - a)) / (i * b - d) := ⟨_, rfl⟩
  have hN : N * (i * b - d) = b * (1 - f) + d * (m - a) := by rw [hNd]; exact div_mul_cancel₀ _ (sub_pos.2 di).ne'
  obtain ⟨R1, Vs, -⟩ := faces W es hR' hH hA hG hN
  have am : 0 < z + 2 * m - a := by
    rw [← hGd] at zG
    have h : (m + z) * G ≤ (m + z) * 1 := mul_le_mul_of_nonneg_left Vs.G1.le (by linarith)
    linarith
  have u0 : (m * G + 1 - a) / b < 0 := by
    have e : (b * f - d * m) * (m * G + 1 - a) = b * (m * (1 - i) - (a - 1) * f) := by linear_combination m * hG
    have h := neg_of_mul_neg_right (e ▸ mul_neg_of_pos_of_neg b0 (by linarith)) L0.le
    exact div_neg_of_neg_of_pos h b0
  have v0 : (N + m - a) / b < 0 := by
    have e : (i * b - d) * (N + m - a) = b * (1 - f - i * (a - m)) := by linear_combination hN
    have h := neg_of_mul_neg_right (e ▸ mul_neg_of_pos_of_neg b0 (sub_neg.2 hv)) (sub_pos.2 di).le
    exact div_neg_of_neg_of_pos h b0
  have Δg : x 6 - x 3 ≠ 0 := fun h => Δ (by rw [h]; simp [det3])
  have n : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := real_inner_self_pos.2 Δg
  obtain ⟨X, hX⟩ : ∃ T, ⟪x 5 - x 3, x 6 - x 3⟫ = T * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ n.ne').symm⟩
  obtain ⟨S, hS⟩ : ∃ T, ⟪x 4 - x 3, x 6 - x 3⟫ = T * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ n.ne').symm⟩
  -- the view `e`
  have bp : ∀ z0 z1 z2 : ℝ, (∀ j, 0 ≤ form ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] j z0 z1 z2) →
      0 ≤ ⟪view x 0 1 0, view x z0 z1 z2⟫ := fun y0 y1 y2 hz =>
    rows_bpeq W hL Vs s10.le R1 (y := 0) (g := fun ε => ε) (by fun_prop) rfl (fun _ h => h) (by linarith) (by linarith) (by simp) le_rfl hz
  have YM := bp 1 (-1) 0 (fun j => by fin_cases j <;> simp [form] <;> linarith)
  have fS : 0 ≤ ⟪view x 0 1 0, view x (1 - i) d (-f)⟫ := by
    have e0 : form ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 0 (1 - i) d (-f) = 0 := by
      simp [form]; ring
    have e1 : form ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 1 (1 - i) d (-f) = 1 + d - i - f := by
      simp [form]; ring
    have e2 : form ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 2 (1 - i) d (-f) = 1 + d - i - f := by
      simp [form]; ring
    have e3 : form ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] 3 (1 - i) d (-f) = 0 := by
      simp [form]; ring
    have q : 0 ≤ 1 + d - i - f := by linarith
    exact bp _ _ _ (fun j => by
      fin_cases j
      exacts [e0.symm.le, q.trans_eq e1.symm, q.trans_eq e2.symm, e3.symm.le])
  have eE : view x 0 1 0 = x 4 - x 3 := by simp only [view]; module
  have e1 : view x 1 (-1) 0 = (x 5 - x 3) - (x 4 - x 3) := by simp only [view]; module
  have e2 : view x (1 - i) d (-f) = (1 - i) • (x 5 - x 3) + d • (x 4 - x 3) - f • (x 6 - x 3) := by simp only [view]; module
  rw [eE, e1, inner_sub_right] at YM
  rw [eE, e2] at fS
  rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right] at fS
  -- the heights
  have Lb : Numbers a b m i d f J c k H s0 s1 := ⟨hA, hH, es, s10, n0, by
    have := mul_pos (sub_pos.2 di) s10
    linarith, K⟩
  obtain ⟨-, -, -, -, sS, Ss, h6⟩ := heights W Lb hL (X := X) (Z := ⟪x 2 - x 3, x 6 - x 3⟫ / ⟪x 6 - x 3, x 6 - x 3⟫) (S := S) hX (div_mul_cancel₀ _ n.ne').symm hS
  rw [hX, ← mul_assoc] at h6
  have S0 : 0 < S := s10.trans_le sS
  have jd : 0 < 1 - i + d := add_pos j0 d0
  have fX : f ≤ (1 - i + d) * X := by
    refine le_of_mul_le_mul_right ?_ (mul_pos S0 n)
    rw [hS] at fS
    have h1 := mul_le_mul_of_nonneg_left (sub_nonneg.1 YM) d0.le
    have h2 := mul_le_mul_of_nonneg_left h6 jd.le
    linear_combination fS + h1 + h2
  -- the bound from the two far views
  have XS : (z + 2 * m - a) * (X - b * S) ≤ m * (a - m) := by
    rw [inner_sub_left, real_inner_smul_left, hX, hS] at hcut
    refine le_of_mul_le_mul_right ?_ n
    linear_combination hcut
  have h1 : X - b * S ≤ m * (a - m) / (z + 2 * m - a) := by
    rw [le_div_iff₀ am]; linear_combination XS
  have h2 := mul_le_mul_of_nonneg_left Ss b0.le
  rw [lt_div_iff₀ jd] at main
  have h3 := mul_le_mul_of_nonneg_left (show X ≤ b * s0 + m * (a - m) / (z + 2 * m - a) by linarith) jd.le
  linarith

end FarView

open FarView StoppedWall in
theorem bipyramidWithFarViewAlongApexEdgeLocally : BipyramidWithFarViewAlongApexEdgeLocally := by
  intro y U V a b m i d f J c k H s0 s1 z a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 e1 e2 es s10 n0 front hu hv fd w4 w0 w9 z0 zR zG zH z4 main A
  have W : Ring y U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact FarView.solid (W.map A) e1 e2 es s10 n0 front hu hv fd w4 w0.le (fun h => absurd h w0.ne) w9 z0 zR zG zH z4 main

/-- **An example** which satisfies all the hypotheses, with `z = 10`. Here `x 3 = 0` and `p`, `e`, `g` are the unit vectors. -/
example : ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j =>
    A ((![!₂[315 / 1024, 359 / 512, 171 / 256], !₂[253 / 2048, -(327 / 1024), 473 / 512], !₂[64 / 185, -(67 / 74), 441 / 740], !₂[0, 0, 0], !₂[0, 1, 0],
      !₂[1, 0, 0], !₂[0, 0, 1]] : Fin 7 → ℝ³) j)) := by
  set x : Fin 7 → ℝ³ := ![!₂[315 / 1024, 359 / 512, 171 / 256], !₂[253 / 2048, -(327 / 1024), 473 / 512], !₂[64 / 185, -(67 / 74), 441 / 740], !₂[0, 0, 0],
    !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]] with hx
  have face : ∀ (t : Finset (Fin 7)) (n0 n1 n2 v : ℝ),
      (∀ j : Fin 7, (j ∈ t → n0 * x j 0 + n1 * x j 1 + n2 * x j 2 = v) ∧ (j ∉ t → n0 * x j 0 + n1 * x j 1 + n2 * x j 2 < v)) →
      IsOuterNormal x t !₂[n0, n1, n2] := by
    intro t n0 n1 n2 v h
    refine PairOfOutlines.isOuterNormal v fun j => ?_
    have e : ⟪!₂[n0, n1, n2], x j⟫ = n0 * x j 0 + n1 * x j 1 + n2 * x j 2 := by
      simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
    rw [e]; exact h j
  have vec : ∀ (p q : ℝ³), p 0 = q 0 → p 1 = q 1 → p 2 = q 2 → p = q := fun p q h0 h1 h2 => by
    ext j; fin_cases j
    exacts [h0, h1, h2]
  refine bipyramidWithFarViewAlongApexEdgeLocally x
    ![!₂[112862 / 109531, 7103 / 109531, 1], !₂[1, -(124133 / 979226), 443057 / 489613], !₂[0, -(441 / 670), -1], !₂[0, 0, -1], !₂[1, 1, -(1 / 76)]]
    ![!₂[20898 / 24229, 2305 / 24229, 1], !₂[-(45513 / 1043), -(35711 / 2086), 1], !₂[-1, -(128 / 335), 0], !₂[-1, 0, 0], !₂[-(6 / 5), 1, 1]]
    (185 / 64) (335 / 128) (441 / 256) (253 / 2048) (327 / 1024) (473 / 512) (315 / 1024) (359 / 512) (171 / 256) (20898 / 24229) (2305 / 24229) (7103 / 109531) 10
    (face _ _ _ _ (112862 / 109531) ?_) (face _ _ _ _ 1 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 1 ?_)
    (face _ _ _ _ 1 ?_) (face _ _ _ _ 1 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 0 ?_) (face _ _ _ _ 1 ?_)
    ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  iterate 10
    · intro j; fin_cases j <;> simp [hx] <;> norm_num
  iterate 3
    · refine vec _ _ ?_ ?_ ?_ <;> simp [hx] <;> norm_num

end MinimalityExtra
