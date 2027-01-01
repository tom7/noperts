module

public import MinimalityExtra
public import MinimalityExtra.TiltedViews
public import MinimalityExtra.PentagonalBipyramid.Statements3

/-!
# A bipyramid over a pentagon: two quadrilateral views on one line of views

Proof of `BipyramidWithTwoViewsOnLineLocally`: face signs at a view `e - x p - z g` next to `x = min 1 (1 / b)`, and then the theorem on two tilted views
(`TiltedViews.two_views`).
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace TwoViewsOnALine

open StoppedWall (Ring)
open SweepThroughAFace (view small view_pos view_neg)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k : ℝ}

/-- **The theorem** for one solid. -/
private theorem two_views (W : Ring x U V a b m i d f J c k) (s : (1 - i) * k ≤ (1 - J) * f) (h0 : 1 ≤ J + k) (ta : m ≤ a - 1) (L : i + f < 1 + d)
    (Q : 0 < a * (b * f - d * m) + (b * (1 - i) - d * (a - 1)) * (b - 1 - m)) : IsLocallyRupert (univ.image x) := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have iJ := W.iJ
  have J1 := W.J1
  have J0 : 0 < J := i0.trans iJ
  have j0 : 0 < 1 - i := by linarith
  have bb : b ≠ 0 := b0.ne'
  obtain ⟨s1, es⟩ : ∃ s1, s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k :=
    ⟨_, div_mul_cancel₀ _ (add_pos (mul_pos c0 j0) (mul_pos d0 (sub_pos.2 J1))).ne'⟩
  have s10 : 0 ≤ s1 := by
    have den : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 j0) (mul_pos d0 (sub_pos.2 J1))
    exact nonneg_of_mul_nonneg_left (es ▸ sub_nonneg.2 s) den
  obtain ⟨G, hG⟩ : ∃ G, G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := ⟨_, div_mul_cancel₀ _ L0.ne'⟩
  obtain ⟨N, hN⟩ : ∃ N, N * (i * b - d) = b * (1 - f) + d * (m - a) := ⟨_, div_mul_cancel₀ _ (sub_pos.2 di).ne'⟩
  obtain ⟨R, H, s0, R1, hR, A2, B2, Vs⟩ := RingEdgeViews.values W es hG hN
  have s0p : 0 < s0 := s10.trans_lt Vs.ss
  have s01 := Vs.s01
  have G1 := Vs.G1
  -- `f > 1 - i`
  have fj : 1 - i < f := by
    have h1 := mul_lt_mul_of_pos_left R1 j0
    rw [mul_one, hR] at h1
    linarith [mul_nonneg d0.le s10]
  have f0 : 0 < f := j0.trans fj
  have H1 : H < 1 := by
    by_contra h
    have := mul_le_mul_of_nonneg_left (not_lt.1 h) J0.le
    linarith [mul_pos c0 s0p]
  have seven : 1 - H < b * (1 - s0) := by
    have e : d * (1 - s0) - i * (1 - H) = 1 + d - i - f := by linear_combination B2
    have h1 : i * (1 - H) < d * (1 - s0) := by linarith
    have h2 : d * (1 - s0) < i * b * (1 - s0) := mul_lt_mul_of_pos_right di (sub_pos.2 s01)
    have h3 : i * (1 - H) < i * (b * (1 - s0)) := by rw [← mul_assoc]; exact h1.trans h2
    exact lt_of_mul_lt_mul_left h3 i0.le
  -- the numbers `u`, `v` of the faces `1 2 5` and `1 2 6` on `e`
  obtain ⟨u, hu⟩ : ∃ u, u = (m * G + 1 - a) / b := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (N + m - a) / b := ⟨_, rfl⟩
  have ub : u * b = m * G + 1 - a := by rw [hu]; field_simp
  have vb : v * b = N + m - a := by rw [hv]; field_simp
  have u0 : u < 0 := by
    have e : (b * f - d * m) * (u * b) = b * (m * (1 - i) - f * (a - 1)) := by
      rw [ub]; linear_combination m * hG
    have h1 : m * (1 - i) - f * (a - 1) < 0 := by
      have h2 := mul_le_mul_of_nonneg_right ta j0.le
      have h3 : (a - 1) * (1 - i) < (a - 1) * f := mul_lt_mul_of_pos_left fj (by linarith)
      linarith
    have h4 := neg_of_mul_neg_right (e ▸ mul_neg_of_pos_of_neg b0 h1) L0.le
    exact neg_of_mul_neg_left h4 b0.le
  have v0 : v < 0 := by
    have e : (i * b - d) * (v * b) = b * (1 - f - i * (a - m)) := by rw [vb]; linear_combination hN
    have h1 : 1 - f - i * (a - m) < 0 := by
      have h2 := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ a - m) i0.le
      linarith
    have h4 := neg_of_mul_neg_right (e ▸ mul_neg_of_pos_of_neg b0 h1) (sub_pos.2 di).le
    exact neg_of_mul_neg_left h4 b0.le
  -- the view `e`
  obtain ⟨⟨δ, δ0, Sy⟩, Sv⟩ := TiltedViews.at_e Vs R1 s10 s0p (hu ▸ u0) (hv ▸ v0)
  have main : ∀ X Z : ℝ, 1 ≤ X + Z → ShowsAPDQ U V (view x (-X) 1 (-Z)) ∨ ShowsAPCQ U V (view x (-X) 1 (-Z)) → IsLocallyRupert (univ.image x) :=
    fun X Z XZ S => TiltedViews.two_views W (px := X) (pz := Z) (X := 0) (Z := 0) s (by linarith) L (S.imp_right fun h => ⟨h, by linarith⟩) XZ le_rfl le_rfl
      Sy Sv (by linarith) (by linarith) (by linarith)
  have Qp : 0 < a + G * (b - 1 - m) := by
    have e : (b * f - d * m) * (a + G * (b - 1 - m)) = a * (b * f - d * m) + (b * (1 - i) - d * (a - 1)) * (b - 1 - m) := by
      linear_combination (b - 1 - m) * hG
    exact pos_of_mul_pos_right (e ▸ Q) L0.le
  have F1 : (1 - J - c) / k < 1 := (div_lt_one k0).2 (by linarith)
  have I1 : (1 - c - k) / J < 1 := (div_lt_one J0).2 (by linarith)
  by_cases hb : b < 1 + m
  · -- the outline `0 5 3 6` next to `X = min 1 (1 / b)`
    obtain ⟨X1, X10, X11, X1b, cases⟩ : ∃ X1 : ℝ, 0 < X1 ∧ X1 ≤ 1 ∧ X1 * b ≤ 1 ∧ ((b ≤ 1 ∧ X1 = 1) ∨ (1 < b ∧ X1 * b = 1)) := by
      rcases le_or_gt b 1 with h | h
      · exact ⟨1, one_pos, le_rfl, by linarith, Or.inl ⟨h, rfl⟩⟩
      · have e : b⁻¹ * b = 1 := inv_mul_cancel₀ bb
        exact ⟨b⁻¹, inv_pos.2 b0, inv_le_one_of_one_le₀ h.le, e.le, Or.inr ⟨h, e⟩⟩
    have q1 : u - X1 - G * (1 - X1) < 0 := by
      rcases cases with ⟨-, rfl⟩ | ⟨-, e⟩
      · linarith
      · have h : (u - X1 - G * (1 - X1)) * b = -(a + G * (b - 1 - m)) := by linear_combination ub + (G - 1) * e
        exact neg_of_mul_neg_left (by rw [h]; linarith) b0.le
    have q6 : v - N * X1 - (1 - X1) < 0 := by
      rcases cases with ⟨h, rfl⟩ | ⟨h, e⟩
      · have h1 := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) v0.le
        linarith
      · have h1 : (v - N * X1 - (1 - X1)) * b = -(a - 1 - m + b) := by linear_combination vb + (1 - N) * e
        exact neg_of_mul_neg_left (by rw [h1]; linarith) b0.le
    have q2 : (1 - X1) * b < m := by
      rcases cases with ⟨-, rfl⟩ | ⟨-, e⟩
      · linarith
      · linarith
    have q5 : s0 - H * X1 - (1 - X1) < 0 := by
      have h1 := mul_le_mul_of_nonneg_left X1b (sub_pos.2 H1).le
      have h2 : (1 - H) * X1 < 1 - s0 := lt_of_mul_lt_mul_right (by linarith) b0.le
      linarith
    have w1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(u - (X1 - ε) - G * (1 - (X1 - ε))) := small (by fun_prop) (by simp only [sub_zero]; linarith)
    have w2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < m - (1 - (X1 - ε)) * b := small (by fun_prop) (by simp only [sub_zero]; linarith)
    have w5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(s0 - H * (X1 - ε) - (1 - (X1 - ε))) := small (by fun_prop) (by simp only [sub_zero]; linarith)
    have w6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(v - N * (X1 - ε) - (1 - (X1 - ε))) := small (by fun_prop) (by simp only [sub_zero]; linarith)
    have w0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < X1 - ε := small (by fun_prop) (by simpa using X10)
    obtain ⟨ε, ⟨q1, q2, q5, q6, q0⟩, (ε0 : 0 < ε)⟩ :=
      (((w1.and (w2.and (w5.and (w6.and w0))))).and self_mem_nhdsWithin).exists
    obtain ⟨X, hX⟩ : ∃ X, X = X1 - ε := ⟨_, rfl⟩
    rw [← hX] at q1 q2 q5 q6 q0
    have XX : X < 1 := by linarith
    have Xb : X * b < 1 := (mul_lt_mul_of_pos_right (by linarith : X < X1) b0).trans_le X1b
    have Z0 : 0 < 1 - X := sub_pos.2 XX
    have zr : 1 - X < m / b := (lt_div_iff₀ b0).2 (by linarith)
    have xb : X < 1 / b := (lt_div_iff₀ b0).2 Xb
    refine main X (1 - X) (by linarith) (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    exacts [view_neg Vs.u0 (by
        have h1 := mul_le_mul_of_nonneg_right R1.le q0.le
        linarith [Vs.ss]),
      view_neg Vs.u1 (by rw [← hu]; linarith),
      view_neg Vs.u2 (by linarith),
      view_pos Vs.u3 (by linarith),
      view_pos Vs.u4 (by
        have h1 := mul_lt_mul_of_pos_right F1 Z0
        linarith),
      view_neg Vs.v0 (by linarith),
      view_neg Vs.v1 (by rw [← hv]; linarith),
      view_neg Vs.v2 (by
        have e : -(-X) - 1 / b = X - 1 / b := by ring
        linarith),
      view_pos Vs.v3 (by linarith),
      view_pos Vs.v4 (by
        have h1 := mul_lt_mul_of_pos_right I1 q0
        linarith)]
  · -- the outline `0 5 2 6` next to `X = 1 / b`, `Z = 1 - 1 / b`
    have hb' : 1 + m ≤ b := not_lt.1 hb
    obtain ⟨X1, X1b⟩ : ∃ X1 : ℝ, X1 * b = 1 := ⟨b⁻¹, inv_mul_cancel₀ bb⟩
    have X10 : 0 < X1 := pos_of_mul_pos_left (X1b ▸ one_pos) b0.le
    have X11 : X1 < 1 := lt_of_mul_lt_mul_right (by linarith) b0.le
    have q1 : u - X1 - G * (1 - X1) < 0 := by
      have h : (u - X1 - G * (1 - X1)) * b = -(a + G * (b - 1 - m)) := by linear_combination ub + (G - 1) * X1b
      exact neg_of_mul_neg_left (by rw [h]; linarith) b0.le
    have q6 : v - N * X1 - (1 - X1) < 0 := by
      have h1 : (v - N * X1 - (1 - X1)) * b = -(a - 1 - m + b) := by linear_combination vb + (1 - N) * X1b
      exact neg_of_mul_neg_left (by rw [h1]; linarith) b0.le
    have q5 : s0 - H * X1 - (1 - X1) < 0 := by
      have h2 : (1 - H) * X1 < 1 - s0 := lt_of_mul_lt_mul_right (by
        have e : (1 - H) * X1 * b = 1 - H := by rw [mul_assoc, X1b, mul_one]
        linarith) b0.le
      linarith
    have q2 : m ≤ (1 - X1) * b := by linarith
    have q4 : 0 < 1 - X1 - (1 - J - c) / k * (1 - X1) := by
      have h1 := mul_lt_mul_of_pos_right F1 (sub_pos.2 X11)
      linarith
    have q9 : 0 < 1 - (1 - c - k) / J * X1 - (1 - X1) := by
      have h1 := mul_lt_mul_of_pos_right I1 X10
      linarith
    have w1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(u - (X1 + ε) - G * (1 - X1 + ε)) := small (by fun_prop) (by simp only [add_zero]; linarith)
    have w4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 - (X1 + ε) - (1 - J - c) / k * (1 - X1 + ε) := small (by fun_prop) (by simpa only [add_zero] using q4)
    have w5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(s0 - H * (X1 + ε) - (1 - X1 + ε)) := small (by fun_prop) (by simp only [add_zero]; linarith)
    have w6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(v - N * (X1 + ε) - (1 - X1 + ε)) := small (by fun_prop) (by simp only [add_zero]; linarith)
    have w9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 - (1 - c - k) / J * (X1 + ε) - (1 - X1 + ε) := small (by fun_prop) (by simpa only [add_zero] using q9)
    obtain ⟨ε, ⟨q1, q4, q5, q6, q9⟩, (ε0 : 0 < ε)⟩ :=
      (((w1.and (w4.and (w5.and (w6.and w9))))).and self_mem_nhdsWithin).exists
    have X0 : 0 < X1 + ε := by linarith
    have Z0 : 0 < 1 - X1 + ε := by linarith
    have XZ : 1 ≤ X1 + ε + (1 - X1 + ε) := by linarith
    have zr : m / b < 1 - X1 + ε := (div_lt_iff₀ b0).2 (by linarith [mul_pos ε0 b0])
    have xb : 1 / b < X1 + ε := (div_lt_iff₀ b0).2 (by linarith [mul_pos ε0 b0])
    refine main _ _ XZ (Or.inr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    exacts [view_neg Vs.u0 (by
        have h1 := mul_le_mul_of_nonneg_right R1.le X0.le
        linarith [Vs.ss]),
      view_neg Vs.u1 (by rw [← hu]; linarith),
      view_pos Vs.u2 (by linarith),
      view_pos Vs.u3 (by linarith),
      view_pos Vs.u4 (by linarith),
      view_neg Vs.v0 (by linarith),
      view_neg Vs.v1 (by rw [← hv]; linarith),
      view_pos Vs.v2 (by
        have e : -(-(X1 + ε)) - 1 / b = X1 + ε - 1 / b := by ring
        linarith),
      view_pos Vs.v3 (by linarith),
      view_pos Vs.v4 (by linarith)]

end TwoViewsOnALine

open TwoViewsOnALine StoppedWall in
theorem bipyramidWithTwoViewsOnLineLocally : BipyramidWithTwoViewsOnLineLocally := by
  intro x U V a b m i d f J c k U0 U1 U2 U3 U4 V0 V1 V2 V3 V4 hm hA hB c0 d0 iJ J1 s h0 ta L Q A
  have W : Ring x U V a b m i d f J c k := ⟨U0, U1, U2, U3, U4, V0, V1, V2, V3, V4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact two_views (W.map A) s h0 ta L Q

/-- **The corollary** with `b (1 - i) ≥ d (a - 1)` in place of the last inequality. -/
theorem bipyramidWithTwoViewsOnLineLocally_of_nonneg (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k : ℝ)
    (U0 : IsOuterNormal x {0, 1, 5} (U 0)) (U1 : IsOuterNormal x {1, 2, 5} (U 1)) (U2 : IsOuterNormal x {2, 3, 5} (U 2))
    (U3 : IsOuterNormal x {3, 4, 5} (U 3)) (U4 : IsOuterNormal x {0, 4, 5} (U 4)) (V0 : IsOuterNormal x {0, 1, 6} (V 0))
    (V1 : IsOuterNormal x {1, 2, 6} (V 1)) (V2 : IsOuterNormal x {2, 3, 6} (V 2)) (V3 : IsOuterNormal x {3, 4, 6} (V 3))
    (V4 : IsOuterNormal x {0, 4, 6} (V 4))
    (hm : x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3))
    (hA : x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3))
    (hB : x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3))
    (c0 : 0 < c) (d0 : 0 < d) (iJ : i < J) (J1 : J < 1) (s : (1 - i) * k ≤ (1 - J) * f) (h0 : 1 ≤ J + k) (ta : m ≤ a - 1)
    (L : i + f < 1 + d) (K : 0 ≤ b * (1 - i) - d * (a - 1)) (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun j => A (x j)) := by
  refine bipyramidWithTwoViewsOnLineLocally x U V a b m i d f J c k U0 U1 U2 U3 U4 V0 V1 V2 V3 V4 hm hA hB c0 d0 iJ J1 s h0 ta L ?_ A
  obtain ⟨a0, b0, m0, -, -, -, L0, -⟩ :=
    (⟨U0, U1, U2, U3, U4, V0, V1, V2, V3, V4, hm, hA, hB, c0, d0, iJ, J1⟩ : StoppedWall.Ring x U V a b m i d f J c k).pos
  have j0 : 0 < 1 - i := by linarith
  rcases le_or_gt (1 + m) b with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos a0 L0) (mul_nonneg K (by linarith))
  · -- here the inequality holds by itself: `G ≤ 1`
    have fj : 1 - i ≤ f := by
      have h1 := mul_le_mul_of_nonneg_left (by linarith : 1 - J ≤ k) j0.le
      exact le_of_mul_le_mul_left (by linarith) (sub_pos.2 J1)
    have KL : b * (1 - i) - d * (a - 1) ≤ b * f - d * m := by
      have h1 := mul_le_mul_of_nonneg_left fj b0.le
      have h2 := mul_le_mul_of_nonneg_left ta d0.le
      linarith
    have h1 := mul_le_mul_of_nonpos_right KL (by linarith : b - 1 - m ≤ 0)
    have h2 := mul_pos L0 (by linarith : 0 < a + (b - 1 - m))
    linarith

namespace TwoViewsOnALine

/-! ### A rational shape which satisfies all hypotheses -/

private noncomputable def xa : Fin 7 → ℝ³ := ![!₂[1/4, 1, 4/5], !₂[1/10, -1/2, 97/100], !₂[2/9, -4/3, 5/9], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]
private noncomputable def Ua : Fin 5 → ℝ³ := ![!₂[274/255, 1/170, 1], !₂[1, -229/914, 365/457], !₂[0, -5/12, -1], !₂[0, 0, -1], !₂[1, 1, -5/16]]
private noncomputable def Va : Fin 5 → ℝ³ := ![!₂[26/45, 1/18, 1], !₂[-41/5, -17/10, 1], !₂[-1, -1/6, 0], !₂[-1, 0, 0], !₂[-16/5, 1, 1]]

local macro "face" : tactic =>
  `(tactic| (intro i hi j; fin_cases hi <;> fin_cases j <;> simp [xa, Ua, Va, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num))

private theorem na0 : IsOuterNormal xa {0, 1, 5} (Ua 0) := by face
private theorem na1 : IsOuterNormal xa {1, 2, 5} (Ua 1) := by face
private theorem na2 : IsOuterNormal xa {2, 3, 5} (Ua 2) := by face
private theorem na3 : IsOuterNormal xa {3, 4, 5} (Ua 3) := by face
private theorem na4 : IsOuterNormal xa {0, 4, 5} (Ua 4) := by face
private theorem na5 : IsOuterNormal xa {0, 1, 6} (Va 0) := by face
private theorem na6 : IsOuterNormal xa {1, 2, 6} (Va 1) := by face
private theorem na7 : IsOuterNormal xa {2, 3, 6} (Va 2) := by face
private theorem na8 : IsOuterNormal xa {3, 4, 6} (Va 3) := by face
private theorem na9 : IsOuterNormal xa {0, 4, 6} (Va 4) := by face

example : ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (xa j)) := by
  refine bipyramidWithTwoViewsOnLineLocally xa Ua Va (9/2) 6 (5/2) (1/10) (1/2) (97/100) (1/4) 1 (4/5)
    na0 na1 na2 na3 na4 na5 na6 na7 na8 na9 ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  all_goals
    ext l
    fin_cases l <;> norm_num [xa]

end TwoViewsOnALine

end MinimalityExtra
