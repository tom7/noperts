import Minimality.Cell1Dual

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
  Minimality.Cell1E5T Minimality.Cell1E9EP Minimality.Cell1E9EP2 Minimality.Cell1E9EP3 Minimality.Cell1Dual

namespace Minimality.Cell1E9EP4

variable {x : Fin 7 → ℝ³}

/-- the tilted view `(1, o3 - z* - γ ε, z* + ε)` -/
noncomputable def Wg (x : Fin 7 → ℝ³) (γ ε : ℝ) : ℝ³ :=
  capView x 1 (omega3 x - Zs x - γ * ε) (Zs x + ε)

theorem Wg_eq (γ ε : ℝ) : Wg x γ ε = Wt x ε - (γ * ε) • (x 2 - x 1) := by
  simp only [Wg, Wt, capView]; module

theorem inner_Wg (y : ℝ³) (γ ε : ℝ) :
    ⟪y, Wg x γ ε⟫ = ⟪y, Wb x⟫ + ε * (⟪y, x 6 - x 1⟫ - γ * ⟪y, x 2 - x 1⟫) := by
  rw [Wg_eq, inner_sub_right, inner_Wt, real_inner_smul_right]; ring

theorem ev_pos_G (y : ℝ³) (γ : ℝ) (h : 0 < ⟪y, Wb x⟫) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪y, Wg x γ ε⟫ := by
  filter_upwards [ev_pos_aff _ (⟪y, x 6 - x 1⟫ - γ * ⟪y, x 2 - x 1⟫) h] with ε hε
  rw [inner_Wg]; exact hε

theorem ev_neg_G (y : ℝ³) (γ : ℝ) (h : ⟪y, Wb x⟫ < 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ⟪y, Wg x γ ε⟫ < 0 := by
  filter_upwards [ev_pos_aff (-⟪y, Wb x⟫) (-(⟪y, x 6 - x 1⟫ - γ * ⟪y, x 2 - x 1⟫)) (by linarith)]
    with ε hε
  rw [inner_Wg]; linarith

theorem crO_tilt_g (x : Fin 7 → ℝ³) (γ ε : ℝ) (A B m : Fin 7) :
    crO x 1 (omega3 x - Zs x - γ * ε) (Zs x + ε) A B m =
      crB x A B m + ε * (crO x 0 0 1 A B m - γ * crO x 0 1 0 A B m) := by
  simp only [crB, crO, cr, crimF, cd3]; ring

/-- depth of `x 0 - x 2` along the tilt -/
theorem z20_g (hD : 0 < Dd x) (γ ε : ℝ) :
    ⟪x 0 - x 2, Wg x γ ε⟫ = ε * ((h12 x - h02 x) + γ * (h01 x + G11 x)) := by
  have h1 : ⟪x 0 - x 2, x 2 - x 1⟫ = -h01 x - G11 x := by
    have : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
    rw [this, inner_sub_left]; simp only [h01, G11]; ring
  rw [Wg_eq, inner_sub_right, (z20 hD).2, real_inner_smul_right, h1]; ring

/-- choice of `γ ∈ (0,1)`. -/
theorem pick_gamma {d K : ℝ} (h : 0 < d ∨ 0 < d + K) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < d + γ * K := by
  have hK : 0 ≤ |K| := abs_nonneg K
  rcases h with h | h
  · refine ⟨min (1/2) (d / (2 * (|K| + 1))), lt_min (by norm_num) (by positivity),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
    have hm : min (1/2 : ℝ) (d / (2 * (|K| + 1))) ≤ d / (2 * (|K| + 1)) := min_le_right _ _
    have hm0 : 0 < min (1/2 : ℝ) (d / (2 * (|K| + 1))) := lt_min (by norm_num) (by positivity)
    have h2 : d / (2 * (|K| + 1)) * (2 * (|K| + 1)) = d := div_mul_cancel₀ _ (by positivity)
    have hk : -|K| ≤ K := neg_abs_le K
    nlinarith [mul_le_mul_of_nonneg_right hm (by positivity : (0:ℝ) ≤ 2 * (|K| + 1)),
      mul_nonneg hm0.le (by linarith : 0 ≤ K + |K|)]
  · refine ⟨1 - min (1/2) (((d + K)) / (2 * (|K| + 1))),
      by have := min_le_left (1/2 : ℝ) ((d + K) / (2 * (|K| + 1))); linarith,
      by have := lt_min (by norm_num : (0:ℝ) < 1/2) (by positivity : 0 < (d + K) / (2 * (|K| + 1)))
         linarith, ?_⟩
    have hm : min (1/2 : ℝ) ((d + K) / (2 * (|K| + 1))) ≤ (d + K) / (2 * (|K| + 1)) := min_le_right _ _
    have hm0 : 0 < min (1/2 : ℝ) ((d + K) / (2 * (|K| + 1))) := lt_min (by norm_num) (by positivity)
    have h2 : (d + K) / (2 * (|K| + 1)) * (2 * (|K| + 1)) = d + K := div_mul_cancel₀ _ (by positivity)
    have hk : K ≤ |K| := le_abs_self K
    nlinarith [mul_le_mul_of_nonneg_right hm (by positivity : (0:ℝ) ≤ 2 * (|K| + 1)),
      mul_nonneg hm0.le (by linarith : 0 ≤ |K| - K)]

set_option maxHeartbeats 1000000 in
/-- generalization of `e9pep_fail5_gen`: tilt direction `(0, -γ, 1)`, `0 < γ < 1`,
needs `0 < (h12 - h02) + γ (h01 + G11)`. -/
theorem e9pep_fail5_genG (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hD : 0 < Dd x)
    (h9pa : 0 ≤ F1a x) {γ : ℝ} (hγ1 : γ < 1)
    (hM : 0 < (h12 x - h02 x) + γ * (h01 x + G11 x)) (hr3 : oblX6 x 3 < 1)
    (hD8 : oblX0 x 3 * oblX2 x 4 - oblX2 x 3 * oblX0 x 4 < 0)
    (r1 : 0 < crow x 6 4 0) (r2 : crow x 0 2 5 < 0)
    (k3 : 0 < ⟪F.N 3, Wb x⟫) (k6 : 0 < ⟪F.N 6, Wb x⟫) :
    ⟪x 4, Wb x⟫ ≤ ⟪x 0, Wb x⟫ ∨ ⟪x 5, Wb x⟫ ≤ ⟪x 0, Wb x⟫ ∨ ⟪x 0, Wb x⟫ ≤ ⟪x 6, Wb x⟫ ∨
      |crB x 6 4 2| ≤ |crB x 6 4 5| ∨ |crB x 6 4 2| ≤ |crB x 6 4 0| := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c40, c50, c06, c25, c20⟩ := hcon
  have T := T24.M4.type24OfFac F
  have hC : T24.CbarIn x := h.1
  obtain ⟨ho3, hb, hp3, hac, h236, hw⟩ := ctx F hC
  have hZ0 : 0 ≤ Zs x := div_nonneg h9pa hD.le
  have q0 : 0 < crB x 6 4 0 := crB_pos hD r1
  have q0v : crB x 6 4 0 = (omega3 x - Zs x) * (oblX0 x 4 + oblX6 x 4 - 1) - oblX2 x 4 * (1 + Zs x) :=
    v640 _ _ _ _ _ _ _ _ _ _ _
  have hOZ : 0 < omega3 x - Zs x := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.2 hc) hac.le, mul_nonneg hb.le hZ0]
  have r6 : 0 < crow x 6 4 3 := SideAWire.C6b_pos x hw hp3 hr3 h236 hD h9pa
  have N2b := n2_base F hD r2
  have N4b : ⟪F.N 4, Wb x⟫ < 0 := facet046_neg_of_V2 F 1 (omega3 x - Zs x) (Zs x) q0
  have N8b := n8_base F hD hD8 r6 (Wb x) rfl
  obtain ⟨z0e, z0t⟩ := z20 hD
  have z20' : ⟪x 2, Wb x⟫ = ⟪x 0, Wb x⟫ := by
    rw [Wt_zero, inner_sub_left] at z0e; linarith
  have e2 := ev_neg_G (x := x) (F.N 2) γ N2b
  have e3 := ev_pos_G (x := x) (F.N 3) γ k3
  have e4 := ev_neg_G (x := x) (F.N 4) γ N4b
  have e6 := ev_pos_G (x := x) (F.N 6) γ k6
  have e8 := ev_pos_G (x := x) (F.N 8) γ N8b
  have g4 := ev_pos_G (x := x) (x 4 - x 2) γ (by rw [inner_sub_left]; linarith)
  have g5 := ev_pos_G (x := x) (x 5 - x 2) γ (by rw [inner_sub_left]; linarith)
  have g6 := ev_neg_G (x := x) (x 6 - x 2) γ (by rw [inner_sub_left]; linarith)
  have hOZ' := ev_pos_aff (omega3 x - Zs x) (-γ) hOZ
  have a0 : ∀ᶠ ε : ℝ in 𝓝[>] 0, |crO x 1 (omega3 x - Zs x - γ * ε) (Zs x + ε) 6 4 0| <
      |crO x 1 (omega3 x - Zs x - γ * ε) (Zs x + ε) 6 4 2| := by
    filter_upwards [ev_abs_lt' (crB x 6 4 0) (crO x 0 0 1 6 4 0 - γ * crO x 0 1 0 6 4 0) (crB x 6 4 2)
      (crO x 0 0 1 6 4 2 - γ * crO x 0 1 0 6 4 2) c20] with ε hε
    rw [crO_tilt_g, crO_tilt_g]; exact hε
  have a5 : ∀ᶠ ε : ℝ in 𝓝[>] 0, |crO x 1 (omega3 x - Zs x - γ * ε) (Zs x + ε) 6 4 5| <
      |crO x 1 (omega3 x - Zs x - γ * ε) (Zs x + ε) 6 4 2| := by
    filter_upwards [ev_abs_lt' (crB x 6 4 5) (crO x 0 0 1 6 4 5 - γ * crO x 0 1 0 6 4 5) (crB x 6 4 2)
      (crO x 0 0 1 6 4 2 - γ * crO x 0 1 0 6 4 2) c25] with ε hε
    rw [crO_tilt_g, crO_tilt_g]; exact hε
  obtain ⟨ε, hε2, hε3, hε4, hε6, hε8, hg4, hg5, hg6, ha0, ha5, hεO, hε0⟩ :=
    (e2.and (e3.and (e4.and (e6.and (e8.and (g4.and (g5.and (g6.and (a0.and (a5.and (hOZ'.and
      (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))))))))))))).exists
  have hε : 0 < ε := hε0
  have hZε : 0 < Zs x + ε := by linarith
  have hOε : 0 < omega3 x - Zs x - γ * ε := by linarith
  have n0 := n0_W F 1 (omega3 x - Zs x - γ * ε) (Zs x + ε) hZε
  have n1 := n1_W F 1 (omega3 x - Zs x - γ * ε) (Zs x + ε) hOε
  have n5 := n5_W F 1 (omega3 x - Zs x - γ * ε) (Zs x + ε) one_pos
  have n7 : 0 < ⟪F.N 7, Wg x γ ε⟫ := by
    show 0 < ⟪F.N 7, capView x 1 (omega3 x - Zs x - γ * ε) (Zs x + ε)⟫
    rw [n7_W]
    nlinarith [mul_pos (mul_pos hε (sub_pos.2 hγ1)) (neg_pos.2 (F.neg 7 1 (by decide)))]
  have hcell := cell5 F (Wg x γ ε) n0 n1 hε2 hε3 hε4 n5 hε6 n7 hε8
  have hcov : ∀ t : Fin 9, t ∈ U5 ∨ t ∈ (Finset.univ \ U5) := by
    intro t; by_cases ht : t ∈ U5 <;> simp [ht]
  have hdet : ∀ m : Fin 7, Split.det3 (x m - x 6) (x 4 - x 6) (Wg x γ ε) =
      -(det24 x * crO x 1 (omega3 x - Zs x - γ * ε) (Zs x + ε) 6 4 m) := by
    intro m
    rw [Split.det3_eq_minimality, Minimality.det3_swap, ← Split.det3_eq_minimality]
    have := det_crO F 6 4 m 1 (omega3 x - Zs x - γ * ε) (Zs x + ε)
    unfold Wg; rw [this]
  have hdpos : 0 < |det24 x| := abs_pos.2 T.det_ne
  have hsub : ∀ a b : Fin 7, ⟪x a, Wg x γ ε⟫ - ⟪x b, Wg x γ ε⟫ = ⟪x a - x b, Wg x γ ε⟫ := by
    intro a b; rw [inner_sub_left]
  have hz02 : 0 < ⟪x 0, Wg x γ ε⟫ - ⟪x 2, Wg x γ ε⟫ := by
    rw [hsub, z20_g hD]; exact mul_pos hε hM
  refine T24.SF.holeLeaf_not_oc_cell F h (by norm_num) rim5 rim5_inj hcov rim5_cyc hcell
    (a := 3) (cc := 2) (by decide) (by decide) ?_ ⟨-1, Or.inr rfl, ?_, ?_⟩
  · intro j hj1 hj2 hj5
    have : j = 0 ∨ j = 1 := by revert hj1 hj2 hj5; revert j; decide
    rcases this with rfl | rfl
    · show |Split.det3 (x 0 - x 6) (x 4 - x 6) (Wg x γ ε)| < |Split.det3 (x 2 - x 6) (x 4 - x 6) (Wg x γ ε)|
      rw [hdet, hdet, abs_neg, abs_neg, abs_mul, abs_mul]
      exact mul_lt_mul_of_pos_left ha0 hdpos
    · show |Split.det3 (x 5 - x 6) (x 4 - x 6) (Wg x γ ε)| < |Split.det3 (x 2 - x 6) (x 4 - x 6) (Wg x γ ε)|
      rw [hdet, hdet, abs_neg, abs_neg, abs_mul, abs_mul]
      exact mul_lt_mul_of_pos_left ha5 hdpos
  · intro j hj
    have : j = 4 ∨ j = 0 ∨ j = 1 := by revert hj; revert j; decide
    rcases this with rfl | rfl | rfl
    · show (-1:ℝ) * (⟪x 4, Wg x γ ε⟫ - ⟪x 2, Wg x γ ε⟫) < 0
      have := hsub 4 2; linarith
    · show (-1:ℝ) * (⟪x 0, Wg x γ ε⟫ - ⟪x 2, Wg x γ ε⟫) < 0
      linarith
    · show (-1:ℝ) * (⟪x 5, Wg x γ ε⟫ - ⟪x 2, Wg x γ ε⟫) < 0
      have := hsub 5 2; linarith
  · intro j hj
    have : j = 3 := by revert hj; revert j; decide
    subst this
    show 0 < (-1:ℝ) * (⟪x 6, Wg x γ ε⟫ - ⟪x 2, Wg x γ ε⟫)
    have := hsub 6 2; linarith

/-- **e9pep_fail5_M1.**  `e9pep_fail5'` with `h02 < h12` replaced by `h02 - h12 < G11 + h01` OR `h02 < h12`
(the true condition: `h12 - h02 > 0` or `(h12 - h02) + (h01 + G11) > 0`, i.e. the max over `γ ∈ [0,1]`). -/
theorem e9pep_fail5_M1 (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hD : 0 < Dd x)
    (h9pa : 0 ≤ F1a x) (hM : h02 x < h12 x ∨ h02 x - h12 x < G11 x + h01 x)
    (hq : oblX2 x 3 < 1) (hr3 : oblX6 x 3 < 1) (hc : oblX6 x 4 ≤ 1)
    (r1 : 0 < crow x 6 4 0) (r2 : crow x 0 2 5 < 0) :
    ⟪x 4, Wb x⟫ ≤ ⟪x 0, Wb x⟫ ∨ ⟪x 5, Wb x⟫ ≤ ⟪x 0, Wb x⟫ ∨ ⟪x 0, Wb x⟫ ≤ ⟪x 6, Wb x⟫ ∨
      |crB x 6 4 2| ≤ |crB x 6 4 5| := by
  have hC : T24.CbarIn x := h.1
  obtain ⟨ho3, hb, hp3, hac, h236, hw⟩ := ctx F hC
  obtain ⟨hz0, hz1⟩ := zs_lt F h hD h9pa r1
  obtain ⟨γ, hγ0, hγ1, hγM⟩ := pick_gamma (d := h12 x - h02 x) (K := h01 x + G11 x)
    (by rcases hM with hM | hM
        · left; linarith
        · right; linarith)
  have hd := h20_dead F h hD r2 hc
  have q0 : 0 < crB x 6 4 0 := crB_pos hD r1
  rcases e9pep_fail5_genG F h hD h9pa hγ1 hγM hr3 (DomSigns.D8_neg F) r1 r2
    (facet3_auto F hq hr3 ho3 hw hz0 hz1.le) (facet6_auto F hq ho3 hw hz0 hz1.le)
    with h1 | h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr h1))
  · rw [abs_of_pos q0, abs_of_pos (q0.trans hd)] at h1; linarith

end Minimality.Cell1E9EP4
