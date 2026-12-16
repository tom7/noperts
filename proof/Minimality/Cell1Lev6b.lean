import Minimality.Cell1Lev6
import Minimality.Type24SplitFamily

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
  Minimality.Cell1E5T Minimality.Cell1E5T6 Minimality.Cell1E9EP Minimality.Cell1Lev Minimality.Cell1Lev6

namespace Minimality.Cell1Lev6b

variable {x : Fin 7 → ℝ³}

/-- the rotated 6-rim `6-1-2-5-3-4` -/
def rim6b : ZMod 6 → Fin 7 := ![6, 1, 2, 5, 3, 4]

theorem rim6b_inj : Function.Injective rim6b := by decide
theorem rim6b_cyc : S0xCycUD s0x_S24 rim6b U6 (Finset.univ \ U6) := by decide

/-- height above the base `1 -> 2` at the perturbed view -/
theorem detH {v : Fin 7} {X Y Z : ℝ}
    (hu : x v - x 1 = X • (x 0 - x 1) + Y • (x 2 - x 1) + Z • (x 6 - x 1)) (δ : ℝ) :
    Split.det3 (x v - x 1) (x 2 - x 1) (uD x δ) = det24 x * (Z + X * (eps x - δ)) := by
  have hu2 : x 2 - x 1 = (0:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by module
  conv_lhs => arg 1; rw [hu]
  conv_lhs => arg 2; rw [hu2]
  rw [uD, capView, Minimality.Cell1E9EP.det3_frame, Minimality.Cell1E9EP.det24_eq]
  simp only [cd3]; ring

theorem ev_h (F : S0xFac 9 s0x_S24 x) {v w : Fin 7} {X Y Z X' Y' Z' : ℝ}
    (hv : x v - x 1 = X • (x 0 - x 1) + Y • (x 2 - x 1) + Z • (x 6 - x 1))
    (hw : x w - x 1 = X' • (x 0 - x 1) + Y' • (x 2 - x 1) + Z' • (x 6 - x 1))
    (hpos : 0 < Z + X * eps x) (hlt : Z + X * eps x < Z' + X' * eps x) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      |Split.det3 (x v - x 1) (x 2 - x 1) (uD x δ)| < |Split.det3 (x w - x 1) (x 2 - x 1) (uD x δ)| := by
  have hd := (T24.M4.type24OfFac F).det_ne
  have e1 := T24.Belt.ev_neg (-(Z + X * eps x)) X (by linarith)
  have e2 := T24.Belt.ev_neg ((Z + X * eps x) - (Z' + X' * eps x)) (X' - X) (by linarith)
  filter_upwards [e1, e2] with δ h1 h2
  rw [detH hv, detH hw, abs_mul, abs_mul, abs_of_pos (by nlinarith : 0 < Z + X * (eps x - δ)),
    abs_of_pos (by nlinarith : 0 < Z' + X' * (eps x - δ))]
  exact mul_lt_mul_of_pos_left (by nlinarith) (abs_pos.2 hd)

theorem lev6s_core (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hε : 0 < eps x)
    (hfac : ∀ t : Fin 9, (t ∈ U6 → 0 < ⟪F.N t, uV x⟫) ∧ (t ∉ U6 → ⟪F.N t, uV x⟫ < 0))
    (s4 : 0 < ⟪x 4 - x 1, uV x⟫) (s24 : ⟪x 4 - x 1, uV x⟫ < ⟪x 2 - x 1, uV x⟫)
    (s34 : ⟪x 4 - x 1, uV x⟫ < ⟪x 3 - x 1, uV x⟫) (s54 : ⟪x 4 - x 1, uV x⟫ < ⟪x 5 - x 1, uV x⟫)
    (h6 : 1 < oblX6 x 4 + oblX0 x 4 * eps x)
    (h3 : oblX6 x 3 + oblX0 x 3 * eps x < oblX6 x 4 + oblX0 x 4 * eps x)
    (h5 : oblX6 x 5 + oblX0 x 5 * eps x < oblX6 x 4 + oblX0 x 4 * eps x) : False := by
  have T := T24.M4.type24OfFac F
  have hz6 := z6_uV F
  have hu3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [T.rep 3]; module
  have hu4 : x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [T.rep 4]; module
  have hu5 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; module
  have hu6 : x 6 - x 1 = (0:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (1:ℝ) • (x 6 - x 1) := by module
  have p3 : 0 < oblX6 x 3 + oblX0 x 3 * eps x := by
    have := T.X6_pos (v := 3) (by decide); have := T.X0_pos (v := 3) (by decide)
    nlinarith [hε]
  have p5 : 0 < oblX6 x 5 + oblX0 x 5 * eps x := by
    have := T.X6_pos (v := 5) (by decide); have := T.X0_pos (v := 5) (by decide)
    nlinarith [hε]
  have e1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t : Fin 9,
      (t ∈ U6 → 0 < ⟪F.N t, uD x δ⟫) ∧ (t ∉ U6 → ⟪F.N t, uD x δ⟫ < 0) := by
    refine Filter.eventually_all.2 (fun t => ?_)
    by_cases ht : t ∈ U6
    · filter_upwards [ev_pos_d (x := x) (F.N t) ((hfac t).1 ht)] with δ hδ
      exact ⟨fun _ => hδ, fun h' => absurd ht h'⟩
    · filter_upwards [ev_neg_d (x := x) (F.N t) ((hfac t).2 ht)] with δ hδ
      exact ⟨fun h' => absurd h' ht, fun _ => hδ⟩
  have dd : ∀ a b : Fin 7, ⟪x a - x b, uV x⟫ = ⟪x a - x 1, uV x⟫ - ⟪x b - x 1, uV x⟫ := by
    intro a b
    have : x a - x b = (x a - x 1) - (x b - x 1) := by abel
    rw [this, inner_sub_left]
  have z11 : ⟪x 1 - x 1, uV x⟫ = 0 := by simp
  have d64 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < ⟪x 4 - x 6, uD x δ⟫ := ev_pos_d _ (by
    rw [dd, hz6]; linarith)
  have d14 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < ⟪x 4 - x 1, uD x δ⟫ := ev_pos_d _ (by linarith)
  have d24 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < ⟪x 2 - x 4, uD x δ⟫ := ev_pos_d _ (by rw [dd]; linarith)
  have d54 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < ⟪x 5 - x 4, uD x δ⟫ := ev_pos_d _ (by rw [dd]; linarith)
  have d34 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < ⟪x 3 - x 4, uD x δ⟫ := ev_pos_d _ (by rw [dd]; linarith)
  have g6 := ev_h F hu6 hu4 (by simp) (by simpa using h6)
  have g3 := ev_h F hu3 hu4 p3 h3
  have g5 := ev_h F hu5 hu4 p5 h5
  obtain ⟨δ, hδ1, hδ2, hδ3, hδ4, hδ5, hδ6, hg6, hg3, hg5, hδ0⟩ :=
    (e1.and (d64.and (d14.and (d24.and (d54.and (d34.and (g6.and (g3.and (g5.and
      (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))))))))))).exists
  have hδpos : 0 < δ := hδ0
  have z61 := uD_z6 F hδpos
  have sub : ∀ a b : Fin 7, ⟪x a - x b, uD x δ⟫ = ⟪x a, uD x δ⟫ - ⟪x b, uD x δ⟫ := by
    intro a b; rw [inner_sub_left]
  have hcell : CellAt F U6 (Finset.univ \ U6) (uD x δ) :=
    ⟨fun t ht => (hδ1 t).1 ht, fun t ht => (hδ1 t).2 (by simpa using ht)⟩
  have hcov : ∀ t : Fin 9, t ∈ U6 ∨ t ∈ (Finset.univ \ U6) := by
    intro t; by_cases ht : t ∈ U6 <;> simp [ht]
  refine T24.SF.holeLeaf_not_oc_cell F h (by norm_num) rim6b rim6b_inj hcov rim6b_cyc hcell
    (a := 1) (cc := 5) (by decide) (by decide) ?_ ⟨-1, Or.inr rfl, ?_, ?_⟩
  · intro j hj1 hj2 hj5
    have : j = 0 ∨ j = 3 ∨ j = 4 := by revert hj1 hj2 hj5; revert j; decide
    rcases this with rfl | rfl | rfl
    · exact hg6
    · exact hg5
    · exact hg3
  · intro j hj
    have : j = 2 ∨ j = 3 ∨ j = 4 := by revert hj; revert j; decide
    rcases this with rfl | rfl | rfl
    · show (-1:ℝ) * (⟪x 2, uD x δ⟫ - ⟪x 4, uD x δ⟫) < 0
      have := sub 2 4; linarith
    · show (-1:ℝ) * (⟪x 5, uD x δ⟫ - ⟪x 4, uD x δ⟫) < 0
      have := sub 5 4; linarith
    · show (-1:ℝ) * (⟪x 3, uD x δ⟫ - ⟪x 4, uD x δ⟫) < 0
      have := sub 3 4; linarith
  · intro j hj
    have : j = 0 ∨ j = 1 := by revert hj; revert j; decide
    rcases this with rfl | rfl
    · show 0 < (-1:ℝ) * (⟪x 6, uD x δ⟫ - ⟪x 4, uD x δ⟫)
      have := sub 4 6; linarith
    · show 0 < (-1:ℝ) * (⟪x 1, uD x δ⟫ - ⟪x 4, uD x δ⟫)
      have := sub 4 1; linarith


theorem pos_eps (F : S0xFac 9 s0x_S24 x) (t s : ℝ) (h : 0 < t * G22 x + s * (h12 x - h02 x)) :
    0 < t + s * eps x := by
  have hG := G22_pos F
  have : (t + s * eps x) * G22 x = t * G22 x + s * (h12 x - h02 x) := by
    rw [← Cell1LevD.eps_mul F]; ring
  have h2 : 0 < (t + s * eps x) * G22 x := by rw [this]; exact h
  exact pos_of_mul_pos_left h2 hG.le

/-- **`lev6_strip_fail`.**  Same cell as `lev6_fail`, case `z4(u5) > 0`: the 6-rim `6-1-2-5-3-4` with base `1 -> 2`,
apex `4`, `sigma = -1` closes unless one of the six rows holds: three apex-height rows
(`|h4| <= |h6|, |h3|, |h5|`, as `G22`-forms) or three arc rows `z2, z3, z5 <= z4` (as `zrow`). -/
theorem lev6_strip_fail (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hM3 : h02 x < h12 x)
    (k3 : ⟪F.N 3, uV x⟫ < 0) (k4 : ⟪F.N 4, uV x⟫ < 0) (k6 : 0 < ⟪F.N 6, uV x⟫)
    (k8 : 0 < ⟪F.N 8, uV x⟫) (hz4 : 0 < zrow x (oblX0 x 4) (oblX2 x 4)) :
    (oblX6 x 4 - 1) * G22 x + oblX0 x 4 * (h12 x - h02 x) ≤ 0 ∨
    (oblX6 x 4 - oblX6 x 3) * G22 x + (oblX0 x 4 - oblX0 x 3) * (h12 x - h02 x) ≤ 0 ∨
    (oblX6 x 4 - oblX6 x 5) * G22 x + (oblX0 x 4 - oblX0 x 5) * (h12 x - h02 x) ≤ 0 ∨
    zrow x 0 1 ≤ zrow x (oblX0 x 4) (oblX2 x 4) ∨
    zrow x (oblX0 x 3) (oblX2 x 3) ≤ zrow x (oblX0 x 4) (oblX2 x 4) ∨
    zrow x (oblX0 x 5) (oblX2 x 5) ≤ zrow x (oblX0 x 4) (oblX2 x 4) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨g6, g3, g5, a2, a3, a5⟩ := hcon
  have T := T24.M4.type24OfFac F
  have hε := eps_pos F hM3
  have hG := G22_pos F
  obtain ⟨n0, n1, n2, n5, n7⟩ := facets_auto F h hε
  have hu2 : x 2 - x 1 = (0:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by module
  have hu3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [T.rep 3]; module
  have hu4 : x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [T.rep 4]; module
  have hu5 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; module
  have s4 := (inner_pos_of_zrow F hu4).1.1 hz4
  have lt_of : ∀ {v w : Fin 7} {X Y Z X' Y' Z' : ℝ},
      x v - x 1 = X • (x 0 - x 1) + Y • (x 2 - x 1) + Z • (x 6 - x 1) →
      x w - x 1 = X' • (x 0 - x 1) + Y' • (x 2 - x 1) + Z' • (x 6 - x 1) →
      zrow x X' Y' < zrow x X Y → ⟪x w - x 1, uV x⟫ < ⟪x v - x 1, uV x⟫ := by
    intro v w X Y Z X' Y' Z' hv hw hlt
    have e1 := inner_uV F hv
    have e2 := inner_uV F hw
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_right hc hG.le
    linarith
  have s24 := lt_of hu2 hu4 a2
  have s34 := lt_of hu3 hu4 a3
  have s54 := lt_of hu5 hu4 a5
  exact lev6s_core F h hε (hfac_of F n0 n1 n2 k3 k4 n5 k6 n7 k8) s4 s24 s34 s54
    (by have := pos_eps F (oblX6 x 4 - 1) (oblX0 x 4) g6; linarith)
    (by have := pos_eps F _ _ g3; linarith)
    (by have := pos_eps F _ _ g5; linarith)

/-! ### Discharges -/

/-- pure form of the three arc rows: with `Cy, Cx > 0`, `a > 0`, `z4 = b Cy - a Cx > 0`:
`z_j - z4 = (q-b) Cy - (p-a) Cx > 0` when (`p <= a`, `b < q`) or (`a <= p`, `b p < a q`). -/
theorem arc_pos (Cy Cx a b p q : ℝ) (hCy : 0 < Cy) (hCx : 0 < Cx) (ha : 0 < a)
    (hz : 0 < b * Cy - a * Cx) (h : (p ≤ a ∧ b < q) ∨ (a ≤ p ∧ b * p < a * q)) :
    b * Cy - a * Cx < q * Cy - p * Cx := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · nlinarith [mul_pos (sub_pos.2 h2) hCy, mul_nonneg (sub_nonneg.2 h1) hCx.le]
  · have h3 : 0 < a * ((q * Cy - p * Cx) - (b * Cy - a * Cx)) := by
      nlinarith [mul_nonneg (sub_nonneg.2 h1) hz.le, mul_pos (sub_pos.2 h2) hCy]
    exact sub_pos.1 (pos_of_mul_pos_right h3 ha.le)

/-- `z2 > z4`: `(1-b) Cy + a Cx > 0` (needs `b <= 1`, `a > 0`). -/
theorem arc2 (F : S0xFac 9 s0x_S24 x) (h01n : 0 ≤ h01 x) (h02n : 0 ≤ h02 x) (hM3 : h02 x < h12 x)
    {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1) : zrow x a b < zrow x 0 1 := by
  have := R3_id (x := x) 0 1 a b
  have h1 := Cy_pos F h01n h02n hM3
  have h2 := Cx_pos F h01n h02n hM3.le
  nlinarith [mul_nonneg (sub_nonneg.2 hb) h1.le, mul_pos ha h2]

/-- `z3 > z4`, `z5 > z4` in `zrow` form. -/
theorem arc_zrow (F : S0xFac 9 s0x_S24 x) (h01n : 0 ≤ h01 x) (h02n : 0 ≤ h02 x) (hM3 : h02 x < h12 x)
    {a b p q : ℝ} (ha : 0 < a) (hz : 0 < zrow x a b)
    (h : (p ≤ a ∧ b < q) ∨ (a ≤ p ∧ b * p < a * q)) : zrow x a b < zrow x p q := by
  have e1 : zrow x a b = b * Cy x - a * Cx x := by unfold zrow Cy Cx; ring
  have e2 : zrow x p q = q * Cy x - p * Cx x := by unfold zrow Cy Cx; ring
  rw [e1] at hz ⊢; rw [e2]
  exact arc_pos _ _ a b p q (Cy_pos F h01n h02n hM3) (Cx_pos F h01n h02n hM3.le) ha hz h

/-- height rows: `0 < (c-r) G + (a-p) D` where `D = h12-h02`, given `e D < f G` (`e > 0`) and
(`p <= a`, `r < c`) or (`a < p`, `f (p-a) <= e (c-r)`). -/
theorem height_pos (G D a c p r e f : ℝ) (hG : 0 < G) (hD : 0 < D) (he : 0 < e) (hE : e * D < f * G)
    (h : (p ≤ a ∧ r < c) ∨ (a < p ∧ f * (p - a) ≤ e * (c - r))) :
    0 < (c - r) * G + (a - p) * D := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · nlinarith [mul_pos (sub_pos.2 h2) hG, mul_nonneg (sub_nonneg.2 h1) hD.le]
  · have : 0 < e * ((c - r) * G + (a - p) * D) := by
      nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 hE), mul_nonneg hG.le (sub_nonneg.2 h2)]
    exact pos_of_mul_pos_right this he.le

/-- `|h4| > |h6|` : `(c-1) G + a D > 0` for `c >= 1`, `a > 0`. -/
theorem height6 (G D a c : ℝ) (hG : 0 < G) (hD : 0 < D) (ha : 0 < a) (hc : 1 ≤ c) :
    0 < (c - 1) * G + a * D := by
  nlinarith [mul_nonneg (sub_nonneg.2 hc) hG.le, mul_pos ha hD]

end Minimality.Cell1Lev6b
