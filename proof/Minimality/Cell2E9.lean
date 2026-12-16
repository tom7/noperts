module

public import Minimality.Type24BeltCell
public import Minimality.Type24HoleAtlas
public import Minimality.Cell0234
public import Minimality.E1Endpoint

@[expose] public section

/-!
# c2e9: the E9' vertex view `b' = capView x 1 ω3 0` with the 4-rim `0-2-3-4`

`Cell1Wire.e9p_fail` (Cell 1, `X6(3) < 1`) uses the 4-rim `0-2-6-4` at `b'`.  At the Cell-2 point
`ht380/cls/cand1` (`r > 1`) the lex cell of `b'` is `0-2-3-4` (up facets `025, 0345, 235`), reached by the
tilt `b' + δ (e6 - 2 e2)` (facets `012`, `236` go down).  If the four other facet signs at `b'` are those of
that cell, the 4-rim depths at `b'` form a crown (else a closed lex cell, `LexAny`).
-/

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC

namespace Minimality.C2E9

variable {x : Fin 7 → ℝ³}

/-- the E9' vertex view `b' = (1, ω3, 0)` -/
noncomputable def bE9 (x : Fin 7 → ℝ³) : ℝ³ := capView x 1 (omega3 x) 0
/-- the tilt direction `e6 - 2 e2` -/
noncomputable def vT (x : Fin 7 → ℝ³) : ℝ³ := capView x 0 (-2) 1
/-- the tilted view `b' + δ (e6 - 2 e2)` -/
noncomputable def wT (x : Fin 7 → ℝ³) (δ : ℝ) : ℝ³ := capView x 1 (omega3 x - 2 * δ) δ

theorem inner_wT (y : ℝ³) (δ : ℝ) : ⟪y, wT x δ⟫ = ⟪y, bE9 x⟫ + ⟪y, vT x⟫ * δ := by
  simp only [wT, bE9, vT, capView, inner_add_right, real_inner_smul_right]; ring

theorem c0234_inj : Function.Injective Cell0234.c0234 := by decide

theorem n0_b (F : S0xFac 9 s0x_S24 x) : ⟪F.N 0, bE9 x⟫ = 0 := by
  rw [bE9, Belt.inner_cap, F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]; ring

theorem n0_v (F : S0xFac 9 s0x_S24 x) : ⟪F.N 0, vT x⟫ < 0 := by
  rw [vT, Belt.inner_cap, F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
  linarith [F.neg 0 6 (by decide)]

theorem n7_b (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, bE9 x⟫ = 0 := by
  rw [bE9, Belt.inner_cap, Belt.f7_rel F, F.zero 7 2 (by decide)]; ring

theorem n7_v (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, vT x⟫ < 0 := by
  rw [vT, Belt.inner_cap, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
  linarith [F.neg 7 1 (by decide)]

theorem n1_b (F : S0xFac 9 s0x_S24 x) (h3 : 0 < omega3 x) : ⟪F.N 1, bE9 x⟫ < 0 := by
  rw [bE9, Belt.inner_cap, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
  nlinarith [mul_neg_of_pos_of_neg h3 (F.neg 1 2 (by decide))]

theorem n2_b (F : S0xFac 9 s0x_S24 x) (h3 : 0 < omega3 x) : 0 < ⟪F.N 2, bE9 x⟫ := by
  rw [bE9, Belt.inner_cap, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]
  nlinarith [mul_pos h3 (neg_pos.2 (F.neg 2 1 (by decide))), F.neg 2 1 (by decide)]

theorem n5_b (F : S0xFac 9 s0x_S24 x) : ⟪F.N 5, bE9 x⟫ < 0 := by
  rw [bE9, Belt.inner_cap, F.zero 5 1 (by decide), F.zero 5 2 (by decide)]
  linarith [F.neg 5 0 (by decide)]

/-- the closed cell `0234` at `b'` -/
theorem cellLe_b (F : S0xFac 9 s0x_S24 x) (h3 : 0 < omega3 x)
    (k3 : 0 < ⟪F.N 3, bE9 x⟫) (k4 : ⟪F.N 4, bE9 x⟫ < 0) (k6 : 0 < ⟪F.N 6, bE9 x⟫)
    (k8 : ⟪F.N 8, bE9 x⟫ < 0) : CellLe F Cell0234.U0234 Cell0234.Dn0234 (bE9 x) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have : t = 2 ∨ t = 3 ∨ t = 6 := by revert ht; revert t; decide
    rcases this with rfl | rfl | rfl
    · exact (n2_b F h3).le
    · exact k3.le
    · exact k6.le
  · have : t = 0 ∨ t = 1 ∨ t = 4 ∨ t = 5 ∨ t = 7 ∨ t = 8 := by revert ht; revert t; decide
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (n0_b F).le
    · exact (n1_b F h3).le
    · exact k4.le
    · exact (n5_b F).le
    · exact (n7_b F).le
    · exact k8.le

/-- the open cell `0234` near `b'` -/
theorem cellAt_w (F : S0xFac 9 s0x_S24 x) (h3 : 0 < omega3 x)
    (k3 : 0 < ⟪F.N 3, bE9 x⟫) (k4 : ⟪F.N 4, bE9 x⟫ < 0) (k6 : 0 < ⟪F.N 6, bE9 x⟫)
    (k8 : ⟪F.N 8, bE9 x⟫ < 0) : ∃ δ : ℝ, CellAt F Cell0234.U0234 Cell0234.Dn0234 (wT x δ) := by
  have ep : ∀ t : Fin 9, 0 < ⟪F.N t, bE9 x⟫ → ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < ⟪F.N t, wT x δ⟫ :=
    fun t h => (Belt.ev_pos _ ⟪F.N t, vT x⟫ h).mono (fun δ hδ => by rw [inner_wT]; exact hδ)
  have en : ∀ t : Fin 9, ⟪F.N t, bE9 x⟫ < 0 → ∀ᶠ δ : ℝ in 𝓝[>] 0, ⟪F.N t, wT x δ⟫ < 0 :=
    fun t h => (Belt.ev_neg _ ⟪F.N t, vT x⟫ h).mono (fun δ hδ => by rw [inner_wT]; exact hδ)
  obtain ⟨δ, e2, e3, e6, e1, e4, e5, e8, hδ⟩ :=
    ((ep 2 (n2_b F h3)).and ((ep 3 k3).and ((ep 6 k6).and ((en 1 (n1_b F h3)).and ((en 4 k4).and
      ((en 5 (n5_b F)).and ((en 8 k8).and Belt.ev_gt0))))))).exists
  have e0 : ⟪F.N 0, wT x δ⟫ < 0 := by
    rw [inner_wT, n0_b F]; nlinarith [n0_v F]
  have e7 : ⟪F.N 7, wT x δ⟫ < 0 := by
    rw [inner_wT, n7_b F]; nlinarith [n7_v F]
  refine ⟨δ, fun t ht => ?_, fun t ht => ?_⟩
  · have : t = 2 ∨ t = 3 ∨ t = 6 := by revert ht; revert t; decide
    rcases this with rfl | rfl | rfl <;> assumption
  · have : t = 0 ∨ t = 1 ∨ t = 4 ∨ t = 5 ∨ t = 7 ∨ t = 8 := by revert ht; revert t; decide
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- **c2e9 (E9' vertex view, rim `0-2-3-4`).**  No lex closed cell + `ω3 > 0` + the facet signs
`0345 > 0`, `046 < 0`, `235 > 0`, `346 < 0` at `b' = capView x 1 ω3 0`: the 4-rim `0-2-3-4` depths at `b'`
are a crown (`z2, z4 ≤ z0, z3` or `z0, z3 ≤ z2, z4`). -/
theorem e9p0234_fail (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (h3 : 0 < omega3 x)
    (k3 : 0 < ⟪F.N 3, bE9 x⟫) (k4 : ⟪F.N 4, bE9 x⟫ < 0) (k6 : 0 < ⟪F.N 6, bE9 x⟫)
    (k8 : ⟪F.N 8, bE9 x⟫ < 0) :
    (⟪x 2, bE9 x⟫ ≤ ⟪x 0, bE9 x⟫ ∧ ⟪x 2, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫ ∧
      ⟪x 4, bE9 x⟫ ≤ ⟪x 0, bE9 x⟫ ∧ ⟪x 4, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫) ∨
    (⟪x 0, bE9 x⟫ ≤ ⟪x 2, bE9 x⟫ ∧ ⟪x 0, bE9 x⟫ ≤ ⟪x 4, bE9 x⟫ ∧
      ⟪x 3, bE9 x⟫ ≤ ⟪x 2, bE9 x⟫ ∧ ⟪x 3, bE9 x⟫ ≤ ⟪x 4, bE9 x⟫) := by
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨δ, ha⟩ := cellAt_w F h3 k3 k4 k6 k8
  have hR : RobUni (fun i => ⟪x (Cell0234.c0234 i), bE9 x⟫) :=
    E1Endpoint.robUni_four_of_pairs (by simpa [Cell0234.c0234] using hcon.1)
      (by simpa [Cell0234.c0234] using hcon.2)
  exact hL (Atlas.closedCell_lexAny (by norm_num) F c0234_inj Cell0234.cyc0234 ha
    (cellLe_b F h3 k3 k4 k6 k8) hR)

/-- `HoleLeaf` form. -/
theorem e9p0234_fail_hl (F : S0xFac 9 s0x_S24 x) (h : HoleLeaf x F) (h3 : 0 < omega3 x)
    (k3 : 0 < ⟪F.N 3, bE9 x⟫) (k4 : ⟪F.N 4, bE9 x⟫ < 0) (k6 : 0 < ⟪F.N 6, bE9 x⟫)
    (k8 : ⟪F.N 8, bE9 x⟫ < 0) :
    (⟪x 2, bE9 x⟫ ≤ ⟪x 0, bE9 x⟫ ∧ ⟪x 2, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫ ∧
      ⟪x 4, bE9 x⟫ ≤ ⟪x 0, bE9 x⟫ ∧ ⟪x 4, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫) ∨
    (⟪x 0, bE9 x⟫ ≤ ⟪x 2, bE9 x⟫ ∧ ⟪x 0, bE9 x⟫ ≤ ⟪x 4, bE9 x⟫ ∧
      ⟪x 3, bE9 x⟫ ≤ ⟪x 2, bE9 x⟫ ∧ ⟪x 3, bE9 x⟫ ≤ ⟪x 4, bE9 x⟫) :=
  e9p0234_fail F h.2.2.2.1 h3 k3 k4 k6 k8

/-! ### Cell 2 (`X6(3) > 1`): three of the four facet hypotheses are automatic -/

/-- `p * <N_t, b'> = (1 - r)(f3 - f2) + r (f3 - f6)` (the E9' base lies in facet `236`). -/
theorem p_nb (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    oblX0 x 3 * ⟪F.N t, bE9 x⟫ = (1 - oblX6 x 3) * (F.f t (x 3) - F.f t (x 2)) +
      oblX6 x 3 * (F.f t (x 3) - F.f t (x 6)) := by
  have T := T24.M4.type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hw : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  have ev := T24.M4.fac_eval F t 3
  rw [bE9, Belt.inner_cap]
  linear_combination -ev + (F.f t (x 2) - F.f t (x 1)) * hw

theorem omega3_pos_of_r (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) : 0 < omega3 x := by
  have T := T24.M4.type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hb3 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  unfold omega3; exact div_pos (by linarith) ha3

theorem k4_of_r (F : S0xFac 9 s0x_S24 x) (hr : 1 ≤ oblX6 x 3) : ⟪F.N 4, bE9 x⟫ < 0 := by
  have T := T24.M4.type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have e := p_nb F 4
  rw [F.zero 4 6 (by decide)] at e
  have h2 := F.neg 4 2 (by decide)
  have h3 := F.neg 4 3 (by decide)
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg ha3.le hc, mul_nonneg (sub_nonneg.2 hr) (neg_nonneg.2 h2.le)]

theorem k6_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 6, bE9 x⟫ := by
  have T := T24.M4.type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hr3 : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have e := p_nb F 6
  rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e
  have h6 := F.neg 6 6 (by decide)
  by_contra hc; push Not at hc
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ha3.le hc, mul_pos hr3 (neg_pos.2 h6)]

theorem k8_of_r (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) : ⟪F.N 8, bE9 x⟫ < 0 := by
  have T := T24.M4.type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have e := p_nb F 8
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e
  have h2 := F.neg 8 2 (by decide)
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg ha3.le hc, mul_pos (sub_pos.2 hr) (neg_pos.2 h2)]

/-- **c2e9, Cell-2 form.**  No lex closed cell, `X6(3) > 1` and `0345` up at `b'`
(`(r - 1) f3(x2) > r f3(x6)`): the 4-rim `0-2-3-4` depths at `b' = capView x 1 ω3 0` are a crown. -/
theorem e9p0234_fail_r (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (hr : 1 < oblX6 x 3)
    (k3 : 0 < ⟪F.N 3, bE9 x⟫) :
    (⟪x 2, bE9 x⟫ ≤ ⟪x 0, bE9 x⟫ ∧ ⟪x 2, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫ ∧
      ⟪x 4, bE9 x⟫ ≤ ⟪x 0, bE9 x⟫ ∧ ⟪x 4, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫) ∨
    (⟪x 0, bE9 x⟫ ≤ ⟪x 2, bE9 x⟫ ∧ ⟪x 0, bE9 x⟫ ≤ ⟪x 4, bE9 x⟫ ∧
      ⟪x 3, bE9 x⟫ ≤ ⟪x 2, bE9 x⟫ ∧ ⟪x 3, bE9 x⟫ ≤ ⟪x 4, bE9 x⟫) :=
  e9p0234_fail F hL (omega3_pos_of_r F hr) k3 (k4_of_r F hr.le) (k6_pos F) (k8_of_r F hr)

/-- `HoleLeaf` form of the Cell-2 statement. -/
theorem e9p0234_fail_r_hl (F : S0xFac 9 s0x_S24 x) (h : HoleLeaf x F) (hr : 1 < oblX6 x 3)
    (k3 : 0 < ⟪F.N 3, bE9 x⟫) :
    (⟪x 2, bE9 x⟫ ≤ ⟪x 0, bE9 x⟫ ∧ ⟪x 2, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫ ∧
      ⟪x 4, bE9 x⟫ ≤ ⟪x 0, bE9 x⟫ ∧ ⟪x 4, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫) ∨
    (⟪x 0, bE9 x⟫ ≤ ⟪x 2, bE9 x⟫ ∧ ⟪x 0, bE9 x⟫ ≤ ⟪x 4, bE9 x⟫ ∧
      ⟪x 3, bE9 x⟫ ≤ ⟪x 2, bE9 x⟫ ∧ ⟪x 3, bE9 x⟫ ≤ ⟪x 4, bE9 x⟫) :=
  e9p0234_fail_r F h.2.2.2.1 hr k3

end Minimality.C2E9
