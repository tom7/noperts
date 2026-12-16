import Minimality.Cell1Lev6b
import Minimality.Cell1Mirror

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
  Minimality.Cell1E5T Minimality.Cell1E5T6 Minimality.Cell1E9EP Minimality.Cell1Lev Minimality.Cell1Lev6
  Minimality.Cell1Lev6b

namespace Minimality.Cell1E2V

variable {x : Fin 7 → ℝ³}

/-- the axle view `x5 - x0`, pushed into the interior of facets `025`, `0345` by `eps (x1 - x0)` -/
noncomputable def vE (x : Fin 7 → ℝ³) (ε : ℝ) : ℝ³ := (x 5 - x 0) + ε • (x 1 - x 0)

theorem vE_zero : vE x 0 = x 5 - x 0 := by simp [vE]

theorem inner_vE (y : ℝ³) (ε : ℝ) : ⟪y, vE x ε⟫ = ⟪y, x 5 - x 0⟫ + ε * ⟪y, x 1 - x 0⟫ := by
  simp only [vE, inner_add_right, real_inner_smul_right]

theorem ev_pos_vE (y : ℝ³) (h : 0 < ⟪y, x 5 - x 0⟫) : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪y, vE x ε⟫ := by
  have := ev_pos_aff (⟪y, x 5 - x 0⟫) (⟪y, x 1 - x 0⟫) h
  filter_upwards [this] with ε hε
  rw [inner_vE]; exact hε

theorem vE_cap {d e f : ℝ} (hu5 : x 5 - x 1 = d • (x 0 - x 1) + e • (x 2 - x 1) + f • (x 6 - x 1))
    (ε : ℝ) : vE x ε = capView x (d - 1 - ε) e f := by
  rw [vE, capView, show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel,
    show x 1 - x 0 = -(x 0 - x 1) by abel, hu5]
  module

/-- depth of `x v - x 1` at the unperturbed axle view, in the Gram entries -/
theorem depth_E0 {v : Fin 7} {X Y Z d e f : ℝ}
    (hu5 : x 5 - x 1 = d • (x 0 - x 1) + e • (x 2 - x 1) + f • (x 6 - x 1))
    (hv : x v - x 1 = X • (x 0 - x 1) + Y • (x 2 - x 1) + Z • (x 6 - x 1)) :
    ⟪x v - x 1, x 5 - x 0⟫ =
      X * (d - 1) * G00 x + Y * e * G11 x + Z * f * G22 x - (X * e + Y * (d - 1)) * h01 x
        - (X * f + Z * (d - 1)) * h02 x - (Y * f + Z * e) * h12 x := by
  have hw : x 5 - x 0 = (d - 1) • (x 0 - x 1) + e • (x 2 - x 1) + f • (x 6 - x 1) := by
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, hu5]; module
  rw [hv, hw, inner_frame3_full]
  simp only [G00, G11, G22, h01, h02, h12]
  ring

/-- height of `x v` above the base `1 -> 2` at the perturbed view -/
theorem detE {v : Fin 7} {X Y Z d e f : ℝ}
    (hu5 : x 5 - x 1 = d • (x 0 - x 1) + e • (x 2 - x 1) + f • (x 6 - x 1))
    (hu : x v - x 1 = X • (x 0 - x 1) + Y • (x 2 - x 1) + Z • (x 6 - x 1)) (ε : ℝ) :
    Split.det3 (x v - x 1) (x 2 - x 1) (vE x ε) = det24 x * (f * X + (1 - d + ε) * Z) := by
  have hu2 : x 2 - x 1 = (0:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by module
  rw [vE_cap hu5]
  conv_lhs => arg 1; rw [hu]
  conv_lhs => arg 2; rw [hu2]
  rw [capView, Minimality.Cell1E9EP.det3_frame, Minimality.Cell1E9EP.det24_eq]
  simp only [cd3]; ring

theorem ev_hE (F : S0xFac 9 s0x_S24 x) {v w : Fin 7} {X Y Z X' Y' Z' d e f : ℝ}
    (hu5 : x 5 - x 1 = d • (x 0 - x 1) + e • (x 2 - x 1) + f • (x 6 - x 1))
    (hv : x v - x 1 = X • (x 0 - x 1) + Y • (x 2 - x 1) + Z • (x 6 - x 1))
    (hw : x w - x 1 = X' • (x 0 - x 1) + Y' • (x 2 - x 1) + Z' • (x 6 - x 1))
    (hpos : 0 < f * X + (1 - d) * Z) (hlt : f * X + (1 - d) * Z < f * X' + (1 - d) * Z') :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |Split.det3 (x v - x 1) (x 2 - x 1) (vE x ε)| < |Split.det3 (x w - x 1) (x 2 - x 1) (vE x ε)| := by
  have hd := (T24.M4.type24OfFac F).det_ne
  have e1 := ev_pos_aff (f * X + (1 - d) * Z) Z hpos
  have e2 := ev_pos_aff ((f * X' + (1 - d) * Z') - (f * X + (1 - d) * Z)) (Z' - Z) (by linarith)
  filter_upwards [e1, e2] with ε h1 h2
  rw [detE hu5 hv, detE hu5 hw, abs_mul, abs_mul,
    abs_of_pos (by nlinarith : 0 < f * X + (1 - d + ε) * Z),
    abs_of_pos (by nlinarith : 0 < f * X' + (1 - d + ε) * Z')]
  exact mul_lt_mul_of_pos_left (by nlinarith) (abs_pos.2 hd)

/-! ### Facet values -/

theorem fE (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (ε : ℝ) :
    ⟪F.N t, vE x ε⟫ = (F.f t (x 5) - F.f t (x 0)) + ε * (F.f t (x 1) - F.f t (x 0)) := by
  rw [inner_vE, ← F.hN t (x 5) (x 0), ← F.hN t (x 1) (x 0)]

theorem fac5 (F : S0xFac 9 s0x_S24 x) (hd : oblX0 x 5 < 1) : 0 < F.f 5 (x 5) - F.f 5 (x 0) := by
  have e := T24.M4.fac_eval F 5 5
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
  have h0 := F.neg 5 0 (by decide)
  nlinarith [mul_pos (sub_pos.2 hd) (neg_pos.2 h0)]

theorem fac6 (F : S0xFac 9 s0x_S24 x) : 0 < F.f 6 (x 5) - F.f 6 (x 0) := by
  have h0 := F.neg 6 0 (by decide)
  rw [F.zero 6 5 (by decide)]; linarith

theorem fac7 (F : S0xFac 9 s0x_S24 x) (ho : 0 < omega3 x) (hd : oblX0 x 5 < 1) :
    0 < F.f 7 (x 5) - F.f 7 (x 0) := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have he : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hs : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have e3 := T24.M4.fac_eval F 7 3
  have e5 := T24.M4.fac_eval F 7 5
  have q := T24.M4.eq3 F
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e3
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e5
  have k : (F.f 7 (x 0) - F.f 7 (x 1)) = F.f 7 (x 1) * omega3 x := by
    have : oblX0 x 3 * ((F.f 7 (x 0) - F.f 7 (x 1)) - F.f 7 (x 1) * omega3 x) = 0 := by
      linear_combination (-1) * e3 + F.f 7 (x 1) * q
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · linarith
  have key : F.f 7 (x 5) - F.f 7 (x 0) =
      -F.f 7 (x 1) * ((oblX2 x 5 + oblX6 x 5) + omega3 x * (1 - oblX0 x 5)) := by
    rw [e5]; linear_combination (-(1 - oblX0 x 5)) * k
  rw [key]
  exact mul_pos (neg_pos.2 hs) (by nlinarith [mul_pos ho (sub_pos.2 hd)])

theorem facU (F : S0xFac 9 s0x_S24 x) (ho : 0 < omega3 x) (hd : oblX0 x 5 < 1)
    (h346 : F.f 8 (x 0) < F.f 8 (x 5)) : ∀ t ∈ U6, 0 < ⟪F.N t, x 5 - x 0⟫ := by
  intro t ht
  have : t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by revert ht; revert t; decide
  rw [← F.hN]
  rcases this with rfl | rfl | rfl | rfl
  · exact fac5 F hd
  · exact fac6 F
  · exact fac7 F ho hd
  · linarith

theorem facD (F : S0xFac 9 s0x_S24 x) {ε : ℝ} (hε : 0 < ε) :
    ∀ t : Fin 9, t ∉ U6 → ⟪F.N t, vE x ε⟫ < 0 := by
  intro t ht
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by revert ht; revert t; decide
  rcases this with rfl | rfl | rfl | rfl | rfl
  · rw [fE, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]; linarith [F.neg 0 5 (by decide)]
  · rw [fE, F.zero 1 0 (by decide), F.zero 1 1 (by decide)]; linarith [F.neg 1 5 (by decide)]
  · rw [fE, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]
    nlinarith [mul_pos hε (neg_pos.2 (F.neg 2 1 (by decide)))]
  · rw [fE, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]
    nlinarith [mul_pos hε (neg_pos.2 (F.neg 3 1 (by decide)))]
  · rw [fE, F.zero 4 0 (by decide)]
    nlinarith [mul_pos hε (neg_pos.2 (F.neg 4 1 (by decide))), F.neg 4 5 (by decide)]

/-- **`e2v_fail`.**  Axle view `x5 - x0` (pure shape), 6-rim `6-1-2-5-3-4`, base `1 -> 2`, apex `4`,
`sigma = -1`.  With `d = oblX0 x 5 < 1` and facet `346` positive (`f8 x0 < f8 x5`), one of eight rows. -/
theorem e2v_fail (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hd : oblX0 x 5 < 1)
    (h346 : F.f 8 (x 0) < F.f 8 (x 5)) :
    oblX6 x 5 * oblX0 x 4 ≤ (1 - oblX0 x 5) * (1 - oblX6 x 4) ∨
    (1 - oblX0 x 5) * (oblX6 x 4 - oblX6 x 5) ≤ oblX6 x 5 * (oblX0 x 5 - oblX0 x 4) ∨
    oblX6 x 5 * (oblX0 x 4 - oblX0 x 3) + (1 - oblX0 x 5) * (oblX6 x 4 - oblX6 x 3) ≤ 0 ∨
    ⟪x 4 - x 1, x 5 - x 0⟫ ≤ 0 ∨ ⟪x 4 - x 6, x 5 - x 0⟫ ≤ 0 ∨ ⟪x 2 - x 4, x 5 - x 0⟫ ≤ 0 ∨
    ⟪x 5 - x 4, x 5 - x 0⟫ ≤ 0 ∨ ⟪x 3 - x 4, x 5 - x 0⟫ ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r6, r5, r3, z14, z64, z24, z54, z34⟩ := hcon
  have T := T24.M4.type24OfFac F
  have hC : 0 < omega3 x := h.1.1
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hr : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hu3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [T.rep 3]; module
  have hu4 : x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [T.rep 4]; module
  have hu5 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; module
  have hu6 : x 6 - x 1 = (0:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (1:ℝ) • (x 6 - x 1) := by module
  have g6 := ev_hE F hu5 hu6 hu4 (by nlinarith) (by nlinarith)
  have g5 := ev_hE F hu5 hu5 hu4 (by nlinarith [mul_pos hf (sub_pos.2 hd)]) (by nlinarith)
  have g3 := ev_hE F hu5 hu3 hu4
    (by nlinarith [mul_pos hf hp, mul_pos (sub_pos.2 hd) hr]) (by nlinarith)
  have eU : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ t : Fin 9, t ∈ U6 → 0 < ⟪F.N t, vE x ε⟫ := by
    refine Filter.eventually_all.2 (fun t => ?_)
    by_cases ht : t ∈ U6
    · filter_upwards [ev_pos_vE (x := x) (F.N t) (facU F hC hd h346 t ht)] with ε hε _
      exact hε
    · exact Filter.Eventually.of_forall (fun ε h' => absurd h' ht)
  have d64 := ev_pos_vE (x := x) _ z64
  have d14 := ev_pos_vE (x := x) _ z14
  have d24 := ev_pos_vE (x := x) _ z24
  have d54 := ev_pos_vE (x := x) _ z54
  have d34 := ev_pos_vE (x := x) _ z34
  obtain ⟨ε, hεU, hg6, hg5, hg3, hd64, hd14, hd24, hd54, hd34, hε0⟩ :=
    (eU.and (g6.and (g5.and (g3.and (d64.and (d14.and (d24.and (d54.and (d34.and
      (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))))))))))).exists
  have hε : 0 < ε := hε0
  have hcell : CellAt F U6 (Finset.univ \ U6) (vE x ε) :=
    ⟨fun t ht => hεU t ht, fun t ht => facD F hε t (by simpa using ht)⟩
  have hcov : ∀ t : Fin 9, t ∈ U6 ∨ t ∈ (Finset.univ \ U6) := by
    intro t; by_cases ht : t ∈ U6 <;> simp [ht]
  have sub : ∀ a b : Fin 7, ⟪x a - x b, vE x ε⟫ = ⟪x a, vE x ε⟫ - ⟪x b, vE x ε⟫ := by
    intro a b; rw [inner_sub_left]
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
    · show (-1:ℝ) * (⟪x 2, vE x ε⟫ - ⟪x 4, vE x ε⟫) < 0
      have := sub 2 4; linarith
    · show (-1:ℝ) * (⟪x 5, vE x ε⟫ - ⟪x 4, vE x ε⟫) < 0
      have := sub 5 4; linarith
    · show (-1:ℝ) * (⟪x 3, vE x ε⟫ - ⟪x 4, vE x ε⟫) < 0
      have := sub 3 4; linarith
  · intro j hj
    have : j = 0 ∨ j = 1 := by revert hj; revert j; decide
    rcases this with rfl | rfl
    · show 0 < (-1:ℝ) * (⟪x 6, vE x ε⟫ - ⟪x 4, vE x ε⟫)
      have := sub 4 6; linarith
    · show 0 < (-1:ℝ) * (⟪x 1, vE x ε⟫ - ⟪x 4, vE x ε⟫)
      have := sub 4 1; linarith

/-! ### The `pi24` mirror: axle view `x4 - x0` -/

open Minimality.T24.Sym in
/-- **`e2v_fail'`** (mirror of `e2v_fail` under `pi24`: `2 <-> 6`, `4 <-> 5`; facet `346 <-> 235`).
View `x4 - x0`, base `1 -> 6`, apex `5`; needs `a = oblX0 x 4 < 1` and facet `235` positive. -/
theorem e2v_fail' (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hd : oblX0 x 4 < 1)
    (h235 : F.f 6 (x 0) < F.f 6 (x 4)) :
    oblX2 x 4 * oblX0 x 5 ≤ (1 - oblX0 x 4) * (1 - oblX2 x 5) ∨
    (1 - oblX0 x 4) * (oblX2 x 5 - oblX2 x 4) ≤ oblX2 x 4 * (oblX0 x 4 - oblX0 x 5) ∨
    oblX2 x 4 * (oblX0 x 5 - oblX0 x 3) + (1 - oblX0 x 4) * (oblX2 x 5 - oblX2 x 3) ≤ 0 ∨
    ⟪x 5 - x 1, x 4 - x 0⟫ ≤ 0 ∨ ⟪x 5 - x 2, x 4 - x 0⟫ ≤ 0 ∨ ⟪x 6 - x 5, x 4 - x 0⟫ ≤ 0 ∨
    ⟪x 4 - x 5, x 4 - x 0⟫ ≤ 0 ∨ ⟪x 3 - x 5, x 4 - x 0⟫ ≤ 0 := by
  have := e2v_fail (sym24 F) (Minimality.Cell1Mirror.holeLeaf_pi24 h) (by simpa only [oblX0_comp_pi24, pi24_5] using hd)
    (by simpa using h235)
  simpa only [oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_0, pi24_1, pi24_2, pi24_3, pi24_4,
    pi24_5, pi24_6, Function.comp_apply] using this

end Minimality.Cell1E2V
