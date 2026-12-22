module

public import Minimality.Type24SplitFamily
public import Minimality.TailK1aClose
public import Minimality.ResidueRows
public import Minimality.LCCell
public import Minimality.R16Lex
public import Minimality.HEnd
public import Minimality.Type24OffOB1J64
public import Minimality.G13Letter635
public import Minimality.A582
public import Minimality.TieZ53

/-!
# AxM: the `Ax.m` SplitAny closer at `u4 = x4 - x0` (module port of `Cell1E2V.e2v_fail'`)

View `w ε = (x4 - x0) + ε (x1 - x0)`, rim `2-1-6-4-3-5`, base `1 -> 6`, apex `5`, facets `126, 235, 236, 346` up,
`012, 016, 025, 0345, 046` down.  Oblique coordinates `x3 = (p, q, r)`, `x4 = (a, b, c)`, `x5 = (d, e, f)`.
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.AxM

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.Split
open Minimality.T24.Kenobi Minimality.Cell2LC Minimality.H24K.SAT

variable {x : Fin 7 → ℝ³}

/-- The tilted view. -/
noncomputable def wAx (x : Fin 7 → ℝ³) (ε : ℝ) : ℝ³ := (x 4 - x 0) + ε • (x 1 - x 0)

theorem inner_wAx (y : ℝ³) (ε : ℝ) : ⟪y, wAx x ε⟫ = ⟪y, x 4 - x 0⟫ + ε * ⟪y, x 1 - x 0⟫ := by
  simp only [wAx, inner_add_right, real_inner_smul_right]

theorem axEvAff (A B : ℝ) (h : 0 < A) : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < A + ε * B :=
  T24.SF.ev_pos (g := fun ε => A + ε * B) (by fun_prop) (by simpa using h)

theorem ev_pos_wAx (y : ℝ³) (h : 0 < ⟪y, x 4 - x 0⟫) : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪y, wAx x ε⟫ := by
  filter_upwards [axEvAff (⟪y, x 4 - x 0⟫) (⟪y, x 1 - x 0⟫) h] with ε hε
  rw [inner_wAx]; exact hε

/-- The rim `2 - 1 - 6 - 4 - 3 - 5`. -/
def rimAx : ZMod 6 → Fin 7 := ![2, 1, 6, 4, 3, 5]

theorem rimAx_inj : Function.Injective rimAx := by decide

/-- Up facets `126, 235, 236, 346`. -/
def UAx : Finset (Fin 9) := {5, 6, 7, 8}

theorem rimAx_cyc : S0xCycUD s0x_S24 rimAx UAx (Finset.univ \ UAx) := by decide

/-! ### Heights above the base `1 -> 6` -/

theorem det_wAx (F : S0xFac 9 s0x_S24 x) {v : Fin 7} (ε : ℝ) :
    Split.det3 (x v - x 1) (x 6 - x 1) (wAx x ε) =
      -(det24 x) * (oblX2 x 4 * oblX0 x v + (1 - oblX0 x 4 + ε) * oblX2 x v) := by
  have T := T24.M4.type24OfFac F
  have hv : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
    rw [T.rep v]; module
  have h4 : x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [T.rep 4]; module
  have hw : wAx x ε = (oblX0 x 4 - 1 - ε) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
      oblX6 x 4 • (x 6 - x 1) := by
    rw [wAx, show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel,
      show x 1 - x 0 = -(x 0 - x 1) by abel, h4]
    module
  have h6 : x 6 - x 1 = (0:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (1:ℝ) • (x 6 - x 1) := by module
  rw [Split.det3_eq_minimality, hw]
  conv_lhs => arg 1; rw [hv]
  conv_lhs => arg 2; rw [h6]
  rw [T24.M4.det3_frame]
  ring

theorem ev_hM (F : S0xFac 9 s0x_S24 x) {v w : Fin 7}
    (hpos : 0 < oblX2 x 4 * oblX0 x v + (1 - oblX0 x 4) * oblX2 x v) (hY : 0 ≤ oblX2 x v)
    (hlt : oblX2 x 4 * oblX0 x v + (1 - oblX0 x 4) * oblX2 x v <
      oblX2 x 4 * oblX0 x w + (1 - oblX0 x 4) * oblX2 x w) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |Split.det3 (x v - x 1) (x 6 - x 1) (wAx x ε)| < |Split.det3 (x w - x 1) (x 6 - x 1) (wAx x ε)| := by
  have hd := (T24.M4.type24OfFac F).det_ne
  have e2 := axEvAff ((oblX2 x 4 * oblX0 x w + (1 - oblX0 x 4) * oblX2 x w) -
    (oblX2 x 4 * oblX0 x v + (1 - oblX0 x 4) * oblX2 x v)) (oblX2 x w - oblX2 x v) (by linarith)
  filter_upwards [e2, self_mem_nhdsWithin] with ε h2 hε
  have hε' : (0:ℝ) < ε := hε
  rw [det_wAx F, det_wAx F, abs_mul, abs_mul, abs_neg,
    abs_of_pos (by nlinarith : 0 < oblX2 x 4 * oblX0 x v + (1 - oblX0 x 4 + ε) * oblX2 x v),
    abs_of_pos (by nlinarith : 0 < oblX2 x 4 * oblX0 x w + (1 - oblX0 x 4 + ε) * oblX2 x w)]
  exact mul_lt_mul_of_pos_left (by nlinarith) (abs_pos.2 hd)

/-! ### Facet signs at `x4 - x0` -/

theorem axFac5 (F : S0xFac 9 s0x_S24 x) (ha : oblX0 x 4 < 1) : 0 < ⟪F.N 5, x 4 - x 0⟫ := by
  have e := T24.M4.fac_eval F 5 4
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
  have h0 := F.neg 5 0 (by decide)
  rw [← F.hN]
  nlinarith [mul_pos (sub_pos.2 ha) (neg_pos.2 h0)]

theorem axFac7 (F : S0xFac 9 s0x_S24 x) (ho : 0 < omega3 x) (ha : oblX0 x 4 < 1) :
    0 < ⟪F.N 7, x 4 - x 0⟫ := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hs : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have e3 := T24.M4.fac_eval F 7 3
  have e4 := T24.M4.fac_eval F 7 4
  have q := T24.M4.eq3 F
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e3
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e4
  have k : (F.f 7 (x 0) - F.f 7 (x 1)) = F.f 7 (x 1) * omega3 x := by
    have : oblX0 x 3 * ((F.f 7 (x 0) - F.f 7 (x 1)) - F.f 7 (x 1) * omega3 x) = 0 := by
      linear_combination (-1) * e3 + F.f 7 (x 1) * q
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · linarith
  have key : F.f 7 (x 4) - F.f 7 (x 0) =
      -F.f 7 (x 1) * ((oblX2 x 4 + oblX6 x 4) + omega3 x * (1 - oblX0 x 4)) := by
    rw [e4]; linear_combination (-(1 - oblX0 x 4)) * k
  rw [← F.hN, key]
  exact mul_pos (neg_pos.2 hs) (by nlinarith [mul_pos ho (sub_pos.2 ha)])

theorem axFac8 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
  have h0 := F.neg 8 0 (by decide)
  rw [← F.hN, F.zero 8 4 (by decide)]; linarith

theorem axFacD (F : S0xFac 9 s0x_S24 x) {ε : ℝ} (hε : 0 < ε) :
    ∀ t : Fin 9, t ∈ Finset.univ \ UAx → ⟪F.N t, wAx x ε⟫ < 0 := by
  intro t ht
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by revert ht; revert t; decide
  have fE : ⟪F.N t, wAx x ε⟫ = (F.f t (x 4) - F.f t (x 0)) + ε * (F.f t (x 1) - F.f t (x 0)) := by
    rw [inner_wAx, ← F.hN t (x 4) (x 0), ← F.hN t (x 1) (x 0)]
  rw [fE]
  rcases this with rfl | rfl | rfl | rfl | rfl
  · rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide)]; linarith [F.neg 0 4 (by decide)]
  · rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide)]; linarith [F.neg 1 4 (by decide)]
  · rw [F.zero 2 0 (by decide)]
    nlinarith [mul_pos hε (neg_pos.2 (F.neg 2 1 (by decide))), F.neg 2 4 (by decide)]
  · rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)]
    nlinarith [mul_pos hε (neg_pos.2 (F.neg 3 1 (by decide)))]
  · rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide)]
    nlinarith [mul_pos hε (neg_pos.2 (F.neg 4 1 (by decide)))]

/-! ### `Ax.m` -/

/-- **`Ax.m` (`axm_splitAny`).**  Module port of `Cell1E2V.e2v_fail'` in positive form: at `x4 - x0`
(tilt `x1 - x0`), with `a < 1`, `ω3 > 0`, `235` up, the three height rows (`a, b, d, e, p, q` oblique
coordinates) and the five depth rows `z1, z2 < z5 < z6, z4, z3`, the rim `2-1-6-4-3-5` (base `1 -> 6`, apex `5`)
gives `SplitAny`. -/
theorem axm_splitAny (F : S0xFac 9 s0x_S24 x) (ho : 0 < omega3 x) (ha : oblX0 x 4 < 1)
    (h6 : 0 < ⟪F.N 6, x 4 - x 0⟫)
    (o1 : (1 - oblX0 x 4) * (1 - oblX2 x 5) < oblX2 x 4 * oblX0 x 5)
    (o2 : oblX2 x 4 * (oblX0 x 4 - oblX0 x 5) < (1 - oblX0 x 4) * (oblX2 x 5 - oblX2 x 4))
    (o3 : 0 < oblX2 x 4 * (oblX0 x 5 - oblX0 x 3) + (1 - oblX0 x 4) * (oblX2 x 5 - oblX2 x 3))
    (z15 : 0 < ⟪x 5 - x 1, x 4 - x 0⟫) (z25 : 0 < ⟪x 5 - x 2, x 4 - x 0⟫)
    (z56 : 0 < ⟪x 6 - x 5, x 4 - x 0⟫) (z54 : 0 < ⟪x 4 - x 5, x 4 - x 0⟫)
    (z53 : 0 < ⟪x 3 - x 5, x 4 - x 0⟫) : Gen.SplitAny F := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have ha0 : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  obtain ⟨-, -, -, -, -, -, o20, o22, -, -, -, -⟩ := Minimality.Cell2LC.obl_valsC F
  have g2 := ev_hM F (v := 2) (w := 5) (by rw [o20, o22]; linarith) (by rw [o22]; norm_num)
    (by rw [o20, o22]; linarith)
  have g4 := ev_hM F (v := 4) (w := 5) (by nlinarith) hb.le (by linarith)
  have g3 := ev_hM F (v := 3) (w := 5) (by nlinarith [mul_pos hb hp, mul_pos (sub_pos.2 ha) hq])
    hq.le (by linarith)
  have hU : ∀ t ∈ UAx, 0 < ⟪F.N t, x 4 - x 0⟫ := by
    intro t ht
    have : t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by revert ht; revert t; decide
    rcases this with rfl | rfl | rfl | rfl
    · exact axFac5 F ha
    · exact h6
    · exact axFac7 F ho ha
    · exact axFac8 F
  have eU : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ t : Fin 9, t ∈ UAx → 0 < ⟪F.N t, wAx x ε⟫ := by
    refine Filter.eventually_all.2 (fun t => ?_)
    by_cases ht : t ∈ UAx
    · filter_upwards [ev_pos_wAx (x := x) (F.N t) (hU t ht)] with ε hε _
      exact hε
    · exact Filter.Eventually.of_forall (fun ε h' => absurd h' ht)
  have d15 := ev_pos_wAx (x := x) _ z15
  have d25 := ev_pos_wAx (x := x) _ z25
  have d56 := ev_pos_wAx (x := x) _ z56
  have d54 := ev_pos_wAx (x := x) _ z54
  have d53 := ev_pos_wAx (x := x) _ z53
  obtain ⟨ε, hεU, hg2, hg4, hg3, h15, h25, h56, h54, h53, hε0⟩ :=
    (eU.and (g2.and (g4.and (g3.and (d15.and (d25.and (d56.and (d54.and (d53.and
      (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))))))))))).exists
  have hε : 0 < ε := hε0
  have hcell : CellAt F UAx (Finset.univ \ UAx) (wAx x ε) :=
    ⟨fun t ht => hεU t ht, fun t ht => axFacD F hε t ht⟩
  have hcov : ∀ t : Fin 9, t ∈ UAx ∨ t ∈ (Finset.univ \ UAx) := by
    intro t; by_cases ht : t ∈ UAx <;> simp [ht]
  have sub : ∀ a b : Fin 7, ⟪x a - x b, wAx x ε⟫ = ⟪x a, wAx x ε⟫ - ⟪x b, wAx x ε⟫ := by
    intro a b; rw [inner_sub_left]
  refine T24.SF.oc_splitAny_of_cell F (by norm_num) rimAx rimAx_inj hcov rimAx_cyc hcell
    (a := 1) (cc := 5) (by decide) (by decide) ?_ ⟨-1, Or.inr rfl, ?_, ?_⟩
  · intro j hj1 hj2 hj5
    have : j = 0 ∨ j = 3 ∨ j = 4 := by revert hj1 hj2 hj5; revert j; decide
    rcases this with rfl | rfl | rfl
    · exact hg2
    · exact hg4
    · exact hg3
  · intro j hj
    have : j = 2 ∨ j = 3 ∨ j = 4 := by revert hj; revert j; decide
    rcases this with rfl | rfl | rfl
    · show (-1:ℝ) * (⟪x 6, wAx x ε⟫ - ⟪x 5, wAx x ε⟫) < 0
      have := sub 6 5; linarith
    · show (-1:ℝ) * (⟪x 4, wAx x ε⟫ - ⟪x 5, wAx x ε⟫) < 0
      have := sub 4 5; linarith
    · show (-1:ℝ) * (⟪x 3, wAx x ε⟫ - ⟪x 5, wAx x ε⟫) < 0
      have := sub 3 5; linarith
  · intro j hj
    have : j = 0 ∨ j = 1 := by revert hj; revert j; decide
    rcases this with rfl | rfl
    · show 0 < (-1:ℝ) * (⟪x 2, wAx x ε⟫ - ⟪x 5, wAx x ε⟫)
      have := sub 5 2; linarith
    · show 0 < (-1:ℝ) * (⟪x 1, wAx x ε⟫ - ⟪x 5, wAx x ε⟫)
      have := sub 5 1; linarith

/-! ### `235` up at `x4 - x0` from `σ6 ≤ 0` -/

/-- **`235` up at `u4`.**  With `p U + r W = (1 - q) k` (`x3 ∈ 235`; `U = <N6, x0 - x1>`, `W = <N6, x6 - x1>`,
`k = -f6(x1)`), `σ6 ≤ 0` (`U ≤ W`) and `q ≤ 1` give `W ≥ 0`; then
`<N6, x4 - x0> = (1 - a)(W - U) + b k + ω4 b W > 0` (`a + c - 1 = ω4 b`). -/
theorem n6_u4 (F : S0xFac 9 s0x_S24 x) (h4 : 0 < omega4 x) (ha : oblX0 x 4 ≤ 1)
    (hq : oblX2 x 3 ≤ 1) (hσ : ⟪F.N 6, x 0 - x 6⟫ ≤ 0) : 0 < ⟪F.N 6, x 4 - x 0⟫ := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hr : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have e3 := T24.M4.fac_eval F 6 3
  have e4 := T24.M4.fac_eval F 6 4
  have q4 := T24.M4.eq4 F
  rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at e3
  rw [F.zero 6 2 (by decide)] at e4
  have h1 := F.neg 6 1 (by decide)
  rw [← F.hN] at hσ ⊢
  have hW : 0 ≤ F.f 6 (x 6) - F.f 6 (x 1) := by
    nlinarith [mul_nonneg hp.le (by linarith : (0:ℝ) ≤ F.f 6 (x 6) - F.f 6 (x 0)),
      mul_nonneg (sub_nonneg.2 hq) (by linarith : (0:ℝ) ≤ -F.f 6 (x 1))]
  have key : F.f 6 (x 4) - F.f 6 (x 0) = (1 - oblX0 x 4) * (F.f 6 (x 6) - F.f 6 (x 0)) +
      oblX2 x 4 * (-F.f 6 (x 1)) + omega4 x * oblX2 x 4 * (F.f 6 (x 6) - F.f 6 (x 1)) := by
    linear_combination e4 + (F.f 6 (x 6) - F.f 6 (x 1)) * q4
  rw [key]
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (by linarith : (0:ℝ) ≤ F.f 6 (x 6) - F.f 6 (x 0)),
    mul_pos hb (by linarith : (0:ℝ) < -F.f 6 (x 1)), mul_nonneg (mul_pos h4 hb).le hW]

/-- `t < 1` iff `235` up at `u4` (`x3, x5 ∈ 235`): `(1 - t) (-f6(x0)) = s <N6, x4 - x0>`. -/
theorem t_lt_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h6 : 0 < ⟪F.N 6, x 4 - x 0⟫) : t < 1 := by
  have e := congrArg (fun w => ⟪F.N 6, w⟫) hx3
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [← F.hN 6 (x 3) (x 0), ← F.hN 6 (x 5) (x 0), F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at e
  have h0 := F.neg 6 0 (by decide)
  nlinarith [mul_pos hs h6]

/-- Lemma M in oblique coordinates (`0`- and `2`-components). -/
theorem lemM (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    oblX0 x 3 - 1 = s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) ∧
      oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 := by
  have H := T24.ResidueRows.facts_of_fac F hs ht hx3
  have h0 := congrFun H.hx3 0
  have h1 := congrFun H.hx3 1
  rw [H.hY0] at h0 h1
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  obtain ⟨a30, a31, -⟩ := TailK1aClose.yf_obl F 3
  obtain ⟨a40, a41, -⟩ := TailK1aClose.yf_obl F 4
  obtain ⟨a50, a51, -⟩ := TailK1aClose.yf_obl F 5
  simp only [TailK2Close.Yf] at a30 a31 a40 a41 a50 a51
  rw [a30, a40, a50] at h0
  rw [a31, a41, a51] at h1
  exact ⟨by simpa using h0, by simpa using h1⟩

/-- The key metric-free quantity `Q* = (1 - a) e - b (1 - d)` (`o2` is `Q* > 0`, `o3 = (1 - t) Q*`,
`o1 = Q* + (a + b - 1)`); `Q* = -det24⁻¹ det (x4 - x0, x5 - x0, x6 - x1)`. -/
noncomputable def Qs (x : Fin 7 → ℝ³) : ℝ :=
  (1 - oblX0 x 4) * oblX2 x 5 - oblX2 x 4 * (1 - oblX0 x 5)

theorem o2_of_Qs (hQ : 0 < Qs x) :
    oblX2 x 4 * (oblX0 x 4 - oblX0 x 5) < (1 - oblX0 x 4) * (oblX2 x 5 - oblX2 x 4) := by
  unfold Qs at hQ; nlinarith

theorem o1_of_Qs (hQ : 0 < Qs x) (hab : 1 ≤ oblX0 x 4 + oblX2 x 4) :
    (1 - oblX0 x 4) * (1 - oblX2 x 5) < oblX2 x 4 * oblX0 x 5 := by
  unfold Qs at hQ; nlinarith

theorem o3_of_Qs (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h6 : 0 < ⟪F.N 6, x 4 - x 0⟫)
    (hQ : 0 < Qs x) :
    0 < oblX2 x 4 * (oblX0 x 5 - oblX0 x 3) + (1 - oblX0 x 4) * (oblX2 x 5 - oblX2 x 3) := by
  obtain ⟨m0, m1⟩ := lemM F hs ht hx3
  have ht1 := t_lt_one F hs hx3 h6
  have e : oblX2 x 4 * (oblX0 x 5 - oblX0 x 3) + (1 - oblX0 x 4) * (oblX2 x 5 - oblX2 x 3) =
      (1 - t) * Qs x := by
    unfold Qs; linear_combination (-oblX2 x 4) * m0 - (1 - oblX0 x 4) * m1
  rw [e]; exact mul_pos (by linarith) hQ

/-- `0345` up along `x6 - x1` from `Q* > 0`: `(c e - b f) vz = k Q*` and `c e - b f > Q*`
(`046` down at `x5`: `1 - d - f + ω4 e > 0`). -/
theorem n3_x61 (F : S0xFac 9 s0x_S24 x) (hQ : 0 < Qs x) : 0 < ⟪F.N 3, x 6 - x 1⟫ := by
  have T := T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have q4 := T24.M4.eq4 F
  -- facet 046 at x5
  have g4 := T24.M4.fac_eval F 4 4
  have g5 := T24.M4.fac_eval F 4 5
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at g4
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at g5
  have n45 := F.neg 4 5 (by decide)
  have n41 := F.neg 4 1 (by decide)
  have kk : F.f 4 (x 2) - F.f 4 (x 1) = F.f 4 (x 1) * omega4 x := by
    have : oblX2 x 4 * ((F.f 4 (x 2) - F.f 4 (x 1)) - F.f 4 (x 1) * omega4 x) = 0 := by
      linear_combination (-1) * g4 + F.f 4 (x 1) * q4
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hb.ne'
    · linarith
  have w5 : 0 < 1 - oblX0 x 5 - oblX6 x 5 + omega4 x * oblX2 x 5 := by
    have : F.f 4 (x 5) = F.f 4 (x 1) * (1 - oblX0 x 5 - oblX6 x 5 + omega4 x * oblX2 x 5) := by
      rw [g5]; linear_combination oblX2 x 5 * kk
    rw [this] at n45
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg (neg_pos.2 n41).le (by linarith : (0:ℝ) ≤ -(1 - oblX0 x 5 - oblX6 x 5 + omega4 x * oblX2 x 5))]
  -- facet 0345 at x4, x5
  have f4 := T24.M4.fac_eval F 3 4
  have f5 := T24.M4.fac_eval F 3 5
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at f4
  rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at f5
  have k1 := F.neg 3 1 (by decide)
  have hce : (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) * (F.f 3 (x 6) - F.f 3 (x 1)) =
      (-F.f 3 (x 1)) * Qs x := by
    unfold Qs; linear_combination (-oblX2 x 5) * f4 + oblX2 x 4 * f5
  have hgt : Qs x < oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5 := by
    unfold Qs
    have : oblX6 x 4 = 1 - oblX0 x 4 + omega4 x * oblX2 x 4 := by linarith
    rw [this]; nlinarith [mul_pos hb w5]
  rw [← F.hN]
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5)
    (by linarith : (0:ℝ) ≤ -(F.f 3 (x 6) - F.f 3 (x 1))), mul_pos (neg_pos.2 k1) hQ]

/-! ### Consumer form on the R16 tie slice with `σ6 < 0` -/

/-- The `Ax.m` rows not proved on the slice: height row `o1` and the five depth rows at `u4 = x4 - x0`
(SAMPLED: all hold on 135 of the 137 exact slice points; the 2 others fail `z2 < z5`). -/
def AxmRows (x : Fin 7 → ℝ³) : Prop :=
  (1 - oblX0 x 4) * (1 - oblX2 x 5) < oblX2 x 4 * oblX0 x 5 ∧
  0 < ⟪x 5 - x 1, x 4 - x 0⟫ ∧ 0 < ⟪x 5 - x 2, x 4 - x 0⟫ ∧ 0 < ⟪x 6 - x 5, x 4 - x 0⟫ ∧
  0 < ⟪x 4 - x 5, x 4 - x 0⟫ ∧ 0 < ⟪x 3 - x 5, x 4 - x 0⟫

/-- The `LC016` case rows of `A582.lc016_r16` (`235` down with distinct depths, or `235` up with
`z2 < z3`, `z2 < z5 < z6`) at the foot view `WvC` (SAMPLED: one holds on 127 of the 137 slice points). -/
def LC016Rows {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  (⟪F.N 6, WvC x⟫ < 0 ∧ ⟪x 3 - x 6, WvC x⟫ ≠ 0 ∧ ⟪x 5 - x 3, WvC x⟫ ≠ 0 ∧ ⟪x 5 - x 6, WvC x⟫ ≠ 0) ∨
    (0 < ⟪F.N 6, WvC x⟫ ∧ ⟪x 2 - x 3, WvC x⟫ < 0 ∧ ⟪x 2 - x 5, WvC x⟫ < 0 ∧
      ⟪x 5 - x 6, WvC x⟫ < 0 ∧ ⟪x 3 - x 6, WvC x⟫ ≠ 0 ∧ ⟪x 5 - x 3, WvC x⟫ ≠ 0)

/-- **`Ax.m` on the slice.**  `σ6 ≤ 0`, `q ≤ 1`, `a < 1`, `CbarIn`, Lemma M, `Q* > 0` and `AxmRows`
give `SplitAny` (`235` up, `o2`, `o3` proved). -/
theorem axm_slice (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hC : T24.CbarIn x)
    (hq : oblX2 x 3 ≤ 1) (ha : oblX0 x 4 < 1) (hσ : ⟪F.N 6, x 0 - x 6⟫ ≤ 0) (hQ : 0 < Qs x)
    (hA : AxmRows x) : Gen.SplitAny F := by
  obtain ⟨o1, z15, z25, z56, z54, z53⟩ := hA
  have h6 := n6_u4 F hC.2.1 ha.le hq hσ
  exact axm_splitAny F hC.1 ha h6 o1 (o2_of_Qs hQ) (o3_of_Qs F hs ht hx3 h6 hQ) z15 z25 z56 z54 z53

/-- **The R16 tie, `σ6 < 0` half, case split.**  Hypotheses of `TieZ53.r16_tie_rupert` (incl. its
`hres`: `z5 < z2 ∨ z5 < z3` at `x0 - x2`, or `Res635`), `σ6 < 0` (`<N6, x0 - x6> < 0`), `a < 1`, the two
strict `BoxR1a` rows at `WvC`, and the two SAMPLED named facts `Q* > 0` and `LC016Rows ∨ AxmRows`:
`LexAny ∨ SplitAny ∨ LCTriAny`.  (`sig6neg_rupert'`: without `hres`, `σ6 ≤ 0`, conclusion `SplitAny ∨ LCTriAny`.) -/
theorem sig6neg_rupert' (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hO : OB1 x) (hC : T24.CbarIn x)
    (hq : TailK2Close.Yf x 3 1 ≤ 1) (hr : TailK2Close.Yf x 3 2 < 1)
    (hR16 : LC126Red.R16 ⟪F.N 2, FootView126.V126 x⟫ ⟪F.N 3, FootView126.V126 x⟫
      ⟪F.N 4, FootView126.V126 x⟫ ⟪F.N 6, FootView126.V126 x⟫ ⟪F.N 8, FootView126.V126 x⟫
      (FootView126.h126 x 5))
    (hσ : ⟪F.N 6, x 0 - x 6⟫ ≤ 0) (ha : oblX0 x 4 < 1)
    (h2 : Cell2LC.Uu x < omega5 x * Cell2LC.Vv x) (h7 : Cell2LC.Vv x < Cell2LC.Uu x * omega3 x)
    (hQ : 0 < Qs x) (hsplit : LC016Rows F ∨ AxmRows x) :
    Gen.SplitAny F ∨ LCTriAny F := by
  obtain ⟨-, a31, -⟩ := TailK1aClose.yf_obl F 3
  obtain ⟨-, -, a32⟩ := TailK1aClose.yf_obl F 3
  simp only [TailK2Close.Yf] at a31 a32 hq hr
  rw [a31] at hq
  rw [a32] at hr
  rcases hsplit with hL | hA
  · exact Or.inr (A582.lc016_r16 F hO hr.le hR16.2.2.2.2.1 (n3_x61 F hQ).le h2 h7 hL)
  · exact Or.inl (axm_slice F hs ht hx3 hC hq ha hσ hQ hA)

/-- **`sig6neg_rupert`**: the full slice statement with `TieZ53`'s `hres` alternatives. -/
theorem sig6neg_rupert (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hO : OB1 x) (hC : T24.CbarIn x)
    (hR : LC126Red.HoleRows x) (hq : TailK2Close.Yf x 3 1 ≤ 1) (hr : TailK2Close.Yf x 3 2 < 1)
    (hpr : 1 ≤ TailK2Close.Yf x 3 0 + TailK2Close.Yf x 3 2)
    (h12 : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ ⟪x 2 - x 1, x 6 - x 1⟫)
    (hR16 : LC126Red.R16 ⟪F.N 2, FootView126.V126 x⟫ ⟪F.N 3, FootView126.V126 x⟫
      ⟪F.N 4, FootView126.V126 x⟫ ⟪F.N 6, FootView126.V126 x⟫ ⟪F.N 8, FootView126.V126 x⟫
      (FootView126.h126 x 5))
    (hσ : ⟪F.N 6, x 0 - x 6⟫ < 0) (ha : oblX0 x 4 < 1)
    (h2 : Cell2LC.Uu x < omega5 x * Cell2LC.Vv x) (h7 : Cell2LC.Vv x < Cell2LC.Uu x * omega3 x)
    (hQ : 0 < Qs x) (hsplit : LC016Rows F ∨ AxmRows x) :
    Gen.LexAny F ∨ Gen.SplitAny F ∨ LCTriAny F := by
  by_cases hz : ⟪x 5 - x 2, x 0 - x 2⟫ < 0 ∨ ⟪x 5 - x 3, x 0 - x 2⟫ < 0
  · exact Or.inl (R16Gap.r16_lexAny_tie F hs ht hx3 hO hC hR hq hr hpr h12 hz hR16)
  · exact Or.inr (sig6neg_rupert' F hs ht hx3 hO hC hq hr hR16 hσ.le ha h2 h7 hQ hsplit)

end Minimality.AxM
