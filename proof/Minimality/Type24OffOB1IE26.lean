module

public import Minimality.Type24OffOB1E26M

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the `E26M` piece with `τ < 0` closed by the K0 view and the mirror Bs view (job IMPE26)

nopert229 notes/RESMAP-OFFOB1.md section IMPE26.  On `s = 1`, `TBs1`, the piece `E26MFail` (`D = ⟪x 2 - x 6, e4⟫ ≥ 0`,
`τ Z < 0`, `D = 0` or `⟪e4, e5⟫ ≤ 0`) with `τ = ⟪x 0 - x 1, x 2 - x 6⟫ < 0` (so `Z > 0`) every closing letter is a
sign identity:

* `D = 0` and `TBs1` put `x 2 - x 6` perpendicular to `e4`, `e5`, i.e. parallel to `N3`, with the sign of `τ`:
  `G τ ⟪x 2 - x 6, N3⟫ = det(e4, e5, x 2 - x 6)² ⟪x 0 - x 1, N3⟫` (three Gram decompositions, `ie26_par`).
* `236` is down at level 1 of the K0 view iff `dVE > 0`: `a3 (f7(x 4) - f7(x 0)) = -f7(x 1) dVE` (`ie26_f7`), and
  `dVE = σ4 + a4 - 1 + t Z > 0` (`e26L_dVE_s1`).
* `6` below `4` in the K0 view (`P = ⟪x 6 - x 4, e4⟫ > 0`): identity `E` with `w = e4` and its `D` term,
  `t Z P = dVU |e4|² - (a4 - 1 + σ4) t ⟪e4, e5⟫ - t K D` (`ie26_P`), `K = b4 (a5 - 1 + σ5) - b5 (a4 - 1 + σ4)`.

Closed (`lexAny_of_e26MFail`): `⟪e4, e5⟫ > 0` (then `D = 0`) by the mirror Bs view (`bsCondSym_of_s1D0`: as
`bsCondSym_of_s1D`, the pair `6 / 2` decided at level 3 by `ie26_par`); `⟪e4, e5⟫ < 0` with `K D ≤ 0` by the K0 view
(`lexAny_of_ie26K0`: rim `2 5 3 4 6` / `2 3 4 6`, chain `2 < 6 < 4 < 3 (< 5)`).  Left (`E26M12Fail`): `τ > 0` (the
`D15` / `D02` mirror stratum), `⟪e4, e5⟫ = 0`, and `K D > 0` (no sampled point).
`Q45ResWR12 = Q45ResWR10 ∧ E26M12Res`, **`OpenSpecialR12`** (equivalent to `OpenSpecialR10`), chains `..._R12`.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IE26
open Minimality.LexCell

/-- **On `D = 0` and `TBs1`, `x 2 - x 6 ∥ N3` with the sign of `τ`** (named lemma "IE26par"):
`τ ≠ 0 → 0 < τ ⟪x 2 - x 6, N3⟫`. -/
theorem ie26_par (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusBs1 x) (hD0 : ⟪x 2 - x 6, x 4 - x 0⟫ = 0)
    (htau : ⟪x 0 - x 1, x 2 - x 6⟫ ≠ 0) : 0 < ⟪x 0 - x 1, x 2 - x 6⟫ * ⟪x 2 - x 6, F.N 3⟫ := by
  set u := x 4 - x 0
  set v := x 5 - x 0
  set w := x 2 - x 6
  set b := x 0 - x 1
  have hwu : ⟪w, u⟫ = 0 := hD0
  have hwv : ⟪w, v⟫ = 0 := by
    unfold Q45TieLocusBs1 at hT; simp only [w, v]; rw [inner_sub_left]; linarith
  have h3u : ⟪F.N 3, u⟫ = 0 := by rw [F.inner_sub 3 4 0, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have h3v : ⟪F.N 3, v⟫ = 0 := by rw [F.inner_sub 3 5 0, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  have hu : u ≠ 0 := by
    intro h0
    have e := F.inner_sub 8 4 0
    rw [show x 4 - x 0 = u from rfl, h0, inner_zero_right, F.zero 8 4 (by decide)] at e
    linarith [F.neg 8 0 (by decide)]
  have h4u : ⟪F.N 4, u⟫ = 0 := by rw [F.inner_sub 4 4 0, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
  have h4v : ⟪F.N 4, v⟫ ≠ 0 := by
    rw [F.inner_sub 4 5 0, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)]
  have hG := Q45.gram_pos u v (F.N 4) hu h4u h4v
  have h3b : 0 < ⟪F.N 3, b⟫ := by
    rw [F.inner_sub 3 0 1, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]
  have g1 := Q45.gram_decomp u v w b
  have g2 := Q45.gram_decomp u v (F.N 3) w
  have g3 := Q45.gram_decomp u v (F.N 3) b
  rw [hwu, hwv] at g1
  rw [h3u, h3v] at g2 g3
  simp only [mul_zero, sub_zero, zero_mul, zero_add] at g1 g2 g3
  set G := ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2
  have hA : det3 u v w ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at g1
    exact htau ((mul_eq_zero.mp g1).resolve_left hG.ne')
  have hA2 : 0 < det3 u v w ^ 2 := by positivity
  have h3b' : 0 < ⟪b, F.N 3⟫ := by rw [real_inner_comm]; exact h3b
  have key : G * G * (⟪b, w⟫ * ⟪w, F.N 3⟫) = det3 u v w ^ 2 * (G * ⟪b, F.N 3⟫) := by
    linear_combination (G * ⟪w, F.N 3⟫) * g1 + (det3 u v w * det3 u v b) * g2 - det3 u v w ^ 2 * g3
  have hpos : 0 < G * G * (⟪b, w⟫ * ⟪w, F.N 3⟫) := by rw [key]; positivity
  exact pos_of_mul_pos_right hpos (by positivity)

/-- **`236` against `dVE`**: `a3 (f7(x 4) - f7(x 0)) = -f7(x 1) dVE` (`f7(x 2) = f7(x 6) = f7(x 3) = 0`). -/
theorem ie26_f7 (F : S0xFac 9 s0x_S24 x) :
    oblX0 x 3 * (F.f 7 (x 4) - F.f 7 (x 0)) = -F.f 7 (x 1) *
      (oblX0 x 3 * (oblX2 x 4 + oblX6 x 4) - (oblX2 x 3 + oblX6 x 3 - 1) * (oblX0 x 4 - 1)) := by
  have e3 := M4.fac_eval F 7 3
  have e4 := M4.fac_eval F 7 4
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e3
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e4
  linear_combination oblX0 x 3 * e4 - (oblX0 x 4 - 1) * e3

/-- The bracket `K = b4 (a5 - 1 + σ5) - b5 (a4 - 1 + σ4)` of the `D` term of `ie26_P`. -/
noncomputable def ie26K (x : Fin 7 → ℝ³) : ℝ :=
  oblX2 x 4 * (oblX0 x 5 - 1 + oblX2 x 5 + oblX6 x 5) - oblX2 x 5 * (oblX0 x 4 - 1 + oblX2 x 4 + oblX6 x 4)

/-- **Identity `E` with its `D` term** (no tie on `w`):
`dVU ⟪e4, w⟫ = dVE ⟪x 6 - x 4, w⟫ + (a4 - 1 + σ4) ⟪x 3 - x 6, w⟫ + (b4 (a3 + σ3 - 1) - (a4 - 1 + σ4) b3) ⟪x 2 - x 6, w⟫`. -/
theorem ie26_idE (F : S0xFac 9 s0x_S24 x) (w : ℝ³) :
    (oblX0 x 3 * (1 - oblX2 x 4 - oblX6 x 4) + oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1)) * ⟪x 4 - x 0, w⟫ =
      (oblX0 x 3 * (oblX2 x 4 + oblX6 x 4) - (oblX2 x 3 + oblX6 x 3 - 1) * (oblX0 x 4 - 1)) * ⟪x 6 - x 4, w⟫ +
        (oblX0 x 4 - 1 + oblX2 x 4 + oblX6 x 4) * ⟪x 3 - x 6, w⟫ +
        (oblX2 x 4 * (oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1) -
          (oblX0 x 4 - 1 + oblX2 x 4 + oblX6 x 4) * oblX2 x 3) * ⟪x 2 - x 6, w⟫ := by
  rw [inner_sub_left, inner_sub_left, inner_sub_left, inner_sub_left, e26L_q F 3 w, e26L_q F 4 w]
  ring

/-- **`6` below `4` in the K0 view** on `s = 1` (named lemma "IE26P"):
`t Z P = dVU |e4|² - (a4 - 1 + σ4) t ⟪e4, e5⟫ - t K D` with `P = ⟪x 6 - x 4, e4⟫`. -/
theorem ie26_P (F : S0xFac 9 s0x_S24 x) {t : ℝ}
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + t • (x 5 - x 0)) :
    t * e26LZ x * ⟪x 6 - x 4, x 4 - x 0⟫ =
      (oblX0 x 3 * (1 - oblX2 x 4 - oblX6 x 4) + oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1)) *
          ⟪x 4 - x 0, x 4 - x 0⟫ -
        (oblX0 x 4 - 1 + oblX2 x 4 + oblX6 x 4) * t * ⟪x 4 - x 0, x 5 - x 0⟫ -
        t * ie26K x * ⟪x 2 - x 6, x 4 - x 0⟫ := by
  have id := ie26_idE F (x 4 - x 0)
  have hV := e26L_dVE_s1 F hdec
  obtain ⟨ha, hb, hc⟩ := e26L_coords F hdec
  have h34 : x 3 - x 4 = t • (x 5 - x 0) := by
    rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, hdec, one_smul]; abel
  have e36 : ⟪x 3 - x 6, x 4 - x 0⟫ = t * ⟪x 5 - x 0, x 4 - x 0⟫ - ⟪x 6 - x 4, x 4 - x 0⟫ := by
    rw [show x 3 - x 6 = (x 3 - x 4) - (x 6 - x 4) by abel, inner_sub_left, h34, real_inner_smul_left]
  rw [e36, hV, real_inner_comm (x 4 - x 0) (x 5 - x 0)] at id
  have hb' : oblX2 x 3 = oblX2 x 4 + t * oblX2 x 5 := by linarith
  have ha' : oblX0 x 3 = oblX0 x 4 + t * (oblX0 x 5 - 1) := by linarith
  have hc' : oblX6 x 3 = oblX6 x 4 + t * oblX6 x 5 := by linarith
  rw [ha', hb', hc'] at id ⊢
  unfold ie26K e26LZ at *
  linear_combination -id

/-- **`126` is up in the K0 view** for `a4 ≥ 1 < a5` (level 1 off the wall, level 2 on `a4 = 1`). -/
theorem ie26_up5 (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 < oblX0 x 5) : K0Up F 5 := by
  have f0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have e4 := bs_f5_obl F 4
  have e5 := bs_f5_obl F 5
  have i4 := F.inner_sub 5 0 4
  have i5 := F.inner_sub 5 0 5
  rcases h4.lt_or_eq with h4 | h4
  · left; rw [i4, e4]; nlinarith
  · right
    refine ⟨by rw [i4, e4, ← h4]; ring, Or.inl ?_⟩
    rw [i5, e5]; nlinarith

/-- **The K0 view on `E26MFail` with `τ < 0`, `⟪e4, e5⟫ < 0`, `K D ≤ 0`** (named lemma "IE26a"/"IE26d").
Levels `(x 0 - x 4, x 0 - x 5, N3)`; `126` up (`ie26_up5`), `236` down at level 1 (`ie26_f7`, `dVE > 0`), `235` by
`t` (`k0_dn6` / `k0_up6`); rim `2 5 3 4 6` (`t ≤ 1`) or `2 3 4 6` (`t > 1`) with the chain `2 < 6 < 4 < 3 (< 5)`:
`2 < 6` at level 1 (`D > 0`) or level 3 (`D = 0`, `ie26_par`), `6 < 4` by `ie26_P`, `4 < 3` by `t ⟪e4, e5⟫ < 0`,
`3 < 5` by `|e4|² - (1 - t) ⟪e4, e5⟫ > 0`. -/
theorem lexAny_of_ie26K0 (F : S0xFac 9 s0x_S24 x) {t : ℝ} (h4 : 1 ≤ oblX0 x 4) (h5 : 1 < oblX0 x 5)
    (ht0 : 0 < t) (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusBs1 x)
    (hD : 0 ≤ ⟪x 2 - x 6, x 4 - x 0⟫) (htau : ⟪x 0 - x 1, x 2 - x 6⟫ < 0) (hZ : 0 < e26LZ x)
    (hE : ⟪x 4 - x 0, x 5 - x 0⟫ < 0) (hK : ie26K x * ⟪x 2 - x 6, x 4 - x 0⟫ ≤ 0) : Gen.LexAny F := by
  have T := M4.type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hU := e26L_dVU_pos F
  have hV := e26L_dVE_s1 F hdec
  have hVp : 0 < oblX0 x 3 * (oblX2 x 4 + oblX6 x 4) - (oblX2 x 3 + oblX6 x 3 - 1) * (oblX0 x 4 - 1) := by
    rw [hV]; nlinarith [mul_pos ht0 hZ]
  -- facets
  have h5u := ie26_up5 F h4 h5
  have h7d : K0Dn F 7 := by
    left
    have e := ie26_f7 F
    have f1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
    have : 0 < oblX0 x 3 * (F.f 7 (x 4) - F.f 7 (x 0)) := by rw [e]; nlinarith
    have : 0 < F.f 7 (x 4) - F.f 7 (x 0) := pos_of_mul_pos_right this ha3.le
    rw [F.inner_sub 7 0 4]; linarith
  -- rim letters
  have hE4 : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.2 (bs1_e4_ne F)
  have h34 : x 3 - x 4 = t • (x 5 - x 0) := by
    rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, hdec, one_smul]; abel
  have hP : 0 < ⟪x 6 - x 4, x 4 - x 0⟫ := by
    have e := ie26_P F hdec
    have hk4 : 0 < oblX0 x 4 - 1 + oblX2 x 4 + oblX6 x 4 := by linarith
    have : 0 < t * e26LZ x * ⟪x 6 - x 4, x 4 - x 0⟫ := by
      rw [e]; nlinarith [mul_pos hU hE4, mul_pos (mul_pos hk4 ht0) (neg_pos.2 hE), mul_nonneg ht0.le (neg_nonneg.2 hK)]
    exact pos_of_mul_pos_right this (mul_pos ht0 hZ).le
  have l64 : ⟪x 6, x 0 - x 4⟫ < ⟪x 4, x 0 - x 4⟫ := by
    have := bs1_isub (x 6) (x 4) (x 0) (x 4)
    rw [← neg_sub (x 6) (x 4), inner_neg_left] at this; linarith
  have l43 : ⟪x 4, x 0 - x 4⟫ < ⟪x 3, x 0 - x 4⟫ := by
    have := bs1_isub (x 4) (x 3) (x 0) (x 4)
    rw [h34, real_inner_smul_left, real_inner_comm (x 4 - x 0) (x 5 - x 0)] at this
    nlinarith [mul_pos ht0 (neg_pos.2 hE)]
  have l35 : t ≤ 1 → ⟪x 3, x 0 - x 4⟫ < ⟪x 5, x 0 - x 4⟫ := by
    intro ht1
    have := bs1_isub (x 3) (x 5) (x 0) (x 4)
    have e : x 5 - x 3 = (1 - t) • (x 5 - x 0) - (x 4 - x 0) := by
      rw [show x 5 - x 3 = (x 5 - x 0) - (x 3 - x 0) by abel, hdec, one_smul, sub_smul, one_smul]; abel
    rw [e, inner_sub_left, real_inner_smul_left, real_inner_comm (x 4 - x 0) (x 5 - x 0)] at this
    nlinarith [mul_nonneg (sub_nonneg.2 ht1) (neg_nonneg.2 hE.le)]
  have hT' : ⟪x 2, x 0 - x 5⟫ = ⟪x 6, x 0 - x 5⟫ := by
    unfold Q45TieLocusBs1 at hT; rw [inner_sub_right, inner_sub_right] at hT ⊢; linarith
  rcases hD.lt_or_eq with hD1 | hD0
  · have l26 : ⟪x 2, x 0 - x 4⟫ < ⟪x 6, x 0 - x 4⟫ := by
      have := bs1_isub (x 2) (x 6) (x 0) (x 4)
      rw [← neg_sub (x 2) (x 6), inner_neg_left] at this; linarith
    rcases le_or_gt t 1 with ht1 | ht1
    · exact ViewGen.lexAny_of_view F ![.pair 0 4, .pair 0 5, .nrm 3 true] ![0, 0, 0] rimK5 UK5 DnK5 []
        trivial [[(2, 6, 0, .neg)], [(6, 4, 0, .neg)], [(4, 3, 0, .neg)], [(3, 5, 0, .neg)]]
        ⟨l26, l64, l43, l35 ht1⟩ [(5, true), (7, false), (6, false)] ⟨h5u, h7d, k0_dn6 F one_pos ht1 hdec⟩
        [] trivial (by decide)
    · exact ViewGen.lexAny_of_view F ![.pair 0 4, .pair 0 5, .nrm 3 true] ![0, 0, 0] rimK4 UK4 DnK4 []
        trivial [[(2, 6, 0, .neg)], [(6, 4, 0, .neg)], [(4, 3, 0, .neg)]]
        ⟨l26, l64, l43⟩ [(5, true), (7, false), (6, true)] ⟨h5u, h7d, k0_up6 F one_pos ht1 hdec⟩
        [] trivial (by decide)
  · have hpar := ie26_par F hT hD0.symm htau.ne
    have hq : ⟪x 2 - x 6, F.N 3⟫ < 0 := by
      by_contra hc; push Not at hc; nlinarith
    have l26a : ⟪x 2, x 0 - x 4⟫ = ⟪x 6, x 0 - x 4⟫ := by
      have := bs1_isub (x 2) (x 6) (x 0) (x 4)
      rw [← neg_sub (x 2) (x 6), inner_neg_left] at this; linarith
    have l26c : ⟪x 2, F.N 3⟫ < ⟪x 6, F.N 3⟫ := by
      rw [inner_sub_left] at hq; linarith
    rcases le_or_gt t 1 with ht1 | ht1
    · exact ViewGen.lexAny_of_view F ![.pair 0 4, .pair 0 5, .nrm 3 true] ![0, 0, 0] rimK5 UK5 DnK5 []
        trivial [[(2, 6, 0, .zero)], [(2, 6, 1, .zero)], [(2, 6, 2, .neg)], [(6, 4, 0, .neg)], [(4, 3, 0, .neg)],
          [(3, 5, 0, .neg)]]
        ⟨l26a, hT', l26c, l64, l43, l35 ht1⟩ [(5, true), (7, false), (6, false)]
        ⟨h5u, h7d, k0_dn6 F one_pos ht1 hdec⟩ [] trivial (by decide)
    · exact ViewGen.lexAny_of_view F ![.pair 0 4, .pair 0 5, .nrm 3 true] ![0, 0, 0] rimK4 UK4 DnK4 []
        trivial [[(2, 6, 0, .zero)], [(2, 6, 1, .zero)], [(2, 6, 2, .neg)], [(6, 4, 0, .neg)], [(4, 3, 0, .neg)]]
        ⟨l26a, hT', l26c, l64, l43⟩ [(5, true), (7, false), (6, true)] ⟨h5u, h7d, k0_up6 F one_pos ht1 hdec⟩
        [] trivial (by decide)

/-- **The mirror Bs view on `D = 0`** (named lemma "IE26c"): as `bsCondSym_of_s1D` (rim `0 4 3 6 2` of the view
`(x 0 - x 5, x 4 - x 0, -N3)`), with the pair `6 / 2` tied at levels 1 and 2 and decided at level 3 by
`⟪x 2 - x 6, N3⟫ < 0` (`ie26_par` with `τ < 0`). -/
theorem bsCondSym_of_s1D0 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : s = 1) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusBs1 x)
    (hB : 0 < ⟪x 3 - x 6, x 5 - x 0⟫) (hD : ⟪x 2 - x 6, x 4 - x 0⟫ = 0)
    (hq : ⟪x 2 - x 6, F.N 3⟫ < 0) (hE : 0 < ⟪x 4 - x 0, x 5 - x 0⟫)
    (ha : 1 < oblX0 x 5 ∨ (oblX0 x 5 = 1 ∧ oblX0 x 4 = 1)) : BsCondSym F s := by
  refine ⟨ha, Or.inl hs.le, fun h => absurd h (by rw [hs]; exact lt_irrefl 1), fun _ => ?_⟩
  have h34 : x 3 - x 4 = t • (x 5 - x 0) := by
    rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, hdec, hs, one_smul]; abel
  have hE5 : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.2 (bs1_e5_ne F)
  have zv : ∀ i : ZMod 5, bsZ (Sym.sym24 F) rimBB i =
      (⟪x (Sym.pi24 (rimBB i)), x (Sym.pi24 0) - x (Sym.pi24 4)⟫,
        ⟪x (Sym.pi24 (rimBB i)), x (Sym.pi24 5) - x (Sym.pi24 0)⟫, ⟪x (Sym.pi24 (rimBB i)), -F.N (Sym.sig24 3)⟫) :=
    fun i => rfl
  have r0 : rimBB 0 = 0 := rfl
  have r1 : rimBB 1 = 5 := rfl
  have r2 : rimBB 2 = 3 := rfl
  have r3 : rimBB 3 = 2 := rfl
  have r4 : rimBB 4 = 6 := rfl
  -- level-1 facts along `x 0 - x 5`
  have L10 : ⟪x 4, x 0 - x 5⟫ < ⟪x 0, x 0 - x 5⟫ := by
    have := bs1_isub (x 0) (x 4) (x 0) (x 5)
    linarith
  have L21 : ⟪x 3, x 0 - x 5⟫ < ⟪x 4, x 0 - x 5⟫ := by
    have := bs1_isub (x 4) (x 3) (x 0) (x 5)
    rw [show x 3 - x 4 = t • (x 5 - x 0) from h34, real_inner_smul_left] at this
    nlinarith [mul_pos ht0 hE5]
  have L23 : ⟪x 3, x 0 - x 5⟫ < ⟪x 6, x 0 - x 5⟫ := by
    have := bs1_isub (x 3) (x 6) (x 0) (x 5)
    rw [← neg_sub (x 3) (x 6), inner_neg_left] at this
    linarith
  have T34 : ⟪x 6, x 0 - x 5⟫ = ⟪x 2, x 0 - x 5⟫ := by
    unfold Q45TieLocusBs1 at hT
    rw [inner_sub_right, inner_sub_right] at hT ⊢
    linarith
  have M34 : ⟪x 6, x 4 - x 0⟫ = ⟪x 2, x 4 - x 0⟫ := by
    rw [inner_sub_left] at hD; linarith
  have M34c : ⟪x 6, -F.N 3⟫ < ⟪x 2, -F.N 3⟫ := by
    rw [inner_neg_right, inner_neg_right, real_inner_comm, real_inner_comm (F.N 3)]
    rw [real_inner_comm, inner_sub_right] at hq; linarith
  have N02 : ⟪x 0, -F.N 3⟫ ≠ ⟪x 2, -F.N 3⟫ := by
    have e := F.inner_sub 3 2 0
    rw [F.zero 3 0 (by decide)] at e
    have f2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
    rw [inner_neg_right, inner_neg_right, real_inner_comm, real_inner_comm (F.N 3)]
    rw [inner_sub_right] at e
    intro h; linarith
  have h10 : LexLt3 (bsZ (Sym.sym24 F) rimBB 1) (bsZ (Sym.sym24 F) rimBB 0) := by
    rw [zv, zv, r0, r1]; simp only [Sym.pi24_0, Sym.pi24_4, Sym.pi24_5]
    exact Or.inl (by linarith)
  have h21 : LexLt3 (bsZ (Sym.sym24 F) rimBB 2) (bsZ (Sym.sym24 F) rimBB 1) := by
    rw [zv, zv, r1, r2]; simp only [Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
    exact Or.inl (by linarith)
  have h23 : LexLt3 (bsZ (Sym.sym24 F) rimBB 2) (bsZ (Sym.sym24 F) rimBB 3) := by
    rw [zv, zv, r2, r3]; simp only [Sym.pi24_0, Sym.pi24_2, Sym.pi24_3, Sym.pi24_4]
    exact Or.inl (by linarith)
  have h34' : LexLt3 (bsZ (Sym.sym24 F) rimBB 3) (bsZ (Sym.sym24 F) rimBB 4) := by
    rw [zv, zv, r3, r4]; simp only [Sym.pi24_0, Sym.pi24_2, Sym.pi24_4, Sym.pi24_5, Sym.pi24_6, Sym.sig24_3]
    exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
  have h04 : LexLt3 (bsZ (Sym.sym24 F) rimBB 0) (bsZ (Sym.sym24 F) rimBB 4) ∨
      LexLt3 (bsZ (Sym.sym24 F) rimBB 4) (bsZ (Sym.sym24 F) rimBB 0) := by
    refine e26L_lex_total (p := bsZ (Sym.sym24 F) rimBB 0) (q := bsZ (Sym.sym24 F) rimBB 4) ?_
    rw [zv, zv, r0, r4]; simp only [Sym.pi24_0, Sym.pi24_6, Sym.sig24_3]
    exact N02
  have h20 := lexLt3_trans' h21 h10
  refine robUniLex_five_dw4 _ h10 h21 h20 h34' ?_
  rcases h04 with h | h
  · exact Or.inl ⟨h, lexLt3_trans' h10 h, lexLt3_trans' h20 h⟩
  · exact Or.inr ⟨h, lexLt3_trans' h34' h⟩


/-- **The `E26M` piece with `τ < 0` is a lex cell** off `⟪e4, e5⟫ = 0` and `K D > 0` (named lemma "IE26"):
`⟪e4, e5⟫ > 0` forces `D = 0` (mirror Bs view, `bsCondSym_of_s1D0`), `⟪e4, e5⟫ < 0` gives the K0 view
(`lexAny_of_ie26K0`); `Z > 0` from `τ Z < 0`. -/
theorem lexAny_of_e26MFail (F : S0xFac 9 s0x_S24 x) {t : ℝ} (h4 : 1 ≤ oblX0 x 4)
    (hb1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusBs1 x)
    (hB : 0 < ⟪x 3 - x 6, x 5 - x 0⟫) (hF : E26MFail x) (htau : ⟪x 0 - x 1, x 2 - x 6⟫ < 0)
    (hE0 : ⟪x 4 - x 0, x 5 - x 0⟫ ≠ 0) (hK : ie26K x * ⟪x 2 - x 6, x 4 - x 0⟫ ≤ 0) : Gen.LexAny F := by
  have h5 := e26M_a5_gt F ht0 hdec hb1
  obtain ⟨hD, hTZ, hDE⟩ := hF
  have hZ : 0 < e26LZ x := by
    by_contra hc; push Not at hc; nlinarith
  rcases hE0.lt_or_gt with hE | hE
  · exact lexAny_of_ie26K0 F h4 h5 ht0 hdec hT hD htau hZ hE hK
  · have hD0 : ⟪x 2 - x 6, x 4 - x 0⟫ = 0 := hDE.resolve_right (not_le.2 hE)
    have hq : ⟪x 2 - x 6, F.N 3⟫ < 0 := by
      have := ie26_par F hT hD0 htau.ne
      by_contra hc; push Not at hc; nlinarith
    exact lexAny_of_bsView_sym F (bsViewOK_sym_of F one_pos ht0 hdec
      (bsCondSym_of_s1D0 F (s := 1) rfl ht0 hdec hT hB hD0 hq hE (Or.inl h5)))

/-! ### The residue: `τ > 0`, the face angle `⟪e4, e5⟫ = 0`, and `K D > 0` -/

/-- `E26MFail` off `lexAny_of_e26MFail`: `τ > 0` (the `D15` / mirror `D02` stratum), `⟪e4, e5⟫ = 0`, or
`K D > 0`. -/
def E26M12Fail (x : Fin 7 → ℝ³) : Prop :=
  E26MFail x ∧ (0 < ⟪x 0 - x 1, x 2 - x 6⟫ ∨ ⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∨
    0 < ie26K x * ⟪x 2 - x 6, x 4 - x 0⟫)

/-- **Off every lex cell the `E26M` point is in `E26M12Fail`** (`τ ≠ 0` from `τ Z < 0`). -/
theorem e26M12Fail_of (F : S0xFac 9 s0x_S24 x) {t : ℝ} (h4 : 1 ≤ oblX0 x 4)
    (hb1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusBs1 x)
    (hB : 0 < ⟪x 3 - x 6, x 5 - x 0⟫) (hF : E26MFail x) (hL : ¬ Gen.LexAny F) : E26M12Fail x := by
  refine ⟨hF, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2, h3⟩ := hc
  have htau : ⟪x 0 - x 1, x 2 - x 6⟫ < 0 := by
    rcases h1.lt_or_eq with h | h
    · exact h
    · have := hF.2.1; rw [h, zero_mul] at this; exact absurd this (lt_irrefl 0)
  exact hL (lexAny_of_e26MFail F h4 hb1 ht0 hdec hT hB hF htau h2 h3)

/-- The `s = 1` side of the narrowed residue. -/
def E26M12Res1 (x : Fin 7 → ℝ³) (s : ℝ) : Prop :=
  s = 1 → Q45TieLocusBs1 x → 0 < ⟪x 3 - x 6, x 5 - x 0⟫ → E26M12Fail x

/-- Both sides: `s = 1` and its mirror `t = 1` (`x ∘ pi24`). -/
def E26M12Res (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  E26M12Res1 x s ∧ E26M12Res1 (x ∘ Sym.pi24) t

/-- **`E26MRes` off every lex cell is in `E26M12Res`** (`e26M12Fail_of` for `F` and `Sym.sym24 F`). -/
theorem e26M12Res_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hs0 : 0 < s) (ht0 : 0 < t)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h : E26MRes x s t) (hL : ¬ Gen.LexAny F) :
    E26M12Res x s t := by
  constructor
  · intro hs hT hB
    subst hs
    exact e26M12Fail_of F h4 b1 ht0 hdec hT hB (h.1 rfl hT hB) hL
  · intro ht hT hB
    subst ht
    have hdec' : (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 0 =
        (1 : ℝ) • ((x ∘ Sym.pi24) 4 - (x ∘ Sym.pi24) 0) + s • ((x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0) := by
      simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
      rw [hdec]; abel
    have hL' : ¬ Gen.LexAny (Sym.sym24 F) := fun hc => hL (Sym.lexAny_sym F hc)
    have b1' : oblX0 (x ∘ Sym.pi24) 4 * oblX6 (x ∘ Sym.pi24) 3 - oblX0 (x ∘ Sym.pi24) 3 * oblX6 (x ∘ Sym.pi24) 4 < 0 := by
      rw [Sym.oblX0_comp_pi24, Sym.oblX0_comp_pi24, Sym.oblX6_comp_pi24, Sym.oblX6_comp_pi24, Sym.pi24_3, Sym.pi24_4]
      linarith
    have h4' : 1 ≤ oblX0 (x ∘ Sym.pi24) 4 := by rw [Sym.oblX0_comp_pi24, Sym.pi24_4]; exact h5
    exact e26M12Fail_of (Sym.sym24 F) h4' b1' hs0 hdec' hT hB (h.2 rfl hT hB) hL'

/-- `Q45ResWR10` with the `τ < 0` part of the `E26M` piece removed (`E26M12Res` at its decomposition). -/
def Q45ResWR12 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR10 F ∧ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧
    E26M12Res x s t

/-- **`Q45ResWR10` off every lex cell is in `Q45ResWR12`** under the open-region bounds. -/
theorem q45ResWR12_of_R10 {F : S0xFac 9 s0x_S24 x} (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) (h : Q45ResWR10 F) (hL : ¬ Gen.LexAny F) :
    Q45ResWR12 F := by
  refine ⟨h, ?_⟩
  obtain ⟨s, t, hs, ht, hst, hd, hE⟩ := h.2
  exact ⟨s, t, hs, ht, hst, hd, e26M12Res_of F h4 h5 hs ht b1 b2 hd hE hL⟩

/-- [OPEN] **The special piece with the `τ < 0` part of `E26M` closed (IMPE26), Rupert form**: `OpenSpecialR10`
with `Q45ResWR12` in place of `Q45ResWR10` (equivalent: `openSpecialR12_iff_R10`). -/
def OpenSpecialR12 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR12 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR12 ↔ OpenSpecialR10` (a lex cell gives `IsRupert` directly). -/
theorem openSpecialR12_iff_R10 : OpenSpecialR12 ↔ OpenSpecialR10 := by
  constructor
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    by_cases hL : Gen.LexAny F
    · exact EM.isRupert_of_lexAny F hL
    · exact h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR12_of_R10 h4 h5 b1 b2 hr hL) hF
  · exact fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF

/-- [PROVED] Generic + special (IMPE26) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R12 (h1 : OpenOB1) (h2 : OpenSpecialR12) : Open24Rupert :=
  open24Rupert_of_split_R10 h1 (openSpecialR12_iff_R10.1 h2)

end IE26

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR12` (IMPE26). -/
theorem open24Rupert_of_cellCoverEmpty28_R12 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR12) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R10 hN (OSpec.openSpecialR12_iff_R10.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR12`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R12 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR12) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R10 hN (OSpec.openSpecialR12_iff_R10.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR12`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R12 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR12) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R10 hN (OSpec.openSpecialR12_iff_R10.1 hS)

end Minimality.T24.Cell
