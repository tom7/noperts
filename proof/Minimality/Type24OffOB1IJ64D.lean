module

public import Minimality.Type24OffOB1IJ64C

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the right-angle `64` tie, the obtuse-`e5` half (job IMPJ64D)

nopert229 notes/RESMAP-OFFOB1.md section IMPJ64D.  `J64Right` (Type24OffOB1IJ64C.lean) left the `64` tie
(`x 6 - x 4 ⊥ e4, e5`) with a RIGHT angle `0 4 3` (and the mirror `52` tie with a right angle `0 5 3`).  There the
three facets at `x 4` are pairwise perpendicular (a cube corner): `N8 ∥ e4`, `N4 ∥ x 4 - x 3`, `N3 ∥ x 4 - x 6`.

* **`J64RN4`** (`lexAny_of_j64RN4`): on the tie with the right angle, `⟪e4, e5⟫ < 0`, `a4, a5 ≥ 1` not both `= 1`, and
  the rim letter "`5` above `3` or above `2` along `-N4`", the view `(-N4, x 4 - x 0, -N3)` is a lex cell.  Through
  `j64_n4_prop` (`-N4 = κ dA`): `012 016 025 126` down, `235` up (`s ⟪N6, dA⟫ = -f235(x 0) (|e4|² - ⟪e4, e5⟫)` by the
  right angle), `236` up (`t ⟪N7, dA⟫ = -|e4|² f236(x 4)`, the angle term vanishes), `346` edge-on (`t ⟪N8, dA⟫ = 0`)
  and up at level 2, `0345` edge-on at levels 1, 2 and down at level 3.  Rim `2 5 3 4 6`: `4 6` at the bottom
  (`6 ~ 4` at levels 1, 2 by the tie, `4 < 6` at level 3), `3 < 5` iff `t < 1` at level 1 (`⟪x 5 - x 3, dA⟫ =
  (1 - t) G`), so the letter is needed only for `t ≥ 1`.
* Residue `Q45ResWR29 = Q45ResWR25 ∧ J64RightL F` (`J64RightL`: the right-angle tie only with `⟪e4, e5⟫ ≥ 0`, the
  double wall, or `5` below `3` and `2` along `-N4`), **`OpenSpecialR29`** `↔ OpenSpecialR25`, chains `_R29`.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IJ64D
open Minimality.LexCell Minimality.GenRev Minimality.T24.ViewGen

def rimRN4 : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]
def URN4 : Finset (Fin 9) := {6, 7, 8}
def DnRN4 : Finset (Fin 9) := {0, 1, 2, 3, 4, 5}

set_option maxHeartbeats 1000000 in
/-- **The `-N4` view closes the right-angle `64` tie with `⟪e4, e5⟫ < 0`** (`J64RN4`): on the tie with the right angle
`0 4 3`, `⟪e4, e5⟫ < 0`, `a4, a5 ≥ 1` (one strict) and `5` above `3` or `2` along `-N4`, the view
`(-N4, x 4 - x 0, -N3)` is a lex cell (rim `2 5 3 4 6`). -/
theorem lexAny_of_j64RN4 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hcn : ⟪x 4 - x 0, x 5 - x 0⟫ < 0) (ha4 : 1 ≤ oblX0 x 4) (ha5 : 1 ≤ oblX0 x 5)
    (ha : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (hlet : ⟪x 3, -F.N 4⟫ < ⟪x 5, -F.N 4⟫ ∨ ⟪x 2, -F.N 4⟫ < ⟪x 5, -F.N 4⟫) : Gen.LexAny F := by
  obtain ⟨s, t, hs0, ht0, _hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  obtain ⟨κ, hκ, hN⟩ := j64_n4_prop F h4 h5
  set E := ⟪x 4 - x 0, x 4 - x 0⟫ with hE
  set c := ⟪x 4 - x 0, x 5 - x 0⟫ with hc
  have hE0 : 0 < E := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have hacI : ⟪x 0 - x 4, x 3 - x 4⟫ = (1 - s) * E - t * c := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, j64_d34 hdec, inner_neg_left, inner_add_right,
      real_inner_smul_right, real_inner_smul_right]; ring
  have hR : (1 - s) * E = t * c := by linarith
  have ev5 : ∀ v : Fin 7, F.f 5 (x v) = oblX0 x v * F.f 5 (x 0) := by
    intro v
    have e := M4.fac_eval F 5 v
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
    rw [e]; ring
  have ev1 : ∀ v : Fin 7, F.f 1 (x v) = oblX2 x v * F.f 1 (x 2) := by
    intro v
    have e := M4.fac_eval F 1 v
    rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e
    rw [e]; ring
  have ev0 : ∀ v : Fin 7, F.f 0 (x v) = oblX6 x v * F.f 0 (x 6) := by
    intro v
    have e := M4.fac_eval F 0 v
    rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e
    rw [e]; ring
  have P5 := F.neg 5 0 (by decide)
  have P1 := F.neg 1 2 (by decide)
  have P0 := F.neg 0 6 (by decide)
  have b4p : 0 < oblX2 x 4 := by have := F.neg 1 4 (by decide); rw [ev1 4] at this; nlinarith
  have b5p : 0 < oblX2 x 5 := by have := F.neg 1 5 (by decide); rw [ev1 5] at this; nlinarith
  have c4p : 0 < oblX6 x 4 := by have := F.neg 0 4 (by decide); rw [ev0 4] at this; nlinarith
  have c5p : 0 < oblX6 x 5 := by have := F.neg 0 5 (by decide); rw [ev0 5] at this; nlinarith
  -- level-1 facet values (`⟪N t, -N4⟫ = κ ⟪N t, dA⟫`)
  have q0 : ⟪F.N 0, -F.N 4⟫ < 0 := by
    have key : ⟪F.N 0, -F.N 4⟫ = κ * ((E * oblX6 x 5 - c * oblX6 x 4) * F.f 0 (x 6)) := by
      rw [hN, F.inner_sub 0 5 0, F.inner_sub 0 4 0, ev0 5, ev0 4, F.zero 0 0 (by decide)]; ring
    have m1 := mul_pos hE0 c5p
    have m2 := mul_pos (by linarith : (0 : ℝ) < -c) c4p
    have : 0 < E * oblX6 x 5 - c * oblX6 x 4 := by rw [neg_mul] at m2; linarith
    rw [key]; exact mul_neg_of_pos_of_neg hκ (mul_neg_of_pos_of_neg this P0)
  have q1 : ⟪F.N 1, -F.N 4⟫ < 0 := by
    rw [hN, F.inner_sub 1 5 0, F.inner_sub 1 4 0, F.zero 1 0 (by decide), ev1 5, ev1 4]
    have : 0 < E * oblX2 x 5 - c * oblX2 x 4 := by nlinarith
    nlinarith [mul_pos hκ (mul_pos this (by linarith : (0 : ℝ) < -F.f 1 (x 2)))]
  have q2 : ⟪F.N 2, -F.N 4⟫ < 0 := by
    rw [hN, F.inner_sub 2 5 0, F.inner_sub 2 4 0, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]
    nlinarith [mul_pos hκ (mul_pos (by linarith : (0 : ℝ) < -c) (by linarith [F.neg 2 4 (by decide)] :
      (0 : ℝ) < -F.f 2 (x 4)))]
  have q3 : ⟪F.N 3, -F.N 4⟫ = 0 := by
    rw [hN, F.inner_sub 3 5 0, F.inner_sub 3 4 0, F.zero 3 5 (by decide), F.zero 3 4 (by decide),
      F.zero 3 0 (by decide)]; ring
  have q5 : ⟪F.N 5, -F.N 4⟫ < 0 := by
    have key : ⟪F.N 5, -F.N 4⟫ = κ * ((E * (oblX0 x 5 - 1) - c * (oblX0 x 4 - 1)) * F.f 5 (x 0)) := by
      rw [hN, F.inner_sub 5 5 0, F.inner_sub 5 4 0, ev5 5, ev5 4]; ring
    have : 0 < E * (oblX0 x 5 - 1) - c * (oblX0 x 4 - 1) := by
      rcases ha with h | h
      · nlinarith [mul_nonneg hE0.le (by linarith : (0 : ℝ) ≤ oblX0 x 5 - 1)]
      · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -c) (by linarith : (0 : ℝ) ≤ oblX0 x 4 - 1)]
    rw [key]; exact mul_neg_of_pos_of_neg hκ (mul_neg_of_pos_of_neg this P5)
  have q6 : 0 < ⟪F.N 6, -F.N 4⟫ := by
    have k6 := k0_f6 F hdec
    have key : s * ⟪F.N 6, -F.N 4⟫ = κ * (-F.f 6 (x 0) * (s * E + (t - 1) * c)) := by
      rw [hN, F.inner_sub 6 5 0, F.inner_sub 6 4 0, F.zero 6 5 (by decide)]
      rw [F.inner_sub 6 0 4] at k6
      linear_combination (κ * c) * k6
    have z : 0 < s * E + (t - 1) * c := by nlinarith
    have : 0 < s * ⟪F.N 6, -F.N 4⟫ := by
      rw [key]; exact mul_pos hκ (mul_pos (by linarith [F.neg 6 0 (by decide)]) z)
    exact pos_of_mul_pos_right this hs0.le
  have q7 : 0 < ⟪F.N 7, -F.N 4⟫ := by
    have h3 := congrArg (fun v => ⟪F.N 7, v⟫) hdec
    simp only [inner_add_right, real_inner_smul_right] at h3
    rw [F.inner_sub 7 3 0, F.inner_sub 7 4 0, F.inner_sub 7 5 0, F.zero 7 3 (by decide)] at h3
    have key : t * ⟪F.N 7, -F.N 4⟫ =
        κ * ((F.f 7 (x 4) - F.f 7 (x 0)) * ((1 - s) * E - t * c) - E * F.f 7 (x 4)) := by
      rw [hN, F.inner_sub 7 5 0, F.inner_sub 7 4 0]
      linear_combination (-(κ * E)) * h3
    have : 0 < t * ⟪F.N 7, -F.N 4⟫ := by
      rw [key, ← hacI, hra, mul_zero, zero_sub]
      exact mul_pos hκ (by nlinarith [F.neg 7 4 (by decide)])
    exact pos_of_mul_pos_right this ht0.le
  have q8 : ⟪F.N 8, -F.N 4⟫ = 0 := by
    have k := j64_f8_05 F hdec
    have key : t * ⟪F.N 8, -F.N 4⟫ = κ * (-F.f 8 (x 0) * ((1 - s) * E - t * c)) := by
      rw [hN, F.inner_sub 8 5 0, F.inner_sub 8 4 0, F.zero 8 4 (by decide)]
      linear_combination (-κ * E) * k
    rw [← hacI, hra, mul_zero, mul_zero] at key
    rcases mul_eq_zero.mp key with h | h
    · linarith
    · exact h
  -- rim: `6 ~ 4` at level 2 (the tie)
  have r64 : ⟪x 6, x 4 - x 0⟫ = ⟪x 4, x 4 - x 0⟫ := by
    have := h4; rw [inner_sub_left] at this; linarith
  exact lexAny_of_view F ![.nrm 4 false, .pair 4 0, .nrm 3 false] ![0, 0, 0] rimRN4 URN4 DnRN4
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (3, 0, .zero), (5, 0, .neg), (6, 0, .pos), (7, 0, .pos),
      (8, 0, .zero)]
    ⟨q0, q1, q2, q3, q5, q6, q7, q8⟩ [[(6, 4, 1, .zero)], [(3, 5, 0, .neg), (2, 5, 0, .neg)]] ⟨r64, hlet⟩
    [] trivial [] trivial (by decide)

/-- **On the `64` tie, `⟪N126, N0345⟫ < 0`**: `x 6 - x 4` and `N3` are both `⊥ e4, e5` (Gram:
`⟪N5, N3⟫ ⟪N3, x 6 - x 4⟫ = |N3|² ⟪N5, x 6 - x 4⟫`), `f0345(x 6) < 0` and `f126(x 6) - f126(x 4) = -f126(x 4) > 0`. -/
theorem j64_n5n3 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) : ⟪F.N 5, F.N 3⟫ < 0 := by
  set u := x 4 - x 0 with hu
  set v := x 5 - x 0 with hv
  set d := x 6 - x 4 with hd
  have hu0 : u ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have n3u : ⟪F.N 3, u⟫ = 0 := by
    rw [hu, F.inner_sub 3 4 0, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have n3v : ⟪F.N 3, v⟫ = 0 := by
    rw [hv, F.inner_sub 3 5 0, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  have n4u : ⟪F.N 4, u⟫ = 0 := by
    rw [hu, F.inner_sub 4 4 0, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
  have n4v : ⟪F.N 4, v⟫ ≠ 0 := by
    rw [hv, F.inner_sub 4 5 0, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)]
  have hG := Q45.gram_pos u v (F.N 4) hu0 n4u n4v
  set G := ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2
  have g1 := Q45.gram_decomp u v (F.N 3) (F.N 5)
  have g2 := Q45.gram_decomp u v d (F.N 5)
  have g3 := Q45.gram_decomp u v (F.N 3) (F.N 3)
  have g4 := Q45.gram_decomp u v d (F.N 3)
  rw [n3u, n3v] at g1 g3
  rw [h4, h5] at g2 g4
  have key : G * G * (⟪F.N 5, F.N 3⟫ * ⟪F.N 3, d⟫ - ⟪F.N 3, F.N 3⟫ * ⟪F.N 5, d⟫) = 0 := by
    linear_combination (G * ⟪F.N 3, d⟫) * g1 + (det3 u v (F.N 3) * det3 u v (F.N 5)) * g4 -
      (G * ⟪F.N 5, d⟫) * g3 - (det3 u v (F.N 3) * det3 u v (F.N 3)) * g2
  have hX : ⟪F.N 5, F.N 3⟫ * ⟪F.N 3, d⟫ = ⟪F.N 3, F.N 3⟫ * ⟪F.N 5, d⟫ := by
    have := (mul_eq_zero.mp key).resolve_left (mul_ne_zero hG.ne' hG.ne'); linarith
  have e3 : ⟪F.N 3, d⟫ < 0 := by
    rw [hd, F.inner_sub 3 6 4, F.zero 3 4 (by decide)]; linarith [F.neg 3 6 (by decide)]
  have e5 : 0 < ⟪F.N 5, d⟫ := by
    rw [hd, F.inner_sub 5 6 4, F.zero 5 6 (by decide)]; linarith [F.neg 5 4 (by decide)]
  have hN3 : 0 < ⟪F.N 3, F.N 3⟫ := by
    have : F.N 3 ≠ 0 := by
      intro h; rw [h, inner_zero_left] at e3; exact lt_irrefl _ e3
    exact real_inner_self_pos.mpr this
  by_contra hc; push Not at hc
  nlinarith [mul_pos hN3 e5, mul_nonneg hc (by linarith : (0 : ℝ) ≤ -⟪F.N 3, d⟫)]

def rimRE4 : ZMod 4 → Fin 7 := ![0, 5, 2, 6]
def URE4 : Finset (Fin 9) := {3, 4, 6, 7, 8}
def DnRE4 : Finset (Fin 9) := {0, 1, 2, 5}

set_option maxHeartbeats 1000000 in
/-- **The `e4` view closes the right-angle `64` tie when `235` is up along `e4`** (`J64RE4`, i.e. `t < 1`): with
`a4 ≥ 1` and `5` below `0` or below `2` along `e4`, the view `(x 4 - x 0, N3, N4)` is a lex cell.  At the corner
`N3 ⊥ N4` (`j64_n4_prop`), so `046` is edge-on at levels 1, 2 and up at level 3; `236` is up along `e4` for `t < 1`
(`s (f236(x 4) - f236(x 0)) = (t - 1) f236(x 0) - t f236(x 5)`); rim `0 5 2 6` (the down facets `012 016 025 126`). -/
theorem lexAny_of_j64RE4 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (ha4 : 1 ≤ oblX0 x 4) (h235 : 0 < ⟪F.N 6, x 4 - x 0⟫)
    (hlet : ⟪x 5, x 4 - x 0⟫ < ⟪x 0, x 4 - x 0⟫ ∨ ⟪x 5, x 4 - x 0⟫ < ⟪x 2, x 4 - x 0⟫) : Gen.LexAny F := by
  obtain ⟨s, t, hs0, ht0, _hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  obtain ⟨κ, _hκ, hN⟩ := j64_n4_prop F h4 h5
  have ha : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have q0 : ⟪F.N 0, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub 0 4 0, F.zero 0 0 (by decide)]; linarith [F.neg 0 4 (by decide)]
  have q1 : ⟪F.N 1, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub 1 4 0, F.zero 1 0 (by decide)]; linarith [F.neg 1 4 (by decide)]
  have q2 : ⟪F.N 2, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub 2 4 0, F.zero 2 0 (by decide)]; linarith [F.neg 2 4 (by decide)]
  have l5 : LexPos3 (-⟪F.N 5, x 4 - x 0⟫) (-⟪F.N 5, F.N 3⟫) (-⟪F.N 5, F.N 4⟫) := by
    have e := M4.fac_eval F 5 4
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
    have v5 : ⟪F.N 5, x 4 - x 0⟫ = (oblX0 x 4 - 1) * F.f 5 (x 0) := by rw [F.inner_sub 5 4 0, e]; ring
    rcases ha4.lt_or_eq with h | h
    · left; rw [v5]; nlinarith [F.neg 5 0 (by decide)]
    · right; refine ⟨by rw [v5, ← h]; ring, Or.inl ?_⟩
      linarith [j64_n5n3 F h4 h5]
  -- `235` up along `e4` means `t < 1`
  have ht1 : t < 1 := by
    have k6 := k0_f6 F hdec
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_right] at k6
    by_contra hc; push Not at hc
    nlinarith [mul_pos hs0 h235, mul_nonneg (by linarith : (0 : ℝ) ≤ t - 1)
      (by linarith [F.neg 6 0 (by decide)] : (0 : ℝ) ≤ -F.f 6 (x 0))]
  have q7 : 0 < ⟪F.N 7, x 4 - x 0⟫ := by
    have k7 := bs_f7 F hdec
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_right, neg_neg] at k7
    have : 0 < s * ⟪F.N 7, x 4 - x 0⟫ := by
      rw [k7]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) (by linarith [F.neg 7 0 (by decide)] :
        (0 : ℝ) ≤ -F.f 7 (x 0)), mul_pos ht0 (by linarith [F.neg 7 5 (by decide)] : (0 : ℝ) < -F.f 7 (x 5))]
    exact pos_of_mul_pos_right this hs0.le
  have q8 : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
    rw [F.inner_sub 8 4 0, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)]
  have h43 : ⟪F.N 4, F.N 3⟫ = 0 := by
    have e := hN (F.N 3)
    rw [F.inner_sub 3 5 0, F.inner_sub 3 4 0, F.zero 3 5 (by decide), F.zero 3 4 (by decide),
      F.zero 3 0 (by decide), inner_neg_right] at e
    rw [real_inner_comm]; linarith
  have r06 : ⟪x 0, x 4 - x 0⟫ < ⟪x 6, x 4 - x 0⟫ := by
    have e : ⟪x 6 - x 0, x 4 - x 0⟫ = ⟪x 6 - x 4, x 4 - x 0⟫ + ⟪x 4 - x 0, x 4 - x 0⟫ := by
      rw [← inner_add_left]; congr 1; abel
    rw [h4, inner_sub_left] at e; linarith
  exact lexAny_of_view F ![.pair 4 0, .nrm 3 true, .nrm 4 true] 0 rimRE4 URE4 DnRE4
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (4, 1, .zero), (6, 0, .pos), (7, 0, .pos), (8, 0, .pos)]
    ⟨q0, q1, q2, h43, h235, q7, q8⟩ [[(0, 6, 0, .neg)], [(5, 0, 0, .neg), (5, 2, 0, .neg)]] ⟨r06, hlet⟩
    [(5, false)] l5 [] trivial (by decide)

end IJ64D

end Minimality.T24.OSpec

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IJ64DRes
open Minimality.LexCell

/-- What is left of the right-angle `64` tie (`J64Right`) after `J64RN4` and `J64RE4`: on the tie with the right
angle `0 4 3`, `J64RN4` fails (`⟪e4, e5⟫ ≥ 0`, or the double wall `a4 = a5 = 1`, or `5` below `3` and `2` along `-N4`)
and `J64RE4` fails (`235` not up along `e4`, i.e. `t ≥ 1`, or `5` not below `0` or `2` along `e4`). -/
def J64RL {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 → ⟪x 0 - x 4, x 3 - x 4⟫ = 0 →
    (0 ≤ ⟪x 4 - x 0, x 5 - x 0⟫ ∨ (oblX0 x 4 ≤ 1 ∧ oblX0 x 5 ≤ 1) ∨
      (⟪x 5, -F.N 4⟫ ≤ ⟪x 3, -F.N 4⟫ ∧ ⟪x 5, -F.N 4⟫ ≤ ⟪x 2, -F.N 4⟫)) ∧
    (⟪F.N 6, x 4 - x 0⟫ ≤ 0 ∨ (⟪x 0, x 4 - x 0⟫ ≤ ⟪x 5, x 4 - x 0⟫ ∧ ⟪x 2, x 4 - x 0⟫ ≤ ⟪x 5, x 4 - x 0⟫))

/-- **Without a lex cell the right-angle `64` tie satisfies `J64RL`** (`lexAny_of_j64RN4`, `lexAny_of_j64RE4`). -/
theorem j64RL_of (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (ha4 : 1 ≤ oblX0 x 4)
    (ha5 : 1 ≤ oblX0 x 5) : J64RL F := by
  intro h4 h5 hra
  refine ⟨?_, ?_⟩
  · rcases le_or_gt 0 ⟪x 4 - x 0, x 5 - x 0⟫ with hc | hc
    · exact Or.inl hc
    by_cases hdw : oblX0 x 4 ≤ 1 ∧ oblX0 x 5 ≤ 1
    · exact Or.inr (Or.inl hdw)
    refine Or.inr (Or.inr ?_)
    by_contra hn
    have ha : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5 := by
      rcases not_and_or.mp hdw with h | h
      · exact Or.inl (not_le.mp h)
      · exact Or.inr (not_le.mp h)
    have hlet : ⟪x 3, -F.N 4⟫ < ⟪x 5, -F.N 4⟫ ∨ ⟪x 2, -F.N 4⟫ < ⟪x 5, -F.N 4⟫ := by
      rcases not_and_or.mp hn with h | h
      · exact Or.inl (not_le.mp h)
      · exact Or.inr (not_le.mp h)
    exact hL (lexAny_of_j64RN4 F h4 h5 hra hc ha4 ha5 ha hlet)
  · by_cases h2 : ⟪F.N 6, x 4 - x 0⟫ ≤ 0
    · exact Or.inl h2
    refine Or.inr ?_
    by_contra hn
    have hlet : ⟪x 5, x 4 - x 0⟫ < ⟪x 0, x 4 - x 0⟫ ∨ ⟪x 5, x 4 - x 0⟫ < ⟪x 2, x 4 - x 0⟫ := by
      rcases not_and_or.mp hn with h | h
      · exact Or.inl (not_le.mp h)
      · exact Or.inr (not_le.mp h)
    exact hL (lexAny_of_j64RE4 F h4 h5 ha4 (not_le.mp h2) hlet)

/-- The right-angle ties narrowed on both sides: `J64RL F` (the `64` tie) and `J64RL (π24 F)` (the `52` tie with the
right angle `0 5 3`). -/
def J64RightL {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  J64RL F ∧ J64RL (Sym.sym24 F)

/-- **Without a lex cell, in the region (`a4, a5 ≥ 1`), `J64RightL F`** (`j64RL_of` for `F` and `π24 F`). -/
theorem j64RightL_of (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (ha4 : 1 ≤ oblX0 x 4)
    (ha5 : 1 ≤ oblX0 x 5) : J64RightL F :=
  ⟨j64RL_of F hL ha4 ha5, j64RL_of (Sym.sym24 F) (fun h => hL (Sym.lexAny_sym F h))
    (by rw [Sym.oblX0_comp_pi24, Sym.pi24_4]; exact ha5) (by rw [Sym.oblX0_comp_pi24, Sym.pi24_5]; exact ha4)⟩

/-- `Q45ResWR25` with the right-angle ties narrowed (`J64RightL`). -/
def Q45ResWR29 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR25 F ∧ J64RightL F

/-- **On the hole in the region, `Q45ResWR25 ⊆ Q45ResWR29`** (`j64RightL_of`). -/
theorem q45ResWR29_of_R25 {F : S0xFac 9 s0x_S24 x} (hr : Q45ResWR25 F) (hF : HoleFull x F)
    (h4a : 1 ≤ oblX0 x 4) (h5a : 1 ≤ oblX0 x 5) : Q45ResWR29 F :=
  ⟨hr, j64RightL_of F hF.1.2.2.2.1 h4a h5a⟩

/-- [OPEN] **The special piece with the right-angle ties narrowed, Rupert form**: `OpenSpecialR25` with
`Q45ResWR29` in place of `Q45ResWR25` (equivalent to it: `openSpecialR29_iff_R25`). -/
def OpenSpecialR29 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR29 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR29 ↔ OpenSpecialR25` (`q45ResWR29_of_R25`; the other direction is
`Q45ResWR29 ⊆ Q45ResWR25`). -/
theorem openSpecialR29_iff_R25 : OpenSpecialR29 ↔ OpenSpecialR25 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR29_of_R25 hr hF h4 h5) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR29 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R29 (h : OpenSpecialR29) : OpenSpecialQU :=
  openSpecialQU_of_R25 (openSpecialR29_iff_R25.1 h)

/-- [PROVED] Generic + special (right-angle ties narrowed) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R29 (h1 : OpenOB1) (h2 : OpenSpecialR29) : Open24Rupert :=
  open24Rupert_of_split_R25 h1 (openSpecialR29_iff_R25.1 h2)

end IJ64DRes

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR29` (IMPJ64D). -/
theorem open24Rupert_of_cellCoverEmpty28_R29 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR29) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R25 hN (OSpec.openSpecialR29_iff_R25.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR29`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R29 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR29) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R25 hN (OSpec.openSpecialR29_iff_R25.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR29`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R29 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR29) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R25 hN (OSpec.openSpecialR29_iff_R25.1 hS)

end Minimality.T24.Cell
