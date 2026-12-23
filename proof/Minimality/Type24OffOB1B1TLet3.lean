module

public import Minimality.Type24OffOB1Spine6

/-!
# Type 24 off-`OB1`: the `B1T` X6 face chord with derived letters (Carbon A119 section 2, 2026-12-01)

nopert229 notes/RISK-OFFOB1-1201.md (A119 CHECK).  On `B1T` with `X6` (`f3 x6 < f3 x2`) the two letters
`<N5, sp4U> < 0` and `<N0, sp4U> < 0` of `B1TLet''` (Type24OffOB1Spine6) follow from `K < 0` (`kOm x < 0`),
`a4 >= 1`, the brackets `B3`, `B4` and the tie `Q45TieLocusB1` (`sp6_N5_neg`, `sp6_N0_neg`; pure algebra
`b3n5_alg`, `b3n0_alg`, Gram identities `sp6_gram`).  `B1TLet3` is `B1TLet''` without them;
`sp6_faceChordView3` is the view theorem and `B1TCut3` the cut (`b1tCut3_of_hole`, both sides).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- Pure algebra of the `N5` letter. -/
private theorem b3n5_alg {a4 b4 c4 a5 b5 c5 G6 c n : ℝ} (ha4 : 1 ≤ a4) (hb4 : 0 < b4) (hc4 : 0 < c4)
    (hG : (a4 + b4 + c4 - 1) * G6 = a4 * c) (hn : n = (a5 + b5 + c5 - 1) * G6 - (a5 - 1) * c)
    (hc : 0 < c) (hW : (a5 - 1) * (b4 + c4) - (a4 - 1) * (b5 + c5) < 0) :
    0 < n * (a4 - 1) - c * (a5 - 1) := by
  have hS : 0 < a4 + b4 + c4 - 1 := by linarith
  have key : (a4 + b4 + c4 - 1) * (n * (a4 - 1) - c * (a5 - 1)) =
      c * a4 * (-((a5 - 1) * (b4 + c4) - (a4 - 1) * (b5 + c5))) := by
    rw [hn]; linear_combination ((a5 + b5 + c5 - 1) * (a4 - 1)) * hG
  have hpos : 0 < c * a4 * (-((a5 - 1) * (b4 + c4) - (a4 - 1) * (b5 + c5))) :=
    mul_pos (mul_pos hc (by linarith)) (by linarith)
  rw [← key] at hpos
  exact (mul_pos_iff_of_pos_left hS).mp hpos

/-- Pure algebra of the `N0` letter. -/
private theorem b3n0_alg {a4 b4 c4 a5 b5 c5 G6 c n : ℝ} (ha4 : 1 ≤ a4) (hb4 : 0 < b4) (hc4 : 0 < c4)
    (hG : (a4 + b4 + c4 - 1) * G6 = a4 * c) (hn : n = (a5 + b5 + c5 - 1) * G6 - (a5 - 1) * c)
    (hc : 0 < c) (hW : (a5 - 1) * (b4 + c4) - (a4 - 1) * (b5 + c5) < 0)
    (hK : a5 * (b4 + c4 - 1) - a4 * (b5 + c5 - 1) < 0) (hB4 : a4 * c5 < a5 * c4) :
    0 < n * c4 - c * c5 := by
  have hS : 0 < a4 + b4 + c4 - 1 := by linarith
  set S := a4 + b4 + c4 - 1 with hSdef
  set M := S - (a5 * (b4 + c4 - 1) - a4 * (b5 + c5 - 1)) with hM
  have hMS : S < M := by linarith
  have key : S * (n * c4 - c * c5) = c * (c4 * M - S * c5) := by
    rw [hn, hM, hSdef]; linear_combination ((a5 + b5 + c5 - 1) * c4) * hG
  have h1 : M * (a4 - 1) - S * (a5 - 1) = a4 * (-((a5 - 1) * (b4 + c4) - (a4 - 1) * (b5 + c5))) := by
    rw [hM, hSdef]; ring
  have a4pos : 0 < a4 := by linarith
  have hinner : 0 < c4 * M - S * c5 := by
    rcases le_or_gt a5 a4 with h | h
    · have hc54 : c5 < c4 := by nlinarith only [hB4, ha4, hc4, h]
      linarith only [mul_pos hS (sub_pos.2 hc54), mul_pos hc4 (neg_pos.2 hK), hS, hc54, hc4, hK]
    · have ha41 : 1 < a4 := by
        by_contra hh
        have : a4 = 1 := le_antisymm (not_lt.1 hh) ha4
        subst this
        linarith only [mul_pos hS (sub_pos.2 h), hW, hS, h]
      have hpos1 : 0 < M * (a4 - 1) - S * (a5 - 1) := by rw [h1]; nlinarith only [hW, ha4]
      have e : a4 * (a4 - 1) * (c4 * M - S * c5) =
          c4 * a4 * (M * (a4 - 1) - S * (a5 - 1)) + S * (a4 - 1) * (a5 * c4 - a4 * c5) +
            c4 * S * (a5 - a4) := by ring
      have : 0 < a4 * (a4 - 1) * (c4 * M - S * c5) := by
        rw [e]
        have := mul_pos (mul_pos hc4 a4pos) hpos1
        have := mul_pos (mul_pos hS (sub_pos.2 ha41)) (sub_pos.2 hB4 : 0 < a5 * c4 - a4 * c5)
        have := mul_pos (mul_pos hc4 hS) (sub_pos.2 h)
        linarith
      exact (mul_pos_iff_of_pos_left (mul_pos a4pos (sub_pos.2 ha41))).mp this
  have hpos : 0 < c * (c4 * M - S * c5) := mul_pos hc hinner
  rw [← key] at hpos
  exact (mul_pos_iff_of_pos_left hS).mp hpos


/-- Oblique expansion of a functional-type inner product. -/
theorem obl_inner (hD : det24 x ≠ 0) (v : Fin 7) (w : ℝ³) :
    ⟪x v - x 1, w⟫ = oblX0 x v * ⟪x 0 - x 1, w⟫ + oblX2 x v * ⟪x 2 - x 1, w⟫ +
      oblX6 x v * ⟪x 6 - x 1, w⟫ := by
  have h := cramer_vec (x 1) (x 0) (x 2) (x 6) (x v) hD
  have e : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
    conv_lhs => rw [h]
    simp only [oblX0, oblX2, oblX6, det24]; abel
  rw [e, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]

/-- `kOm < 0` is `K_aff < 0`. -/
private theorem kOm_neg_iff (hD : det24 x ≠ 0) (hK : kOm x < 0) :
    oblX0 x 5 * (oblX2 x 4 + oblX6 x 4 - 1) - oblX0 x 4 * (oblX2 x 5 + oblX6 x 5 - 1) < 0 := by
  have e : ∀ v : Fin 7, x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
    intro v
    have h := cramer_vec (x 1) (x 0) (x 2) (x 6) (x v) hD
    conv_lhs => rw [h]
    simp only [oblX0, oblX2, oblX6, det24]; abel
  have d5 : x 5 - x 6 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + (oblX6 x 5 - 1) • (x 6 - x 1) := by
    rw [show x 5 - x 6 = (x 5 - x 1) - (x 6 - x 1) by abel, e 5]; module
  have d4 : x 4 - x 6 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + (oblX6 x 4 - 1) • (x 6 - x 1) := by
    rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, e 4]; module
  have d2 : x 2 - x 6 = (0:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (-1:ℝ) • (x 6 - x 1) := by
    rw [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel]; module
  have hk : kOm x = (oblX0 x 5 * (oblX2 x 4 + oblX6 x 4 - 1) - oblX0 x 4 * (oblX2 x 5 + oblX6 x 5 - 1)) *
      det24 x ^ 2 := by
    have c1 := det3_comb (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (oblX0 x 5) (oblX2 x 5) (oblX6 x 5 - 1) 0 1 (-1)
      (oblX0 x 4) (oblX2 x 4) (oblX6 x 4 - 1)
    rw [← d5, ← d4, ← d2] at c1
    have hv : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = det24 x := by
      simp only [det24, det3_expand, vol3]; ring
    rw [kOm, c1, hv]
    simp only [det24]; ring
  by_contra hh
  push Not at hh
  rw [hk] at hK
  linarith only [mul_nonneg hh (sq_nonneg (det24 x)), hK, hh]

/-- `X6` (`f3 x6 < f3 x2`) is `W < 0` (A119 section 2.1), given the brackets `B3`, `B4`. -/
theorem w_neg_of_X6 (F : S0xFac 9 s0x_S24 x) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hB4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hX6 : F.f 3 (x 6) < F.f 3 (x 2)) :
    (oblX0 x 5 - 1) * (oblX2 x 4 + oblX6 x 4) - (oblX0 x 4 - 1) * (oblX2 x 5 + oblX6 x 5) < 0 := by
  have T := Minimality.T24.M4.type24OfFac F
  have hD := T.det_ne
  have a4 : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have a5 : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have e4 := fac_eval F 3 4
  have e5 := fac_eval F 3 5
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e4
  rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e5
  have P : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  set a4' := oblX0 x 4; set b4 := oblX2 x 4; set c4 := oblX6 x 4
  set a5' := oblX0 x 5; set b5 := oblX2 x 5; set c5 := oblX6 x 5
  set p := F.f 3 (x 1); set q := F.f 3 (x 2); set r := F.f 3 (x 6)
  have hDneg : b4 * c5 - b5 * c4 < 0 := by
    have b4p : 0 < b4 := T.X2_pos (v := 4) (by decide)
    have c4p : 0 < c4 := T.X6_pos (v := 4) (by decide)
    have : a4' * a5' * (b4 * c5 - b5 * c4) < 0 := by
      linarith only [mul_pos (mul_pos a5 b4p) hB4, mul_pos (mul_pos a5 c4p) hB3, a5, b4p, hB4, c4p,
        hB3]
    by_contra hh; push Not at hh; linarith only [mul_nonneg (mul_pos a4 a5).le hh, this, a4, a5, hh]
  have key : (b4 * c5 - b5 * c4) * (r - q) = p * ((a5' - 1) * (b4 + c4) - (a4' - 1) * (b5 + c5)) := by
    linear_combination (b5 + c5) * e4 - (b4 + c4) * e5
  have h2 : 0 < (b4 * c5 - b5 * c4) * (r - q) := mul_pos_of_neg_of_neg hDneg (by linarith)
  rw [key] at h2
  by_contra hh; push Not at hh
  linarith only [mul_nonneg (neg_nonneg.2 P.le) hh, h2, P, hh]

/-- The Gram data of the tie `H5` in the oblique frame (A119 section 2.1). -/
private theorem sp6_gram (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusB1 x) :
    ∃ G6 : ℝ, (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * G6 = oblX0 x 4 * ⟪x 4 - x 0, x 5 - x 0⟫ ∧
      ⟪x 5 - x 0, x 5 - x 0⟫ = (oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1) * G6 -
        (oblX0 x 5 - 1) * ⟪x 4 - x 0, x 5 - x 0⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  have hD := T.det_ne
  have o4 := obl_inner hD 4 (x 5 - x 0)
  have o5 := obl_inner hD 5 (x 5 - x 0)
  have hI : ∀ a b : Fin 7, ⟪x a - x b, x 5 - x 0⟫ = ⟪x a, x 5 - x 0⟫ - ⟪x b, x 5 - x 0⟫ :=
    fun a b => inner_sub_left _ _ _
  have t1 := hT.1
  have t2 := hT.2
  have hc : ⟪x 4 - x 0, x 5 - x 0⟫ = ⟪x 4 - x 1, x 5 - x 0⟫ - ⟪x 0 - x 1, x 5 - x 0⟫ := by
    rw [hI, hI, hI]; ring
  have hn : ⟪x 5 - x 0, x 5 - x 0⟫ = ⟪x 5 - x 1, x 5 - x 0⟫ - ⟪x 0 - x 1, x 5 - x 0⟫ := by
    rw [hI, hI, hI]; ring
  have g2 : ⟪x 2 - x 1, x 5 - x 0⟫ = ⟪x 6 - x 1, x 5 - x 0⟫ := by rw [hI, hI]; linarith
  have g4 : ⟪x 4 - x 1, x 5 - x 0⟫ = ⟪x 6 - x 1, x 5 - x 0⟫ := by rw [hI, hI]; linarith
  refine ⟨⟪x 6 - x 1, x 5 - x 0⟫, ?_, ?_⟩
  · rw [g4, g2] at o4
    rw [hc, g4]
    linear_combination (-1 : ℝ) * o4
  · rw [hn, o5, g2, hc, g4]
    ring

/-- Derived letter: `<N5, sp4U> < 0` on `B1T` with `X6` (Carbon A119 section 2.2 (1)). -/
theorem sp6_N5_neg (F : S0xFac 9 s0x_S24 x) (hnH : ¬ HlexB1 x) (hT : Q45TieLocusB1 x)
    (h4 : 1 ≤ oblX0 x 4) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hB4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) (hX6 : F.f 3 (x 6) < F.f 3 (x 2)) :
    ⟪F.N 5, sp4U x⟫ < 0 := by
  have T := Minimality.T24.M4.type24OfFac F
  obtain ⟨G6, hG, hn⟩ := sp6_gram F hT
  have hc := sp4_c_pos F hnH
  have hW := w_neg_of_X6 F hB3 hB4 hX6
  have alg := b3n5_alg h4 (T.X2_pos (v := 4) (by decide)) (T.X6_pos (v := 4) (by decide)) hG hn hc hW
  have e4 := fac_eval F 5 4
  have e5 := fac_eval F 5 5
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e4 e5
  have n4 : ⟪F.N 5, x 4 - x 0⟫ = (oblX0 x 4 - 1) * F.f 5 (x 0) := by
    rw [F.inner_sub, e4]; ring
  have n5 : ⟪F.N 5, x 5 - x 0⟫ = (oblX0 x 5 - 1) * F.f 5 (x 0) := by
    rw [F.inner_sub, e5]; ring
  have f0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  rw [sp4_inner, n4, n5]
  linarith only [mul_pos_of_neg_of_neg f0 f0, mul_pos alg (neg_pos.2 f0), alg, f0]

/-- Derived letter: `<N0, sp4U> < 0` on `B1T` with `X6` (Carbon A119 section 2.2 (2)). -/
theorem sp6_N0_neg (F : S0xFac 9 s0x_S24 x) (hnH : ¬ HlexB1 x) (hT : Q45TieLocusB1 x)
    (hK : kOm x < 0) (h4 : 1 ≤ oblX0 x 4) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hB4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) (hX6 : F.f 3 (x 6) < F.f 3 (x 2)) :
    ⟪F.N 0, sp4U x⟫ < 0 := by
  have T := Minimality.T24.M4.type24OfFac F
  obtain ⟨G6, hG, hn⟩ := sp6_gram F hT
  have hc := sp4_c_pos F hnH
  have hW := w_neg_of_X6 F hB3 hB4 hX6
  have hK' := kOm_neg_iff T.det_ne hK
  have alg := b3n0_alg h4 (T.X2_pos (v := 4) (by decide)) (T.X6_pos (v := 4) (by decide)) hG hn hc hW
    hK' (by linarith)
  have e4 := fac_eval F 0 4
  have e5 := fac_eval F 0 5
  rw [F.zero 0 1 (by decide), F.zero 0 2 (by decide), F.zero 0 0 (by decide)] at e4 e5
  have n4 : ⟪F.N 0, x 4 - x 0⟫ = oblX6 x 4 * F.f 0 (x 6) := by
    rw [F.inner_sub, e4, F.zero 0 0 (by decide)]; ring
  have n5 : ⟪F.N 0, x 5 - x 0⟫ = oblX6 x 5 * F.f 0 (x 6) := by
    rw [F.inner_sub, e5, F.zero 0 0 (by decide)]; ring
  have f6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  rw [sp4_inner, n4, n5]
  linarith only [mul_pos alg (neg_pos.2 f6), alg, f6]

/-- **`B1TLet'''`**: `B1TLet''` without the two conjuncts `<N5, sp4U> < 0`, `<N0, sp4U> < 0` (derived on `X6`). -/
def B1TLet3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 1, sp4U x⟫ < 0 ∨
    (0 < ⟪F.N 1, sp4U x⟫ ∧ F.f 3 (x 6) ≠ F.f 3 (x 1) ∧
      (F.f 3 (x 1) < F.f 3 (x 6) → ⟪F.N 3, cross (x 3 - x 0) (x 1 - x 0)⟫ ≠ 0) ∧
      ⟪x 1, sp4U x⟫ ≠ ⟪x 0, sp4U x⟫ ∧ ⟪x 1, sp4U x⟫ ≠ ⟪x 3, sp4U x⟫ ∧ ⟪x 1, sp4U x⟫ ≠ ⟪x 6, sp4U x⟫)

/-- `B1TLet'''` plus the derived letters gives `B1TLet''` on `X6`. -/
private theorem b1tLet''_of_let3 (F : S0xFac 9 s0x_S24 x) (hnH : ¬ HlexB1 x) (hT : Q45TieLocusB1 x)
    (hK : kOm x < 0) (h4 : 1 ≤ oblX0 x 4) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hB4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) (hX6 : F.f 3 (x 6) < F.f 3 (x 2))
    (hL : B1TLet3 F) : B1TLet'' F := by
  rcases hL with h | ⟨h1, h2, h3, h4', h5, h6⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, sp6_N0_neg F hnH hT hK h4 hB3 hB4 hX6, sp6_N5_neg F hnH hT h4 hB3 hB4 hX6,
      h2, h3, h4', h5, h6⟩

/-- **SPINE6 with the derived letters**: the `B1T` face chord on the `X6` side from `B1TLet'''`. -/
theorem sp6_faceChordView3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) (hnH : ¬ HlexB1 x)
    (hT : Q45TieLocusB1 x) (hK : kOm x < 0) (h4 : 1 ≤ oblX0 x 4)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hB4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) (hX6 : F.f 3 (x 6) < F.f 3 (x 2))
    (hL : B1TLet3 F) : FaceChordView F 3 :=
  sp6_faceChordView F hd hs1 hnH hT hX6 (b1tLet''_of_let3 F hnH hT hK h4 hB3 hB4 hX6 hL)

/-- **`B1TCut'''`**: the letters `B1TLet'''` fail on `B1T` with `X6` (hypotheses `K < 0`, `a4 ≥ 1`, `B3`, `B4`). -/
def B1TCut3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∀ s t : ℝ, x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) → s < 1 → ¬ HlexB1 x → Q45TieLocusB1 x →
    kOm x < 0 → 1 ≤ oblX0 x 4 → 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
    0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
    F.f 3 (x 6) < F.f 3 (x 2) → ¬ B1TLet3 F

/-- **On the hole, `B1TCut'''` holds on both sides.** -/
theorem b1tCut3_of_hole {F : S0xFac 9 s0x_S24 x} (hF : Minimality.T24.Stmt.HoleFull x F) :
    B1TCut3 F ∧ B1TCut3 (sym24 F) := by
  have hA : ¬ Gen.AnyFaceChord F := hF.1.2.2.1
  refine ⟨fun s t hd hs hnH hT hK h4 hB3 hB4 hX hL =>
    hA ⟨3, sp6_faceChordView3 F hd hs hnH hT hK h4 hB3 hB4 hX hL⟩, ?_⟩
  intro s t hd hs hnH hT hK h4 hB3 hB4 hX hL
  exact hA ⟨_, faceChordView_sym F (sp6_faceChordView3 (sym24 F) hd hs hnH hT hK h4 hB3 hB4 hX hL)⟩

/-- Satisfiability of the hypotheses of `b3n5_alg` and `b3n0_alg`: `a4 = 2, b4 = 1, c4 = 2, a5 = 2, b5 = 3,
c5 = 1` (`W = -1`, `K = -2`, `B4`), `c = 1`, `G6 = 1/2`, `n = 3/2`. -/
example : (0 : ℝ) < 3 / 2 * (2 - 1) - 1 * (2 - 1) ∧ (0 : ℝ) < 3 / 2 * 2 - 1 * 1 :=
  ⟨b3n5_alg (a4 := 2) (b4 := 1) (c4 := 2) (a5 := 2) (b5 := 3) (c5 := 1) (G6 := 1 / 2) (c := 1) (n := 3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    b3n0_alg (a4 := 2) (b4 := 1) (c4 := 2) (a5 := 2) (b5 := 3) (c5 := 1) (G6 := 1 / 2) (c := 1) (n := 3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)⟩

end Minimality.T24.OSpec
