module

public import Minimality.OffBandT2Res6
public import Minimality.OffBandT2Edge25
public import Minimality.Type24OffOB1SpineA5v
public import Minimality.Type24ViewGen

@[expose] public section

/-!
# The two Q45 pieces of `OffBandT2Residual6` off the facet-4 tie

On T2 (`sigma = f8 x2 - f8 x5 = 0`) the edge `x2 - x5` lies in the plane of facet 8 = `346`:
`x2 - x5 = al (x3 - x4) + be (x6 - x4)` with `be > 0`, `al + be > 0` and `al < 0 ↔ f4 x5 < f4 x2` (`t2_decomp`,
`t2_signs`).  Off the f4 tie (`al < 0`) the edge-25 view `(x5 - x2, x2 - x3, x2 - x0)` closes
* `ResB2T` (`lexAny_resB2T`, by `lexAny_of_e25_z34`),
* the adjacent `64` pair of `ResJ0b` with `¬ J0TiltOK` (`lexAny_j64`, by `lexAny_of_e25_lvl0`),
* the adjacent `52` pair of `ResJ0b` with `¬ J0TiltOK`, off the tie `⟪x3 - x5, x3 - x4⟫ = 0` (`lexAny_j52`, by
  `lexAny_of_e25_j52`); the `45` pair is empty and the `26` pair alone is a J0 tilt cell.
`OffBandT2Residual7` keeps the Q45 disjunct only on the f4 tie or on the `52`-pair tie `J52Tie`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandT2Res7

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.OSpec Minimality.T24.Q45
  Minimality.T24.ViewGen Minimality.LexCell Minimality.OffBandT2Edge25 Minimality.OffBandWlog
  Minimality.TailSplit Minimality.OffBandT2Res6

variable {x : Fin 7 → ℝ³}

/-! ## (1) The T2 decomposition -/

/-- Any facet functional applied to a vector identity `x2 - x5 = al (x3 - x4) + be (x6 - x4)`. -/
private theorem t2_app (F : S0xFac 9 s0x_S24 x) {al be : ℝ}
    (hd : x 2 - x 5 = al • (x 3 - x 4) + be • (x 6 - x 4)) (k : Fin 9) :
    F.f k (x 2) - F.f k (x 5) = al * (F.f k (x 3) - F.f k (x 4)) + be * (F.f k (x 6) - F.f k (x 4)) := by
  have := congrArg (fun w => ⟪F.N k, w⟫) hd
  simpa only [inner_add_right, real_inner_smul_right, F.inner_sub] using this

/-- **T2 decomposition**: `sigma = 0` puts `x2 - x5` in the plane of facet 8 = `346`. -/
theorem t2_decomp (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hσ : F.f 8 (x 2) = F.f 8 (x 5)) :
    ∃ al be : ℝ, x 2 - x 5 = al • (x 3 - x 4) + be • (x 6 - x 4) := by
  have hpos := spa5_Om_D_pos F
  have hD : det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos
  obtain ⟨A, B, C, hc⟩ := spa5_cramer (v := x 2 - x 5) hD
  have e8 := congrArg (fun w => ⟪F.N 8, w⟫) hc
  have d8 := congrArg (fun w => ⟪F.N 8, w⟫) hdec
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at e8 d8
  rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at d8
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e8
  have n0 := F.neg 8 0 (by decide)
  have key : F.f 8 (x 0) * (t * A - B * (s - 1) + t * C) = 0 := by
    linear_combination t * e8 - B * d8 - t * hσ
  have key2 : t * A = B * (s - 1) - t * C := by
    rcases mul_eq_zero.1 key with h | h
    · exact absurd h n0.ne
    · linarith
  obtain ⟨al, rfl⟩ : ∃ al : ℝ, B = al * t := ⟨B / t, by field_simp⟩
  have hA : A = al * (s - 1) - C := by
    have : t * A = t * (al * (s - 1) - C) := by linarith
    exact mul_left_cancel₀ ht.ne' this
  refine ⟨al, C, ?_⟩
  rw [hc, sub34_eq hdec, show x 6 - x 4 = (x 6 - x 0) - (x 4 - x 0) by abel, hA]
  module

/-- **T2 signs**: `be > 0` (facet 3 = `0345`), `al + be > 0` (facet 7 = `236`), and facet 4 = `046` reads `al`. -/
theorem t2_signs (F : S0xFac 9 s0x_S24 x) {al be : ℝ}
    (hd : x 2 - x 5 = al • (x 3 - x 4) + be • (x 6 - x 4)) :
    0 < be ∧ 0 < al + be ∧ al * F.f 4 (x 3) = F.f 4 (x 2) - F.f 4 (x 5) ∧ F.f 4 (x 3) < 0 := by
  have a3 := t2_app F hd 3
  have a7 := t2_app F hd 7
  have a4 := t2_app F hd 4
  rw [F.zero 3 3 (by decide), F.zero 3 4 (by decide), F.zero 3 5 (by decide)] at a3
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at a7
  rw [F.zero 4 4 (by decide), F.zero 4 6 (by decide)] at a4
  have n32 := F.neg 3 2 (by decide)
  have n36 := F.neg 3 6 (by decide)
  have n74 := F.neg 7 4 (by decide)
  have n75 := F.neg 7 5 (by decide)
  have n43 := F.neg 4 3 (by decide)
  refine ⟨?_, ?_, by linarith, n43⟩
  · by_contra h; push Not at h
    linarith only [mul_nonneg (show 0 ≤ -be by linarith) (show 0 ≤ -F.f 3 (x 6) by linarith),
      h, n36, a3, n32]
  · by_contra h; push Not at h
    linarith only [mul_nonneg (show 0 ≤ -(al + be) by linarith) (show 0 ≤ -F.f 7 (x 4) by linarith),
      h, n74, a7, n75]

theorem t2_al_neg (F : S0xFac 9 s0x_S24 x) {al be : ℝ}
    (hd : x 2 - x 5 = al • (x 3 - x 4) + be • (x 6 - x 4)) :
    al < 0 ↔ F.f 4 (x 5) < F.f 4 (x 2) := by
  obtain ⟨-, -, h, h3⟩ := t2_signs F hd
  constructor
  · intro ha; nlinarith only [h, h3, ha]
  · intro hf; by_contra hc; push Not at hc; nlinarith

/-- Facet 1 = `016` on T2: `f1 x5 < f1 x2` whenever `al ≤ 0`, `be > 0`, `s ≥ 1`, `t > 0`. -/
theorem t2_f1 (F : S0xFac 9 s0x_S24 x) {s t al be : ℝ} (hs : 1 ≤ s) (ht : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hd : x 2 - x 5 = al • (x 3 - x 4) + be • (x 6 - x 4)) (hal : al ≤ 0) (hbe : 0 < be) :
    F.f 1 (x 5) < F.f 1 (x 2) := by
  have a := t2_app F hd 1
  have d1 := congrArg (fun w => ⟪F.N 1, w⟫) hdec
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at d1
  rw [F.zero 1 0 (by decide)] at d1
  rw [F.zero 1 6 (by decide)] at a
  have n4 := F.neg 1 4 (by decide)
  have n5 := F.neg 1 5 (by decide)
  have k : F.f 1 (x 3) - F.f 1 (x 4) < 0 := by
    linarith only [mul_nonneg (show 0 ≤ s - 1 by linarith) (show 0 ≤ -F.f 1 (x 4) by linarith),
      mul_pos ht (show 0 < -F.f 1 (x 5) by linarith), hs, n4, d1, ht, n5]
  linarith only [mul_nonneg_of_nonpos_of_nonpos hal k.le,
    mul_pos hbe (show 0 < -F.f 1 (x 4) by linarith), n4, a, hal, k, hbe]

/-! ## (2) Pure lex lemmas for the popped rim `rimP3 = 6 4 3 5 2` -/

theorem lex3_total {a b c a' b' c' : ℝ} (h : ¬ (a = a' ∧ b = b' ∧ c = c')) :
    LexLt3 (a, b, c) (a', b', c') ∨ LexLt3 (a', b', c') (a, b, c) := by
  rcases lt_trichotomy a a' with h1 | h1 | h1
  · exact Or.inl (lex3_of_1 h1)
  · rcases lt_trichotomy b b' with h2 | h2 | h2
    · exact Or.inl (lex3_of_2 h1 h2)
    · rcases lt_trichotomy c c' with h3 | h3 | h3
      · exact Or.inl (lex3_of_3 h1 h2 h3)
      · exact absurd ⟨h1, h2, h3⟩ h
      · exact Or.inr (lex3_of_3 h1.symm h2.symm h3)
    · exact Or.inr (lex3_of_2 h1.symm h2)
  · exact Or.inr (lex3_of_1 h1)

/-- `64` tie: `4 < 6 < 2 < 5` makes `rimP3` robustly unimodal. -/
private theorem j64_pure (b d h : Fin 7 → ℝ) (e1 : b 6 = b 4) (e2 : d 6 = d 4) (hh : h 6 < h 4)
    (h42 : b 4 < b 2) (h25 : b 2 < b 5) :
    RobUniLex (fun i => (b (rimP3 i), d (rimP3 i), -h (rimP3 i))) :=
  robUniLex_five_C1 _ (lex3_of_3 e1.symm e2.symm (show -h 4 < -h 6 by linarith))
    (lex3_of_1 (show b 6 < b 2 by linarith)) (lex3_of_1 h25)

/-- `52` tie: the increasing run `4 < 3 < 5 < 2` makes `rimP3` robustly unimodal (6 comparable to 4 and 2). -/
private theorem j52_pure (b d h : Fin 7 → ℝ) (h43 : b 4 < b 3) (h35 : b 3 < b 5) (e1 : b 5 = b 2) (e2 : d 5 = d 2)
    (hh : h 2 < h 5)
    (c64 : LexLt3 (b 6, d 6, -h 6) (b 4, d 4, -h 4) ∨ LexLt3 (b 4, d 4, -h 4) (b 6, d 6, -h 6))
    (c62 : LexLt3 (b 6, d 6, -h 6) (b 2, d 2, -h 2) ∨ LexLt3 (b 2, d 2, -h 2) (b 6, d 6, -h 6)) :
    RobUniLex (fun i => (b (rimP3 i), d (rimP3 i), -h (rimP3 i))) :=
  robUniLex_of_cnf (fun i => (b (rimP3 i), d (rimP3 i), -h (rimP3 i)))
    [[(1, 2)], [(2, 3)], [(3, 4)], [(0, 1), (1, 0)], [(0, 4), (4, 0)]]
    ⟨lex3_of_1 h43, lex3_of_1 h35, lex3_of_3 e1 e2 (show -h 5 < -h 2 by linarith), c64, c62⟩ (by decide)

/-! ## (3) Shared facts -/

theorem h64_lt (F : S0xFac 9 s0x_S24 x) : ⟪x 6, F.N 3⟫ < ⟪x 4, F.N 3⟫ := by
  have a := F.inner_sub 3 6 4
  rw [inner_sub_right, F.zero 3 4 (by decide)] at a
  have b := F.neg 3 6 (by decide)
  have c6 := real_inner_comm (F.N 3) (x 6)
  have c4 := real_inner_comm (F.N 3) (x 4)
  linarith

theorem h25_lt (F : S0xFac 9 s0x_S24 x) : ⟪x 2, F.N 3⟫ < ⟪x 5, F.N 3⟫ := by
  have a := F.inner_sub 3 2 5
  rw [inner_sub_right, F.zero 3 5 (by decide)] at a
  have b := F.neg 3 2 (by decide)
  have c2 := real_inner_comm (F.N 3) (x 2)
  have c5 := real_inner_comm (F.N 3) (x 5)
  linarith

theorem b34_lt (F : S0xFac 9 s0x_S24 x) : ⟪x 4, x 3 - x 4⟫ < ⟪x 3, x 3 - x 4⟫ := by
  have hinj := EdgeViewLink.inj_of_fac24 F
  have hBpos : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.2 (hinj.ne (by decide : (3 : Fin 7) ≠ 4)))
  have : ⟪x 3, x 3 - x 4⟫ - ⟪x 4, x 3 - x 4⟫ = ⟪x 3 - x 4, x 3 - x 4⟫ := by rw [← inner_sub_left]
  linarith

/-- `⟪x0, U⟫ - ⟪x2, U⟫ = |U|² - ⟪x5 - x0, U⟫` for `U = x5 - x2`. -/
private theorem r1_id : ⟪x 0, x 5 - x 2⟫ - ⟪x 2, x 5 - x 2⟫ = ⟪x 5 - x 2, x 5 - x 2⟫ - ⟪x 5 - x 0, x 5 - x 2⟫ := by
  rw [← inner_sub_left, ← inner_sub_left]; congr 1; abel

private theorem inner_id3 {V E B W : ℝ³} {a b c : ℝ} (h : a • E = b • B - c • W) :
    a * ⟪V, E⟫ = b * ⟪V, B⟫ - c * ⟪V, W⟫ := by
  have := congrArg (fun w => ⟪V, w⟫) h
  simpa only [inner_sub_right, real_inner_smul_right] using this

/-! ## (4) ResB2T -/

theorem lexAny_resB2T (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 1 < s) (ht : 0 < t)
    (hσ : F.f 8 (x 2) = F.f 8 (x 5)) (h1 : F.f 1 (x 5) < F.f 1 (x 2)) (h4 : F.f 4 (x 5) < F.f 4 (x 2))
    (hR : ResB2T x s) : Gen.LexAny F := by
  obtain ⟨-, -, -, hl, t25, -⟩ := hR
  have hinj := EdgeViewLink.inj_of_fac24 F
  have n25 : ¬ (⟪x 2 - x 5, x 3 - x 4⟫ = 0 ∧ ⟪x 2 - x 5, x 5 - x 0⟫ < 0) := fun h =>
    hl ⟨2, by decide, 5, by decide, Or.inr h⟩
  have n35a : ¬ ⟪x 3 - x 5, x 3 - x 4⟫ < 0 := fun h => hl ⟨3, by decide, 5, by decide, Or.inl h⟩
  have n35b : ¬ (⟪x 3 - x 5, x 3 - x 4⟫ = 0 ∧ ⟪x 3 - x 5, x 5 - x 0⟫ < 0) := fun h =>
    hl ⟨3, by decide, 5, by decide, Or.inr h⟩
  have z25 : ⟪x 2 - x 5, x 3 - x 4⟫ = 0 := by rw [inner_sub_left, t25, sub_self]
  have hE : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ := by
    by_contra h; exact n25 ⟨z25, not_le.mp h⟩
  have q25 : 0 < ⟪x 5 - x 2, x 5 - x 2⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.2 (hinj.ne (by decide : (5 : Fin 7) ≠ 2)))
  have q35 : 0 < ⟪x 3 - x 5, x 3 - x 5⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.2 (hinj.ne (by decide : (3 : Fin 7) ≠ 5)))
  have e35 : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, hdec]; module
  have hid : (s + t - 1) • (x 5 - x 0) = s • (x 3 - x 4) - (s - 1) • (x 3 - x 5) := by
    rw [sub34_eq hdec, e35]; module
  have iid : (s + t - 1) * ⟪x 3 - x 5, x 5 - x 0⟫ =
      s * ⟪x 3 - x 5, x 3 - x 4⟫ - (s - 1) * ⟪x 3 - x 5, x 3 - x 5⟫ := by
    exact inner_id3 hid
  have hp1 : 0 < ⟪x 3 - x 5, x 3 - x 4⟫ := by
    rcases lt_trichotomy ⟪x 3 - x 5, x 3 - x 4⟫ 0 with h | h | h
    · exact absurd h n35a
    · exfalso; apply n35b; refine ⟨h, ?_⟩
      rw [h, mul_zero, zero_sub] at iid
      have hst : 0 < s + t - 1 := by linarith
      by_contra hc; push Not at hc
      linarith only [mul_nonneg hst.le hc, mul_pos (show 0 < s - 1 by linarith) q35, hs, iid,
        hst, hc, q35]
    · exact h
  have hz : ⟪x 3 - x 4, x 5 - x 2⟫ = 0 := by
    rw [← neg_sub (x 2) (x 5), inner_neg_right, real_inner_comm, z25, neg_zero]
  have hp : 0 < ⟪x 3 - x 4, x 3 - x 2⟫ := by
    rw [show x 3 - x 2 = (x 3 - x 5) + (x 5 - x 2) by abel, inner_add_right, hz,
      real_inner_comm (x 3 - x 5) (x 3 - x 4)]
    linarith
  have hR1 : ⟪x 2, x 5 - x 2⟫ < ⟪x 0, x 5 - x 2⟫ := by
    have i := r1_id (x := x)
    have j : ⟪x 5 - x 0, x 5 - x 2⟫ = -⟪x 2 - x 5, x 5 - x 0⟫ := by
      rw [← neg_sub (x 2) (x 5), inner_neg_right, real_inner_comm (x 5 - x 0) (x 2 - x 5)]
    linarith
  exact lexAny_of_e25_z34 F hσ h1 (Or.inl h4) hz hp (Or.inl hR1)

/-! ## (5) The adjacent pairs of `ResJ0b` with `¬ J0TiltOK` -/

theorem j0b_adj_pairs (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 1 < s) (ht : 0 < t)
    (hA : Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 3 - x 4) (x 4 - x 0)) :
    (⟪x 6 - x 4, x 3 - x 4⟫ = 0 ∧ ⟪x 6 - x 4, x 4 - x 0⟫ = 0) ∨
      (⟪x 5 - x 2, x 3 - x 4⟫ = 0 ∧ ⟪x 5 - x 2, x 4 - x 0⟫ = 0) := by
  rcases adj_cases hA with h | h | h | h
  · exact Or.inl h
  · exact (pair45_false F h.2 (perpB hdec ht.ne' h.1 h.2)).elim
  · exact Or.inr h
  · by_cases p64 : ⟪x 6 - x 4, x 3 - x 4⟫ = 0 ∧ ⟪x 6 - x 4, x 4 - x 0⟫ = 0
    · exact Or.inl p64
    by_cases p52 : ⟪x 5 - x 2, x 3 - x 4⟫ = 0 ∧ ⟪x 5 - x 2, x 4 - x 0⟫ = 0
    · exact Or.inr p52
    exact (hNT (adj26_tiltOK_b F hdec hs ht h.1 h.2 p64 p52)).elim

/-- **J64**: the `64` pair with `¬ J0TiltOK`, off the f4 tie. -/
theorem lexAny_j64 (F : S0xFac 9 s0x_S24 x) {s t al be : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 1 < s) (ht : 0 < t)
    (hd : x 2 - x 5 = al • (x 3 - x 4) + be • (x 6 - x 4)) (hal : al < 0) (hbe : 0 < be) (hab : 0 < al + be)
    (hσ : F.f 8 (x 2) = F.f 8 (x 5)) (h1 : F.f 1 (x 5) < F.f 1 (x 2)) (h4 : F.f 4 (x 5) < F.f 4 (x 2))
    (hnB : ⟪x 6 - x 4, x 3 - x 4⟫ = 0) (hnD : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (hin : min ⟪x 6, x 3 - x 4⟫ ⟪x 5, x 3 - x 4⟫ < max ⟪x 4, x 3 - x 4⟫ ⟪x 2, x 3 - x 4⟫)
    (hNT : ¬ J0TiltOK F (x 3 - x 4) (x 4 - x 0))
    (h02 : ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) : Gen.LexAny F := by
  have hinj := EdgeViewLink.inj_of_fac24 F
  have hnE := perpB hdec ht.ne' hnB hnD
  have i1 : ⟪x 2 - x 5, x 3 - x 4⟫ = al * ⟪x 3 - x 4, x 3 - x 4⟫ := by
    rw [hd, inner_add_left, real_inner_smul_left, real_inner_smul_left, hnB, mul_zero, add_zero]
  have i2 : ⟪x 2 - x 5, x 4 - x 0⟫ = al * ⟪x 3 - x 4, x 4 - x 0⟫ := by
    rw [hd, inner_add_left, real_inner_smul_left, real_inner_smul_left, hnD, mul_zero, add_zero]
  have i3 : ⟪x 2 - x 5, x 6 - x 4⟫ = be * ⟪x 6 - x 4, x 6 - x 4⟫ := by
    rw [hd, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (x 6 - x 4) (x 3 - x 4), hnB, mul_zero, zero_add]
  have hBB : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.2 (hinj.ne (by decide : (3 : Fin 7) ≠ 4)))
  have hb25 : ⟪x 2, x 3 - x 4⟫ - ⟪x 5, x 3 - x 4⟫ = al * ⟪x 3 - x 4, x 3 - x 4⟫ := by
    rw [← inner_sub_left]; exact i1
  have h25 : ⟪x 2, x 3 - x 4⟫ < ⟪x 5, x 3 - x 4⟫ := by linarith only [mul_neg_of_neg_of_pos hal hBB, hb25, hal, hBB]
  have hb64 : ⟪x 6, x 3 - x 4⟫ = ⟪x 4, x 3 - x 4⟫ := by rw [inner_sub_left] at hnB; linarith
  have hd64 : ⟪x 6, x 4 - x 0⟫ = ⟪x 4, x 4 - x 0⟫ := by rw [inner_sub_left] at hnD; linarith
  have h24 : ⟪x 2, x 3 - x 4⟫ ≤ ⟪x 4, x 3 - x 4⟫ := by
    by_contra h42; push Not at h42
    exact hNT ((tilt_pure_iff F _ _ (fun i => ⟪x i, x 3 - x 4⟫) (fun i => ⟪x i, x 4 - x 0⟫)
      (fun i => ⟪x i, F.N 3⟫) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).2
      (Or.inr (j64_pure (fun i => ⟪x i, x 3 - x 4⟫) (fun i => ⟪x i, x 4 - x 0⟫) (fun i => ⟪x i, F.N 3⟫) hb64 hd64 (h64_lt F) h42 h25)))
  have h54 : ⟪x 5, x 3 - x 4⟫ < ⟪x 4, x 3 - x 4⟫ := by
    rw [hb64, max_eq_left h24] at hin
    rcases min_lt_iff.1 hin with h | h
    · exact absurd h (lt_irrefl _)
    · exact h
  have hBB' : ⟪x 3 - x 4, x 3 - x 4⟫ =
      (s - 1) * (⟪x 4, x 3 - x 4⟫ - ⟪x 0, x 3 - x 4⟫) + t * (⟪x 5, x 3 - x 4⟫ - ⟪x 0, x 3 - x 4⟫) := by
    have hB : ⟪x 3 - x 4, x 3 - x 4⟫ = (s - 1) * ⟪x 4 - x 0, x 3 - x 4⟫ + t * ⟪x 5 - x 0, x 3 - x 4⟫ := by
      calc ⟪x 3 - x 4, x 3 - x 4⟫ = ⟪(s - 1) • (x 4 - x 0) + t • (x 5 - x 0), x 3 - x 4⟫ := by
            rw [← sub34_eq hdec]
        _ = _ := by rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [hB, inner_sub_left, inner_sub_left]
  have h04 : ⟪x 0, x 3 - x 4⟫ < ⟪x 4, x 3 - x 4⟫ := by
    by_contra hc; push Not at hc
    linarith only [mul_nonneg (show 0 ≤ s - 1 by linarith) (show 0 ≤ ⟪x 0, x 3 - x 4⟫ - ⟪x 4, x 3 - x 4⟫ by linarith),
      mul_pos ht (show 0 < ⟪x 0, x 3 - x 4⟫ - ⟪x 5, x 3 - x 4⟫ by linarith), hs, hc, hBB, hBB',
      ht, h54]
  have hBD : ⟪x 3 - x 4, x 4 - x 0⟫ = ⟪x 4, x 3 - x 4⟫ - ⟪x 0, x 3 - x 4⟫ := by
    rw [real_inner_comm, inner_sub_left]
  have hR4 : ⟪x 0, x 5 - x 2⟫ < ⟪x 4, x 5 - x 2⟫ := by
    have r4 : ⟪x 4, x 5 - x 2⟫ - ⟪x 0, x 5 - x 2⟫ = -(al * ⟪x 3 - x 4, x 4 - x 0⟫) := by
      rw [← inner_sub_left, ← neg_sub (x 2) (x 5), inner_neg_right,
        real_inner_comm (x 2 - x 5) (x 4 - x 0), i2]
    rw [hBD] at r4
    linarith only [mul_neg_of_neg_of_pos hal (show 0 < ⟪x 4, x 3 - x 4⟫ - ⟪x 0, x 3 - x 4⟫ by linarith),
      h04, r4, hal]
  have hR1 : ⟪x 2, x 5 - x 2⟫ < ⟪x 0, x 5 - x 2⟫ := by
    have rf : ⟪x 0, x 5 - x 2⟫ - ⟪x 2, x 5 - x 2⟫ =
        al * ⟪x 2 - x 0, x 3 - x 4⟫ + be * ⟪x 2 - x 0, x 6 - x 4⟫ := by
      rw [← inner_sub_left, show x 0 - x 2 = -(x 2 - x 0) by abel,
        show x 5 - x 2 = -(x 2 - x 5) by abel, inner_neg_neg, hd,
        inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have fa : ⟪x 2 - x 0, x 6 - x 4⟫ = be * ⟪x 6 - x 4, x 6 - x 4⟫ := by
      rw [show x 2 - x 0 = (x 2 - x 5) + (x 5 - x 0) by abel, inner_add_left, i3,
        real_inner_comm (x 6 - x 4) (x 5 - x 0), hnE, add_zero]
    have fb : ⟪x 2 - x 0, x 6 - x 4⟫ = ⟪x 2 - x 0, x 6 - x 3⟫ + ⟪x 2 - x 0, x 3 - x 4⟫ := by
      rw [show x 6 - x 4 = (x 6 - x 3) + (x 3 - x 4) by abel, inner_add_right]
    have hZ : 0 < ⟪x 2 - x 0, x 6 - x 3⟫ := by rw [inner_sub_left]; linarith
    have hnn : 0 ≤ ⟪x 6 - x 4, x 6 - x 4⟫ := real_inner_self_nonneg
    rcases le_or_gt 0 ⟪x 2 - x 0, x 3 - x 4⟫ with hc | hc
    · rw [fb] at rf
      linarith only [mul_nonneg hab.le hc, mul_pos hbe hZ, rf, hab, hc, hbe, hZ]
    · rw [fa] at rf
      linarith only [mul_pos_of_neg_of_neg hal hc, mul_nonneg (mul_nonneg hbe.le hbe.le) hnn, rf,
        hal, hc, hbe, hnn]
  exact lexAny_of_e25_lvl0 F hσ h1 (Or.inl h4) hR1 (Or.inl hR4)

/-- The `52`-pair tie left open: `x5 - x2 ⊥ x3 - x4, x4 - x0` and `x3 ≡ x5` at depth `x3 - x4`. -/
def J52Tie (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 5 - x 2, x 3 - x 4⟫ = 0 ∧ ⟪x 5 - x 2, x 4 - x 0⟫ = 0 ∧ ⟪x 3 - x 5, x 3 - x 4⟫ = 0

/-- **J52**: the `52` pair with `¬ J0TiltOK`, off the f4 tie and off `J52Tie`. -/
theorem lexAny_j52 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t)
    (hσ : F.f 8 (x 2) = F.f 8 (x 5)) (h1 : F.f 1 (x 5) < F.f 1 (x 2)) (h4 : F.f 4 (x 5) < F.f 4 (x 2))
    (hUB : ⟪x 5 - x 2, x 3 - x 4⟫ = 0) (hUD : ⟪x 5 - x 2, x 4 - x 0⟫ = 0)
    (hNT : ¬ J0TiltOK F (x 3 - x 4) (x 4 - x 0)) (hne : ¬ J52Tie x) : Gen.LexAny F := by
  have hinj := EdgeViewLink.inj_of_fac24 F
  obtain ⟨hN4, hN5, -⟩ := spa5r_N3facts F
  have hUE := perpB hdec ht.ne' hUB hUD
  have hb52 : ⟪x 5, x 3 - x 4⟫ = ⟪x 2, x 3 - x 4⟫ := by rw [inner_sub_left] at hUB; linarith
  have hd52 : ⟪x 5, x 4 - x 0⟫ = ⟪x 2, x 4 - x 0⟫ := by rw [inner_sub_left] at hUD; linarith
  have c64 := lex3_total (a := ⟪x 6, x 3 - x 4⟫) (b := ⟪x 6, x 4 - x 0⟫) (c := -⟪x 6, F.N 3⟫)
    (a' := ⟪x 4, x 3 - x 4⟫) (b' := ⟪x 4, x 4 - x 0⟫) (c' := -⟪x 4, F.N 3⟫)
    (fun ⟨_, _, h⟩ => by have := h64_lt F; linarith)
  have c62 := lex3_total (a := ⟪x 6, x 3 - x 4⟫) (b := ⟪x 6, x 4 - x 0⟫) (c := -⟪x 6, F.N 3⟫)
    (a' := ⟪x 2, x 3 - x 4⟫) (b' := ⟪x 2, x 4 - x 0⟫) (c' := -⟪x 2, F.N 3⟫) (by
      rintro ⟨e1, e2, e3⟩
      have h26b : ⟪x 2 - x 6, x 3 - x 4⟫ = 0 := by rw [inner_sub_left]; linarith
      have h26d : ⟪x 2 - x 6, x 4 - x 0⟫ = 0 := by rw [inner_sub_left]; linarith
      have h26e := perpB hdec ht.ne' h26b h26d
      have hw := perp_smul (adjK F) h26d h26e hN4 hN5
      have h0 : ⟪x 2 - x 6, F.N 3⟫ = 0 := by rw [inner_sub_left]; linarith
      rw [h0, zero_div, zero_smul] at hw
      exact hinj.ne (by decide : (2 : Fin 7) ≠ 6) (sub_eq_zero.1 hw))
  have h53 : ⟪x 5, x 3 - x 4⟫ < ⟪x 3, x 3 - x 4⟫ := by
    rcases lt_trichotomy ⟪x 3, x 3 - x 4⟫ ⟪x 5, x 3 - x 4⟫ with h | h | h
    · exact (hNT ((tilt_pure_iff F _ _ (fun i => ⟪x i, x 3 - x 4⟫) (fun i => ⟪x i, x 4 - x 0⟫)
        (fun i => ⟪x i, F.N 3⟫) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).2
        (Or.inr (j52_pure (fun i => ⟪x i, x 3 - x 4⟫) (fun i => ⟪x i, x 4 - x 0⟫) (fun i => ⟪x i, F.N 3⟫) (b34_lt F) h hb52 hd52 (h25_lt F) c64 c62)))).elim
    · exact (hne ⟨hUB, hUD, by rw [inner_sub_left, h, sub_self]⟩).elim
    · exact h
  have hz3 : ⟪x 3 - x 4, x 5 - x 2⟫ = 0 := by rw [real_inner_comm]; exact hUB
  have hz0 : ⟪x 4 - x 0, x 5 - x 2⟫ = 0 := by rw [real_inner_comm]; exact hUD
  have q25 : 0 < ⟪x 5 - x 2, x 5 - x 2⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.2 (hinj.ne (by decide : (5 : Fin 7) ≠ 2)))
  have hR1 : ⟪x 2, x 5 - x 2⟫ < ⟪x 0, x 5 - x 2⟫ := by
    have i := r1_id (x := x)
    have j : ⟪x 5 - x 0, x 5 - x 2⟫ = 0 := by rw [real_inner_comm]; exact hUE
    linarith
  have hVa : 0 < ⟪x 3 - x 4, x 3 - x 2⟫ := by
    rw [inner_sub_right, real_inner_comm (x 3) (x 3 - x 4), real_inner_comm (x 2) (x 3 - x 4)]
    linarith
  exact lexAny_of_e25_j52 F hσ h1 (Or.inl h4) hz3 hz0 hR1 (Or.inr hVa)

/-! ## (6) The Q45 disjunct off the f4 tie and off `J52Tie` -/

private theorem lexAny_t2_q45 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 1 < s) (ht : 0 < t)
    (hσ : sigma542 F = 0) (h4 : F.f 4 (x 5) < F.f 4 (x 2)) (h02 : ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫)
    (hR : ResB2T x s ∨ (ResJ0b F s ∧ Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0) ∧
      ¬ J0TiltOK F (x 3 - x 4) (x 4 - x 0)))
    (hne : ¬ J52Tie x) : Gen.LexAny F := by
  have hσ' : F.f 8 (x 2) = F.f 8 (x 5) := by unfold sigma542 at hσ; linarith
  obtain ⟨al, be, hd⟩ := t2_decomp F ht hdec hσ'
  obtain ⟨hbe, hab, -, -⟩ := t2_signs F hd
  have hal : al < 0 := (t2_al_neg F hd).2 h4
  have h1 := t2_f1 F hs.le ht hdec hd hal.le hbe
  rcases hR with hR | ⟨hJ, hA, hNT⟩
  · exact lexAny_resB2T F hdec hs ht hσ' h1 h4 hR
  rcases j0b_adj_pairs F hdec hs ht hA hNT with ⟨hnB, hnD⟩ | ⟨hUB, hUD⟩
  · exact lexAny_j64 F hdec hs ht hd hal hbe hab hσ' h1 h4 hnB hnD hJ.2.2.1 hNT h02
  · exact lexAny_j52 F hdec ht hσ' h1 h4 hUB hUD hNT hne

open Minimality.T24.TailCerts Minimality.T24.Sym Minimality.TailK2Close Minimality.TailK2Wire
  Minimality.TailLam2Split Minimality.TailFlipFacet Minimality.CoverOB1 Minimality.HeadMirrorMid
  Minimality.T24.Corner Minimality.Frame Minimality.T24.Stmt Minimality.TailWire Minimality.T24.ChamberAssembly
  Minimality.EdgeTilt Minimality.MidQuad Minimality.MidQuad2 Minimality.MidAssembly Minimality.TailMirror
  Minimality.OpenSeven Minimality.OffBandT2Free Minimality.OffBandT2Guards Minimality.OffBandT2Wire
  Minimality.OffBandT2Cert Minimality.OffBandT2Res4 Minimality.OffBandT2Signs Minimality.T24.ResidueRows
  Minimality.OffBandT2Res5 Minimality.OffBandT2G0 Minimality.OffBandT2C1 Minimality.OffBandT2C625
  Minimality.OffBandT2PaLift Minimality.OffBandT2T1 Minimality.OffBandT2Rows Minimality.OffBandT2Assemble

/-! ## (7) Residual7 and the wiring -/

/-- `OffBandT2Residual6` with the Q45-Half disjunct kept only on the f4 tie `f4 x5 = f4 x2` or on `J52Tie`. -/
def OffBandT2Residual7 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → 0 ≤ LamD (Yf x) → gdet (x ∘ pi24) < 0 →
      sigma542 F ≤ tau542 F → sigma542 F = 0 → F.f 4 (x 5) ≤ F.f 4 (x 2) →
      ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ⟪x 5, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 0, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ((⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∨
        (⟪x 5, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 6, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) ∨
        (⟪x 2, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧
          ⟪x 5, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫)) →
      (OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0 ∨
        (T24.Q45HalfPred F ∧ T24.Q45.Q45Special' F ∧
          frameY x 1 0 2 6 4 0 < frameY x 1 0 2 6 3 0 ∧
          0 < OffBandT2Wire.tauB (frameY x 1 0 2 6) s t ∧ kOm x < 0 ∧ 1 < s ∧
          (F.f 4 (x 5) = F.f 4 (x 2) ∨ J52Tie x) ∧
          (ResB2T x s ∨
            (ResJ0b F s ∧ Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0) ∧
              ¬ J0TiltOK F (x 3 - x 4) (x 4 - x 0))))) → ¬ IsLocallyRupert (univ.image x) →
      (CellA5 (shY (frameY x 1 0 2 6)) ∨ CellA8 (shY (frameY x 1 0 2 6)) ∨
          ∃ lam, CertOK9 (shY (frameY x 1 0 2 6)) lam)

theorem residual6_of_residual7 (h : OffBandT2Residual7) : OffBandT2Residual6 := by
  intro x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat hQ hNR
  rcases hQ with hτ0 | ⟨hQ, hSp, hap, hτp, hk, hs1, hR⟩
  · exact h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat (Or.inl hτ0) hNR
  by_cases hX : F.f 4 (x 5) = F.f 4 (x 2) ∨ J52Tie x
  · exact h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat
      (Or.inr ⟨hQ, hSp, hap, hτp, hk, hs1, hX, hR⟩) hNR
  simp only [not_or] at hX
  obtain ⟨hne4, hJ⟩ := hX
  have C := tailCtx_of hdom hT
  exact absurd (T24.EM.isLocallyRupert_of_lexAny F
    (lexAny_t2_q45 F C.hx3 hs1 C.ht hσ (lt_of_le_of_ne hb hne4) h02 hR hJ)) hNR

end Minimality.OffBandT2Res7
