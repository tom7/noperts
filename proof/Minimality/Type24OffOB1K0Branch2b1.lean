module

public import Minimality.Type24OffOB1K0Chords

/-!
# Type 24 `K0`: Branch 2b1 of the K0 closer (job K0MAIN part 4, 2026-12-01)

Carbon A120 Subbranch 2b1 with the corrected (I2b) of the A120 CHECK (nopert229 notes/RISK-OFFOB1-1201.md): `kJ = 0`, the K0
decomposition of `x6 - x4` along `e45` and `N 3` (any admissible S2 chord, `k0p3_dec`), `Delta_K < 0`, `c4 < 1`, Regime I
(`th6 > 0`, `th2 > 1`), `max(w0, w3) ≤ w5`: the view `4:603` with rim `0 1 2 3 4` is a lex cell.  Case A (`w0 ≤ w4`): lex chain
`Z0 < Z4 < Z3 < Z2`; case B (`w0 > w4`): `Z4 < Z0 < Z1`, `Z3 < Z2`, using `S4 W0 = (b4 + c4 - 1)(W0 - W4) - b4 (W2 - W4) - c4 (W6 - W4)`
(`W_v = ⟨x_v - x_1, e45⟩`).  The boundary `c4 = 1` (facet 0 edge-on) is not covered here.  Proofs by Haiku agents.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


namespace Minimality.T24.OSpec
open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell
variable {x : Fin 7 → ℝ³}

/-- Rim `0 1 2 3 4` (cycle order) for the view `4:603` when `c4 < 1`. -/
def k0p4Rim : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
/-- Facets up at the view (c4 < 1): facets 1, 4, 5, 7, 8. -/
def k0p4U : Finset (Fin 9) := {1, 4, 5, 7, 8}
/-- Facets down at the view (c4 < 1): facets 0, 2, 3, 6. -/
def k0p4Dn : Finset (Fin 9) := {0, 2, 3, 6}

/-- Case A (`w0 <= w4`): lex chain `Z0 < Z4 < Z3 < Z2`. -/
theorem k0p4_view_A (F : S0xFac 9 s0x_S24 x)
    (f0 : ⟪F.N 0, x 6 - x 4⟫ < 0) (f2 : ⟪F.N 2, x 6 - x 4⟫ < 0) (f6 : ⟪F.N 6, x 6 - x 4⟫ < 0)
    (h04 : LexLt3 (lexZ F k0V4L ![0, 0, 0] 0) (lexZ F k0V4L ![0, 0, 0] 4))
    (h43 : LexLt3 (lexZ F k0V4L ![0, 0, 0] 4) (lexZ F k0V4L ![0, 0, 0] 3))
    (h32 : LexLt3 (lexZ F k0V4L ![0, 0, 0] 3) (lexZ F k0V4L ![0, 0, 0] 2)) : Gen.LexAny F :=
  lexAny_of_view F k0V4L ![0, 0, 0] k0p4Rim k0p4U k0p4Dn [(0, 0, .neg), (2, 0, .neg), (6, 0, .neg)]
    ⟨f0, f2, f6⟩ [] trivial [] trivial [[(0, 4)], [(4, 3)], [(3, 2)]]
    (by unfold LexRimFacts CnfP; exact ⟨h04, h43, h32⟩) (by decide)

/-- Case B (`w4 < w0`): lex chain `Z4 < Z0 < Z1` and `Z4 < Z3 < Z2`. -/
theorem k0p4_view_B (F : S0xFac 9 s0x_S24 x)
    (f0 : ⟪F.N 0, x 6 - x 4⟫ < 0) (f2 : ⟪F.N 2, x 6 - x 4⟫ < 0) (f6 : ⟪F.N 6, x 6 - x 4⟫ < 0)
    (h40 : LexLt3 (lexZ F k0V4L ![0, 0, 0] 4) (lexZ F k0V4L ![0, 0, 0] 0))
    (h01 : LexLt3 (lexZ F k0V4L ![0, 0, 0] 0) (lexZ F k0V4L ![0, 0, 0] 1))
    (h32 : LexLt3 (lexZ F k0V4L ![0, 0, 0] 3) (lexZ F k0V4L ![0, 0, 0] 2)) : Gen.LexAny F :=
  lexAny_of_view F k0V4L ![0, 0, 0] k0p4Rim k0p4U k0p4Dn [(0, 0, .neg), (2, 0, .neg), (6, 0, .neg)]
    ⟨f0, f2, f6⟩ [] trivial [] trivial [[(3, 2)], [(4, 0)], [(0, 1)]]
    (by unfold LexRimFacts CnfP; exact ⟨h32, h40, h01⟩) (by decide)


/-- Radon relation on `e = x5 - x4`: `<x3 - x4, e> = t L - m <x0 - x4, e>`, `m = s + t - 1`, `L = <e, e>`. -/
theorem k0p4_w3 (x : Fin 7 → ℝ³) (s t : ℝ)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 3 - x 4, x 5 - x 4⟫ = t * ⟪x 5 - x 4, x 5 - x 4⟫ - (s + t - 1) * ⟪x 0 - x 4, x 5 - x 4⟫ := by
  have h := k0p2_radon_e x s t hdec (x 5 - x 4)
  simp only [inner_sub_left, inner_sub_right] at h ⊢
  linear_combination h

/-- Case A letter `Z4 < Z3` (lex), from `w0 <= w4` (Radon: `<x3-x4,e> >= t L > 0`). -/
theorem k0p4_z4_lt_z3 (F : S0xFac 9 s0x_S24 x) (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3)
    (s t : ℝ) (ht : 0 < t) (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) (hw0 : ⟪x 0 - x 4, x 5 - x 4⟫ ≤ 0) :
    LexLt3 (lexZ F k0V4L ![0, 0, 0] 4) (lexZ F k0V4L ![0, 0, 0] 3) := by
  have hL := k0p2_L_pos x hth6
  have hL' := real_inner_self_eq_norm_sq (x 5 - x 4)
  have hw3 : 0 < ⟪x 3 - x 4, x 5 - x 4⟫ := by
    rw [k0p4_w3 x s t hdec, hL']
    have hm : 0 < s + t - 1 := by linarith
    nlinarith [mul_nonneg hm.le (neg_nonneg.2 hw0), mul_pos ht hL]
  have hd := k0p3_decomp_inner F hdecK (x 3 - x 4)
  rw [k0p2_facet3_zero F 3 (Or.inr rfl), mul_zero, add_zero] at hd
  have hNN := k0p2_NN_pos F
  have hc' : ⟪x 5 - x 4, x 3 - x 4⟫ = ⟪x 3 - x 4, x 5 - x 4⟫ := real_inner_comm _ _
  have key : 0 < ‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫ * ⟪x 6 - x 4, x 3 - x 4⟫ := by
    rw [hd, hc']; exact mul_pos (mul_pos hth6 hNN) hw3
  have hpos : 0 < ⟪x 3 - x 4, x 6 - x 4⟫ := by
    rw [real_inner_comm]
    exact (mul_pos_iff_of_pos_left (mul_pos hL hNN)).1 key
  exact k0p2_lexLt_of_w F 4 3 hpos

/-- Case A letter `Z0 < Z4` (lex), from `w0 <= w4`, with the level-1 tie break `<x4-x0,x4-x0> > 0`. -/
theorem k0p4_z0_lt_z4 (F : S0xFac 9 s0x_S24 x) (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) (hw0 : ⟪x 0 - x 4, x 5 - x 4⟫ ≤ 0) (hne : x 4 - x 0 ≠ 0) :
    LexLt3 (lexZ F k0V4L ![0, 0, 0] 0) (lexZ F k0V4L ![0, 0, 0] 4) := by
  have hL := k0p2_L_pos x hth6
  have hd := k0p3_decomp_inner F hdecK (x 0 - x 4)
  rw [k0p2_facet3_zero F 0 (Or.inl rfl), mul_zero, add_zero] at hd
  have hNN := k0p2_NN_pos F
  have hc' : ⟪x 5 - x 4, x 0 - x 4⟫ = ⟪x 0 - x 4, x 5 - x 4⟫ := real_inner_comm _ _
  have key : ‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫ * ⟪x 6 - x 4, x 0 - x 4⟫ ≤ 0 := by
    rw [hd, hc']; exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hth6 hNN).le hw0
  have h0 : ⟪x 6 - x 4, x 0 - x 4⟫ ≤ 0 := by
    by_contra hc; push Not at hc
    have := mul_pos (mul_pos hL hNN) hc
    linarith
  have hself : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.2 hne
  have c1 := real_inner_comm (x 0 - x 4) (x 6 - x 4)
  have c2 := real_inner_comm (x 0) (x 6)
  have c3 := real_inner_comm (x 0) (x 4)
  have c4 := real_inner_comm (x 4) (x 6)
  have c5 := real_inner_comm (x 4 - x 0) (x 4 - x 0)
  unfold LexLt3 LexPos3
  simp only [lexZ, k0V4L, Lev.vec, Matrix.cons_val_zero, Matrix.cons_val_one, inner_sub_left, inner_sub_right,
    inner_sub_left, inner_sub_right] at h0 hself ⊢
  rcases lt_or_eq_of_le h0 with hlt | heq
  · left; linarith
  · right; refine ⟨by linarith, Or.inl ?_⟩; linarith

/-! ### Facet signs and assembly -/

theorem k0p4_facets (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hD : k0DK x < 0) (hc4 : oblX6 x 4 < 1) :
    ⟪F.N 0, x 6 - x 4⟫ < 0 ∧ ⟪F.N 2, x 6 - x 4⟫ < 0 ∧ ⟪F.N 6, x 6 - x 4⟫ < 0 := by
  have h5 : 0 < oblX0 x 5 := (M4.type24OfFac F).X0_pos (v := 5) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [k0_v4_f0]; exact mul_neg_of_pos_of_neg (by linarith) (F.neg 0 6 (by decide))
  · have h := k0_S48_2 F hkJ
    have h' : oblX0 x 5 * ⟪F.N 2, x 6 - x 4⟫ < 0 := by
      rw [h]; exact mul_neg_of_neg_of_pos hD (neg_pos.2 (F.neg 2 6 (by decide)))
    exact neg_of_mul_neg_right h' h5.le
  · have h := k0_S48_6 F hkJ
    have h' : oblX0 x 5 * ⟪F.N 6, x 6 - x 4⟫ < 0 := by
      rw [h]; exact mul_neg_of_neg_of_pos hD (neg_pos.2 (F.neg 6 6 (by decide)))
    exact neg_of_mul_neg_right h' h5.le

/-- Case A (`w0 <= w4`) of the 2b1 closer, with the open letter `Z3 < Z2` as hypothesis `h32`. -/
theorem lexAny_of_v4603_2b1A_dec (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3)
    (s t : ℝ) (ht : 0 < t) (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hD : k0DK x < 0) (hc4 : oblX6 x 4 < 1)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) (hw0 : ⟪x 0 - x 4, x 5 - x 4⟫ ≤ 0)
    (h32 : LexLt3 (lexZ F k0V4L ![0, 0, 0] 3) (lexZ F k0V4L ![0, 0, 0] 2)) : Gen.LexAny F := by
  obtain ⟨f0, f2, f6⟩ := k0p4_facets F hkJ hD hc4
  exact k0p4_view_A F f0 f2 f6 (k0p4_z0_lt_z4 F hdecK hth6 hw0 (k0p3_ne F 4 0 (by decide)))
    (k0p4_z4_lt_z3 F hdecK s t ht hst hdec hth6 hw0) h32

/-- `Z4 < Z0` in case B (`0 < w0`). -/
theorem k0p4_z4_lt_z0 (F : S0xFac 9 s0x_S24 x) (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) (hw : 0 < ⟪x 0 - x 4, x 5 - x 4⟫) :
    LexLt3 (lexZ F k0V4L ![0, 0, 0] 4) (lexZ F k0V4L ![0, 0, 0] 0) := by
  have hb : 0 < ⟪x 5 - x 4, x 0 - x 4⟫ := by linarith [real_inner_comm (x 0 - x 4) (x 5 - x 4)]
  have h := k0p3_pos_a F hdecK hth6 0 (Or.inl rfl) hb
  exact k0p2_lexLt_of_w F 4 0 (by linarith [real_inner_comm (x 0 - x 4) (x 6 - x 4)])

/-- Case B (`0 < w0`) of the 2b1 closer, with the open letters `Z0 < Z1` (h01) and `Z3 < Z2` (h32). -/
theorem lexAny_of_v4603_2b1B_dec (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3)
    (hD : k0DK x < 0) (hc4 : oblX6 x 4 < 1)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) (hw : 0 < ⟪x 0 - x 4, x 5 - x 4⟫)
    (h01 : LexLt3 (lexZ F k0V4L ![0, 0, 0] 0) (lexZ F k0V4L ![0, 0, 0] 1))
    (h32 : LexLt3 (lexZ F k0V4L ![0, 0, 0] 3) (lexZ F k0V4L ![0, 0, 0] 2)) : Gen.LexAny F := by
  obtain ⟨f0, f2, f6⟩ := k0p4_facets F hkJ hD hc4
  exact k0p4_view_B F f0 f2 f6 (k0p4_z4_lt_z0 F hdecK hth6 hw) h01 h32

/-! ### Open letters derived (level 0 suffices), division-free -/

/-- Algebra core for `W0 < 0` (frame identity `S4 W0 = (b4+c4-1)(W0-W4) - b4(W2-W4) - c4(W6-W4)`). -/
theorem k0p4_alg (a4 b4 c4 W0 W2 W4 W6 L : ℝ) (R4 : W4 = a4 * W0 + b4 * W2 + c4 * W6)
    (h4 : 1 ≤ a4) (hb : 0 < b4) (hc : 0 < c4) (hc1 : c4 < 1) (hL : 0 < L)
    (hD0 : 0 < W0 - W4) (hD0' : W0 - W4 ≤ L) (hD2 : L < W2 - W4) (hD6 : 0 < W6 - W4) :
    W0 < 0 := by
  have hS : 0 < a4 + b4 + c4 - 1 := by linarith
  have key : (a4 + b4 + c4 - 1) * W0 =
      (b4 + c4 - 1) * (W0 - W4) - b4 * (W2 - W4) - c4 * (W6 - W4) := by
    linear_combination (-1 : ℝ) * R4
  have hR : (b4 + c4 - 1) * (W0 - W4) - b4 * (W2 - W4) - c4 * (W6 - W4) < 0 := by
    rcases le_total 0 (b4 + c4 - 1) with h | h
    · nlinarith [mul_le_mul_of_nonneg_left hD0' h, mul_lt_mul_of_pos_left hD2 hb,
        mul_pos hc hD6, mul_lt_mul_of_pos_right hc1 hL]
    · nlinarith [mul_nonneg (neg_nonneg.2 h) hD0.le, mul_pos hb (by linarith : (0:ℝ) < W2 - W4),
        mul_pos hc hD6]
  have : (a4 + b4 + c4 - 1) * W0 < 0 := by rw [key]; exact hR
  exact neg_of_mul_neg_right this hS.le

/-- `W0 = <x0 - x1, e> < 0` in case B (`0 < <x0-x4,e>`), with `<x0,e> <= <x5,e>`, `1 <= a4`, `c4 < 1`. -/
theorem k0p4_W0_neg (F : S0xFac 9 s0x_S24 x)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) (hth2 : ‖x 5 - x 4‖ ^ 2 < ⟪x 2 - x 4, x 5 - x 4⟫)
    (hw : 0 < ⟪x 0 - x 4, x 5 - x 4⟫) (hw0 : ⟪x 0, x 5 - x 4⟫ ≤ ⟪x 5, x 5 - x 4⟫)
    (h4 : 1 ≤ oblX0 x 4) (hc4 : oblX6 x 4 < 1) :
    ⟪x 0 - x 1, x 5 - x 4⟫ < 0 := by
  have hb : 0 < oblX2 x 4 := (M4.type24OfFac F).X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := (M4.type24OfFac F).X6_pos (v := 4) (by decide)
  have hL := k0p2_L_pos x hth6
  have R4 := M4.inner_rep F 4 (x 5 - x 4)
  have hD0 : ⟪x 0 - x 4, x 5 - x 4⟫ = ⟪x 0 - x 1, x 5 - x 4⟫ - ⟪x 4 - x 1, x 5 - x 4⟫ := by
    rw [show x 0 - x 4 = (x 0 - x 1) - (x 4 - x 1) by abel, inner_sub_left]
  have hD6 : ⟪x 6 - x 4, x 5 - x 4⟫ = ⟪x 6 - x 1, x 5 - x 4⟫ - ⟪x 4 - x 1, x 5 - x 4⟫ := by
    rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, inner_sub_left]
  have hD2 : ⟪x 2 - x 4, x 5 - x 4⟫ = ⟪x 2 - x 1, x 5 - x 4⟫ - ⟪x 4 - x 1, x 5 - x 4⟫ := by
    rw [show x 2 - x 4 = (x 2 - x 1) - (x 4 - x 1) by abel, inner_sub_left]
  have hD0' : ⟪x 0 - x 4, x 5 - x 4⟫ ≤ ‖x 5 - x 4‖ ^ 2 := by
    rw [inner_sub_left]; linarith [k0p2_e_eq x]
  exact k0p4_alg _ _ _ _ _ _ _ _ R4 h4 (by linarith) hc hc4 hL (by linarith) (by linarith)
    (by linarith) (by linarith)

/-- Letter `Z3 < Z2` (dot `hdecK` with `x 2 - x 3`); needs `hth2`, `hw3 : <x3,e> <= <x5,e>`. -/
theorem k0p4_z3_lt_z2 (F : S0xFac 9 s0x_S24 x) (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) (hth2 : ‖x 5 - x 4‖ ^ 2 < ⟪x 2 - x 4, x 5 - x 4⟫)
    (hw3 : ⟪x 3, x 5 - x 4⟫ ≤ ⟪x 5, x 5 - x 4⟫) :
    LexLt3 (lexZ F k0V4L ![0, 0, 0] 3) (lexZ F k0V4L ![0, 0, 0] 2) := by
  have hL := k0p2_L_pos x hth6
  have hNN := k0p2_NN_pos F
  have hd := k0p3_decomp_inner F hdecK (x 2 - x 3)
  have hN : ⟪F.N 3, x 2 - x 3⟫ = F.f 3 (x 2) := by
    rw [show x 2 - x 3 = (x 2 - x 4) - (x 3 - x 4) by abel, inner_sub_right,
      k0p2_facet3_two_eq F, k0p2_facet3_zero F 3 (Or.inr rfl), sub_zero]
  have he : 0 < ⟪x 5 - x 4, x 2 - x 3⟫ := by
    have e1 : ⟪x 2 - x 3, x 5 - x 4⟫ = ⟪x 2 - x 4, x 5 - x 4⟫ - ⟪x 3 - x 4, x 5 - x 4⟫ := by
      rw [show x 2 - x 3 = (x 2 - x 4) - (x 3 - x 4) by abel, inner_sub_left]
    have e2 : ⟪x 3 - x 4, x 5 - x 4⟫ = ⟪x 3, x 5 - x 4⟫ - ⟪x 4, x 5 - x 4⟫ := inner_sub_left _ _ _
    have e3 : ⟪x 5 - x 4, x 5 - x 4⟫ = ⟪x 5, x 5 - x 4⟫ - ⟪x 4, x 5 - x 4⟫ := inner_sub_left _ _ _
    have e4 := real_inner_self_eq_norm_sq (x 5 - x 4)
    have e5 := k0p2_e_eq x
    rw [real_inner_comm (x 2 - x 3) (x 5 - x 4)]
    linarith
  rw [hN] at hd
  have t1 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫ * ⟪x 5 - x 4, x 2 - x 3⟫ :=
    mul_pos (mul_pos hth6 hNN) he
  have t2 : 0 < ‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6) * F.f 3 (x 2) := by
    rw [mul_assoc]
    exact mul_pos hL (mul_pos_of_neg_of_neg (k0p2_facet3_six_neg F) (k0p2_facet3_two_neg F))
  have key : 0 < ‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫ * ⟪x 6 - x 4, x 2 - x 3⟫ := by
    rw [hd]; linarith
  rw [real_inner_comm (x 2 - x 3) (x 6 - x 4)] at key
  have hpos : 0 < ⟪x 2 - x 3, x 6 - x 4⟫ := (mul_pos_iff_of_pos_left (mul_pos hL hNN)).1 key
  exact k0p2_lexLt_of_w F 3 2 hpos

/-- Letter `Z0 < Z1` (dot `hdecK` with `x 0 - x 1`) from `<x0-x1,e> < 0`. -/
theorem k0p4_z0_lt_z1 (F : S0xFac 9 s0x_S24 x) (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) (hW0 : ⟪x 0 - x 1, x 5 - x 4⟫ < 0) :
    LexLt3 (lexZ F k0V4L ![0, 0, 0] 0) (lexZ F k0V4L ![0, 0, 0] 1) := by
  have hL := k0p2_L_pos x hth6
  have hNN := k0p2_NN_pos F
  have hd := k0p3_decomp_inner F hdecK (x 0 - x 1)
  have hN0 : ⟪F.N 3, x 0 - x 1⟫ = -F.f 3 (x 1) := by
    rw [← F.hN, F.zero 3 0 (by decide)]; ring
  rw [hN0, real_inner_comm (x 0 - x 1) (x 5 - x 4)] at hd
  have t1 : ⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫ * ⟪x 0 - x 1, x 5 - x 4⟫ < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hth6 hNN) hW0
  have t2 : ‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6) * -F.f 3 (x 1) < 0 := by
    rw [mul_assoc]
    exact mul_neg_of_pos_of_neg hL (mul_neg_of_neg_of_pos (k0p2_facet3_six_neg F)
      (neg_pos.2 (F.neg 3 1 (by decide))))
  have key : ‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫ * ⟪x 6 - x 4, x 0 - x 1⟫ < 0 := by
    rw [hd]; linarith
  have hneg : ⟪x 6 - x 4, x 0 - x 1⟫ < 0 := neg_of_mul_neg_right key (mul_pos hL hNN).le
  have h1 : 0 < ⟪x 1 - x 0, x 6 - x 4⟫ := by
    rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]
    linarith [real_inner_comm (x 0 - x 1) (x 6 - x 4)]
  exact k0p2_lexLt_of_w F 0 1 h1

/-- Case A (`w0 <= w4`) of the 2b1 closer, with the letter `Z3 < Z2` derived. -/
theorem lexAny_of_v4603_2b1A_dec' (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3)
    (s t : ℝ) (ht : 0 < t) (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hD : k0DK x < 0) (hc4 : oblX6 x 4 < 1)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) (hw0 : ⟪x 0 - x 4, x 5 - x 4⟫ ≤ 0)
    (hth2 : ‖x 5 - x 4‖ ^ 2 < ⟪x 2 - x 4, x 5 - x 4⟫)
    (hw3 : ⟪x 3, x 5 - x 4⟫ ≤ ⟪x 5, x 5 - x 4⟫) : Gen.LexAny F := by
  obtain ⟨f0, f2, f6⟩ := k0p4_facets F hkJ hD hc4
  exact k0p4_view_A F f0 f2 f6 (k0p4_z0_lt_z4 F hdecK hth6 hw0 (k0p3_ne F 4 0 (by decide)))
    (k0p4_z4_lt_z3 F hdecK s t ht hst hdec hth6 hw0) (k0p4_z3_lt_z2 F hdecK hth6 hth2 hw3)

/-- Case B (`0 < w0`) of the 2b1 closer, with `Z0 < Z1` and `Z3 < Z2` derived. -/
theorem lexAny_of_v4603_2b1B_dec' (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3)
    (hD : k0DK x < 0) (hc4 : oblX6 x 4 < 1)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) (hw : 0 < ⟪x 0 - x 4, x 5 - x 4⟫)
    (hth2 : ‖x 5 - x 4‖ ^ 2 < ⟪x 2 - x 4, x 5 - x 4⟫)
    (hw3 : ⟪x 3, x 5 - x 4⟫ ≤ ⟪x 5, x 5 - x 4⟫)
    (hw0 : ⟪x 0, x 5 - x 4⟫ ≤ ⟪x 5, x 5 - x 4⟫)
    (h4 : 1 ≤ oblX0 x 4) : Gen.LexAny F := by
  obtain ⟨f0, f2, f6⟩ := k0p4_facets F hkJ hD hc4
  exact k0p4_view_B F f0 f2 f6 (k0p4_z4_lt_z0 F hdecK hth6 hw)
    (k0p4_z0_lt_z1 F hdecK hth6 (k0p4_W0_neg F hth6 hth2 hw hw0 h4 hc4))
    (k0p4_z3_lt_z2 F hdecK hth6 hth2 hw3)

end Minimality.T24.OSpec
