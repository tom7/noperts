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

/-- `Z4 < Z0` in case B (`0 < w0`). -/
theorem k0p4_z4_lt_z0 (F : S0xFac 9 s0x_S24 x) (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) (hw : 0 < ⟪x 0 - x 4, x 5 - x 4⟫) :
    LexLt3 (lexZ F k0V4L ![0, 0, 0] 4) (lexZ F k0V4L ![0, 0, 0] 0) := by
  have hb : 0 < ⟪x 5 - x 4, x 0 - x 4⟫ := by linarith [real_inner_comm (x 0 - x 4) (x 5 - x 4)]
  have h := k0p3_pos_a F hdecK hth6 0 (Or.inl rfl) hb
  exact k0p2_lexLt_of_w F 4 0 (by linarith [real_inner_comm (x 0 - x 4) (x 6 - x 4)])

/-! ### Open letters derived (level 0 suffices), division-free -/

end Minimality.T24.OSpec
