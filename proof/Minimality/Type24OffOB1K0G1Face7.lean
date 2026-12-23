module

public import MathlibSubset
public import Minimality.Type24OffOB1K0FaceChordR4
public import Minimality.Type24OffOB1K0G1Split

/-!
# Type24OffOB1K0G1Face7

K0 G1 g = 1 residue: facet-7 face-chord letters k0g1_L36 (rim 0 5 3 6 1, chord 3-6, e > 0) and k0g1_L23 (rim 0 1 2 3 4, chord 2-3, e < 0) on the view (x5 - x4) + e (x6 - x3); identities k0g1_H61, k0g1_W1, k0g1_hoff36; small-e choice k0g1_small; assembly k0G1_g1_res with tie strata hT1..hT3 as hypotheses.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.T24.K0fc

namespace Minimality.T24.K0fc

attribute [local simp] k0fc_z5m k0fc_z5a k0fc_z5b k0fc_z5c k0fc_z5d k0fc_z5e k0fc_z5f k0fc_z5g k0fc_z5h k0fc_z5i k0fc_z5j

/-! ### Identities (spec targets 1) -/

/-- `F0_6 = mu * H61` at `g = 1`, `a2 = mu p`, `b2 = mu q`. -/
private theorem k0g1_H61 (a1 b1 c1 a2 b2 g p q mu : ℝ) (h2a : a2 = mu * p) (h2b : b2 = mu * q) (hg : g = 1) :
    mu * (q * (a1 + c1 - 1) - b1 * p) = a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2 := by
  subst h2a h2b hg; ring

/-! ### Shared facts -/

theorem k0g1f_facts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {a1 b1 c1 p q mu : ℝ}
    (h1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (h5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (h2 : x 2 - x 4 = mu • (x 5 - x 4) + (x 6 - x 4)) :
    0 < a1 ∧ 0 < b1 ∧ 0 < c1 ∧ 0 < p ∧ 0 < q ∧ 0 < mu ∧ 1 < p + q ∧
    0 < a1 * q - b1 * p - c1 * p + p ∧ 0 < a1 * q - b1 * p ∧ 0 < q * (a1 + c1 - 1) - b1 * p ∧
    F.f 7 (x 4) < 0 ∧ F.f 7 (x 0) < F.f 7 (x 4) ∧ F.f 7 (x 5) = F.f 7 (x 4) ∧
    p * F.f 7 (x 0) = F.f 7 (x 4) * (p + q) ∧
    p * (F.f 7 (x 1) - F.f 7 (x 0)) = -F.f 7 (x 4) * (p * (b1 + c1) + q * (1 - a1)) := by
  have hx2 : x 2 - x 4 = (mu * p) • (x 0 - x 4) + (mu * q) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4) := by
    rw [h2, h5]; module
  have hx5' : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    rw [h5]; simp
  obtain ⟨ha1, hb1, hc1, hma, hmb, -, hp, hq⟩ := k0vb_pos F a1 b1 c1 (mu * p) (mu * q) 1 p q h1 hx2 h5
  have hmu : 0 < mu := (mul_pos_iff_of_pos_right hp).1 hma
  obtain ⟨-, hF06, -, -, hF54, -, -⟩ := k0ws_fac F a1 b1 c1 (mu * p) (mu * q) 1 p q h1 hx2 h5
  have hpq : 1 < p + q := by
    have := k0fc_f_lin F 6 5 p q 0 hx5'
    rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at this
    have ha := F.neg 6 4 (by decide)
    have hb := F.neg 6 0 (by decide)
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.mpr ha.le) (sub_nonneg.mpr hc), mul_pos hp (neg_pos.mpr hb)]
  have hφ4 := F.neg 7 4 (by decide)
  have hl7 := k0fc_f_lin F 7 2 (mu * p) (mu * q) 1 hx2
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at hl7
  have hrel : p * F.f 7 (x 0) = F.f 7 (x 4) * (p + q) := by
    have : mu * (p * F.f 7 (x 0)) = mu * (F.f 7 (x 4) * (p + q)) := by linear_combination (-1) * hl7
    exact mul_left_cancel₀ hmu.ne' this
  have hf5 : F.f 7 (x 5) = F.f 7 (x 4) := by
    have := k0fc_f_lin F 7 5 p q 0 hx5'
    rw [F.zero 7 3 (by decide)] at this
    linarith
  have hφ04 : F.f 7 (x 0) < F.f 7 (x 4) := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos hq (neg_pos.2 hφ4), mul_nonneg hp.le (sub_nonneg.2 hc)]
  have hl1 := k0fc_f_lin F 7 1 a1 b1 c1 h1
  rw [F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at hl1
  have e1 : p * F.f 7 (x 1) = F.f 7 (x 4) * (a1 * q - b1 * p - c1 * p + p) := by
    linear_combination p * hl1 + a1 * hrel
  have hf1 : p * (F.f 7 (x 1) - F.f 7 (x 0)) = -F.f 7 (x 4) * (p * (b1 + c1) + q * (1 - a1)) := by
    linear_combination p * hl1 + (a1 - 1) * hrel
  have hK : 0 < a1 * q - b1 * p - c1 * p + p :=
    k0ws_key hp (F.neg 7 1 (by decide)) hφ4 (by rw [e1]; ring)
  have hKB : 0 < a1 * q - b1 * p := by
    have : 0 < mu * (a1 * q - b1 * p) := by linarith [hF54]
    exact (mul_pos_iff_of_pos_left hmu).1 this
  have hH : 0 < q * (a1 + c1 - 1) - b1 * p := by
    have := k0g1_H61 a1 b1 c1 (mu * p) (mu * q) 1 p q mu rfl rfl rfl
    have h' : 0 < mu * (q * (a1 + c1 - 1) - b1 * p) := by rw [this]; exact hF06
    exact (mul_pos_iff_of_pos_left hmu).1 h'
  exact ⟨ha1, hb1, hc1, hp, hq, hmu, hpq, hK, hKB, hH, hφ4, hφ04, hf5, hrel, hf1⟩

/-! ### Orientation, unimodality, hoff helpers -/

/-! ### Small-e choice -/

/-! ### Assembly -/

end Minimality.T24.K0fc
