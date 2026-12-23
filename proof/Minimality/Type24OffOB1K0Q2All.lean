module

public import Minimality.Type24OffOB1K0TieWrap
public import Minimality.Type24OffOB1K0TieLE12
public import Minimality.Type24OffOB1K0R4E36

/-!
# Type24OffOB1K0Q2All

K0 R4 stratum Q2 (s = 1, k0DK x < 0, b2 <= 1, not K0CornC, not OB1) closed by one theorem k0R4_Q2_all: a1 > 1 by k0q2_core (sign of <N0, x5 - x4>, letters e54x / e54n / k0q2_e54ng1), a1 <= 1 by k0R4_Q2_e63 off the z2 tie and k0R4_Q2_tie_c on it.  Remaining piece hz: a1 > 1 with <N0, x5 - x4> = 0.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.LexCell Minimality.T24.ViewGen Minimality.T24.K0fc

namespace Minimality.T24.K0fc

variable {x : Fin 7 → ℝ³}

theorem k0q2_uniq (u v w y : ℝ³) (hu : 0 < ⟪u, u⟫) (hv : 0 < ⟪v, v⟫) (hw : 0 < ⟪w, w⟫)
    (huv : ⟪u, v⟫ = 0) (huw : ⟪u, w⟫ = 0) (hvw : ⟪v, w⟫ = 0) (a b c a' b' c' : ℝ)
    (h : y = a • u + b • v + c • w) (h' : y = a' • u + b' • v + c' • w) :
    a = a' ∧ b = b' ∧ c = c' := by
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  have hwu : ⟪w, u⟫ = 0 := by rw [real_inner_comm]; exact huw
  have hwv : ⟪w, v⟫ = 0 := by rw [real_inner_comm]; exact hvw
  have e := h.symm.trans h'
  have e1 := congrArg (fun z => ⟪z, u⟫) e
  have e2 := congrArg (fun z => ⟪z, v⟫) e
  have e3 := congrArg (fun z => ⟪z, w⟫) e
  simp only [inner_add_left, real_inner_smul_left, hvu, hwu, huv, hvw, hwv, huw] at e1 e2 e3
  refine ⟨?_, ?_, ?_⟩
  · exact mul_right_cancel₀ hu.ne' (by linarith)
  · exact mul_right_cancel₀ hv.ne' (by linarith)
  · exact mul_right_cancel₀ hw.ne' (by linarith)

set_option maxHeartbeats 2000000 in
theorem k0q2_facets (F : S0xFac 9 s0x_S24 x) {a1 b1 c1 g mu q : ℝ}
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = mu • (x 0 - x 4) + (mu * q) • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = (1 : ℝ) • (x 0 - x 4) + q • (x 3 - x 4))
    (pb1 : 0 < b1) (pc1 : 0 < c1) (pq : 0 < q) (hmu : 1 < mu) (hg : 1 ≤ g) (hb2 : mu * q ≤ 1)
    (hc1 : c1 < 1) (hD : 0 < mu * q * c1 - b1 * g) :
    ⟪F.N 1, x 5 - x 4⟫ < 0 ∧
    mu * ⟪F.N 5, x 5 - x 4⟫ = (g - 1) * F.f 5 (x 4) ∧ mu * ⟪F.N 7, x 5 - x 4⟫ = (g - 1) * F.f 7 (x 4) ∧
    b1 < mu * q ∧ 0 < mu * (1 - b1) - a1 * (1 - mu * q) ∧
    (g = 1 → ⟪F.N 7, x 0 - x 1⟫ < 0) ∧
    (mu * q * c1 - b1 * g) * ⟪F.N 0, x 5 - x 4⟫ = (-F.f 0 (x 4)) * (q * c1 + g * (q * (a1 - 1) - b1)) ∧
    ⟪F.N 0, x 5 - x 4⟫ = -F.f 0 (x 4) + q * (F.f 0 (x 3) - F.f 0 (x 4)) := by
  have hx5' : x 5 - x 4 = (1 : ℝ) • (x 0 - x 4) + q • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    rw [hx5]; simp
  have mu0 : 0 < mu := by linarith
  have g0 : 0 < g := by linarith
  -- facet 0
  have n04 := F.neg 0 4 (by decide)
  have L01 := k0fc_f_lin F 0 1 a1 b1 c1 hx1
  have L02 := k0fc_f_lin F 0 2 mu (mu * q) g hx2
  have L05 := k0fc_f_lin F 0 5 1 q 0 hx5'
  rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide)] at L01
  rw [F.zero 0 2 (by decide), F.zero 0 0 (by decide)] at L02
  rw [F.zero 0 0 (by decide)] at L05
  have e6 : (mu * q * c1 - b1 * g) * (F.f 0 (x 6) - F.f 0 (x 4)) =
      (-F.f 0 (x 4)) * ((mu * q) * (1 - a1) + b1 * (mu - 1)) := by
    linear_combination (-(mu * q)) * L01 + b1 * L02
  have hv0 : mu * (F.f 0 (x 5) - F.f 0 (x 4)) = -F.f 0 (x 4) - g * (F.f 0 (x 6) - F.f 0 (x 4)) := by
    linear_combination mu * L05 - L02
  have hv0' : mu * ((mu * q * c1 - b1 * g) * (F.f 0 (x 5) - F.f 0 (x 4))) =
      mu * ((-F.f 0 (x 4)) * (q * c1 + g * (q * (a1 - 1) - b1))) := by
    linear_combination (mu * q * c1 - b1 * g) * hv0 - g * e6
  have hv0'' := mul_left_cancel₀ mu0.ne' hv0'
  have o0id : (mu * q * c1 - b1 * g) * ⟪F.N 0, x 5 - x 4⟫ =
      (-F.f 0 (x 4)) * (q * c1 + g * (q * (a1 - 1) - b1)) := by
    rw [F.inner_sub]; exact hv0''
  have o0q : ⟪F.N 0, x 5 - x 4⟫ = -F.f 0 (x 4) + q * (F.f 0 (x 3) - F.f 0 (x 4)) := by
    rw [F.inner_sub]; linear_combination L05
  -- facet 1
  have n12 := F.neg 1 2 (by decide)
  have n14 := F.neg 1 4 (by decide)
  have L12 := k0fc_f_lin F 1 2 mu (mu * q) g hx2
  have L15 := k0fc_f_lin F 1 5 1 q 0 hx5'
  rw [F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at L12 L15
  have hv1 : mu * (F.f 1 (x 5) - F.f 1 (x 4)) = F.f 1 (x 2) + (g - 1) * F.f 1 (x 4) := by
    linear_combination mu * L15 - L12
  have o1 : ⟪F.N 1, x 5 - x 4⟫ < 0 := by
    rw [F.inner_sub]
    have : mu * (F.f 1 (x 5) - F.f 1 (x 4)) < 0 := by
      rw [hv1]; nlinarith only [n12, mul_nonneg (sub_nonneg.2 hg) (neg_nonneg.2 n14.le)]
    exact neg_of_mul_neg_right this mu0.le
  -- facets 5, 7
  have L52 := k0fc_f_lin F 5 2 mu (mu * q) g hx2
  have L55 := k0fc_f_lin F 5 5 1 q 0 hx5'
  rw [F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at L52
  rw [F.zero 5 6 (by decide)] at L55
  have o5 : mu * ⟪F.N 5, x 5 - x 4⟫ = (g - 1) * F.f 5 (x 4) := by
    rw [F.inner_sub]; linear_combination mu * L55 - L52
  have L72 := k0fc_f_lin F 7 2 mu (mu * q) g hx2
  have L75 := k0fc_f_lin F 7 5 1 q 0 hx5'
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at L72
  rw [F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at L75
  have o7 : mu * ⟪F.N 7, x 5 - x 4⟫ = (g - 1) * F.f 7 (x 4) := by
    rw [F.inner_sub]; linear_combination mu * L75 - L72
  -- facet 2
  have L21 := k0fc_f_lin F 2 1 a1 b1 c1 hx1
  have L22 := k0fc_f_lin F 2 2 mu (mu * q) g hx2
  have L25 := k0fc_f_lin F 2 5 1 q 0 hx5'
  rw [F.zero 2 0 (by decide)] at L21 L22 L25
  rw [F.zero 2 2 (by decide)] at L22
  rw [F.zero 2 5 (by decide)] at L25
  have hy3' : F.f 2 (x 3) = F.f 2 (x 4) := by
    have : q * (F.f 2 (x 3) - F.f 2 (x 4)) = 0 := by linear_combination -L25
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h pq.ne'
    · linarith
  rw [hy3'] at L21 L22
  have Wsig : 0 < g * (1 - a1) + c1 * (mu - 1) :=
    k0ws_key g0 (F.neg 2 1 (by decide)) (F.neg 2 4 (by decide)) (by linear_combination g * L21 - c1 * L22)
  -- facets 6, 7: the wedge
  have L61 := k0fc_f_lin F 6 1 a1 b1 c1 hx1
  have L62 := k0fc_f_lin F 6 2 mu (mu * q) g hx2
  have L65 := k0fc_f_lin F 6 5 1 q 0 hx5'
  rw [F.zero 6 3 (by decide)] at L61 L62
  rw [F.zero 6 2 (by decide)] at L62
  rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at L65
  have Br6 : 0 < g * (1 - b1 - a1 * (1 - q)) + c1 * (mu - 1) :=
    k0ws_key g0 (F.neg 6 1 (by decide)) (F.neg 6 4 (by decide))
      (by linear_combination g * L61 - (g * a1 - c1 * mu) * L65 - c1 * L62)
  have L71 := k0fc_f_lin F 7 1 a1 b1 c1 hx1
  rw [F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at L71
  have Br7 : 0 < mu * (1 - b1 - c1) + a1 * (mu * q + g - 1) :=
    k0ws_key mu0 (F.neg 7 1 (by decide)) (F.neg 7 4 (by decide))
      (by linear_combination mu * L71 - a1 * L72)
  have hHs : 0 < mu * (1 - b1) - a1 * (1 - mu * q) := by
    have hM : 0 < mu + g - 1 := by linarith
    have : (mu * (1 - b1) - a1 * (1 - mu * q)) * (mu + g - 1) =
        mu * (g * (1 - b1 - a1 * (1 - q)) + c1 * (mu - 1)) +
          (mu - 1) * (mu * (1 - b1 - c1) + a1 * (mu * q + g - 1)) := by ring
    have h2 : 0 < (mu * (1 - b1) - a1 * (1 - mu * q)) * (mu + g - 1) := by
      rw [this]; have h5 := mul_pos mu0 Br6; have h6 := mul_pos (sub_pos.2 hmu) Br7; linarith
    exact (pos_iff_pos_of_mul_pos h2).2 hM
  have hb12 : b1 < mu * q := by
    nlinarith only [hD, mul_nonneg pb1.le (sub_nonneg.2 hg), mul_pos (mul_pos mu0 pq) (sub_pos.2 hc1)]
  refine ⟨o1, o5, o7, hb12, hHs, ?_, o0id, o0q⟩
  intro hg1
  subst hg1
  have hmu0 : mu ≠ 0 := mu0.ne'
  have Y0 : F.f 7 (x 0) = (1 + q) * F.f 7 (x 4) := by
    apply mul_left_cancel₀ hmu0
    linear_combination (-1 : ℝ) * L72
  have Y1 : mu * F.f 7 (x 1) = (mu * (1 - b1 - c1) + a1 * (mu * q)) * F.f 7 (x 4) := by
    linear_combination mu * L71 - a1 * L72
  have W : 0 < q + b1 + c1 - a1 * q := by
    nlinarith only [pb1, mul_pos pq Wsig, mul_nonneg pc1.le (sub_nonneg.2 hb2), mul_pos pq pc1]
  have n74 := F.neg 7 4 (by decide)
  rw [F.inner_sub]
  have : mu * (F.f 7 (x 0) - F.f 7 (x 1)) = mu * (F.f 7 (x 4) * (q + b1 + c1 - a1 * q)) := by
    linear_combination mu * Y0 - Y1
  have h2 := mul_left_cancel₀ hmu0 this
  rw [h2]
  exact mul_neg_of_neg_of_pos n74 W

/-! ### letters e54n with g = 1, and the facet-0 tie variants -/

private theorem k0q2_ok54ng1 : viewOK k0le_L54n k0e36_cm {2, 3, 6} {0, 1, 4, 5, 7, 8}
    [(0, 0, .neg), (1, 0, .neg), (5, 0, .zero), (7, 0, .zero), (7, 1, .neg)]
    [[(2, 0, 0, .pos)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [[(3, 2), (2, 3)]] = true := by decide

theorem k0q2_e54ng1 (F : S0xFac 9 s0x_S24 x) (h0 : ⟪F.N 0, x 5 - x 4⟫ < 0)
    (h1 : ⟪F.N 1, x 5 - x 4⟫ < 0) (h5 : ⟪F.N 5, x 5 - x 4⟫ = 0) (h7 : ⟪F.N 7, x 5 - x 4⟫ = 0)
    (h7' : ⟪F.N 7, x 0 - x 1⟫ < 0)
    (r02 : 0 < ⟪x 2 - x 0, x 5 - x 4⟫) (r34 : ⟪x 4 - x 3, x 5 - x 4⟫ < 0)
    (r40 : 0 < ⟪x 0 - x 4, x 5 - x 4⟫)
    (r23 : ⟪x 3 - x 2, x 5 - x 4⟫ ≠ 0 ∨ ⟪x 3 - x 2, x 0 - x 1⟫ ≠ 0 ∨ ⟪x 3 - x 2, x 0 - x 3⟫ ≠ 0) :
    Gen.LexAny F :=
  lexAny_of_view F k0le_L54n ![0, 0, 0] k0e36_cm {2, 3, 6} {0, 1, 4, 5, 7, 8}
    [(0, 0, .neg), (1, 0, .neg), (5, 0, .zero), (7, 0, .zero), (7, 1, .neg)] ⟨h0, h1, h5, h7, h7'⟩
    [[(2, 0, 0, .pos)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]]
    ⟨k0r4z_pos _ _ _ r02, k0e36_negl _ _ _ r34, k0r4z_pos _ _ _ r40⟩
    [] trivial [[(3, 2), (2, 3)]] (k0le_lexne _ _ _ _ _ r23) k0q2_ok54ng1

end Minimality.T24.K0fc
