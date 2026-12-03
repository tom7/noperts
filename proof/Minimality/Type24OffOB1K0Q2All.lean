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
      rw [hv1]; nlinarith [mul_nonneg (sub_nonneg.2 hg) (neg_nonneg.2 n14.le)]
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
    nlinarith [mul_nonneg pb1.le (sub_nonneg.2 hg), mul_pos (mul_pos mu0 pq) (sub_pos.2 hc1)]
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
    nlinarith [mul_pos pq Wsig, mul_nonneg pc1.le (sub_nonneg.2 hb2), mul_pos pq pc1]
  have n74 := F.neg 7 4 (by decide)
  rw [F.inner_sub]
  have : mu * (F.f 7 (x 0) - F.f 7 (x 1)) = mu * (F.f 7 (x 4) * (q + b1 + c1 - a1 * q)) := by
    linear_combination mu * Y0 - Y1
  have h2 := mul_left_cancel₀ hmu0 this
  rw [h2]
  exact mul_neg_of_neg_of_pos n74 W

/-! ### letters e54n with g = 1, and the facet-0 tie variants -/

theorem k0q2_ok54ng1 : viewOK k0le_L54n k0e36_cm {2, 3, 6} {0, 1, 4, 5, 7, 8}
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

set_option maxHeartbeats 2000000 in
theorem k0q2_core (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) {a1 b1 c1 g mu q : ℝ}
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = mu • (x 0 - x 4) + (mu * q) • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = (1 : ℝ) • (x 0 - x 4) + q • (x 3 - x 4))
    (pb1 : 0 < b1) (pc1 : 0 < c1) (pq : 0 < q) (hmu : 1 < mu) (hg : 1 ≤ g) (hb2 : mu * q ≤ 1)
    (ha1 : 1 < a1) (hc1 : c1 < 1) (hD : 0 < mu * q * c1 - b1 * g)
    (hα : 0 < ⟪x 0 - x 4, x 0 - x 4⟫) (hβ : 0 < ⟪x 3 - x 4, x 3 - x 4⟫)
    (hz : ⟪F.N 0, x 5 - x 4⟫ ≠ 0) : Gen.LexAny F := by
  have hmu0 : 0 < mu := by linarith
  obtain ⟨o1, o5, o7, hb12, hHs, o7', -, -⟩ := k0q2_facets F hx1 hx2 hx5 pb1 pc1 pq hmu hg hb2 hc1 hD
  have ip := k0wl_ip h3 a1 b1 c1 mu (mu * q) g 1 q hx1 hx2 hx5
  generalize ⟪x 0 - x 4, x 0 - x 4⟫ = A at hα ip
  generalize ⟪x 3 - x 4, x 3 - x 4⟫ = B at hβ ip
  generalize ⟪x 6 - x 4, x 6 - x 4⟫ = C at ip
  have e01v : ⟪x 1 - x 0, x 5 - x 4⟫ = A * (a1 - 1) + B * (q * b1) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have e12v : ⟪x 2 - x 1, x 5 - x 4⟫ = A * (mu - a1) + B * (q * (mu * q - b1)) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have e23v : ⟪x 3 - x 2, x 5 - x 4⟫ = B * (q * (1 - mu * q)) - A * mu := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have e02v : ⟪x 2 - x 0, x 5 - x 4⟫ = A * (mu - 1) + B * (q * (mu * q)) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have t23 : ⟪x 3 - x 2, x 0 - x 3⟫ = -(mu * A) - (1 - mu * q) * B := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have r34v : ⟪x 4 - x 3, x 5 - x 4⟫ = -(B * q) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have r40v : ⟪x 0 - x 4, x 5 - x 4⟫ = A := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]
  have hAB : 0 < B * q := mul_pos hβ pq
  have r34 : ⟪x 4 - x 3, x 5 - x 4⟫ < 0 := by rw [r34v]; linarith
  have r40 : 0 < ⟪x 0 - x 4, x 5 - x 4⟫ := by rw [r40v]; exact hα
  have r02 : 0 < ⟪x 2 - x 0, x 5 - x 4⟫ := by
    rw [e02v]; nlinarith [mul_pos hα (sub_pos.2 hmu), mul_pos hAB (mul_pos hmu0 pq)]
  have e01p : 0 < ⟪x 1 - x 0, x 5 - x 4⟫ := by
    rw [e01v]; nlinarith [mul_pos hα (sub_pos.2 ha1), mul_pos hAB pb1]
  have r23 : ⟪x 3 - x 2, x 5 - x 4⟫ ≠ 0 ∨ ⟪x 3 - x 2, x 0 - x 1⟫ ≠ 0 ∨ ⟪x 3 - x 2, x 0 - x 3⟫ ≠ 0 := by
    by_contra hh; push Not at hh
    obtain ⟨hh1, -, hh3⟩ := hh
    rw [e23v] at hh1; rw [t23] at hh3
    have : (1 - mu * q) * (B * (1 + q)) = 0 := by linear_combination hh1 - hh3
    rcases mul_eq_zero.1 this with h | h
    · nlinarith [mul_pos hα hmu0]
    · nlinarith
  have rim : (0 < ⟪x 1 - x 0, x 5 - x 4⟫ ∧ 0 < ⟪x 2 - x 1, x 5 - x 4⟫ ∧ 0 ≤ ⟪x 3 - x 2, x 5 - x 4⟫) ∨
      (0 < ⟪x 1 - x 0, x 5 - x 4⟫ ∧ ⟪x 3 - x 2, x 5 - x 4⟫ < 0) := by
    rcases lt_or_ge ⟪x 3 - x 2, x 5 - x 4⟫ 0 with h | h
    · exact Or.inr ⟨e01p, h⟩
    · refine Or.inl ⟨e01p, ?_, h⟩
      rw [e23v] at h
      have h1b : 0 < 1 - mu * q := by
        by_contra h'; push Not at h'
        nlinarith [mul_nonneg hAB.le (neg_nonneg.2 h'), mul_pos hα hmu0]
      have hk : (1 - mu * q) * ⟪x 2 - x 1, x 5 - x 4⟫ =
          A * (mu * (1 - b1) - a1 * (1 - mu * q)) + (mu * q - b1) * ⟪x 3 - x 2, x 5 - x 4⟫ := by
        rw [e12v, e23v]; ring
      have hpos : 0 < (1 - mu * q) * ⟪x 2 - x 1, x 5 - x 4⟫ := by
        rw [hk]
        have h6 := mul_pos hα hHs
        have h7 : 0 ≤ (mu * q - b1) * ⟪x 3 - x 2, x 5 - x 4⟫ :=
          mul_nonneg (sub_pos.2 hb12).le (by rw [e23v]; exact h)
        nlinarith [h6, h7]
      exact (pos_iff_pos_of_mul_pos hpos).1 h1b
  have hg5 : (⟪F.N 5, x 5 - x 4⟫ < 0 ∧ ⟪F.N 7, x 5 - x 4⟫ < 0) ∨
      (⟪F.N 5, x 5 - x 4⟫ = 0 ∧ ⟪F.N 7, x 5 - x 4⟫ = 0 ∧ g = 1) := by
    rcases hg.eq_or_lt with h | h
    · right
      refine ⟨?_, ?_, h.symm⟩
      · have := o5; rw [← h, sub_self, zero_mul] at this
        exact (mul_eq_zero.1 this).resolve_left hmu0.ne'
      · have := o7; rw [← h, sub_self, zero_mul] at this
        exact (mul_eq_zero.1 this).resolve_left hmu0.ne'
    · left
      refine ⟨?_, ?_⟩
      · refine neg_of_mul_neg_right ?_ hmu0.le
        rw [o5]; exact mul_neg_of_pos_of_neg (sub_pos.2 h) (F.neg 5 4 (by decide))
      · refine neg_of_mul_neg_right ?_ hmu0.le
        rw [o7]; exact mul_neg_of_pos_of_neg (sub_pos.2 h) (F.neg 7 4 (by decide))
  rcases lt_or_gt_of_ne hz with h0 | h0
  · rcases hg5 with ⟨h5, h7⟩ | ⟨h5, h7, hg1⟩
    · exact lexAny_of_e54n F h0 o1 h5 h7 r02 r34 r40 r23
    · exact k0q2_e54ng1 F h0 o1 h5 h7 (o7' hg1) r02 r34 r40 r23
  · rcases hg5 with ⟨h5, h7⟩ | ⟨h5, h7, hg1⟩
    · exact lexAny_of_e54x F h5 h7 h0 o1 r34 r40 rim
    · exact lexAny_of_e54g1 F h5 h7 (o7' hg1) h0 o1 r34 r40 rim

set_option maxHeartbeats 2000000 in
theorem k0R4_Q2_all (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht1 : 1 < t) (hs1 : s = 1)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hB2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hDK : k0DK x < 0)
    (hb2 : oblX0 x 4 ≤ t * (oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4))
    (hC : ¬ K0CornC x) (hO : ¬ H24K.SAT.OB1 x)
    (hz : ∀ a1 b1 c1 : ℝ,
      x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4) → 1 < a1 →
      ⟪F.N 0, x 5 - x 4⟫ ≠ 0) :
    Gen.LexAny F := by
  have h3 := k0Orth3_of_frame hc hRA hdec
  obtain ⟨a1, b1, c1, a2, b2, g, p, q, hx1, hx2, hx5⟩ := k0vb_coords F hc hRA hdec
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  have hγ : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ := (vm_ABC_pos F).2.2
  obtain ⟨htq, htp, hq0, hq1, hp0, hp1, hpq, hps, hpS⟩ := k0R4_pq h3 hα hβ hx5 hdec hs ht1 hs1.le
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq'⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨mu, ha2, hb2'⟩ := k0vb_mu_of_kJ F h3 a2 b2 g p q hx2 hx5 pp hkJ
  have hp1' : p = 1 := hpS hs1
  have hmu : x 2 - x 4 = mu • (x 5 - x 4) + g • (x 6 - x 4) := by
    rw [hx2, hx5, ha2, hb2']; module
  have hDKe := k0_mu_DK F hmu
  have hmuB := k0vb_mu_B3 F hmu
  have hmu1 : 1 < mu := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) hB3.le]
  have hmut : mu ≤ t := by
    by_contra h; push Not at h
    nlinarith [mul_pos (sub_pos.2 h) hB3]
  have ha2' : 1 < a2 := by rw [ha2, hp1']; linarith
  have hb2le : mu * q ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hmut hq0.le]
  have hg1 := k0Q2_g_ge1 F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hq1 hB2 ha2' hC
  have hbc := k0r4x_b1c1 F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hq1 hB2
  have hFD := (k0ws_fac F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5).1
  have hx2' : x 2 - x 4 = mu • (x 0 - x 4) + (mu * q) • (x 3 - x 4) + g • (x 6 - x 4) := by
    rw [hx2, ha2, hb2', hp1']; simp only [mul_one]
  have hx5' : x 5 - x 4 = (1 : ℝ) • (x 0 - x 4) + q • (x 3 - x 4) := by rw [hx5, hp1']
  rw [hb2'] at hFD
  by_cases ha1 : 1 < a1
  · exact k0q2_core F h3 hx1 hx2' hx5' pb1 pc1 hq0 hmu1 hg1 hb2le ha1 (by linarith) hFD hα hβ
      (hz a1 b1 c1 hx1 ha1)
  · push Not at ha1
    have hF0s : ∀ a1' b1' c1' a2' b2' g' : ℝ,
        x 1 - x 4 = a1' • (x 0 - x 4) + b1' • (x 3 - x 4) + c1' • (x 6 - x 4) →
        x 2 - x 4 = a2' • (x 0 - x 4) + b2' • (x 3 - x 4) + g' • (x 6 - x 4) →
        (a1' - 1) * (b2' + g') < (a2' - 1) * (b1' + c1') := by
      intro a1' b1' c1' a2' b2' g' h1' h2'
      obtain ⟨e1, e2, e3⟩ := k0q2_uniq (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) (x 1 - x 4) hα hβ hγ
        h3.1 h3.2.1 h3.2.2 a1 b1 c1 a1' b1' c1' hx1 h1'
      obtain ⟨f1, f2, f3⟩ := k0q2_uniq (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) (x 2 - x 4) hα hβ hγ
        h3.1 h3.2.1 h3.2.2 a2 b2 g a2' b2' g' hx2 h2'
      subst e1 e2 e3 f1 f2 f3
      nlinarith [mul_nonneg (sub_nonneg.2 ha1) (add_pos pb2 pg).le,
        mul_pos (sub_pos.2 ha2') (add_pos pb1 pc1)]
    by_cases htie : ∀ a2' b2' g' : ℝ,
        x 2 - x 4 = a2' • (x 0 - x 4) + b2' • (x 3 - x 4) + g' • (x 6 - x 4) →
        ⟪x 6 - x 4, x 6 - x 4⟫ * g' ≠ ⟪x 3 - x 4, x 3 - x 4⟫ * b2' ∨
          ⟪x 3 - x 4, x 3 - x 4⟫ * b2' < ⟪x 0 - x 4, x 0 - x 4⟫ * (a2' - 1)
    · exact k0R4_Q2_e63 F hc hRA hdec hs ht1 hs1 hkJ hB3 hDK hb2 hF0s htie
    · push Not at htie
      obtain ⟨a2', b2', g', h2', hceq, -⟩ := htie
      obtain ⟨f1, f2, f3⟩ := k0q2_uniq (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) (x 2 - x 4) hα hβ hγ
        h3.1 h3.2.1 h3.2.2 a2 b2 g a2' b2' g' hx2 h2'
      subst f1 f2 f3
      have hr : vmC x / vmB x = b2 / g := by
        unfold vmC vmB
        rw [div_eq_div_iff hβ.ne' pg.ne']
        linarith [hceq]
      rw [hp1'] at hx5
      exact k0R4_Q2_tie_c F h3 a1 b1 c1 a2 b2 g q hx1 hx2 hx5 ha1 ha2' hg1 hbc hO hr

end Minimality.T24.K0fc
