module

public import Minimality.Type24OffOB1K0G1FC5a
public import Minimality.Type24OffOB1K0G1T1b

/-!
# Type24OffOB1K0G1C1L

K0 G1 g = 1 c1 = 1 (P01 = 0, J64 double wall) lex letters: lexAny_of_L16 (levels x1 - x6, x4 - x1, cycle 0 1 2 5 3 4, F0g >= 0) and lexAny_of_L63 (levels x6 - x3, x2 - x3, x0 - x2, cycle 0 2 6 4, F0g < 0), metric-free with sign hypotheses; frame wrappers k0g1_T2_L16 / k0g1_T2_L63 (sign conditions F35 > 0, zc > 0, 1 - a1 < q, mu > 1 resp. b2 > p + q - 1, B b2 < C as hypotheses).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.LexCell Minimality.T24.ViewGen Minimality.T24.K0fc
namespace Minimality.T24.K0fc

variable {x : Fin 7 → ℝ³}

/-! ### facet sign helpers (incidence / convexity) -/

theorem k0c1L_fneg (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i j : Fin 7) (hi : i ∉ s0x_S24 t)
    (hj : j ∈ s0x_S24 t) : ⟪F.N t, x i - x j⟫ < 0 := by
  rw [F.inner_sub, F.zero t j hj]; linarith [F.neg t i hi]

theorem k0c1L_fpos (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i j : Fin 7) (hi : i ∈ s0x_S24 t)
    (hj : j ∉ s0x_S24 t) : 0 < ⟪F.N t, x i - x j⟫ := by
  rw [F.inner_sub, F.zero t i hi]; linarith [F.neg t j hj]

theorem k0c1L_fzero (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i j : Fin 7) (hi : i ∈ s0x_S24 t)
    (hj : j ∈ s0x_S24 t) : ⟪F.N t, x i - x j⟫ = 0 := by
  rw [F.inner_sub, F.zero t i hi, F.zero t j hj]; ring

/-! ### L16 -/

def k0c1L_L16 : Fin 3 → Lev := ![.pair 1 6, .pair 4 1, .pair 1 6]
def k0c1L_c012534 : ZMod 6 → Fin 7 := ![0, 1, 2, 5, 3, 4]

def k0c1L_ff16 : List FacFact :=
  [(0, 0, .pos), (1, 0, .zero), (2, 0, .pos), (3, 0, .zero), (4, 0, .neg), (5, 0, .zero), (6, 0, .neg),
   (7, 0, .neg), (8, 0, .neg), (1, 1, .neg), (3, 1, .pos), (5, 1, .neg)]

theorem k0c1L_ok16 : viewOK k0c1L_L16 k0c1L_c012534 {0, 2, 3} {1, 4, 5, 6, 7, 8} k0c1L_ff16
    [[(1, 0, 0, .neg)], [(2, 1, 0, .neg)], [(5, 2, 0, .neg)], [(3, 5, 0, .neg)], [(4, 3, 0, .neg)],
      [(0, 4, 0, .pos)]] [] [] = true := by decide

/-- L16: levels `x1 - x6`, `x4 - x1` (the third level repeats the first), cycle 0 1 2 5 3 4, word `-----+`.
Facets 0, 4, 7, 8 (level 0) and 1, 3, 5 (level 1) come from convexity / incidence; the facet 2, 3, 6
signs at level 0 are hypotheses. -/
theorem lexAny_of_L16 (F : S0xFac 9 s0x_S24 x) (h2 : 0 < ⟪F.N 2, x 1 - x 6⟫)
    (h3 : ⟪F.N 3, x 1 - x 6⟫ = 0) (h6 : ⟪F.N 6, x 1 - x 6⟫ < 0)
    (r10 : ⟪x 1 - x 0, x 1 - x 6⟫ < 0) (r21 : ⟪x 2 - x 1, x 1 - x 6⟫ < 0)
    (r52 : ⟪x 5 - x 2, x 1 - x 6⟫ < 0) (r35 : ⟪x 3 - x 5, x 1 - x 6⟫ < 0)
    (r43 : ⟪x 4 - x 3, x 1 - x 6⟫ < 0) (r04 : 0 < ⟪x 0 - x 4, x 1 - x 6⟫) : Gen.LexAny F :=
  lexAny_of_view F k0c1L_L16 ![0, 0, 0] k0c1L_c012534 {0, 2, 3} {1, 4, 5, 6, 7, 8} k0c1L_ff16
    ⟨k0c1L_fpos F 0 1 6 (by decide) (by decide), k0c1L_fzero F 1 1 6 (by decide) (by decide), h2, h3,
      k0c1L_fneg F 4 1 6 (by decide) (by decide), k0c1L_fzero F 5 1 6 (by decide) (by decide), h6,
      k0c1L_fneg F 7 1 6 (by decide) (by decide), k0c1L_fneg F 8 1 6 (by decide) (by decide),
      k0c1L_fneg F 1 4 1 (by decide) (by decide), k0c1L_fpos F 3 4 1 (by decide) (by decide),
      k0c1L_fneg F 5 4 1 (by decide) (by decide)⟩
    [[(1, 0, 0, .neg)], [(2, 1, 0, .neg)], [(5, 2, 0, .neg)], [(3, 5, 0, .neg)], [(4, 3, 0, .neg)],
      [(0, 4, 0, .pos)]]
    ⟨k0e36_negl _ _ _ r10, k0e36_negl _ _ _ r21, k0e36_negl _ _ _ r52, k0e36_negl _ _ _ r35,
      k0e36_negl _ _ _ r43, k0r4z_pos _ _ _ r04⟩ [] trivial [] trivial k0c1L_ok16

/-! ### L63 -/

def k0c1L_L63 : Fin 3 → Lev := ![.pair 6 3, .pair 2 3, .pair 0 2]
def k0c1L_c0264 : ZMod 4 → Fin 7 := ![0, 2, 6, 4]

def k0c1L_ff63 : List FacFact :=
  [(0, 0, .pos), (1, 0, .pos), (2, 0, .neg), (3, 0, .neg), (4, 0, .pos), (5, 0, .pos), (6, 0, .neg),
   (7, 0, .zero), (8, 0, .zero), (7, 1, .zero), (8, 1, .neg), (7, 2, .neg)]

theorem k0c1L_ok63 : viewOK k0c1L_L63 k0c1L_c0264 {0, 1, 4, 5} {2, 3, 6, 7, 8} k0c1L_ff63
    [[(2, 0, 0, .pos)], [(6, 2, 0, .pos)], [(4, 6, 0, .neg)], [(0, 4, 0, .zero)], [(0, 4, 1, .pos)]]
    [] [] = true := by decide

/-- L63: levels `x6 - x3`, `x2 - x3`, `x0 - x2`, cycle 0 2 6 4. Facet 0 (+) and facet 2 (-) at level 0 are
hypotheses; the other facet signs are incidence / convexity. -/
theorem lexAny_of_L63 (F : S0xFac 9 s0x_S24 x) (h0 : 0 < ⟪F.N 0, x 6 - x 3⟫)
    (h2 : ⟪F.N 2, x 6 - x 3⟫ < 0)
    (r02 : 0 < ⟪x 2 - x 0, x 6 - x 3⟫) (r26 : 0 < ⟪x 6 - x 2, x 6 - x 3⟫)
    (r64 : ⟪x 4 - x 6, x 6 - x 3⟫ < 0) (r04 : ⟪x 0 - x 4, x 6 - x 3⟫ = 0)
    (r04' : 0 < ⟪x 0 - x 4, x 2 - x 3⟫) : Gen.LexAny F :=
  lexAny_of_view F k0c1L_L63 ![0, 0, 0] k0c1L_c0264 {0, 1, 4, 5} {2, 3, 6, 7, 8} k0c1L_ff63
    ⟨h0, k0c1L_fpos F 1 6 3 (by decide) (by decide), h2, k0c1L_fneg F 3 6 3 (by decide) (by decide),
      k0c1L_fpos F 4 6 3 (by decide) (by decide), k0c1L_fpos F 5 6 3 (by decide) (by decide),
      k0c1L_fneg F 6 6 3 (by decide) (by decide), k0c1L_fzero F 7 6 3 (by decide) (by decide),
      k0c1L_fzero F 8 6 3 (by decide) (by decide), k0c1L_fzero F 7 2 3 (by decide) (by decide),
      k0c1L_fneg F 8 2 3 (by decide) (by decide), k0c1L_fneg F 7 0 2 (by decide) (by decide)⟩
    [[(2, 0, 0, .pos)], [(6, 2, 0, .pos)], [(4, 6, 0, .neg)], [(0, 4, 0, .zero)], [(0, 4, 1, .pos)]]
    ⟨k0r4z_pos _ _ _ r02, k0r4z_pos _ _ _ r26, k0e36_negl _ _ _ r64, k0r4z_zero _ _ _ r04,
      k0r4z_pos _ _ _ r04'⟩ [] trivial [] trivial k0c1L_ok63

/-! ### Facet closed forms -/

/-- facet 2 (zero on x0, x2, x5), c1 = 1. -/
theorem k0c1L_f2 {φ y3 y6 f1 a1 b1 p q : ℝ}
    (L5 : 0 - φ = p * (0 - φ) + q * (y3 - φ) + 0 * (y6 - φ))
    (L1 : f1 - φ = a1 * (0 - φ) + b1 * (y3 - φ) + 1 * (y6 - φ)) :
    q * (f1 - y6) = -φ * (a1 * q - b1 * p + b1) := by
  have hy3 : q * y3 = φ * (p + q - 1) := by linear_combination (-1) * L5
  linear_combination q * L1 + b1 * hy3

/-- facet 6 (zero on x2, x3, x5), c1 = 1. -/
theorem k0c1L_f6 {φ y0 y6 f1 a1 b1 p q : ℝ}
    (L5 : 0 - φ = p * (y0 - φ) + q * (0 - φ) + 0 * (y6 - φ))
    (L1 : f1 - φ = a1 * (y0 - φ) + b1 * (0 - φ) + 1 * (y6 - φ)) :
    p * (f1 - y6) = φ * ((q - 1) * a1 - b1 * p) := by
  have hy0 : p * y0 = φ * (p + q - 1) := by linear_combination (-1) * L5
  linear_combination p * L1 + a1 * hy0

theorem k0c1L_neg_of_mul {D u P d : ℝ} (hD : 0 < D) (hu : u < 0) (h : D * d = (-u) * P) (hP : 0 < P) :
    0 < d := k0t1b_pos hD hu h hP

/-! ### L16 core -/

set_option maxHeartbeats 4000000 in
theorem k0c1L_core16 (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) {a1 b1 p q mu : ℝ}
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (h2 : x 2 - x 4 = mu • (x 5 - x 4) + (x 6 - x 4))
    (hP : vmA x * p * (1 - a1) - vmB x * b1 * q = 0)
    (hF : 0 < (q - 1) * a1 - b1 * p) (hz : 0 < a1 * (a1 * q - b1 * p) + b1 * p - mu * p * q)
    (hmu : 1 < mu) (hq : 1 - a1 < q) : Gen.LexAny F := by
  obtain ⟨hAp, hBp, hCp⟩ := vm_ABC_pos F
  obtain ⟨ha1, hb1, hc1, hp, hq0, hmu0, hpq1, hK8, hKB, hH, -, -, -, -, -⟩ := k0g1f_facts F hx1 hx5 h2
  have hx2' : x 2 - x 4 = (mu * p) • (x 0 - x 4) + (mu * q) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4) := by
    rw [h2, hx5]; module
  have hx5' : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    rw [hx5]; simp
  have ha1' : a1 < 1 := by
    by_contra h; push Not at h
    simp only [vmA, vmB] at hP hAp hBp
    nlinarith [mul_nonneg (mul_pos hAp hp).le (sub_nonneg.2 h), mul_pos (mul_pos hBp hb1) hq0]
  -- facet 2
  have g2 : 0 < ⟪F.N 2, x 1 - x 6⟫ := by
    have L5 := k0fc_f_lin F 2 5 p q 0 hx5'
    have L1 := k0fc_f_lin F 2 1 a1 b1 1 hx1
    rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide)] at L5
    rw [F.zero 2 0 (by decide)] at L1
    have := k0c1L_f2 L5 L1
    have u := F.neg 2 4 (by decide)
    rw [F.inner_sub]
    by_contra hh; push Not at hh
    nlinarith [mul_nonneg hq0.le (neg_nonneg.2 hh), mul_pos (neg_pos.2 u) (show 0 < a1 * q - b1 * p + b1 by linarith)]
  have g3 : ⟪F.N 3, x 1 - x 6⟫ = 0 := by
    have L1 := k0fc_f_lin F 3 1 a1 b1 1 hx1
    rw [F.zero 3 0 (by decide), F.zero 3 3 (by decide), F.zero 3 4 (by decide)] at L1
    rw [F.inner_sub]; linarith
  have g6 : ⟪F.N 6, x 1 - x 6⟫ < 0 := by
    have L5 := k0fc_f_lin F 6 5 p q 0 hx5'
    have L1 := k0fc_f_lin F 6 1 a1 b1 1 hx1
    rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at L5
    rw [F.zero 6 3 (by decide)] at L1
    have := k0c1L_f6 L5 L1
    have u := F.neg 6 4 (by decide)
    rw [F.inner_sub]
    by_contra hh; push Not at hh
    nlinarith [mul_nonneg hp.le hh, mul_pos (neg_pos.2 u) hF]
  -- rim
  have ip := k0wl_ip h3 a1 b1 1 (mu * p) (mu * q) 1 p q hx1 hx2' hx5
  simp only [vmA, vmB, vmC] at hP hAp hBp hCp
  generalize ⟪x 0 - x 4, x 0 - x 4⟫ = A at hAp hP ip
  generalize ⟪x 3 - x 4, x 3 - x 4⟫ = B at hBp hP ip
  generalize ⟪x 6 - x 4, x 6 - x 4⟫ = C at hCp ip
  have v10 : ⟪x 1 - x 0, x 1 - x 6⟫ = A * ((a1 - 1) * a1) + B * (b1 * b1) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v21 : ⟪x 2 - x 1, x 1 - x 6⟫ = A * ((mu * p - a1) * a1) + B * ((mu * q - b1) * b1) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v52 : ⟪x 5 - x 2, x 1 - x 6⟫ = (1 - mu) * (A * p * a1 + B * q * b1) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v35 : ⟪x 3 - x 5, x 1 - x 6⟫ = A * ((0 - p) * a1) + B * ((1 - q) * b1) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v43 : ⟪x 4 - x 3, x 1 - x 6⟫ = B * (-1 * b1) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v04 : ⟪x 0 - x 4, x 1 - x 6⟫ = A * a1 := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have r10 : ⟪x 1 - x 0, x 1 - x 6⟫ < 0 := by
    have e : p * ⟪x 1 - x 0, x 1 - x 6⟫ = -(B * b1 * (a1 * q - b1 * p)) := by
      rw [v10]; linear_combination (-a1) * hP
    by_contra hh; push Not at hh
    nlinarith [mul_nonneg hp.le hh, mul_pos (mul_pos hBp hb1) hKB]
  have r21 : ⟪x 2 - x 1, x 1 - x 6⟫ < 0 := by
    have e : (p * (1 - a1)) * ⟪x 2 - x 1, x 1 - x 6⟫ =
        -(B * b1 * (a1 * (a1 * q - b1 * p) + b1 * p - mu * p * q)) := by
      rw [v21]; linear_combination (a1 * (mu * p - a1)) * hP
    by_contra hh; push Not at hh
    nlinarith [mul_nonneg (mul_pos hp (sub_pos.2 ha1')).le hh, mul_pos (mul_pos hBp hb1) hz]
  have r52 : ⟪x 5 - x 2, x 1 - x 6⟫ < 0 := by
    rw [v52]
    exact mul_neg_of_neg_of_pos (by linarith) (by positivity)
  have r35 : ⟪x 3 - x 5, x 1 - x 6⟫ < 0 := by
    have e : (1 - a1) * ⟪x 3 - x 5, x 1 - x 6⟫ = B * b1 * (1 - a1 - q) := by
      rw [v35]; linear_combination (-a1) * hP
    by_contra hh; push Not at hh
    nlinarith [mul_nonneg (sub_pos.2 ha1').le hh, mul_pos (mul_pos hBp hb1) (show 0 < q - (1 - a1) by linarith)]
  have r43 : ⟪x 4 - x 3, x 1 - x 6⟫ < 0 := by
    rw [v43]; nlinarith [mul_pos hBp hb1]
  have r04 : 0 < ⟪x 0 - x 4, x 1 - x 6⟫ := by
    rw [v04]; positivity
  exact lexAny_of_L16 F g2 g3 g6 r10 r21 r52 r35 r43 r04

/-! ### L63 core -/

set_option maxHeartbeats 4000000 in
theorem k0c1L_core63 (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) {a1 b1 c1 p q mu : ℝ}
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (h2 : x 2 - x 4 = mu • (x 5 - x 4) + (x 6 - x 4))
    (hF0 : (a1 - 1) * (1 + mu * q) + (1 - mu * p) * (b1 + c1) < 0)
    (hC : vmB x * (mu * q) < vmC x) (hb : p + q - 1 < mu * q) : Gen.LexAny F := by
  obtain ⟨hAp, hBp, hCp⟩ := vm_ABC_pos F
  obtain ⟨ha1, hb1, hc1, hp, hq0, hmu0, hpq1, hK8, hKB, hH, -, -, -, -, -⟩ := k0g1f_facts F hx1 hx5 h2
  have hx2' : x 2 - x 4 = (mu * p) • (x 0 - x 4) + (mu * q) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4) := by
    rw [h2, hx5]; module
  have hx5' : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    rw [hx5]; simp
  have hD0 : 0 < mu * q * c1 - b1 := by
    have := (k0ws_fac F a1 b1 c1 (mu * p) (mu * q) 1 p q hx1 hx2' hx5).1
    linarith only [this]
  have u0 := F.neg 0 4 (by decide)
  have u2 := F.neg 2 4 (by decide)
  have e00 := k0t1b_fv F 0 0 1 0 0 k0t1b_hv0 (by decide)
  have e01 := k0t1b_fv F 0 1 a1 b1 c1 hx1 (by decide)
  have e02 := k0t1b_fv F 0 2 (mu * p) (mu * q) 1 hx2' (by decide)
  have d0a := k0t1b_p0a (a1 := a1) (b1 := b1) (c1 := c1) (mu := mu) (p := p) (q := q) e00 e01 e02
  have e20 := k0t1b_fv F 2 0 1 0 0 k0t1b_hv0 (by decide)
  have e22 := k0t1b_fv F 2 2 (mu * p) (mu * q) 1 hx2' (by decide)
  have e25 := k0t1b_fv F 2 5 p q 0 hx5' (by decide)
  have d2 := k0t1b_p2 (mu := mu) (p := p) (q := q) e20 e22 e25
  have g0 : 0 < ⟪F.N 0, x 6 - x 3⟫ := by
    have := k0t1b_neg hD0 u0 d0a hF0
    rw [F.inner_sub]; linarith only [this]
  have g2 : ⟪F.N 2, x 6 - x 3⟫ < 0 := by
    have := k0t1b_pos hq0 u2 d2 (by linarith only [hb])
    rw [F.inner_sub]; linarith only [this]
  have ip := k0wl_ip h3 a1 b1 c1 (mu * p) (mu * q) 1 p q hx1 hx2' hx5
  simp only [vmA, vmB, vmC] at hAp hBp hCp hC
  generalize ⟪x 0 - x 4, x 0 - x 4⟫ = A at hAp ip
  generalize ⟪x 3 - x 4, x 3 - x 4⟫ = B at hBp hC ip
  generalize ⟪x 6 - x 4, x 6 - x 4⟫ = C at hCp hC ip
  have v02 : ⟪x 2 - x 0, x 6 - x 3⟫ = C - B * (mu * q) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v26 : ⟪x 6 - x 2, x 6 - x 3⟫ = B * (mu * q) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v64 : ⟪x 4 - x 6, x 6 - x 3⟫ = -C := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]
  have v04 : ⟪x 0 - x 4, x 6 - x 3⟫ = 0 := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]
  have v04' : ⟪x 0 - x 4, x 2 - x 3⟫ = A * (mu * p) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  exact lexAny_of_L63 F g0 g2 (by rw [v02]; linarith only [hC]) (by rw [v26]; exact mul_pos hBp (mul_pos hmu0 hq0))
    (by rw [v64]; linarith only [hCp]) v04 (by rw [v04']; exact mul_pos hAp (mul_pos hmu0 hp))

/-! ### Frame wrappers -/

/-- T2 (c1 = 1, P01 = 0), side F0g >= 0 (letter L16), in the frame of `k0G1_T1`.  The sign conditions
`F35 > 0`, `zc > 0`, `1 - a1 < q` and `p < a2` (mu > 1) are hypotheses. -/
theorem k0g1_T2_L16 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hg : vmGa x = 1)
    (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hP : vmA x * p * (1 - a1) - vmB x * b1 * q = 0) (hc1 : c1 = 1)
    (hF : 0 < (q - 1) * (a1 + c1 - 1) - b1 * p)
    (hz : 0 < a1 * (a1 * q - b1 * p) + b1 * p - a2 * q) (hmu : p < a2) (hq : 1 - a1 < q) :
    Gen.LexAny F := by
  have h3 := k0Orth3_of_frame hc hRA hdec
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq'⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨mu, ha2, hb2⟩ := k0vb_mu_of_kJ F h3 a2 b2 g p q hx2 hx5 pp hkJ
  obtain ⟨hGa, hBe⟩ := k0vb_vm F h3 a2 b2 g hx2
  have hg1 : g = 1 := by rw [← hGa]; exact hg
  have h2 : x 2 - x 4 = mu • (x 5 - x 4) + (x 6 - x 4) := by
    rw [hx2, hx5, ha2, hb2, hg1]; module
  subst hc1
  rw [ha2] at hmu hz
  have hmu1 : 1 < mu := by nlinarith
  exact k0c1L_core16 F h3 hx1 hx5 h2 hP (by linarith only [hF]) (by linarith only [hz]) hmu1 hq

/-- T2 (c1 = 1), side F0g < 0 (letter L63), in the frame of `k0G1_T1`.  `c1 = 1` is not needed. -/
theorem k0g1_T2_L63 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hg : vmGa x = 1)
    (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hF0 : (a1 - 1) * (1 + b2) + (1 - a2) * (b1 + c1) < 0) (hC : vmB x * b2 < vmC x)
    (hb : p + q - 1 < b2) : Gen.LexAny F := by
  have h3 := k0Orth3_of_frame hc hRA hdec
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq'⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨mu, ha2, hb2⟩ := k0vb_mu_of_kJ F h3 a2 b2 g p q hx2 hx5 pp hkJ
  obtain ⟨hGa, hBe⟩ := k0vb_vm F h3 a2 b2 g hx2
  have hg1 : g = 1 := by rw [← hGa]; exact hg
  have h2 : x 2 - x 4 = mu • (x 5 - x 4) + (x 6 - x 4) := by
    rw [hx2, hx5, ha2, hb2, hg1]; module
  rw [ha2, hb2] at hF0
  rw [hb2] at hC hb
  exact k0c1L_core63 F h3 hx1 hx5 h2 hF0 hC hb

end Minimality.T24.K0fc
