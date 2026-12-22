module
public import Minimality.SeamRouteFrame
public import Minimality.Type24A1Tie
public import Minimality.MidG0SeamS
public import Minimality.SeamInstances
public import Minimality.TailRowsE
public import Minimality.TailFlipFacet
public import Minimality.TailLam2Neg
public import Minimality.SeamRoute6


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.Seam341

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame
  Minimality.T24.M4 Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute
  Minimality.SeamRoute2 Minimality.T24.ResidueRows Minimality.TailFlipFacet Minimality.SeamRoute3
  Minimality.SeamRoute4 Minimality.Seam311 Minimality.Seam316 Minimality.T24.A1
  Minimality.Seam321 Minimality.Seam333 Minimality.Seam336 Minimality.SeamRoute5 Minimality.SeamRoute6

/-! ### 1. The exact identity for `m60` -/

/-- `alpha beta m60 = a1 K_e n` for every target of the `p2T` family. -/
theorem m60_id (D : P1Data) (hs : D.s - 1 ≠ 0) (hβ : D.β ≠ 0) (hα : D.α ≠ 0) (a b c : ℝ) :
    D.α * D.β * stm60 D (p2T D a b c) = sa1 D * sKe D * stn D (p2T D a b c) := by
  simp only [stm60, stmB, stm43, stm0, stm1, stc0, stc1, sa1, sKe]
  generalize stn D (p2T D a b c) = n
  simp only [p2T]
  field_simp
  ring

/-- Row identity for `Dn`. -/
theorem dn_row (D : P1Data) (hs : D.s - 1 ≠ 0) (hβ : D.β ≠ 0) (hα : D.α ≠ 0)
    (hd : D.d0 - D.dl ≠ 0) (H11 H22 H33 H12 H23 : ℝ) :
    stDn D * H23 =
      stc1 D * ((D.s - 1) * D.β ^ 2 * H11 - 2 * (D.s - 1) * D.α * D.β * H12
        + (D.s - 1) * D.α ^ 2 * H22 - (D.t - D.s + 1) * D.α * H23 - D.t * H33)
      + sth1 D * (D.c3 * H23 + (D.d0 - D.dl) * H33)
      + stm1 D * ((D.s - 1) * D.β * H12 - (D.s - 1) * D.α * H22 + D.t * H23)
      + (-(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
          + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23))
      + (sa1 D * sKe D / (D.α * D.β)) * H12 := by
  simp only [stDn, stc1, sth1, stm1, skB, sa1, sKe]
  field_simp
  ring

structure Pk (D : P1Data) : Prop where
  hs : 1 < D.s
  hβ : 0 < D.β
  hα : 0 < D.α
  ht : 1 < D.t
  he : 0 < D.e
  hq1 : 0 < D.q1
  hdl : 0 < D.dl
  hdd : 0 < D.d0 - D.dl
  hc6 : 0 < D.c6
  hc6' : D.c6 = D.dl * (1 - D.s * D.β)
  hKe : 0 < sKe D
  hL0 : 0 ≤ D.L0
  hL2 : D.L2 ≤ 0

theorem Pk.s1 {D : P1Data} (k : Pk D) : 0 < D.s - 1 := sub_pos.2 k.hs

theorem stc1_pos {D : P1Data} (k : Pk D) : 0 < stc1 D := by
  have := k.s1; have := k.hβ; have := k.he
  unfold stc1; positivity

theorem sth1_pos {D : P1Data} (k : Pk D) : 0 < sth1 D := by
  have := stc1_pos k
  have := k.hdd; have := k.ht; have := k.hq1
  unfold sth1; positivity

theorem stm1_nonneg {D : P1Data} (k : Pk D) : 0 ≤ stm1 D := by
  have h1 := k.s1; have := k.hα; have := stc1_pos k
  have hLL : D.L0 * D.L2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos k.hL0 k.hL2
  unfold stm1
  apply div_nonneg _ (by positivity)
  nlinarith [mul_pos (mul_pos h1 (pow_pos k.hα 2)) (stc1_pos k)]

theorem sa1_pos {D : P1Data} (k : Pk D) : 0 < sa1 D := by
  unfold sa1
  nlinarith [mul_pos k.hα k.he, mul_nonneg k.hβ.le k.hL0]

/-- `Dn > 0` from the nonnegative rows (`h5 = 0`; this is the case-B emptiness of `Dn <= 0`). -/
theorem dn_pos (D : P1Data) (k : Pk D) (H11 H22 H33 H12 H23 : ℝ)
    (r60 : 0 < H12) (rha : 0 ≤ D.c3 * H23 + (D.d0 - D.dl) * H33)
    (r43 : 0 ≤ (D.s - 1) * D.β * H12 - (D.s - 1) * D.α * H22 + D.t * H23)
    (rOB : 0 ≤ -(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
          + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23))
    (rB : 0 ≤ (D.s - 1) * D.β ^ 2 * H11 - 2 * (D.s - 1) * D.α * D.β * H12
      + (D.s - 1) * D.α ^ 2 * H22 - (D.t - D.s + 1) * D.α * H23 - D.t * H33)
    (r56 : 0 ≤ H23) : 0 < stDn D := by
  by_contra h
  push Not at h
  have key := dn_row D k.s1.ne' k.hβ.ne' k.hα.ne' k.hdd.ne' H11 H22 H33 H12 H23
  have c1 := stc1_pos k
  have h1 := sth1_pos k
  have m1 := stm1_nonneg k
  have hcoef : 0 < sa1 D * sKe D / (D.α * D.β) :=
    div_pos (mul_pos (sa1_pos k) k.hKe) (mul_pos k.hα k.hβ)
  have e1 := mul_nonneg c1.le rB
  have e2 := mul_nonneg h1.le rha
  have e3 := mul_nonneg m1 r43
  have e4 := mul_pos hcoef r60
  have e5 : stDn D * H23 ≤ 0 := by nlinarith [mul_nonneg (neg_nonneg.2 h) r56]
  linarith

/-! ### 2. Sign facts for the multipliers -/

theorem stm0_eq (D : P1Data) (hs : D.s - 1 ≠ 0) (hβ : D.β ≠ 0) (hα : D.α ≠ 0) (a b c : ℝ) :
    stm0 D (p2T D a b c) = D.s * (D.α * a + D.β * b) / ((D.s - 1) * D.β) := by
  simp only [stm0, stc0, p2T]
  field_simp
  ring

theorem stm60_eq (D : P1Data) (hs : D.s - 1 ≠ 0) (hβ : D.β ≠ 0) (hα : D.α ≠ 0) (a b c : ℝ) :
    stm60 D (p2T D a b c) = sa1 D * sKe D * stn D (p2T D a b c) / (D.α * D.β) := by
  rw [eq_div_iff (mul_ne_zero hα hβ), mul_comm _ (D.α * D.β)]
  exact m60_id D hs hβ hα a b c

theorem sth0_nonneg {D : P1Data} (k : Pk D) (T : TS) (h33 : 0 ≤ T.T33) (h11 : 0 ≤ T.T11) :
    0 ≤ sth0 D T := by
  have := k.s1; have := k.hβ; have := k.ht
  unfold sth0 stc0
  apply div_nonneg _ k.hdd.le
  have : 0 ≤ T.T11 / ((D.s - 1) * D.β ^ 2) := by positivity
  nlinarith [mul_nonneg (by linarith [k.ht] : (0:ℝ) ≤ D.t) this]

/-- All `StarLits` fields except the `Nn` sign, from the frame facts, the sign of `Nn`, and (for the
two facts with `W3 < 0`) the guard `h0 >= 0`. -/
theorem starLits_aux (D : P1Data) (k : Pk D) (a b c : ℝ) (hDn : 0 < stDn D)
    (hN : 0 < stNn D (p2T D a b c)) (ha : 0 < a) (hab : 0 < D.α * a + D.β * b)
    (hma : 0 ≤ sth0 D (p2T D a b c)) : StarLits D (p2T D a b c) := by
  have h1 := k.s1
  have hn : 0 < stn D (p2T D a b c) := div_pos hN hDn
  have hc0 : 0 < stc0 D (p2T D a b c) := by
    unfold stc0; simp only [p2T]
    have := k.hβ; have := k.hs
    positivity
  refine ⟨k.hdl, k.hdd.ne', hDn, hN.le, ?_, ?_, ?_, ?_⟩
  · unfold stmB; nlinarith [mul_pos (stc1_pos k) hn]
  · unfold stma; nlinarith [mul_pos (sth1_pos k) hn]
  · unfold stm43
    have : 0 < stm0 D (p2T D a b c) := by
      rw [stm0_eq D h1.ne' k.hβ.ne' k.hα.ne']
      have := k.hβ; have := k.hs
      apply div_pos (mul_pos (by linarith) hab) (by positivity)
    nlinarith [mul_nonneg (stm1_nonneg k) hn.le]
  · rw [stm60_eq D h1.ne' k.hβ.ne' k.hα.ne']
    have := k.hα; have := k.hβ
    exact div_pos (mul_pos (mul_pos (sa1_pos k) k.hKe) hn) (by positivity)

theorem pk_f23 (D : P1Data) (k : Pk D) (hDn : 0 < stDn D) (hN : 0 < stNn D (p2T D D.dl 0 0)) :
    StarLits D (p2T D D.dl 0 0) := by
  refine starLits_aux D k _ _ _ hDn hN k.hdl (by have := mul_pos k.hα k.hdl; simpa using this) ?_
  apply sth0_nonneg k
  · simp [p2T]
  · simp only [p2T]; have := k.hdl; have := k.hs; have := k.hβ; positivity

theorem pk_f24 (D : P1Data) (k : Pk D) (hDn : 0 < stDn D)
    (hN : 0 < stNn D (p2T D (D.dl * (1 + (1 - D.s) * D.β)) ((D.dl * ((D.s - 1) * D.α)))
      (D.dl * (-D.t))))
    (hg : 0 ≤ sth0 D (p2T D (D.dl * (1 + (1 - D.s) * D.β)) ((D.dl * ((D.s - 1) * D.α)))
      (D.dl * (-D.t)))) :
    StarLits D (p2T D (D.dl * (1 + (1 - D.s) * D.β)) ((D.dl * ((D.s - 1) * D.α)))
      (D.dl * (-D.t))) := by
  have h6 := k.hc6; have h6' := k.hc6'
  refine starLits_aux D k _ _ _ hDn hN ?_ ?_ hg
  · have : D.dl * (1 + (1 - D.s) * D.β) = D.c6 + D.dl * D.β := by rw [h6']; ring
    rw [this]; have := k.hdl; have := k.hβ; positivity
  · have : D.α * (D.dl * (1 + (1 - D.s) * D.β)) + D.β * (D.dl * ((D.s - 1) * D.α))
        = D.dl * D.α := by ring
    rw [this]; exact mul_pos k.hdl k.hα

theorem pk_f16 (D : P1Data) (k : Pk D) (hDn : 0 < stDn D) (hN : 0 < stNn D (p2T D D.e D.L2 (-D.q1)))
    (hg : 0 ≤ sth0 D (p2T D D.e D.L2 (-D.q1))) : StarLits D (p2T D D.e D.L2 (-D.q1)) :=
  starLits_aux D k _ _ _ hDn hN k.he (by have := k.hKe; unfold sKe at this; linarith) hg

theorem pk_f63 (D : P1Data) (k : Pk D) (hDn : 0 < stDn D)
    (hN : 0 < stNn D (p2T D (D.dl * (D.s * D.β)) (D.dl * (1 - D.s * D.α)) (D.dl * D.t))) :
    StarLits D (p2T D (D.dl * (D.s * D.β)) (D.dl * (1 - D.s * D.α)) (D.dl * D.t)) := by
  have := k.hdl; have := k.hs; have := k.hβ; have := k.ht
  refine starLits_aux D k _ _ _ hDn hN (by positivity) ?_ ?_
  · have : D.α * (D.dl * (D.s * D.β)) + D.β * (D.dl * (1 - D.s * D.α)) = D.dl * D.β := by ring
    rw [this]; positivity
  · apply sth0_nonneg k
    · simp only [p2T]; nlinarith [mul_pos k.hdl (by linarith : (0:ℝ) < D.t), mul_pos (mul_pos k.hdl (by linarith : (0:ℝ) < D.t)) (sub_pos.2 k.ht)]
    · simp only [p2T]; positivity

theorem pk_f64 (D : P1Data) (k : Pk D) (hDn : 0 < stDn D)
    (hN : 0 < stNn D (p2T D (D.dl * D.β) (D.dl * (1 - D.α)) 0)) :
    StarLits D (p2T D (D.dl * D.β) (D.dl * (1 - D.α)) 0) := by
  have := k.hdl; have := k.hβ; have := k.hα
  refine starLits_aux D k _ _ _ hDn hN (by positivity) ?_ ?_
  · have : D.α * (D.dl * D.β) + D.β * (D.dl * (1 - D.α)) = D.dl * D.β := by ring
    rw [this]; positivity
  · apply sth0_nonneg k
    · simp [p2T]
    · simp only [p2T]; have := k.hs; positivity


/-! ### 3. Frame layer -/

theorem coords3_eq {E0 E1 E2 : ℝ³} (hΔ : 0 < Minimality.Split.det3 E0 E1 E2)
    {u0 u1 u2 w0 w1 w2 : ℝ}
    (h : u0 • E0 + u1 • E1 + u2 • E2 = w0 • E0 + w1 • E1 + w2 • E2) :
    u0 = w0 ∧ u1 = w1 ∧ u2 = w2 := by
  have h0 := congrArg (fun v : ℝ³ => v 0) h
  have h1 := congrArg (fun v : ℝ³ => v 1) h
  have h2 := congrArg (fun v : ℝ³ => v 2) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1 h2
  unfold Minimality.Split.det3 at hΔ
  have hne : (E0 1 * E1 2 - E0 2 * E1 1) * E2 0 + (E0 2 * E1 0 - E0 0 * E1 2) * E2 1
      + (E0 0 * E1 1 - E0 1 * E1 0) * E2 2 ≠ 0 := hΔ.ne'
  refine ⟨?_, ?_, ?_⟩
  · refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right hne)
    linear_combination (E1 1 * E2 2 - E1 2 * E2 1) * h0 + (E1 2 * E2 0 - E1 0 * E2 2) * h1
      + (E1 0 * E2 1 - E1 1 * E2 0) * h2
  · refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right hne)
    linear_combination (E2 1 * E0 2 - E2 2 * E0 1) * h0 + (E2 2 * E0 0 - E2 0 * E0 2) * h1
      + (E2 0 * E0 1 - E2 1 * E0 0) * h2
  · refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right hne)
    linear_combination (E0 1 * E1 2 - E0 2 * E1 1) * h0 + (E0 2 * E1 0 - E0 0 * E1 2) * h1
      + (E0 0 * E1 1 - E0 1 * E1 0) * h2

theorem c6_id {p q r d e f s β α t : ℝ} (hR1 : p - 1 = s * (β * p - α) + t * (d - 1))
    (hR2 : q = s * (β * (q - 1)) + t * e) (hR3 : r = s * (α + β * r) + t * f) :
    d + e + f - 1 = (e * (p + r) - (q - 1) * (d + f - 1)) * (1 - s * β) := by
  first
  | linear_combination e * hR1 - (d + f - 1) * hR2 + e * hR3
  | linear_combination (-e) * hR1 + (d + f - 1) * hR2 - e * hR3

theorem ke_id {a b d e p q α β : ℝ} (hR4 : a - 1 = β * p - α) (hR5 : b = β * (q - 1)) :
    α * e + β * ((q - 1) * (d - 1) - e * p) = b * (d - 1) + e * (1 - a) := by
  linear_combination (-(d - 1)) * hR5 + e * hR4

theorem l0_id {a b c d e f q r s t : ℝ} (hc2 : q = s * b + t * e) (hc3 : r = s * c + t * f) :
    r * e - f * (q - 1) = s * ((a + c - 1) * e - b * (d + f - 1) + (b * (d - 1) + e * (1 - a))) + f := by
  subst hc2 hc3; ring

/-- Frame facts `Pk` and `Dn > 0` at one decomposition `x4 - x0 = alpha (x6 - x0) + beta (x3 - x2)`,
from the seam hypotheses, `1 < t`, `dl < d0` and `L2 <= 0`. -/
theorem pk_x {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ}
    (hs1 : 1 < s) (ht : 0 < t) (ht1 : 1 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb : 1 < b3 x)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hD : 0 < Delta x)
    (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t) {α β : ℝ}
    (hq : x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2))
    (hdd : (D53 x s t β α).dl < (D53 x s t β α).d0) (hL2 : (D53 x s t β α).L2 ≤ 0) :
    Pk (D53 x s t β α) ∧ 0 < stDn (D53 x s t β α) := by
  have hs : 0 < s := by linarith
  have H := facts_of_fac F hs ht hx3
  have D := fd_of F hx3
  obtain ⟨c1, c2, c3⟩ := Minimality.SeamRoute3.coords3 F hs ht hx3
  obtain ⟨hA6, -⟩ := Minimality.SeamRoute3.facts_poly H
  have hE := frameE_det_ne F
  have dd := frame_decomp209 hE
  have S := seam_facts F hO hx3 h5 hq
  have hdet : 0 < Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
    have h : Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = Delta x := by
      simp [Delta, det3, Minimality.Split.det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring
    rw [h]; exact hD
  have l1 : (frameY x 1 0 2 6 4 0 - 1) • (x 0 - x 1) + frameY x 1 0 2 6 4 1 • (x 2 - x 1)
      + frameY x 1 0 2 6 4 2 • (x 6 - x 1) = x 4 - x 0 := by
    rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, dd 4]; module
  have l2 : x 4 - x 0 = (β * frameY x 1 0 2 6 3 0 - α) • (x 0 - x 1)
      + (β * (frameY x 1 0 2 6 3 1 - 1)) • (x 2 - x 1)
      + (α + β * frameY x 1 0 2 6 3 2) • (x 6 - x 1) := by
    rw [hq, show x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) by abel, S.hv1]; module
  obtain ⟨R4, R5, R6⟩ := coords3_eq hdet (l1.trans l2)
  have hb' : 1 < frameY x 1 0 2 6 3 1 := hb
  have hβ : 0 < β := by
    have h1 := D.hb
    rw [R5] at h1
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.2 hc) (sub_pos.2 hb').le]
  have hα : 0 < α := seam_alpha_pos F hβ hq h60 h40'
  have hR1 : frameY x 1 0 2 6 3 0 - 1 = s * (β * frameY x 1 0 2 6 3 0 - α)
      + t * (frameY x 1 0 2 6 5 0 - 1) := by rw [R4] at c1; linarith
  have hR2 : frameY x 1 0 2 6 3 1 = s * (β * (frameY x 1 0 2 6 3 1 - 1))
      + t * frameY x 1 0 2 6 5 1 := by rw [R5] at c2; linarith
  have hR3 : frameY x 1 0 2 6 3 2 = s * (α + β * frameY x 1 0 2 6 3 2)
      + t * frameY x 1 0 2 6 5 2 := by rw [R6] at c3; linarith
  have hc6 := c6_id hR1 hR2 hR3
  have hDv : 0 < frameY x 1 0 2 6 5 1 * (frameY x 1 0 2 6 3 0 + frameY x 1 0 2 6 3 2)
      - (frameY x 1 0 2 6 3 1 - 1) * (frameY x 1 0 2 6 5 0 + frameY x 1 0 2 6 5 2 - 1) := by
    rw [Minimality.SeamRoute3.Dv_eq c1 c2 c3]
    nlinarith [mul_pos hs (Minimality.SeamRoute3.facts_poly H).1, D.c6]
  have ha1 := Minimality.SeamRoute3.a_le_one F hs ht (by linarith) hx3 hd hQ
  have hKe0 := ke_id (d := frameY x 1 0 2 6 5 0) (e := frameY x 1 0 2 6 5 1) R4 R5
  have hKepos : 0 < frameY x 1 0 2 6 4 1 * (frameY x 1 0 2 6 5 0 - 1)
      + frameY x 1 0 2 6 5 1 * (1 - frameY x 1 0 2 6 4 0) := by
    linarith [mul_pos D.hb (sub_pos.2 hd), mul_nonneg D.he.le (sub_nonneg.2 ha1)]
  have hL0e := l0_id (a := frameY x 1 0 2 6 4 0) (b := frameY x 1 0 2 6 4 1)
    (c := frameY x 1 0 2 6 4 2) (d := frameY x 1 0 2 6 5 0) (e := frameY x 1 0 2 6 5 1)
    (f := frameY x 1 0 2 6 5 2) c2 c3
  have hA6' : 0 < (frameY x 1 0 2 6 4 0 + frameY x 1 0 2 6 4 2 - 1) * frameY x 1 0 2 6 5 1
      - frameY x 1 0 2 6 4 1 * (frameY x 1 0 2 6 5 0 + frameY x 1 0 2 6 5 2 - 1) := hA6
  have hL0 : 0 ≤ (D53 x s t β α).L0 := by
    have e1 : (D53 x s t β α).L0 = frameY x 1 0 2 6 3 2 * frameY x 1 0 2 6 5 1
        - frameY x 1 0 2 6 5 2 * (frameY x 1 0 2 6 3 1 - 1) := by
      show fL2 _ _ _ _ + fDl _ _ _ _ _ _ = _
      rw [fL0_eq]; rfl
    rw [e1, hL0e]
    linarith [mul_pos hs (add_pos hA6' hKepos), D.hf]
  have hk : Pk (D53 x s t β α) :=
    { hs := hs1, hβ := hβ, hα := hα, ht := ht1, he := D.he, hq1 := sub_pos.2 hb',
      hdl := hDv, hdd := sub_pos.2 hdd, hc6 := D.c6, hc6' := hc6,
      hKe := by
        show 0 < α * _ + β * fL2 _ _ _ _
        unfold fL2; show 0 < α * frameY x 1 0 2 6 5 1 + _; linarith [hKe0, hKepos]
      hL0 := hL0, hL2 := hL2 }
  refine ⟨hk, ?_⟩
  have hΔ : 0 < fDl (frameY x 1 0 2 6 3 0) (frameY x 1 0 2 6 3 1) (frameY x 1 0 2 6 3 2)
      (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) := hDv
  obtain ⟨rha, rOB⟩ := rows_common S hΔ ha5
  exact dn_pos (D53 x s t β α) hk
    ⟪x 3 - x 2, x 3 - x 2⟫ ⟪x 0 - x 6, x 0 - x 6⟫ ⟪x 5 - x 0, x 5 - x 0⟫ ⟪x 3 - x 2, x 0 - x 6⟫
    ⟪x 0 - x 6, x 5 - x 0⟫ (row60 h60)
    (by simp only [ofFrame]; linarith)
    (by simpa only [ofFrame] using row43 S h43)
    (by simp only [ofFrame, P1Data.L0, fL0_eq]; linarith)
    (by simpa only [ofFrame] using rowB' S hB)
    (row56 ha56)


/-! ### 4. Case-B route with the `S*` literals reduced to `Nn > 0`, `L2 <= 0` and two guards -/

/-- Case B literals: `S*` is replaced by the sign of `Nn` (strict: `m60 = a1 K_e n / (alpha beta)`),
`L2 <= 0` (gives `m1 >= 0`), and `h0 >= 0` for `z2 < z4`, `z1 < z6`; `z6 < z4`, `z6 < z3` keep the
`F3` alternative for `Nn <= 0`. -/
structure SeamLitsB7 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  fF53 : 0 < ⟪F.N 5, x 3 - x 5⟫
  hdl : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    (D53 x s t β α).dl < (D53 x s t β α).d0
  hL2 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → (D53 x s t β α).L2 ≤ 0
  n23 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    0 < stNn (D53 x s t β α) (p2T (D53 x s t β α) (D53 x s t β α).dl 0 0)
  n24 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    0 < stNn (D53 x s t β α) (p2T (D53 x s t β α) ((D53 x s t β α).dl * (1 + (1 - s) * β))
      ((D53 x s t β α).dl * ((s - 1) * α)) ((D53 x s t β α).dl * (-t)))
  g24 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    0 ≤ sth0 (D53 x s t β α) (p2T (D53 x s t β α) ((D53 x s t β α).dl * (1 + (1 - s) * β))
      ((D53 x s t β α).dl * ((s - 1) * α)) ((D53 x s t β α).dl * (-t)))
  n16 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    0 < stNn (D53 x s t β α) (p2T (D53 x s t β α) (D53 x s t β α).e (D53 x s t β α).L2
      (-(D53 x s t β α).q1))
  g16 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    0 ≤ sth0 (D53 x s t β α) (p2T (D53 x s t β α) (D53 x s t β α).e (D53 x s t β α).L2
      (-(D53 x s t β α).q1))
  s64 : (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      0 < stNn (D53 x s t β α) (p2T (D53 x s t β α) ((D53 x s t β α).dl * β)
        ((D53 x s t β α).dl * (1 - α)) 0)) ∨ F3Alt64 x s t
  s63 : (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      0 < stNn (D53 x s t β α) (p2T (D53 x s t β α) ((D53 x s t β α).dl * (s * β))
        ((D53 x s t β α).dl * (1 - s * α)) ((D53 x s t β α).dl * t))) ∨ F3Alt63 x s t

theorem SeamLitsB7.toB6 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hs1 : 1 < s) (ht : 0 < t) (ht1 : 1 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb : 1 < b3 x)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hD : 0 < Delta x) (hO : Minimality.H24K.SAT.OB1 x)
    (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t) (L : SeamLitsB7 x F s t) :
    SeamLitsB6 x F s t := by
  have PK : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      Pk (D53 x s t β α) ∧ 0 < stDn (D53 x s t β α) := fun α β hq =>
    pk_x F hO hs1 ht ht1 hx3 hb h5 h60 ha5 ha56 h43 h40' hB hd hD hQ hq (L.hdl α β hq)
      (L.hL2 α β hq)
  refine ⟨L.fF53, L.hdl, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun α β hq => pk_f23 _ (PK α β hq).1 (PK α β hq).2 (L.n23 α β hq)
  · exact fun α β hq => pk_f24 _ (PK α β hq).1 (PK α β hq).2 (L.n24 α β hq) (L.g24 α β hq)
  · exact fun α β hq => pk_f16 _ (PK α β hq).1 (PK α β hq).2 (L.n16 α β hq) (L.g16 α β hq)
  · rcases L.s64 with h | h
    · exact Or.inl fun α β hq => pk_f64 _ (PK α β hq).1 (PK α β hq).2 (h α β hq)
    · exact Or.inr h
  · rcases L.s63 with h | h
    · exact Or.inl fun α β hq => pk_f63 _ (PK α β hq).1 (PK α β hq).2 (h α β hq)
    · exact Or.inr h

/-- `caseB_route` with the `S*` literals replaced by `SeamLitsB7` (adds `ha56`). -/
theorem caseB_route7 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hO : Minimality.H24K.SAT.OB1 x) (hnf : ¬ Minimality.T24.Z0.FacetCellF F) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb : 1 < b3 x)
    (hg : gdet x = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s) (hD : 0 < Delta x)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫) (L : SeamLitsB7 x F s t) :
    IsRupert (univ.image x) := by
  obtain ⟨ht1, -, -⟩ := case_derived F hs1 ht hx3 hb hg hnf hD hd L.hdl
  exact caseB_route F hO hnf ht hx3 hb hg h5 h60 ha5 h43 h40' hd hs1 hD hS hQ hB
    (L.toB6 hs1 ht ht1 hx3 hb h5 h60 ha5 ha56 h43 h40' hB hd hD hO hQ)

/-! ### Satisfiability (shape of `SeamStarB`): `L2 <= 0`, `Nn > 0` (5 facts), guards. -/

example :
    let p : ℝ := 1081006427758255930499147 / 1281631307612250000000000
    let q : ℝ := 4237710756026568670064723 / 1281631307612250000000000
    let r : ℝ := 3016839046593027550891367 / 366180373603500000000000
    let a : ℝ := 406469 / 500000
    let b : ℝ := 1013021 / 500000
    let c : ℝ := 8164863 / 1000000
    let d : ℝ := 1016157 / 1000000
    let e : ℝ := 650597 / 1000000
    let f : ℝ := 15337 / 1000000
    let s : ℝ := 502687 / 500000
    let t : ℝ := 10003843000000 / 5126525230449
    let β : ℝ := 2563262615224500000 / 2918083088518716463
    let α : ℝ := 2707875314221000000 / 2918083088518716463
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    (let D := ofFrame p q r d e f s t β α
     D.dl < D.d0 ∧ D.L2 ≤ 0 ∧ 0 < stNn D (p2T D D.dl 0 0) ∧
     0 < stNn D (p2T D (D.dl * (1 + (1 - s) * β)) (D.dl * ((s - 1) * α)) (D.dl * (-t))) ∧
     0 ≤ sth0 D (p2T D (D.dl * (1 + (1 - s) * β)) (D.dl * ((s - 1) * α)) (D.dl * (-t))) ∧
     0 < stNn D (p2T D D.e D.L2 (-D.q1)) ∧ 0 ≤ sth0 D (p2T D D.e D.L2 (-D.q1)) ∧
     0 < stNn D (p2T D (D.dl * (s * β)) (D.dl * (1 - s * α)) (D.dl * t)) ∧
     0 < stNn D (p2T D (D.dl * β) (D.dl * (1 - α)) 0)) := by
  intro p q r a b c d e f s t β α
  simp only [stNn, sth0, stc0, stm0, p2T, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33,
    TS.T12, TS.T23, P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23,
    sdf, sL1, spr, sKe, sKf, skB, p, q, r, a, b, c, d, e, f, s, t, β, α]
  norm_num

end Minimality.Seam341
