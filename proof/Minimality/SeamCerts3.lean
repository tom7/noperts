module

public import Minimality.SeamCerts2

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.Seam316

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297 Minimality.Seam311

/-! ### Part 1 (T4): case C' pattern {h5, ha5, h43, OB02, G00, C} at view 53, facts 1<6 and 2<6 -/

noncomputable def c4rr (D : P1Data) : ℝ := D.β * D.dl / sa1 D
noncomputable def c4w (D : P1Data) : ℝ := D.dl * (D.α * D.e - D.β * D.L0) / sa1 D
noncomputable def c4u (D : P1Data) : ℝ := D.L0 * D.α * D.e * D.dl / sa1 D
noncomputable def c4k (D : P1Data) : ℝ := sKe D / sa1 D
noncomputable def c4c0 (D : P1Data) (T : TS) : ℝ := T.T11 / cpC11 D
noncomputable def c4c1 (D : P1Data) : ℝ := c4rr D * D.e ^ 2 / cpC11 D
noncomputable def c4h0 (D : P1Data) (T : TS) : ℝ := (T.T33 + D.t ^ 2 * c4c0 D T) / (D.d0 - D.dl)
noncomputable def c4h1 (D : P1Data) : ℝ := (D.t ^ 2 * c4c1 D + c4rr D * D.q1 ^ 2) / (D.d0 - D.dl)
noncomputable def c4m0 (D : P1Data) (T : TS) : ℝ :=
  -((D.s - 1) * D.α) * c4c0 D T - T.T22 / ((D.s - 1) * D.α)
noncomputable def c4m1 (D : P1Data) : ℝ :=
  -((D.s - 1) * D.α) * c4c1 D + c4u D / ((D.s - 1) * D.α)
noncomputable def c4N (D : P1Data) (T : TS) : ℝ :=
  T.T23 - 2 * D.t * ((D.s - 1) * D.α) * c4c0 D T - D.t * c4m0 D T - D.c3 * c4h0 D T
noncomputable def c4Dn (D : P1Data) : ℝ :=
  2 * D.t * ((D.s - 1) * D.α) * c4c1 D + D.t * c4m1 D + D.c3 * c4h1 D - c4w D * D.q1
noncomputable def c4n (D : P1Data) (T : TS) : ℝ := c4N D T / c4Dn D
noncomputable def c4mC (D : P1Data) (T : TS) : ℝ := c4c0 D T + c4c1 D * c4n D T
noncomputable def c4mha (D : P1Data) (T : TS) : ℝ := c4h0 D T + c4h1 D * c4n D T
noncomputable def c4m43 (D : P1Data) (T : TS) : ℝ := c4m0 D T + c4m1 D * c4n D T
noncomputable def c4mG (D : P1Data) (T : TS) : ℝ := c4k D * c4n D T

/-- Sign literals of the T4 pattern `{h5, ha5, h43, OB02, G00, C}` (case C'). -/
def C4Lits (D : P1Data) (T : TS) : Prop :=
  0 < D.dl ∧ D.dl < D.d0 ∧ 0 < sKe D ∧ (D.s - 1) * D.β < 1 ∧ 0 < c4Dn D ∧ 0 < c4N D T ∧
    0 ≤ c4m43 D T ∧ 0 ≤ c4mha D T

theorem c4_atoms (D : P1Data) (T : TS) (hs : D.s - 1 ≠ 0) (hα : D.α ≠ 0)
    (hC : cpC11 D ≠ 0) (ha1 : sa1 D ≠ 0) (hd : D.d0 - D.dl ≠ 0) :
    cpC11 D * c4c0 D T = T.T11 ∧ cpC11 D * c4c1 D = c4rr D * D.e ^ 2 ∧
    (D.d0 - D.dl) * c4h0 D T = T.T33 + D.t ^ 2 * c4c0 D T ∧
    (D.d0 - D.dl) * c4h1 D = D.t ^ 2 * c4c1 D + c4rr D * D.q1 ^ 2 ∧
    ((D.s - 1) * D.α) * c4m0 D T = -((D.s - 1) * D.α) ^ 2 * c4c0 D T - T.T22 ∧
    ((D.s - 1) * D.α) * c4m1 D = -((D.s - 1) * D.α) ^ 2 * c4c1 D + c4u D ∧
    c4rr D + c4k D = 1 ∧ c4u D = D.L0 ^ 2 * c4k D - D.L0 * D.L2 ∧
    c4w D = 2 * D.L0 * c4k D - (D.L0 + D.L2) ∧ c4k D * sa1 D = sKe D := by
  have hg : (D.s - 1) * D.α ≠ 0 := mul_ne_zero hs hα
  have hL0 : D.L0 = D.L2 + D.dl := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold c4c0; field_simp
  · unfold c4c1; field_simp
  · unfold c4h0; field_simp
  · unfold c4h1; field_simp
  · unfold c4m0; field_simp
  · unfold c4m1; field_simp
  · unfold c4rr c4k; field_simp; simp only [sa1, sKe, hL0]; ring
  · unfold c4u c4k; field_simp; simp only [sa1, sKe, hL0]; ring
  · unfold c4w c4k; field_simp; simp only [sa1, sKe, hL0]; ring
  · unfold c4k; field_simp

theorem c4_slots (D : P1Data) (T : TS) (hs : D.s - 1 ≠ 0) (hα : D.α ≠ 0) (hβ : D.β ≠ 0)
    (hC : cpC11 D ≠ 0) (ha1 : sa1 D ≠ 0) (hd : D.d0 - D.dl ≠ 0) (hDn : c4Dn D ≠ 0)
    (hT : D.α ^ 2 * T.T11 + D.α * D.β * T.T12 + D.β ^ 2 * T.T22 = 0) :
    T.T11 = cpC11 D * c4mC D T + (-(D.e ^ 2)) * c4n D T + D.e ^ 2 * c4mG D T ∧
    T.T22 = (-(D.s - 1) ^ 2 * D.α ^ 2) * c4mC D T + (-((D.s - 1) * D.α)) * c4m43 D T
      + (-(D.L0 * D.L2)) * c4n D T + D.L0 ^ 2 * c4mG D T ∧
    T.T33 = (-D.t ^ 2) * c4mC D T + (D.d0 - D.dl) * c4mha D T + (-(D.q1 ^ 2)) * c4n D T
      + D.q1 ^ 2 * c4mG D T ∧
    T.T12 = (D.s - 1) * D.α * (2 * (D.s - 1) * D.β - 1) * c4mC D T
      + (D.s - 1) * D.β * c4m43 D T + (-((D.L0 + D.L2) * D.e)) * c4n D T
      + 2 * D.e * D.L0 * c4mG D T ∧
    T.T23 = 2 * D.t * ((D.s - 1) * D.α) * c4mC D T + D.c3 * c4mha D T + D.t * c4m43 D T
      + ((D.L0 + D.L2) * D.q1) * c4n D T + (-(2 * D.L0 * D.q1)) * c4mG D T := by
  obtain ⟨E1, E2, E3, E4, E5, E6, E8, E9, E10, E11⟩ := c4_atoms D T hs hα hC ha1 hd
  have E7 : c4Dn D * c4n D T = c4N D T := by unfold c4n; field_simp
  have s11 : T.T11 = cpC11 D * c4mC D T + (-(D.e ^ 2)) * c4n D T + D.e ^ 2 * c4mG D T := by
    unfold c4mC c4mG
    linear_combination (-1) * E1 - c4n D T * E2 - D.e ^ 2 * c4n D T * E8
  have s22 : T.T22 = (-(D.s - 1) ^ 2 * D.α ^ 2) * c4mC D T + (-((D.s - 1) * D.α)) * c4m43 D T
      + (-(D.L0 * D.L2)) * c4n D T + D.L0 ^ 2 * c4mG D T := by
    unfold c4mC c4mG c4m43
    linear_combination E5 + c4n D T * E6 + c4n D T * E9
  have s33 : T.T33 = (-D.t ^ 2) * c4mC D T + (D.d0 - D.dl) * c4mha D T + (-(D.q1 ^ 2)) * c4n D T
      + D.q1 ^ 2 * c4mG D T := by
    unfold c4mC c4mG c4mha
    linear_combination (-1) * E3 - c4n D T * E4 - D.q1 ^ 2 * c4n D T * E8
  have s23 : T.T23 = 2 * D.t * ((D.s - 1) * D.α) * c4mC D T + D.c3 * c4mha D T + D.t * c4m43 D T
      + ((D.L0 + D.L2) * D.q1) * c4n D T + (-(2 * D.L0 * D.q1)) * c4mG D T := by
    unfold c4mC c4mG c4mha c4m43
    unfold c4Dn c4N at E7
    linear_combination (-1) * E7 - c4n D T * D.q1 * E10
  refine ⟨s11, s22, s33, ?_, s23⟩
  apply mul_left_cancel₀ (mul_ne_zero hα hβ)
  unfold c4mG at s11 s22 ⊢
  simp only [sa1, sKe, P1Data.L0, cpC11] at E11 s11 s22 ⊢
  linear_combination hT - D.α ^ 2 * s11 - D.β ^ 2 * s22 - (D.α * D.e + D.β * (D.L2 + D.dl)) * c4n D T * E11

theorem c4_pos (D : P1Data) (T : TS) (hs : 1 < D.s) (hβ : 0 < D.β) (hα : 0 < D.α)
    (hT11 : 0 ≤ T.T11) (hL : C4Lits D T)
    (hT : D.α ^ 2 * T.T11 + D.α * D.β * T.T12 + D.β ^ 2 * T.T22 = 0)
    (H11 H22 H33 H12 H23 : ℝ)
    (rC : 0 ≤ cpC11 D * H11 + (-(D.s - 1) ^ 2 * D.α ^ 2) * H22 + (-D.t ^ 2) * H33
      + (D.s - 1) * D.α * (2 * (D.s - 1) * D.β - 1) * H12 + 2 * D.t * (D.s - 1) * D.α * H23)
    (rha : 0 ≤ D.c3 * H23 + (D.d0 - D.dl) * H33)
    (r43 : 0 ≤ (D.s - 1) * D.β * H12 - (D.s - 1) * D.α * H22 + D.t * H23)
    (rOB : 0 ≤ -(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
          + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23))
    (rG : 0 < D.e ^ 2 * H11 + 2 * D.e * D.L0 * H12 + D.L0 ^ 2 * H22 + D.q1 ^ 2 * H33
          - 2 * D.L0 * D.q1 * H23) :
    0 < TfS T H11 H22 H33 H12 H23 := by
  obtain ⟨hdl, hdd, hKe, hsb, hDn, hN, h43', hha⟩ := hL
  have hs' : D.s - 1 ≠ 0 := (sub_pos.2 hs).ne'
  have h1 : 0 < 1 - (D.s - 1) * D.β := sub_pos.2 hsb
  have hC11 : 0 < cpC11 D := mul_pos (mul_pos (sub_pos.2 hs) hβ) h1
  have ha1 : 0 < sa1 D := by
    have : sa1 D = sKe D + D.β * D.dl := by simp only [sa1, sKe, P1Data.L0]; ring
    rw [this]; exact add_pos hKe (mul_pos hβ hdl)
  obtain ⟨s1, s2, s3, s4, s5⟩ := c4_slots D T hs' hα.ne' hβ.ne' hC11.ne' ha1.ne'
    (sub_pos.2 hdd).ne' hDn.ne' hT
  have hn : 0 < c4n D T := div_pos hN hDn
  have hrr : 0 ≤ c4rr D := div_nonneg (mul_nonneg hβ.le hdl.le) ha1.le
  have hc0 : 0 ≤ c4c0 D T := div_nonneg hT11 hC11.le
  have hc1 : 0 ≤ c4c1 D := div_nonneg (mul_nonneg hrr (sq_nonneg _)) hC11.le
  have hmC : 0 ≤ c4mC D T := add_nonneg hc0 (mul_nonneg hc1 hn.le)
  have hk : 0 < c4k D := div_pos hKe ha1
  have hG : 0 < c4mG D T := mul_pos hk hn
  have key : TfS T H11 H22 H33 H12 H23 =
      c4mC D T * (cpC11 D * H11 + (-(D.s - 1) ^ 2 * D.α ^ 2) * H22 + (-D.t ^ 2) * H33
        + (D.s - 1) * D.α * (2 * (D.s - 1) * D.β - 1) * H12 + 2 * D.t * (D.s - 1) * D.α * H23)
      + c4mha D T * (D.c3 * H23 + (D.d0 - D.dl) * H33)
      + c4m43 D T * ((D.s - 1) * D.β * H12 - (D.s - 1) * D.α * H22 + D.t * H23)
      + c4n D T * (-(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
          + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23))
      + c4mG D T * (D.e ^ 2 * H11 + 2 * D.e * D.L0 * H12 + D.L0 ^ 2 * H22 + D.q1 ^ 2 * H33
          - 2 * D.L0 * D.q1 * H23) := by
    unfold TfS
    linear_combination H11 * s1 + H22 * s2 + H33 * s3 + H12 * s4 + H23 * s5
  rw [key]
  linarith [mul_nonneg hmC rC, mul_nonneg hha rha, mul_nonneg h43' r43, mul_nonneg hn.le rOB,
    mul_pos hG rG]

/-! ### Vector layer for G00 -/

section vec3
variable (E0 E1 E2 v1 v2 v3 : ℝ³) (p q r d e f : ℝ)
  (hv1 : v1 = p • E0 + (q - 1) • E1 + r • E2) (hv2 : v2 = E0 - E2)
  (hv3 : v3 = (d - 1) • E0 + e • E1 + f • E2) (h13 : ⟪v1, v3⟫ = 0)

include hv1 hv2 hv3 h13 in
theorem vec_G00 :
    fDl p q r d e f ^ 2 * ⟪E0, E0⟫ = e ^ 2 * ⟪v1, v1⟫
      + 2 * e * fL0 q r e f * ⟪v1, v2⟫ + fL0 q r e f ^ 2 * ⟪v2, v2⟫
      + (q - 1) ^ 2 * ⟪v3, v3⟫ - 2 * fL0 q r e f * (q - 1) * ⟪v2, v3⟫ := by
  have t0 : fDl p q r d e f • E0 = e • v1 + fL0 q r e f • v2 + (-(q - 1)) • v3 := by
    subst hv1 hv2 hv3; unfold fDl fL0; module
  have k : ⟪fDl p q r d e f • E0, fDl p q r d e f • E0⟫
      = fDl p q r d e f * fDl p q r d e f * ⟪E0, E0⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have c := inner_comb v1 v2 v3 e (fL0 q r e f) (-(q - 1)) e (fL0 q r e f) (-(q - 1))
  rw [← t0, k] at c
  linear_combination c + (e * (-(q - 1)) + (-(q - 1)) * e) * h13
end vec3

theorem rowG00 {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ}
    (S : SeamFacts x p q r d e f s t α β) (hΔ : 0 < fDl p q r d e f)
    (hG : 0 < ⟪x 0 - x 1, x 0 - x 1⟫) :
    0 < e ^ 2 * ⟪x 3 - x 2, x 3 - x 2⟫ + 2 * e * fL0 q r e f * ⟪x 3 - x 2, x 0 - x 6⟫
      + fL0 q r e f ^ 2 * ⟪x 0 - x 6, x 0 - x 6⟫ + (q - 1) ^ 2 * ⟪x 5 - x 0, x 5 - x 0⟫
      - 2 * fL0 q r e f * (q - 1) * ⟪x 0 - x 6, x 5 - x 0⟫ := by
  have vG := vec_G00 _ _ _ _ _ _ p q r d e f S.hv1 S.hv2 S.hv3 S.h13
  have hGp := mul_pos (pow_pos hΔ 2) hG
  nlinarith [vG, hGp]

theorem seam53_c4_aux {x : Fin 7 → ℝ³} {p q r d e f s t α β a b c : ℝ} {w : ℝ³}
    (S : SeamFacts x p q r d e f s t α β) (hs1 : 1 < s) (hα : 0 < α) (hβ : 0 < β)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (hC : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫) (hG : 0 < ⟪x 0 - x 1, x 0 - x 1⟫)
    (hT11 : 0 ≤ a * (s * β))
    (hL : C4Lits (ofFrame p q r d e f s t β α) (p2T (ofFrame p q r d e f s t β α) a b c))
    (hv : fDl p q r d e f * ⟪w, x 3 - x 5⟫ =
      TfS (p2T (ofFrame p q r d e f s t β α) a b c) ⟪x 3 - x 2, x 3 - x 2⟫
        ⟪x 0 - x 6, x 0 - x 6⟫ ⟪x 5 - x 0, x 5 - x 0⟫ ⟪x 3 - x 2, x 0 - x 6⟫
        ⟪x 0 - x 6, x 5 - x 0⟫) :
    0 < ⟪w, x 3 - x 5⟫ := by
  have hΔ : 0 < fDl p q r d e f := hL.1
  obtain ⟨rha, rOB⟩ := rows_common S hΔ ha5
  have key := c4_pos (ofFrame p q r d e f s t β α) _ hs1 hβ hα
    (by simp only [p2T, ofFrame]; exact hT11) hL
    (by simp only [p2T]; ring)
    ⟪x 3 - x 2, x 3 - x 2⟫ ⟪x 0 - x 6, x 0 - x 6⟫ ⟪x 5 - x 0, x 5 - x 0⟫ ⟪x 3 - x 2, x 0 - x 6⟫
    ⟪x 0 - x 6, x 5 - x 0⟫
    (by simpa only [ofFrame, cpC11] using rowCp S hC)
    (by simp only [ofFrame]; linarith)
    (by simpa only [ofFrame] using row43 S h43)
    (by simp only [ofFrame, P1Data.L0, fL0_eq]; linarith)
    (by
      have := rowG00 S hΔ hG
      simp only [ofFrame, P1Data.L0, fL0_eq]; linarith)
  have hpos : 0 < fDl p q r d e f * ⟪w, x 3 - x 5⟫ := by rw [hv]; exact key
  by_contra hc; push Not at hc
  exact absurd hpos (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hΔ.le hc))

/-! ### Seam theorems (view 53, case C', T4) -/

/-- **T4a** (view 53, fact `z1 < z6`, case C'): pattern `{h5, ha5, h43, OB02, G00, C}`. -/
theorem seam53_z1_lt_z6_Cp {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ} (hs1 : 1 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h4006 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hC : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      C4Lits (D53 x s t β α) (p2T (D53 x s t β α) (D53 x s t β α).e (D53 x s t β α).L2
        (-(D53 x s t β α).q1))) :
    ⟪x 1, x 3 - x 5⟫ < ⟪x 6, x 3 - x 5⟫ := by
  obtain ⟨α, β, hβ, hq⟩ := seam_decomp F hb hg
  have hα := seam_alpha_pos F hβ hq h60 h4006
  have S := seam_facts F hO hx3 h5 hq
  obtain ⟨hG, _, _, he, _, _⟩ := setup F hO
  have vE2 := vec_E2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S.hv1 S.hv2 S.hv3 S.h13 S.u53
  have := seam53_c4_aux S hs1 hα hβ ha5 h43 hC hG
    (by simp only [D53, ofFrame]; exact mul_nonneg he.le (mul_pos (by linarith) hβ).le)
    (lits α β hq)
    (by rw [vE2]; simp only [TfS, p2T, D53, ofFrame]; ring)
  rw [inner_sub_left] at this; linarith

/-- **T4b** (view 53, fact `z2 < z6`, case C'): pattern `{h5, ha5, h43, OB02, G00, C}`. -/
theorem seam53_z2_lt_z6_Cp {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ} (hs1 : 1 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h4006 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hC : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      C4Lits (D53 x s t β α) (p2T (D53 x s t β α) (D53 x s t β α).c6
        ((D53 x s t β α).d5 - (D53 x s t β α).d0) (-(D53 x s t β α).d0))) :
    ⟪x 2, x 3 - x 5⟫ < ⟪x 6, x 3 - x 5⟫ := by
  obtain ⟨α, β, hβ, hq⟩ := seam_decomp F hb hg
  have hα := seam_alpha_pos F hβ hq h60 h4006
  have S := seam_facts F hO hx3 h5 hq
  obtain ⟨hG, _, _, he, hf, _⟩ := setup F hO
  have vz := vec_z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S.hv1 S.hv2 S.hv3 S.h13 S.u53
  rw [show (x 6 - x 1) - (x 2 - x 1) = x 6 - x 2 by abel] at vz
  have := seam53_c4_aux S hs1 hα hβ ha5 h43 hC hG
    (by
      simp only [D53, ofFrame]
      exact mul_nonneg (by linarith) (mul_pos (by linarith) hβ).le)
    (lits α β hq)
    (by rw [vz]; simp only [TfS, p2T, D53, ofFrame]; ring)
  rw [inner_sub_left] at this; linarith

/-! ### Part 2 (T5): pattern {h5, ha5, h21, OB02, G22, Z} at view 34, fact `z2 < z0` -/

/-- Coefficients of a row `Z` (in the `H`-basis; `H13 = 0`). -/
structure ZRow where
  z11 : ℝ
  z22 : ℝ
  z33 : ℝ
  z12 : ℝ
  z23 : ℝ

/-- Target `Δ ⟪x0 - x2, x4 - x3⟫` in the `H`-basis. -/
noncomputable def x5W (D : P1Data) : TS where
  T11 := D.T11
  T22 := D.T22 + D.dl * ((D.s - 1) * D.α)
  T33 := D.T33
  T12 := D.T12 - D.dl * ((D.s - 1) * D.β)
  T23 := D.T23 - D.dl * D.t

noncomputable def x5kap (D : P1Data) : ℝ := sKe D / (D.β * sKf D)
noncomputable def x5g0 (D : P1Data) (Z : ZRow) : ℝ := (x5W D).T11 / Z.z11
noncomputable def x5g1 (D : P1Data) (Z : ZRow) : ℝ := -D.e ^ 2 / Z.z11
noncomputable def x5h0 (D : P1Data) (Z : ZRow) : ℝ :=
  ((x5W D).T33 - Z.z33 * x5g0 D Z) / (D.d0 - D.dl)
noncomputable def x5h1 (D : P1Data) (Z : ZRow) : ℝ :=
  (-D.q1 ^ 2 - Z.z33 * x5g1 D Z) / (D.d0 - D.dl)
noncomputable def x5A22 (D : P1Data) : ℝ := -(D.dl * D.L2) - sL1 D * x5kap D * (D.β * D.dl)
noncomputable def x5B22 (D : P1Data) (Z : ZRow) : ℝ :=
  D.L2 ^ 2 + sL1 D * x5kap D * sKe D + Z.z22 * x5g1 D Z
noncomputable def x5R22 (D : P1Data) (Z : ZRow) : ℝ := (x5W D).T22 - Z.z22 * x5g0 D Z
noncomputable def x5A23 (D : P1Data) : ℝ := D.dl * D.q1 - spr D * x5kap D * (D.β * D.dl)
noncomputable def x5B23 (D : P1Data) (Z : ZRow) : ℝ :=
  -2 * D.L2 * D.q1 + spr D * x5kap D * sKe D + D.c3 * x5h1 D Z + Z.z23 * x5g1 D Z
noncomputable def x5R23 (D : P1Data) (Z : ZRow) : ℝ :=
  (x5W D).T23 - D.c3 * x5h0 D Z - Z.z23 * x5g0 D Z
noncomputable def x5det (D : P1Data) (Z : ZRow) : ℝ :=
  x5A22 D * x5B23 D Z - x5A23 D * x5B22 D Z
noncomputable def x5O (D : P1Data) (Z : ZRow) : ℝ :=
  (x5R22 D Z * x5B23 D Z - x5R23 D Z * x5B22 D Z) / x5det D Z
noncomputable def x5nu (D : P1Data) (Z : ZRow) : ℝ :=
  (x5A22 D * x5R23 D Z - x5A23 D * x5R22 D Z) / x5det D Z
noncomputable def x5mZ (D : P1Data) (Z : ZRow) : ℝ := x5g0 D Z + x5g1 D Z * x5nu D Z
noncomputable def x5mha (D : P1Data) (Z : ZRow) : ℝ := x5h0 D Z + x5h1 D Z * x5nu D Z
noncomputable def x5m21 (D : P1Data) (Z : ZRow) : ℝ :=
  x5kap D * (D.β * D.dl * x5O D Z - sKe D * x5nu D Z)
noncomputable def x5mG (D : P1Data) (Z : ZRow) : ℝ := x5O D Z + x5nu D Z

/-- Sign literals of the T5 pattern with row `Z`. -/
def X5Lits (D : P1Data) (Z : ZRow) : Prop :=
  0 < D.dl ∧ D.dl < D.d0 ∧ 0 < sKf D ∧ x5det D Z ≠ 0 ∧ 0 ≤ x5mZ D Z ∧ 0 ≤ x5mha D Z ∧
    0 ≤ x5m21 D Z ∧ 0 ≤ x5O D Z ∧ 0 < x5mG D Z

theorem x5_slots (D : P1Data) (Z : ZRow) (hα : D.α ≠ 0) (hβ : D.β ≠ 0) (hz : Z.z11 ≠ 0)
    (hd : D.d0 - D.dl ≠ 0) (hKf : sKf D ≠ 0) (hdet : x5det D Z ≠ 0)
    (hZ : D.α ^ 2 * Z.z11 + D.α * D.β * Z.z12 + D.β ^ 2 * Z.z22 = 0) :
    (x5W D).T11 = Z.z11 * x5mZ D Z + (-(D.e ^ 2)) * x5O D Z + D.e ^ 2 * x5mG D Z ∧
    (x5W D).T22 = Z.z22 * x5mZ D Z + (-sL1 D) * x5m21 D Z + (-(D.L0 * D.L2)) * x5O D Z
      + D.L2 ^ 2 * x5mG D Z ∧
    (x5W D).T33 = Z.z33 * x5mZ D Z + (D.d0 - D.dl) * x5mha D Z + (-(D.q1 ^ 2)) * x5O D Z
      + D.q1 ^ 2 * x5mG D Z ∧
    (x5W D).T12 = Z.z12 * x5mZ D Z + sdf D * x5m21 D Z + (-((D.L0 + D.L2) * D.e)) * x5O D Z
      + 2 * D.e * D.L2 * x5mG D Z ∧
    (x5W D).T23 = Z.z23 * x5mZ D Z + D.c3 * x5mha D Z + (-spr D) * x5m21 D Z
      + ((D.L0 + D.L2) * D.q1) * x5O D Z + (-(2 * D.L2 * D.q1)) * x5mG D Z := by
  have F1 : Z.z11 * x5g0 D Z = (x5W D).T11 := by unfold x5g0; field_simp
  have F2 : Z.z11 * x5g1 D Z = -D.e ^ 2 := by unfold x5g1; field_simp
  have F3 : (D.d0 - D.dl) * x5h0 D Z = (x5W D).T33 - Z.z33 * x5g0 D Z := by
    unfold x5h0; field_simp
  have F4 : (D.d0 - D.dl) * x5h1 D Z = -D.q1 ^ 2 - Z.z33 * x5g1 D Z := by
    unfold x5h1; field_simp
  have F5 : x5kap D * (D.β * sKf D) = sKe D := by unfold x5kap; field_simp
  have F6 : x5det D Z * x5O D Z = x5R22 D Z * x5B23 D Z - x5R23 D Z * x5B22 D Z := by
    unfold x5O; field_simp
  have F7 : x5det D Z * x5nu D Z = x5A22 D * x5R23 D Z - x5A23 D * x5R22 D Z := by
    unfold x5nu; field_simp
  have G1 : x5A22 D * x5O D Z + x5B22 D Z * x5nu D Z = x5R22 D Z := by
    apply mul_left_cancel₀ hdet
    unfold x5det at F6 F7 ⊢
    linear_combination x5A22 D * F6 + x5B22 D Z * F7
  have G2 : x5A23 D * x5O D Z + x5B23 D Z * x5nu D Z = x5R23 D Z := by
    apply mul_left_cancel₀ hdet
    unfold x5det at F6 F7 ⊢
    linear_combination x5A23 D * F6 + x5B23 D Z * F7
  have hL0 : D.L0 = D.L2 + D.dl := rfl
  have s11 : (x5W D).T11 = Z.z11 * x5mZ D Z + (-(D.e ^ 2)) * x5O D Z + D.e ^ 2 * x5mG D Z := by
    unfold x5mZ x5mG
    linear_combination (-1) * F1 - x5nu D Z * F2
  have s22 : (x5W D).T22 = Z.z22 * x5mZ D Z + (-sL1 D) * x5m21 D Z + (-(D.L0 * D.L2)) * x5O D Z
      + D.L2 ^ 2 * x5mG D Z := by
    unfold x5mZ x5mG x5m21
    unfold x5A22 x5B22 x5R22 at G1
    rw [hL0]
    linear_combination (-1) * G1
  have s33 : (x5W D).T33 = Z.z33 * x5mZ D Z + (D.d0 - D.dl) * x5mha D Z + (-(D.q1 ^ 2)) * x5O D Z
      + D.q1 ^ 2 * x5mG D Z := by
    unfold x5mZ x5mG x5mha
    linear_combination (-1) * F3 - x5nu D Z * F4
  have s23 : (x5W D).T23 = Z.z23 * x5mZ D Z + D.c3 * x5mha D Z + (-spr D) * x5m21 D Z
      + ((D.L0 + D.L2) * D.q1) * x5O D Z + (-(2 * D.L2 * D.q1)) * x5mG D Z := by
    unfold x5mZ x5mG x5mha x5m21
    unfold x5A23 x5B23 x5R23 at G2
    rw [hL0]
    linear_combination (-1) * G2
  refine ⟨s11, s22, s33, ?_, s23⟩
  have hTW : D.α ^ 2 * (x5W D).T11 + D.α * D.β * (x5W D).T12 + D.β ^ 2 * (x5W D).T22 = 0 := by
    simp only [x5W, P1Data.T11, P1Data.T12, P1Data.T22]; ring
  apply mul_left_cancel₀ (mul_ne_zero hα hβ)
  unfold x5m21 x5mG at s22 ⊢
  unfold x5mG at s11
  simp only [sKe, sKf, P1Data.L0] at F5 s11 s22 ⊢
  linear_combination hTW - D.α ^ 2 * s11 - D.β ^ 2 * s22 - x5mZ D Z * hZ
    - (D.β * D.dl * x5O D Z - (D.α * D.e + D.β * D.L2) * x5nu D Z) * F5

theorem x5_pos (D : P1Data) (Z : ZRow) (hα : 0 < D.α) (hβ : 0 < D.β) (hz : Z.z11 ≠ 0)
    (hZ : D.α ^ 2 * Z.z11 + D.α * D.β * Z.z12 + D.β ^ 2 * Z.z22 = 0) (hL : X5Lits D Z)
    (H11 H22 H33 H12 H23 : ℝ)
    (rZ : 0 ≤ Z.z11 * H11 + Z.z22 * H22 + Z.z33 * H33 + Z.z12 * H12 + Z.z23 * H23)
    (rha : 0 ≤ D.c3 * H23 + (D.d0 - D.dl) * H33)
    (r21 : 0 ≤ sdf D * H12 - sL1 D * H22 - spr D * H23)
    (rOB : 0 ≤ -(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
          + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23))
    (rG : 0 < D.e ^ 2 * H11 + 2 * D.e * D.L2 * H12 + D.L2 ^ 2 * H22 + D.q1 ^ 2 * H33
          - 2 * D.L2 * D.q1 * H23) :
    0 < TfS (x5W D) H11 H22 H33 H12 H23 := by
  obtain ⟨hdl, hdd, hKf, hdet, hmZ, hmha, hm21, hO, hG⟩ := hL
  obtain ⟨s1, s2, s3, s4, s5⟩ := x5_slots D Z hα.ne' hβ.ne' hz (sub_pos.2 hdd).ne' hKf.ne' hdet hZ
  have key : TfS (x5W D) H11 H22 H33 H12 H23 =
      x5mZ D Z * (Z.z11 * H11 + Z.z22 * H22 + Z.z33 * H33 + Z.z12 * H12 + Z.z23 * H23)
      + x5mha D Z * (D.c3 * H23 + (D.d0 - D.dl) * H33)
      + x5m21 D Z * (sdf D * H12 - sL1 D * H22 - spr D * H23)
      + x5O D Z * (-(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
          + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23))
      + x5mG D Z * (D.e ^ 2 * H11 + 2 * D.e * D.L2 * H12 + D.L2 ^ 2 * H22 + D.q1 ^ 2 * H33
          - 2 * D.L2 * D.q1 * H23) := by
    unfold TfS
    linear_combination H11 * s1 + H22 * s2 + H33 * s3 + H12 * s4 + H23 * s5
  rw [key]
  linarith [mul_nonneg hmZ rZ, mul_nonneg hmha rha, mul_nonneg hm21 r21, mul_nonneg hO rOB,
    mul_pos hG rG]

theorem rowCc {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ}
    (S : SeamFacts x p q r d e f s t α β)
    (hCc : ⟪x 2, x 4 - x 3⟫ ≤ ⟪x 4, x 4 - x 3⟫) :
    0 ≤ -((s - 1) * β * (1 - (s - 1) * β) * ⟪x 3 - x 2, x 3 - x 2⟫
      + (-(s - 1) ^ 2 * α ^ 2) * ⟪x 0 - x 6, x 0 - x 6⟫ + (-t ^ 2) * ⟪x 5 - x 0, x 5 - x 0⟫
      + (s - 1) * α * (2 * (s - 1) * β - 1) * ⟪x 3 - x 2, x 0 - x 6⟫
      + 2 * t * (s - 1) * α * ⟪x 0 - x 6, x 5 - x 0⟫) := by
  have hu2 : x 2 - x 4 = ((s - 1) * β - 1) • (x 3 - x 2) + (-((s - 1) * α)) • (x 0 - x 6)
      + t • (x 5 - x 0) := by
    rw [show x 2 - x 4 = -(x 4 - x 3) - (x 3 - x 2) by abel, S.u34]; module
  have eC := seam_inner3 S.h13 hu2 S.u34
  have hC' : ⟪x 2 - x 4, x 4 - x 3⟫ ≤ 0 := by rw [inner_sub_left]; linarith
  nlinarith [eC, hC']

theorem seam34_x5_aux {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ} (Z : ZRow)
    (S : SeamFacts x p q r d e f s t α β) (hα : 0 < α) (hβ : 0 < β)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (h21 : ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫)
    (hz : Z.z11 ≠ 0)
    (hZ : α ^ 2 * Z.z11 + α * β * Z.z12 + β ^ 2 * Z.z22 = 0)
    (rZ : 0 ≤ Z.z11 * ⟪x 3 - x 2, x 3 - x 2⟫ + Z.z22 * ⟪x 0 - x 6, x 0 - x 6⟫
      + Z.z33 * ⟪x 5 - x 0, x 5 - x 0⟫ + Z.z12 * ⟪x 3 - x 2, x 0 - x 6⟫
      + Z.z23 * ⟪x 0 - x 6, x 5 - x 0⟫)
    (hL : X5Lits (ofFrame p q r d e f s t β α) Z) :
    ⟪x 2, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫ := by
  have hΔ : 0 < fDl p q r d e f := hL.1
  obtain ⟨rha, rOB⟩ := rows_common S hΔ ha5
  have key := x5_pos (ofFrame p q r d e f s t β α) Z hα hβ hz hZ hL
    ⟪x 3 - x 2, x 3 - x 2⟫ ⟪x 0 - x 6, x 0 - x 6⟫ ⟪x 5 - x 0, x 5 - x 0⟫ ⟪x 3 - x 2, x 0 - x 6⟫
    ⟪x 0 - x 6, x 5 - x 0⟫ rZ
    (by simp only [ofFrame]; linarith)
    (by
      have := row21 S hΔ h21
      simp only [ofFrame, sdf, sL1, spr, P1Data.L0, fL0_eq]; linarith)
    (by simp only [ofFrame, P1Data.L0, fL0_eq]; linarith)
    (by simpa only [ofFrame] using rowG22 S hΔ)
  have hz' := z_eq_Tf S
  have hsplit : ⟪x 0 - x 2, x 4 - x 3⟫ = ⟪x 6 - x 2, x 4 - x 3⟫ + ⟪x 0 - x 6, x 4 - x 3⟫ := by
    rw [← inner_add_left]; congr 1; abel
  have h : 0 < fDl p q r d e f * ⟪x 0 - x 2, x 4 - x 3⟫ := by
    have e1 : fDl p q r d e f * ⟪x 0 - x 2, x 4 - x 3⟫ =
        TfS (x5W (ofFrame p q r d e f s t β α)) ⟪x 3 - x 2, x 3 - x 2⟫
          ⟪x 0 - x 6, x 0 - x 6⟫ ⟪x 5 - x 0, x 5 - x 0⟫ ⟪x 3 - x 2, x 0 - x 6⟫
          ⟪x 0 - x 6, x 5 - x 0⟫ := by
      rw [hsplit, mul_add, hz', v0_eq S]
      simp only [TfS, x5W, P1Data.Tf, P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12,
        P1Data.T23, ofFrame, fDl]
      ring
    rw [e1]; exact key
  have : 0 < ⟪x 0 - x 2, x 4 - x 3⟫ := by
    by_contra hc; push Not at hc
    exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hΔ.le hc))
  rw [inner_sub_left] at this; linarith

/-! ### Seam theorems (view 34, T5) -/

/-- **T5, Bc** (view 34, fact `z2 < z0`, case A' with `Bc : z^34_5 ≤ z^34_4`):
pattern `{h5, ha5, h21, OB02, G22, Bc}`. -/
theorem seam34_z2_lt_z0_Bc {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ} (hs1 : 1 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h21 : ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫)
    (h4006 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hBc : ⟪x 5, x 4 - x 3⟫ ≤ ⟪x 4, x 4 - x 3⟫)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      X5Lits (D53 x s t β α)
        ⟨-((s - 1) * β ^ 2), -((s - 1) * α ^ 2), t, 2 * (s - 1) * α * β, (t - s + 1) * α⟩) :
    ⟪x 2, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫ := by
  obtain ⟨α, β, hβ, hq⟩ := seam_decomp F hb hg
  have hα := seam_alpha_pos F hβ hq h60 h4006
  have S := seam_facts F hO hx3 h5 hq
  have hs' : 0 < s - 1 := sub_pos.2 hs1
  refine seam34_x5_aux _ S hα hβ ha5 h21 ?_ (by simp only; ring) ?_ (lits α β hq)
  · simp only; exact (neg_ne_zero.2 (mul_pos hs' (pow_pos hβ 2)).ne')
  · have := rowB S hBc
    simp only; linarith

/-- **T5, Cc** (view 34, fact `z2 < z0`, case A' with `Cc : z^34_2 ≤ z^34_4`):
pattern `{h5, ha5, h21, OB02, G22, Cc}`. -/
theorem seam34_z2_lt_z0_Cc {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ} (hs1 : 1 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h21 : ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫)
    (h4006 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hCc : ⟪x 2, x 4 - x 3⟫ ≤ ⟪x 4, x 4 - x 3⟫)
    (hC11 : ∀ β : ℝ, ∀ α : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      (s - 1) * β < 1)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      X5Lits (D53 x s t β α)
        ⟨-((s - 1) * β * (1 - (s - 1) * β)), (s - 1) ^ 2 * α ^ 2, t ^ 2,
          -((s - 1) * α * (2 * (s - 1) * β - 1)), -(2 * t * (s - 1) * α)⟩) :
    ⟪x 2, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫ := by
  obtain ⟨α, β, hβ, hq⟩ := seam_decomp F hb hg
  have hα := seam_alpha_pos F hβ hq h60 h4006
  have S := seam_facts F hO hx3 h5 hq
  have hs' : 0 < s - 1 := sub_pos.2 hs1
  have h1 : 0 < 1 - (s - 1) * β := sub_pos.2 (hC11 β α hq)
  refine seam34_x5_aux _ S hα hβ ha5 h21 ?_ (by simp only; ring) ?_ (lits α β hq)
  · simp only; exact (neg_ne_zero.2 (mul_pos (mul_pos hs' hβ) h1).ne')
  · have := rowCc S hCc
    simp only; linarith

/-! ### Satisfiability at exact shapes (frame coordinates `x1 = 0, x0 = e0, x2 = e1, x6 = e2`) -/

example : -- T4 1<6 (C') s208seamR6P21_000975
    let p : ℝ := 2429302229252782702089 / 2354930344217500000000
    let q : ℝ := 258669586881812898578119 / 235493034421750000000000
    let r : ℝ := 645074262628164590240571 / 235493034421750000000000
    let a : ℝ := 9329 / 10000
    let b : ℝ := 50159 / 1000000
    let c : ℝ := 1988931 / 1000000
    let d : ℝ := 263507 / 250000
    let e : ℝ := 495577 / 1000000
    let f : ℝ := 38543 / 250000
    let s : ℝ := 303743 / 250000
    let t : ℝ := 1971990000000 / 941972137687
    let β : ℝ := 235493034421750000 / 462061693017462441
    let α : ℝ := 91311520842250000 / 154020564339154147
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
C4Lits (ofFrame p q r d e f s t β α) (p2T (ofFrame p q r d e f s t β α) (ofFrame p q r d e f s t β α).e (ofFrame p q r d e f s t β α).L2 (-(ofFrame p q r d e f s t β α).q1)) := by
  intro p q r a b c d e f s t β α
  simp only [C4Lits, p2T, c4rr, c4w, c4u, c4k, c4c0, c4c1, c4h0, c4h1, c4m0, c4m1, c4N, c4Dn, c4n, c4mha, c4m43, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.U22, P1Data.U23,
    P1Data.nu, P1Data.mha, sdf, sL1, spr, sKe, sKf, skB, sa1, cpC11, p, q, r, d, e, f, s, t, β, α]
  norm_num

example : -- T4 2<6 (C') s208seamR6P21_000975
    let p : ℝ := 2429302229252782702089 / 2354930344217500000000
    let q : ℝ := 258669586881812898578119 / 235493034421750000000000
    let r : ℝ := 645074262628164590240571 / 235493034421750000000000
    let a : ℝ := 9329 / 10000
    let b : ℝ := 50159 / 1000000
    let c : ℝ := 1988931 / 1000000
    let d : ℝ := 263507 / 250000
    let e : ℝ := 495577 / 1000000
    let f : ℝ := 38543 / 250000
    let s : ℝ := 303743 / 250000
    let t : ℝ := 1971990000000 / 941972137687
    let β : ℝ := 235493034421750000 / 462061693017462441
    let α : ℝ := 91311520842250000 / 154020564339154147
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
C4Lits (ofFrame p q r d e f s t β α) (p2T (ofFrame p q r d e f s t β α) (ofFrame p q r d e f s t β α).c6 ((ofFrame p q r d e f s t β α).d5 - (ofFrame p q r d e f s t β α).d0) (-(ofFrame p q r d e f s t β α).d0)) := by
  intro p q r a b c d e f s t β α
  simp only [C4Lits, p2T, c4rr, c4w, c4u, c4k, c4c0, c4c1, c4h0, c4h1, c4m0, c4m1, c4N, c4Dn, c4n, c4mha, c4m43, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.U22, P1Data.U23,
    P1Data.nu, P1Data.mha, sdf, sL1, spr, sKe, sKf, skB, sa1, cpC11, p, q, r, d, e, f, s, t, β, α]
  norm_num

example : -- T5 Bc s208seamR6P7303_002535
    let p : ℝ := 112154656019544217663 / 127954221932000000000
    let q : ℝ := 31419950645716550542001 / 15994277741500000000000
    let r : ℝ := 15232316949876372249299 / 3198855548300000000000
    let a : ℝ := 4979 / 8000
    let b : ℝ := 436733 / 1000000
    let c : ℝ := 586167 / 200000
    let d : ℝ := 1083881 / 1000000
    let e : ℝ := 331753 / 1000000
    let f : ℝ := 244207 / 1000000
    let s : ℝ := 635359 / 500000
    let t : ℝ := 135906500000 / 31988555483
    let β : ℝ := 175937055156500000 / 388526632854357367
    let α : ℝ := 300930021758500000 / 388526632854357367
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
X5Lits (ofFrame p q r d e f s t β α) ⟨-((s - 1) * β ^ 2), -((s - 1) * α ^ 2), t, 2 * (s - 1) * α * β, (t - s + 1) * α⟩ := by
  intro p q r a b c d e f s t β α
  simp only [X5Lits, x5W, x5kap, x5g0, x5g1, x5h0, x5h1, x5A22, x5B22, x5R22, x5A23, x5B23, x5R23, x5det, x5O, x5nu, x5mZ, x5mha, x5m21, x5mG, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.U22, P1Data.U23,
    P1Data.nu, P1Data.mha, sdf, sL1, spr, sKe, sKf, skB, sa1, cpC11, p, q, r, d, e, f, s, t, β, α]
  norm_num

example : -- T5 Cc s208seamR6P9001_000201
    let p : ℝ := 12600577496628695317049 / 11401500032125000000000
    let q : ℝ := 1071230429875025004383 / 814392859437500000000
    let r : ℝ := 64952440454871667230151 / 11401500032125000000000
    let a : ℝ := 603117 / 1000000
    let b : ℝ := 56973 / 500000
    let c : ℝ := 2854483 / 1000000
    let d : ℝ := 1119293 / 1000000
    let e : ℝ := 15757 / 62500
    let f : ℝ := 25769 / 50000
    let s : ℝ := 143421 / 125000
    let t : ℝ := 428591000000 / 91212000257
    let β : ℝ := 11401500032125000 / 31556403788859197
    let α : ℝ := 25124777701562500 / 31556403788859197
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    (s - 1) * β < 1 ∧
X5Lits (ofFrame p q r d e f s t β α) ⟨-((s - 1) * β * (1 - (s - 1) * β)), (s - 1) ^ 2 * α ^ 2, t ^ 2, -((s - 1) * α * (2 * (s - 1) * β - 1)), -(2 * t * (s - 1) * α)⟩ := by
  intro p q r a b c d e f s t β α
  simp only [X5Lits, x5W, x5kap, x5g0, x5g1, x5h0, x5h1, x5A22, x5B22, x5R22, x5A23, x5B23, x5R23, x5det, x5O, x5nu, x5mZ, x5mha, x5m21, x5mG, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.U22, P1Data.U23,
    P1Data.nu, P1Data.mha, sdf, sL1, spr, sKe, sKf, skB, sa1, cpC11, p, q, r, d, e, f, s, t, β, α]
  norm_num

end Minimality.Seam316
