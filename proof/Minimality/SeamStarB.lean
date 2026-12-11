module

public import Minimality.SeamView53Two
public import Minimality.SeamCerts2

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.Seam333

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297 Minimality.Seam311

/-! ### Closed form of the case-B certificate `S* = {h5, h60, ha5, h43, OB02, B}` (s333) -/

noncomputable def stc0 (D : P1Data) (T : TS) : ℝ := T.T11 / ((D.s - 1) * D.β ^ 2)
noncomputable def stc1 (D : P1Data) : ℝ := D.e ^ 2 / ((D.s - 1) * D.β ^ 2)
noncomputable def sth0 (D : P1Data) (T : TS) : ℝ := (T.T33 + D.t * stc0 D T) / (D.d0 - D.dl)
noncomputable def sth1 (D : P1Data) : ℝ := (D.t * stc1 D + D.q1 ^ 2) / (D.d0 - D.dl)
noncomputable def stm0 (D : P1Data) (T : TS) : ℝ :=
  ((D.s - 1) * D.α ^ 2 * stc0 D T - T.T22) / ((D.s - 1) * D.α)
noncomputable def stm1 (D : P1Data) : ℝ :=
  ((D.s - 1) * D.α ^ 2 * stc1 D - D.L0 * D.L2) / ((D.s - 1) * D.α)
noncomputable def stNn (D : P1Data) (T : TS) : ℝ :=
  T.T23 + skB D * D.α * stc0 D T - D.c3 * sth0 D T - D.t * stm0 D T
noncomputable def stDn (D : P1Data) : ℝ :=
  -skB D * D.α * stc1 D + D.c3 * sth1 D + D.t * stm1 D + D.q1 * (D.L0 + D.L2)
noncomputable def stn (D : P1Data) (T : TS) : ℝ := stNn D T / stDn D
noncomputable def stmB (D : P1Data) (T : TS) : ℝ := stc0 D T + stc1 D * stn D T
noncomputable def stma (D : P1Data) (T : TS) : ℝ := sth0 D T + sth1 D * stn D T
noncomputable def stm43 (D : P1Data) (T : TS) : ℝ := stm0 D T + stm1 D * stn D T
noncomputable def stm60 (D : P1Data) (T : TS) : ℝ :=
  T.T12 + 2 * (D.s - 1) * D.α * D.β * stmB D T - (D.s - 1) * D.β * stm43 D T
    + D.e * (D.L0 + D.L2) * stn D T

/-- Sign literals of `S*` (`mOB = Nn / Dn`, `m60` the residual of the `H12` slot). -/
def StarLits (D : P1Data) (T : TS) : Prop :=
  0 < D.dl ∧ D.d0 - D.dl ≠ 0 ∧ 0 < stDn D ∧ 0 ≤ stNn D T ∧ 0 ≤ stmB D T ∧ 0 ≤ stma D T ∧
    0 ≤ stm43 D T ∧ 0 < stm60 D T

theorem star_slots (D : P1Data) (T : TS) (hs : D.s - 1 ≠ 0) (hβ : D.β ≠ 0) (hα : D.α ≠ 0)
    (hd : D.d0 - D.dl ≠ 0) (hDn : stDn D ≠ 0) :
    T.T11 = (D.s - 1) * D.β ^ 2 * stmB D T - D.e ^ 2 * stn D T ∧
    T.T22 = -(D.s - 1) * D.α * stm43 D T + (D.s - 1) * D.α ^ 2 * stmB D T
      - D.L0 * D.L2 * stn D T ∧
    T.T33 = (D.d0 - D.dl) * stma D T - D.t * stmB D T - D.q1 ^ 2 * stn D T ∧
    T.T12 = stm60 D T - 2 * (D.s - 1) * D.α * D.β * stmB D T + (D.s - 1) * D.β * stm43 D T
      - D.e * (D.L0 + D.L2) * stn D T ∧
    T.T23 = D.c3 * stma D T + D.t * stm43 D T - skB D * D.α * stmB D T
      + (D.L0 + D.L2) * D.q1 * stn D T := by
  have hb2 : (D.s - 1) * D.β ^ 2 ≠ 0 := mul_ne_zero hs (pow_ne_zero 2 hβ)
  have hsa : (D.s - 1) * D.α ≠ 0 := mul_ne_zero hs hα
  have hc0 : (D.s - 1) * D.β ^ 2 * stc0 D T = T.T11 := by unfold stc0; field_simp
  have hc1 : (D.s - 1) * D.β ^ 2 * stc1 D = D.e ^ 2 := by unfold stc1; field_simp
  have hh0 : (D.d0 - D.dl) * sth0 D T = T.T33 + D.t * stc0 D T := by unfold sth0; field_simp
  have hh1 : (D.d0 - D.dl) * sth1 D = D.t * stc1 D + D.q1 ^ 2 := by unfold sth1; field_simp
  have hm0 : (D.s - 1) * D.α * stm0 D T = (D.s - 1) * D.α ^ 2 * stc0 D T - T.T22 := by
    unfold stm0; field_simp
  have hm1 : (D.s - 1) * D.α * stm1 D = (D.s - 1) * D.α ^ 2 * stc1 D - D.L0 * D.L2 := by
    unfold stm1; field_simp
  have hn : stDn D * stn D T = stNn D T := by unfold stn; field_simp
  unfold stDn stNn at hn
  simp only [stmB, stma, stm43, stm60]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (-1) * hc0 - stn D T * hc1
  · linear_combination hm0 + stn D T * hm1
  · linear_combination (-1) * hh0 - stn D T * hh1
  · ring
  · linear_combination (-1) * hn

theorem star_pos (D : P1Data) (T : TS) (hs : 1 < D.s) (hβ : 0 < D.β) (hα : 0 < D.α)
    (hL : StarLits D T) (H11 H22 H33 H12 H23 : ℝ)
    (r60 : 0 < H12) (rha : 0 ≤ D.c3 * H23 + (D.d0 - D.dl) * H33)
    (r43 : 0 ≤ (D.s - 1) * D.β * H12 - (D.s - 1) * D.α * H22 + D.t * H23)
    (rOB : 0 ≤ -(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
          + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23))
    (rB : 0 ≤ (D.s - 1) * D.β ^ 2 * H11 - 2 * (D.s - 1) * D.α * D.β * H12
      + (D.s - 1) * D.α ^ 2 * H22 - (D.t - D.s + 1) * D.α * H23 - D.t * H33) :
    0 < TfS T H11 H22 H33 H12 H23 := by
  obtain ⟨hdl, hd, hDn, hN, hB, hha, h43, h60⟩ := hL
  have hs' : D.s - 1 ≠ 0 := (sub_pos.2 hs).ne'
  obtain ⟨s1, s2, s3, s4, s5⟩ := star_slots D T hs' hβ.ne' hα.ne' hd hDn.ne'
  have hnn : 0 ≤ stn D T := div_nonneg hN hDn.le
  have key : TfS T H11 H22 H33 H12 H23 = stm60 D T * H12
      + stma D T * (D.c3 * H23 + (D.d0 - D.dl) * H33)
      + stm43 D T * ((D.s - 1) * D.β * H12 - (D.s - 1) * D.α * H22 + D.t * H23)
      + stn D T * (-(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
          + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23))
      + stmB D T * ((D.s - 1) * D.β ^ 2 * H11 - 2 * (D.s - 1) * D.α * D.β * H12
      + (D.s - 1) * D.α ^ 2 * H22 - (D.t - D.s + 1) * D.α * H23 - D.t * H33) := by
    unfold TfS
    simp only [skB] at s5
    linear_combination H11 * s1 + H22 * s2 + H33 * s3 + H12 * s4 + H23 * s5
  rw [key]
  linarith [mul_pos h60 r60, mul_nonneg hha rha, mul_nonneg h43 r43, mul_nonneg hnn rOB,
    mul_nonneg hB rB]

/-! ### Vector layer and frame-level assembly -/

theorem rowB' {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ}
    (S : SeamFacts x p q r d e f s t α β)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫) :
    0 ≤ (s - 1) * β ^ 2 * ⟪x 3 - x 2, x 3 - x 2⟫
      - 2 * (s - 1) * α * β * ⟪x 3 - x 2, x 0 - x 6⟫
      + (s - 1) * α ^ 2 * ⟪x 0 - x 6, x 0 - x 6⟫ - (t - s + 1) * α * ⟪x 0 - x 6, x 5 - x 0⟫
      - t * ⟪x 5 - x 0, x 5 - x 0⟫ := by
  have eB := seam_inner3 S.h13 S.u54 S.u34
  have hB' : 0 ≤ ⟪x 5 - x 4, x 4 - x 3⟫ := by rw [inner_sub_left]; linarith
  nlinarith [eB, hB']

/-- The generic fact: any `w = a v1 + b v2 + c v3` whose `T` satisfies the `S*` literals has
`0 < <w, x3 - x5>`. -/
theorem star_aux {x : Fin 7 → ℝ³} {p q r d e f s t α β a b c : ℝ} {w : ℝ³}
    (S : SeamFacts x p q r d e f s t α β) (hs1 : 1 < s) (hα : 0 < α) (hβ : 0 < β)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫)
    (hw : w = a • (x 3 - x 2) + b • (x 0 - x 6) + c • (x 5 - x 0))
    (hL : StarLits (ofFrame p q r d e f s t β α) (p2T (ofFrame p q r d e f s t β α) a b c)) :
    0 < ⟪w, x 3 - x 5⟫ := by
  have hΔ : 0 < fDl p q r d e f := hL.1
  obtain ⟨rha, rOB⟩ := rows_common S hΔ ha5
  have eT := seam_inner3 S.h13 hw S.u53
  have key := star_pos (ofFrame p q r d e f s t β α) _ hs1 hβ hα hL
    ⟪x 3 - x 2, x 3 - x 2⟫ ⟪x 0 - x 6, x 0 - x 6⟫ ⟪x 5 - x 0, x 5 - x 0⟫ ⟪x 3 - x 2, x 0 - x 6⟫
    ⟪x 0 - x 6, x 5 - x 0⟫ (row60 h60)
    (by simp only [ofFrame]; linarith)
    (by simpa only [ofFrame] using row43 S h43)
    (by simp only [ofFrame, P1Data.L0, fL0_eq]; linarith)
    (by simpa only [ofFrame] using rowB' S hB)
  rw [eT]
  simp only [TfS, p2T, ofFrame] at key
  linarith

section vec
variable (E0 E1 E2 v1 v2 v3 : ℝ³) (p q r d e f : ℝ)
  (hv1 : v1 = p • E0 + (q - 1) • E1 + r • E2) (hv2 : v2 = E0 - E2)
  (hv3 : v3 = (d - 1) • E0 + e • E1 + f • E2)

include hv1 hv2 hv3 in
theorem vec_E2' :
    fDl p q r d e f • E2 = e • v1 + fL2 p q d e • v2 + (-(q - 1)) • v3 := by
  subst hv1 hv2 hv3; unfold fDl fL2; module
end vec

/-- Conversion: `0 < Dl * <z, u>` gives `0 < <z, u>`. -/
theorem pos_of_dl {Δ y : ℝ} (hΔ : 0 < Δ) (h : 0 < Δ * y) : 0 < y := by
  by_contra hc; push Not at hc
  exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hΔ.le hc))

theorem star_prep {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h4006 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) ∧
      SeamFacts x (frameY x 1 0 2 6 3 0) (frameY x 1 0 2 6 3 1) (frameY x 1 0 2 6 3 2)
        (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) s t α β := by
  obtain ⟨α, β, hβ, hq⟩ := seam_decomp F hb hg
  exact ⟨α, β, seam_alpha_pos F hβ hq h60 h4006, hβ, hq, seam_facts F hO hx3 h5 hq⟩

/-- **S\*, fact `z2 < z3`** at view 53 (case B). -/
theorem star_f23 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ} (hs1 : 1 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h4006 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      StarLits (D53 x s t β α) (p2T (D53 x s t β α) (D53 x s t β α).dl 0 0)) :
    0 < ⟪x 3 - x 2, x 3 - x 5⟫ := by
  obtain ⟨α, β, hα, hβ, hq, S⟩ := star_prep F hO hx3 hb hg h5 h60 h4006
  have hL := lits α β hq
  have := star_aux S hs1 hα hβ ha5 h60 h43 hB
    (w := (D53 x s t β α).dl • (x 3 - x 2)) (a := (D53 x s t β α).dl) (b := 0) (c := 0)
    (by simp) hL
  rw [real_inner_smul_left] at this
  exact pos_of_dl hL.1 this

/-- **S\*, fact `z2 < z4`**. -/
theorem star_f24 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ} (hs1 : 1 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h4006 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      StarLits (D53 x s t β α) (p2T (D53 x s t β α) ((D53 x s t β α).dl * (1 + (1 - s) * β))
        ((D53 x s t β α).dl * ((s - 1) * α)) ((D53 x s t β α).dl * (-t)))) :
    0 < ⟪x 4 - x 2, x 3 - x 5⟫ := by
  obtain ⟨α, β, hα, hβ, hq, S⟩ := star_prep F hO hx3 hb hg h5 h60 h4006
  have hL := lits α β hq
  have := star_aux S hs1 hα hβ ha5 h60 h43 hB
    (w := (D53 x s t β α).dl • (x 4 - x 2))
    (a := (D53 x s t β α).dl * (1 + (1 - s) * β))
    (b := (D53 x s t β α).dl * ((s - 1) * α)) (c := (D53 x s t β α).dl * (-t))
    (by rw [show x 4 - x 2 = (x 4 - x 3) + (x 3 - x 2) by abel, S.u34]; module) hL
  rw [real_inner_smul_left] at this
  exact pos_of_dl hL.1 this

/-- **S\*, fact `z1 < z6`**. -/
theorem star_f16 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ} (hs1 : 1 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h4006 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      StarLits (D53 x s t β α) (p2T (D53 x s t β α) (D53 x s t β α).e (D53 x s t β α).L2
        (-(D53 x s t β α).q1))) :
    0 < ⟪x 6 - x 1, x 3 - x 5⟫ := by
  obtain ⟨α, β, hα, hβ, hq, S⟩ := star_prep F hO hx3 hb hg h5 h60 h4006
  have hL := lits α β hq
  have := star_aux S hs1 hα hβ ha5 h60 h43 hB
    (w := (D53 x s t β α).dl • (x 6 - x 1))
    (a := (D53 x s t β α).e) (b := (D53 x s t β α).L2) (c := -(D53 x s t β α).q1)
    (vec_E2' (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) _ _ _ _ _ _ _ _ _ S.hv1 S.hv2 S.hv3) hL
  rw [real_inner_smul_left] at this
  exact pos_of_dl hL.1 this

/-- **S\*, fact `z6 < z3`**. -/
theorem star_f63 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ} (hs1 : 1 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h4006 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      StarLits (D53 x s t β α) (p2T (D53 x s t β α) ((D53 x s t β α).dl * (s * β))
        ((D53 x s t β α).dl * (1 - s * α)) ((D53 x s t β α).dl * t))) :
    0 < ⟪x 3 - x 6, x 3 - x 5⟫ := by
  obtain ⟨α, β, hα, hβ, hq, S⟩ := star_prep F hO hx3 hb hg h5 h60 h4006
  have hL := lits α β hq
  have := star_aux S hs1 hα hβ ha5 h60 h43 hB
    (w := (D53 x s t β α).dl • (x 3 - x 6))
    (a := (D53 x s t β α).dl * (s * β)) (b := (D53 x s t β α).dl * (1 - s * α))
    (c := (D53 x s t β α).dl * t)
    (by rw [S.u36]; module) hL
  rw [real_inner_smul_left] at this
  exact pos_of_dl hL.1 this

/-- **S\*, fact `z6 < z4`**. -/
theorem star_f64 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ} (hs1 : 1 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h4006 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      StarLits (D53 x s t β α) (p2T (D53 x s t β α) ((D53 x s t β α).dl * β)
        ((D53 x s t β α).dl * (1 - α)) 0)) :
    0 < ⟪x 4 - x 6, x 3 - x 5⟫ := by
  obtain ⟨α, β, hα, hβ, hq, S⟩ := star_prep F hO hx3 hb hg h5 h60 h4006
  have hL := lits α β hq
  have := star_aux S hs1 hα hβ ha5 h60 h43 hB
    (w := (D53 x s t β α).dl • (x 4 - x 6))
    (a := (D53 x s t β α).dl * β) (b := (D53 x s t β α).dl * (1 - α)) (c := 0)
    (by rw [S.u46]; module) hL
  rw [real_inner_smul_left] at this
  exact pos_of_dl hL.1 this

/-! ### Satisfiability at an exact shape (s208seamR6P104_007146; frame `x1 = 0, x0 = e0, x2 = e1, x6 = e2`) -/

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
     StarLits D (p2T D D.dl 0 0) ∧
     StarLits D (p2T D (D.dl * (1 + (1 - s) * β)) (D.dl * ((s - 1) * α)) (D.dl * (-t))) ∧
     StarLits D (p2T D D.e D.L2 (-D.q1)) ∧
     StarLits D (p2T D (D.dl * (s * β)) (D.dl * (1 - s * α)) (D.dl * t)) ∧
     StarLits D (p2T D (D.dl * β) (D.dl * (1 - α)) 0)) := by
  intro p q r a b c d e f s t β α
  simp only [StarLits, stNn, stDn, stmB, stma, stm43, stm60, stn, stc0, stc1, sth0, sth1, stm0, stm1,
    p2T, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23,
    sdf, sL1, spr, sKe, sKf, skB, p, q, r, a, b, c, d, e, f, s, t, β, α]
  norm_num

end Minimality.Seam333
