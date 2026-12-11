module

public import Minimality.SeamStarB
public import Minimality.SeamCertsC12
public import Minimality.SeamRowC05264

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.Seam336

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297 Minimality.Seam311
  Minimality.Seam316 Minimality.Seam321 Minimality.Seam333

/-! ### Generic triangular certificate for `F3 = {h5, h60, h43, B, S225, C12346}` -/

/-- Hat functional killing `B` and `h43` (slots 33 and 23). -/
noncomputable def f3c1 (D : P1Data) : ℝ := D.t / ((D.s - 1) * D.β ^ 2)
noncomputable def f3c2 (D : P1Data) : ℝ := D.t / ((D.s - 1) * D.α)
noncomputable def f3c3 (D : P1Data) : ℝ := -D.α / D.β ^ 2
noncomputable def f3h33 (D : P1Data) (a11 a33 : ℝ) : ℝ := a33 + f3c1 D * a11
noncomputable def f3h23 (D : P1Data) (a11 a22 a23 : ℝ) : ℝ := a23 + f3c2 D * a22 + f3c3 D * a11

noncomputable def f3Δ (D : P1Data) (Rs Rc : ZRow) : ℝ :=
  f3h33 D Rs.z11 Rs.z33 * f3h23 D Rc.z11 Rc.z22 Rc.z23
    - f3h23 D Rs.z11 Rs.z22 Rs.z23 * f3h33 D Rc.z11 Rc.z33
noncomputable def f3nS (D : P1Data) (T : TS) (Rc : ZRow) : ℝ :=
  f3h33 D T.T11 T.T33 * f3h23 D Rc.z11 Rc.z22 Rc.z23
    - f3h23 D T.T11 T.T22 T.T23 * f3h33 D Rc.z11 Rc.z33
noncomputable def f3nC (D : P1Data) (T : TS) (Rs : ZRow) : ℝ :=
  f3h33 D Rs.z11 Rs.z33 * f3h23 D T.T11 T.T22 T.T23
    - f3h23 D Rs.z11 Rs.z22 Rs.z23 * f3h33 D T.T11 T.T33
noncomputable def f3mS (D : P1Data) (T : TS) (Rs Rc : ZRow) : ℝ := f3nS D T Rc / f3Δ D Rs Rc
noncomputable def f3mC (D : P1Data) (T : TS) (Rs Rc : ZRow) : ℝ := f3nC D T Rs / f3Δ D Rs Rc
noncomputable def f3mB (D : P1Data) (T : TS) (Rs Rc : ZRow) : ℝ :=
  (T.T11 - f3mS D T Rs Rc * Rs.z11 - f3mC D T Rs Rc * Rc.z11) / ((D.s - 1) * D.β ^ 2)
noncomputable def f3m43 (D : P1Data) (T : TS) (Rs Rc : ZRow) : ℝ :=
  ((D.s - 1) * D.α ^ 2 * f3mB D T Rs Rc + f3mS D T Rs Rc * Rs.z22 + f3mC D T Rs Rc * Rc.z22
    - T.T22) / ((D.s - 1) * D.α)
noncomputable def f3m60 (D : P1Data) (T : TS) (Rs Rc : ZRow) : ℝ :=
  T.T12 + 2 * (D.s - 1) * D.α * D.β * f3mB D T Rs Rc - (D.s - 1) * D.β * f3m43 D T Rs Rc
    - f3mS D T Rs Rc * Rs.z12 - f3mC D T Rs Rc * Rc.z12

/-- Sign literals of `F3`. -/
def F3Lits (D : P1Data) (T : TS) (Rs Rc : ZRow) : Prop :=
  0 < D.dl ∧ 0 < f3Δ D Rs Rc ∧ 0 ≤ f3nS D T Rc ∧ 0 ≤ f3nC D T Rs ∧ 0 ≤ f3mB D T Rs Rc ∧
    0 ≤ f3m43 D T Rs Rc ∧ 0 < f3m60 D T Rs Rc

theorem f3_slots (D : P1Data) (T : TS) (Rs Rc : ZRow) (hs : D.s - 1 ≠ 0) (hβ : D.β ≠ 0)
    (hα : D.α ≠ 0) (hΔ : f3Δ D Rs Rc ≠ 0) :
    T.T11 = (D.s - 1) * D.β ^ 2 * f3mB D T Rs Rc + f3mS D T Rs Rc * Rs.z11
      + f3mC D T Rs Rc * Rc.z11 ∧
    T.T22 = (D.s - 1) * D.α ^ 2 * f3mB D T Rs Rc - (D.s - 1) * D.α * f3m43 D T Rs Rc
      + f3mS D T Rs Rc * Rs.z22 + f3mC D T Rs Rc * Rc.z22 ∧
    T.T33 = -D.t * f3mB D T Rs Rc + f3mS D T Rs Rc * Rs.z33 + f3mC D T Rs Rc * Rc.z33 ∧
    T.T12 = f3m60 D T Rs Rc - 2 * (D.s - 1) * D.α * D.β * f3mB D T Rs Rc
      + (D.s - 1) * D.β * f3m43 D T Rs Rc + f3mS D T Rs Rc * Rs.z12
      + f3mC D T Rs Rc * Rc.z12 ∧
    T.T23 = -skB D * D.α * f3mB D T Rs Rc + D.t * f3m43 D T Rs Rc
      + f3mS D T Rs Rc * Rs.z23 + f3mC D T Rs Rc * Rc.z23 := by
  have hb2 : (D.s - 1) * D.β ^ 2 ≠ 0 := mul_ne_zero hs (pow_ne_zero 2 hβ)
  have hsa : (D.s - 1) * D.α ≠ 0 := mul_ne_zero hs hα
  have hmS : f3mS D T Rs Rc * f3Δ D Rs Rc = f3nS D T Rc := by
    unfold f3mS; field_simp
  have hmC : f3mC D T Rs Rc * f3Δ D Rs Rc = f3nC D T Rs := by
    unfold f3mC; field_simp
  have hmB : (D.s - 1) * D.β ^ 2 * f3mB D T Rs Rc
      = T.T11 - f3mS D T Rs Rc * Rs.z11 - f3mC D T Rs Rc * Rc.z11 := by
    unfold f3mB; field_simp
  have hm43 : (D.s - 1) * D.α * f3m43 D T Rs Rc
      = (D.s - 1) * D.α ^ 2 * f3mB D T Rs Rc + f3mS D T Rs Rc * Rs.z22
        + f3mC D T Rs Rc * Rc.z22 - T.T22 := by
    unfold f3m43; field_simp
  have hc1 : f3c1 D * ((D.s - 1) * D.β ^ 2) = D.t := by unfold f3c1; field_simp
  have hc2 : f3c2 D * ((D.s - 1) * D.α) = D.t := by unfold f3c2; field_simp
  have hc3 : f3c3 D * D.β ^ 2 = -D.α := by unfold f3c3; field_simp
  have hh33 : f3h33 D T.T11 T.T33 = f3mS D T Rs Rc * f3h33 D Rs.z11 Rs.z33
      + f3mC D T Rs Rc * f3h33 D Rc.z11 Rc.z33 := by
    apply mul_right_cancel₀ hΔ
    unfold f3Δ f3nS f3nC at *
    linear_combination (-(f3h33 D Rs.z11 Rs.z33)) * hmS + (-(f3h33 D Rc.z11 Rc.z33)) * hmC
  have hh23 : f3h23 D T.T11 T.T22 T.T23 = f3mS D T Rs Rc * f3h23 D Rs.z11 Rs.z22 Rs.z23
      + f3mC D T Rs Rc * f3h23 D Rc.z11 Rc.z22 Rc.z23 := by
    apply mul_right_cancel₀ hΔ
    unfold f3Δ f3nS f3nC at *
    linear_combination (-(f3h23 D Rs.z11 Rs.z22 Rs.z23)) * hmS
      + (-(f3h23 D Rc.z11 Rc.z22 Rc.z23)) * hmC
  refine ⟨by linear_combination (-1) * hmB, by linear_combination hm43,
    ?_, by unfold f3m60; ring, ?_⟩
  · unfold f3h33 at hh33
    linear_combination hh33 + f3c1 D * hmB - f3mB D T Rs Rc * hc1
  · unfold f3h23 at hh23
    unfold skB
    linear_combination hh23 + f3c3 D * hmB - f3c2 D * hm43
      + (f3m43 D T Rs Rc - D.α * f3mB D T Rs Rc) * hc2 - (D.s - 1) * f3mB D T Rs Rc * hc3

theorem f3_pos (D : P1Data) (T : TS) (Rs Rc : ZRow) (hs : 1 < D.s) (hβ : 0 < D.β)
    (hα : 0 < D.α) (hL : F3Lits D T Rs Rc) (H11 H22 H33 H12 H23 : ℝ)
    (r60 : 0 < H12)
    (r43 : 0 ≤ (D.s - 1) * D.β * H12 - (D.s - 1) * D.α * H22 + D.t * H23)
    (rB : 0 ≤ (D.s - 1) * D.β ^ 2 * H11 - 2 * (D.s - 1) * D.α * D.β * H12
      + (D.s - 1) * D.α ^ 2 * H22 - (D.t - D.s + 1) * D.α * H23 - D.t * H33)
    (rS : 0 ≤ Rs.z11 * H11 + Rs.z22 * H22 + Rs.z33 * H33 + Rs.z12 * H12 + Rs.z23 * H23)
    (rC : 0 ≤ Rc.z11 * H11 + Rc.z22 * H22 + Rc.z33 * H33 + Rc.z12 * H12 + Rc.z23 * H23) :
    0 < TfS T H11 H22 H33 H12 H23 := by
  obtain ⟨-, hΔ, hnS, hnC, hB, h43, h60⟩ := hL
  have hs' : D.s - 1 ≠ 0 := (sub_pos.2 hs).ne'
  obtain ⟨s1, s2, s3, s4, s5⟩ := f3_slots D T Rs Rc hs' hβ.ne' hα.ne' hΔ.ne'
  have hmS : 0 ≤ f3mS D T Rs Rc := div_nonneg hnS hΔ.le
  have hmC : 0 ≤ f3mC D T Rs Rc := div_nonneg hnC hΔ.le
  have key : TfS T H11 H22 H33 H12 H23 = f3m60 D T Rs Rc * H12
      + f3mB D T Rs Rc * ((D.s - 1) * D.β ^ 2 * H11 - 2 * (D.s - 1) * D.α * D.β * H12
        + (D.s - 1) * D.α ^ 2 * H22 - (D.t - D.s + 1) * D.α * H23 - D.t * H33)
      + f3m43 D T Rs Rc * ((D.s - 1) * D.β * H12 - (D.s - 1) * D.α * H22 + D.t * H23)
      + f3mS D T Rs Rc * (Rs.z11 * H11 + Rs.z22 * H22 + Rs.z33 * H33 + Rs.z12 * H12
        + Rs.z23 * H23)
      + f3mC D T Rs Rc * (Rc.z11 * H11 + Rc.z22 * H22 + Rc.z33 * H33 + Rc.z12 * H12
        + Rc.z23 * H23) := by
    unfold TfS
    simp only [skB] at s5
    linear_combination H11 * s1 + H22 * s2 + H33 * s3 + H12 * s4 + H23 * s5
  rw [key]
  linarith [mul_pos h60 r60, mul_nonneg hB rB, mul_nonneg h43 r43, mul_nonneg hmS rS,
    mul_nonneg hmC rC]

/-! ### The S225 row in the `H`-basis -/

/-- Frame vector `σ0 E0 + σ1 E1 + σ2 E2` times `Δ`, in the basis `v1 v2 v3`. -/
noncomputable def fh1 (d e f σ0 σ1 σ2 : ℝ) : ℝ := e * σ0 - (d + f - 1) * σ1 + e * σ2
noncomputable def fh2 (p q r d e f σ0 σ1 σ2 : ℝ) : ℝ :=
  fL0 q r e f * σ0 + fL1 p r d f * σ1 + fL2 p q d e * σ2
noncomputable def fh3 (p q r σ0 σ1 σ2 : ℝ) : ℝ := -(q - 1) * σ0 + (p + r) * σ1 - (q - 1) * σ2

/-- The row `Δ² * Hf(σ, ρ)`: `sym(σ^ ⊗ ρ^)` in the `H`-slots (`H13` dropped). -/
noncomputable def f3Rs (p q r d e f σ0 σ1 σ2 ρ0 ρ1 ρ2 : ℝ) : ZRow where
  z11 := fh1 d e f σ0 σ1 σ2 * fh1 d e f ρ0 ρ1 ρ2
  z22 := fh2 p q r d e f σ0 σ1 σ2 * fh2 p q r d e f ρ0 ρ1 ρ2
  z33 := fh3 p q r σ0 σ1 σ2 * fh3 p q r ρ0 ρ1 ρ2
  z12 := fh1 d e f σ0 σ1 σ2 * fh2 p q r d e f ρ0 ρ1 ρ2
    + fh2 p q r d e f σ0 σ1 σ2 * fh1 d e f ρ0 ρ1 ρ2
  z23 := fh2 p q r d e f σ0 σ1 σ2 * fh3 p q r ρ0 ρ1 ρ2
    + fh3 p q r σ0 σ1 σ2 * fh2 p q r d e f ρ0 ρ1 ρ2

section vec
variable (E0 E1 E2 v1 v2 v3 : ℝ³) (p q r d e f σ0 σ1 σ2 : ℝ)
  (hv1 : v1 = p • E0 + (q - 1) • E1 + r • E2) (hv2 : v2 = E0 - E2)
  (hv3 : v3 = (d - 1) • E0 + e • E1 + f • E2)

include hv1 hv2 hv3 in
theorem vec_hat :
    fDl p q r d e f • (σ0 • E0 + σ1 • E1 + σ2 • E2) =
      fh1 d e f σ0 σ1 σ2 • v1 + fh2 p q r d e f σ0 σ1 σ2 • v2
        + fh3 p q r σ0 σ1 σ2 • v3 := by
  subst hv1 hv2 hv3; unfold fDl fh1 fh2 fh3 fL0 fL1 fL2; module
end vec

theorem rowS225 {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ}
    (S : SeamFacts x p q r d e f s t α β) (σ0 σ1 σ2 ρ0 ρ1 ρ2 : ℝ)
    (h : 0 ≤ ⟪σ0 • (x 0 - x 1) + σ1 • (x 2 - x 1) + σ2 • (x 6 - x 1),
              ρ0 • (x 0 - x 1) + ρ1 • (x 2 - x 1) + ρ2 • (x 6 - x 1)⟫) :
    0 ≤ (f3Rs p q r d e f σ0 σ1 σ2 ρ0 ρ1 ρ2).z11 * ⟪x 3 - x 2, x 3 - x 2⟫
      + (f3Rs p q r d e f σ0 σ1 σ2 ρ0 ρ1 ρ2).z22 * ⟪x 0 - x 6, x 0 - x 6⟫
      + (f3Rs p q r d e f σ0 σ1 σ2 ρ0 ρ1 ρ2).z33 * ⟪x 5 - x 0, x 5 - x 0⟫
      + (f3Rs p q r d e f σ0 σ1 σ2 ρ0 ρ1 ρ2).z12 * ⟪x 3 - x 2, x 0 - x 6⟫
      + (f3Rs p q r d e f σ0 σ1 σ2 ρ0 ρ1 ρ2).z23 * ⟪x 0 - x 6, x 5 - x 0⟫ := by
  have ta := vec_hat (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) _ _ _ p q r d e f σ0 σ1 σ2
    S.hv1 S.hv2 S.hv3
  have tb := vec_hat (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) _ _ _ p q r d e f ρ0 ρ1 ρ2
    S.hv1 S.hv2 S.hv3
  have k : ⟪fDl p q r d e f • (σ0 • (x 0 - x 1) + σ1 • (x 2 - x 1) + σ2 • (x 6 - x 1)),
      fDl p q r d e f • (ρ0 • (x 0 - x 1) + ρ1 • (x 2 - x 1) + ρ2 • (x 6 - x 1))⟫
      = fDl p q r d e f * fDl p q r d e f *
        ⟪σ0 • (x 0 - x 1) + σ1 • (x 2 - x 1) + σ2 • (x 6 - x 1),
              ρ0 • (x 0 - x 1) + ρ1 • (x 2 - x 1) + ρ2 • (x 6 - x 1)⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  rw [ta, tb, inner_comb] at k
  have hh := mul_nonneg (mul_self_nonneg (fDl p q r d e f)) h
  have e13 : ⟪x 3 - x 2, x 5 - x 0⟫ = 0 := S.h13
  have e31 : ⟪x 5 - x 0, x 3 - x 2⟫ = 0 := by rw [real_inner_comm]; exact e13
  have c21 : ⟪x 0 - x 6, x 3 - x 2⟫ = ⟪x 3 - x 2, x 0 - x 6⟫ := real_inner_comm _ _
  have c32 : ⟪x 5 - x 0, x 0 - x 6⟫ = ⟪x 0 - x 6, x 5 - x 0⟫ := real_inner_comm _ _
  convert hh using 1
  rw [← k]
  simp only [f3Rs]
  rw [e13]
  ring

/-! ### Frame-level assembly -/

noncomputable abbrev yF (x : Fin 7 → ℝ³) := frameY x 1 0 2 6

/-- The S225 row of the frame `x`. -/
noncomputable abbrev f3RsX (x : Fin 7 → ℝ³) : ZRow :=
  f3Rs (yF x 3 0) (yF x 3 1) (yF x 3 2) (yF x 5 0) (yF x 5 1) (yF x 5 2)
    (Minimality.SeamRowC05264.sigS (yF x) 0) (Minimality.SeamRowC05264.sigS (yF x) 1)
    (Minimality.SeamRowC05264.sigS (yF x) 2)
    (Minimality.SeamRowC05264.rhoS (yF x) 0) (Minimality.SeamRowC05264.rhoS (yF x) 1)
    (Minimality.SeamRowC05264.rhoS (yF x) 2)

/-- The landed S225 row as a Gram form: `<E^T E sigma, rho> >= 0` with `E` the frame. -/
def S225Gram (x : Fin 7 → ℝ³) : Prop :=
  0 ≤ ⟪Minimality.SeamRowC05264.sigS (yF x) 0 • (x 0 - x 1)
        + Minimality.SeamRowC05264.sigS (yF x) 1 • (x 2 - x 1)
        + Minimality.SeamRowC05264.sigS (yF x) 2 • (x 6 - x 1),
      Minimality.SeamRowC05264.rhoS (yF x) 0 • (x 0 - x 1)
        + Minimality.SeamRowC05264.rhoS (yF x) 1 • (x 2 - x 1)
        + Minimality.SeamRowC05264.rhoS (yF x) 2 • (x 6 - x 1)⟫

theorem f3_aux {x : Fin 7 → ℝ³} {p q r d e f s t α β F0 F1 a b c : ℝ} {w : ℝ³}
    (S : SeamFacts x p q r d e f s t α β) (hs1 : 1 < s) (hα : 0 < α) (hβ : 0 < β)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫)
    (hC12 : 0 ≤ -F1 * ⟪x 0 - x 1, x 6 - x 1⟫ + (F1 - F0) * ⟪x 2 - x 1, x 6 - x 1⟫)
    (σ0 σ1 σ2 ρ0 ρ1 ρ2 : ℝ)
    (hS : 0 ≤ ⟪σ0 • (x 0 - x 1) + σ1 • (x 2 - x 1) + σ2 • (x 6 - x 1),
              ρ0 • (x 0 - x 1) + ρ1 • (x 2 - x 1) + ρ2 • (x 6 - x 1)⟫)
    (hw : w = a • (x 3 - x 2) + b • (x 0 - x 6) + c • (x 5 - x 0))
    (hL : F3Lits (ofFrame p q r d e f s t β α) (p2T (ofFrame p q r d e f s t β α) a b c)
      (f3Rs p q r d e f σ0 σ1 σ2 ρ0 ρ1 ρ2)
      (zC12 (ofFrame p q r d e f s t β α) F0 F1)) :
    0 < ⟪w, x 3 - x 5⟫ := by
  have eT := seam_inner3 S.h13 hw S.u53
  have key := f3_pos (ofFrame p q r d e f s t β α) _ _ _ hs1 hβ hα hL
    ⟪x 3 - x 2, x 3 - x 2⟫ ⟪x 0 - x 6, x 0 - x 6⟫ ⟪x 5 - x 0, x 5 - x 0⟫ ⟪x 3 - x 2, x 0 - x 6⟫
    ⟪x 0 - x 6, x 5 - x 0⟫ (row60 h60)
    (by simpa only [ofFrame] using row43 S h43)
    (by simpa only [ofFrame] using rowB' S hB)
    (rowS225 S σ0 σ1 σ2 ρ0 ρ1 ρ2 hS) (rowC12 S hC12)
  rw [eT]
  simp only [TfS, p2T, ofFrame] at key
  linarith

theorem f3_f64 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t F0 F1 : ℝ} (hs1 : 1 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h4006 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫)
    (hS225 : S225Gram x)
    (hC12 : 0 ≤ -F1 * ⟪x 0 - x 1, x 6 - x 1⟫ + (F1 - F0) * ⟪x 2 - x 1, x 6 - x 1⟫)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      F3Lits (D53 x s t β α) (p2T (D53 x s t β α) ((D53 x s t β α).dl * β)
        ((D53 x s t β α).dl * (1 - α)) 0) (f3RsX x) (zC12 (D53 x s t β α) F0 F1)) :
    0 < ⟪x 4 - x 6, x 3 - x 5⟫ := by
  obtain ⟨α, β, hα, hβ, hq, S⟩ := star_prep F hO hx3 hb hg h5 h60 h4006
  have hL := lits α β hq
  have := f3_aux S hs1 hα hβ h60 h43 hB hC12 _ _ _ _ _ _ hS225
    (w := (D53 x s t β α).dl • (x 4 - x 6))
    (a := (D53 x s t β α).dl * β) (b := (D53 x s t β α).dl * (1 - α)) (c := 0)
    (by rw [S.u46]; module) hL
  rw [real_inner_smul_left] at this
  exact pos_of_dl hL.1 this

theorem f3_f63 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t F0 F1 : ℝ} (hs1 : 1 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h4006 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫)
    (hS225 : S225Gram x)
    (hC12 : 0 ≤ -F1 * ⟪x 0 - x 1, x 6 - x 1⟫ + (F1 - F0) * ⟪x 2 - x 1, x 6 - x 1⟫)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      F3Lits (D53 x s t β α) (p2T (D53 x s t β α) ((D53 x s t β α).dl * (s * β))
        ((D53 x s t β α).dl * (1 - s * α)) ((D53 x s t β α).dl * t)) (f3RsX x)
        (zC12 (D53 x s t β α) F0 F1)) :
    0 < ⟪x 3 - x 6, x 3 - x 5⟫ := by
  obtain ⟨α, β, hα, hβ, hq, S⟩ := star_prep F hO hx3 hb hg h5 h60 h4006
  have hL := lits α β hq
  have := f3_aux S hs1 hα hβ h60 h43 hB hC12 _ _ _ _ _ _ hS225
    (w := (D53 x s t β α).dl • (x 3 - x 6))
    (a := (D53 x s t β α).dl * (s * β)) (b := (D53 x s t β α).dl * (1 - s * α))
    (c := (D53 x s t β α).dl * t)
    (by rw [S.u36]; module) hL
  rw [real_inner_smul_left] at this
  exact pos_of_dl hL.1 this

/-! ### Satisfiability at an exact shape (s208seamR6C105_011597, one of the 16 `S*`-failing shapes) -/

set_option maxHeartbeats 4000000 in
example :
    let p : ℝ := 11106911176203679301161 / 11133758901300000000000
    let q : ℝ := 9177558808447635430639 / 2226751780260000000000
    let r : ℝ := 7677632447837352222233 / 1590536985900000000000
    let a : ℝ := 958703 / 1000000
    let b : ℝ := 472697 / 200000
    let c : ℝ := 4451513 / 1000000
    let d : ℝ := 1005477 / 1000000
    let e : ℝ := 210349 / 1000000
    let f : ℝ := 10171 / 1000000
    let s : ℝ := 106699 / 100000
    let t : ℝ := 846712625000 / 111337589013
    let β : ℝ := 11133758901300000 / 14704571910098087
    let α : ℝ := 11714165882375000 / 14704571910098087
    let F1 : ℝ := d * r - f * p
    let D := ofFrame p q r d e f s t β α
    let F0 : ℝ := -D.c3
    let DD : ℝ := d * (q + r - 1) + p * (1 - e - f)
    let σ0 : ℝ := a * (d + e + f - 1)
    let σ1 : ℝ := (d + e - 1) * (b + c - 1) - a * f
    let σ2 : ℝ := f * (a + b + c - 1)
    let Rs := f3Rs p q r d e f σ0 σ1 σ2 0 (DD - F1) F1
    let Rc := zC12 D F0 F1
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f ∧ p < d ∧ F0 < F1) ∧
    (F3Lits D (p2T D (D.dl * β) (D.dl * (1 - α)) 0) Rs Rc ∧
     F3Lits D (p2T D (D.dl * (s * β)) (D.dl * (1 - s * α)) (D.dl * t)) Rs Rc) := by
  intro p q r a b c d e f s t β α F1 D F0 DD σ0 σ1 σ2 Rs Rc
  simp only [F3Lits, f3Δ, f3nS, f3nC, f3mB, f3m43, f3m60, f3mS, f3mC, f3h33, f3h23, f3c1, f3c2,
    f3c3, f3Rs, fh1, fh2, fh3, zC12, p2T, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0,
    sdf, sL1, spr, Rs, Rc, D, F0, F1, DD, σ0, σ1, σ2, p, q, r, a, b, c, d, e, f, s, t, β, α]
  norm_num


end Minimality.Seam336
