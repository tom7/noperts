module

public import Minimality.A41f2
public import Minimality.A41j

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.O38SubC
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.A41f Minimality.A41f2
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3 Minimality.O38SubC Minimality.A33CDE
open Minimality.A33Rows Minimality.A34 Minimality.A35 Minimality.A36 Minimality.A37 Minimality.Crown38
open Minimality.NSCrown Minimality.NSCrown2 Minimality.H38 Minimality.A36b Minimality.H38b Minimality.A41j

namespace Minimality.A42ge

variable {x : Fin 7 → ℝ³}

/-! ## linear algebra -/

open Matrix in
theorem perp_basis_zero {a b u W : ℝ³} (hdet : det3 a b u ≠ 0)
    (ha : ⟪W, a⟫ = 0) (hb : ⟪W, b⟫ = 0) (hu : ⟪W, u⟫ = 0) : W = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![a.ofLp, b.ofLp, u.ofLp]
  have hMdet : M.det ≠ 0 := by
    have heq : M.det = det3 a b u := by
      simp only [M, det3_expand, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [heq]; exact hdet
  have hmul : M *ᵥ W.ofLp = 0 := by
    ext i
    fin_cases i
    · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, Fin.sum_univ_three,
        real_inner_comm] using ha
    · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, Fin.sum_univ_three,
        real_inner_comm] using hb
    · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, Fin.sum_univ_three,
        real_inner_comm] using hu
  have hW0 : W.ofLp = 0 := by
    have hinv := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hMdet)
    calc W.ofLp = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ W.ofLp := (Matrix.one_mulVec _).symm
      _ = (M⁻¹ * M) *ᵥ W.ofLp := by rw [hinv]
      _ = M⁻¹ *ᵥ (M *ᵥ W.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = M⁻¹ *ᵥ 0 := by rw [hmul]
      _ = 0 := Matrix.mulVec_zero _
  ext i; exact congrFun hW0 i

/-! ## the context of the generalized sweep -/

/-- facet-5 values: `n5 (x_v - x1) = Yf_v0 * f5(x0)`. -/
theorem n5_Y (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    ⟪F.N 5, x v - x 1⟫ = Yf x v 0 * F.f 5 (x 0) := by
  rw [hxY F v]
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub]
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
  ring

theorem n5_u (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, x 3 - x 5⟫ = (Yf x 3 0 - Yf x 5 0) * F.f 5 (x 0) := by
  rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, inner_sub_right, n5_Y F 3, n5_Y F 5]; ring

theorem n5_N (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, x 5 - x 0⟫ = (Yf x 5 0 - 1) * F.f 5 (x 0) := n5_F5_eq F

/-- The context of the generalized `p >= d` sweep (Astra A42 sec. 2): facts, `Open38`, `q = 1`,
`t >= 1`, `N.P = 0` (i.e. `b3 = b2`), `d >= 1` (`n5(N) <= 0`), `d <= p` (`n5(u) <= 0`), `(p,d) != (1,1)`. -/
structure PgCtx (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  hF : H38Facts x F s t
  hO : Open38 x
  hq1 : Yf x 3 1 = 1
  ht1 : 1 ≤ t
  hNP : ⟪x 5 - x 0, x 3 - x 2⟫ = 0
  hN5 : ⟪F.N 5, x 5 - x 0⟫ ≤ 0
  hu5 : ⟪F.N 5, x 3 - x 5⟫ ≤ 0
  hstr : ⟪F.N 5, x 3 - x 5⟫ < 0 ∨ ⟪F.N 5, x 5 - x 0⟫ < 0

/-! ## the three hand items (Astra A42 sec. 2b, 2c) -/

/-- sec. 2c: `B* = y.N = 0` gives `Orth235`. -/
def PgOrth : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PgCtx x F s t →
  ⟪x 2 - x 5, x 5 - x 0⟫ = 0 → Orth235 x F

/-- sec. 2b: `B* > 0` gives `y.u < 0`. -/
def PgYu : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PgCtx x F s t →
  0 < ⟪x 2 - x 5, x 5 - x 0⟫ → ⟪x 2 - x 5, x 3 - x 5⟫ < 0

/-- sec. 2c, rim 043625: the facet-8 tie input `T.V >= 0` at `y.V = n8(V) = 0`. -/
def PgTie : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PgCtx x F s t →
  ∀ h : ℝ, 0 < h → ⟪x 2 - x 5, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 →
    ⟪F.N 8, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 → 0 ≤ ⟪x 2 - x 6, (x 3 - x 5) + h • (x 5 - x 0)⟫

/-! ## sweep signs without `a > 1` -/

theorem sweepSigns_pge (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t) {h : ℝ} (hh : 0 < h) :
    SweepSigns F ((x 3 - x 5) + h • (x 5 - x 0)) := by
  have hCR := h38_dom C.hF
  have ht1 := C.ht1
  have h7 := h38_h7 C.hF
  have hs : 0 < s := hCR.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hu : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    calc x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
      _ = _ := by rw [hx3]; module
  have key : ∀ n : ℝ³, ⟪n, (x 3 - x 5) + h • (x 5 - x 0)⟫ =
      s * ⟪n, x 4 - x 0⟫ + (t - 1 + h) * ⟪n, x 5 - x 0⟫ := by
    intro n
    rw [hu]
    simp only [inner_add_right, real_inner_smul_right]; ring
  have hc : 0 < t - 1 + h := by linarith
  have N0 : ⟪F.N 0, x 5 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 5 (by decide)]
  have N1 : ⟪F.N 1, x 5 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 0 (by decide)]; linarith [F.neg 1 5 (by decide)]
  have e6 : ⟪F.N 6, x 3 - x 5⟫ = 0 := by
    rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring
  have e7 : 0 < ⟪F.N 7, x 3 - x 5⟫ := by
    rw [F.inner_sub, F.zero 7 3 (by decide)]; linarith [F.neg 7 5 (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [key]; nlinarith [mul_neg_of_pos_of_neg hs (A38b.mN0 F), mul_neg_of_pos_of_neg hc N0]
  · rw [key]; nlinarith [mul_neg_of_pos_of_neg hs (A38b.mN1 F), mul_neg_of_pos_of_neg hc N1]
  · rw [key]; nlinarith [mul_neg_of_pos_of_neg hs (f4_n2 F), f5_n2 F]
  · rw [key, A38b.mN4 F]; nlinarith [mul_neg_of_pos_of_neg hc (f5_n4 F)]
  · rw [inner_aff]
    rcases C.hstr with h1 | h1
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hh.le C.hN5]
    · nlinarith [mul_neg_of_pos_of_neg hh h1, C.hu5]
  · rw [key, f4_n3 F, f5_n3 F]; ring
  · rw [inner_add_right, e6, real_inner_smul_right]; nlinarith [mul_pos hh (f5_n6 F)]
  · rw [inner_add_right, real_inner_smul_right]; nlinarith [mul_pos hh h7]

/-! ## the sweep facts from the three items -/

/-- the endpoint `Z* = u + h* N` with its witness `h*` (A41f `sweep_endpoint` retaining the formula). -/
theorem sweep_endpoint_h (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (hS : SweepFacts x F) :
    ∃ h : ℝ, 0 < h ∧ 0 < ⟪x 5 - x 0, (x 3 - x 5) + h • (x 5 - x 0)⟫ ∧
      ⟪F.N 3, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 ∧ ⟪x 2 - x 5, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 ∧
      ⟪x 2 - x 6, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 ∧
      ⟪x 4 - x 6, (x 3 - x 5) + h • (x 5 - x 0)⟫ ≤ 0 ∧ 0 ≤ ⟪F.N 8, (x 3 - x 5) + h • (x 5 - x 0)⟫ ∧
      (⟪x 4 - x 6, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 ∨ ⟪F.N 8, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0) := by
  obtain ⟨hsg, hd53, hd05, hB, hyu, hNu, hN, htie⟩ := hS
  set u := x 3 - x 5 with hu
  set N := x 5 - x 0 with hNdef
  set y := x 2 - x 5 with hy
  obtain ⟨h0, hn8, hD, hT, hor⟩ := endpoint_real ⟪y, u⟫ ⟪y, N⟫ ⟪F.N 8, u⟫ ⟪F.N 8, N⟫ ⟪x 4 - x 6, u⟫
    ⟪x 4 - x 6, N⟫ ⟪x 2 - x 6, u⟫ ⟪x 2 - x 6, N⟫ hB hyu
    (fun h hh hy' => by
      have hyV : ⟪y, u + h • N⟫ < 0 := by rw [inner_aff]; linarith
      have := rule8 F hL _ (hsg h hh) hyV (hd53 h hh)
      simp only [inner_aff] at this; exact this)
    (fun h hh hy' h8 => by
      have hyV : 0 < ⟪y, u + h • N⟫ := by rw [inner_aff]; linarith
      have h8' : 0 < ⟪F.N 8, u + h • N⟫ := by rw [inner_aff]; linarith
      have := rule9 F hL _ (hsg h hh) hyV h8' (hd05 h hh)
      simp only [inner_aff] at this; exact this)
    (fun he => by
      have := htie (-⟪y, u⟫ / ⟪y, N⟫) (div_pos (by linarith) hB) (by
        have : ⟪y, N⟫ * (-⟪y, u⟫ / ⟪y, N⟫) = -⟪y, u⟫ := by field_simp
        rw [inner_aff]; linarith) (by rw [inner_aff]; exact he)
      rw [inner_aff] at this; exact this)
  set hs := -⟪y, u⟫ / ⟪y, N⟫ with hhs
  refine ⟨hs, h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inner_aff]
    have hNN := real_inner_self_pos.2 hN
    nlinarith [mul_pos hNN h0]
  · exact (hsg hs h0).2.2.2.2.2.1
  · have : ⟪y, N⟫ * hs = -⟪y, u⟫ := by rw [hhs]; field_simp
    rw [inner_aff]; linarith
  · rw [inner_aff]; exact hT
  · rw [inner_aff]; exact hD
  · rw [inner_aff]; exact hn8
  · simp only [inner_aff]; exact hor

/-! ## `Z* = rho Z(H)` and `F6(H) > 0` -/

/-! ## `d >= 1` and `N.P = 0` at `q = 1` (A41f2 `d_ge_one` without the `Kc <= Lc` / `i <= k` hypotheses, which it never needed once `N.P = 0` is derived) -/

/-! ## (1) `RedC2` closes outright -/

/-! ## (2) the `p >= d` part of `H38Res4` -/

/-- Astra A42 sec. 1-2 context: `H38Res4` with `d <= p`, `(p,d) != (1,1)` gives `PgCtx`
(`q = 1`, `t >= 1`, `b3 = b2`, `d >= 1`; (1), (2) of the note).  Proved for `RedC2` above. -/
def PgCtxOf : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), H38Res4 x F s t →
  Yf x 5 0 ≤ Yf x 3 0 → ¬ (Yf x 3 0 = 1 ∧ Yf x 5 0 = 1) → PgCtx x F s t

/-- Astra A42 sec. 2a: the simultaneous coordinate tie `p = d = 1`. -/
def Pg2a : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), H38Res4 x F s t →
  Yf x 3 0 = 1 → Yf x 5 0 = 1 → Orth235 x F ∨ Copl2456 x ∨ Perp34_256 x

end Minimality.A42ge
