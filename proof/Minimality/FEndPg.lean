module

public import Minimality.PgAsm
public import Minimality.A41f2

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.H24K.SAT (OB1)
open Minimality.B17 Minimality.B17S9 Minimality.O38SubC Minimality.A42ge Minimality.A41f Minimality.A41f2
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17S8
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.CoverOB1 Minimality.B17Bridge Minimality.O38Pencil Minimality.A33Rows
open Minimality.H38 Minimality.H38b Minimality.A36b

namespace Minimality.FEndPg

variable {x : Fin 7 → ℝ³}

/-- Open38 from the single sign `B* = (x2-x5).N >= 0` once `N.(x3-x2) = 0`. -/
theorem open38_of_B (hNP : ⟪x 5 - x 0, x 3 - x 2⟫ = 0) (hB : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫) : Open38 x := by
  refine ⟨?_, ?_⟩
  · rw [show x 5 - x 2 = -(x 2 - x 5) by abel, inner_neg_left]; linarith
  · have h := A41f2.inner_nu hNP
    have c := real_inner_comm (x 5 - x 0) (x 3 - x 5)
    linarith

theorem pgCtx_of_fctx (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : A41f2.FCtx x F s t)
    (hB : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫) : PgCtx x F s t := by
  obtain ⟨C, hk, -, hE⟩ := C
  obtain ⟨hq1, ht1, he1, hNP, hK, hL, -⟩ := hE
  have hCR := C.1
  have hr : 1 < Yf x 3 2 := C.2.2.2.2.2.2.2.1
  have ha : 1 < Yf x 4 0 := C.2.2.2.2.2.2.2.2.1
  have hRN := (A11.rn7_of_L1a hCR hr C.2.2.1).1
  have hF := h38_of_crown_gen hCR hRN hr hk
  have hO := open38_of_B hNP hB
  have hN5 : ⟪F.N 5, x 5 - x 0⟫ ≤ 0 := A41f2.d_ge_one F hCR hr hq1 he1 (by linarith) hNP
  have hf5 := F.neg 5 0 (by decide)
  have hs : 0 < s := hCR.2.2.2.2.1
  obtain ⟨c0, -, -⟩ := A38.coords_comb' F hCR
  have hd1 : 1 ≤ Yf x 5 0 := by
    rw [n5_N F] at hN5
    by_contra h; push Not at h
    nlinarith [mul_pos_of_neg_of_neg (sub_neg.2 h) hf5]
  have hpd : 0 < Yf x 3 0 - Yf x 5 0 := by
    nlinarith [mul_pos hs (sub_pos.2 ha), mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hd1)]
  have hu5 : ⟪F.N 5, x 3 - x 5⟫ < 0 := by
    rw [n5_u F]; exact mul_neg_of_pos_of_neg hpd hf5
  exact ⟨hF, hO, hq1, ht1, hNP, hN5, hu5.le, Or.inl hu5⟩

/-- leaf f, `FEnd`: the three strata, modulo the single sign `B* >= 0` (A41 sec. 2a (4)). -/
theorem fend_strata_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : A41f2.FCtx x F s t)
    (hB : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫) : Orth235 x F ∨ Copl2456 x ∨ Perp34_256 x :=
  PgAsm.pge_sweep' F (pgCtx_of_fctx F C hB)

theorem fend_strata (hO : SwOpen38) (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : A41f2.FCtx x F s t) :
    Orth235 x F ∨ Copl2456 x ∨ Perp34_256 x :=
  fend_strata_of F C (hO x F s t C)

theorem fEndEmpty_of_strata (hO : SwOpen38)
    (hS : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), A41f2.FCtx x F s t →
      Orth235 x F ∨ Copl2456 x ∨ Perp34_256 x → False) : A38.FEndEmpty :=
  fun x F s t C hk hres hE => hS x F s t ⟨C, hk, hres, hE⟩ (fend_strata hO F ⟨C, hk, hres, hE⟩)

end Minimality.FEndPg
