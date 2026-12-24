module

public import MathlibSubset
public import Minimality.A581
public import Minimality.A70

@[expose] public section

set_option autoImplicit false

/-!
# A80: small lemmas for the rim `rim6` = `1-2-5-3-4-6` and for lex triples
-/

namespace Minimality.A80

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70

variable {x : Fin 7 → ℝ³}

theorem lex_cong {a b c a' b' c' : ℝ} (h : LexPos3 a b c) (ha : a = a') (hb : b = b') (hc : c = c') :
    LexPos3 a' b' c' := by subst ha hb hc; exact h

theorem det3_z (e u : ℝ³) : det3 e u 0 = 0 := by simp only [det3_expand, PiLp.zero_apply]; ring

theorem a80s0 : rim6 (0 + 1) = 2 := by decide
theorem a80s3 : rim6 (3 + 1) = 4 := by decide
theorem a80r0 : rim6 0 = 1 := by decide
theorem a80r3 : rim6 3 = 3 := by decide

end Minimality.A80
