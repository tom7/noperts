module

public import Minimality.A42ge
public import Minimality.GenericCovector
public import Minimality.GenericOrthoFrame
public import Minimality.PgAsm
public import Minimality.PgTie
public import Minimality.G11bN3Close
public import Minimality.SwOpen
public import Minimality.FEndPg
public import Minimality.A48
public import Minimality.A43

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.LexCell Minimality.Split
open Minimality.T24.SAT Minimality.A41f
open Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.O38SubC
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.A41f2
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3 Minimality.A33CDE
open Minimality.A33Rows Minimality.A34 Minimality.A35 Minimality.A36 Minimality.A37 Minimality.Crown38
open Minimality.NSCrown Minimality.NSCrown2 Minimality.H38 Minimality.A36b Minimality.H38b Minimality.A41j
open Minimality.A42ge Minimality.PgAsm Minimality.A42lt

namespace Minimality.A48b

variable {x : Fin 7 → ℝ³}

private theorem s24_sep :
    ∀ i j : Fin 7, j ≠ i → ∃ t : Fin 9, i ∈ s0x_S24 t ∧ j ∉ s0x_S24 t := by decide

/-- `CoreRestDomain` (its `¬ FreeAny`) excludes `SplitAny`. -/
theorem noSplit_of_dom (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    ¬ Gen.SplitAny F :=
  fun h => hCR.2.2.2.1 (Gen.freeAny_of_splitAny F (EdgeViewLink.inj_of_fac24 F) s24_sep h)

/-- the simultaneous tie `p = d = 1` is empty: `pg2a` gives `Orth235`, whose rows give `d < p`. -/
theorem pd11_false (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : H38Res4 x F s t)
    (hp1 : Yf x 3 0 = 1) (hd1 : Yf x 5 0 = 1) : False := by
  have hO := pg2a_orth x F s t h hp1 hd1
  have := (A43.orth235_rows F h.1 h.2.1 hO).2.1
  rw [hp1, hd1] at this
  exact lt_irrefl _ this

/-! ## (3), (4): the glue; the two hand items stay hypotheses -/

/-- `OrthSplitPar` needs no `PgCtx`: `H38Facts`, `Open38` and `Orth235` carry all the A43 inputs
(`orth235_rows`, `hdata`, `rim_u`, `k6_lt`, `orth_basic` take exactly these). -/
def OrthSplitParW : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), H38Facts x F s t →
  Open38 x → Orth235 x F → Gen.SplitAny F ∨ A48.ParEdge x

theorem orthSplitPar_of_W (h : OrthSplitParW) : A48.OrthSplitPar :=
  fun x F s t C hO => h x F s t C.hF C.hO hO

/-- root leaf (c1), no `¬ SplitAny` hypothesis (derived from `CoreRestDomain`), `p = d = 1` handled. -/
theorem c1_leaf' (h2 : A48.N8ZeroSplit) (hW : OrthSplitParW) (hres : A48.ParRes)
    (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : H38Res4 x F s t) (hpd : Yf x 5 0 ≤ Yf x 3 0) : False := by
  by_cases h11 : Yf x 3 0 = 1 ∧ Yf x 5 0 = 1
  · exact pd11_false F h h11.1 h11.2
  · exact A48.c1_leaf h2 (orthSplitPar_of_W hW) hres F h hpd h11
      (noSplit_of_dom F (h38_dom h.1))

/-- root leaf (f), no `¬ SplitAny` hypothesis. -/
theorem f_leaf' (h2 : A48.N8ZeroSplit) (hW : OrthSplitParW) (hres : A48.ParRes)
    (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : A41f2.FCtx x F s t) : False := by
  have C' := FEndPg.pgCtx_of_fctx F C (SwOpen.swOpen38 x F s t C)
  exact A48.pg_false h2 (orthSplitPar_of_W hW) hres F C' (noSplit_of_dom F (h38_dom C'.hF))

/-- root v80 form of leaf (c1). -/
theorem c1_root (h2 : A48.N8ZeroSplit) (hW : OrthSplitParW) (hres : A48.ParRes) :
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), H38Res4 x F s t → Yf x 5 0 ≤ Yf x 3 0 →
      (Orth235 x F ∨ Copl2456 x ∨ Perp34_256 x) → False :=
  fun _ F _ _ h hpd _ => c1_leaf' h2 hW hres F h hpd

/-- root v80 form of leaf (f). -/
theorem f_root (h2 : A48.N8ZeroSplit) (hW : OrthSplitParW) (hres : A48.ParRes) :
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      (A41f2.FCtx x F s t ∧ (Orth235 x F ∨ Copl2456 x ∨ Perp34_256 x)) → False :=
  fun _ F _ _ h => f_leaf' h2 hW hres F h.1

end Minimality.A48b
