module

public import Minimality.Type24OffOB1Res28
public import Minimality.Type24OffOB1K0S4
public import Minimality.Type24OffOB1IJ64C

/-!
# Type 24 `ResK0K` assembly: named pieces and the first leaves (2026-12-02)

Plan: nopert229 notes/RISK-OFFOB1-1201.md, "RESK0K ASSEMBLY PLAN (2026-12-02)".  Named pieces: `K0DecK` (the K0 decomposition),
`K0RegI` (Regime I; Regime III is `K0RegI (Sym.sym24 F)`), the S2 chords `K0Ch64` ... `K0Ch42`, the open remainder `K0OpenRA`
(right-angle chords 64 / 52), interim remainders `K0CornerI`, `K0TieI`.  Leaves: M1 `k0_s2_chord`, M3 `k0_decK_sym`,
M4 `k0DK_comp_pi24` (proofs by a Haiku agent).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-! ### Named pieces -/

/-- The K0 decomposition of `x6 - x4` along `e45 = x5 - x4` and `N3` (hypothesis `hdecK` of the landed closers). -/
def K0DecK {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
    (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3

/-- Regime I: decomposition, `th6 > 0`, `th2 > 1` (unnormalised).  Regime III := `K0RegI (sym24 F)`. -/
def K0RegI {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  K0DecK F ∧ 0 < ⟪x 6 - x 4, x 5 - x 4⟫ ∧ ‖x 5 - x 4‖ ^ 2 < ⟪x 2 - x 4, x 5 - x 4⟫

/-- Chords of `Q45S2LocusJ0_e5` (orientation as in the landed lemmas / `j64_tie_right`). -/
def K0Ch64 (x : Fin 7 → ℝ³) : Prop := ⟪x 6 - x 4, x 4 - x 0⟫ = 0 ∧ ⟪x 6 - x 4, x 5 - x 0⟫ = 0
def K0Ch52 (x : Fin 7 → ℝ³) : Prop := ⟪x 2 - x 5, x 5 - x 0⟫ = 0 ∧ ⟪x 2 - x 5, x 4 - x 0⟫ = 0

/-- **The open remainder** of `ResK0K` (OPEN): `kJ = 0` and a right-angle chord 64 or 52. -/
def K0OpenRA (x : Fin 7 → ℝ³) : Prop :=
  det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 ∧
    ((K0Ch64 x ∧ ⟪x 0 - x 4, x 3 - x 4⟫ = 0) ∨ (K0Ch52 x ∧ ⟪x 0 - x 5, x 3 - x 5⟫ = 0))

/-! ### Leaves -/

/-- M4 `Delta_K` is pi24-invariant on `K0`. -/
theorem k0DK_comp_pi24 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) :
    k0DK (x ∘ Sym.pi24) = k0DK x := by
  rw [k0_R1' F hkJ]
  unfold k0DK
  simp only [Sym.oblX0_comp_pi24, Sym.oblX2_comp_pi24, Sym.pi24_4, Sym.pi24_5]

end Minimality.T24.OSpec
