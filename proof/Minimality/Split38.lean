module

public import Minimality.A42lt
public import Minimality.A43
public import Minimality.PltALt1
public import Minimality.Lem256

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3 Minimality.O38SubC Minimality.A33CDE
open Minimality.A33Rows Minimality.A34 Minimality.A35 Minimality.A36 Minimality.A37 Minimality.Crown38
open Minimality.NSCrown Minimality.NSCrown2 Minimality.H38 Minimality.A36b Minimality.H38b
open Minimality.A41j
open Filter Topology

open Minimality.A42lt

namespace Minimality.Split38

variable {x : Fin 7 → ℝ³}

/-- The `p < d` leftover of the (38) residue after `A42lt`, `PltALt1`, `Lem256`, `A43` (Astra A42 1b; A44 calls it the
region of `StrictMix44`). -/
def PltLeft (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  H38Facts x F s t ∧ Open38 x ∧ Yf x 3 0 < Yf x 5 0 ∧
    RedA x ∧ Yf x 4 0 < 1 ∧ 0 ≤ ⟪F.N 8, x 2 - x 0⟫ ∧ 1 < D4H x ∧ 0 < Fv F 3 (Hh x)

/-- The (38) residue `H38Res4` splits into its `d <= p` half and the `p < d` leftover `PltLeft`. -/
theorem h38Res4_false (hge : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      H38Res4 x F s t → Yf x 5 0 ≤ Yf x 3 0 → False)
    (hlt : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PltLeft x F s t → False)
    (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) (h : H38Res4 x F s t) : False := by
  rcases lt_or_ge (Yf x 3 0) (Yf x 5 0) with hpd | hpd
  · rcases h38Res4_plt' F (PltALt1.pltALt1 F) (Lem256.lem256 F) h hpd with hOr | ⟨hA, ha, hJ, hD, h3⟩
    · exact A43.orth235_ple_false F h.1 h.2.1 hOr hpd.le
    · exact hlt x F s t ⟨h.1, h.2.1, hpd, hA, ha, hJ, hD, h3⟩
  · exact hge x F s t h hpd

end Minimality.Split38
