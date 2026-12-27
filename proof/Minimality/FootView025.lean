module

public import Minimality.FootView012c

/-!
# Type 24: Gram data of the face `025`
-/

@[expose] public section

namespace Minimality.FootView025

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT
open Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Sym Minimality.T24.Z0
open Minimality.T24.TailCerts Minimality.T24.ResidueRows Minimality.Frame Minimality.RimCell
open Minimality.TailK2Close Minimality.TailR0Cells Minimality.FootView012
open Minimality.CoverOB1 Minimality.FootView012b

noncomputable def A025 (x : Fin 7 → ℝ³) : ℝ := Gm x 1 1 - Gm x 0 1
noncomputable def o5_of (x : Fin 7 → ℝ³) : ℝ := (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2
end Minimality.FootView025
