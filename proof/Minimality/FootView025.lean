module

public import Minimality.TailK2Close

/-!
# Type 24: Gram data of the face `025`
-/

@[expose] public section

namespace Minimality.FootView025

open scoped RealInnerProductSpace Matrix
open Finset Minimality
open Minimality.Frame Minimality.RimCell
open Minimality.TailK2Close
open Minimality.CoverOB1

noncomputable def A025 (x : Fin 7 → ℝ³) : ℝ := Gm x 1 1 - Gm x 0 1
noncomputable def o5_of (x : Fin 7 → ℝ³) : ℝ := (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2
end Minimality.FootView025
