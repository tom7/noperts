module

public import Minimality.Type29.CoreRows
public import Minimality.Type29.WallA185
public import Minimality.Type29.BranchK1

/-!
# Type 29: Farkas certificate wall `F1` on `k ≥ 1` (`HT495a`, `hkfar`)

Weighted sum of five rows (all `≤ 0`):
- `r1`  : `Y.T ≤ 0` (`CoreRowsN` conj. 1)
- `r4b` : `A.X ≤ 0` (`CoreRowsN` conj. 5, using `nu ≤ 0`)
- `r7k` : `F.F ≤ k F.P` (`CoreRowsN` conj. 14, on `1 ≤ k`)
- `ob6` : `U.C ≤ 0` (`OB6` 2nd conjunct)
- `y1`  : `C.P ≤ 0` (`WallGN.CP_nonpos`)

with explicit polynomial multipliers `L1, L2, L7, Lo, Ly`.
The weighted sum cancels all four Gram entries `(X.X, X.Y, X.Z, Z.Y)` identically,
leaving `Sigma1 * YY ≤ 0`.

Excludes **1,485 / 1,485** `k ≥ 1` lines of `s40.txt` (`hkfar/REPORT.md`).
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.WallF1

def g_of (c k : ℝ) : ℝ := 1 + c - k
def w_of (s t : ℝ) : ℝ := 2 * s * t - s + 1 - t
def Bq_of (a h c e k s t : ℝ) : ℝ :=
  (s - 1) * ((1 - t) * (a - h) * k - e * h * s) + w_of s t * h * (c - k)
def R_of (a h c e k s t : ℝ) : ℝ := s * Bq_of a h c e k s t

/-! ## `HT497a`: `Bq > 0` (`A196` §1d `(9)`), `L7 > 0`, and dropping `b ≤ a t` on `F1` -/

end Minimality.H29.WallF1
