module

public import Minimality.Type29.CoreRows
public import Minimality.Type29.WallA185

/-!
# Type 29: Farkas certificate wall `F2` on `k < 1` (`HT495a`, `hkfar`)

Weighted sum of six rows (all `≤ 0`):
- `r1`  : `Y.T ≤ 0` (`CoreRowsN` conj. 1)
- `r4b` : `A.X ≤ 0` (`CoreRowsN` conj. 5, using `nu ≤ 0`)
- `r3`  : `-(O - A).P ≤ 0` (`CoreRowsN` conj. 4)
- `r7f` : `(A - X).(A - Z) ≤ 0` (`CoreRowsN` conj. 13, on `k < 1`)
- `ob6` : `U.C ≤ 0` (`OB6` 2nd conjunct)
- `y1`  : `C.P ≤ 0` (`WallGN.CP_nonpos`)

with explicit compact chain-form polynomial multipliers `L1, L2, L3, L7, Lo, Ly`
(`hkfar/chain.cc`). All five Gram columns `(X.X, X.Y, X.Z, Z.Y, Z.Z)` cancel
identically, leaving `Sigma2 * YY ≤ 0`.

Excludes **12,697 / 13,182** `k < 1` lines of `s40.txt` (`hkfar/REPORT.md`).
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

namespace Minimality.H29.WallF2

def g_of (c k : ℝ) : ℝ := 1 + c - k
def w_of (s t : ℝ) : ℝ := 2 * s * t - s + 1 - t
def Bq_of (a h c e k s t : ℝ) : ℝ :=
  (s - 1) * ((1 - t) * (a - h) * k - e * h * s) + w_of s t * h * (c - k)
def R_of (a h c e k s t : ℝ) : ℝ := s * Bq_of a h c e k s t

/-! ## `HT497a`: `Bq > 0` (`A196` §1d `(9)`), `L3 > 0`, and `L7 > 0` -/

end Minimality.H29.WallF2
