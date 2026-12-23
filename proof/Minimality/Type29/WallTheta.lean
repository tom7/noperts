module

public import Minimality.Type29.CoreRows
public import Minimality.Type29.WallA185

/-!
# Type 29: Theta-wall on `k < 1` (`WallThetaN`, Astra `A196` §1b, `HT500a`)

With unprojected vectors `B = (s - 1) X + E Y` and `P = Z - X` (scaled by `YY = Y.Y > 0`):
- `N = B.B / YY`, `D = B.P / YY`, `L = P.P / YY`, `x_ = B.Y / YY`, `w = P.Y / YY`

Three linear bounds on the same squared length `N` (under `k < 1`, `b ≤ a t`, `R > 1`, `J > 0`):
- `(3)` moving row (`A.X ≤ 0`):          `N ≥ m D - m E w + I x_ + K`
- `(4)` far + `(O - A).P`:                `N ≤ β D + γ w`
- `(5)` obtuse corner `(X - Q).(Y - Q)`:  `N ≤ (p - J) x_ + p J`

For any `θ ∈ [0, 1]`, taking `(1 - θ) · (4) + θ · (5) - (3)` and using `D ≥ p w`
(`WallGN.CP_nonpos`) yields
`(6)` `d_θ ≥ 0 → W_θ w + X_θ x_ + K_θ ≤ 0`,
contradicting `x_ > 0`, `w > 0`, `x_ + J ≤ w ≤ R x_` under the two-branch closing
comparisons (which strictly generalize `(7)`).

State `WallThetaN` with `θ ∈ [0, 1]` universally quantified (per `HT500a` addendum).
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

namespace Minimality.H29.WallTheta

/-! ## Scalar definitions (`A196` §1a–§1b) -/

def g_of (c k : ℝ) : ℝ := 1 + c - k
noncomputable def eps_of (s : ℝ) : ℝ := 1 / (s - 1)
noncomputable def u_of (c k s : ℝ) : ℝ := g_of c k * eps_of s
noncomputable def C_of (c k s : ℝ) : ℝ := (c - k) * eps_of s
noncomputable def r_of (a h s : ℝ) : ℝ := (a - h) * eps_of s
noncomputable def R_of (a h s : ℝ) : ℝ := r_of a h s / h
noncomputable def E_of (c e k s : ℝ) : ℝ := e / u_of c k s
noncomputable def f_of (c e k : ℝ) : ℝ := e / g_of c k
noncomputable def J_of (c e k s t : ℝ) : ℝ := t - E_of c e k s

noncomputable def m_of (c k s : ℝ) : ℝ := k / C_of c k s

/-! ## `N`-level theorem `WallThetaN` / `wallTheta_of` -/

/-! ## `HT502a`: dropping `k < c`, `R > 1`, `J > 0`, and `b ≤ a t` (`A197` §2b) -/

end Minimality.H29.WallTheta
