module

public import Minimality.ZModLemmas
public import Minimality.CaseC18Tests
public import Minimality.RobustAxis
public import Minimality.Type02Frame

@[expose] public section

/-! # sp02 Lean, group FN (iv)(a): `right_V12_pf` (both far edges vertical, doubles 6, 4, 1 over F1 = (5,3,0,2)).

Covectors of the sides of `F1` against the screen tilt `w = (vx, vz)`:
`a = l vx - vz`, `b = k vx + vz`, `c = -k(1-tp) vx + tp vz`, `d = -l(1-tm) vx - tm vz`.
Rims (all with `a < 0 < c`): A `(b<0, d<0)` rim `0,2,6,4,1`; B `(b>0, d<0)` rim `2,6,4,3,0`;
C `(b<0, d>0)` rim `2,5,6,4,1,0`.  (The other cells of the paper's table never occur for the tilts of the tree.) -/

namespace Minimality.CaseC18
open Finset Filter Minimality.CaseC09
open scoped RealInnerProductSpace Topology

namespace Frame02
variable {x : Fin 7 → ℝ³}

section rows
variable (tp tm k l vx vz : ℝ) (ha1 : 0 < tp) (ha3 : 0 < tm) (hk : 0 < k) (hl : 0 < l)
  (a1 : 0 < 1 - tp) (a3 : 0 < 1 - tm)
  (pa : 0 < vz - l * vx) (pc : 0 < tp * vz - k * (1 - tp) * vx)

/-- the tie-row hint products and the four screen areas -/
macro "v12hints" pb:term "," pd:term : tactic => `(tactic| (
  have hU1 : 0 < k * tm * (1 - tp) + l * tp * (1 - tm) := by positivity
  have hU2 : 0 < l * (1 - tm) := by positivity
  have hU3 : 0 < (k + l) * (1 - tm) * (1 - tp) := by positivity
  have hU4 : 0 < k * (1 - tp) := by positivity
  have f1 := mul_pos ha1 pa; have f2 := mul_pos a1 pa; have f3 := mul_pos ha3 pa; have f4 := mul_pos a3 pa
  have f5 := mul_pos (mul_pos ha1 a1) pa; have f6 := mul_pos (mul_pos ha3 a3) pa; have f7 := mul_pos (mul_pos ha1 a3) pa
  have g1 := mul_pos ha1 $pb; have g2 := mul_pos a1 $pb; have g3 := mul_pos ha3 $pb; have g4 := mul_pos a3 $pb
  have g5 := mul_pos (mul_pos ha1 a1) $pb; have g6 := mul_pos (mul_pos ha3 a3) $pb; have g7 := mul_pos (mul_pos ha1 a3) $pb
  have h1 := mul_pos ha1 pc; have h2 := mul_pos a1 pc; have h3 := mul_pos ha3 pc; have h4 := mul_pos a3 pc
  have i1 := mul_pos ha1 $pd; have i2 := mul_pos a1 $pd; have i3 := mul_pos ha3 $pd; have i4 := mul_pos a3 $pd))

end rows

variable (F : Frame02 x)

end Frame02

/-! ### The pure-real part: existence of a good tilt -/

/-! ### The frame level -/

namespace Frame02
variable {x : Fin 7 → ℝ³} (F : Frame02 x)

end Frame02
end Minimality.CaseC18
