module

public import Minimality.CaseC09Tests
public import Minimality.HEndFinal
public import Minimality.Octahedron

@[expose] public section

/-!
# Type 09, acute case (c): the three crossing tests

The bridge from frame coordinates to `isRupert_of_tilted_unimodal'`: a rim cycle of the seven
points, tilt tests in frame coordinates (`ST`), and an open depth condition
(`CaseC18.Frame7.rupert_rim`, `rupert_rim4`, `rupert_rim5`, `rupert_rim5p`, at the end).  Then, at the frame's own metric `diag(A, g)`:

* `Frame09.t32M` (`c+ > b-`): the rim `(m2+, xb, xa, m1+)`; needs `A12 < A22`.
* `Frame09.t31`: the folded-plane rims `(v, m1-, xa, m2+)` (`t- < s-`,
  `a+ < c+`), `(v, m2-, xb, m2+)` (`s- < t-`, `a+ < c+`) and `(v, m2-, xb, m2+, m1+)`
  (`s- < t-`, `a+ > c+`); needs `A12 ≤ A11` and `A12 < A22`.
* `Frame09.amM` (row `A^M`): the tests `T1` (at `m2+ xb`) and `T2` (at `m2+ xa`), chosen by
  the sign of `⟨u₁, u₂⟩_G`; no acuteness needed.
* `Frame09.tests09 (hA : A12 < A22) : Tests09 F` and `rupert_or_27_48'`.

At a right angle `A12 = A22` (at `xb`) the rims of `t32M` and of case I-B of `t31` are *not*
unimodal for some `g` (the tie `φ(xa) = φ(xb)` is broken by the tilt in the wrong direction).
-/

namespace Minimality.CaseC09

open Finset Filter
open scoped RealInnerProductSpace Topology
namespace Frame09
variable {x : Fin 7 → ℝ³} (F : Frame09 x)

noncomputable def a11 (_F : Frame09 x) : ℝ := ⟪x 3 - x 0, x 3 - x 0⟫
noncomputable def a12 (_F : Frame09 x) : ℝ := ⟪x 3 - x 0, x 5 - x 0⟫
noncomputable def a22 (_F : Frame09 x) : ℝ := ⟪x 5 - x 0, x 5 - x 0⟫
noncomputable def gg : ℝ := ⟪F.e, F.e⟫

/-- The depth form of the frame. -/
noncomputable def GG (a b : C3) : ℝ := Gf F.a11 F.a12 F.a22 F.gg a b

/-- The depth form of the `Frame7` is that of the type-09 frame. -/
@[simp] lemma toFrame7_GG (a b : C3) : F.toFrame7.GG a b = F.GG a b := rfl

end Frame09

/-! ### The 4-cycle depth condition -/

/-! ### `t31`, case II: `t- < s-`, `a+ < c+` (apex `xa`): the rim `(v, m1-, xa, m2+)` -/

section T31
variable {tp hp tm hm sp kp sm km : ℝ}

end T31

/-! ### `t31`, case I-A: `s- < t-`, `a+ < c+` (apex `xb`): the rim `(v, m2-, xb, m2+)` -/

section T31A
variable {tp hp tm hm sp kp sm km : ℝ}

end T31A

/-! ### `t31`, case I-B: `s- < t-`, `a+ > c+` (apex `xb`): the rim `(v, m2-, xb, m2+, m1+)` -/

section T31B
variable {tp hp tm hm sp kp sm km : ℝ}

end T31B

/-! ### Row `A^M`: the pair at `m2+` -/

section AM
variable {tp hp tm hm sp kp sm km : ℝ}

end AM

/-! ### Eventual depth comparisons -/

/-! ### The 5-cycle depth condition -/

/-! ### The five-pairs depth condition of a five-corner rim -/

/-! ### `t32M`: the edge crossing at `m2+ v` (apex `m2+`) -/

section T32
variable {tp hp tm hm sp kp sm km : ℝ}

end T32

end Minimality.CaseC09

/-! ### The rim bridges, for any frame -/

namespace Minimality.CaseC18

open Finset Filter Minimality.CaseC09
open scoped RealInnerProductSpace Topology

namespace Frame7
variable {x : Fin 7 → ℝ³} (F : Frame7 x)

end Frame7

end Minimality.CaseC18

namespace Minimality.CaseC09

open Finset Filter
open scoped RealInnerProductSpace Topology

/-! ### The frame-level statements -/

namespace Frame09
variable {x : Fin 7 → ℝ³} (F : Frame09 x)

end Frame09

end Minimality.CaseC09

end
