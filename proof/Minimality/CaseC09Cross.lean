module

public import Minimality.CaseC09Tests
public import Minimality.HEndFinal
public import Minimality.Octahedron

@[expose] public section

/-!
# Type 09, acute case (c): the depth form of the frame

The Gram entries `a11`, `a12`, `a22` of the two edge vectors `x 3 - x 0`, `x 5 - x 0` of a `Frame09`,
`gg = ⟨e, e⟩`, and the depth form `Frame09.GG` of the metric `diag(A, g)`.  It agrees with the depth
form of the associated frame of seven points (`toFrame7_GG`).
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

section T31
variable {tp hp tm hm sp kp sm km : ℝ}

end T31

section T31A
variable {tp hp tm hm sp kp sm km : ℝ}

end T31A

section T31B
variable {tp hp tm hm sp kp sm km : ℝ}

end T31B

section AM
variable {tp hp tm hm sp kp sm km : ℝ}

end AM

section T32
variable {tp hp tm hm sp kp sm km : ℝ}

end T32

end Minimality.CaseC09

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

namespace Frame09
variable {x : Fin 7 → ℝ³} (F : Frame09 x)

end Frame09

end Minimality.CaseC09

end
