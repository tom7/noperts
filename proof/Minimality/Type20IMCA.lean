module

public import Minimality.Type20Leaf

@[expose] public section

/-!
# Type 20, item I_MC (part A): the I_MC equations and shared generic-leaf tools

The item I_MC is the pair of equations of lines 277 and 280 of `CaseC20Face` (and the `R`-image,
lines 279 and 285).  This module has the named shape quantities of the covering notes (`den`, `Aq`,
`Qq`, ...), the consequences `a12 < a11` of the two equations, the facet normals in frame
coordinates (`Nrm`), the parametrization of I_MC (`Frame20.par`), polynomial depths, and the
`RobUni` helpers and view lemmas used by the generic leaves of the later parts.
-/

open Minimality Minimality.CaseC20 Minimality.CaseC09 Minimality.CaseC18 Minimality.H20S Minimality.H21 Finset
open scoped RealInnerProductSpace

namespace Minimality.CaseC20
namespace IMCT

export Minimality.CaseC20.IVT (nf nf_A nf_B nf_C nf_D nf_E nf_F nf_G nf_H core_a core_b facing_A facing_B facing_C facing_D
  facing_E facing_F facing_G facing_H facing lp_scale facOK fvC_ne_zero leaf_of_view seg_vec dep_neg)

/-! ### Named shape quantities of the COVER.md notation (`t = 1 - tm`) -/
section names
variable (S : Shape20)
end names

variable {x : Fin 7 → ℝ³} (F : Frame20 x)

end IMCT
end Minimality.CaseC20

/-!
# G0a: facet normals of type 20 in frame coordinates (the eight `nrm_*` lemmas)
-/

open Minimality Minimality.CaseC20 Minimality.CaseC09 Minimality.CaseC18 Minimality.H20S Minimality.H21 Finset
open scoped RealInnerProductSpace

namespace Minimality.CaseC20
namespace Frame20
variable {x : Fin 7 → ℝ³} (F : Frame20 x) (FF : S0xFac 8 h20s_S x)

end Frame20
end Minimality.CaseC20

/-!
# G0b: shared tools for the I_MC generic leaves

* `IMC F`: the I_MC pair of equations (lines 277/278/280/282 of `CaseC20Face`).
* `par`: the parametrization `a11 = r hm sm`, `a12 = r den`, `hp gg = r sm c`, `a22 = r B`, `B >= den`.
* `Dd`: `hp * dep = r * Dd` (polynomial depths), `dep_lt` to compare.
* RobUni helpers (negation, scaling, 5-cycle shapes).
* Facing lemmas `seg_pos/neg`, `fpos/fneg`; `line_view`: the line view as `fvC (nu w)`.
-/

open Minimality Minimality.CaseC20 Minimality.CaseC09 Minimality.CaseC18 Minimality.H20S Minimality.H21 Finset
open scoped RealInnerProductSpace

namespace Minimality.H20S

end Minimality.H20S

/-!
# G0c: the I_MC equations, the parametrization, facings and line views
-/

open Minimality Minimality.CaseC20 Minimality.CaseC09 Minimality.CaseC18 Minimality.H20S Minimality.H21 Finset
open scoped RealInnerProductSpace

namespace Minimality.CaseC20
namespace Frame20
variable {x : Fin 7 → ℝ³} (F : Frame20 x) (FF : S0xFac 8 h20s_S x)

end Frame20
end Minimality.CaseC20

namespace Minimality.CaseC20
namespace Frame20
section Imp
variable {x : Fin 7 → ℝ³} {F : Frame20 x} {FF : S0xFac 8 h20s_S x}

end Imp
end Frame20
end Minimality.CaseC20

namespace Minimality.CaseC20
namespace Frame20
variable {x : Fin 7 → ℝ³} (F : Frame20 x) (FF : S0xFac 8 h20s_S x)

end Frame20
end Minimality.CaseC20

/-!
# G0d: small shared facts for the I_MC leaves (positivity of the roofs, `1 - t`, ...)
-/

open Minimality Minimality.CaseC20 Minimality.CaseC09 Minimality.CaseC18 Minimality.H20S Minimality.H21 Finset
open scoped RealInnerProductSpace

namespace Minimality.CaseC20
namespace Frame20
variable {x : Fin 7 → ℝ³} (F : Frame20 x)

end Frame20
end Minimality.CaseC20

