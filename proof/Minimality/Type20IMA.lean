module

public import Minimality.Type20Bridge
public import Minimality.CaseC18Tests
public import Minimality.SlideE
public import Minimality.CaseC18Step4

@[expose] public section

/-!
# Type 20, item I_MA: the metric special position `O = 0 ∧ L = 0`

In the frame coordinates of `Frame20` the item I_MA is the pair of equations
`(sm tp - sm - tp + 1) a12 - hp km gg = 0` and `km tm (a11 - a12) + (...) a12 = 0`.
Every point set on this locus (that realizes the faces of type 20) is Rupert:
* `D1 = tp km - hp (1 - sm) < 0`: the segment leaf `s05:0162[B^C^]`;
* `D1 > 0`: the line leaf `LCG:01625[CvGv]`;
* `D1 = 0`: the tilted segment leaf `s05:13526[BvCvG^]` (`s0x_seg_rupert_tilt`).
`isRupert_IMA_all` has no hypothesis on `D1`; `isRupert_IMA_R` is the `R`-image (second equation
with `a22`).  `CaseC20Rest` is `CaseC20Special''` without these disjuncts, and
`caseC20Special''_reduce` shows that `CaseC20Special''` reduces to Rupert or `CaseC20Rest`.
-/

section

/-!
# I_MA: facet forms at the two I_MA views, in Frame20 shape coordinates

Facets of type 20 (index `A..H = 0..7`): `A 134, B 025, C 0135, D 345, E 016, F 026, G 146, H 2456`.
Views: `qS = (tp, 0, hp)` (segment `x0 - x5`, `x 0 - x 5 = fvC qS`) and
`qL = (1 - sm, 0, km)` (line of facets C and G).  All facings are polynomial in the shape;
`D1 = tp*km - hp*(1-sm)` decides which of B, F (line) or A, G (segment) has the needed sign.
-/

open Minimality Minimality.CaseC20 Minimality.CaseC09 Minimality.CaseC18 Minimality.H20S Minimality.H21 Finset
open scoped RealInnerProductSpace

namespace Minimality.CaseC20

namespace Frame20
variable {x : Fin 7 → ℝ³} (F : Frame20 x) (FF : S0xFac 8 h20s_S x)

/-- The facing of facet `t` along the view `q`, from its values at `x1, x5, x6` and `δ = ⟪N,e⟫`. -/
lemma facet_val (t : Fin 8) (q : C3) :
    ⟪FF.N t, F.toFrame7.fvC q⟫ = q.x * (FF.f t (x 1) - FF.f t (x 5)) +
      q.y * (FF.f t (x 6) - FF.f t (x 5)) + q.z * ⟪FF.N t, F.e⟫ := by
  rw [F.inner_fvC_right, ← FF.hN, ← FF.hN]

end Frame20
end Minimality.CaseC20
end

section

/-!
# I_MA: the line view `L_CG` is `l * fvC (1 - sm, 0, km)`, and its depth order
-/

open Minimality Minimality.CaseC20 Minimality.CaseC09 Minimality.CaseC18 Minimality.H20S Minimality.H21 Finset
open scoped RealInnerProductSpace

namespace Minimality.CaseC20
namespace Frame20
variable {x : Fin 7 → ℝ³} (F : Frame20 x) (FF : S0xFac 8 h20s_S x)

end Frame20
end Minimality.CaseC20
end

section

/-!
# I_MA: the case D1 > 0 (leaf `LCG:01625[CvGv]`, either orientation)
-/

open Minimality Minimality.CaseC20 Minimality.CaseC09 Minimality.CaseC18 Minimality.H20S Minimality.H21 Finset
open scoped RealInnerProductSpace

namespace Minimality.CaseC20
namespace Frame20
variable {x : Fin 7 → ℝ³} (F : Frame20 x) (FF : S0xFac 8 h20s_S x)

/-- Robust unimodality of the frame depths gives it for the actual depths `⟪x_j, fvC q⟫`. -/
lemma robUni_of_dep {k : ℕ} (c : ZMod k → Fin 7) (q : C3)
    (h : RobUni (fun a => F.dep q (c a))) :
    RobUni (fun a => ⟪x (c a), F.toFrame7.fvC q⟫) := by
  have := robUni_add_const h ⟪x 5, F.toFrame7.fvC q⟫
  convert this using 1
  funext a
  exact F.inner_x_fvC q (c a)

end Frame20
end Minimality.CaseC20
end

section

/-!
# I_MA: assembling the branch D1 > 0
-/

open Minimality Minimality.CaseC20 Minimality.CaseC09 Minimality.CaseC18 Minimality.H20S Minimality.H21 Finset
open scoped RealInnerProductSpace

namespace Minimality.CaseC20
namespace Frame20
variable {x : Fin 7 → ℝ³} (F : Frame20 x) (FF : S0xFac 8 h20s_S x)

end Frame20
end Minimality.CaseC20
end

section

/-!
# I_MA: the branch D1 < 0 (leaf `s05:0162[B^C^]`, view `x 5 - x 0`)
-/

open Minimality Minimality.CaseC20 Minimality.CaseC09 Minimality.CaseC18 Minimality.H20S Minimality.H21 Finset
open scoped RealInnerProductSpace

namespace Minimality.CaseC20
namespace Frame20
variable {x : Fin 7 → ℝ³} (F : Frame20 x)

end Frame20
end Minimality.CaseC20
end

section

/-!
# I_MA: the metric item I_MA is Rupert, away from the special position `D1 = 0`
-/

open Minimality Minimality.CaseC20 Minimality.CaseC09 Minimality.CaseC18 Minimality.H20S Minimality.H21 Finset
open scoped RealInnerProductSpace

namespace Minimality.CaseC20
namespace Frame20
variable {x : Fin 7 → ℝ³} (F : Frame20 x)

end Frame20
end Minimality.CaseC20
end

section

/-!
# I_MA: the special position `D1 = 0`
-/

open Minimality Minimality.CaseC20 Minimality.CaseC09 Minimality.CaseC18 Minimality.H20S Minimality.H21 Finset
open scoped RealInnerProductSpace

namespace Minimality.H20S

end Minimality.H20S

namespace Minimality.CaseC20
namespace Frame20
variable {x : Fin 7 → ℝ³} (F : Frame20 x) (FF : S0xFac 8 h20s_S x)

end Frame20
end Minimality.CaseC20
end

section

/-!
# I_MA: `D1 = 0` assembled, and `isRupert_IMA` for every shape on the I_MA locus
-/

open Minimality Minimality.CaseC20 Minimality.CaseC09 Minimality.CaseC18 Minimality.H20S Minimality.H21 Finset
open scoped RealInnerProductSpace

namespace Minimality.CaseC20
namespace Frame20
variable {x : Fin 7 → ℝ³} (F : Frame20 x)

end Frame20
end Minimality.CaseC20
end

section
open Minimality Minimality.CaseC20 Minimality.CaseC09 Minimality.CaseC18 Minimality.H20S Minimality.H21 Finset
open scoped RealInnerProductSpace
namespace Minimality.CaseC20
namespace Frame20
variable {x : Fin 7 → ℝ³} (F : Frame20 x)

end Frame20
end Minimality.CaseC20
end

namespace Minimality.CaseC20
open Minimality.CaseC09 Minimality.CaseC18

end Minimality.CaseC20
