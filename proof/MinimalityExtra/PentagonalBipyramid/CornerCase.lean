module

public import MinimalityExtra.PentagonalBipyramid.CornerInside
public import MinimalityExtra.PentagonalBipyramid.CornerBeyond
public import MinimalityExtra.PentagonalBipyramid.CornerBeyondNoSolution

@[expose] public section

/-!
# The corner case

Outside the region of the first witness, a shape with the corner of the polygon of the views strictly inside the far wall is thin
(`LowFGap.near_of_class`, from a cover by boxes), and thin shapes are Rupert (`lowFCorner_near'`).
-/

open Finset MinimalityExtra

namespace MinimalityExtra.PentagonalBipyramid

namespace LowFGap

/-- **The case `Nums.LowFCorner`, from `Nums.FarRow` for the shapes with the corner on the far wall or beyond it.** -/
theorem lowFCorner_of_far
    (far : ∀ N : Nums, N.Label → N.LowFCorner → N.CornerLeft → ¬ N.SqueezeWindow →
      (N.b * (1 - N.f) + N.d * (N.m - N.a)) * (N.b * N.J - (1 - N.c)) + (N.i * N.b - N.d) * (N.b * N.k + (N.a - N.m) * (1 - N.c)) ≤ 0 → N.FarRow) :
    JLeafAT Nums.LowFCorner :=
  lowFCorner_of_left fun y U V N R L ⟨p0, p1, p2, p3, p4, p5, F, C⟩ => Classical.byContradiction fun hR => by
    have W : ¬ N.SqueezeWindow := fun W => hR (Loc.rup (J_squeezed R L (squeezed_of_witness L F C.1 W)))
    rcases le_or_gt ((N.b * (1 - N.f) + N.d * (N.m - N.a)) * (N.b * N.J - (1 - N.c)) + (N.i * N.b - N.d) * (N.b * N.k + (N.a - N.m) * (1 - N.c))) 0 with I | I
    · exact hR (Loc.rup (J_beyond R L (beyond_of_witness_le L F I (far N L F C W I))))
    · exact hR (lowFCorner_near' R L F (near_of_class L F C W I))

end LowFGap

end MinimalityExtra.PentagonalBipyramid

/-! ## The result -/

namespace MinimalityExtra.PentagonalBipyramid

/-- **The corner case.** All solids of the main class with `Nums.LowFCorner` are Rupert. -/
theorem lowFCorner : JLeafAT Nums.LowFCorner :=
  LowFGap.lowFCorner_of_far fun _ L F C S B => farRow_of_no_facts caseOneFacts_empty L F C S B

end MinimalityExtra.PentagonalBipyramid
