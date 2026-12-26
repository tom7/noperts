module

public import Basic

@[expose] public section

/-!
# The vertices of the Septopert, with integer coordinates

The points (-7, 7, 7), (7, -7, 7), (7, 7, -7), (3, -4, -4), (-4, 3, -4), (-4, -4, 3), (7, 7, 7). The statements about the Septopert use this set.
-/

namespace Septopert

/-- The seven vertices of Septopert with integer coordinates. -/
def intVertexQ : Fin 7 → Fin 3 → ℚ := ![
  ![-7, 7, 7], ![7, -7, 7], ![7, 7, -7], ![3, -4, -4], ![-4, 3, -4], ![-4, -4, 3], ![7, 7, 7]]

/-- The vertex set of Septopert with integer coordinates. -/
noncomputable def intVerts : Finset ℝ³ := Finset.univ.image fun i : Fin 7 => toR3 (intVertexQ i)

/-- The Septopert as used in the main theorem: its integer-coordinate vertex set. -/
noncomputable abbrev septopert : Finset ℝ³ := intVerts

end Septopert

end
