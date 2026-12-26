module

public import Basic

@[expose] public section

/-!
# The vertices of SeptopertM12

The permutations of (-11, 7, 7), (12, 3, 3), (-5, -5, -5) over 16. The statements about SeptopertM12 use the set `verts`.
-/

namespace SeptopertM12

/-- The seven vertices of SeptopertM12 (the model's rational vertices, denominator 16). -/
def vertexQ : Fin 7 → Fin 3 → ℚ := ![
  ![(-11 / 16 : ℚ), (7 / 16 : ℚ), (7 / 16 : ℚ)],
  ![(7 / 16 : ℚ), (-11 / 16 : ℚ), (7 / 16 : ℚ)],
  ![(7 / 16 : ℚ), (7 / 16 : ℚ), (-11 / 16 : ℚ)],
  ![(3 / 4 : ℚ), (3 / 16 : ℚ), (3 / 16 : ℚ)],
  ![(3 / 16 : ℚ), (3 / 4 : ℚ), (3 / 16 : ℚ)],
  ![(3 / 16 : ℚ), (3 / 16 : ℚ), (3 / 4 : ℚ)],
  ![(-5 / 16 : ℚ), (-5 / 16 : ℚ), (-5 / 16 : ℚ)]]

/-- The vertices of the SeptopertM12. -/
noncomputable def verts : Finset ℝ³ := Finset.univ.image fun i : Fin 7 => toR3 (vertexQ i)

end SeptopertM12

end
