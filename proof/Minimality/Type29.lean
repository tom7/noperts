module
public import Minimality.EdgeView
public import Minimality.Type08Lemmas

@[expose] public section

/-!
# Type 29: the cap

Labels `a, a', b, b', c, c', d = 0, 4, 1, 3, 2, 5, 6`: the octahedron
`O = K − 6` has the opposite pairs `(0, 4)`, `(1, 3)`, `(2, 5)` (`F : OctFacets a a' b b' c c'`),
and `IsCap29 F d` says that the cap `6` lies on the plane `145` (`a'bc'`), strictly beyond `345`
(`a'b'c'`) and strictly beneath the other six faces of `O`.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter


/-! ### The cap -/

/-- The cap `d` (`6`) of a type-29 point set over the octahedron `O` with opposite
pairs `(a, a') = (0, 4)`, `(b, b') = (1, 3)`, `(c, c') = (2, 5)`: on the plane of
`a'bc'` (`145`, which becomes the quadrilateral `1456`), strictly beyond `a'b'c'`
(`345`), strictly beneath the other six faces. -/
structure IsCap29 {a a' b b' c c' : ℝ³} (F : OctFacets a a' b b' c c') (d : ℝ³) : Prop where
  a'bc' : F.a'bc'.f d = 0
  a'b'c' : 0 < F.a'b'c'.f d
  abc : F.abc.f d < 0
  abc' : F.abc'.f d < 0
  ab'c : F.ab'c.f d < 0
  ab'c' : F.ab'c'.f d < 0
  a'bc : F.a'bc.f d < 0
  a'b'c : F.a'b'c.f d < 0





end Minimality

end
