module

public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The solids of the family

A solid has seven vertices: the permutations of `(a, b, b)`, those of `(c, d, d)`, and `(e, e, e)`. So the permutations of the coordinates are symmetries of every
solid here. The proofs work for all of them; only the certificates belong to one solid.
-/

namespace CompactSeptopert

/-- A solid of the family, with integer coordinates of size at most `m`. -/
class Solid where
  (a b c d e : Int)
  m : Nat
  /-- The coordinates fit into the digits that the checker uses. -/
  size : (a.natAbs ≤ m ∧ b.natAbs ≤ m ∧ c.natAbs ≤ m ∧ d.natAbs ≤ m ∧ e.natAbs ≤ m) ∧ m ≤ 1048576
  /-- The vertices 0, 1, 2 and 6 are not in a plane. -/
  solid : a ≠ b ∧ a + 2 * b ≠ 3 * e

end CompactSeptopert

end
