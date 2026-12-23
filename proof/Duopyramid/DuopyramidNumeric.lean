module

public import Duopyramid.DuopyramidCover
public import Duopyramid.DuopyramidOrbit

/-! The numerical cover. For each sorted pair of mask triples with
nine allowed entries, reach a representative by the indicated symmetries.
All representatives with nonzero axis determinant satisfy the full
real-parameter rank inequality in the strict plane ordering. -/
@[expose] public section
namespace TriangularDuopyramid.Packed

theorem numeric_cover {a b i j : ℕ} (ha : Enum.Rows i a) (hb : Enum.Rows j b)
    (total : i+j = 3) :
    ∃ t u, Enum.Reach a b t u ∧
      (Enum.det (Enum.encode t u) = 0 ∨ Good (Enum.encode t u)) :=
  Enum.reduce covered ha hb total

end TriangularDuopyramid.Packed
