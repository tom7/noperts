module

public import Init

/-! Rational arithmetic in the counterexample in Centroid.md.
All the following inequalities use positive integer denominators. -/
@[expose] public section
namespace TriangularDuopyramid.Witness

/-- For t = 1/50, the perpendicular component of the first column
has squared norm 1 + (4/153)^2 / (3 + 1/22500). The second has
squared norm (1 + 1/67500) / (1 + 1/7500). -/
theorem failure :
    (100011 : Nat)^2 * (153^2 * 67501) <
      100000^2 * (153^2 * 67501 + 16 * 22500) ∧
    (99994 : Nat)^2 * (67500 * 7501) <
      100000^2 * (67501 * 7500) ∧
    4 * 100011 + 7 * 99994 > (4+7 : Nat) * 100000 := by
  decide

end TriangularDuopyramid.Witness
