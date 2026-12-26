module

public import SeptopertFamily.Rules
public import SeptopertFamily.Sound

@[expose] public section

/-!
# No Septopert-family nopert of height below 7

The Septopert family (`SeptopertFamily.familyVerts`): for integers
`x = (x₀, …, x₄)` the 7 points `(x₀, x₁, x₁)`, `(x₁, x₀, x₁)`, `(x₁, x₁, x₀)`,
`(x₂, x₃, x₃)`, `(x₃, x₂, x₃)`, `(x₃, x₃, x₂)`, `(x₄, x₄, x₄)`, of height
`⌈(max x − min x) / 2⌉` (`SeptopertFamily.familyHeight`).

**Theorem** (`SeptopertFamily.not_isNopert_of_familyHeight_lt_seven`): no
member of height below 7 is a nopert. The bound is achieved by the canonical
Septopert (M7), which has a height of 7. So the height of the minimal integral
Septopert is exactly 7.

A translation moves the apex `(x₄, x₄, x₄)` to 0. If it lies between the two
triangles, it is in their hull. Otherwise a reflection and the exchange of the
triangles leave 22,493 members. In 6,524 of them one point lies in the hull of
the others, so at most 6 points span the solid, and every solid with at most 6
points is Rupert. The 15,969 others have a Rupert passage; 266 rules give
passages for all of them. See `SeptopertFamily/Check.lean`. The kernel checks
everything.
-/

namespace SeptopertFamily

/-- Every member has a passage or a point in the hull of the others. -/
theorem check : allA rules 0 codes = true := by decide +kernel

/-- **No nopert in the family with parameters within 12 of each other.** -/
theorem not_isNopert_of_sub_le_twelve (x : Fin 5 → ℤ) (hx : ∀ i j, x i - x j ≤ 12) : ¬ IsNopert (familyVerts x) :=
  not_isNopert_of_check check x hx

/-- **No nopert in the family of height below 7.** -/
theorem not_isNopert_of_familyHeight_lt_seven (x : Fin 5 → ℤ) (hx : familyHeight x < 7) : ¬ IsNopert (familyVerts x) :=
  not_isNopert_of_sub_le_twelve x (sub_le_twelve_of_familyHeight_lt_seven hx)

end SeptopertFamily

end
