module

public import MainTheorem
public import Mathlib.Topology.MetricSpace.Similarity

/-!
# Statement on the Noperts near the Chipped M18

It is proved in `ChippedNoperts.lean` from three facts about the Chipped M18.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped Similar

/-- **A family of solids with 19 vertices, with a three-fold axis and three mirrors.** The apex is the origin, and the three edges at the apex have the
directions `(a, 2, 2)`, `(2, a, 2)`, `(2, 2, a)`. A point has the coordinates `X`, `Y`, `H` if it is `X (a, 2, 2) + Y (2, a, 2) + H (2, 2, a)`. The solid
is a triangular pyramid with a flat triangle at the bottom, and each of its three ends is cut off (a "chip"). In these coordinates, and up to
permutations of `X`, `Y`, `H`, its 13 faces lie in the planes
* `H = 0` (the three faces at the apex);
* the plane through `(1, 0, 0)`, `(0, 1, 0)` and `(x, x, z)`;
* the plane through `(1 + τ, 0, 0)`, `(x, z, x)` and `(x, x, z)`;
* `X + ν (Y + H) = N` (the chip);
* the plane through `(x, x, z)`, `(x, z, x)` and `(z, x, x)` (the bottom).

So the family has the six parameters `a`, `x`, `z`, `τ`, `ν`, `N`. The number `a` gives the angles at the apex: they are right angles for `a = -1`, and
obtuse for `a < -1`. For `a = -1`, `x = 64/81`, `z = 22/81`, `τ = 0`, `ν = 1/7`, `N = 53/54` the solid is the Chipped M18, up to its size and
position. -/
noncomputable def chippedM18Family (a x z τ ν N : ℝ) : Fin 19 → ℝ³ :=
  let y := (1 - N) / (1 - ν)
  let s := (x + z) * (1 + τ - N) / (1 + τ - x - (x + z) * ν)
  let h := z * (N - ν * s + s - 1) / (z - 1 + 2 * x)
  let q := N - ν * s
  let P : ℝ → ℝ → ℝ → ℝ³ := fun X Y H => X • !₂[a, 2, 2] + Y • !₂[2, a, 2] + H • !₂[2, 2, a]
  ![P N 0 0, P (1 - y) y 0, P (1 - y) 0 y, P q (s - h) h, P q h (s - h), P 0 0 0, P x x z, P x z x, P (s - h) q h, P (s - h) h q,
    P y (1 - y) 0, P y 0 (1 - y), P 0 N 0, P 0 0 N, P 0 (1 - y) y, P 0 y (1 - y), P h q (s - h), P h (s - h) q, P z x x]

/-- **Noperts with six parameters near the Chipped M18.** For all values of the six parameters close to those of the Chipped M18, the solid is not Rupert
exactly if the angles at the apex are at least 90 degrees, that is, if `a ≤ -1`. No value of `ε` is given. No two of the solids that differ only in the
depth `N` of the chips are similar, whatever the order of their vertices. (A solid of the family close to the Chipped M18 is not flat, so "not Rupert"
means that it is a Nopert.)

This is proved from three tables (`ChippedNear.chippedM18FamilyOfNoperts_of_tables`), which show that the Chipped M18 fits into itself, contact allowed, only
by its symmetries (`ChippedNear.FitsOnlyTrivially`). -/
def ChippedM18FamilyOfNoperts : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    (∀ a x z τ ν N : ℝ, |a + 1| < ε → |x - 64 / 81| < ε → |z - 22 / 81| < ε → |τ| < ε → |ν - 1 / 7| < ε → |N - 53 / 54| < ε →
      ¬ Coplanar ℝ ((Finset.univ.image (chippedM18Family a x z τ ν N) : Finset ℝ³) : Set ℝ³) ∧
      (¬ IsRupert (Finset.univ.image (chippedM18Family a x z τ ν N)) ↔ a ≤ -1)) ∧
    ∀ N N' : ℝ, |N - 53 / 54| < ε → |N' - 53 / 54| < ε →
      (∃ σ : Equiv.Perm (Fin 19), chippedM18Family (-1) (64 / 81) (22 / 81) 0 (1 / 7) N ∼ chippedM18Family (-1) (64 / 81) (22 / 81) 0 (1 / 7) N' ∘ σ) →
      N = N'

end MinimalityExtra
