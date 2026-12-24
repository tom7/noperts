module

public import MinimalityExtra
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Topology.MetricSpace.Similarity

/-!
# Statements on the Noperts near the SeptopertM18

They are proved in `NearSeptopertM18.lean` from two facts about the SeptopertM18: a shadow fits into a closed shadow only in the trivial poses,
and the solid is rigid to first order at all views that are not degenerate.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped EuclideanGeometry Similar

/-- **The Noperts near the SeptopertM18.** Move the seven vertices of the SeptopertM18, all at once and in any directions, by less than some
`ε > 0`. Then the new solid is not Rupert exactly if two things hold: It still has the symmetry of a triangular pyramid, in the sense of
`SeptopertIsLocallyUnique`, and the three angles between the edges at the apex `w 6` are at least 90 degrees. In the SeptopertM18 they are
right angles. No value of `ε` is given. (A solid close enough to the SeptopertM18 is not flat, so "not Rupert" means that it is a Nopert.) -/
def NopertsNearSeptopertM18 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-18, 9, 9], !₂[9, -18, 9],
      !₂[9, 9, -18], !₂[17, 3, 3], !₂[3, 17, 3],
      !₂[3, 3, 17], !₂[-9, -9, -9]] : Fin 7 → ℝ³) i‖ < ε) →
    (¬ IsRupert (Finset.univ.image w) ↔
      (∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, g (w i) (π k) = g (w j) k) ∧
        Real.pi / 2 ≤ ∠ (w 0) (w 6) (w 1) ∧ Real.pi / 2 ≤ ∠ (w 1) (w 6) (w 2) ∧ Real.pi / 2 ≤ ∠ (w 2) (w 6) (w 0))

/-- A family of solids with a three-fold axis and three mirrors, with three parameters. The apex is `(-9, -9, -9)`. The SeptopertM18 has
`a = -18`, `c = 17`, `d = 3`. -/
noncomputable def septopertM18Family (a c d : ℝ) : Fin 7 → ℝ³ :=
  ![!₂[a, 9, 9], !₂[9, a, 9], !₂[9, 9, a], !₂[c, d, d], !₂[d, c, d], !₂[d, d, c], !₂[-9, -9, -9]]

/-- **A family of Noperts with three parameters.** For all `(a, c, d)` close to `(-18, 17, 3)`, the solid is not Rupert exactly if `a ≤ -18`.
For `a = -18` the angles at the apex are right angles, and for `a < -18` they are obtuse. No two solids of the family are similar, whatever
the order of their vertices. So near the SeptopertM18 there are Noperts with three free parameters, up to similarity. -/
def SeptopertM18FamilyOfNoperts : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    (∀ a c d : ℝ, |a + 18| < ε → |c - 17| < ε → |d - 3| < ε →
      (¬ IsRupert (Finset.univ.image (septopertM18Family a c d)) ↔ a ≤ -18)) ∧
    ∀ a c d a' c' d' : ℝ, |a + 18| < ε → |c - 17| < ε → |d - 3| < ε → |a' + 18| < ε → |c' - 17| < ε → |d' - 3| < ε →
      (∃ σ : Equiv.Perm (Fin 7), septopertM18Family a c d ∼ septopertM18Family a' c' d' ∘ σ) →
      a = a' ∧ c = c' ∧ d = d'

/-- **Rupert solids with only local passages.** Pull the apex of the SeptopertM18 out along the axis by a small `h > 0`. Then the solid is
locally Rupert, and all its passages are close to the trivial poses: For every `ε > 0` they are within `ε` of these poses if `h` is small
enough. `PulledSeptopertM18HasOnlyLocalPassages` has the hypothesis that the shadows of the SeptopertM18 fit into its closed shadows only within
`ε` of the trivial poses. -/
def PassagesOfPulledSeptopertM18Shrink : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
    IsLocallyRupert (Finset.univ.image (septopertM18Pulled h)) ∧ HasOnlyPassagesNearSymmetry (septopertM18Pulled h) ε

end MinimalityExtra
