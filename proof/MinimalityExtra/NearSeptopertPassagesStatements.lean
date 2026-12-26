module

public import MinimalityExtra.NearSeptopertM18
public import MinimalityExtra.NearSeptopert
public import MinimalityExtra.NearbyPassages

/-!
# Statements on the passages of the solids near the Septopert

They are proved from checked tables in `NearSeptopertPassages.lean`, and with the kernel only in `CompactSeptopert/Family.lean` and `CompactSeptopertM18/Family.lean`.
-/

@[expose] public section

namespace MinimalityExtra

/-- **Rupert solids with only local passages, next to the Septopert.** Pull the apex `(7, 7, 7)` of the Septopert out along the axis, to
`(7 + h, 7 + h, 7 + h)` with a small `h > 0`. Then the solid is locally Rupert, and all its passages are close to the trivial poses: For every
`ε > 0` they are within `ε` of these poses if `h` is small enough. `PulledSeptopertHasOnlyLocalPassages` has a hypothesis about the fits of the
Septopert instead. -/
def PassagesOfPulledSeptopertShrink : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
    IsLocallyRupert (Finset.univ.image (septopertPulled h)) ∧ HasOnlyPassagesNearSymmetry (septopertPulled h) ε

/-- **All passages near the Septopert are local.** For every `ε > 0` there is a `δ > 0` such that for each set `L` closer to the Septopert than `δ`, all
fits of `L` into its own shadows are within `ε` of the trivial poses of the Septopert. So this holds for all passages of `L`. The solid `L` can have any
number of vertices and need not have a symmetry. If it has the seven vertices of the Septopert, moved a little, then `NopertsNearSeptopert` says
exactly when it has passages. In particular it has some whenever only one vertex is moved, except if this is the apex and it moves
inward along the axis. -/
def PassagesNearSeptopertAreLocal : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ L : Set ℝ³, AreWithin δ (convexHull ℝ (Set.range (septopertPulled 0))) L →
    ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o,
      FitsItself L Ri o Ro → IsNearSymmetryPose (septopertPulled 0) ε Ri Ro

/-- The same for the SeptopertM18. Its exact statement on the solids with seven vertices is `NopertsNearSeptopertM18`. -/
def PassagesNearSeptopertM18AreLocal : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ L : Set ℝ³, AreWithin δ (convexHull ℝ (Set.range (septopertM18Pulled 0))) L →
    ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o,
      FitsItself L Ri o Ro → IsNearSymmetryPose (septopertM18Pulled 0) ε Ri Ro

theorem septopertPulled_eq (i : Fin 7) : septopertPulled 0 (![6, 0, 1, 2, 3, 4, 5] i) =
    ThreefoldNear.m7 6 + (14 : ℝ) • ThreefoldNear.cap (11 / 14) (2 / 7) ThreefoldNear.edgesM7 i := by
  have h : septopertPulled 0 = ThreefoldNear.m7 := by
    funext i; ext j; fin_cases i <;> fin_cases j <;> simp [septopertPulled, ThreefoldNear.m7]
  rw [h, ThreefoldNear.m7_eq]

end MinimalityExtra
