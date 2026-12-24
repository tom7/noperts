module

public import MainTheorem

/-!
# The definition of locally Rupert solids

Its properties are in `Rupert/Local.lean`. This file imports only `MainTheorem.lean`, so that
`MinimalityExtra.lean` can state results about locally Rupert solids.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- `vs` is *locally Rupert* if it has passages arbitrarily close to the trivial position, where
both copies are turned the same way and nothing moves: For every `ε > 0` there is a passage whose
inner and outer rotations differ by less than `ε` in every entry, and whose offset is shorter than
`ε`. The trivial position itself is never a passage. The conditions are those of `IsRupert`, with
the two bounds added. -/
def IsLocallyRupert (vs : Finset ℝ³) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ inner_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∃ inner_offset : EuclideanSpace ℝ (Fin 2),
    ∃ outer_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    (∀ i j, |(inner_rotation - outer_rotation) i j| < ε) ∧ ‖inner_offset‖ < ε ∧
    let hull := convexHull ℝ (vs : Set ℝ³)
    let inner_shadow := { inner_offset + proj_xy (inner_rotation.toEuclideanLin p) | p ∈ hull }
    let outer_shadow := { proj_xy (outer_rotation.toEuclideanLin p) | p ∈ hull }
    inner_shadow ⊆ interior outer_shadow

end
