module

public import CompactDeltoidalHexecontahedron.Region

@[expose] public section

/-!
# No pose in the regions is a passage

The deltoidal hexecontahedron has views where pairs of parallel edges are seen as points of the outline. Near them, the inequalities have no room, and the charts are needed. There are two
kinds, up to symmetry.

* **The view `b₁` with the rotation 1.** Two pairs of edges are pinned. In two of the poses' dimensions one pair stays pinned while the view moves: this is the surface where the
  quaternion is `1 + W₁ e₃ + W₂ e₂`. Near it there is the tube (`InTube`), whose charts measure the distance from the surface. Everything else near `b₁` is in the cap (`InCap`), and
  the boxes of the charts of the cap that are near the surface are in the tube.
* **The view `(1, 0, 0)` with the rotation 1.** The charts use the condition that the mirror `x ↦ -x` doesn't give a larger trace.

The regions of the cover are defined with the same numbers as the domains of the charts, so nothing has to be proved about them. Only these inequalities have room: around `(1, 0, 0)`, the
charts go up to `S = 3 / 32`, and the region has `W₁ ≤ 1 / 16`, `|W₂| ≤ 0.087`, `|a₂|, |a₃| ≤ 1 / 16` and `|a₁| ≤ 1 / 16`, where `16 S² = 9 / 64`; and in the cap, `W₁ / N` is at
most `5 / 256`, and the tube goes up to `5 / 64`.

The mirrors that fix the view are symmetries of the solid, and the regions are symmetric. So the charts are for `W₂ ≥ 0`.
-/

namespace CompactDeltoidalHexecontahedron

open Compact Compact.Field
open scoped Matrix

local notation "φ" => Compact.golden

/-! ### Mirrors -/

/-- The mirror whose normal is parallel to `b₃`. -/
def mirror : Move where
  m := ((⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 1⟩), (⟨1, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩), (⟨-1, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩))
  e := -1
  unit := rfl

/-- The mirror `y ↦ -y`. -/
def mirrorY : Move where
  m := ((⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩))
  e := -1
  unit := rfl

theorem mirror_tie {N W1 W2 h a1 a2 a3 : ℝ} (H : tie.NoPassage N W1 (-W2) h (-a1) (-a2) a3) : tie.NoPassage N W1 W2 h a1 a2 a3 := fun hp => H (by
  have hp := mirror.passage hp
  have s := golden_sq
  have e1 : mirror.mat *ᵥ tie.view N W1 W2 = tie.view N W1 (-W2) := by
    funext i
    fin_cases i <;> simp [mirror, Move.mat, Frame.view, tie, Vec.val, Gold.val, Pt.val, Elt.val, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · linear_combination (3 / 4 * N + 2 * W1 + 17 / 4 * W2) * s
    · linear_combination (-(5 / 4 * N) - 7 * W1 - 7 / 4 * W2) * s
    · linear_combination (-(1 / 2 * N) - 5 * W1 + 5 / 2 * W2) * s
  have e2 : ((mirror.e : ℤ) : ℝ) • mirror.mat *ᵥ tie.rot a1 a2 a3 = tie.rot (-a1) (-a2) a3 := by
    funext i
    fin_cases i <;> simp [mirror, Move.mat, Frame.rot, tie, Vec.val, Gold.val, Pt.val, Elt.val]
    · linear_combination (-(3 / 4 * a1) - 1 / 2 * a2 - 1 / 2 * a3) * s
    · linear_combination (5 / 4 * a1 + a3) * s
    · linear_combination (1 / 2 * a1 - 1 / 2 * a2 + 1 / 2 * a3) * s
  rwa [e1, e2] at hp)

end CompactDeltoidalHexecontahedron

end
