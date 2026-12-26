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

open Compact Compact.Field Compact.Local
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

/-! ### The region in a chart -/

/-- The value of a list in a chart. -/
macro "chart_val" : tactic => `(tactic|
  (simp only [Mono.val, sumR, mon, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring))

/-- The first coordinate of a point isn't 0. -/
macro "chart_pos" : tactic => `(tactic| (show ((0 : ℤ) : ℝ) < ((_ : ℕ) : ℝ) * _; push_cast; linarith))

/-- The polynomials of `tubeRegion` say that the pose is in the tube. -/
theorem inTube_of_region {v0 r0 : ℕ} {w1 w2 l1 l2 l3 : List Mono} {x : V5 ℝ} (H : ∀ p ∈ tubeRegion v0 r0 w1 w2 l1 l2 l3, 0 ≤ evR φ x p) (hv : 0 < v0) (hr : 0 < r0) {W1 W2 a1 a2 a3 : ℝ}
    (e : sumR w1 x / v0 = W1 ∧ sumR w2 x / v0 = W2 ∧ sumR l1 x / r0 = a1 ∧ sumR l2 x / r0 = a2 ∧ sumR l3 x / r0 = a3) (h0 : 0 < W1) (h1 : 64 * W1 ≤ 5) (h2 : 0 ≤ W2)
    (hD : 0 < 1 + E2 * (W2 * a2) + E3 * (W1 * a3)) : InTube 1 W1 W2 1 a1 a2 a3 := by
  have hv' : (0 : ℝ) < v0 := by exact_mod_cast hv
  have hr' : (0 : ℝ) < r0 := by exact_mod_cast hr
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  rw [div_eq_iff hv'.ne'] at e1 e2
  rw [div_eq_iff hr'.ne'] at e3 e4 e5
  simp only [tubeRegion, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, evR_append, evR_scale, evR_mulF, sumR_mul, sumR_int, Elt.val, e1, e2, e3, e4, e5] at H
  push_cast at H
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := H
  have c : 0 < 11 * (v0 : ℝ) ^ 3 * r0 := by positivity
  have c' : 0 < (v0 : ℝ) ^ 2 * r0 := by positivity
  refine ⟨one_pos, h0, by linarith, ?_, by simpa using hD, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg h2]
    refine le_of_mul_le_mul_left ?_ hv'
    linarith
  · rw [one_pow, mul_one, abs_le]
    constructor <;> refine le_of_mul_le_mul_left ?_ c <;> simp only [k1, E2, E3] at * <;> linarith
  · rw [mul_one, ← le_div_iff₀' (by norm_num), abs_le]
    constructor <;> refine le_of_mul_le_mul_left ?_ c' <;> simp only [k2, E2, E3] at * <;> linarith
  · rw [mul_one, ← le_div_iff₀' (by norm_num), abs_le]
    constructor <;> refine le_of_mul_le_mul_left ?_ c' <;> simp only [k3, E2, E3] at * <;> linarith

end CompactDeltoidalHexecontahedron

end
