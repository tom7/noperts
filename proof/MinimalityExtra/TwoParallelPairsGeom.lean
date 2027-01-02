module

public import MinimalityExtra.TwoParallelPairs
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Cut-parallelepiped vertex count and affine box inequalities (Task 43)

Supports `7f/COINCIDENCES.md` §§4–8 and
`TASKS.md#43-exclude-two-parallel-face-pairs`:

1. `vertex_count_ge_eight`: In a cut parallelepiped with `j` strictly removed
   corners and `t ≤ j` vertex-touching incidences, `V = 8 + j - t ≥ 8`, and
   for `0 ≤ t ≤ j ≤ 2` enumerates all six `(j, t)` cases.
2. `box_cut_corner_trichotomy`: At any box corner `(X, Y, Z)`, the seventh cut
   `a * X + b * Y + c * Z ≤ t` strictly retains, touches, or strictly removes
   the corner according to the sign of `t - (a * X + b * Y + c * Z)`.
3. `cut_edge_interior_param`: If one endpoint `p` of a box edge is strictly
   removed (`f p > t`) and the other endpoint `q` is strictly retained
   (`f q < t`), then the cut intersects the open segment `(p, q)` at the
   unique interior parameter `s = (t - f q) / (f p - f q) ∈ (0, 1)`.
-/

namespace MinimalityExtra.TwoParallelPairsGeom

/-- **Vertex count `V = 8 + j - t ≥ 8` for `0 ≤ t ≤ j ≤ 2`:** -/
theorem vertex_count_cases {j t : ℕ} (htj : t ≤ j) (hj2 : j ≤ 2) :
    8 ≤ 8 + j - t ∧
    ((j = 0 ∧ t = 0) ∨ (j = 1 ∧ t = 0) ∨ (j = 1 ∧ t = 1) ∨
     (j = 2 ∧ t = 0) ∨ (j = 2 ∧ t = 1) ∨ (j = 2 ∧ t = 2)) := by
  omega

/-- **Seventh-cut corner trichotomy in affine box coordinates `[0, 1]³`:** -/
theorem box_cut_corner_trichotomy (a b c t X Y Z : ℝ) :
    a * X + b * Y + c * Z < t ∨
    a * X + b * Y + c * Z = t ∨
    t < a * X + b * Y + c * Z :=
  lt_trichotomy _ _

/-- **Unique interior intersection parameter along a cut box edge:**
If an affine cut functional `f(p) = a * p.1 + b * p.2.1 + c * p.2.2` satisfies
`f q < t < f p`, then `s = (t - f q) / (f p - f q)` satisfies `0 < s < 1` and
`f ((1 - s) * q + s * p) = t`! -/
theorem cut_edge_interior_param
    (a b c t : ℝ) (q p : ℝ × ℝ × ℝ)
    (hq : a * q.1 + b * q.2.1 + c * q.2.2 < t)
    (hp : t < a * p.1 + b * p.2.1 + c * p.2.2) :
    let fq := a * q.1 + b * q.2.1 + c * q.2.2
    let fp := a * p.1 + b * p.2.1 + c * p.2.2
    let s := (t - fq) / (fp - fq)
    0 < s ∧ s < 1 ∧
    a * ((1 - s) * q.1 + s * p.1) +
    b * ((1 - s) * q.2.1 + s * p.2.1) +
    c * ((1 - s) * q.2.2 + s * p.2.2) = t := by
  dsimp only
  set fq := a * q.1 + b * q.2.1 + c * q.2.2
  set fp := a * p.1 + b * p.2.1 + c * p.2.2
  have hden : 0 < fp - fq := by linarith
  have hs0 : 0 < (t - fq) / (fp - fq) := div_pos (by linarith) hden
  have hs1 : (t - fq) / (fp - fq) < 1 := (div_lt_one hden).mpr (by linarith)
  refine ⟨hs0, hs1, ?_⟩
  have hlin :
      a * ((1 - (t - fq) / (fp - fq)) * q.1 + (t - fq) / (fp - fq) * p.1) +
      b * ((1 - (t - fq) / (fp - fq)) * q.2.1 + (t - fq) / (fp - fq) * p.2.1) +
      c * ((1 - (t - fq) / (fp - fq)) * q.2.2 + (t - fq) / (fp - fq) * p.2.2) =
      (1 - (t - fq) / (fp - fq)) * fq + (t - fq) / (fp - fq) * fp := by
    dsimp [fq, fp]; ring
  rw [hlin]
  field_simp [hden.ne']
  ring

end MinimalityExtra.TwoParallelPairsGeom
