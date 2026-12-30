module

public import Mathlib

@[expose] public section

/-!
# M7 polar center reduction and exact quadratic bounds

Formalizes the center polytope vertices and the two exact quadratic
lower bounds from `7f/POLARS.md` §§4–5:

- `E(R, p, q, x) = (63*R - 51*δ)*δ + (441*R - 21*δ)*x`
- `F(R, p, q) = q + R - (R^2 + p^2 + q^2) - 4*δ/7 + 11*δ^2/49`
  where `δ = 1 - (R + p + q)`.

On the 8-vertex polytope `R ≥ p ≥ q ≥ 0, 1/2 ≤ S ≤ 1, 78*R ≤ 11 + 22*S`,
every unordered pair of vertices `(v, w)` satisfies:
- `3 ≤ 2 * Ep((v+w)/2) - (Ep(v) + Ep(w))/2`
- `67/49 ≤ 2 * Eq80F((v+w)/2) - (Eq80F(v) + Eq80F(w))/2`

Both imply the same lower bounds throughout the entire convex hull of
the 8 vertices via the standard quadratic convex-combination identity.
-/

namespace Nopert7F.M7PolarBounds

/-- The quadratic `E(R, p, q, x)` from `POLARS.md` §4. -/
def E (R p q x : ℝ) : ℝ :=
  let δ := 1 - (R + p + q)
  (63 * R - 51 * δ) * δ + (441 * R - 21 * δ) * x

/-- The foot-condition quadratic `F(R, p, q)` from `POLARS.md` §4. -/
noncomputable def F (R p q : ℝ) : ℝ :=
  let δ := 1 - (R + p + q)
  q + R - (R ^ 2 + p ^ 2 + q ^ 2) - 4 * δ / 7 + 11 * δ ^ 2 / 49

/-- `E(p)` as a function on `ℝ × ℝ × ℝ`. -/
def Ep (v : ℝ × ℝ × ℝ) : ℝ := E v.1 v.2.1 v.2.2 v.2.1

/-- `E(q) - 80 * F` as a function on `ℝ × ℝ × ℝ`. -/
noncomputable def Eq80F (v : ℝ × ℝ × ℝ) : ℝ := E v.1 v.2.1 v.2.2 v.2.2 - 80 * F v.1 v.2.1 v.2.2

/-- Midpoint polar value `2*P((v+w)/2) - (P(v)+P(w))/2`, matching `POLARS.md` §5. -/
noncomputable def polarVal (P : ℝ × ℝ × ℝ → ℝ) (v w : ℝ × ℝ × ℝ) : ℝ :=
  2 * P ((v.1 + w.1) / 2, (v.2.1 + w.2.1) / 2, (v.2.2 + w.2.2) / 2) -
    (P v + P w) / 2

/-- The 8 vertices of the M7 `(R, p, q)` center polytope (`POLARS.md` §5). -/
noncomputable def vert : Fin 8 → ℝ × ℝ × ℝ
  | 0 => (1 / 6, 1 / 6, 1 / 6)
  | 1 => (1 / 3, 1 / 3, 1 / 3)
  | 2 => (1 / 4, 1 / 4, 0)
  | 3 => (11 / 34, 11 / 34, 0)
  | 4 => (11 / 26, 11 / 26, 2 / 13)
  | 5 => (11 / 39, 17 / 156, 17 / 156)
  | 6 => (11 / 26, 15 / 52, 15 / 52)
  | 7 => (11 / 39, 17 / 78, 0)

/-- Exact minimum `3` of `polarVal Ep` on all 64 (36 unordered) vertex pairs. -/
theorem ep_polar_ge_three (i j : Fin 8) :
    (3 : ℝ) ≤ polarVal Ep (vert i) (vert j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [polarVal, Ep, E, vert] <;> norm_num

/-- The minimum `3` is attained at vertex `0 = (1/6, 1/6, 1/6)` with itself. -/
theorem ep_min_attained : polarVal Ep (vert 0) (vert 0) = 3 := by
  simp only [polarVal, Ep, E, vert]; norm_num

/-- Exact minimum `67/49` of `polarVal Eq80F` on all 64 (36 unordered) pairs. -/
theorem eq80f_polar_ge (i j : Fin 8) :
    (67 / 49 : ℝ) ≤ polarVal Eq80F (vert i) (vert j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [polarVal, Eq80F, E, F, vert] <;> norm_num

/-- The minimum `67/49` is attained at vertex `0 = (1/6, 1/6, 1/6)` with itself. -/
theorem eq80f_min_attained : polarVal Eq80F (vert 0) (vert 0) = 67 / 49 := by
  simp only [polarVal, Eq80F, E, F, vert]; norm_num

/-- Every vertex satisfies the defining inequalities of the M7 center polytope. -/
theorem vert_in_polytope (i : Fin 8) :
    let (R, p, q) := vert i
    0 ≤ q ∧ q ≤ p ∧ p ≤ R ∧
      1 / 2 ≤ R + p + q ∧ R + p + q ≤ 1 ∧
      78 * R ≤ 11 + 22 * (R + p + q) := by
  fin_cases i <;> simp only [vert] <;> norm_num

/-- For every interior-chamber center with `r_i ≥ 0` and `S < 1`,
all 10 polar vertex denominators `1 - r · s` are strictly positive. -/
theorem denom_pos_of_center_eq1 {r0 r1 r2 : ℝ}
    (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (hS : r0 + r1 + r2 < 1) :
    0 < 1 - (r0 + r1 - 2 * r2) ∧
    0 < 1 - (r0 - 2 * r1 + r2) ∧
    0 < 1 - (r0 - 2 * r1 - 2 * r2) ∧
    0 < 1 - (-2 * r0 + r1 + r2) ∧
    0 < 1 - (-2 * r0 + r1 - 2 * r2) ∧
    0 < 1 - (-2 * r0 - 2 * r1 + r2) ∧
    0 < 1 - (-2 * r0 - 2 * r1 - 2 * r2) ∧
    0 < 1 - (-(10 / 11) * r0 + r1 + r2) ∧
    0 < 1 - (r0 - (10 / 11) * r1 + r2) ∧
    0 < 1 - (r0 + r1 - (10 / 11) * r2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end Nopert7F.M7PolarBounds
