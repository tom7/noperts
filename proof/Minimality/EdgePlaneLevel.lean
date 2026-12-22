module

public import Minimality.SplitEdgePlane

/-!
# The level-extremum arch is an Edge-Plane view (up to perturbation)

Job LLEV (Carbon A72 Theorem 1.3(c), the Level-Edge EP Criterion; used as Lemma 2.2 of A75 and A77).
A strict rim `lab : ZMod k → Fin n` of a view `w₀` with `HiddenInTriangles` and a level rim edge
`⟪E_a, w₀⟫ = 0` (`E_i = X_{i+1} - X_i`, `X_i = x (lab i)`), whose other `k - 2` vertices lie strictly on one side
of the level (`0 < ε ⟪X_j - X_a, w₀⟫`, `ε = ±1`; the level pair is the strict shallowest / deepest pair), and whose
interior angles at `X_a`, `X_{a+1}` sum to less than `π` (`det3 E_{a-1} E_{a+1} w₀ < 0`), gives `Gen.EdgePlaneAny x`.

Conventions: `StrictRimN` says every other point is strictly left of every rim edge (ccw rim) in the sense
`0 < det3 E_i (X_m - X_i) w₀`, with `det3 p q w = ⟪p × q, w⟫`; this is Carbon's orientation, so
`det3 E_{a-1} E_{a+1} w₀ < 0` is exactly `sin(φ_a + φ_{a+1}) < 0` for the exterior angles, i.e. the two interior
angles at `X_a`, `X_{a+1}` sum to `< π`.  No sign of the statement had to be changed.

Proof.  Tilt `w_t = w₀ + t v`, `v = -τ E_a`, and take `α = t |E_a|²/2`, `μ = τ`, `s = -s̃ D(t)` with `D(t) = ⟪E_a, w_t⟫`.
The `1/D` of `edgePlaneSpin` cancels, every row becomes a polynomial `rowT` in `t`, and at `t = 0` it equals
`Z_j(w₀) ⟪U, E_i⟫` with `U = ν (E_a × w₀) - m E_a`; rows `(a-1, a)` and `(a+1, a+1)` are exactly `α A_{a-1}` and
`(α + μ D) A_{a+1}`.  The arch condition makes the interval for `(ν, m)` nonempty (`harch_id`), and then
`⟪U, E_i⟫ > 0` for all `i ≠ a` by convexity (`mono_pos`: Cramer identity at `w₀`).
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Minimality.Split.Level

variable {n : ℕ}

theorem zk {k : ℕ} [NeZero k] (hk : 3 ≤ k) : (1 : ZMod k) ≠ 0 ∧ (2 : ZMod k) ≠ 0 := by
  constructor
  · intro h
    have h1 : ((1 : ℕ) : ZMod k) = 0 := by simpa using h
    have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 k).1 h1)
    omega
  · intro h
    have h1 : ((2 : ℕ) : ZMod k) = 0 := by simpa using h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 k).1 h1)
    omega

end Minimality.Split.Level
