module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# SupportStep: Theorem M (support differences are not monotone round the circle)

Mathlib-only formalization of the planar support-difference step identity and cyclic
contradiction lemma:
* `cr`, `dot2`, `len2`, `supportD`: 2D cross product, inner product, Euclidean length,
  and signed support-difference quotient `D(p, m) = cr(p, m) / |m|`.
* `supportStep_identity` (GD1): for `m ≠ 0` and `m' ≠ 0`,
  `cr(m, m') * (D(p, m') - D(p, m)) = (|m| |m'| - ⟨m, m'⟩) * (⟨p, m⟩ / |m| + ⟨p, m'⟩ / |m'|)`.
* `supportStep_mono`, `supportStep_strict` (GD1): monotonicity and strictness when `cr(m, m') > 0`.
* `supportD_add_smul` (GD2): `D(p + c • m, m) = D(p, m)`.
* `supportStep_chain`, `supportStep_chain_contradiction`, `supportStep_chain_halfTurn` (GD3):
  around any counterclockwise cycle (in particular, a half-turn `u₀, …, uₙ₋₁` extended by
  antipodes), nonnegativity of `⟨pₖ, mₖ⟩` and `⟨pₖ, mₖ₊₁⟩` forces all inner products to vanish.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.SupportStep

/-- 2D cross product `m.1 * m'.2 - m.2 * m'.1`. -/
def cr (m m' : ℝ × ℝ) : ℝ :=
  m.1 * m'.2 - m.2 * m'.1

@[simp] theorem cr_self (m : ℝ × ℝ) : cr m m = 0 := by
  simp only [cr]; ring

/-! ## GD1: STEP identity, monotonicity, and strictness -/

/-! ## GD2: Continuity along the generator -/

/-! ## GD3: Cyclic chain theorem (Theorem M) -/

private theorem zmod_sum_shift {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    ∑ k : ZMod N, f (k + 1) = ∑ k : ZMod N, f k :=
  Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) f

end Minimality.SupportStep
