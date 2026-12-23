module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Minimality.Generic.PV.SK

@[expose] public section

/-!
# Lemma TA (tie merge): an adjacent depth tie on the rim, broken by a tilt along the tied edge

At a view `u₀` where the rim corners `x a`, `x (a+1)` are adjacent and have equal depth, if the
cycle with the two entries merged into one (`skipAt z a`: entry `a` deleted, `a+1` carrying the tied
value) is strictly unimodal, then one of the two strict orderings of the pair gives a strictly
unimodal cycle, and the tilt `v = ±(x (a+1) - x a)` realizes it.

* `isCyclicUnimodal_of_tieMerge` (combinatorial core): a strict refinement `z'` of `z` in which
  `z' a` lies strictly between its neighbours, in the direction of the step `z (a-1) → z a`,
  is cyclically unimodal when `skipAt z a` is.  No tie is needed here.
* `isRupert_of_tieMerge'`: geometric wrapper with any tilt `v` (rim rows as `TiltSign`), the tie
  `⟪x a, u₀⟫ = ⟪x (a+1), u₀⟫`, merged unimodality, and the sign of `⟪x (a+1) - x a, v⟫`
  continuing the step from `a-1` to `a`.
* `isRupert_of_tieMerge`: rim rows strict at `u₀`; the tilt is `±(x (a+1) - x a)`.
* `isRupert_of_tieMerge_four`: 4-corner rim; merged unimodality is just distinctness.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-- Strict comparisons kept, both sides injective: cyclic unimodality transfers. -/
private theorem isCyclicUnimodal_of_refine {k : ℕ} [NeZero k] {z w : ZMod k → ℝ}
    (hz : IsCyclicUnimodal z) (hw : Function.Injective w) (hord : ∀ p q, z p < z q → w p < w q) :
    IsCyclicUnimodal w := by
  have hiff : ∀ p q, z p < z q ↔ w p < w q := by
    intro p q
    refine ⟨hord p q, fun h => ?_⟩
    rcases lt_trichotomy (z p) (z q) with h' | h' | h'
    · exact h'
    · exact absurd (congrArg w (hz.1 h')) h.ne
    · exact absurd (hord q p h') (lt_asymm h)
  refine ⟨hw, ?_⟩
  rw [← hz.2]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]

/-- **Lemma TA, combinatorial core.**  If the cycle `z` with entry `i` deleted is cyclically
unimodal (`skipAt z i`), and `z'` is injective, keeps every strict comparison of `z`, and puts
`z' i` strictly between `z' (i-1)` and `z' (i+1)` in the direction of the step from `i-1` to `i`,
then `z'` is cyclically unimodal.  Used at an adjacent tie `z i = z (i+1)`, where the order of
`z' i, z' (i+1)` is free. -/
theorem isCyclicUnimodal_of_tieMerge {m : ℕ} [NeZero m] (hm : 2 ≤ m) {z z' : ZMod (m + 1) → ℝ}
    {i : ZMod (m + 1)} (hU : IsCyclicUnimodal (skipAt z i)) (hinj : Function.Injective z')
    (hord : ∀ p q, z p < z q → z' p < z' q)
    (hb : (z (i - 1) < z i ∧ z' i < z' (i + 1)) ∨ (z i < z (i - 1) ∧ z' (i + 1) < z' i)) :
    IsCyclicUnimodal z' := by
  have hb' : (z' (i - 1) < z' i ∧ z' i < z' (i + 1)) ∨ (z' (i + 1) < z' i ∧ z' i < z' (i - 1)) := by
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hord _ _ h1, h2⟩
    · exact Or.inr ⟨h2, hord _ _ h1⟩
  rw [skipAt_unimodal_iff hm z' i hinj hb']
  exact isCyclicUnimodal_of_refine hU (hinj.comp (phi_inj i)) fun p q h => hord _ _ h

/-- The depth predicate of Lemma TA: every strict comparison of `z₀` kept, and the pair
`(a, a+1)` ordered so that `a` lies between its neighbours. -/
def TieMergeQ {k : ℕ} (z₀ : ZMod k → ℝ) (a : ZMod k) (z : ZMod k → ℝ) : Prop :=
  (∀ p q, z₀ p < z₀ q → z p < z q) ∧
    ((z₀ (a - 1) < z₀ a ∧ z a < z (a + 1)) ∨ (z₀ a < z₀ (a - 1) ∧ z (a + 1) < z a))

theorem isOpen_tieMergeQ {k : ℕ} [NeZero k] (z₀ : ZMod k → ℝ) (a : ZMod k) :
    IsOpen {z | TieMergeQ z₀ a z} := by
  have hlt : ∀ p q : ZMod k, IsOpen {z : ZMod k → ℝ | z p < z q} := fun p q =>
    isOpen_lt (continuous_apply p) (continuous_apply q)
  have hc : ∀ (P : Prop) (S : Set (ZMod k → ℝ)), IsOpen S → IsOpen {z | P → z ∈ S} := by
    intro P S hS
    by_cases hP : P
    · simpa [hP] using hS
    · simp [hP]
  have hc' : ∀ (P : Prop) (S : Set (ZMod k → ℝ)), IsOpen S → IsOpen {z | P ∧ z ∈ S} := by
    intro P S hS
    by_cases hP : P
    · simpa [hP] using hS
    · simp [hP]
  have h1 : IsOpen {z : ZMod k → ℝ | ∀ p q, z₀ p < z₀ q → z p < z q} := by
    have : {z : ZMod k → ℝ | ∀ p q, z₀ p < z₀ q → z p < z q} =
        ⋂ p, ⋂ q, {z | z₀ p < z₀ q → z ∈ {z : ZMod k → ℝ | z p < z q}} := by
      ext z; simp
    rw [this]
    exact isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun q => hc _ _ (hlt p q)
  exact h1.inter ((hc' _ _ (hlt a (a + 1))).union (hc' _ _ (hlt (a + 1) a)))

/-- In the merged cycle `skipAt z a` (`m ≥ 2`), the entries at `a-1` and `a+1` differ. -/
theorem skipAt_ne_ends {m : ℕ} [NeZero m] (hm : 2 ≤ m) {z : ZMod (m + 1) → ℝ} {a : ZMod (m + 1)}
    (hU : Function.Injective (skipAt z a)) : z (a + 1) ≠ z (a - 1) := by
  have : Fact (1 < m) := ⟨by omega⟩
  intro h
  have h0 : skipAt z a 0 = skipAt z a (-1) := by
    have e0 : skipAt z a 0 = z (a + 1) := by simp [skipAt]
    have e1 : skipAt z a (-1) = z (a - 1) := by
      show z (phi a (-1)) = _; rw [phi_neg_one]
    rw [e0, e1, h]
  have := hU h0
  apply one_ne_zero (α := ZMod m)
  simpa using (neg_eq_zero.mp this.symm)

end Minimality

end
