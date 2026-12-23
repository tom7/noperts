module

public import MathlibSubset
public import Minimality.Type24HoleReduce
public import Minimality.Type24MerC2C5

@[expose] public section

/-!
# The type-24 hole as one open problem

Companion of nopert229 notes/TYPE24-HOLE-STATEMENT.md.  The open problem (closed 2026-12-18) is stated as `def ... : Prop` (statements, nothing proved).  `Hole24`, `HoleLeaf`,
are defined in Type24HoleReduce.lean.

Markers used in the docstrings:
* [PROVED] kernel-checked here (or a re-export of a tree theorem).
* [OPEN]   the open problem itself or a piece of it: a `def ... : Prop` that nobody can prove yet.
* [CONJECTURE] stronger than what the main theorem needs, supported by data only.

Sections:
1. The open statement as the main theorem needs it (`Open24`, `Open24Rupert`, `Open24RupertS`, `AllRupert24`).
2. Form A, leaf-negation form: `HoleLeaf` (in Type24HoleReduce) and `HoleFull` (adds `Resid24`).
3. Generic / special split: off `OB1` the hole lives on special-position strata.
4. Form B, chamber form: open chambers of the facet arrangement on the view sphere.
5. Form C, corner-frame form `x = c + E ∘ X` (shape `X`, linear map `E`, metric `G = Eᵀ E`), metric-free depths.
6. Form D, quantitative splits: deep-obtuse / near-right corner / cube-corner stratum; fatness from the box lemma.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.RimCell

namespace Minimality.T24.Stmt

/-! ## 1. The open statement -/

/-- [OPEN] **Rupert form** (weaker than `Open24`, exactly sufficient): every hole point is Rupert.  It admits
proofs by any Rupert mechanism (free views, second-order motions, ...), not only by the generic leaves that the
hole already negates. -/
def Open24Rupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ)
    (hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)),
    Hole24 x (mkFac24 fs hh) → IsRupert (univ.image x)

/-- [PROVED] What the main theorem's type-24 case needs: from the Rupert form, a hole point is not a nopert.
(In `Minimality.lean` the type-24 case also has "no face has an admissible view" (`byThm5Faces`) and injectivity of
`x` as hypotheses; an attempt may use them, this statement does not need them.) -/
theorem main_of_open24Rupert (h : Open24Rupert) {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hN : IsNopert (univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False :=
  ((isNopert_iff _).1 hN).2 (h x fs hh hH)

/-! ## 2. Form A: leaf-negation form -/

/-- **`HoleFull`**: `HoleLeaf` and the SAT residual `Resid24`. -/
def HoleFull (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  HoleLeaf x F ∧ Resid24 x

/-- [PROVED] `Hole24 → HoleFull` (the two leading conjuncts of `Hole24`). -/
theorem holeFull_of_hole24 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) : HoleFull x F :=
  ⟨h.1, h.2.1⟩

/-! ## 3. Generic / special split -/

/-! ## 4. `Hole24` = generic leaf negations + `Resid24` + the `Q45` special locus -/

/-! ## 4b. Form B: chamber form (open cells of the facet arrangement on the view sphere) -/

/-- Some `k ≥ 3` silhouette cycle has a view `u` with STRICT facings (pattern `pat`) carrying split rows. -/
def OpenCellSplit {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ (k : ℕ) (_ : NeZero k) (c : ZMod k → Fin 7) (pat : Fin 9 → Bool) (u : ℝ³) (a cc : ZMod k) (σ : ℝ),
    3 ≤ k ∧ Function.Injective c ∧ S0xCycOK s0x_S24 c pat ∧
    (∀ t, (pat t = true → 0 < ⟪F.N t, u⟫) ∧ (pat t = false → ⟪F.N t, u⟫ < 0)) ∧
    cc ≠ a ∧ cc ≠ a + 1 ∧ Split.SplitRows (fun i => x (c i)) u a cc σ

/-- [PROVED] An open-cell split view is a split cell. -/
theorem splitAny_of_openCellSplit {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : OpenCellSplit F) :
    Gen.SplitAny F := by
  obtain ⟨k, hk0, c, pat, u, a, cc, σ, hk, hc, hcyc, hfac, hca, hca1, hrows⟩ := h
  refine ⟨k, hk0, c, pat, u, u, a, cc, σ, hk, hc, hcyc, fun t => ⟨fun ht => Or.inl ((hfac t).1 ht),
    fun ht => Or.inl (neg_pos.2 ((hfac t).2 ht))⟩, hca, hca1, hrows⟩

section Perturb
open Filter Topology

end Perturb

/-! ## 5. Form C: corner frame `x = c + E ∘ X` -/

/-! ## 6. Form D: quantitative splits (hypotheses for different proof styles) -/

end Minimality.T24.Stmt
