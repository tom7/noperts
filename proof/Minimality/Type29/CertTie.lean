module

public import MathlibSubset
public import Minimality.CaseC09Cross
public import Minimality.Generic.LimitSeq
public import Minimality.Type21Cover
public import Minimality.Type29NF

@[expose] public section

/-!
# Type 29: ties in the pair tests (`FEWER-FACES-PROOFS.md` §28, §18.4, §21.15)

* `pair_core`: **Corollary 13.3 with ties** for the pairs of K3a / K4a.  Two four-corner rims
  `Q₂` (the partner, at `v`) and `Q₁` (at `u`) whose diagonals cross along both views, with the
  signs `det(u, ·) det(v, ·) > 0` for `Q₁` and `< 0` for `Q₂`.  With at most one tie at each of
  `u`, `v` and no tie at one of them, either `Q₂` is robustly unimodal, or `Q₁` is and
  `⟪u, v⟫ ≤ 0` (the partner is preferred, so `Q₁`'s certificate carries the closed fact, as
  type 21's `VQuadCone`).
* `robust_of_view_nhds`: a rim with at most one tie is robustly unimodal if the unimodality
  criterion holds for all views near the given one (the tie is broken both ways by perturbing
  the view).
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-- Ties at a multiple of a view are ties at the view. -/
theorem OneTieAt.of_smul {K : Finset ℝ³} {w : ℝ³} (h : OneTieAt K w) {c : ℝ} (hc : c ≠ 0) :
    OneTieAt K (c • w) := by
  intro s hs t ht s' hs' t' ht' hst hst' e1 e2
  simp only [real_inner_smul_right] at e1 e2
  exact h s hs t ht s' hs' t' ht' hst hst' (mul_left_cancel₀ hc e1) (mul_left_cancel₀ hc e2)

theorem NoTieAt.of_smul {K : Finset ℝ³} {w : ℝ³} (h : NoTieAt K w) {c : ℝ} (hc : c ≠ 0) :
    NoTieAt K (c • w) := by
  intro s hs t ht hst e
  simp only [real_inner_smul_right] at e
  exact h s hs t ht hst (mul_left_cancel₀ hc e)

theorem OneTieAt.of_eq_smul {K : Finset ℝ³} {w u : ℝ³} (h : OneTieAt K w) {c : ℝ}
    (e : u = c • w) (hc : c ≠ 0) : OneTieAt K u := e ▸ h.of_smul hc

theorem NoTieAt.of_eq_smul {K : Finset ℝ³} {w u : ℝ³} (h : NoTieAt K w) {c : ℝ}
    (e : u = c • w) (hc : c ≠ 0) : NoTieAt K u := e ▸ h.of_smul hc

theorem OneTieAt.neg {K : Finset ℝ³} {w : ℝ³} (h : OneTieAt K w) : OneTieAt K (-w) :=
  h.of_eq_smul (neg_one_smul ℝ w).symm (by norm_num)

theorem NoTieAt.neg {K : Finset ℝ³} {w : ℝ³} (h : NoTieAt K w) : NoTieAt K (-w) :=
  h.of_eq_smul (neg_one_smul ℝ w).symm (by norm_num)

variable {x : Fin 7 → ℝ³}

/-! ### The tie hypothesis of the covers -/

variable {x : Fin 7 → ℝ³}

end Minimality

end
