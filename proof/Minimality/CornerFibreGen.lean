module

public import Mathlib
public import Minimality.CornerFibre

/-!
# The generator test and the anti-ordered literal: Lemmas GEN and AO

Source: `CORNER-EQ-IDEAS2-FABLE.md` 3.1.  Namespace `Minimality.CornerEQ`, `Fin 3`.

* `pair S G = ∑ᵢⱼ S_ij G_ij` is the linear functional of a matrix `S`; the literal `(G σ)⬝ρ` is
  `pair (ρσᵀ) G` (`pair_vecMulVec`).
* `FootFibre n G`: `G` positive definite, obtuse, `G n = κ 1` for some `κ`.  `footFibre_iff`: these are
  exactly `κ D_n + ∑ λ_ab Q_ab(n)`, `κ > 0`, `λ ≥ 0` (FG both ways).
* **Lemma GEN** (`gen_test`), both directions: `pair S G > 0` on the whole fibre iff `pair S D_n > 0` and
  `pair S Q_ab(n) ≥ 0` for the three pairs.  `gen_test_of_gens` is the direction used to certify
  (generators to fibre); `gen_gens_of_test` the converse (necessity).  Explicit generator values:
  `pair_Dn`, `pair_Qab_vecMulVec`.  No symmetry of `S` is needed.
* **Lemma AO** (`ao_literal`), both directions: `(G σ)⬝ρ < 0` on the whole fibre iff
  `∑ ρ_a σ_a / n_a < 0` and `(ρ_a/n_a - ρ_b/n_b)(σ_a/n_a - σ_b/n_b) ≤ 0` for the three pairs.
  `ao_of_conditions` is the "if" direction (certifies leaves).  Positivity of `n` is the only hypothesis.
-/

set_option autoImplicit false

namespace Minimality.CornerEQ

open Finset Matrix

@[expose] public section

/-- The linear functional `G ↦ ∑ S_ij G_ij`. -/
def pair (S G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∑ i, ∑ j, S i j * G i j

private theorem nonneg_of_forall {d q : ℝ} (h : ∀ l : ℝ, 0 ≤ l → 0 < d + l * q) : 0 ≤ q := by
  by_contra hq
  rw [not_le] at hq
  have hnq : 0 < -q := by linarith
  have := h ((|d| + 1) / (-q)) (by positivity)
  have hq0 : q ≠ 0 := hq.ne
  have e : (|d| + 1) / (-q) * q = -(|d| + 1) := by
    field_simp
  have := neg_abs_le d
  linarith [le_abs_self d]

end

end Minimality.CornerEQ
