module

public import Minimality.Type16Cover
public import Minimality.Type16Rims

@[expose] public section

/-!
# Type 16: the cover (`FEWER-FACES-PROOFS.md` §19.6)

**Theorem 19.6** in the normal form, certificate form (`NF16.cert_nf`): off `R1 ∪ R2` the pair
at `06` (Proposition 14.3); in `R1` a step of Theorem 19.2, or on `Ω` Lemma 19.3 (`d > 1`), Lemma
19.4 (`d < 1`, `b < 1` or `H_A < 0`) or Lemma 19.5 (`Ω_open`); in `R2` the same after
`σ = (06)(12)`.  Each ends in a certificate `Cert16` (a rim certificate at a named view, §18.2;
no horizontal double normal assumed).  The special positions are explicit: `NF16.Gen`
(equalities in the sign conditions of the route and the far-end ties), `NF16.Views` (at most one
tie at `v_A`) and at most one tie at each edge view (`TieSeg`).  Depth ties are allowed
everywhere else: the Lemma E cover by Lemma E with ties; on `Ω` the quadrilateral rims are
robustly unimodal unless weakly separated, the pentagons by their open criteria
(`quint_B_robust`, `quint_Tc_robust`, `quint_A_robust`), and the pair and triple arguments
exclude the weak failures (`not_weakSep_of_meet`, `eq_of_weakSep_meet`, `weakSep_sign`; a weak
failure that is no sign at all puts three points at one depth, against `TieSeg`).

From a certificate to Rupertness (`Cert16.isRupert`, Theorems 18.1 and 18.3 at the shape
itself): convex position (`Type16.noSeg`), and no horizontal double normal at the named views
(`Type16.noHDN_views`, from the segment views and the lines of the six facet pairs).
`NF16.isRupert_type16` and `isRupert_type16_facets` keep the explicit special positions of the
entry point `not_type16_of_isNopert`; `Type16Limit.lean` removes them (Theorem 19.8).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Minimality

open scoped RealInnerProductSpace
open Finset

/-! ### From a certificate to Rupertness -/

theorem NoHDNAt.smul_view {V : Finset ℝ³} {u : ℝ³} (h : NoHDNAt V u) {c : ℝ} (hc : c ≠ 0) :
    NoHDNAt V (c • u) := by
  intro R hR r hr hRu
  refine h R hR (r / c) (div_ne_zero hr hc) ?_
  have e : c • R.toEuclideanLin u = r • ez := by rw [← map_smul]; exact hRu
  calc R.toEuclideanLin u = c⁻¹ • (c • R.toEuclideanLin u) := by
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = (r / c) • ez := by rw [e, smul_smul, div_eq_inv_mul]

/-- The line of two planes is orthogonal to the normal of the first plane: `planeLine` is also
`[C D A] B − [C D B] A`. -/
private theorem planeLine_alt (p₀ p₁ p₂ q₀ q₁ q₂ : ℝ³) :
    planeLine p₀ p₁ p₂ q₀ q₁ q₂ = det3 (q₁ - q₀) (q₂ - q₀) (p₁ - p₀) • (p₂ - p₀) -
      det3 (q₁ - q₀) (q₂ - q₀) (p₂ - p₀) • (p₁ - p₀) := by
  ext i; fin_cases i <;>
    simp [planeLine, det3_expand] <;> ring

theorem inner_planeLine_right {p₀ p₁ p₂ q₀ q₁ q₂ n : ℝ³} (h1 : ⟪n, q₁ - q₀⟫ = 0)
    (h2 : ⟪n, q₂ - q₀⟫ = 0) : ⟪n, planeLine p₀ p₁ p₂ q₀ q₁ q₂⟫ = 0 := by
  simp only [planeLine, inner_sub_right, real_inner_smul_right, h1, h2, mul_zero, sub_zero]

theorem inner_planeLine_left {p₀ p₁ p₂ q₀ q₁ q₂ n : ℝ³} (h1 : ⟪n, p₁ - p₀⟫ = 0)
    (h2 : ⟪n, p₂ - p₀⟫ = 0) : ⟪n, planeLine p₀ p₁ p₂ q₀ q₁ q₂⟫ = 0 := by
  rw [planeLine_alt]
  simp only [inner_sub_right, real_inner_smul_right, h1, h2, mul_zero, sub_zero]

theorem Face16.inner_sub {x : Fin 7 → ℝ³} {S : Finset (Fin 7)} (F : Face16 x S) {a b : Fin 7}
    (ha : a ∈ S) (hb : b ∈ S) : ⟪F.N, x a - x b⟫ = 0 := by
  rw [← F.hN, F.zero a ha, F.zero b hb, sub_self]

/-- A point on a facet is not strictly inside a segment of two points not both on it. -/
theorem Face16.ne_seg {x : Fin 7 → ℝ³} {S : Finset (Fin 7)} (F : Face16 x S) {m i j : Fin 7}
    (hm : m ∈ S) (hij : i ∉ S ∨ j ∉ S) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    x m ≠ x i + s • (x j - x i) := by
  intro e
  have h1 := F.hN (x i + s • (x j - x i)) (x i)
  have h2 := F.hN (x j) (x i)
  rw [add_sub_cancel_left, real_inner_smul_right, ← h2, ← e, F.zero m hm] at h1
  have hi : F.f (x i) ≤ 0 := by
    by_cases h : i ∈ S
    · exact (F.zero i h).le
    · exact (F.neg i h).le
  have hj : F.f (x j) ≤ 0 := by
    by_cases h : j ∈ S
    · exact (F.zero j h).le
    · exact (F.neg j h).le
  rcases hij with h | h
  · have := F.neg i h; nlinarith
  · have := F.neg j h; nlinarith

namespace NF16

variable {x : Fin 7 → ℝ³}

/-! ### The special positions from the points -/

end NF16

/-- The linear part of an affine function, read off its facet function. -/
theorem Face16.ofAffine_inner {x : Fin 7 → ℝ³} {S : Finset (Fin 7)} (f : ℝ³ →ᵃ[ℝ] ℝ)
    (h : ∀ i, (i ∈ S → f (x i) = 0) ∧ (i ∉ S → f (x i) < 0)) (u : ℝ³) :
    ⟪(Face16.ofAffine f h).N, u⟫ = f.linear u := by
  have e := f.map_vadd 0 u
  rw [vadd_eq_add, vadd_eq_add, add_zero] at e
  have k := (Face16.ofAffine f h).hN u 0
  simp only [Face16.ofAffine, sub_zero] at k ⊢
  linarith

namespace NF16
end NF16

end Minimality

end
