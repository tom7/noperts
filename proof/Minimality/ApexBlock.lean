module

public import Minimality.TriView246
public import Minimality.Type24SAT.K24.CornerOB1

@[expose] public section

/-!
# s700: the Stieltjes block lemma at vertex `1` (E1 letter ⟹ facets `012`, `016` face)

At vertex `1` of type 24 the three facets `012` (`F.N 0`), `016` (`F.N 1`), `126` (`F.N 5`) meet.  Let
`u = x 0 - x 1`, `p = x 2 - x 1`, `q = x 6 - x 1` (pairwise non-acute under `OB1`).  For a view `b` with
`⟪p, b⟫ ≤ 0`, `⟪q, b⟫ < 0` (e.g. `b ⟂ x 6 - x 2` with `x 1` above plane `246`), the E1 letter `0 ≤ ⟪F.N 5, b⟫`
forces `0 < ⟪F.N 0, b⟫` (and symmetrically `0 < ⟪F.N 1, b⟫`).

Proof (Euclidean form of REPLY-RESR2 Lemma B): Cramer `D b = X0 u + X1 p + X2 q` with `D = det(u, p, q)`,
`X0 = ⟪b, p × q⟫`, `X2 = ⟪b, u × p⟫`.  Pairing with `p`, `q` and eliminating `X1`:
`D X2 Γ = D² (|p|² ⟪q,b⟫ - ⟪p,q⟫ ⟪p,b⟫) - D X0 (|p|² ⟪u,q⟫ - ⟪p,q⟫ ⟪u,p⟫)`, `Γ = |p|²|q|² - ⟪p,q⟫² ≥ 0`.
Pairing with `N5`, `N0`: `D ⟪N5,b⟫ = X0 ⟪N5,u⟫`, `D ⟪N0,b⟫ = X2 ⟪N0,q⟫`.  `D ≠ 0` by Cauchy-Binet with the three
facet normals (the pairing matrix is diagonal with negative entries).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped RealInnerProductSpace

namespace Minimality.ApexBlock

open Minimality Minimality.H21 Minimality.T24.SAT

/-- Cramer's rule, paired with an arbitrary vector `N`. -/
theorem cramN (u p q b N : ℝ³) :
    ⟪cross u p, q⟫ * ⟪N, b⟫ =
      ⟪b, cross p q⟫ * ⟪N, u⟫ + ⟪b, cross q u⟫ * ⟪N, p⟫ + ⟪b, cross u p⟫ * ⟪N, q⟫ := by
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- Cauchy-Binet: `det(a) det(u, p, q) = det ⟪aᵢ, ·⟫`. -/
theorem cbin3 (a1 a2 a3 u p q : ℝ³) :
    ⟪cross a1 a2, a3⟫ * ⟪cross u p, q⟫ =
      ⟪a1, u⟫ * (⟪a2, p⟫ * ⟪a3, q⟫ - ⟪a2, q⟫ * ⟪a3, p⟫) -
        ⟪a1, p⟫ * (⟪a2, u⟫ * ⟪a3, q⟫ - ⟪a2, q⟫ * ⟪a3, u⟫) +
        ⟪a1, q⟫ * (⟪a2, u⟫ * ⟪a3, p⟫ - ⟪a2, p⟫ * ⟪a3, u⟫) := by
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- Lagrange: `|p × q|² = |p|²|q|² - ⟪p,q⟫²`. -/
theorem lagr2 (p q : ℝ³) : ⟪cross p q, cross p q⟫ = ⟪p, p⟫ * ⟪q, q⟫ - ⟪p, q⟫ ^ 2 := by
  rw [← TriView246.bc246 p q p q, real_inner_comm p q]; ring

/-- Scalar core of the block lemma (`D = det(u,p,q)`, `X0 = ⟪b, p × q⟫`, `X2 = ⟪b, u × p⟫`). -/
theorem block_scalar {D X0 X2 E5 E0 a5 g0 pp qq pq up uq np nq : ℝ} (hD : D ≠ 0) (hpp : 0 < pp)
    (hG : 0 ≤ pp * qq - pq ^ 2)
    (key : D * X2 * (pp * qq - pq ^ 2) = D ^ 2 * (pp * nq - pq * np) - D * X0 * (pp * uq - pq * up))
    (C5 : D * E5 = X0 * a5) (C0 : D * E0 = X2 * g0) (ha5 : a5 < 0) (hg0 : g0 < 0)
    (hup : up ≤ 0) (huq : uq ≤ 0) (hpq : pq ≤ 0) (hnp : np ≤ 0) (hnq : nq < 0) (hE : 0 ≤ E5) : 0 < E0 := by
  have hD2 : 0 < D ^ 2 := by positivity
  have hX0 : D * X0 ≤ 0 := by
    by_contra h
    push Not at h
    have e : D ^ 2 * E5 = D * X0 * a5 := by linear_combination D * C5
    nlinarith [mul_neg_of_pos_of_neg h ha5, mul_nonneg hD2.le hE]
  have s1 : pp * nq - pq * np < 0 := by
    nlinarith [mul_neg_of_pos_of_neg hpp hnq, mul_nonneg_of_nonpos_of_nonpos hpq hnp]
  have s2 : pp * uq - pq * up ≤ 0 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hpp.le huq, mul_nonneg_of_nonpos_of_nonpos hpq hup]
  have hneg : D * X2 * (pp * qq - pq ^ 2) < 0 := by
    rw [key]
    nlinarith [mul_neg_of_pos_of_neg hD2 s1, mul_nonneg_of_nonpos_of_nonpos hX0 s2]
  have hX2 : D * X2 < 0 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg h hG]
  have e0 : D ^ 2 * E0 = D * X2 * g0 := by linear_combination D * C0
  by_contra h
  push Not at h
  nlinarith [mul_pos_of_neg_of_neg hX2 hg0, mul_nonpos_of_nonneg_of_nonpos hD2.le h]

/-- **Stieltjes block sign, Euclidean core.**  Three edge vectors `u, p, q` at a vertex with pairwise
non-acute angles, three facet normals `N5 ⟂ p, q`, `N0 ⟂ u, p`, `N1 ⟂ u, q` pointing away from the third edge, and a
view `b` with `⟪p, b⟫ ≤ 0 < -⟪q, b⟫`: if `N5` faces weakly (`0 ≤ ⟪N5, b⟫`) then `N0` faces strictly. -/
theorem block_pos {u p q b N5 N0 N1 : ℝ³}
    (h5p : ⟪N5, p⟫ = 0) (h5q : ⟪N5, q⟫ = 0) (h5u : ⟪N5, u⟫ < 0)
    (h0u : ⟪N0, u⟫ = 0) (h0p : ⟪N0, p⟫ = 0) (h0q : ⟪N0, q⟫ < 0)
    (h1u : ⟪N1, u⟫ = 0) (h1q : ⟪N1, q⟫ = 0) (h1p : ⟪N1, p⟫ < 0)
    (hup : ⟪u, p⟫ ≤ 0) (huq : ⟪u, q⟫ ≤ 0) (hpq : ⟪p, q⟫ ≤ 0)
    (hbp : ⟪p, b⟫ ≤ 0) (hbq : ⟪q, b⟫ < 0) (hE : 0 ≤ ⟪N5, b⟫) : 0 < ⟪N0, b⟫ := by
  have C5 := cramN u p q b N5
  have C0 := cramN u p q b N0
  have Cp := cramN u p q b p
  have Cq := cramN u p q b q
  have CB := cbin3 N5 N1 N0 u p q
  rw [h5p, h5q] at C5
  rw [h0u, h0p] at C0
  rw [real_inner_comm u p] at Cp
  rw [real_inner_comm u q, real_inner_comm p q] at Cq
  rw [h5p, h5q, h1u, h1q, h0u, h0p] at CB
  have hD : ⟪cross u p, q⟫ ≠ 0 := by
    intro h
    rw [h, mul_zero] at CB
    have : 0 < ⟪N5, u⟫ * ⟪N1, p⟫ := mul_pos_of_neg_of_neg h5u h1p
    nlinarith [mul_neg_of_pos_of_neg this h0q]
  have hp : p ≠ 0 := by rintro rfl; simp at h1p
  have hpp : 0 < ⟪p, p⟫ := real_inner_self_pos.2 hp
  have hG : 0 ≤ ⟪p, p⟫ * ⟪q, q⟫ - ⟪p, q⟫ ^ 2 := by
    rw [← lagr2]; exact real_inner_self_nonneg
  have key : ⟪cross u p, q⟫ * ⟪b, cross u p⟫ * (⟪p, p⟫ * ⟪q, q⟫ - ⟪p, q⟫ ^ 2) =
      ⟪cross u p, q⟫ ^ 2 * (⟪p, p⟫ * ⟪q, b⟫ - ⟪p, q⟫ * ⟪p, b⟫) -
        ⟪cross u p, q⟫ * ⟪b, cross p q⟫ * (⟪p, p⟫ * ⟪u, q⟫ - ⟪p, q⟫ * ⟪u, p⟫) := by
    linear_combination (-⟪cross u p, q⟫ * ⟪p, p⟫) * Cq + (⟪cross u p, q⟫ * ⟪p, q⟫) * Cp
  exact block_scalar hD hpp hG key (by rw [C5]; ring) (by rw [C0]; ring) h5u h0q hup huq hpq hbp hbq hE

variable {x : Fin 7 → ℝ³}

/-- Facet normals at vertex `1`, in edge form. -/
theorem n5_facts (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, x 2 - x 1⟫ = 0 ∧ ⟪F.N 5, x 6 - x 1⟫ = 0 ∧ ⟪F.N 5, x 0 - x 1⟫ < 0 := by
  simp only [F.inner_sub]
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
  exact ⟨by ring, by ring, by linarith [F.neg 5 0 (by decide)]⟩

theorem n0_facts (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 0, x 0 - x 1⟫ = 0 ∧ ⟪F.N 0, x 2 - x 1⟫ = 0 ∧ ⟪F.N 0, x 6 - x 1⟫ < 0 := by
  simp only [F.inner_sub]
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
  exact ⟨by ring, by ring, by linarith [F.neg 0 6 (by decide)]⟩

theorem n1_facts (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 1, x 0 - x 1⟫ = 0 ∧ ⟪F.N 1, x 6 - x 1⟫ = 0 ∧ ⟪F.N 1, x 2 - x 1⟫ < 0 := by
  simp only [F.inner_sub]
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
  exact ⟨by ring, by ring, by linarith [F.neg 1 2 (by decide)]⟩

/-- Heights at a T246-type view: `x 1` above the line `2 6` side, `b ⟂ x 6 - x 2`. -/
theorem b_facts {b : ℝ³} (hb6 : ⟪x 6 - x 2, b⟫ = 0) (h1 : 0 < ⟪x 1 - x 2, b⟫) :
    ⟪x 2 - x 1, b⟫ < 0 ∧ ⟪x 6 - x 1, b⟫ < 0 := by
  have e1 : ⟪x 2 - x 1, b⟫ = -⟪x 1 - x 2, b⟫ := by
    rw [← inner_neg_left, neg_sub]
  have e2 : ⟪x 6 - x 1, b⟫ = ⟪x 6 - x 2, b⟫ + ⟪x 2 - x 1, b⟫ := by
    rw [← inner_add_left, sub_add_sub_cancel]
  constructor <;> linarith

/-- **E1 ⟹ 012 faces** (REPLY-RESR2 Lemma B): with `OB1` at vertex `1`, `b ⟂ x 6 - x 2`, `x 1` above plane 246
at `b`, and the E1 letter `0 ≤ ⟪F.N 5, b⟫` (facet `126`), facet `012` faces `b` strictly. -/
theorem e1_to_012 (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) {b : ℝ³}
    (hb6 : ⟪x 6 - x 2, b⟫ = 0) (h1 : 0 < ⟪x 1 - x 2, b⟫) (hE1 : 0 ≤ ⟪F.N 5, b⟫) : 0 < ⟪F.N 0, b⟫ := by
  obtain ⟨h02, h06, h26⟩ := hO
  obtain ⟨a5p, a5q, a5u⟩ := n5_facts F
  obtain ⟨a0u, a0p, a0q⟩ := n0_facts F
  obtain ⟨a1u, a1q, a1p⟩ := n1_facts F
  obtain ⟨bp, bq⟩ := b_facts hb6 h1
  exact block_pos a5p a5q a5u a0u a0p a0q a1u a1q a1p h02 h06 h26 bp.le bq hE1

/-- **E1 ⟹ 016 faces**: same hypotheses, facet `016` faces `b` strictly. -/
theorem e1_to_016 (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) {b : ℝ³}
    (hb6 : ⟪x 6 - x 2, b⟫ = 0) (h1 : 0 < ⟪x 1 - x 2, b⟫) (hE1 : 0 ≤ ⟪F.N 5, b⟫) : 0 < ⟪F.N 1, b⟫ := by
  obtain ⟨h02, h06, h26⟩ := hO
  obtain ⟨a5p, a5q, a5u⟩ := n5_facts F
  obtain ⟨a0u, a0p, a0q⟩ := n0_facts F
  obtain ⟨a1u, a1q, a1p⟩ := n1_facts F
  obtain ⟨bp, bq⟩ := b_facts hb6 h1
  rw [real_inner_comm] at h26
  exact block_pos a5q a5p a5u a1u a1q a1p a0u a0p a0q h06 h02 h26 bq.le bp hE1

/-- Both facings at once, in the form `TriView246.t246_of_letters` consumes (`f0`, `f1`). -/
theorem e1_facings (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) {b : ℝ³}
    (hb6 : ⟪x 6 - x 2, b⟫ = 0) (h1 : 0 < ⟪x 1 - x 2, b⟫) (hE1 : 0 ≤ ⟪F.N 5, b⟫) :
    0 < ⟪F.N 0, b⟫ ∧ 0 < ⟪F.N 1, b⟫ :=
  ⟨e1_to_012 F hO hb6 h1 hE1, e1_to_016 F hO hb6 h1 hE1⟩

end Minimality.ApexBlock
