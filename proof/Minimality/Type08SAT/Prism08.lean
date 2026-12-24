module

public import Minimality.Type08S.C2K20D
public import Minimality.Type08SAT.Top

@[expose] public section

/-!
# Type 08: the right prisms over a quadrilateral

`prism_rupert` is `k20_prism3` with the hypotheses read off the facets: a base quadrilateral `d p e q` in the plane with normal `N`,
three legs `a - d`, `b - p`, `c - q`, each orthogonal to the two sides `p - d`, `q - d`.  `NotPrism` says that a type 08 solid is
not a right prism over `0123`, `0245` or `2356`: this is the hypothesis of the SAT core.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21

open Minimality.SignSAT
attribute [local instance] Minimality.H08.SAT.shape Minimality.H08.SAT.ruleData Minimality.H08.SAT.tieData
namespace Minimality.H08.SAT

/-- Cramer for `v` in the basis `a, b, n`, dotted with `w`. -/
private theorem cramer_dot (a b n v w : ℝ³) :
    det3 a b n * ⟪v, w⟫ = det3 v b n * ⟪a, w⟫ + det3 a v n * ⟪b, w⟫ + det3 a b v * ⟪n, w⟫ := by
  simp only [det3_expand, inn3]; ring

/-- A vector orthogonal to `a` and `b` is a multiple of `n`, if `n` is too and `a, b, n` are independent. -/
private theorem leg_smul {a b n v : ℝ³} (hD : det3 a b n ≠ 0) (ha : ⟪n, a⟫ = 0) (hb : ⟪n, b⟫ = 0) (h1 : ⟪a, v⟫ = 0)
    (h2 : ⟪b, v⟫ = 0) : v = (⟪n, v⟫ / ⟪n, n⟫) • n := by
  have hn : ⟪n, n⟫ ≠ 0 := fun h => hD (by
    rw [inner_self_eq_zero.mp h]; simp only [det3_expand]; simp)
  set w := v - (⟪n, v⟫ / ⟪n, n⟫) • n with hw
  have w1 : ⟪a, w⟫ = 0 := by rw [hw, inner_sub_right, real_inner_smul_right, h1, real_inner_comm n a, ha]; ring
  have w2 : ⟪b, w⟫ = 0 := by rw [hw, inner_sub_right, real_inner_smul_right, h2, real_inner_comm n b, hb]; ring
  have w3 : ⟪n, w⟫ = 0 := by rw [hw, inner_sub_right, real_inner_smul_right]; field_simp; ring
  have := cramer_dot a b n w w
  rw [w1, w2, w3] at this
  have h0 : ⟪w, w⟫ = 0 := by
    rcases mul_eq_zero.mp (show det3 a b n * ⟪w, w⟫ = 0 by linarith) with h | h
    · exact absurd h hD
    · exact h
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- **A right prism over the quadrilateral `d p e q`** with legs at `d`, `p`, `q` has an inward motion.  `N`, `NC`, `NB` are normals of the
facets that hold the base, the side `d p`, and the side `p e`. -/
theorem prism_rupert {d p q e a b c N NC NB : ℝ³} (h0 : det3 (p - d) (q - d) (a - d) ≠ 0)
    (n1 : ⟪N, p - d⟫ = 0) (n2 : ⟪N, q - d⟫ = 0) (n3 : ⟪N, e - d⟫ = 0)
    (l1 : ⟪N, a - d⟫ < 0) (l2 : ⟪N, b - p⟫ < 0) (l3 : ⟪N, c - q⟫ < 0)
    (c1 : ⟪NC, p - d⟫ = 0) (c2 : ⟪NC, q - d⟫ < 0) (c3 : ⟪NC, e - d⟫ < 0)
    (b1 : ⟪NB, e - p⟫ = 0) (b2 : ⟪NB, d - p⟫ < 0) (b3 : ⟪NB, q - p⟫ < 0)
    (a1 : ⟪p - d, a - d⟫ = 0) (a2 : ⟪q - d, a - d⟫ = 0) (p1 : ⟪p - d, b - p⟫ = 0) (p2 : ⟪q - d, b - p⟫ = 0)
    (q1 : ⟪p - d, c - q⟫ = 0) (q2 : ⟪q - d, c - q⟫ = 0) : HasInwardMotion ({d, p, q, e, a, b, c} : Finset ℝ³) := by
  have hN : ⟪N, N⟫ ≠ 0 := fun h => by rw [inner_self_eq_zero.mp h] at l1; simp at l1
  have hNp : 0 < ⟪N, N⟫ := lt_of_le_of_ne real_inner_self_nonneg (Ne.symm hN)
  have hD : det3 (p - d) (q - d) N ≠ 0 := fun h => h0 (by
    have := det_perp (p - d) (q - d) (a - d) N n1 n2
    rw [h, zero_mul] at this
    exact (mul_eq_zero.mp this).resolve_right hN)
  set D := det3 (p - d) (q - d) N with hDd
  -- the base point `e` in the basis of the two sides
  set β := det3 (e - d) (q - d) N / D with hβ
  set γ := det3 (p - d) (e - d) N / D with hγ
  have e0 : det3 (p - d) (q - d) (e - d) = 0 := by
    have := det_perp (p - d) (q - d) (e - d) N n1 n2
    rw [n3, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hN
  have ew : ∀ w : ℝ³, ⟪e - d, w⟫ = β * ⟪p - d, w⟫ + γ * ⟪q - d, w⟫ := fun w => by
    have := cramer_dot (p - d) (q - d) N (e - d) w
    rw [e0, zero_mul, add_zero, ← hDd] at this
    rw [hβ, hγ]; field_simp; linarith
  have he : e - d = β • (p - d) + γ • (q - d) := by
    refine ext_inner_right ℝ fun w => ?_
    rw [ew w, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hγp : 0 < γ := by
    have := ew NC
    simp only [real_inner_comm NC] at this
    rw [c1, mul_zero, zero_add] at this
    by_contra hc
    have := mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hc) c2.le
    linarith
  have hsum : 1 < β + γ := by
    have h := ew NB
    simp only [real_inner_comm NB] at h
    have s1 : ⟪NB, e - d⟫ = -⟪NB, d - p⟫ := by
      have : ⟪NB, e - d⟫ = ⟪NB, e - p⟫ - ⟪NB, d - p⟫ := by rw [← inner_sub_right]; congr 1; abel
      rw [this, b1]; ring
    have s2 : ⟪NB, p - d⟫ = -⟪NB, d - p⟫ := by rw [← inner_neg_right, neg_sub]
    have s3 : ⟪NB, q - d⟫ = ⟪NB, q - p⟫ - ⟪NB, d - p⟫ := by rw [← inner_sub_right]; congr 1; abel
    rw [s1, s2, s3] at h
    by_contra hc
    nlinarith [mul_pos hγp (neg_pos.mpr b3), mul_nonneg (sub_nonneg.mpr (not_lt.mp hc)) (neg_pos.mpr b2).le]
  -- the legs
  have L := fun {v : ℝ³} (h1 : ⟪p - d, v⟫ = 0) (h2 : ⟪q - d, v⟫ = 0) => leg_smul hD n1 n2 h1 h2
  have hleg : ∀ v : ℝ³, v = (⟪N, v⟫ / ⟪N, N⟫) • N → v = (-⟪N, v⟫ / ⟪N, N⟫) • (-N) := fun v h => by
    rw [smul_neg, neg_div, neg_smul, neg_neg]; exact h
  have key := Minimality.Type08Sp.C2.k20_prism3 d (-N) (p - d) (q - d) (β := β) (γ := γ)
    (z0 := -⟪N, a - d⟫ / ⟪N, N⟫) (z1 := -⟪N, b - p⟫ / ⟪N, N⟫) (z2 := -⟪N, c - q⟫ / ⟪N, N⟫)
    (by rw [inner_neg_left, n1, neg_zero]) (by rw [inner_neg_left, n2, neg_zero])
    (by
      have : det3 (p - d) (q - d) (-N) = -D := by rw [hDd]; simp only [det3_expand, PiLp.neg_apply]; ring
      rw [this]; exact neg_ne_zero.mpr hD)
    (div_pos (neg_pos.mpr l1) hNp) (div_pos (neg_pos.mpr l2) hNp) (div_pos (neg_pos.mpr l3) hNp) hsum
  rw [← he, ← hleg _ (L a1 a2), ← hleg _ (L p1 p2), ← hleg _ (L q1 q2)] at key
  simpa using key

variable {x : Fin 7 → ℝ³}

/-- The six products of a right prism with base sides `x p - x 2`, `x q - x 2` and legs `x a - x 2`, `x b - x p`, `x c - x q`. -/
def PrismAt (x : Fin 7 → ℝ³) (p q a b c : Fin 7) : Prop :=
  ⟪x p - x 2, x a - x 2⟫ = 0 ∧ ⟪x q - x 2, x a - x 2⟫ = 0 ∧ ⟪x p - x 2, x b - x p⟫ = 0 ∧ ⟪x q - x 2, x b - x p⟫ = 0 ∧
  ⟪x p - x 2, x c - x q⟫ = 0 ∧ ⟪x q - x 2, x c - x q⟫ = 0

/-- Not a right prism over `0123`, `0245` or `2356`. -/
def NotPrism (x : Fin 7 → ℝ³) : Prop :=
  ¬ PrismAt x 0 3 5 4 6 ∧ ¬ PrismAt x 0 5 3 1 6 ∧ ¬ PrismAt x 3 5 0 1 4

/-- `prism_rupert` for the labels of a facet structure. -/
private theorem prismAt_rupert (F : S0xFac 7 f08 x) {p q e a b c : Fin 7} (A C B : Fin 7)
    (h0 : det3 (x p - x 2) (x q - x 2) (x a - x 2) ≠ 0) (h : PrismAt x p q a b c)
    (hA : 2 ∈ f08 A ∧ p ∈ f08 A ∧ q ∈ f08 A ∧ e ∈ f08 A ∧ a ∉ f08 A ∧ b ∉ f08 A ∧ c ∉ f08 A)
    (hC : 2 ∈ f08 C ∧ p ∈ f08 C ∧ q ∉ f08 C ∧ e ∉ f08 C) (hB : p ∈ f08 B ∧ e ∈ f08 B ∧ 2 ∉ f08 B ∧ q ∉ f08 B)
    (hu : (univ : Finset (Fin 7)) = {2, p, q, e, a, b, c}) : HasInwardMotion (univ.image x) := by
  have z : ∀ {t i j : Fin 7}, i ∈ f08 t → j ∈ f08 t → ⟪F.N t, x i - x j⟫ = 0 := fun {t i j} hi hj => by
    rw [← F.hN, F.zero t i hi, F.zero t j hj, sub_self]
  have n : ∀ {t i j : Fin 7}, i ∉ f08 t → j ∈ f08 t → ⟪F.N t, x i - x j⟫ < 0 := fun {t i j} hi hj => by
    rw [← F.hN, F.zero t j hj, sub_zero]; exact F.neg t i hi
  obtain ⟨a1, a2, p1, p2, q1, q2⟩ := h
  obtain ⟨A2, Ap, Aq, Ae, Aa, Ab, Ac⟩ := hA
  obtain ⟨C2, Cp, Cq, Ce⟩ := hC
  obtain ⟨Bp, Be, B2, Bq⟩ := hB
  have := prism_rupert h0 (z Ap A2) (z Aq A2) (z Ae A2) (n Aa A2) (n Ab Ap) (n Ac Aq) (z Cp C2) (n Cq C2) (n Ce C2)
    (z Be Bp) (n B2 Bp) (n Bq Bp) a1 a2 p1 p2 q1 q2
  rw [hu]
  simpa [Finset.image_insert] using this

/-- **A type 08 solid that is a right prism over one of its quadrilaterals has an inward motion.** -/
theorem hasInwardMotion_of_prism (F : S0xFac 7 f08 x) (hD : det3 (x 0 - x 2) (x 5 - x 2) (x 3 - x 2) ≠ 0)
    (h : ¬ NotPrism x) : HasInwardMotion (univ.image x) := by
  have s1 : ∀ u v w : ℝ³, det3 u v w = -det3 u w v := fun u v w => by simp only [det3_expand]; ring
  have s2 : ∀ u v w : ℝ³, det3 u v w = -det3 w v u := fun u v w => by simp only [det3_expand]; ring
  unfold NotPrism at h
  by_cases h1 : PrismAt x 0 3 5 4 6
  · exact prismAt_rupert F (e := 1) 0 2 1 (by rw [s1]; exact neg_ne_zero.mpr hD) h1 (by decide) (by decide) (by decide)
      (by decide)
  by_cases h2 : PrismAt x 0 5 3 1 6
  · exact prismAt_rupert F (e := 4) 2 0 1 hD h2 (by decide) (by decide) (by decide) (by decide)
  by_cases h3 : PrismAt x 3 5 0 1 4
  · exact prismAt_rupert F (e := 6) 5 0 3 (by rw [s2]; exact neg_ne_zero.mpr hD) h3
      (by decide) (by decide) (by decide) (by decide)
  · exact absurd ⟨h1, h2, h3⟩ h

end Minimality.H08.SAT
