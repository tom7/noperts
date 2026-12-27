module
public import Minimality.SignCore.Core08
public import Minimality.Type08S.C2K20D

@[expose] public section

/-!
# Type 08: the exceptions of the core

They are the right prisms over the quadrilaterals `0123`, `0245` and `2356`.  `prism_rupert` is `k20_prism3` with the hypotheses read off
the facets: a base quadrilateral `d p e q` in the plane with normal `N`, and three legs `a - d`, `b - p`, `c - q`, each orthogonal to the
two sides `p - d`, `q - d`.

They have to be exceptions: for the prism over a rectangle with the vertices `(0,0,0)`, `(6,0,0)`, `(0,8,0)`, `(6,8,0)`, `(0,0,30)`, `(0,8,30)`, `(6,8,5)` no view that a
core can use works (computed with exact numbers, not proved here).
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.SignCore
namespace Minimality.H08.SAT

/-- Cramer for `v` in the basis `a, b, n`, dotted with `w`. -/
private theorem cramer_dot (a b n v w : ℝ³) :
    det3 a b n * ⟪v, w⟫ = det3 v b n * ⟪a, w⟫ + det3 a v n * ⟪b, w⟫ + det3 a b v * ⟪n, w⟫ := by
  simp only [det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring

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
theorem prism_rupert {d p q e a b c N NC NB : ℝ³} (hD : det3 (p - d) (q - d) N ≠ 0)
    (n1 : ⟪N, p - d⟫ = 0) (n2 : ⟪N, q - d⟫ = 0) (n3 : ⟪N, e - d⟫ = 0)
    (l1 : ⟪N, a - d⟫ < 0) (l2 : ⟪N, b - p⟫ < 0) (l3 : ⟪N, c - q⟫ < 0)
    (c1 : ⟪NC, p - d⟫ = 0) (c2 : ⟪NC, q - d⟫ < 0) (c3 : ⟪NC, e - d⟫ < 0)
    (b1 : ⟪NB, e - p⟫ = 0) (b2 : ⟪NB, d - p⟫ < 0) (b3 : ⟪NB, q - p⟫ < 0)
    (a1 : ⟪p - d, a - d⟫ = 0) (a2 : ⟪q - d, a - d⟫ = 0) (p1 : ⟪p - d, b - p⟫ = 0) (p2 : ⟪q - d, b - p⟫ = 0)
    (q1 : ⟪p - d, c - q⟫ = 0) (q2 : ⟪q - d, c - q⟫ = 0) : HasInwardMotion ({d, p, q, e, a, b, c} : Finset ℝ³) := by
  have hN : ⟪N, N⟫ ≠ 0 := fun h => by rw [inner_self_eq_zero.mp h] at l1; simp at l1
  have hNp : 0 < ⟪N, N⟫ := lt_of_le_of_ne real_inner_self_nonneg (Ne.symm hN)
  set D := det3 (p - d) (q - d) N with hDd
  -- the base point `e` in the basis of the two sides
  set β := det3 (e - d) (q - d) N / D with hβ
  set γ := det3 (p - d) (e - d) N / D with hγ
  have e0 : det3 (p - d) (q - d) (e - d) = 0 := by
    have := cramer_dot (p - d) (q - d) (e - d) N N
    rw [real_inner_comm N (p - d), n1, real_inner_comm N (q - d), n2, real_inner_comm N (e - d), n3] at this
    exact (mul_eq_zero.mp (this.trans (by ring))).resolve_right hN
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
    linarith only [h, mul_pos hγp (neg_pos.mpr b3), mul_nonneg (sub_nonneg.mpr (not_lt.mp hc)) (neg_pos.mpr b2).le]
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

/-- `prism_rupert` for the vertices of a solid of type 08. The base is the face `t`. The faces `s` and `r` hold its sides `d p` and `p e`. -/
private theorem prism_of_solid {N : ℕ → ℝ³} (hS : Solid faces (extend x) N) {d p q e a b c : Fin 7} (t s r : ℕ)
    (ht : (face faces t).has d ∧ (face faces t).has p ∧ (face faces t).has q ∧ (face faces t).has e ∧ (face faces t).turn p d q ≠ 0 ∧
      (face faces t).has a = false ∧ (face faces t).has b = false ∧ (face faces t).has c = false)
    (hs : (face faces s).has d ∧ (face faces s).has p ∧ (face faces s).has q = false ∧ (face faces s).has e = false)
    (hr : (face faces r).has p ∧ (face faces r).has e ∧ (face faces r).has d = false ∧ (face faces r).has q = false)
    (hu : (univ : Finset (Fin 7)) = {d, p, q, e, a, b, c})
    (a1 : ⟪x p - x d, x a - x d⟫ = 0) (a2 : ⟪x q - x d, x a - x d⟫ = 0) (b1 : ⟪x p - x d, x b - x p⟫ = 0) (b2 : ⟪x q - x d, x b - x p⟫ = 0)
    (c1 : ⟪x p - x d, x c - x q⟫ = 0) (c2 : ⟪x q - x d, x c - x q⟫ = 0) : HasInwardMotion (univ.image x) := by
  obtain ⟨td, tp, tq, te, turn, ta, tb, tc⟩ := ht
  obtain ⟨sd, sp, sq, se⟩ := hs
  obtain ⟨rp, re, rd, rq⟩ := hr
  have z := hS.inner_eq_zero
  have n := hS.inner_neg
  have hD : det3 (x p - x d) (x q - x d) (N t) ≠ 0 := by
    have h := hS.turn tp td tq
    rw [extend_fin, extend_fin, extend_fin] at h
    intro h0
    refine turn (h.symm.trans ?_)
    rw [show det3 (x p - x d) (x p - x q) (N t) = -det3 (x p - x d) (x q - x d) (N t) by simp only [det3_expand, PiLp.sub_apply]; ring, h0, neg_zero, sign_zero]
  have := prism_rupert hD (z t p d tp td) (z t q d tq td) (z t e d te td) (n t a d ta td) (n t b p tb tp) (n t c q tc tq) (z s p d sp sd)
    (n s q d sq sd) (n s e d se sd) (z r e p re rp) (n r d p rd rp) (n r q p rq rp) a1 a2 b1 b2 c1 c2
  rw [hu]
  simpa [Finset.image_insert] using this

/-- **The exceptions have an inward motion.** -/
theorem hasInwardMotion_of_exception {N : ℕ → ℝ³} (hS : Solid faces (extend x) N) :
    ∀ c ∈ exceptions, c.Holds (vec (extend x) N) → HasInwardMotion (univ.image x) := by
  simp only [exceptions, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Condition.Holds,
    isZero_iff, Key.val]
  have left {a b c d : Fin 7} (h : ⟪x a - x b, x c - x d⟫ = 0) : ⟪x b - x a, x c - x d⟫ = 0 := by rw [← neg_sub (x a), inner_neg_left, h, neg_zero]
  have right {a b c d : Fin 7} (h : ⟪x a - x b, x c - x d⟫ = 0) : ⟪x a - x b, x d - x c⟫ = 0 := by rw [← neg_sub (x c), inner_neg_right, h, neg_zero]
  have swap {a b c d : Fin 7} (h : ⟪x a - x b, x c - x d⟫ = 0) : ⟪x c - x d, x a - x b⟫ = 0 := by rwa [real_inner_comm]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact prism_of_solid hS (d := 2) (p := 0) (q := 3) (e := 1) (a := 5) (b := 4) (c := 6) 0 2 1 (by decide) (by decide) (by decide) (by decide)
      (right h2) (left (right h5)) (right h1) (left (right (swap h4))) (right h3) (left (right h6))
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact prism_of_solid hS (d := 2) (p := 0) (q := 5) (e := 4) (a := 3) (b := 1) (c := 6) 2 0 1 (by decide) (by decide) (by decide) (by decide)
      (right h3) (left (right (swap h5))) (right (swap h1)) (left (right (swap h2))) (right h4) (left (right h6))
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact prism_of_solid hS (d := 2) (p := 3) (q := 5) (e := 6) (a := 0) (b := 1) (c := 4) 5 0 3 (by decide) (by decide) (by decide) (by decide)
      (left (swap h1)) (left (swap h2)) (left (swap h3)) (left (swap h4)) (left h5) (left h6)

/-- **Type 08: every realizing solid has an inward motion**, with no hypothesis on its position. -/
theorem hasInwardMotion_type08 {x : Fin 7 → ℝ³} (hR : RealizesFaces x (sevenTypeFaces 7)) : HasInwardMotion (univ.image x) :=
  hasInwardMotion_of_exceptions (fun _ => hasInwardMotion_of_exception) hR

end Minimality.H08.SAT
