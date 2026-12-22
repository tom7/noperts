module

public import Minimality.TailFacetTieWeak
public import Minimality.Type24ViewCell
public import Minimality.Chamber24
public import Minimality.K02General
public import Minimality.TailLam2Neg
public import Minimality.TailFlipFacet
public import Minimality.FacetCell236

@[expose] public section

/-!
# s678: Farkas converse, edge view E04, and the reduced `w63` tie Prop

1. `sector_of_perp`, `farkas2`: two-generator Farkas / Gordan converse in any real inner product space;
   `cone_of_no_sector`: its instance at `(-N0, N8, x4 - x0)` (converse of `no_sector_of_cone`).
2. `e04_rim` (L6a): edge view `(x4 - x0, x1 - x0, x2 - x0)` on the cone stratum with `al > 0`.
3. `TailFacetTieW63Open''`, `W63Open'_of`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace
open Finset

namespace Minimality.TailFacetTieE04

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.M4 Minimality.T24.A7 Minimality.T24.A10
  Minimality.T24.A8 Minimality.T24.Q24 Minimality.T24 Minimality.T24.A15 Minimality.T24.A20
  Minimality.FaceChord Minimality.T24.Stmt Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19
  Minimality.T24.Sym Minimality.T24.ViewGen Minimality.T24.Mer Minimality.T24.ViewCell Minimality.Frame

/-! ### (1) Two-generator Farkas -/

section Farkas
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector `P ⟂ u, v` with `⟪w, P⟫ > 0` and a common positive direction `e` give a sector `d`. -/
theorem sector_of_perp (u v w e P : E) (hu : 0 < ⟪u, e⟫) (hv : 0 < ⟪v, e⟫) (hPu : ⟪u, P⟫ = 0)
    (hPv : ⟪v, P⟫ = 0) (hwP : 0 < ⟪w, P⟫) :
    ∃ d : E, 0 < ⟪u, d⟫ ∧ 0 < ⟪v, d⟫ ∧ ⟪w, d⟫ < 0 := by
  refine ⟨e - ((|⟪w, e⟫| + 1) / ⟪w, P⟫) • P, ?_, ?_, ?_⟩
  · rw [inner_sub_right, real_inner_smul_right, hPu]; linarith
  · rw [inner_sub_right, real_inner_smul_right, hPv]; linarith
  · rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hwP.ne']
    linarith [le_abs_self ⟪w, e⟫]

/-- **Two-generator Farkas (Gordan converse).**  If `u, v` have a common positive direction `e` and no
`d` has `⟪u, d⟫ > 0`, `⟪v, d⟫ > 0`, `⟪w, d⟫ < 0`, then `w` is a nonnegative combination of `u, v`. -/
theorem farkas2 (u v w e : E) (hu : 0 < ⟪u, e⟫) (hv : 0 < ⟪v, e⟫)
    (h : ¬ ∃ d : E, 0 < ⟪u, d⟫ ∧ 0 < ⟪v, d⟫ ∧ ⟪w, d⟫ < 0) :
    ∃ al be : ℝ, 0 ≤ al ∧ 0 ≤ be ∧ w = al • u + be • v := by
  have hvu : ⟪v, u⟫ = ⟪u, v⟫ := real_inner_comm u v
  have hwu : ⟪w, u⟫ = ⟪u, w⟫ := real_inner_comm u w
  have hwv : ⟪w, v⟫ = ⟪v, w⟫ := real_inner_comm v w
  have hu0 : u ≠ 0 := by rintro rfl; rw [inner_zero_left] at hu; exact lt_irrefl _ hu
  have hnu : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu0
  have hCS : ⟪u, v⟫ * ⟪u, v⟫ ≤ ⟪u, u⟫ * ⟪v, v⟫ := real_inner_mul_inner_self_le u v
  by_cases hD : ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 = 0
  · -- degenerate: `u, v` parallel (same direction)
    have hQ : ⟪u, u⟫ • v - ⟪u, v⟫ • u = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).1
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hvu]
      linear_combination ⟪u, u⟫ * hD
    set P : E := ⟪u, u⟫ • w - ⟪u, w⟫ • u with hP
    have hPu : ⟪u, P⟫ = 0 := by
      rw [hP, inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring
    have hPv : ⟪v, P⟫ = 0 := by
      have e1 : ⟪⟪u, u⟫ • v - ⟪u, v⟫ • u, P⟫ = 0 := by rw [hQ, inner_zero_left]
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hPu, mul_zero, sub_zero] at e1
      exact (mul_eq_zero.1 e1).resolve_left hnu.ne'
    have hPP : ⟪P, P⟫ = ⟪u, u⟫ * ⟪w, P⟫ := by
      conv_lhs => rw [hP]
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hPu]; ring
    have hP0 : P = 0 := by
      by_contra hne
      have hpos : 0 < ⟪P, P⟫ := real_inner_self_pos.2 hne
      have hwP : 0 < ⟪w, P⟫ := by
        rw [hPP] at hpos; exact pos_of_mul_pos_right hpos hnu.le
      exact h (sector_of_perp u v w e P hu hv hPu hPv hwP)
    have hw : w = (⟪u, w⟫ / ⟪u, u⟫) • u + (0 : ℝ) • v := by
      rw [zero_smul, add_zero]
      have : ⟪u, u⟫ • w = ⟪u, w⟫ • u := by rw [hP, sub_eq_zero] at hP0; exact hP0
      calc w = (⟪u, u⟫)⁻¹ • (⟪u, u⟫ • w) := by rw [smul_smul, inv_mul_cancel₀ hnu.ne', one_smul]
        _ = _ := by rw [this, smul_smul, div_eq_inv_mul]
    refine ⟨_, 0, ?_, le_refl 0, hw⟩
    by_contra hneg
    push Not at hneg
    apply h
    refine ⟨e, hu, hv, ?_⟩
    rw [hw, inner_add_left, real_inner_smul_left, real_inner_smul_left, zero_mul, add_zero]
    exact mul_neg_of_neg_of_pos hneg hu
  · -- generic: Gram determinant `D > 0`
    have hDp : 0 < ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 := lt_of_le_of_ne (by nlinarith) (Ne.symm hD)
    set D := ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 with hDdef
    set α := ⟪u, w⟫ * ⟪v, v⟫ - ⟪v, w⟫ * ⟪u, v⟫ with hα
    set β := ⟪v, w⟫ * ⟪u, u⟫ - ⟪u, w⟫ * ⟪u, v⟫ with hβ
    set P : E := D • w - α • u - β • v with hP
    have hPu : ⟪u, P⟫ = 0 := by
      rw [hP]
      simp only [inner_sub_right, real_inner_smul_right]
      rw [hDdef, hα, hβ]; ring
    have hPv : ⟪v, P⟫ = 0 := by
      rw [hP]
      simp only [inner_sub_right, real_inner_smul_right, hvu]
      rw [hDdef, hα, hβ]; ring
    have hPP : ⟪P, P⟫ = D * ⟪w, P⟫ := by
      conv_lhs => rw [hP]
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, hPu, hPv]; ring
    have hP0 : P = 0 := by
      by_contra hne
      have hpos : 0 < ⟪P, P⟫ := real_inner_self_pos.2 hne
      have hwP : 0 < ⟪w, P⟫ := by
        rw [hPP] at hpos; exact pos_of_mul_pos_right hpos hDp.le
      exact h (sector_of_perp u v w e P hu hv hPu hPv hwP)
    have hDw : D • w = α • u + β • v := by
      rw [hP, sub_sub, sub_eq_zero] at hP0; exact hP0
    have hw : w = (α / D) • u + (β / D) • v := by
      calc w = D⁻¹ • (D • w) := by rw [smul_smul, inv_mul_cancel₀ hDp.ne', one_smul]
        _ = _ := by rw [hDw, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
    -- dual vectors
    set E0 : E := ⟪v, v⟫ • u - ⟪u, v⟫ • v with hE0
    set E8 : E := ⟪u, u⟫ • v - ⟪u, v⟫ • u with hE8
    have u0 : ⟪u, E0⟫ = D := by
      rw [hE0]; simp only [inner_sub_right, real_inner_smul_right]; rw [hDdef]; ring
    have v0 : ⟪v, E0⟫ = 0 := by
      rw [hE0]; simp only [inner_sub_right, real_inner_smul_right, hvu]; ring
    have w0 : ⟪w, E0⟫ = α := by
      rw [hE0]; simp only [inner_sub_right, real_inner_smul_right, hwu, hwv]; rw [hα]; ring
    have u8 : ⟪u, E8⟫ = 0 := by
      rw [hE8]; simp only [inner_sub_right, real_inner_smul_right]; ring
    have v8 : ⟪v, E8⟫ = D := by
      rw [hE8]; simp only [inner_sub_right, real_inner_smul_right, hvu]; rw [hDdef]; ring
    have w8 : ⟪w, E8⟫ = β := by
      rw [hE8]; simp only [inner_sub_right, real_inner_smul_right, hwu, hwv]; rw [hβ]; ring
    have hsect : ∀ (a b : E) (ua va wa ub vb wb : ℝ), ⟪u, a⟫ = ua → ⟪v, a⟫ = va → ⟪w, a⟫ = wa →
        ⟪u, b⟫ = ub → ⟪v, b⟫ = vb → ⟪w, b⟫ = wb → ∀ ε : ℝ,
        0 < ua + ε * ub → 0 < va + ε * vb → wa + ε * wb < 0 → False := by
      intro a b ua va wa ub vb wb ha1 ha2 ha3 hb1 hb2 hb3 ε h1 h2 h3
      apply h
      refine ⟨a + ε • b, ?_, ?_, ?_⟩ <;>
        simp only [inner_add_right, real_inner_smul_right, ha1, ha2, ha3, hb1, hb2, hb3] <;>
        linarith
    refine ⟨α / D, β / D, ?_, ?_, hw⟩
    · apply div_nonneg _ hDp.le
      by_contra hneg; push Not at hneg
      have hε : 0 < -α / (2 * (|β| + 1)) := div_pos (by linarith) (by positivity)
      refine hsect E0 E8 D 0 α 0 D β u0 v0 w0 u8 v8 w8 (-α / (2 * (|β| + 1))) (by nlinarith)
        (by nlinarith [mul_pos hε hDp]) ?_
      have hb : (-α / (2 * (|β| + 1))) * β ≤ (-α / (2 * (|β| + 1))) * |β| :=
        mul_le_mul_of_nonneg_left (le_abs_self β) hε.le
      have hk : (-α / (2 * (|β| + 1))) * (|β| + 1) = -α / 2 := by
        field_simp
      nlinarith
    · apply div_nonneg _ hDp.le
      by_contra hneg; push Not at hneg
      have hε : 0 < -β / (2 * (|α| + 1)) := div_pos (by linarith) (by positivity)
      refine hsect E8 E0 0 D β D 0 α u8 v8 w8 u0 v0 w0 (-β / (2 * (|α| + 1))) (by nlinarith [mul_pos hε hDp])
        (by nlinarith) ?_
      have hb : (-β / (2 * (|α| + 1))) * α ≤ (-β / (2 * (|α| + 1))) * |α| :=
        mul_le_mul_of_nonneg_left (le_abs_self α) hε.le
      have hk : (-β / (2 * (|α| + 1))) * (|α| + 1) = -β / 2 := by
        field_simp
      nlinarith

/-- Non-vacuity of `farkas2`'s hypotheses (`u = v = w = e = 1` in `ℝ`). -/
example : ∃ u v w e : ℝ, 0 < ⟪u, e⟫ ∧ 0 < ⟪v, e⟫ ∧
    ¬ ∃ d : ℝ, 0 < ⟪u, d⟫ ∧ 0 < ⟪v, d⟫ ∧ ⟪w, d⟫ < 0 := by
  refine ⟨1, 1, 1, 1, by simp, by simp, ?_⟩
  rintro ⟨d, h1, -, h3⟩
  simp at h1 h3
  linarith

end Farkas

variable {x : Fin 7 → ℝ³}

/-- **Converse of `no_sector_of_cone`**: no sector `d1` forces `x4 - x0 = al (-N0) + be N8`, `al, be ≥ 0`. -/
theorem cone_of_no_sector (F : S0xFac 9 s0x_S24 x)
    (h : ¬ ∃ d1 : ℝ³, ⟪F.N 0, d1⟫ < 0 ∧ 0 < ⟪F.N 8, d1⟫ ∧ ⟪x 4 - x 0, d1⟫ < 0) :
    ∃ al be : ℝ, 0 ≤ al ∧ 0 ≤ be ∧ x 4 - x 0 = al • (-F.N 0) + be • F.N 8 := by
  have e0 : 0 < ⟪-F.N 0, x 4 - x 0⟫ := by
    rw [inner_neg_left, F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 4 (by decide)]
  have e8 : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
    rw [F.inner_sub, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)]
  refine farkas2 (-F.N 0) (F.N 8) (x 4 - x 0) (x 4 - x 0) e0 e8 ?_
  rintro ⟨d, h1, h2, h3⟩
  exact h ⟨d, by rw [inner_neg_left] at h1; linarith, h2, h3⟩

/-! ### (2) L6a: edge view E04 on the cone stratum -/

/-- Edge-04 lex view `(x4 - x0, x1 - x0, x2 - x0)`. -/
def levE04 : Fin 3 → Lev := ![.pair 4 0, .pair 1 0, .pair 2 0]

/-- Lex triples of distinct vertices are strictly comparable. -/
theorem lexLt3_or_of_ne {p q : ℝ × ℝ × ℝ} (h : p ≠ q) : LexLt3 p q ∨ LexLt3 q p := by
  obtain ⟨a, b, c⟩ := p
  obtain ⟨a', b', c'⟩ := q
  show LexPos3 (a' - a) (b' - b) (c' - c) ∨ LexPos3 (a - a') (b - b') (c - c')
  rcases lt_trichotomy a a' with h1 | rfl | h1
  · exact Or.inl (Or.inl (sub_pos.2 h1))
  · rcases lt_trichotomy b b' with h2 | rfl | h2
    · exact Or.inl (Or.inr ⟨sub_self _, Or.inl (sub_pos.2 h2)⟩)
    · rcases lt_trichotomy c c' with h3 | rfl | h3
      · exact Or.inl (Or.inr ⟨sub_self _, Or.inr ⟨sub_self _, sub_pos.2 h3⟩⟩)
      · exact absurd rfl h
      · exact Or.inr (Or.inr ⟨sub_self _, Or.inr ⟨sub_self _, sub_pos.2 h3⟩⟩)
    · exact Or.inr (Or.inr ⟨sub_self _, Or.inl (sub_pos.2 h2)⟩)
  · exact Or.inr (Or.inl (sub_pos.2 h1))

/-- In the E04 view, vertices 1 and 2 are lex comparable (levels 1, 2 span `x1 - x2`). -/
theorem e04_lex12 (F : S0xFac 9 s0x_S24 x) (fr : Fin 3 → ℝ³) :
    LexLt3 (lexZ F levE04 fr 1) (lexZ F levE04 fr 2) ∨
      LexLt3 (lexZ F levE04 fr 2) (lexZ F levE04 fr 1) := by
  apply lexLt3_or_of_ne
  intro heq
  have T := type24OfFac F
  have h1 : ⟪x 1, x 1 - x 0⟫ = ⟪x 2, x 1 - x 0⟫ := congrArg (fun p => p.2.1) heq
  have h2 : ⟪x 1, x 2 - x 0⟫ = ⟪x 2, x 2 - x 0⟫ := congrArg (fun p => p.2.2) heq
  have h12 : ⟪x 1 - x 2, x 1 - x 2⟫ = 0 := by
    have e : ⟪x 1 - x 2, x 1 - x 2⟫ = (⟪x 1, x 1 - x 0⟫ - ⟪x 2, x 1 - x 0⟫) - (⟪x 1, x 2 - x 0⟫ - ⟪x 2, x 2 - x 0⟫) := by
      rw [← inner_sub_left, ← inner_sub_left, ← inner_sub_right,
        show x 1 - x 0 - (x 2 - x 0) = x 1 - x 2 by abel]
    rw [e, h1, h2]; ring
  have := (inner_self_eq_zero (𝕜 := ℝ)).1 h12
  exact absurd (T.inj (sub_eq_zero.1 this)) (by decide)

/-- Depth differences at `d = x4 - x0` on the cone stratum. -/
theorem e04_dz (F : S0xFac 9 s0x_S24 x) {al be : ℝ}
    (hrep : x 4 - x 0 = al • (-F.N 0) + be • F.N 8) (i j : Fin 7) :
    ⟪x i, x 4 - x 0⟫ - ⟪x j, x 4 - x 0⟫ =
      -al * (F.f 0 (x i) - F.f 0 (x j)) + be * (F.f 8 (x i) - F.f 8 (x j)) := by
  rw [← inner_sub_left, hrep, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_neg_right, real_inner_comm (F.N 0), real_inner_comm (F.N 8), F.inner_sub, F.inner_sub]
  ring

/-- **L6a `e04_rim`.**  On the cone stratum `x4 - x0 = al (-N0) + be N8` with `al > 0`, `be ≥ 0`, with
`f0 x4 < f0 x3, f0 x6` (`c > 1`), facet 7 up and facets 5, 6 not edge-on along `d = x4 - x0`, the edge
view `(x4 - x0, x1 - x0, x2 - x0)` is a lex cell (rims 12346 / 2346 / 125346 / 25346). -/
theorem e04_rim (F : S0xFac 9 s0x_S24 x) {al be s t : ℝ}
    (hrep : x 4 - x 0 = al • (-F.N 0) + be • F.N 8) (hal : 0 < al) (hbe : 0 ≤ be)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 ≤ s) (ht : 0 < t)
    (hst : 1 < s + t)
    (hc3 : F.f 0 (x 4) < F.f 0 (x 3)) (hc6 : F.f 0 (x 4) < F.f 0 (x 6))
    (h7 : 0 < ⟪F.N 7, x 4 - x 0⟫) (h5 : ⟪F.N 5, x 4 - x 0⟫ ≠ 0) (h6 : ⟪F.N 6, x 4 - x 0⟫ ≠ 0)
    (h52 : 0 < ⟪F.N 6, x 4 - x 0⟫ → F.f 8 (x 2) ≤ F.f 8 (x 5)) :
    Gen.LexAny F := by
  have key := e04_dz F hrep
  have a3 := F.neg 0 3 (by decide)
  have a5 := F.neg 0 5 (by decide)
  have a6 := F.neg 0 6 (by decide)
  have b0 := F.neg 8 0 (by decide)
  have b1 := F.neg 8 1 (by decide)
  have b2 := F.neg 8 2 (by decide)
  have k16 := key 1 6
  rw [F.zero 0 1 (by decide), F.zero 8 6 (by decide)] at k16
  have r16 : ⟪x 1, x 4 - x 0⟫ < ⟪x 6, x 4 - x 0⟫ := by
    nlinarith [mul_pos hal (neg_pos.2 a6), mul_nonneg hbe (neg_nonneg.2 b1.le)]
  have k23 := key 2 3
  rw [F.zero 0 2 (by decide), F.zero 8 3 (by decide)] at k23
  have r23 : ⟪x 2, x 4 - x 0⟫ < ⟪x 3, x 4 - x 0⟫ := by
    nlinarith [mul_pos hal (neg_pos.2 a3), mul_nonneg hbe (neg_nonneg.2 b2.le)]
  have k26 := key 2 6
  rw [F.zero 0 2 (by decide), F.zero 8 6 (by decide)] at k26
  have r26 : ⟪x 2, x 4 - x 0⟫ < ⟪x 6, x 4 - x 0⟫ := by
    nlinarith [mul_pos hal (neg_pos.2 a6), mul_nonneg hbe (neg_nonneg.2 b2.le)]
  have k34 := key 3 4
  rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at k34
  have r34 : ⟪x 3, x 4 - x 0⟫ < ⟪x 4, x 4 - x 0⟫ := by
    nlinarith [mul_pos hal (sub_pos.2 hc3)]
  have k64 := key 6 4
  rw [F.zero 8 6 (by decide), F.zero 8 4 (by decide)] at k64
  have r64 : ⟪x 6, x 4 - x 0⟫ < ⟪x 4, x 4 - x 0⟫ := by
    nlinarith [mul_pos hal (sub_pos.2 hc6)]
  have k03 := key 0 3
  rw [F.zero 0 0 (by decide), F.zero 8 3 (by decide)] at k03
  have r03 : ⟪x 0, x 4 - x 0⟫ < ⟪x 3, x 4 - x 0⟫ := by
    nlinarith [mul_pos hal (neg_pos.2 a3), mul_nonneg hbe (neg_nonneg.2 b0.le)]
  have hq' : ⟪x 3, x 4 - x 0⟫ - ⟪x 0, x 4 - x 0⟫ =
      s * (⟪x 4, x 4 - x 0⟫ - ⟪x 0, x 4 - x 0⟫) + t * (⟪x 5, x 4 - x 0⟫ - ⟪x 0, x 4 - x 0⟫) := by
    rw [← inner_sub_left, hq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_sub_left, inner_sub_left]
  have r53 : ⟪x 5, x 4 - x 0⟫ < ⟪x 3, x 4 - x 0⟫ := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg ht.le (sub_nonneg.2 hc), mul_nonneg hs (sub_pos.2 r34).le,
      mul_pos (sub_pos.2 hst) (sub_pos.2 r03)]
  have lr12 : LexRimFacts F levE04 ![0, 0, 0] [[(1, 2), (2, 1)]] := e04_lex12 F _
  rcases lt_or_gt_of_ne h6 with h6n | h6p
  · exact lexAny_of_cells F levE04 ![0, 0, 0]
      [[[(7, 0, .pos)]], [[(5, 0, .pos)], [(5, 0, .neg)]], [[(6, 0, .neg)]]]
      ⟨h7, (lt_or_gt_of_ne h5).symm, h6n⟩
      [[(1, 6, 0, .neg)], [(2, 3, 0, .neg)], [(3, 4, 0, .neg)], [(6, 4, 0, .neg)], [(2, 6, 0, .neg)],
        [(5, 3, 0, .neg)]]
      ⟨r16, r23, r34, r64, r26, r53⟩ [] trivial [[(1, 2), (2, 1)]] lr12 (by decide)
  · have k25 := key 2 5
    rw [F.zero 0 2 (by decide)] at k25
    have hf := h52 h6p
    have r25 : ⟪x 2, x 4 - x 0⟫ < ⟪x 5, x 4 - x 0⟫ := by
      nlinarith [mul_pos hal (neg_pos.2 a5), mul_nonneg hbe (sub_nonneg.2 hf)]
    exact lexAny_of_cells F levE04 ![0, 0, 0]
      [[[(7, 0, .pos)]], [[(5, 0, .pos)], [(5, 0, .neg)]], [[(6, 0, .pos)]]]
      ⟨h7, (lt_or_gt_of_ne h5).symm, h6p⟩
      [[(1, 6, 0, .neg)], [(2, 3, 0, .neg)], [(3, 4, 0, .neg)], [(6, 4, 0, .neg)], [(2, 6, 0, .neg)],
        [(5, 3, 0, .neg)], [(2, 5, 0, .neg)]]
      ⟨r16, r23, r34, r64, r26, r53, r25⟩ [] trivial [[(1, 2), (2, 1)]] lr12 (by decide)

/-- On `r = 1` (`⟪N0, x3 - x6⟫ = 0`), `¬ FacetCellF` gives facet 7 weakly up along `x4 - x0`
(`NoCellIneqs` `L2p ≤ L1p`; identity `p (f7 x4 - f7 x0) = -f7 x1 (L1p - L2p)`). -/
theorem n7_nonneg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hno : ¬ Minimality.T24.Z0.FacetCellF F) (h0 : ⟪F.N 0, x 3 - x 6⟫ = 0) :
    0 ≤ ⟪F.N 7, x 4 - x 0⟫ := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = frameY x 1 0 2 6 := ⟨_, rfl⟩
  have H : Minimality.T24.ResidueRows.Facts Y s t :=
    hY ▸ Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3
  have hnc := Minimality.NoCell24.noCellIneqs_frameY F hs ht hx3 hno
  rw [← hY] at hnc
  have hI := hnc.2.2.2.2.2.2.1
  have c := Minimality.NoCell24.coords_of_facts H
  simp only [Minimality.NoCell24.L1p, Minimality.NoCell24.L2p, Minimality.NoCell24.cfgY,
    Minimality.NoCell24.Cfg.p, Minimality.NoCell24.Cfg.q, Minimality.NoCell24.Cfg.r] at hI
  rw [← c.1, ← c.2.1, ← c.2.2] at hI
  have aff : ∀ k i, F.f k (x i) = F.f k (x 1) + Y i 0 * (F.f k (x 0) - F.f k (x 1))
      + Y i 1 * (F.f k (x 2) - F.f k (x 1)) + Y i 2 * (F.f k (x 6) - F.f k (x 1)) := by
    intro k i; rw [hY]; exact Minimality.FacetCell236.affine_f F hs ht hx3 k i
  have a03 := aff 0 3
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at a03
  have e36 := F.inner_sub 0 3 6
  rw [h0] at e36
  have f6 := F.neg 0 6 (by decide)
  have hr1 : Y 3 2 = 1 := by
    have : (Y 3 2 - 1) * F.f 0 (x 6) = 0 := by linear_combination -a03 - e36
    have := (mul_eq_zero.1 this).resolve_right f6.ne
    linarith
  have a73 := aff 7 3
  have a74 := aff 7 4
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at a73
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at a74
  rw [hr1] at a73 hI
  have key : Y 3 0 * (F.f 7 (x 4) - F.f 7 (x 0)) =
      -F.f 7 (x 1) * (Y 3 0 * Y 4 1 - Y 3 1 * (Y 4 0 - 1) - ((1 - 1) * (Y 4 0 - 1) - Y 3 0 * Y 4 2)) := by
    linear_combination Y 3 0 * a74 + (1 - Y 4 0) * a73
  have m := F.neg 7 1 (by decide)
  have hp := H.p30
  rw [F.inner_sub]
  by_contra hneg
  push Not at hneg
  nlinarith [mul_nonneg (neg_nonneg.2 m.le) (sub_nonneg.2 hI), mul_pos hp (neg_pos.2 (sub_neg.2 hneg))]

/-! ### (3) The reduced `w63` tie Prop -/

/-- `TailFacetTieW63Open'` restricted to what `e04_rim` cannot close. -/
def TailFacetTieW63Open'' : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    Minimality.T24.Corner.CoreRestDomain x F s t → Minimality.TailSplit.Tail x →
    ⟪F.N 0, x 3 - x 6⟫ = 0 →
    ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫ → ⟪x 1, x 3 - x 6⟫ ≤ ⟪x 0, x 3 - x 6⟫ →
    ⟪x 0, x 3 - x 6⟫ ≤ ⟪x 2, x 3 - x 6⟫ →
    (¬ ∃ d1 : ℝ³, ⟪F.N 0, d1⟫ < 0 ∧ 0 < ⟪F.N 8, d1⟫ ∧ ⟪x 4 - x 0, d1⟫ < 0 ∧
        (0 < ⟪F.N 7, d1⟫ ∨ ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫)) →
    (⟪x 0, x 3 - x 6⟫ = ⟪x 2, x 3 - x 6⟫ ∨ F.f 0 (x 6) ≤ F.f 0 (x 4) ∨
      (∃ be : ℝ, 0 ≤ be ∧ x 4 - x 0 = be • F.N 8) ∨ ⟪F.N 7, x 4 - x 0⟫ = 0 ∨
      ⟪F.N 5, x 4 - x 0⟫ = 0 ∨ ⟪F.N 6, x 4 - x 0⟫ = 0 ∨
      (0 < ⟪F.N 6, x 4 - x 0⟫ ∧ F.f 8 (x 5) < F.f 8 (x 2))) →
      IsRupert (univ.image x)

theorem W63Open'_of (h : TailFacetTieW63Open'') : Minimality.TailFacetTieWeak.TailFacetTieW63Open' := by
  intro x F s t hdom hT h0 h04 h10 h02 hns
  by_cases hX : ⟪x 0, x 3 - x 6⟫ = ⟪x 2, x 3 - x 6⟫ ∨ F.f 0 (x 6) ≤ F.f 0 (x 4) ∨
      (∃ be : ℝ, 0 ≤ be ∧ x 4 - x 0 = be • F.N 8) ∨ ⟪F.N 7, x 4 - x 0⟫ = 0 ∨
      ⟪F.N 5, x 4 - x 0⟫ = 0 ∨ ⟪F.N 6, x 4 - x 0⟫ = 0 ∨
      (0 < ⟪F.N 6, x 4 - x 0⟫ ∧ F.f 8 (x 5) < F.f 8 (x 2))
  · exact h x F s t hdom hT h0 h04 h10 h02 hns hX
  · exfalso
    simp only [not_or, not_le, not_exists, not_and] at hX
    obtain ⟨hz02, hc6, hnb, h7, h5, h6, h52⟩ := hX
    have hnl : ¬ Gen.LexAny F := hdom.2.1.1.2.2.2.1
    have hno : ¬ Minimality.T24.Z0.FacetCellF F := hdom.2.1.1.2.1
    have hst := (Minimality.T24.chamber24_of_hole hdom).hst
    obtain ⟨_, _, _, _, hs, ht, hq, _⟩ := hdom
    have z02 : ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ := lt_of_le_of_ne h02 hz02
    obtain ⟨al, be, hal, hbe, hrep⟩ := cone_of_no_sector F (fun ⟨d1, a, b, c⟩ =>
      hns ⟨d1, a, b, c, Or.inr z02⟩)
    have hal' : 0 < al := by
      rcases hal.lt_or_eq with h' | h'
      · exact h'
      · exact absurd (by rw [hrep, ← h', zero_smul, zero_add]) (hnb be hbe)
    have hc3 : F.f 0 (x 4) < F.f 0 (x 3) := by
      have := F.inner_sub 0 3 6; rw [h0] at this; linarith
    have h7p : 0 < ⟪F.N 7, x 4 - x 0⟫ := lt_of_le_of_ne (n7_nonneg F hs ht hq hno h0) (Ne.symm h7)
    exact hnl (e04_rim F hrep hal' hbe hq hs.le ht hst hc3 hc6 h7p h5 h6
      (fun hp => not_lt.1 (h52 hp)))

/-- The original `w63` tie Prop from the reduced one. -/
theorem W63Open_of'' (h : TailFacetTieW63Open'') : Minimality.TailTies.TailFacetTieW63Open :=
  Minimality.TailFacetTieWeak.W63Open_of (W63Open'_of h)

end Minimality.TailFacetTieE04
