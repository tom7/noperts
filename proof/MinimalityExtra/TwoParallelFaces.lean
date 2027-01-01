module

public import MinimalityExtra
public import MinimalityExtra.TwoParallelFacesNear
public import MinimalityExtra.PentagonalBipyramid.Statements2

/-!
# A pentagonal bipyramid with two parallel faces that lie far apart

The case in which the two parallel faces are far from each other: one view direction and one tilt of it.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace TwoParallelFacesTall

open TwoParallelFaces
open Minimality.TricappedViews (Side side)
open PentagonOutline (turns_of_outline peak)

/-- The hypotheses of the theorem, without the metric. -/
structure Sol (y : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (J c k d f b m : ℝ) : Prop where
  u0 : IsOuterNormal y {0, 1, 5} (U 0)
  u1 : IsOuterNormal y {1, 2, 5} (U 1)
  u2 : IsOuterNormal y {2, 3, 5} (U 2)
  u3 : IsOuterNormal y {3, 4, 5} (U 3)
  u4 : IsOuterNormal y {0, 4, 5} (U 4)
  v0 : IsOuterNormal y {0, 1, 6} (V 0)
  v1 : IsOuterNormal y {1, 2, 6} (V 1)
  v2 : IsOuterNormal y {2, 3, 6} (V 2)
  v3 : IsOuterNormal y {3, 4, 6} (V 3)
  v4 : IsOuterNormal y {0, 4, 6} (V 4)
  hA : y 0 - y 3 = J • (y 5 - y 3) + c • (y 4 - y 3) + k • (y 6 - y 3)
  hB : y 1 - y 3 = (y 5 - y 3) - d • (y 4 - y 3) + f • (y 6 - y 3)
  hC : y 2 - y 3 = (y 5 - y 3) - b • (y 4 - y 3) + m • (y 6 - y 3)
  c0 : 0 < c
  d0 : 0 < d
  db : d < b
  df : d < f
  mf : m < f
  far : 1 + d * m / b < f
  jk : J + k ≤ 1 + J * f

variable {y : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {J c k d f b m : ℝ}

theorem Sol.delta (S : Sol y U V J c k d f b m) : 0 < b * f - m * d := by
  have b0 : 0 < b := S.d0.trans S.db
  have h := mul_lt_mul_of_pos_left S.far b0
  have e : b * (1 + d * m / b) = b + d * m := by field_simp
  linarith

theorem Sol.hA' (S : Sol y U V J c k d f b m) : y 0 - y 3 = pt y J c k := S.hA
theorem Sol.hB' (S : Sol y U V J c k d f b m) : y 1 - y 3 = pt y 1 (-d) f := by rw [S.hB, pt]; module
theorem Sol.hC' (S : Sol y U V J c k d f b m) : y 2 - y 3 = pt y 1 (-b) m := by rw [S.hC, pt]; module

/-- The normals in the coordinates. -/
structure Normals (y : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (J c k d f b m : ℝ) : Prop where
  J0 : 0 < J
  J1 : J < 1
  k0 : 0 < k
  m0 : 0 < m / b
  U0 : ∃ κ t : ℝ, 0 < κ ∧ 0 < t ∧ t < 1 ∧ ∀ α β γ, ⟪U 0, pt y α β γ⟫ = κ * (α + β * t + γ * (d * t / f))
  U1 : ∃ κ : ℝ, 0 < κ ∧ ∀ α β γ, ⟪U 1, pt y α β γ⟫ = κ * α
  U2 : ∃ κ : ℝ, 0 < κ ∧ ∀ α β γ, ⟪U 2, pt y α β γ⟫ = κ * (-(β * (m / b)) - γ)
  U3 : ∃ κ : ℝ, 0 < κ ∧ ∀ α β γ, ⟪U 3, pt y α β γ⟫ = κ * (-γ)
  U4 : ∃ κ F : ℝ, 0 < κ ∧ F < 1 ∧ J + c + k * F = 1 ∧ d - f * F > 0 ∧ ∀ α β γ, ⟪U 4, pt y α β γ⟫ = κ * (α + β + γ * F)
  V0 : ∃ κ H s : ℝ, 0 < κ ∧ 0 ≤ s ∧ s < 1 ∧ H - d * s + f = 1 ∧ (c + J * d) * s = 1 + J * f - J - k ∧
    ∀ α β γ, ⟪V 0, pt y α β γ⟫ = κ * (α * H + β * s + γ)
  V1 : ∃ κ N v : ℝ, 0 < κ ∧ v < 0 ∧ N - d * v + f = 1 ∧ ∀ α β γ, ⟪V 1, pt y α β γ⟫ = κ * (α * N + β * v + γ)
  V2 : ∃ κ : ℝ, 0 < κ ∧ ∀ α β γ, ⟪V 2, pt y α β γ⟫ = κ * (-α - β / b)
  V3 : ∃ κ : ℝ, 0 < κ ∧ ∀ α β γ, ⟪V 3, pt y α β γ⟫ = κ * (-α)
  V4 : ∃ κ I : ℝ, 0 < κ ∧ I - d + f < 1 ∧ ∀ α β γ, ⟪V 4, pt y α β γ⟫ = κ * (α * I + β + γ)

theorem normals (S : Sol y U V J c k d f b m) : Normals y U V J c k d f b m := by
  have A := S.hA'
  have B := S.hB'
  have C := S.hC'
  have D := hD' (y := y)
  have E := hE' (y := y)
  have P := hP' (y := y)
  have Q := hQ' (y := y)
  have b0 : 0 < b := S.d0.trans S.db
  have f0 : 0 < f := S.d0.trans S.df
  have J1 : J < 1 := by
    have h := (val S.u1 (i := 5) (by decide) 0 P A).2 (by decide)
    have h' := (val S.u1 (i := 5) (by decide) 3 P D).2 (by decide)
    have e1 := (val S.u1 (i := 5) (by decide) 1 P B).1 (by decide)
    have e2 := (val S.u1 (i := 5) (by decide) 2 P C).1 (by decide)
    have z : (b * f - m * d) * ⟪U 1, y 4 - y 3⟫ = 0 := by linear_combination m * e1 - f * e2
    have hΔ : 0 < b * f - m * d := S.delta
    have ze : ⟪U 1, y 4 - y 3⟫ = 0 := (mul_eq_zero.1 z).resolve_left hΔ.ne'
    have zg : ⟪U 1, y 6 - y 3⟫ = 0 := by
      rw [ze] at e1
      exact (mul_eq_zero.1 (show f * ⟪U 1, y 6 - y 3⟫ = 0 by linear_combination e1)).resolve_left f0.ne'
    rw [ze, zg] at h h'
    nlinarith
  have U1 : ∃ κ : ℝ, 0 < κ ∧ ∀ α β γ, ⟪U 1, pt y α β γ⟫ = κ * α := by
    have h' := (val S.u1 (i := 5) (by decide) 3 P D).2 (by decide)
    have e1 := (val S.u1 (i := 5) (by decide) 1 P B).1 (by decide)
    have e2 := (val S.u1 (i := 5) (by decide) 2 P C).1 (by decide)
    have z : (b * f - m * d) * ⟪U 1, y 4 - y 3⟫ = 0 := by linear_combination m * e1 - f * e2
    have hΔ : 0 < b * f - m * d := S.delta
    have ze : ⟪U 1, y 4 - y 3⟫ = 0 := (mul_eq_zero.1 z).resolve_left hΔ.ne'
    have zg : ⟪U 1, y 6 - y 3⟫ = 0 := by
      rw [ze] at e1
      exact (mul_eq_zero.1 (show f * ⟪U 1, y 6 - y 3⟫ = 0 by linear_combination e1)).resolve_left f0.ne'
    exact ⟨⟪U 1, y 5 - y 3⟫, by linarith, fun α β γ => by rw [inner_pt, ze, zg]; ring⟩
  have U3 : ∃ κ : ℝ, 0 < κ ∧ (∀ α β γ, ⟪U 3, pt y α β γ⟫ = κ * (-γ)) := by
    have e1 := (val S.u3 (i := 3) (by decide) 4 D E).1 (by decide)
    have e2 := (val S.u3 (i := 3) (by decide) 5 D P).1 (by decide)
    have h := (val S.u3 (i := 3) (by decide) 1 D B).2 (by decide)
    have ze : ⟪U 3, y 4 - y 3⟫ = 0 := by linarith
    have zp : ⟪U 3, y 5 - y 3⟫ = 0 := by linarith
    rw [ze, zp] at h
    have : ⟪U 3, y 6 - y 3⟫ < 0 := by
      by_contra hn
      push Not at hn
      nlinarith [mul_nonneg f0.le hn]
    exact ⟨-⟪U 3, y 6 - y 3⟫, by linarith, fun α β γ => by rw [inner_pt, ze, zp]; ring⟩
  have k0 : 0 < k := by
    obtain ⟨κ, κ0, h⟩ := U3
    have h' := (val S.u3 (i := 3) (by decide) 0 D A).2 (by decide)
    have e := h J c k
    rw [inner_pt] at e
    have : κ * -k < 0 := by linarith
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg κ0.le (neg_nonneg.2 hn)]
  have V3 : ∃ κ : ℝ, 0 < κ ∧ (∀ α β γ, ⟪V 3, pt y α β γ⟫ = κ * (-α)) := by
    have e1 := (val S.v3 (i := 3) (by decide) 4 D E).1 (by decide)
    have e2 := (val S.v3 (i := 3) (by decide) 6 D Q).1 (by decide)
    have h := (val S.v3 (i := 3) (by decide) 5 D P).2 (by decide)
    have ze : ⟪V 3, y 4 - y 3⟫ = 0 := by linarith
    have zg : ⟪V 3, y 6 - y 3⟫ = 0 := by linarith
    exact ⟨-⟪V 3, y 5 - y 3⟫, by linarith, fun α β γ => by rw [inner_pt, ze, zg]; ring⟩
  have J0 : 0 < J := by
    obtain ⟨κ, κ0, h⟩ := V3
    have h' := (val S.v3 (i := 3) (by decide) 0 D A).2 (by decide)
    have e := h J c k
    rw [inner_pt] at e
    have : κ * -J < 0 := by linarith
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg κ0.le (neg_nonneg.2 hn)]
  have cJ : 0 < c + J * d := add_pos S.c0 (mul_pos J0 S.d0)
  have mb0 : 0 < m / b := by
    have h := (val S.u2 (i := 3) (by decide) 4 D E).2 (by decide)
    have h2 := (val S.u2 (i := 3) (by decide) 5 D P).1 (by decide)
    have e2 := (val S.u2 (i := 3) (by decide) 2 D C).1 (by decide)
    have h3 := (val S.u2 (i := 3) (by decide) 1 D B).2 (by decide)
    set E' := ⟪U 2, y 4 - y 3⟫ with hE
    set G' := ⟪U 2, y 6 - y 3⟫ with hG
    have zp : ⟪U 2, y 5 - y 3⟫ = 0 := by linarith
    rw [zp] at e2 h3
    have eE : E' = m / b * G' := by
      rw [div_mul_eq_mul_div, eq_div_iff b0.ne']; linear_combination (-1) * e2
    have hΔ : 0 < b * f - m * d := S.delta
    have G0 : G' < 0 := by
      have : G' * (b * f - m * d) = b * (-d * E' + f * G') := by
        rw [eE]; field_simp; ring
      have : G' * (b * f - m * d) < 0 := by rw [this]; exact mul_neg_of_pos_of_neg b0 (by linarith)
      exact neg_of_mul_neg_left this hΔ.le
    have : m / b * G' < 0 := by rw [← eE]; linarith
    exact pos_of_mul_neg_left this G0.le
  refine ⟨J0, J1, k0, mb0, ?_, U1, ?_, U3, ?_, ?_, ?_, ?_, V3, ?_⟩
  · have e1 := (val S.u0 (i := 5) (by decide) 1 P B).1 (by decide)
    have e2 := (val S.u0 (i := 5) (by decide) 0 P A).1 (by decide)
    have h := (val S.u0 (i := 5) (by decide) 3 P D).2 (by decide)
    set κ := ⟪U 0, y 5 - y 3⟫ with hκ
    set E' := ⟪U 0, y 4 - y 3⟫ with hE
    set G' := ⟪U 0, y 6 - y 3⟫ with hG
    have κ0 : 0 < κ := by linarith
    have eG : G' = d * E' / f := by
      rw [eq_div_iff f0.ne']; linear_combination e1
    have E0 : 0 < E' := by
      have : E' * (c * f + k * d) = (1 - J) * κ * f := by
        rw [eG] at e2
        field_simp at e2
        linear_combination e2
      have p1 : 0 < c * f + k * d := add_pos (mul_pos S.c0 f0) (mul_pos k0 S.d0)
      have p2 : 0 < (1 - J) * κ * f := mul_pos (mul_pos (sub_pos.2 J1) κ0) f0
      exact pos_of_mul_pos_left (this ▸ p2) p1.le
    have hE4 := (val S.u0 (i := 5) (by decide) 4 P E).2 (by decide)
    refine ⟨κ, E' / κ, κ0, div_pos E0 κ0, (div_lt_one κ0).2 (by linarith), fun α β γ => ?_⟩
    rw [inner_pt, ← hκ, ← hE, ← hG, eG]
    field_simp
  · have e1 := (val S.u2 (i := 3) (by decide) 5 D P).1 (by decide)
    have e2 := (val S.u2 (i := 3) (by decide) 2 D C).1 (by decide)
    have h := (val S.u2 (i := 3) (by decide) 1 D B).2 (by decide)
    have zp : ⟪U 2, y 5 - y 3⟫ = 0 := by linarith
    rw [zp] at e2 h
    set E' := ⟪U 2, y 4 - y 3⟫ with hE
    set G' := ⟪U 2, y 6 - y 3⟫ with hG
    have eE : E' = m * G' / b := by
      rw [eq_div_iff b0.ne']; linear_combination (-1) * e2
    have G0 : G' < 0 := by
      have : G' * (b * f - m * d) = b * (-d * E' + f * G') := by
        rw [eE]; field_simp; ring
      have hΔ : 0 < b * f - m * d := S.delta
      have : G' * (b * f - m * d) < 0 := by rw [this]; exact mul_neg_of_pos_of_neg b0 (by linarith)
      exact neg_of_mul_neg_left this hΔ.le
    refine ⟨-G', neg_pos.2 G0, fun α β γ => ?_⟩
    rw [inner_pt, zp, ← hE, ← hG, eE]
    field_simp
    ring
  · have e1 := (val S.u4 (i := 5) (by decide) 4 P E).1 (by decide)
    have e2 := (val S.u4 (i := 5) (by decide) 0 P A).1 (by decide)
    have h := (val S.u4 (i := 5) (by decide) 3 P D).2 (by decide)
    have hq := (val S.u4 (i := 5) (by decide) 6 P Q).2 (by decide)
    have hb := (val S.u4 (i := 5) (by decide) 1 P B).2 (by decide)
    set κ := ⟪U 4, y 5 - y 3⟫ with hκ
    set E' := ⟪U 4, y 4 - y 3⟫ with hE
    set G' := ⟪U 4, y 6 - y 3⟫ with hG
    have κ0 : 0 < κ := by linarith
    have eE : E' = κ := by linarith
    rw [eE] at e2 hb
    refine ⟨κ, G' / κ, κ0, (div_lt_one κ0).2 (by linarith), ?_, ?_, fun α β γ => ?_⟩
    · field_simp
      linear_combination e2
    · have : d - f * (G' / κ) = (d * κ - f * G') / κ := by field_simp
      rw [this]
      exact div_pos (by linarith) κ0
    · rw [inner_pt, ← hκ, ← hE, ← hG, eE]
      field_simp
  · have e1 := (val S.v0 (i := 6) (by decide) 1 Q B).1 (by decide)
    have e2 := (val S.v0 (i := 6) (by decide) 0 Q A).1 (by decide)
    have h := (val S.v0 (i := 6) (by decide) 3 Q D).2 (by decide)
    have he := (val S.v0 (i := 6) (by decide) 4 Q E).2 (by decide)
    set P' := ⟪V 0, y 5 - y 3⟫ with hP
    set E' := ⟪V 0, y 4 - y 3⟫ with hE
    set κ := ⟪V 0, y 6 - y 3⟫ with hκ
    have κ0 : 0 < κ := by linarith
    have E0 : 0 ≤ E' := by
      have : E' * (c + J * d) = κ * (1 + J * f - J - k) := by linear_combination e2 - J * e1
      have p : 0 ≤ κ * (1 + J * f - J - k) := mul_nonneg κ0.le (by linarith [S.jk])
      exact nonneg_of_mul_nonneg_left (this ▸ p) cJ
    have es : (c + J * d) * (E' / κ) = 1 + J * f - J - k := by
      rw [mul_div_assoc', div_eq_iff κ0.ne']; linear_combination e2 - J * e1
    refine ⟨κ, P' / κ, E' / κ, κ0, div_nonneg E0 κ0.le, (div_lt_one κ0).2 (by linarith), ?_, es, fun α β γ => ?_⟩
    · field_simp
      linear_combination e1
    · rw [inner_pt, ← hP, ← hE, ← hκ]
      field_simp
  · have e1 := (val S.v1 (i := 6) (by decide) 1 Q B).1 (by decide)
    have e2 := (val S.v1 (i := 6) (by decide) 2 Q C).1 (by decide)
    have h := (val S.v1 (i := 6) (by decide) 3 Q D).2 (by decide)
    set P' := ⟪V 1, y 5 - y 3⟫ with hP
    set E' := ⟪V 1, y 4 - y 3⟫ with hE
    set κ := ⟪V 1, y 6 - y 3⟫ with hκ
    have κ0 : 0 < κ := by linarith
    have E0 : E' < 0 := by
      have : E' * (b - d) = κ * (m - f) := by linear_combination e1 - e2
      have p : E' * (b - d) < 0 := by rw [this]; exact mul_neg_of_pos_of_neg κ0 (sub_neg.2 S.mf)
      exact neg_of_mul_neg_left p (sub_pos.2 S.db).le
    refine ⟨κ, P' / κ, E' / κ, κ0, div_neg_of_neg_of_pos E0 κ0, ?_, fun α β γ => ?_⟩
    · field_simp
      linear_combination e1
    · rw [inner_pt, ← hP, ← hE, ← hκ]
      field_simp
  · have e1 := (val S.v2 (i := 3) (by decide) 6 D Q).1 (by decide)
    have e2 := (val S.v2 (i := 3) (by decide) 2 D C).1 (by decide)
    have h := (val S.v2 (i := 3) (by decide) 5 D P).2 (by decide)
    have zg : ⟪V 2, y 6 - y 3⟫ = 0 := by linarith
    rw [zg] at e2
    have eE : ⟪V 2, y 4 - y 3⟫ = ⟪V 2, y 5 - y 3⟫ / b := by
      rw [eq_div_iff b0.ne']; linear_combination (-1) * e2
    refine ⟨-⟪V 2, y 5 - y 3⟫, by linarith, fun α β γ => ?_⟩
    rw [inner_pt, zg, eE]
    ring
  · have e1 := (val S.v4 (i := 6) (by decide) 4 Q E).1 (by decide)
    have h := (val S.v4 (i := 6) (by decide) 3 Q D).2 (by decide)
    set κ := ⟪V 4, y 6 - y 3⟫ with hκ
    have κ0 : 0 < κ := by linarith
    have eE : ⟪V 4, y 4 - y 3⟫ = κ := by linarith
    have hb := (val S.v4 (i := 6) (by decide) 1 Q B).2 (by decide)
    have hI : ⟪V 4, y 5 - y 3⟫ / κ - d + f < 1 := by
      rw [eE] at hb
      have : ⟪V 4, y 5 - y 3⟫ / κ < 1 + d - f := by rw [div_lt_iff₀ κ0]; linear_combination hb
      linarith
    refine ⟨κ, ⟪V 4, y 5 - y 3⟫ / κ, κ0, hI, fun α β γ => ?_⟩
    rw [inner_pt, eE, ← hκ]
    field_simp

/-! ### The views -/

/-- The bound on `k` when the face `3 4 5`, `0 4 5` corner is seen from the far side. -/
private theorem k_bound {J c k d f F s : ℝ} (k0 : 0 < k) (cJ : 0 < c + J * d) (f1 : 1 < f) (df : d < f) (s1 : s < 1)
    (eF : J + c + k * F = 1) (es : (c + J * d) * s = 1 + J * f - J - k) (K : 0 ≤ 1 - d + F * (f - 1)) : J * (f - 1) ≤ k := by
  have h1 : (c + J * d) * s < (c + J * d) * 1 := mul_lt_mul_of_pos_left s1 cJ
  have h2 : J * (f - d) < k * (1 - F) := by linear_combination h1 - es + eF
  have h3 : k * ((1 - F) * (f - 1)) ≤ k * (f - d) := mul_le_mul_of_nonneg_left (by linear_combination K) k0.le
  have h4 : J * (f - d) * (f - 1) < k * (1 - F) * (f - 1) := mul_lt_mul_of_pos_right h2 (sub_pos.2 f1)
  have h5 : (f - d) * (J * (f - 1)) < (f - d) * k := by linear_combination h4 + h3
  exact (lt_of_mul_lt_mul_left h5 (sub_pos.2 df).le).le

set_option maxHeartbeats 1000000 in
theorem main (S : Sol y U V J c k d f b m) : IsLocallyRupert (univ.image y) := by
  by_contra hL
  have N := normals S
  obtain ⟨κ0, t, p0, t0, t1, U0⟩ := N.U0
  obtain ⟨κ1, p1, U1⟩ := N.U1
  obtain ⟨κ2, p2, U2⟩ := N.U2
  obtain ⟨κ3, p3, U3⟩ := N.U3
  obtain ⟨κ4, F, p4, F1, eF, dF, U4⟩ := N.U4
  obtain ⟨μ0, H, s, q0, s0, s1, eH, es, V0⟩ := N.V0
  obtain ⟨μ1, N1, v, q1, v0, eN, V1⟩ := N.V1
  obtain ⟨μ2, q2, V2⟩ := N.V2
  obtain ⟨μ3, q3, V3⟩ := N.V3
  obtain ⟨μ4, I, q4, hI, V4⟩ := N.V4
  have J0 := N.J0
  have J1 := N.J1
  have k0 := N.k0
  have m0 := N.m0
  have b0 : 0 < b := S.d0.trans S.db
  have f0 : 0 < f := S.d0.trans S.df
  have d0 := S.d0
  have mpos : 0 < m := by
    have := mul_pos m0 b0
    rwa [div_mul_cancel₀ m b0.ne'] at this
  have dmb : d * m / b = d * (m / b) := by ring
  have f1 : 1 + d * (m / b) < f := dmb ▸ S.far
  have f1' : 1 < f := by linarith [mul_pos d0 m0]
  have dtf : d * t / f < 1 := by
    rw [div_lt_one f0]
    linarith [mul_lt_mul_of_pos_left t1 d0, S.df]
  have A := S.hA'
  have B := S.hB'
  have C := S.hC'
  have D := hD' (y := y)
  have E := hE' (y := y)
  have P := hP' (y := y)
  have Q := hQ' (y := y)
  set Z := ⟪y 5 - y 3, y 5 - y 3⟫ with hZ
  set W := ⟪y 4 - y 3, y 4 - y 3⟫ with hW
  set G := ⟪y 6 - y 3, y 6 - y 3⟫ with hG
  set Y := ⟪y 5 - y 3, y 4 - y 3⟫ with hY
  set X := ⟪y 5 - y 3, y 6 - y 3⟫ with hX
  set T := ⟪y 4 - y 3, y 6 - y 3⟫ with hT
  have gr : ∀ a1 a2 a3 b1 b2 b3 : ℝ, ⟪pt y a1 a2 a3, pt y b1 b2 b3⟫ = a1 * b1 * Z + a2 * b2 * W + a3 * b3 * G +
      (a1 * b2 + a2 * b1) * Y + (a1 * b3 + a3 * b1) * X + (a2 * b3 + a3 * b2) * T := gram
  have ht : ∀ {j : Fin 7} {b1 b2 b3 : ℝ}, y j - y 3 = pt y b1 b2 b3 → ∀ a1 a2 a3 : ℝ, ⟪pt y a1 a2 a3, y j⟫ = ⟪pt y a1 a2 a3, y 3⟫ +
      (a1 * b1 * Z + a2 * b2 * W + a3 * b3 * G + (a1 * b2 + a2 * b1) * Y + (a1 * b3 + a3 * b1) * X + (a2 * b3 + a3 * b2) * T) := by
    intro j b1 b2 b3 e a1 a2 a3
    rw [height, e, gr]
  have e0 : y 4 - y 3 ≠ 0 := by
    intro h
    have h' := U2 0 1 0
    rw [← E, h, inner_zero_right] at h'
    have := (mul_eq_zero.1 h'.symm).resolve_left p2.ne'
    linarith
  have W0 : 0 < W := real_inner_self_pos.2 e0
  have g0 : y 6 - y 3 ≠ 0 := by
    intro h
    have h' := U3 0 0 1
    rw [← Q, h, inner_zero_right] at h'
    have := (mul_eq_zero.1 h'.symm).resolve_left p3.ne'
    linarith
  have G0 : 0 < G := real_inner_self_pos.2 g0
  -- a quadrilateral next to `e`
  obtain ⟨r, r0, rf⟩ : ∃ r : ℝ, 0 < r ∧ 0 < f - 1 - r := ⟨(f - 1) / 2, by linarith, by linarith⟩
  have quad : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ (Y - (Y - d * W + f * T)) + ε * -((Z + X * r) - ((Z - d * Y + f * X) + (X - d * T + f * G) * r)) ∧
      0 ≤ Y + ε * -(Z + X * r) ∧ 0 ≤ (T - (Y - d * W + f * T)) + ε * -((X + G * r) - ((Z - d * Y + f * X) + (X - d * T + f * G) * r)) ∧
      0 ≤ T + ε * -(X + G * r) := by
    filter_upwards [self_mem_nhdsWithin, ev_pos (a := t) (b := -1 - r * (d * t / f)) (.inl t0),
      ev_neg (a := -(m / b)) (b := r) (.inl (neg_neg_of_pos m0)),
      ev_pos (a := 1) (b := -1 - r * F) (.inl one_pos),
      ev_pos (a := s) (b := -H - r) (by
        rcases s0.lt_or_eq with h | h
        · exact .inl h
        · refine .inr ⟨h.symm, ?_⟩
          rw [← h] at eH
          linarith),
      ev_neg (a := v) (b := -N1 - r) (.inl v0),
      ev_neg (a := -(1 / b)) (b := 1) (.inl (neg_neg_of_pos (one_div_pos.2 b0))),
      ev_pos (a := W) (b := -(Y + r * T)) (.inl W0)] with ε (ε0 : 0 < ε) a1 a2 a4 b0' b1 b2 hW'
    have u0 : 0 < ⟪U 0, pt y (-ε) 1 (-(ε * r))⟫ := by
      rw [U0]; exact mul_pos p0 (by linear_combination a1)
    have u1 : ⟪U 1, pt y (-ε) 1 (-(ε * r))⟫ < 0 := by rw [U1]; exact mul_neg_of_pos_of_neg p1 (neg_neg_of_pos ε0)
    have u2 : ⟪U 2, pt y (-ε) 1 (-(ε * r))⟫ < 0 := by
      rw [U2]; exact mul_neg_of_pos_of_neg p2 (by linear_combination a2)
    have u3 : 0 < ⟪U 3, pt y (-ε) 1 (-(ε * r))⟫ := by rw [U3, neg_neg]; exact mul_pos p3 (mul_pos ε0 r0)
    have v0' : 0 < ⟪V 0, pt y (-ε) 1 (-(ε * r))⟫ := by rw [V0]; exact mul_pos q0 (by linear_combination b0')
    have v1' : ⟪V 1, pt y (-ε) 1 (-(ε * r))⟫ < 0 := by rw [V1]; exact mul_neg_of_pos_of_neg q1 (by linear_combination b1)
    have v2' : ⟪V 2, pt y (-ε) 1 (-(ε * r))⟫ < 0 := by rw [V2]; exact mul_neg_of_pos_of_neg q2 (by linear_combination b2)
    have v3' : 0 < ⟪V 3, pt y (-ε) 1 (-(ε * r))⟫ := by rw [V3, neg_neg]; exact mul_pos q3 ε0
    have O : HasOutline y (pt y (-ε) 1 (-(ε * r))) ![1, 5, 3, 6] := by
      refine ⟨ne_zero_of_inner u0, fun i => ?_⟩
      fin_cases i
      exacts [side S.u0 S.u1 u0 u1 1 5 (by decide), side S.u3 S.u2 u3 u2 5 3 (by decide), side S.v3 S.v2 v3' v2' 3 6 (by decide),
        side S.v0 S.v1 v0' v1' 6 1 (by decide)]
    have pk' := fun p => pk (by decide) (by decide : Function.Injective ![(1 : Fin 7), 5, 3, 6]) O hL p
    have hb := ht B (-ε) 1 (-(ε * r))
    have hd := ht D (-ε) 1 (-(ε * r))
    have hp := ht P (-ε) 1 (-(ε * r))
    have hq := ht Q (-ε) 1 (-(ε * r))
    set h3 := ⟪pt y (-ε) 1 (-(ε * r)), y 3⟫
    set hB := ⟪pt y (-ε) 1 (-(ε * r)), y 1⟫ with ehB
    set hP := ⟪pt y (-ε) 1 (-(ε * r)), y 5⟫ with ehP
    set hQ := ⟪pt y (-ε) 1 (-(ε * r)), y 6⟫ with ehQ
    have cross : 0 < (hP - hB) + f * (hQ - h3) := by
      have e : (hP - hB) + f * (hQ - h3) = d * (W + ε * -(Y + r * T)) := by rw [hp, hb, hq]; ring
      rw [e]; exact mul_pos d0 hW'
    let Pk : Fin 4 → Prop := fun i => ⟪pt y (-ε) 1 (-(ε * r)), y (![1, 5, 3, 6] (i - 1))⟫ ≤ ⟪pt y (-ε) 1 (-(ε * r)), y (![(1 : Fin 7), 5, 3, 6] i)⟫ ∧
      ⟪pt y (-ε) 1 (-(ε * r)), y (![(1 : Fin 7), 5, 3, 6] (i + 1))⟫ ≤ ⟪pt y (-ε) 1 (-(ε * r)), y (![1, 5, 3, 6] i)⟫
    have one : ∀ q : Fin 4, ∃ i : Fin 4, i ≠ q ∧ i ≠ q + 1 ∧ Pk i := fun q => by
      obtain ⟨i, n1, n2, h1, h2⟩ := pk' q
      exact ⟨i, n1, n2, h1, h2⟩
    have two : ∀ q i j : Fin 4, (∀ l : Fin 4, l ≠ q → l ≠ q + 1 → l = i ∨ l = j) → Pk i ∨ Pk j := fun q i j h => by
      obtain ⟨l, n1, n2, hl⟩ := one q
      rcases h l n1 n2 with rfl | rfl
      exacts [.inl hl, .inr hl]
    have pq : (hB ≤ hP ∧ h3 ≤ hP) ∧ (hB ≤ hQ ∧ h3 ≤ hQ) := by
      have w0 := two 0 2 3 (by decide)
      have w1 := two 1 3 0 (by decide)
      have w2 := two 2 0 1 (by decide)
      have w3 := two 3 1 2 (by decide)
      have : (Pk 0 ∧ Pk 2) ∨ (Pk 1 ∧ Pk 3) := by tauto
      rcases this with ⟨k0, k2⟩ | ⟨k1, k3⟩
      · exfalso
        have g1 : hP ≤ hB := k0.2
        have g2 : hQ ≤ h3 := k2.2
        linarith [mul_le_mul_of_nonneg_left (sub_nonpos.2 g2) f0.le]
      · exact ⟨⟨k1.1, k1.2⟩, ⟨k3.2, k3.1⟩⟩
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := pq
    exact ⟨by linear_combination g1 + hp - hb, by linear_combination g2 + hp, by linear_combination g3 + hq - hb, by linear_combination g4 + hq⟩
  have dW : 0 ≤ d * W - f * T := by
    have := lim (quad.mono fun ε h => h.1)
    linear_combination this
  have T0 : 0 ≤ T := lim (quad.mono fun ε h => h.2.2.2)
  have eB1 : Y - d * W + f * T ≤ T := by
    have := lim (quad.mono fun ε h => h.2.2.1)
    linarith
  -- the pentagon next to `e`
  have WT : T < W := by
    have h1 : d * T ≤ f * T := mul_le_mul_of_nonneg_right S.df.le T0
    rcases T0.lt_or_eq with h | h
    · have : d * T < f * T := mul_lt_mul_of_pos_right S.df h
      exact lt_of_mul_lt_mul_left (by linarith) d0.le
    · linarith
  have WC : 0 < b * W - m * T := by
    have hΔ : 0 < b * f - m * d := S.delta
    have h1 : d * (b * W - m * T) = b * (d * W - f * T) + T * (b * f - m * d) := by ring
    have : 0 < d * (b * W - m * T) := by
      rcases T0.lt_or_eq with h | h
      · rw [h1]; exact add_pos_of_nonneg_of_pos (mul_nonneg b0.le dW) (mul_pos h hΔ)
      · rw [← h, mul_zero, sub_zero]; exact mul_pos d0 (mul_pos b0 W0)
    exact pos_of_mul_pos_right this d0.le
  have pent : ∀ r : ℝ, f ≤ r → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 ≤ ((Y - d * W + f * T) - T) + ε * (((Z - d * Y + f * X) + r * (X - d * T + f * G)) - (X + r * G)) := by
    intro r rf
    have r0 : 0 < r := f0.trans_le rf
    filter_upwards [self_mem_nhdsWithin, ev_pos (a := t) (b := 1 + r * (d * t / f)) (.inl t0),
      ev_neg (a := -(m / b)) (b := -r) (.inl (neg_neg_of_pos m0)),
      ev_pos (a := 1) (b := 1 + r * F) (.inl one_pos), ev_pos (a := s) (b := H + r) (by
        rcases s0.lt_or_eq with h | h
        · exact .inl h
        · refine .inr ⟨h.symm, ?_⟩
          rw [← h] at eH
          linarith), ev_neg (a := v) (b := N1 + r) (.inl v0),
      ev_neg (a := -(1 / b)) (b := -1) (.inl (neg_neg_of_pos (one_div_pos.2 b0))),
      ev_pos (a := 1) (b := I + r) (.inl one_pos),
      ev_pos (a := W - T) (b := (Y + r * T) - (X + r * G)) (.inl (sub_pos.2 WT)),
      ev_pos (a := b * W - m * T) (b := b * (Y + r * T) - m * (X + r * G)) (.inl WC)] with ε (ε0 : 0 < ε) a1 a2 a4 b0' b1 b2 b4 hQE hCP
    have u0 : 0 < ⟪U 0, pt y ε 1 (ε * r)⟫ := by rw [U0]; exact mul_pos p0 (by linear_combination a1)
    have u1 : 0 < ⟪U 1, pt y ε 1 (ε * r)⟫ := by rw [U1]; exact mul_pos p1 ε0
    have u2 : ⟪U 2, pt y ε 1 (ε * r)⟫ < 0 := by rw [U2]; exact mul_neg_of_pos_of_neg p2 (by linear_combination a2)
    have u3 : ⟪U 3, pt y ε 1 (ε * r)⟫ < 0 := by rw [U3]; exact mul_neg_of_pos_of_neg p3 (neg_neg_of_pos (mul_pos ε0 r0))
    have u4 : 0 < ⟪U 4, pt y ε 1 (ε * r)⟫ := by rw [U4]; exact mul_pos p4 (by linear_combination a4)
    have v0' : 0 < ⟪V 0, pt y ε 1 (ε * r)⟫ := by rw [V0]; exact mul_pos q0 (by linear_combination b0')
    have v1' : ⟪V 1, pt y ε 1 (ε * r)⟫ < 0 := by rw [V1]; exact mul_neg_of_pos_of_neg q1 (by linear_combination b1)
    have v3' : ⟪V 3, pt y ε 1 (ε * r)⟫ < 0 := by rw [V3]; exact mul_neg_of_pos_of_neg q3 (neg_neg_of_pos ε0)
    have v4' : 0 < ⟪V 4, pt y ε 1 (ε * r)⟫ := by rw [V4]; exact mul_pos q4 (by linear_combination b4)
    have O : HasOutline y (pt y ε 1 (ε * r)) ![1, 2, 5, 4, 6] := by
      refine ⟨ne_zero_of_inner u0, fun i => ?_⟩
      fin_cases i
      exacts [side S.u1 S.v1 u1 v1' 1 2 (by decide), side S.u1 S.u2 u1 u2 2 5 (by decide), side S.u4 S.u3 u4 u3 5 4 (by decide),
        side S.v4 S.v3 v4' v3' 4 6 (by decide), side S.v0 S.v1 v0' v1' 6 1 (by decide)]
    have hb := ht B ε 1 (ε * r)
    have hc := ht C ε 1 (ε * r)
    have he := ht E ε 1 (ε * r)
    have hp := ht P ε 1 (ε * r)
    have hq := ht Q ε 1 (ε * r)
    have QE : ⟪pt y ε 1 (ε * r), y 6⟫ < ⟪pt y ε 1 (ε * r), y 4⟫ := by
      rw [hq, he]; linear_combination hQE
    have CP : ⟪pt y ε 1 (ε * r), y 2⟫ < ⟪pt y ε 1 (ε * r), y 5⟫ := by
      rw [hc, hp]; linear_combination hCP
    have BQ : ⟪pt y ε 1 (ε * r), y 6⟫ ≤ ⟪pt y ε 1 (ε * r), y 1⟫ := by
      by_contra hn
      push Not at hn
      obtain ⟨i, n1, n2, h1, h2⟩ := pk (by decide) (by decide : Function.Injective ![(1 : Fin 7), 2, 5, 4, 6]) O hL (2 : Fin 5)
      have : i = 0 ∨ i = 1 ∨ i = 4 := (by decide : ∀ j : Fin 5, j ≠ 2 → j ≠ 2 + 1 → j = 0 ∨ j = 1 ∨ j = 4) i n1 n2
      rcases this with rfl | rfl | rfl
      · exact absurd (show ⟪pt y ε 1 (ε * r), y 6⟫ ≤ ⟪pt y ε 1 (ε * r), y 1⟫ from h1) (not_le.2 hn)
      · exact absurd (show ⟪pt y ε 1 (ε * r), y 5⟫ ≤ ⟪pt y ε 1 (ε * r), y 2⟫ from h2) (not_le.2 CP)
      · exact absurd (show ⟪pt y ε 1 (ε * r), y 4⟫ ≤ ⟪pt y ε 1 (ε * r), y 6⟫ from h1) (not_le.2 QE)
    rw [hq, hb] at BQ
    linear_combination BQ
  have eB : Y - d * W + f * T = T := le_antisymm eB1 (by linarith [lim (pent f le_rfl)])
  have gn : G ≤ X - d * T + f * G := by
    have h : ∀ r : ℝ, f ≤ r → 0 ≤ ((Z - d * Y + f * X) - X) + r * (X - d * T + f * G - G) := fun r rf => by
      refine lim (b := 0) ((pent r rf).and self_mem_nhdsWithin |>.mono fun ε ⟨h, (ε0 : 0 < ε)⟩ => ?_)
      rw [mul_zero, add_zero]
      rw [eB, sub_self, zero_add] at h
      have := nonneg_of_mul_nonneg_right h ε0
      linear_combination this
    by_contra hn
    push Not at hn
    set a := (Z - d * Y + f * X) - X
    set n := X - d * T + f * G - G with en
    have n0 : n < 0 := by linarith
    have r0 : 0 ≤ (|a| + 1) / -n := div_nonneg (by positivity) (neg_pos.2 n0).le
    have := h (f + (|a| + 1) / -n) (by linarith)
    have e : (f + (|a| + 1) / -n) * n = f * n - (|a| + 1) := by
      have := n0.ne
      field_simp
      ring
    rw [e] at this
    linarith [le_abs_self a, mul_neg_of_pos_of_neg f0 n0]
  -- the view from `x 6` to `x 1`, parallel to the normal of the two faces, and a tilt of it
  set n := pt y 1 (-d) (f - 1) with en
  have n0 : n ≠ 0 := by
    intro h
    have h' := U1 1 (-d) (f - 1)
    rw [← en, h, inner_zero_right] at h'
    linarith
  set L := ⟪n, n⟫ with hLn
  have L0 : 0 < L := real_inner_self_pos.2 n0
  set g := ⟪n, y 6 - y 3⟫ with hg
  have ne0 : ⟪n, y 4 - y 3⟫ = 0 := by
    rw [E, en, gr]; linear_combination eB
  have g_eq : g = X - d * T + f * G - G := by
    rw [hg, Q, en, gr]; ring
  have gg : 0 ≤ g := by linarith
  have np : ⟪n, y 5 - y 3⟫ = L - (f - 1) * g := by
    have h : L = 1 * ⟪n, y 5 - y 3⟫ + -d * ⟪n, y 4 - y 3⟫ + (f - 1) * g := inner_pt n 1 (-d) (f - 1)
    rw [ne0] at h
    linear_combination -h
  have nf : ∀ α β γ : ℝ, ⟪n, pt y α β γ⟫ = α * (L - (f - 1) * g) + γ * g := by
    intro α β γ
    rw [inner_pt, ne0, np, ← hg]; ring
  obtain ⟨δ, ⟨⟨⟨δ0 : 0 < δ, δ1⟩, δF⟩, δC⟩⟩ : ∃ δ : ℝ, ((0 < δ ∧ -1 + δ * 1 < 0) ∧ δ ≠ F) ∧
      0 < ((b - d) * T + (f - m) * G) + δ * ((d - b) * W + (m - f) * T) := by
    have hF : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≠ F := by
      rcases le_or_gt F 0 with h | h
      · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        exact (h.trans_lt hδ).ne'
      · have : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < F := nhdsWithin_le_nhds (eventually_lt_nhds h)
        exact this.mono fun _ h => h.ne
    have pos : 0 < (b - d) * T + (f - m) * G :=
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 S.db.le) T0) (mul_pos (sub_pos.2 S.mf) G0)
    exact ((((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and (ev_neg (a := -1) (b := 1) (.inl (by norm_num)))).and hF).and
      (ev_pos (.inl pos))).exists
  set w := pt y 0 δ (-1) with ew
  -- heights relative to each other
  have diff : ∀ (ε : ℝ) {i j : Fin 7} {a1 a2 a3 b1 b2 b3 : ℝ}, y i - y 3 = pt y a1 a2 a3 → y j - y 3 = pt y b1 b2 b3 →
      ∀ α β γ : ℝ, α = a1 - b1 → β = a2 - b2 → γ = a3 - b3 →
      0 < (α * (L - (f - 1) * g) + γ * g) + ε * ⟪w, pt y α β γ⟫ → ⟪n + ε • w, y j⟫ < ⟪n + ε • w, y i⟫ := by
    intro ε i j a1 a2 a3 b1 b2 b3 ei ej α β γ q1 q2 q3 h
    have e : y i - y j = pt y α β γ := by
      rw [← sub_sub_sub_cancel_right (y i) (y j) (y 3), ei, ej, q1, q2, q3]; simp only [pt]; module
    rw [← sub_pos, ← inner_sub_right, e, inner_add_left, real_inner_smul_left, nf]
    exact h
  have eu : ∀ ε : ℝ, n + ε • w = pt y 1 (-d + ε * δ) (f - 1 - ε) := by
    intro ε; rw [en, ew]; simp only [pt]; module
  have K4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 < (1 - d + F * (f - 1)) + ε * (δ - F) ∧ 0 ≤ 1 - d + F * (f - 1)) ∨
      (1 - d + F * (f - 1)) + ε * (δ - F) < 0 := by
    rcases lt_trichotomy (1 - d + F * (f - 1)) 0 with h | h | h
    · exact (ev_neg (.inl h)).mono fun _ h => .inr h
    · rcases lt_or_gt_of_ne δF with h' | h'
      · exact (ev_neg (.inr ⟨h, sub_neg.2 h'⟩)).mono fun _ h => .inr h
      · exact (ev_pos (.inr ⟨h, sub_pos.2 h'⟩)).mono fun _ h'' => .inl ⟨h'', h.ge⟩
    · exact (ev_pos (.inl h)).mono fun _ h'' => .inl ⟨h'', h.le⟩
  have last : ∀ᶠ ε in 𝓝[>] (0 : ℝ), False := by
    have a0 : 0 < 1 - d * t / f := sub_pos.2 dtf
    have BA : 0 < (1 - J) * L + (1 + J * f - J - k) * g :=
      add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 J1) L0) (mul_nonneg (by linarith [S.jk]) gg)
    have cases : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 < g → 0 < (f - m) * g + ε * ⟪w, pt y 0 (b - d) (f - m)⟫ ∧
        0 < m * g + ε * ⟪w, pt y 0 (-b) m⟫) := by
      rcases gg.lt_or_eq with h | h
      · filter_upwards [ev_pos (a := (f - m) * g) (b := ⟪w, pt y 0 (b - d) (f - m)⟫) (.inl (mul_pos (sub_pos.2 S.mf) h)),
          ev_pos (a := m * g) (b := ⟪w, pt y 0 (-b) m⟫) (.inl (mul_pos mpos h))] with ε h1 h2 _
        exact ⟨h1, h2⟩
      · exact .of_forall fun _ h' => absurd h' h.not_lt
    filter_upwards [self_mem_nhdsWithin, ev_pos (a := 1 - d * t / f) (b := δ * t - d * t / f) (.inl a0),
      ev_neg (a := d * (m / b) - f + 1) (b := 1 - δ * (m / b)) (.inl (by linarith)),
      ev_neg (a := -(f - 1)) (b := 1) (.inl (by linarith)),
      ev_neg (a := -1 + d / b) (b := -(δ / b)) (.inl (by
        have : d / b < 1 := (div_lt_one b0).2 S.db
        linarith)),
      ev_neg (a := I - d + f - 1) (b := δ - 1) (.inl (by linarith)),
      ev_pos (a := (1 - J) * L + (1 + J * f - J - k) * g) (b := ⟪w, pt y (1 - J) (-d - c) (f - k)⟫) (.inl BA),
      (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ 1 - d + F * (f - 1) → 0 < J * L + (k - J * (f - 1)) * g + ε * ⟪w, pt y J (c - 1) k⟫ by
        rcases le_or_gt 0 (1 - d + F * (f - 1)) with h | h
        · have kb : J * (f - 1) ≤ k :=
            k_bound k0 (add_pos S.c0 (mul_pos J0 d0)) f1' S.df s1 eF es h
          exact (ev_pos (.inl (add_pos_of_pos_of_nonneg (mul_pos J0 L0) (mul_nonneg (sub_nonneg.2 kb) gg)))).mono fun _ h _ => h
        · exact .of_forall fun _ h' => absurd h' h.not_ge),
      K4, cases] with ε (ε0 : 0 < ε) c0 c2 c3 cv2 cv4 hBA hAE hK hg'
    have u0 : 0 < ⟪U 0, n + ε • w⟫ := by
      rw [eu, U0]
      refine mul_pos p0 ?_
      have e : 1 + (-d + ε * δ) * t + (f - 1 - ε) * (d * t / f) = (1 - d * t / f) + ε * (δ * t - d * t / f) := by
        field_simp
        ring
      rw [e]; exact c0
    have u1 : 0 < ⟪U 1, n + ε • w⟫ := by rw [eu, U1]; exact mul_pos p1 one_pos
    have u2 : ⟪U 2, n + ε • w⟫ < 0 := by rw [eu, U2]; exact mul_neg_of_pos_of_neg p2 (by linear_combination c2)
    have u3 : ⟪U 3, n + ε • w⟫ < 0 := by rw [eu, U3]; exact mul_neg_of_pos_of_neg p3 (by linear_combination c3)
    have v0' : ⟪V 0, n + ε • w⟫ < 0 := by
      rw [eu, V0]
      refine mul_neg_of_pos_of_neg q0 ?_
      have h1 : δ * s - 1 < 0 := by
        have := mul_le_mul_of_nonneg_left s1.le δ0.le
        linarith
      have e : 1 * H + (-d + ε * δ) * s + (f - 1 - ε) = ε * (δ * s - 1) := by linear_combination eH
      rw [e]; exact mul_neg_of_pos_of_neg ε0 h1
    have v1' : ⟪V 1, n + ε • w⟫ < 0 := by
      rw [eu, V1]
      refine mul_neg_of_pos_of_neg q1 ?_
      have h1 : δ * v - 1 < 0 := by linarith [mul_neg_of_pos_of_neg δ0 v0]
      have e : 1 * N1 + (-d + ε * δ) * v + (f - 1 - ε) = ε * (δ * v - 1) := by linear_combination eN
      rw [e]; exact mul_neg_of_pos_of_neg ε0 h1
    have v2' : ⟪V 2, n + ε • w⟫ < 0 := by
      rw [eu, V2]; exact mul_neg_of_pos_of_neg q2 (by linear_combination cv2)
    have v3' : ⟪V 3, n + ε • w⟫ < 0 := by rw [eu, V3]; exact mul_neg_of_pos_of_neg q3 (by norm_num)
    have v4' : ⟪V 4, n + ε • w⟫ < 0 := by rw [eu, V4]; exact mul_neg_of_pos_of_neg q4 (by linear_combination cv4)
    have hBA' : ⟪n + ε • w, y 0⟫ < ⟪n + ε • w, y 1⟫ :=
      diff ε B A (1 - J) (-d - c) (f - k) rfl rfl rfl (by linear_combination hBA)
    -- the two cases for the comparison along the edges `1 2` and `2 5`
    have CB : g = 0 → ⟪n + ε • w, y 1⟫ < ⟪n + ε • w, y 2⟫ := fun h => by
      refine diff ε C B 0 (d - b) (m - f) (by ring) (by ring) rfl ?_
      have e : ⟪w, pt y 0 (d - b) (m - f)⟫ = ((b - d) * T + (f - m) * G) + δ * ((d - b) * W + (m - f) * T) := by
        rw [ew, gr]; ring
      rw [h, e]
      simpa using mul_pos ε0 δC
    have BC : 0 < g → ⟪n + ε • w, y 2⟫ < ⟪n + ε • w, y 1⟫ := fun h =>
      diff ε B C 0 (b - d) (f - m) (by ring) (by ring) rfl (by linear_combination (hg' h).1)
    have PC : 0 < g → ⟪n + ε • w, y 5⟫ < ⟪n + ε • w, y 2⟫ := fun h =>
      diff ε C P 0 (-b) m (by ring) (by ring) (by ring) (by linear_combination (hg' h).2)
    have ne : n + ε • w ≠ 0 := ne_zero_of_inner u0
    rcases hK with ⟨hK, K0⟩ | hK
    · have u4 : 0 < ⟪U 4, n + ε • w⟫ := by rw [eu, U4]; exact mul_pos p4 (by linear_combination hK)
      have AE : ⟪n + ε • w, y 4⟫ < ⟪n + ε • w, y 0⟫ :=
        diff ε A E J (c - 1) k (by ring) rfl (by ring) (by linear_combination hAE K0)
      have O : HasOutline y (n + ε • w) ![0, 1, 2, 5, 4] := by
        refine ⟨ne, fun i => ?_⟩
        fin_cases i
        exacts [side S.u0 S.v0 u0 v0' 0 1 (by decide), side S.u1 S.v1 u1 v1' 1 2 (by decide), side S.u1 S.u2 u1 u2 2 5 (by decide),
          side S.u4 S.u3 u4 u3 5 4 (by decide), side S.u4 S.v4 u4 v4' 4 0 (by decide)]
      have pk' := fun p => pk (by decide) (by decide : Function.Injective ![(0 : Fin 7), 1, 2, 5, 4]) O hL p
      rcases gg.lt_or_eq with h | h
      · obtain ⟨i, n1, n2, h1, h2⟩ := pk' (1 : Fin 5)
        have : i = 0 ∨ i = 3 ∨ i = 4 := (by decide : ∀ j : Fin 5, j ≠ 1 → j ≠ 1 + 1 → j = 0 ∨ j = 3 ∨ j = 4) i n1 n2
        rcases this with rfl | rfl | rfl
        · exact absurd (show ⟪n + ε • w, y 1⟫ ≤ ⟪n + ε • w, y 0⟫ from h2) (not_le.2 hBA')
        · exact absurd (show ⟪n + ε • w, y 2⟫ ≤ ⟪n + ε • w, y 5⟫ from h1) (not_le.2 (PC h))
        · exact absurd (show ⟪n + ε • w, y 0⟫ ≤ ⟪n + ε • w, y 4⟫ from h2) (not_le.2 AE)
      · obtain ⟨i, n1, n2, h1, h2⟩ := pk' (2 : Fin 5)
        have : i = 0 ∨ i = 1 ∨ i = 4 := (by decide : ∀ j : Fin 5, j ≠ 2 → j ≠ 2 + 1 → j = 0 ∨ j = 1 ∨ j = 4) i n1 n2
        rcases this with rfl | rfl | rfl
        · exact absurd (show ⟪n + ε • w, y 1⟫ ≤ ⟪n + ε • w, y 0⟫ from h2) (not_le.2 hBA')
        · exact absurd (show ⟪n + ε • w, y 2⟫ ≤ ⟪n + ε • w, y 1⟫ from h2) (not_le.2 (CB h.symm))
        · exact absurd (show ⟪n + ε • w, y 0⟫ ≤ ⟪n + ε • w, y 4⟫ from h2) (not_le.2 AE)
    · have u4 : ⟪U 4, n + ε • w⟫ < 0 := by rw [eu, U4]; exact mul_neg_of_pos_of_neg p4 (by linear_combination hK)
      have O : HasOutline y (n + ε • w) ![0, 1, 2, 5] := by
        refine ⟨ne, fun i => ?_⟩
        fin_cases i
        exacts [side S.u0 S.v0 u0 v0' 0 1 (by decide), side S.u1 S.v1 u1 v1' 1 2 (by decide), side S.u1 S.u2 u1 u2 2 5 (by decide),
          side S.u0 S.u4 u0 u4 5 0 (by decide)]
      have pk' := fun p => pk (by decide) (by decide : Function.Injective ![(0 : Fin 7), 1, 2, 5]) O hL p
      rcases gg.lt_or_eq with h | h
      · obtain ⟨i, n1, n2, h1, h2⟩ := pk' (1 : Fin 4)
        have : i = 0 ∨ i = 3 := (by decide : ∀ j : Fin 4, j ≠ 1 → j ≠ 1 + 1 → j = 0 ∨ j = 3) i n1 n2
        rcases this with rfl | rfl
        · exact absurd (show ⟪n + ε • w, y 1⟫ ≤ ⟪n + ε • w, y 0⟫ from h2) (not_le.2 hBA')
        · exact absurd (show ⟪n + ε • w, y 2⟫ ≤ ⟪n + ε • w, y 5⟫ from h1) (not_le.2 (PC h))
      · obtain ⟨i, n1, n2, h1, h2⟩ := pk' (2 : Fin 4)
        have : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 4, j ≠ 2 → j ≠ 2 + 1 → j = 0 ∨ j = 1) i n1 n2
        rcases this with rfl | rfl
        · exact absurd (show ⟪n + ε • w, y 1⟫ ≤ ⟪n + ε • w, y 0⟫ from h2) (not_le.2 hBA')
        · exact absurd (show ⟪n + ε • w, y 2⟫ ≤ ⟪n + ε • w, y 1⟫ from h2) (not_le.2 (CB h.symm))
  obtain ⟨_, h⟩ := last.exists
  exact h

theorem Sol.map (S : Sol y U V J c k d f b m) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Sol (fun i => A (y i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i))
      (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) J c k d f b m := by
  have n : ∀ {s n}, IsOuterNormal y s n → IsOuterNormal (fun i => A (y i)) s (LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) n) :=
    fun h i hi j => by simpa [LinearMap.adjoint_inner_left] using h i hi j
  refine ⟨n S.u0, n S.u1, n S.u2, n S.u3, n S.u4, n S.v0, n S.v1, n S.v2, n S.v3, n S.v4, ?_, ?_, ?_,
    S.c0, S.d0, S.db, S.df, S.mf, S.far, S.jk⟩
  · have := congrArg A S.hA; simpa only [map_sub, map_add, map_smul] using this
  · have := congrArg A S.hB; simpa only [map_sub, map_add, map_smul] using this
  · have := congrArg A S.hC; simpa only [map_sub, map_add, map_smul] using this

/-- The number `m` is positive: the face `2 3 5` separates the vertex `4` from the solid. -/
private theorem m_pos {x : Fin 7 → ℝ³} {n : ℝ³} {d f b m : ℝ} (h : IsOuterNormal x {2, 3, 5} n)
    (hB : x 1 - x 3 = (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3))
    (hC : x 2 - x 3 = (x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) (d0 : 0 < d) (db : d < b) (df : d < f) : 0 < m := by
  have b0 := d0.trans db
  have e := (h 3 (by decide) 4).2 (by decide)
  have e5 := (h 3 (by decide) 5).1 (by decide)
  have e2 := (h 3 (by decide) 2).1 (by decide)
  have e1 := (h 3 (by decide) 1).2 (by decide)
  have hB' := congrArg (fun z => ⟪n, z⟫) hB
  have hC' := congrArg (fun z => ⟪n, z⟫) hC
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right] at hB' hC'
  set E := ⟪n, x 4⟫ - ⟪n, x 3⟫ with hE
  set G := ⟪n, x 6⟫ - ⟪n, x 3⟫ with hG
  have E0 : E < 0 := by linarith
  have eC : b * E = m * G := by linear_combination hC' - e2 + e5
  have lt : -d * E + f * G < 0 := by linear_combination e1 - e5 - hB'
  by_contra hm
  push Not at hm
  have G0 : 0 ≤ G := by
    by_contra hG0
    push Not at hG0
    have h1 : 0 ≤ m * G := mul_nonneg_of_nonpos_of_nonpos hm hG0.le
    linarith [mul_neg_of_pos_of_neg b0 E0]
  have f0 := d0.trans df
  linarith [mul_nonneg f0.le G0, mul_neg_of_pos_of_neg d0 E0]

end TwoParallelFacesTall

theorem bipyramidWithTwoFarParallelFacesLocally : BipyramidWithTwoFarParallelFacesLocally := by
  intro x U V J c k d f b m u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 hA hB hC c0 d0 db df mf far jk L
  have S : TwoParallelFacesTall.Sol x U V J c k d f b m := ⟨u0, u1, u2, u3, u4, v0, v1, v2, v3, v4, hA, hB, hC, c0, d0, db, df, mf, far, jk⟩
  exact TwoParallelFacesTall.main (S.map L)

theorem bipyramidWithParallelFacesLocally : BipyramidWithParallelFacesLocally := by
  intro x U V J c k d f b m u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 hA hB hC c0 d0 db df mb mf jk L
  rcases lt_or_ge f (m + 1) with h | h
  · exact TwoParallelFaces.near x U V J c k d f b m u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 hA hB hC c0 d0 db df mb mf h jk L
  · have m0 := TwoParallelFacesTall.m_pos u2 hB hC d0 db df
    have b0 := d0.trans db
    have far : 1 + d * m / b < f := by
      have : d * m / b < m := by
        rw [div_lt_iff₀ b0, mul_comm m b]
        exact mul_lt_mul_of_pos_right db m0
      linarith
    exact bipyramidWithTwoFarParallelFacesLocally x U V J c k d f b m u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 hA hB hC c0 d0 db df mf far jk.le L

/-! ### An example with faces that lie far apart -/

namespace TwoParallelFacesTall

noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[1/10, 1, 1/2], !₂[1, -1/4, 3/2], !₂[1, -1/2, 1/8], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]

noncomputable def exU : Fin 5 → ℝ³ :=
  ![!₂[1, 54/65, 9/65], !₂[1, 0, 0], !₂[0, -1/4, -1], !₂[0, 0, -1], !₂[1, 1, -1/5]]

noncomputable def exV : Fin 5 → ℝ³ :=
  ![!₂[-15/41, 22/41, 1], !₂[-15/8, -11/2, 1], !₂[-1, -2, 0], !₂[-1, 0, 0], !₂[-5, 1, 1]]

theorem ex_isLocallyRupert : IsLocallyRupert (univ.image ex) := by
  have face : ∀ (t : Finset (Fin 7)) (n : ℝ³) (c : ℝ), (∀ j, (j ∈ t → ⟪n, ex j⟫ = c) ∧ (j ∉ t → ⟪n, ex j⟫ < c)) → IsOuterNormal ex t n :=
    fun _ _ c h i hi j => by rw [(h i).1 hi]; exact h j
  have H := bipyramidWithTwoFarParallelFacesLocally ex exU exV (1/10) 1 (1/2) (1/4) (3/2) (1/2) (1/8)
  have val : ∀ (n : ℝ³) (j : Fin 7), ⟪n, ex j⟫ = n 0 * ex j 0 + n 1 * ex j 1 + n 2 * ex j 2 := fun n j => by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  have := H (face _ _ 1 ?_) (face _ _ 1 ?_) (face _ _ 0 ?_) (face _ _ 0 ?_) (face _ _ 1 ?_) (face _ _ 1 ?_) (face _ _ 1 ?_)
    (face _ _ 0 ?_) (face _ _ 0 ?_) (face _ _ 1 ?_) ?_ ?_ ?_ one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LinearEquiv.refl ℝ ℝ³)
  · simpa using this
  all_goals first
    | (intro j; rw [val]; fin_cases j <;> simp [ex, exU, exV] <;> norm_num)
    | (ext i; fin_cases i <;> norm_num [ex])

end TwoParallelFacesTall

end MinimalityExtra
