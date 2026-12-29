module

public import MinimalityExtra.PairOfOutlines
public import MinimalityExtra.SideParallelToTwoFacesSmall

/-!
# A pentagonal bipyramid with two parallel faces

The solid has the ring `0 1 2 3 4` and the apexes `5`, `6`. The faces `125` and `346` are parallel.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace TwoParallelFaces

open Minimality.TricappedViews (Side side)
open PentagonOutline (turns_of_outline peak)

/-! ### Limits -/

theorem ev_pos {a b : ℝ} (h : 0 < a ∨ a = 0 ∧ 0 < b) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a + ε * b := by
  rcases h with h | ⟨rfl, h⟩
  · have c : Continuous fun ε : ℝ => a + ε * b := by fun_prop
    exact nhdsWithin_le_nhds (c.continuousAt.eventually_const_lt (by simpa using h))
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simpa using mul_pos hε h

theorem ev_neg {a b : ℝ} (h : a < 0 ∨ a = 0 ∧ b < 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), a + ε * b < 0 := by
  have := ev_pos (a := -a) (b := -b) (h.imp neg_pos.2 fun h => ⟨by rw [h.1, neg_zero], neg_pos.2 h.2⟩)
  filter_upwards [this] with ε h
  linarith

theorem lim {a b : ℝ} (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ a + ε * b) : 0 ≤ a := by
  have c : Continuous fun ε : ℝ => a + ε * b := by fun_prop
  have t : Tendsto (fun ε : ℝ => a + ε * b) (𝓝[>] 0) (𝓝 a) := by
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  exact ge_of_tendsto t h

/-! ### Outlines -/

theorem pk {y : Fin 7 → ℝ³} {u : ℝ³} {n : ℕ} {r : Fin (n + 1) → Fin 7} (hn : 2 ≤ n) (hr : Function.Injective r) (h : HasOutline y u r)
    (hL : ¬ IsLocallyRupert (univ.image y)) (p : Fin (n + 1)) :
    ∃ i, i ≠ p ∧ i ≠ p + 1 ∧ ⟪u, y (r (i - 1))⟫ ≤ ⟪u, y (r i)⟫ ∧ ⟪u, y (r (i + 1))⟫ ≤ ⟪u, y (r i)⟫ := by
  obtain ⟨s, hs⟩ := turns_of_outline hn hr h
  exact peak hn hr hs hL p

private theorem det3_comb (p e g : ℝ³) (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) :
    det3 (a1 • p + a2 • e + a3 • g) (b1 • p + b2 • e + b3 • g) (c1 • p + c2 • e + c3 • g) =
      det3 p e g * (a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)) := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-! ### The solid -/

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
  mb : m < b
  mf : m < f
  f1 : f < m + 1
  jk : J + k < 1 + J * f

variable {y : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {J c k d f b m : ℝ}

theorem Sol.delta (S : Sol y U V J c k d f b m) : 0 < b * f - m * d := by
  have b0 : 0 < b := S.d0.trans S.db
  have h1 : b * m < b * f := mul_lt_mul_of_pos_left S.mf b0
  rcases le_or_gt 0 m with h | h
  · linarith [mul_le_mul_of_nonneg_right S.db.le h]
  · linarith [mul_neg_of_neg_of_pos h S.d0, mul_pos b0 (S.d0.trans S.df)]

/-- The point with the coordinates `α`, `β`, `γ`, as a vector from the vertex `3`. -/
noncomputable def pt (y : Fin 7 → ℝ³) (α β γ : ℝ) : ℝ³ := α • (y 5 - y 3) + β • (y 4 - y 3) + γ • (y 6 - y 3)

theorem inner_pt (n : ℝ³) (α β γ : ℝ) : ⟪n, pt y α β γ⟫ = α * ⟪n, y 5 - y 3⟫ + β * ⟪n, y 4 - y 3⟫ + γ * ⟪n, y 6 - y 3⟫ := by
  simp only [pt, inner_add_right, real_inner_smul_right]

theorem Sol.hA' (S : Sol y U V J c k d f b m) : y 0 - y 3 = pt y J c k := S.hA
theorem Sol.hB' (S : Sol y U V J c k d f b m) : y 1 - y 3 = pt y 1 (-d) f := by rw [S.hB, pt]; module
theorem Sol.hC' (S : Sol y U V J c k d f b m) : y 2 - y 3 = pt y 1 (-b) m := by rw [S.hC, pt]; module
theorem hD' : y 3 - y 3 = pt y 0 0 0 := by simp [pt]
theorem hE' : y 4 - y 3 = pt y 0 1 0 := by simp [pt]
theorem hP' : y 5 - y 3 = pt y 1 0 0 := by simp [pt]
theorem hQ' : y 6 - y 3 = pt y 0 0 1 := by simp [pt]

/-- The values of the face normal `n` at the points, relative to the vertex `3`. -/
theorem val {t : Finset (Fin 7)} {n : ℝ³} (h : IsOuterNormal y t n) {i : Fin 7} (hi : i ∈ t) (j : Fin 7) {a1 a2 a3 b1 b2 b3 : ℝ}
    (ei : y i - y 3 = pt y a1 a2 a3) (ej : y j - y 3 = pt y b1 b2 b3) :
    (j ∈ t → b1 * ⟪n, y 5 - y 3⟫ + b2 * ⟪n, y 4 - y 3⟫ + b3 * ⟪n, y 6 - y 3⟫ = a1 * ⟪n, y 5 - y 3⟫ + a2 * ⟪n, y 4 - y 3⟫ + a3 * ⟪n, y 6 - y 3⟫) ∧
    (j ∉ t → b1 * ⟪n, y 5 - y 3⟫ + b2 * ⟪n, y 4 - y 3⟫ + b3 * ⟪n, y 6 - y 3⟫ < a1 * ⟪n, y 5 - y 3⟫ + a2 * ⟪n, y 4 - y 3⟫ + a3 * ⟪n, y 6 - y 3⟫) := by
  have e1 := inner_pt (y := y) n a1 a2 a3
  have e2 := inner_pt (y := y) n b1 b2 b3
  rw [← ei, inner_sub_right] at e1
  rw [← ej, inner_sub_right] at e2
  exact ⟨fun hj => by linarith [(h i hi j).1 hj], fun hj => by linarith [(h i hi j).2 hj]⟩

/-- The normals in the coordinates. -/
structure Normals (y : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (J c k d f b m : ℝ) : Prop where
  J0 : 0 < J
  J1 : J < 1
  k0 : 0 < k
  U0 : ∃ κ t : ℝ, 0 < κ ∧ 0 < t ∧ ∀ α β γ, ⟪U 0, pt y α β γ⟫ = κ * (α + β * t + γ * (d * t / f))
  U1 : ∃ κ : ℝ, 0 < κ ∧ ∀ α β γ, ⟪U 1, pt y α β γ⟫ = κ * α
  U2 : ∃ κ : ℝ, 0 < κ ∧ ∀ α β γ, ⟪U 2, pt y α β γ⟫ = κ * (-(β * (m / b)) - γ)
  U3 : ∃ κ : ℝ, 0 < κ ∧ ∀ α β γ, ⟪U 3, pt y α β γ⟫ = κ * (-γ)
  U4 : ∃ κ F : ℝ, 0 < κ ∧ F < 1 ∧ J + c + k * F = 1 ∧ d - f * F > 0 ∧ ∀ α β γ, ⟪U 4, pt y α β γ⟫ = κ * (α + β + γ * F)
  V0 : ∃ κ H s : ℝ, 0 < κ ∧ 0 < s ∧ s < 1 ∧ H - d * s + f = 1 ∧ ∀ α β γ, ⟪V 0, pt y α β γ⟫ = κ * (α * H + β * s + γ)
  V1 : ∃ κ N v : ℝ, 0 < κ ∧ v < 0 ∧ N - d * v + f = 1 ∧ ∀ α β γ, ⟪V 1, pt y α β γ⟫ = κ * (α * N + β * v + γ)
  V2 : ∃ κ : ℝ, 0 < κ ∧ ∀ α β γ, ⟪V 2, pt y α β γ⟫ = κ * (-α - β / b)
  V3 : ∃ κ : ℝ, 0 < κ ∧ ∀ α β γ, ⟪V 3, pt y α β γ⟫ = κ * (-α)
  V4 : ∃ κ I : ℝ, 0 < κ ∧ ∀ α β γ, ⟪V 4, pt y α β γ⟫ = κ * (α * I + β + γ)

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
  refine ⟨J0, J1, k0, ?_, U1, ?_, U3, ?_, ?_, ?_, ?_, V3, ?_⟩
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
    refine ⟨κ, E' / κ, κ0, div_pos E0 κ0, fun α β γ => ?_⟩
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
    have E0 : 0 < E' := by
      have : E' * (c + J * d) = κ * (1 + J * f - J - k) := by linear_combination e2 - J * e1
      have p : 0 < κ * (1 + J * f - J - k) := mul_pos κ0 (by linarith [S.jk])
      exact pos_of_mul_pos_left (this ▸ p) cJ.le
    refine ⟨κ, P' / κ, E' / κ, κ0, div_pos E0 κ0, (div_lt_one κ0).2 (by linarith), ?_, fun α β γ => ?_⟩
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
    refine ⟨κ, ⟪V 4, y 5 - y 3⟫ / κ, κ0, fun α β γ => ?_⟩
    rw [inner_pt, eE, ← hκ]
    field_simp

/-! ### The metric -/

theorem gram (a1 a2 a3 b1 b2 b3 : ℝ) : ⟪pt y a1 a2 a3, pt y b1 b2 b3⟫ =
    a1 * b1 * ⟪y 5 - y 3, y 5 - y 3⟫ + a2 * b2 * ⟪y 4 - y 3, y 4 - y 3⟫ + a3 * b3 * ⟪y 6 - y 3, y 6 - y 3⟫ +
    (a1 * b2 + a2 * b1) * ⟪y 5 - y 3, y 4 - y 3⟫ + (a1 * b3 + a3 * b1) * ⟪y 5 - y 3, y 6 - y 3⟫ + (a2 * b3 + a3 * b2) * ⟪y 4 - y 3, y 6 - y 3⟫ := by
  simp only [pt, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (y 5 - y 3) (y 4 - y 3), real_inner_comm (y 5 - y 3) (y 6 - y 3), real_inner_comm (y 4 - y 3) (y 6 - y 3)]
  ring

/-- The height of the vertex `j` above the vertex `3`. -/
theorem height (u : ℝ³) (j : Fin 7) : ⟪u, y j⟫ = ⟪u, y 3⟫ + ⟪u, y j - y 3⟫ := by rw [inner_sub_right]; ring

theorem ne_zero_of_inner {n u : ℝ³} (h : 0 < ⟪n, u⟫) : u ≠ 0 := by rintro rfl; simp at h

private theorem edgeDet (w1 w2 w3 : ℝ) {i j l : Fin 7} (a1 a2 a3 b1 b2 b3 c1 c2 c3 e1 e2 e3 g1 g2 g3 : ℝ)
    (hi : y i - y 3 = pt y c1 c2 c3) (hj : y j - y 3 = pt y e1 e2 e3) (hl : y l - y 3 = pt y g1 g2 g3)
    (q1 : a1 = e1 - c1) (q2 : a2 = e2 - c2) (q3 : a3 = e3 - c3) (q4 : b1 = g1 - e1) (q5 : b2 = g2 - e2) (q6 : b3 = g3 - e3) :
    det3 (y j - y i) (y l - y j) (pt y w1 w2 w3) = det3 (y 5 - y 3) (y 4 - y 3) (y 6 - y 3) *
      (a1 * (b2 * w3 - b3 * w2) - a2 * (b1 * w3 - b3 * w1) + a3 * (b1 * w2 - b2 * w1)) := by
  have x1 : y j - y i = pt y a1 a2 a3 := by
    rw [← sub_sub_sub_cancel_right (y j) (y i) (y 3), hi, hj, q1, q2, q3]; simp only [pt]; module
  have x2 : y l - y j = pt y b1 b2 b3 := by
    rw [← sub_sub_sub_cancel_right (y l) (y j) (y 3), hj, hl, q4, q5, q6]; simp only [pt]; module
  rw [x1, x2]
  exact det3_comb _ _ _ _ _ _ _ _ _ _ _ _

private theorem prodSq (Δ α β : ℝ) (h : 0 ≤ α * β) : 0 ≤ Δ * α * (Δ * β) := by
  have := mul_nonneg (mul_self_nonneg Δ) h
  linear_combination this

set_option maxHeartbeats 1000000 in
/-- At a view next to `g` the outline turns at each corner in the sense of the direction `g - e`. -/
private theorem turnsG (S : Sol y U V J c k d f b m) (hL : ¬ IsLocallyRupert (univ.image y)) {ε h F : ℝ} (ε0 : 0 < ε) (bh : b < h) (h1' : 1 < h) (F1 : F < 1) (J1 : J < 1)
    (k0 : 0 < k) (eF : J + c + k * F = 1) (U4 : ∃ κ : ℝ, 0 < κ ∧ ∀ α β γ, ⟪U 4, pt y α β γ⟫ = κ * (α + β + γ * F))
    (a4 : -((1 - J) * b) + ε * (-c * m - k * b + h * (1 - J) * m) ≤ 0) (a5 : -b + ε * (h * m) ≤ 0) (a6 : -b + ε * (-m + h * m) ≤ 0)
    (hF : 0 < F → 0 < ⟪U 4, pt y ε (-(ε * h)) 1⟫)
    (u0 : 0 < ⟪U 0, pt y ε (-(ε * h)) 1⟫) (u1 : 0 < ⟪U 1, pt y ε (-(ε * h)) 1⟫) (u2 : ⟪U 2, pt y ε (-(ε * h)) 1⟫ < 0)
    (u3 : ⟪U 3, pt y ε (-(ε * h)) 1⟫ < 0) (v2' : 0 < ⟪V 2, pt y ε (-(ε * h)) 1⟫) (v3' : ⟪V 3, pt y ε (-(ε * h)) 1⟫ < 0)
    (v4' : 0 < ⟪V 4, pt y ε (-(ε * h)) 1⟫) : 0 < ⟪pt y ε (-(ε * h)) 1, pt y 0 (-1) 1⟫ := by
  obtain ⟨κ4, p4, U4⟩ := U4
  have A := S.hA'
  have C := S.hC'
  have D := hD' (y := y)
  have E := hE' (y := y)
  have P := hP' (y := y)
  have Q := hQ' (y := y)
  have z0 : y 6 - y 3 - (y 4 - y 3) = pt y 0 (-1) 1 := by simp only [pt]; module
  have zne : pt y 0 (-1) 1 ≠ 0 := by
    intro hz
    have := U4 0 (-1) 1
    rw [hz, inner_zero_right] at this
    have := (mul_eq_zero.1 this.symm).resolve_left p4.ne'
    linarith
  have inner_z : 0 < ⟪pt y ε (-(ε * h)) 1, pt y 0 (-1) 1⟫ := by
    have turns := fun {n : ℕ} (r : Fin (n + 3) → Fin 7) (hr : Function.Injective r) =>
      consecutiveCornersOfAnOutline 7 n y r hr hL (pt y 0 (-1) 1)
    have mz : m - b ≤ 0 := by linarith [S.mb]
    have z4 : -((1 - J) * (b - m)) ≤ 0 := neg_nonpos.2 (mul_nonneg (sub_nonneg.2 J1.le) (sub_nonneg.2 S.mb.le))
    have Jck : 1 - J - c - k ≤ 0 := by
      have := mul_lt_mul_of_pos_left F1 k0
      linarith
    have cC : ∀ x : ℝ, x = 1 ∨ True := fun _ => .inr trivial
    rcases le_or_gt F 0 with hF | hF0
    · have u4 : ⟪U 4, pt y ε (-(ε * h)) 1⟫ < 0 := by
        rw [U4]
        refine mul_neg_of_pos_of_neg p4 ?_
        have : ε * 1 < ε * h := mul_lt_mul_of_pos_left h1' ε0
        linarith
      have O : HasOutline y (pt y ε (-(ε * h)) 1) ![2, 3, 6, 4, 0, 5] := by
        refine ⟨ne_zero_of_inner u0, fun i => ?_⟩
        fin_cases i
        exacts [side S.v2 S.u2 v2' u2 2 3 (by decide), side S.v2 S.v3 v2' v3' 3 6 (by decide), side S.v4 S.v3 v4' v3' 6 4 (by decide),
          side S.v4 S.u4 v4' u4 4 0 (by decide), side S.u0 S.u4 u0 u4 0 5 (by decide), side S.u1 S.u2 u1 u2 5 2 (by decide)]
      refine (turns (n := 3) ![2, 3, 6, 4, 0, 5] (by decide)).1 _ O (fun i => ?_) zne
      have e0 := edgeDet (y := y) ε (-(ε * h)) 1 (i := 2) (j := 3) (l := 6) (-1) b (-m) 0 0 1 _ _ _ _ _ _ _ _ _ C D Q (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      have f0' := edgeDet (y := y) 0 (-1) 1 (i := 2) (j := 3) (l := 6) (-1) b (-m) 0 0 1 _ _ _ _ _ _ _ _ _ C D Q (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      have e1 := edgeDet (y := y) ε (-(ε * h)) 1 (i := 3) (j := 6) (l := 4) 0 0 1 0 1 (-1) _ _ _ _ _ _ _ _ _ D Q E (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      have f1' := edgeDet (y := y) 0 (-1) 1 (i := 3) (j := 6) (l := 4) 0 0 1 0 1 (-1) _ _ _ _ _ _ _ _ _ D Q E (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      have e2 := edgeDet (y := y) ε (-(ε * h)) 1 (i := 6) (j := 4) (l := 0) 0 1 (-1) J (c - 1) k _ _ _ _ _ _ _ _ _ Q E A (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      have f2' := edgeDet (y := y) 0 (-1) 1 (i := 6) (j := 4) (l := 0) 0 1 (-1) J (c - 1) k _ _ _ _ _ _ _ _ _ Q E A (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      have e3 := edgeDet (y := y) ε (-(ε * h)) 1 (i := 4) (j := 0) (l := 5) J (c - 1) k (1 - J) (-c) (-k) _ _ _ _ _ _ _ _ _ E A P (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      have f3' := edgeDet (y := y) 0 (-1) 1 (i := 4) (j := 0) (l := 5) J (c - 1) k (1 - J) (-c) (-k) _ _ _ _ _ _ _ _ _ E A P (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      have e4 := edgeDet (y := y) ε (-(ε * h)) 1 (i := 0) (j := 5) (l := 2) (1 - J) (-c) (-k) 0 (-b) m _ _ _ _ _ _ _ _ _ A P C (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      have f4' := edgeDet (y := y) 0 (-1) 1 (i := 0) (j := 5) (l := 2) (1 - J) (-c) (-k) 0 (-b) m _ _ _ _ _ _ _ _ _ A P C (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      have e5 := edgeDet (y := y) ε (-(ε * h)) 1 (i := 5) (j := 2) (l := 3) 0 (-b) m (-1) b (-m) _ _ _ _ _ _ _ _ _ P C D (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      have f5' := edgeDet (y := y) 0 (-1) 1 (i := 5) (j := 2) (l := 3) 0 (-b) m (-1) b (-m) _ _ _ _ _ _ _ _ _ P C D (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      fin_cases i
      · change 0 ≤ det3 (y 3 - y 2) (y 6 - y 3) _ * det3 (y 3 - y 2) (y 6 - y 3) _
        rw [e0, f0']
        refine prodSq _ _ _ (mul_nonneg_of_nonpos_of_nonpos ?_ ?_)
        · have : ε * b ≤ ε * h := mul_le_mul_of_nonneg_left (by linarith) ε0.le
          linear_combination this
        · norm_num
      · change 0 ≤ det3 (y 6 - y 3) (y 4 - y 6) _ * det3 (y 6 - y 3) (y 4 - y 6) _
        rw [e1, f1']
        exact prodSq _ _ _ (le_of_eq (by ring))
      · change 0 ≤ det3 (y 4 - y 6) (y 0 - y 4) _ * det3 (y 4 - y 6) (y 0 - y 4) _
        rw [e2, f2']
        exact prodSq _ _ _ (le_of_eq (by ring))
      · change 0 ≤ det3 (y 0 - y 4) (y 5 - y 0) _ * det3 (y 0 - y 4) (y 5 - y 0) _
        rw [e3, f3']
        refine prodSq _ _ _ (mul_nonneg_of_nonpos_of_nonpos ?_ (by linear_combination Jck))
        have h1 : k * F ≤ 0 := mul_nonpos_of_nonneg_of_nonpos k0.le hF
        have h2 : k * (ε * 1) ≤ k * (ε * h) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1'.le ε0.le) k0.le
        have eF' : 1 - J - c = k * F := by linarith
        linear_combination h1 + h2 + eF'.le + (ε * (k - k)) * eF'
      · change 0 ≤ det3 (y 5 - y 0) (y 2 - y 5) _ * det3 (y 5 - y 0) (y 2 - y 5) _
        rw [e4, f4']
        refine prodSq _ _ _ (mul_nonneg_of_nonpos_of_nonpos ?_ (by linear_combination z4))
        linear_combination a4
      · change 0 ≤ det3 (y 2 - y 5) (y 3 - y 2) _ * det3 (y 2 - y 5) (y 3 - y 2) _
        rw [e5, f5']
        refine prodSq _ _ _ (mul_nonneg_of_nonpos_of_nonpos ?_ (by linear_combination mz))
        linear_combination a5
    · have u4 : 0 < ⟪U 4, pt y ε (-(ε * h)) 1⟫ := hF hF0
      have O : HasOutline y (pt y ε (-(ε * h)) 1) ![2, 3, 6, 4, 5] := by
        refine ⟨ne_zero_of_inner u0, fun i => ?_⟩
        fin_cases i
        exacts [side S.v2 S.u2 v2' u2 2 3 (by decide), side S.v2 S.v3 v2' v3' 3 6 (by decide), side S.v4 S.v3 v4' v3' 6 4 (by decide),
          side S.u4 S.u3 u4 u3 4 5 (by decide), side S.u1 S.u2 u1 u2 5 2 (by decide)]
      refine (turns (n := 2) ![2, 3, 6, 4, 5] (by decide)).1 _ O (fun i => ?_) zne
      have e0 := edgeDet (y := y) ε (-(ε * h)) 1 (i := 2) (j := 3) (l := 6) (-1) b (-m) 0 0 1 _ _ _ _ _ _ _ _ _ C D Q (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      have f0' := edgeDet (y := y) 0 (-1) 1 (i := 2) (j := 3) (l := 6) (-1) b (-m) 0 0 1 _ _ _ _ _ _ _ _ _ C D Q (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      have e1 := edgeDet (y := y) ε (-(ε * h)) 1 (i := 3) (j := 6) (l := 4) 0 0 1 0 1 (-1) _ _ _ _ _ _ _ _ _ D Q E (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      have f1' := edgeDet (y := y) 0 (-1) 1 (i := 3) (j := 6) (l := 4) 0 0 1 0 1 (-1) _ _ _ _ _ _ _ _ _ D Q E (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      have e2 := edgeDet (y := y) ε (-(ε * h)) 1 (i := 6) (j := 4) (l := 5) 0 1 (-1) 1 (-1) 0 _ _ _ _ _ _ _ _ _ Q E P (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      have f2' := edgeDet (y := y) 0 (-1) 1 (i := 6) (j := 4) (l := 5) 0 1 (-1) 1 (-1) 0 _ _ _ _ _ _ _ _ _ Q E P (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      have e3 := edgeDet (y := y) ε (-(ε * h)) 1 (i := 4) (j := 5) (l := 2) 1 (-1) 0 0 (-b) m _ _ _ _ _ _ _ _ _ E P C (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      have f3' := edgeDet (y := y) 0 (-1) 1 (i := 4) (j := 5) (l := 2) 1 (-1) 0 0 (-b) m _ _ _ _ _ _ _ _ _ E P C (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      have e5 := edgeDet (y := y) ε (-(ε * h)) 1 (i := 5) (j := 2) (l := 3) 0 (-b) m (-1) b (-m) _ _ _ _ _ _ _ _ _ P C D (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      have f5' := edgeDet (y := y) 0 (-1) 1 (i := 5) (j := 2) (l := 3) 0 (-b) m (-1) b (-m) _ _ _ _ _ _ _ _ _ P C D (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      fin_cases i
      · change 0 ≤ det3 (y 3 - y 2) (y 6 - y 3) _ * det3 (y 3 - y 2) (y 6 - y 3) _
        rw [e0, f0']
        refine prodSq _ _ _ (mul_nonneg_of_nonpos_of_nonpos ?_ ?_)
        · have : ε * b ≤ ε * h := mul_le_mul_of_nonneg_left (by linarith) ε0.le
          linear_combination this
        · norm_num
      · change 0 ≤ det3 (y 6 - y 3) (y 4 - y 6) _ * det3 (y 6 - y 3) (y 4 - y 6) _
        rw [e1, f1']
        exact prodSq _ _ _ (le_of_eq (by ring))
      · change 0 ≤ det3 (y 4 - y 6) (y 5 - y 4) _ * det3 (y 4 - y 6) (y 5 - y 4) _
        rw [e2, f2']
        exact prodSq _ _ _ (le_of_eq (by ring))
      · change 0 ≤ det3 (y 5 - y 4) (y 2 - y 5) _ * det3 (y 5 - y 4) (y 2 - y 5) _
        rw [e3, f3']
        refine prodSq _ _ _ (mul_nonneg_of_nonpos_of_nonpos ?_ (by linear_combination mz))
        linear_combination a6
      · change 0 ≤ det3 (y 2 - y 5) (y 3 - y 2) _ * det3 (y 2 - y 5) (y 3 - y 2) _
        rw [e5, f5']
        refine prodSq _ _ _ (mul_nonneg_of_nonpos_of_nonpos ?_ (by linear_combination mz))
        linear_combination a5
  exact inner_z

set_option maxHeartbeats 1000000 in
theorem main (S : Sol y U V J c k d f b m) : IsLocallyRupert (univ.image y) := by
  by_contra hL
  have N := normals S
  obtain ⟨κ0, t, p0, t0, U0⟩ := N.U0
  obtain ⟨κ1, p1, U1⟩ := N.U1
  obtain ⟨κ2, p2, U2⟩ := N.U2
  obtain ⟨κ3, p3, U3⟩ := N.U3
  obtain ⟨κ4, F, p4, F1, eF, dF, U4⟩ := N.U4
  obtain ⟨μ0, H, s, q0, s0, s1, eH, V0⟩ := N.V0
  obtain ⟨μ1, N1, v, q1, v0, eN, V1⟩ := N.V1
  obtain ⟨μ2, q2, V2⟩ := N.V2
  obtain ⟨μ3, q3, V3⟩ := N.V3
  obtain ⟨μ4, I, q4, V4⟩ := N.V4
  have J0 := N.J0
  have J1 := N.J1
  have k0 := N.k0
  have b0 : 0 < b := S.d0.trans S.db
  have f0 : 0 < f := S.d0.trans S.df
  have d0 := S.d0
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
  -- heights
  have ht : ∀ {j : Fin 7} {b1 b2 b3 : ℝ}, y j - y 3 = pt y b1 b2 b3 → ∀ a1 a2 a3 : ℝ, ⟪pt y a1 a2 a3, y j⟫ = ⟪pt y a1 a2 a3, y 3⟫ +
      (a1 * b1 * Z + a2 * b2 * W + a3 * b3 * G + (a1 * b2 + a2 * b1) * Y + (a1 * b3 + a3 * b1) * X + (a2 * b3 + a3 * b2) * T) := by
    intro j b1 b2 b3 e a1 a2 a3
    rw [height, e, gr]
  have e0 : y 4 - y 3 ≠ 0 := by
    intro h
    have h' := U2 0 1 0
    rw [← E, h, inner_zero_right] at h'
    have m0 : m / b = 0 := by
      have := (mul_eq_zero.1 h'.symm).resolve_left p2.ne'
      linarith
    have h'' := V0 0 1 0
    rw [← E, h, inner_zero_right] at h''
    have := (mul_eq_zero.1 h''.symm).resolve_left q0.ne'
    linarith
  have W0 : 0 < W := real_inner_self_pos.2 e0
  -- a quadrilateral next to `e`
  have quad : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ (Y - (Y - d * W + f * T)) + ε * -((Z + X * 1) - ((Z - d * Y + f * X) + (X - d * T + f * G) * 1)) ∧
      0 ≤ Y + ε * -(Z + X * 1) ∧ 0 ≤ (T - (Y - d * W + f * T)) + ε * -((X + G * 1) - ((Z - d * Y + f * X) + (X - d * T + f * G) * 1)) ∧
      0 ≤ T + ε * -(X + G * 1) := by
    filter_upwards [self_mem_nhdsWithin, ev_pos (a := t) (b := -1 - d * t / f) (.inl t0),
      ev_neg (a := -(m / b)) (b := 1) (by
        rcases lt_trichotomy m 0 with h | h | h
        · exfalso
          have h' := U2 0 1 0
          have h'' := (val S.u2 (i := 3) (by decide) 4 D E).2 (by decide)
          rw [inner_pt] at h'
          have : 0 < -(m / b) := neg_pos.2 (div_neg_of_neg_of_pos h b0)
          have := mul_pos p2 this
          linarith
        · exfalso
          have h' := U2 0 1 0
          have h'' := (val S.u2 (i := 3) (by decide) 4 D E).2 (by decide)
          rw [inner_pt] at h'
          rw [h, zero_div] at h'
          linarith
        · exact .inl (neg_neg_of_pos (div_pos h b0))),
      ev_pos (a := 1) (b := -1 - F) (.inl one_pos), ev_pos (a := s) (b := -H - 1) (.inl s0), ev_neg (a := v) (b := -N1 - 1) (.inl v0),
      ev_neg (a := -(1 / b)) (b := 1) (.inl (neg_neg_of_pos (one_div_pos.2 b0))),
      ev_pos (a := W) (b := -(Y + T)) (.inl W0)] with ε (ε0 : 0 < ε) a1 a2 a4 b0' b1 b2 hW'
    have u0 : 0 < ⟪U 0, pt y (-ε) 1 (-ε)⟫ := by
      rw [U0]; exact mul_pos p0 (by linear_combination a1)
    have u1 : ⟪U 1, pt y (-ε) 1 (-ε)⟫ < 0 := by rw [U1]; exact mul_neg_of_pos_of_neg p1 (neg_neg_of_pos ε0)
    have u2 : ⟪U 2, pt y (-ε) 1 (-ε)⟫ < 0 := by
      rw [U2]; exact mul_neg_of_pos_of_neg p2 (by linear_combination a2)
    have u3 : 0 < ⟪U 3, pt y (-ε) 1 (-ε)⟫ := by rw [U3, neg_neg]; exact mul_pos p3 ε0
    have v0' : 0 < ⟪V 0, pt y (-ε) 1 (-ε)⟫ := by rw [V0]; exact mul_pos q0 (by linear_combination b0')
    have v1' : ⟪V 1, pt y (-ε) 1 (-ε)⟫ < 0 := by rw [V1]; exact mul_neg_of_pos_of_neg q1 (by linear_combination b1)
    have v2' : ⟪V 2, pt y (-ε) 1 (-ε)⟫ < 0 := by rw [V2]; exact mul_neg_of_pos_of_neg q2 (by linear_combination b2)
    have v3' : 0 < ⟪V 3, pt y (-ε) 1 (-ε)⟫ := by rw [V3, neg_neg]; exact mul_pos q3 ε0
    have O : HasOutline y (pt y (-ε) 1 (-ε)) ![1, 5, 3, 6] := by
      refine ⟨ne_zero_of_inner u0, fun i => ?_⟩
      fin_cases i
      exacts [side S.u0 S.u1 u0 u1 1 5 (by decide), side S.u3 S.u2 u3 u2 5 3 (by decide), side S.v3 S.v2 v3' v2' 3 6 (by decide),
        side S.v0 S.v1 v0' v1' 6 1 (by decide)]
    have pk' := fun p => pk (by decide) (by decide : Function.Injective ![(1 : Fin 7), 5, 3, 6]) O hL p
    have hb := ht B (-ε) 1 (-ε)
    have hd := ht D (-ε) 1 (-ε)
    have hp := ht P (-ε) 1 (-ε)
    have hq := ht Q (-ε) 1 (-ε)
    set h3 := ⟪pt y (-ε) 1 (-ε), y 3⟫
    set hB := ⟪pt y (-ε) 1 (-ε), y 1⟫ with ehB
    set hP := ⟪pt y (-ε) 1 (-ε), y 5⟫ with ehP
    set hQ := ⟪pt y (-ε) 1 (-ε), y 6⟫ with ehQ
    have cross : 0 < (hP - hB) + f * (hQ - h3) := by
      have e : (hP - hB) + f * (hQ - h3) = d * (W + ε * -(Y + T)) := by rw [hp, hb, hq]; ring
      rw [e]; exact mul_pos d0 hW'
    let Pk : Fin 4 → Prop := fun i => ⟪pt y (-ε) 1 (-ε), y (![1, 5, 3, 6] (i - 1))⟫ ≤ ⟪pt y (-ε) 1 (-ε), y (![(1 : Fin 7), 5, 3, 6] i)⟫ ∧
      ⟪pt y (-ε) 1 (-ε), y (![(1 : Fin 7), 5, 3, 6] (i + 1))⟫ ≤ ⟪pt y (-ε) 1 (-ε), y (![1, 5, 3, 6] i)⟫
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
  have pent : ∀ r : ℝ, 0 < r → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 ≤ ((Y - d * W + f * T) - T) + ε * (((Z - d * Y + f * X) + r * (X - d * T + f * G)) - (X + r * G)) := by
    intro r r0
    have m0 : 0 < m / b ∨ True := .inr trivial
    have u2e : ⟪U 2, pt y 0 1 0⟫ < 0 := by
      have h := (val S.u2 (i := 3) (by decide) 4 D E).2 (by decide)
      rw [inner_pt]; linarith
    have m1 : 0 < m / b := by
      rw [U2] at u2e
      have h : -(1 * (m / b)) - 0 < 0 := by
        by_contra hn
        exact absurd u2e (not_lt.2 (mul_nonneg p2.le (not_lt.1 hn)))
      linarith
    filter_upwards [self_mem_nhdsWithin, ev_pos (a := t) (b := 1 + r * (d * t / f)) (.inl t0),
      ev_neg (a := -(m / b)) (b := -r) (.inl (neg_neg_of_pos m1)),
      ev_pos (a := 1) (b := 1 + r * F) (.inl one_pos), ev_pos (a := s) (b := H + r) (.inl s0), ev_neg (a := v) (b := N1 + r) (.inl v0),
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
  have eB : Y - d * W + f * T = T := le_antisymm eB1 (by linarith [lim (pent 1 one_pos)])
  have gn : G ≤ X - d * T + f * G := by
    have h : ∀ r : ℝ, 0 < r → 0 ≤ ((Z - d * Y + f * X) - X) + r * (X - d * T + f * G - G) := fun r r0 => by
      refine lim (b := 0) ((pent r r0).and self_mem_nhdsWithin |>.mono fun ε ⟨h, (ε0 : 0 < ε)⟩ => ?_)
      rw [mul_zero, add_zero]
      rw [eB, sub_self, zero_add] at h
      have := nonneg_of_mul_nonneg_right h ε0
      linear_combination this
    by_contra hn
    push Not at hn
    set a := (Z - d * Y + f * X) - X
    set n := X - d * T + f * G - G with en
    have n0 : n < 0 := by linarith
    have r0 : 0 < (|a| + 1) / -n := div_pos (by positivity) (neg_pos.2 n0)
    have := h _ r0
    have e : (|a| + 1) / -n * n = -(|a| + 1) := by
      have := n0.ne
      field_simp
    rw [e] at this
    linarith [le_abs_self a]
  -- the outline next to `g`, and the direction `g - e`
  have TG : T ≤ G := by
    have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ (G - T) + ε * ((X - (b + 1) * T) - (Y - (b + 1) * W)) := by
      filter_upwards [self_mem_nhdsWithin, ev_pos (a := d * t / f) (b := 1 - (b + 1) * t) (.inl (div_pos (mul_pos d0 t0) f0)),
        ev_neg (a := -1) (b := (b + 1) * (m / b)) (.inl (by norm_num)),
        ev_neg (a := -b) (b := (b + 1) * m) (.inl (neg_neg_of_pos b0)),
        ev_neg (a := -((1 - J) * b)) (b := -c * m - k * b + (b + 1) * (1 - J) * m) (.inl (neg_neg_of_pos (mul_pos (sub_pos.2 J1) b0))),
        ev_neg (a := -b) (b := -m + (b + 1) * m) (.inl (neg_neg_of_pos b0)),
        ev_pos (a := 1) (b := H - (b + 1) * s) (.inl one_pos), ev_pos (a := 1) (b := N1 - (b + 1) * v) (.inl one_pos),
        ev_pos (a := 1) (b := I - (b + 1)) (.inl one_pos),
        (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < F → 0 < F + ε * (-b) by
          by_cases h : 0 < F
          · exact (ev_pos (.inl h)).mono fun _ h _ => h
          · exact .of_forall fun _ h' => absurd h' h)] with ε (ε0 : 0 < ε) a0 a2 a5 a4 a6 b0' b1 b4 aF
      set h := b + 1 with eh
      have u0 : 0 < ⟪U 0, pt y ε (-(ε * h)) 1⟫ := by rw [U0]; exact mul_pos p0 (by linear_combination a0)
      have u1 : 0 < ⟪U 1, pt y ε (-(ε * h)) 1⟫ := by rw [U1]; exact mul_pos p1 ε0
      have u2 : ⟪U 2, pt y ε (-(ε * h)) 1⟫ < 0 := by rw [U2]; exact mul_neg_of_pos_of_neg p2 (by linear_combination a2)
      have u3 : ⟪U 3, pt y ε (-(ε * h)) 1⟫ < 0 := by rw [U3]; exact mul_neg_of_pos_of_neg p3 (by norm_num)
      have v2' : 0 < ⟪V 2, pt y ε (-(ε * h)) 1⟫ := by
        rw [V2]
        refine mul_pos q2 ?_
        have e : -ε - -(ε * h) / b = ε / b := by rw [eh]; field_simp; ring
        rw [e]; exact div_pos ε0 b0
      have v3' : ⟪V 3, pt y ε (-(ε * h)) 1⟫ < 0 := by rw [V3]; exact mul_neg_of_pos_of_neg q3 (neg_neg_of_pos ε0)
      have v4' : 0 < ⟪V 4, pt y ε (-(ε * h)) 1⟫ := by rw [V4]; exact mul_pos q4 (by linear_combination b4)
      have inner_z : 0 < ⟪pt y ε (-(ε * h)) 1, pt y 0 (-1) 1⟫ := by
        refine turnsG S hL (F := F) ε0 (by linarith) (by linarith) F1 J1 k0 eF ⟨κ4, p4, U4⟩ (by linear_combination a4.le) (by linear_combination a5.le)
          (by linear_combination a6.le) (fun hF => ?_) u0 u1 u2 u3 v2' v3' v4'
        have := aF hF
        rw [U4]
        refine mul_pos p4 ?_
        rw [eh]; linear_combination this
      rw [gr] at inner_z
      linear_combination inner_z.le
    linarith [lim key]
  -- the ring at the view from `x 1` to `x 5`
  have M : 0 < f * G - d * T := by
    have g0 : y 6 - y 3 ≠ 0 := by
      intro h
      have h' := (val S.v0 (i := 6) (by decide) 3 Q D).2 (by decide)
      rw [h] at h'
      simp at h'
    have G0 : 0 < G := real_inner_self_pos.2 g0
    have h1 : d * T ≤ d * G := mul_le_mul_of_nonneg_left TG d0.le
    have h2 : d * G < f * G := mul_lt_mul_of_pos_right S.df G0
    linarith
  have Y0 : 0 < Y := by
    have e : Y = (d * W - f * T) + T := by linarith
    rcases T0.lt_or_eq with h | h
    · linarith
    · rw [e, ← h, mul_zero, sub_zero, add_zero]; exact mul_pos d0 W0
  set M' := f * G - d * T with eM
  set gB := X - d * T + f * G with egB
  set E0 := d * W - f * T with eE0
  have zA : 0 < d * (J * Y + c * W + k * T - (Y - d * W + f * T)) - f * (J * X + c * T + k * G - gB) := by
    have h1 : (1 - J) * M' ≤ (1 - J) * -(d * (Y - d * W + f * T) - f * gB) := by
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 J1.le)
      rw [eB]
      have := mul_le_mul_of_nonneg_left gn f0.le
      linarith
    have h2 : 0 < (1 + J * f - J - k) * M' := mul_pos (by linarith [S.jk]) M
    have h3 : 0 ≤ (c + J * d) * E0 := mul_nonneg (add_nonneg S.c0.le (mul_nonneg J0.le d0.le)) dW
    have e : d * (J * Y + c * W + k * T - (Y - d * W + f * T)) - f * (J * X + c * T + k * G - gB) =
        (1 - J) * -(d * (Y - d * W + f * T) - f * gB) + J * (d * E0 + f * M') + c * E0 - k * M' := by
      have eY : Y = d * W + (1 - f) * T := by linarith
      rw [egB, eE0, eM, eY]; ring
    have : J * (d * E0 + f * M') + c * E0 - k * M' + (1 - J) * M' = (1 + J * f - J - k) * M' + (c + J * d) * E0 := by ring
    rw [e]; linarith
  have zC : d * (Y - b * W + m * T) - f * (X - b * T + m * G) < 0 := by
    have h1 : 0 < (1 - f + m) * M' := mul_pos (by linarith [S.f1]) M
    have h2 : 0 ≤ (b - d) * E0 := mul_nonneg (sub_nonneg.2 S.db.le) dW
    have h3 : 0 ≤ f * (gB - G) := mul_nonneg f0.le (by linarith)
    have e : d * (Y - b * W + m * T) - f * (X - b * T + m * G) = -((1 - f + m) * M') - (b - d) * E0 - f * (gB - G) := by
      have eY : Y = d * W + (1 - f) * T := by linarith
      rw [egB, eE0, eM, eY]; ring
    rw [e]; linarith
  have ring : ∀ᶠ ε in 𝓝[>] (0 : ℝ), False := by
    have dsf : d * s - f < 0 := by
      have := mul_lt_mul_of_pos_left s1 d0
      linarith [S.df]
    have dvf : d * v - f < 0 := by
      have := mul_neg_of_pos_of_neg d0 v0
      linarith
    filter_upwards [self_mem_nhdsWithin, ev_pos (a := d - f * F) (b := 1) (.inl dF), ev_neg (a := d * s - f) (b := H) (.inl dsf),
      ev_neg (a := d * v - f) (b := N1) (.inl dvf), ev_neg (a := -(d / b)) (b := -1) (.inl (neg_neg_of_pos (div_pos d0 b0))),
      ev_neg (a := d - f) (b := I) (.inl (sub_neg.2 S.df)),
      ev_pos (a := d * (J * Y + c * W + k * T - (Y - d * W + f * T)) - f * (J * X + c * T + k * G - gB))
        (b := J * Z + c * Y + k * X - (Z - d * Y + f * X)) (.inl zA),
      ev_neg (a := d * (Y - b * W + m * T) - f * (X - b * T + m * G)) (b := Z - b * Y + m * X) (.inl zC),
      ev_pos (a := E0) (b := Y) (by rcases dW.lt_or_eq with h | h; exacts [.inl h, .inr ⟨h.symm, Y0⟩])]
      with ε (ε0 : 0 < ε) a4 b0' b1 b2 b4 hBA hCD hDE
    have eL : d - f * (m / b) > 0 ∨ True := .inr trivial
    have u2z : 0 < ⟪U 2, pt y 0 d (-f)⟫ := by
      have h1 := (val S.u2 (i := 3) (by decide) 1 D B).2 (by decide)
      have h2 := (val S.u2 (i := 3) (by decide) 5 D P).1 (by decide)
      rw [inner_pt]; linarith
    have e2 : ⟪U 2, pt y ε d (-f)⟫ = ⟪U 2, pt y 0 d (-f)⟫ := by rw [U2, U2]
    have u0 : 0 < ⟪U 0, pt y ε d (-f)⟫ := by
      rw [U0]; refine mul_pos p0 ?_
      have e : ε + d * t + -f * (d * t / f) = ε := by field_simp; ring
      rw [e]; exact ε0
    have u1 : 0 < ⟪U 1, pt y ε d (-f)⟫ := by rw [U1]; exact mul_pos p1 ε0
    have u2 : 0 < ⟪U 2, pt y ε d (-f)⟫ := by rw [e2]; exact u2z
    have u3 : 0 < ⟪U 3, pt y ε d (-f)⟫ := by rw [U3, neg_neg]; exact mul_pos p3 f0
    have u4 : 0 < ⟪U 4, pt y ε d (-f)⟫ := by rw [U4]; exact mul_pos p4 (by linear_combination a4)
    have v0' : ⟪V 0, pt y ε d (-f)⟫ < 0 := by rw [V0]; exact mul_neg_of_pos_of_neg q0 (by linear_combination b0')
    have v1' : ⟪V 1, pt y ε d (-f)⟫ < 0 := by rw [V1]; exact mul_neg_of_pos_of_neg q1 (by linear_combination b1)
    have v2' : ⟪V 2, pt y ε d (-f)⟫ < 0 := by rw [V2]; exact mul_neg_of_pos_of_neg q2 (by linear_combination b2)
    have v3' : ⟪V 3, pt y ε d (-f)⟫ < 0 := by rw [V3]; exact mul_neg_of_pos_of_neg q3 (neg_neg_of_pos ε0)
    have v4' : ⟪V 4, pt y ε d (-f)⟫ < 0 := by rw [V4]; exact mul_neg_of_pos_of_neg q4 (by linear_combination b4)
    have O : HasOutline y (pt y ε d (-f)) ![0, 1, 2, 3, 4] := by
      refine ⟨ne_zero_of_inner u0, fun i => ?_⟩
      fin_cases i
      exacts [side S.u0 S.v0 u0 v0' 0 1 (by decide), side S.u1 S.v1 u1 v1' 1 2 (by decide), side S.u2 S.v2 u2 v2' 2 3 (by decide),
        side S.u3 S.v3 u3 v3' 3 4 (by decide), side S.u4 S.v4 u4 v4' 4 0 (by decide)]
    have ha := ht A ε d (-f)
    have hb := ht B ε d (-f)
    have hc := ht C ε d (-f)
    have hd := ht D ε d (-f)
    have he := ht E ε d (-f)
    have BA : ⟪pt y ε d (-f), y 1⟫ < ⟪pt y ε d (-f), y 0⟫ := by rw [hb, ha]; linear_combination hBA
    have CD : ⟪pt y ε d (-f), y 2⟫ < ⟪pt y ε d (-f), y 3⟫ := by rw [hc, hd]; linear_combination hCD
    have DE : ⟪pt y ε d (-f), y 3⟫ < ⟪pt y ε d (-f), y 4⟫ := by rw [hd, he]; linear_combination hDE
    obtain ⟨i, n1, n2, h1, h2⟩ := pk (by decide) (by decide : Function.Injective ![(0 : Fin 7), 1, 2, 3, 4]) O hL (4 : Fin 5)
    have : i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : Fin 5, j ≠ 4 → j ≠ 4 + 1 → j = 1 ∨ j = 2 ∨ j = 3) i n1 n2
    rcases this with rfl | rfl | rfl
    · exact absurd (show ⟪pt y ε d (-f), y 0⟫ ≤ ⟪pt y ε d (-f), y 1⟫ from h1) (not_le.2 BA)
    · exact absurd (show ⟪pt y ε d (-f), y 3⟫ ≤ ⟪pt y ε d (-f), y 2⟫ from h2) (not_le.2 CD)
    · exact absurd (show ⟪pt y ε d (-f), y 4⟫ ≤ ⟪pt y ε d (-f), y 3⟫ from h2) (not_le.2 DE)
  obtain ⟨_, h⟩ := ring.exists
  exact h

theorem Sol.map (S : Sol y U V J c k d f b m) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Sol (fun i => A (y i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i))
      (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) J c k d f b m := by
  have n : ∀ {s n}, IsOuterNormal y s n → IsOuterNormal (fun i => A (y i)) s (LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) n) :=
    fun h i hi j => by simpa [LinearMap.adjoint_inner_left] using h i hi j
  refine ⟨n S.u0, n S.u1, n S.u2, n S.u3, n S.u4, n S.v0, n S.v1, n S.v2, n S.v3, n S.v4, ?_, ?_, ?_,
    S.c0, S.d0, S.db, S.df, S.mb, S.mf, S.f1, S.jk⟩
  · have := congrArg A S.hA; simpa only [map_sub, map_add, map_smul] using this
  · have := congrArg A S.hB; simpa only [map_sub, map_add, map_smul] using this
  · have := congrArg A S.hC; simpa only [map_sub, map_add, map_smul] using this

end TwoParallelFaces

/-- **Two parallel faces that have no vertex in common.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`,
given by outer normals of its ten triangles. With the vertex `3` as origin and `p = x 5 - x 3`, `e = x 4 - x 3`, `g = x 6 - x 3`, the
vertices `0`, `1`, `2` are given by the first three equations. The second and third equation say that the faces `125` and `346` lie in the planes with
first coordinate `1` and `0`. Then, with `d < b`, `d < f`, `m < b`, `m < f < m + 1`, `0 < c` and `J + k < 1 + J f`, the solid is locally
Rupert for every metric.

Why it works: Suppose that it is not. Views next to `e` with a quadrilateral and a pentagon as outline show that `e` is perpendicular to
`x 1 - x 6`, and give two inequalities for the lengths and angles. At views next to `g` one outline turns at each corner in the sense of the
direction `g - e`, so `⟪e, g⟫ ≤ ⟪g, g⟫`. At the view from `x 1` to `x 5`, which is parallel to the two faces, the outline is the ring,
next to it, and every corner of the ring except two neighbors has a higher neighbor. So the shadow has only one peak. -/
theorem TwoParallelFaces.near :
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (J c k d f b m : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) →
    IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) → IsOuterNormal x {0, 1, 6} (V 0) →
    IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) →
    IsOuterNormal x {0, 4, 6} (V 4) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    x 2 - x 3 = (x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3) →
    0 < c → 0 < d → d < b → d < f → m < b → m < f → f < m + 1 → J + k < 1 + J * f →
    ∀ L : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => L (x i)) := by
  intro x U V J c k d f b m u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 hA hB hC c0 d0 db df mb mf f1 jk L
  have S : TwoParallelFaces.Sol x U V J c k d f b m := ⟨u0, u1, u2, u3, u4, v0, v1, v2, v3, v4, hA, hB, hC, c0, d0, db, df, mb, mf, f1, jk⟩
  exact TwoParallelFaces.main (S.map L)

/-! ### An example -/

namespace TwoParallelFaces

noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[1/2, 1, 1], !₂[1, -1, 3/2], !₂[1, -2, 1], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]

noncomputable def exU : Fin 5 → ℝ³ :=
  ![!₂[1, 3/10, 1/5], !₂[1, 0, 0], !₂[0, -1/2, -1], !₂[0, 0, -1], !₂[1, 1, -1/2]]

noncomputable def exV : Fin 5 → ℝ³ :=
  ![!₂[-1/3, 1/6, 1], !₂[-1, -1/2, 1], !₂[-1, -1/2, 0], !₂[-1, 0, 0], !₂[-2, 1, 1]]

theorem ex_face {t : Finset (Fin 7)} {n : ℝ³} (c : ℝ) (h : ∀ j, (j ∈ t → ⟪n, ex j⟫ = c) ∧ (j ∉ t → ⟪n, ex j⟫ < c)) : IsOuterNormal ex t n :=
  fun i hi j => by rw [(h i).1 hi]; exact h j

theorem ex_isLocallyRupert : IsLocallyRupert (univ.image ex) := by
  have face : ∀ (t : Finset (Fin 7)) (n : ℝ³) (c : ℝ), (∀ j, (j ∈ t → ⟪n, ex j⟫ = c) ∧ (j ∉ t → ⟪n, ex j⟫ < c)) → IsOuterNormal ex t n :=
    fun _ _ c h => ex_face c h
  have H := near ex exU exV (1/2) 1 1 1 (3/2) 2 1
  have val : ∀ (n : ℝ³) (j : Fin 7), ⟪n, ex j⟫ = n 0 * ex j 0 + n 1 * ex j 1 + n 2 * ex j 2 := fun n j => by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  have := H (face _ _ 1 ?_) (face _ _ 1 ?_) (face _ _ 0 ?_) (face _ _ 0 ?_) (face _ _ 1 ?_) (face _ _ 1 ?_) (face _ _ 1 ?_)
    (face _ _ 0 ?_) (face _ _ 0 ?_) (face _ _ 1 ?_) ?_ ?_ ?_ one_pos one_pos one_lt_two (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (LinearEquiv.refl ℝ ℝ³)
  · simpa using this
  all_goals first
    | (intro j; rw [val]; fin_cases j <;> simp [ex, exU, exV] <;> norm_num)
    | (ext i; fin_cases i <;> simp [ex])

end TwoParallelFaces

end MinimalityExtra
