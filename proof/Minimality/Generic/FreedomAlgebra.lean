module

public import Minimality.Generic.MotionCert

@[expose] public section

/-!
# Generic First-Order-Freedom Algebra (`OB1-FREEDOM-CONSULT-FABLE.md`, secs. 1 & 3)

1. **Row normal forms `(R)`, `(R2)`, `(R4)`** at a fixed view `u₀`:
   - `(R)`: `⟪σ, cross (G x) (cross u₀ e)⟫ + ⟪τ, cross u₀ e⟫ = ⟪G x, ⟪σ, u₀⟫ • e - ⟪σ, e⟫ • u₀⟫ + ⟪τ, cross u₀ e⟫`.
   - `(R2)`: difference of the two end rows of a rim edge `e = x_j - x_i`.
   - `(R4)`: covariant rotation menu `σ = cross e_a e_b` (`⟪σ, v⟫ = det3 e_a e_b v`), where the
     rows of edges `a` and `b` simplify to `δ * ⟪x, G e_a⟫ + ⟪τ, c_a⟫` and `δ * ⟪x, G e_b⟫ + ⟪τ, c_b⟫`.
2. **Lemma M (`lemmaM_single`, `lemmaM_family`):** bilinear mesh LP lemma over a convex hull `conv(G_k)`.
3. **MotionCert corollary (`isRupert_of_lemmaM`):** wiring `lemmaM_family` to `isRupert_of_motionCert`.
4. **Satisfiability (`sat_lemmaM`):** explicit rational instance (`N = 2`, `m = 1`).
-/

namespace Minimality.FreedomAlgebra

open scoped RealInnerProductSpace
open Finset

/-! ### 1. Row normal forms (R), (R2), (R4) -/

section RowNormalForm

/-- `det3 a b v = ⟪cross a b, v⟫`. -/
theorem det3_eq_inner_cross (a b v : ℝ³) : det3 a b v = ⟪cross a b, v⟫ := by
  simp only [det3, cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- **(R) Row normal form:** for any `σ u₀ e x τ : ℝ³` and any map `G : ℝ³ → ℝ³`, with
`c = cross u₀ e` and `δ = ⟪σ, u₀⟫`,
`⟪σ, cross (G x) c⟫ + ⟪τ, c⟫ = ⟪G x, δ • e - ⟪σ, e⟫ • u₀⟫ + ⟪τ, c⟫`. -/
theorem row_normal_form (σ u₀ e x τ : ℝ³) (G : ℝ³ → ℝ³) :
    ⟪σ, cross (G x) (cross u₀ e)⟫ + ⟪τ, cross u₀ e⟫ =
      ⟪G x, ⟪σ, u₀⟫ • e - ⟪σ, e⟫ • u₀⟫ + ⟪τ, cross u₀ e⟫ := by
  simp only [cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- **(R2) End-row difference along a rim edge `e = x_j - x_i`:**
the two end rows `(⟪σ, cross (G x_j) c⟫ + ⟪τ, c⟫)` and `(⟪σ, cross (G x_i) c⟫ + ⟪τ, c⟫)`
differ by `⟪σ, u₀⟫ * ⟪G e, e⟫ - ⟪σ, e⟫ * ⟪G e, u₀⟫`. -/
theorem row_edge_diff (σ u₀ x_i x_j τ : ℝ³) (G : ℝ³ →ₗ[ℝ] ℝ³) :
    let e := x_j - x_i
    let c := cross u₀ e
    (⟪σ, cross (G x_j) c⟫ + ⟪τ, c⟫) - (⟪σ, cross (G x_i) c⟫ + ⟪τ, c⟫) =
      ⟪σ, u₀⟫ * ⟪G e, e⟫ - ⟪σ, e⟫ * ⟪G e, u₀⟫ := by
  intro e c
  rw [row_normal_form σ u₀ e x_j τ G, row_normal_form σ u₀ e x_i τ G]
  have hsub : G x_j - G x_i = G e := (G.map_sub x_j x_i).symm
  calc (⟪G x_j, ⟪σ, u₀⟫ • e - ⟪σ, e⟫ • u₀⟫ + ⟪τ, c⟫) -
        (⟪G x_i, ⟪σ, u₀⟫ • e - ⟪σ, e⟫ • u₀⟫ + ⟪τ, c⟫)
      = ⟪G x_j - G x_i, ⟪σ, u₀⟫ • e - ⟪σ, e⟫ • u₀⟫ := by
        rw [inner_sub_left]; ring
    _ = ⟪G e, ⟪σ, u₀⟫ • e - ⟪σ, e⟫ • u₀⟫ := by rw [hsub]
    _ = ⟪σ, u₀⟫ * ⟪G e, e⟫ - ⟪σ, e⟫ * ⟪G e, u₀⟫ := by
        rw [inner_sub_right, inner_smul_right, inner_smul_right]

/-- **(R4) Rotation menu `σ = cross e_a e_b` on edge `e_a`:**
for `σ = cross e_a e_b` (`⟪σ, v⟫ = det3 e_a e_b v`), `δ = det3 e_a e_b u₀`, and symmetric
`G : ℝ³ →ₗ[ℝ] ℝ³`, the row of edge `e_a` equals `δ * ⟪x, G e_a⟫ + ⟪τ, cross u₀ e_a⟫`. -/
theorem row_menu_a (e_a e_b u₀ x τ : ℝ³) (G : ℝ³ →ₗ[ℝ] ℝ³)
    (hG : ∀ u v : ℝ³, ⟪G u, v⟫ = ⟪u, G v⟫) :
    let σ := cross e_a e_b
    let δ := det3 e_a e_b u₀
    ⟪σ, cross (G x) (cross u₀ e_a)⟫ + ⟪τ, cross u₀ e_a⟫ =
      δ * ⟪x, G e_a⟫ + ⟪τ, cross u₀ e_a⟫ := by
  intro σ δ
  rw [row_normal_form σ u₀ e_a x τ G]
  have hσa : ⟪σ, e_a⟫ = 0 := by
    simp only [σ, cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hσu : ⟪σ, u₀⟫ = δ := (det3_eq_inner_cross e_a e_b u₀).symm
  rw [hσa, zero_smul, sub_zero, hσu, inner_smul_right, hG x e_a]

/-- **(R4) Rotation menu `σ = cross e_a e_b` on edge `e_b`:**
for `σ = cross e_a e_b` (`⟪σ, v⟫ = det3 e_a e_b v`), `δ = det3 e_a e_b u₀`, and symmetric
`G : ℝ³ →ₗ[ℝ] ℝ³`, the row of edge `e_b` equals `δ * ⟪x, G e_b⟫ + ⟪τ, cross u₀ e_b⟫`. -/
theorem row_menu_b (e_a e_b u₀ x τ : ℝ³) (G : ℝ³ →ₗ[ℝ] ℝ³)
    (hG : ∀ u v : ℝ³, ⟪G u, v⟫ = ⟪u, G v⟫) :
    let σ := cross e_a e_b
    let δ := det3 e_a e_b u₀
    ⟪σ, cross (G x) (cross u₀ e_b)⟫ + ⟪τ, cross u₀ e_b⟫ =
      δ * ⟪x, G e_b⟫ + ⟪τ, cross u₀ e_b⟫ := by
  intro σ δ
  rw [row_normal_form σ u₀ e_b x τ G]
  have hσb : ⟪σ, e_b⟫ = 0 := by
    simp only [σ, cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hσu : ⟪σ, u₀⟫ = δ := (det3_eq_inner_cross e_a e_b u₀).symm
  rw [hσb, zero_smul, sub_zero, hσu, inner_smul_right, hG x e_b]

end RowNormalForm

/-! ### 2. Lemma M (the mesh LP lemma over a convex hull) -/

section LemmaM

/-- **Lemma M (single row, abstract bilinear form):**
if `ρ : S →ₗ[ℝ] G →ₗ[ℝ] ℝ` is bilinear, `t k j = t j k`, and
`0 < (1/2) * (ρ (s k) (G_pts j) + ρ (s j) (G_pts k)) + t k j` for all `k ≤ j`, then for any
convex weights `w ≥ 0`, `∑ k, w k = 1`,
`0 < ρ (∑ k, w k • s k) (∑ j, w j • G_pts j) + ∑ k, ∑ j, (w k * w j) * t k j`. -/
theorem lemmaM_single {S G : Type*} [AddCommMonoid S] [Module ℝ S]
    [AddCommMonoid G] [Module ℝ G]
    (ρ : S →ₗ[ℝ] G →ₗ[ℝ] ℝ) {N : ℕ}
    (G_pts : Fin N → G) (s : Fin N → S) (t : Fin N → Fin N → ℝ)
    (ht_sym : ∀ k j : Fin N, t k j = t j k)
    (hpair : ∀ k j : Fin N, k ≤ j →
      0 < (1 / 2 : ℝ) * (ρ (s k) (G_pts j) + ρ (s j) (G_pts k)) + t k j)
    (w : Fin N → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k : Fin N, w k = 1) :
    0 < ρ (∑ k : Fin N, w k • s k) (∑ j : Fin N, w j • G_pts j) +
      ∑ k : Fin N, ∑ j : Fin N, (w k * w j) * t k j := by
  have hρ_expand : ρ (∑ k : Fin N, w k • s k) (∑ j : Fin N, w j • G_pts j) =
      ∑ k : Fin N, ∑ j : Fin N, (w k * w j) * ρ (s k) (G_pts j) := by
    simp only [map_sum, map_smul, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hρ_sym : ∑ k : Fin N, ∑ j : Fin N, (w k * w j) * ρ (s k) (G_pts j) =
      ∑ k : Fin N, ∑ j : Fin N,
        (w k * w j) * ((1 / 2 : ℝ) * (ρ (s k) (G_pts j) + ρ (s j) (G_pts k))) := by
    have hswap : ∑ k : Fin N, ∑ j : Fin N, (w k * w j) * ρ (s j) (G_pts k) =
        ∑ k : Fin N, ∑ j : Fin N, (w k * w j) * ρ (s k) (G_pts j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    calc ∑ k : Fin N, ∑ j : Fin N, (w k * w j) * ρ (s k) (G_pts j)
        = (1 / 2 : ℝ) * (∑ k : Fin N, ∑ j : Fin N, (w k * w j) * ρ (s k) (G_pts j) +
            ∑ k : Fin N, ∑ j : Fin N, (w k * w j) * ρ (s j) (G_pts k)) := by
          rw [hswap]; ring
      _ = ∑ k : Fin N, ∑ j : Fin N,
            (w k * w j) * ((1 / 2 : ℝ) * (ρ (s k) (G_pts j) + ρ (s j) (G_pts k))) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  rw [hρ_expand, hρ_sym, ← Finset.sum_add_distrib]
  have hsum_eq : ∑ k : Fin N, ((∑ j : Fin N, (w k * w j) *
        ((1 / 2 : ℝ) * (ρ (s k) (G_pts j) + ρ (s j) (G_pts k)))) +
        ∑ j : Fin N, (w k * w j) * t k j) =
      ∑ k : Fin N, ∑ j : Fin N, (w k * w j) *
        ((1 / 2 : ℝ) * (ρ (s k) (G_pts j) + ρ (s j) (G_pts k)) + t k j) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum_eq]
  have hpair_all : ∀ k j : Fin N,
      0 < (1 / 2 : ℝ) * (ρ (s k) (G_pts j) + ρ (s j) (G_pts k)) + t k j := by
    intro k j
    rcases le_total k j with hkj | hjk
    · exact hpair k j hkj
    · have := hpair j k hjk
      rw [ht_sym k j]
      linarith
  obtain ⟨k₀, -, hk₀⟩ : ∃ k₀ ∈ (univ : Finset (Fin N)), 0 < w k₀ := by
    by_contra h
    push Not at h
    have h0 : ∑ k : Fin N, w k ≤ 0 := Finset.sum_nonpos fun k hk => h k hk
    linarith
  have hterm_nonneg : ∀ k j : Fin N,
      0 ≤ (w k * w j) * ((1 / 2 : ℝ) * (ρ (s k) (G_pts j) + ρ (s j) (G_pts k)) + t k j) := by
    intro k j
    exact mul_nonneg (mul_nonneg (hw0 k) (hw0 j)) (hpair_all k j).le
  have hrow_nonneg : ∀ k : Fin N,
      0 ≤ ∑ j : Fin N, (w k * w j) *
        ((1 / 2 : ℝ) * (ρ (s k) (G_pts j) + ρ (s j) (G_pts k)) + t k j) := by
    intro k
    exact Finset.sum_nonneg fun j _ => hterm_nonneg k j
  have hk₀_pos : 0 < ∑ j : Fin N, (w k₀ * w j) *
      ((1 / 2 : ℝ) * (ρ (s k₀) (G_pts j) + ρ (s j) (G_pts k₀)) + t k₀ j) := by
    refine Finset.sum_pos' (fun j _ => hterm_nonneg k₀ j) ⟨k₀, mem_univ k₀, ?_⟩
    exact mul_pos (mul_pos hk₀ hk₀) (hpair_all k₀ k₀)
  exact Finset.sum_pos' (fun k _ => hrow_nonneg k) ⟨k₀, mem_univ k₀, hk₀_pos⟩

/-- **Lemma M (finite family of rows, vector `τ`):**
if `τ k j = τ j k` in `ℝ³` and `(1/2)(ρ r (s k) (G_pts j) + ρ r (s j) (G_pts k)) + ⟪τ k j, c r⟫ > 0`
for every row `r : Fin m` and pair `k ≤ j`, then for every `G_val` in `conv(G_pts)` there exist
`σ : S` and `τ_out : ℝ³` making `ρ r σ G_val + ⟪τ_out, c r⟫ > 0` for all `r : Fin m` simultaneously. -/
theorem lemmaM_family {S G : Type*} [AddCommMonoid S] [Module ℝ S]
    [AddCommMonoid G] [Module ℝ G]
    {m N : ℕ} (ρ : Fin m → S →ₗ[ℝ] G →ₗ[ℝ] ℝ) (c : Fin m → ℝ³)
    (G_pts : Fin N → G) (s : Fin N → S) (τ : Fin N → Fin N → ℝ³)
    (hτ_sym : ∀ k j : Fin N, τ k j = τ j k)
    (hpair : ∀ r : Fin m, ∀ k j : Fin N, k ≤ j →
      0 < (1 / 2 : ℝ) * (ρ r (s k) (G_pts j) + ρ r (s j) (G_pts k)) + ⟪τ k j, c r⟫)
    (G_val : G)
    (hconv : ∃ w : Fin N → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k : Fin N, w k = 1 ∧
      G_val = ∑ k : Fin N, w k • G_pts k) :
    ∃ (σ : S) (τ_out : ℝ³), ∀ r : Fin m, 0 < ρ r σ G_val + ⟪τ_out, c r⟫ := by
  obtain ⟨w, hw0, hw1, rfl⟩ := hconv
  refine ⟨∑ k : Fin N, w k • s k, ∑ k : Fin N, ∑ j : Fin N, (w k * w j) • τ k j, fun r => ?_⟩
  have hτ_expand : ⟪∑ k : Fin N, ∑ j : Fin N, (w k * w j) • τ k j, c r⟫ =
      ∑ k : Fin N, ∑ j : Fin N, (w k * w j) * ⟪τ k j, c r⟫ := by
    simp only [sum_inner, real_inner_smul_left]
  rw [hτ_expand]
  exact lemmaM_single (ρ r) G_pts s (fun k j => ⟪τ k j, c r⟫)
    (fun k j => by rw [hτ_sym k j]) (hpair r) w hw0 hw1

end LemmaM

/-! ### 3. Corollary wiring Lemma M to `MotionCert` -/

section MotionCertWiring

/-- **MotionCert + Lemma M corollary:**
if for every `G_val` in `conv(G_pts)` the `MotionCert` at fixed view `(u₀, d)` (`u₀ ≠ 0`) on
point set `V_of G_val` is implied by positivity of the rows `ρ r ω G_val + ⟪τ_vec, c r⟫`
(`r : Fin m`), and the symmetric pair inequalities of Lemma M hold, then `IsRupert (V_of G_val)`
for every `G_val` in `conv(G_pts)`. -/
theorem isRupert_of_lemmaM {G : Type*} [AddCommMonoid G] [Module ℝ G]
    {m N : ℕ} (u₀ d : ℝ³) (hu : u₀ ≠ 0) (V_of : G → Finset ℝ³)
    (ρ : Fin m → ℝ³ →ₗ[ℝ] G →ₗ[ℝ] ℝ) (c : Fin m → ℝ³)
    (G_pts : Fin N → G) (s : Fin N → ℝ³) (τ : Fin N → Fin N → ℝ³)
    (hτ_sym : ∀ k j : Fin N, τ k j = τ j k)
    (hpair : ∀ r : Fin m, ∀ k j : Fin N, k ≤ j →
      0 < (1 / 2 : ℝ) * (ρ r (s k) (G_pts j) + ρ r (s j) (G_pts k)) + ⟪τ k j, c r⟫)
    (hcert : ∀ (G_val : G) (ω τ_vec : ℝ³),
      (∀ r : Fin m, 0 < ρ r ω G_val + ⟪τ_vec, c r⟫) →
      ∀ x ∈ V_of G_val, MotionCert (V_of G_val) u₀ d ω τ_vec x)
    (G_val : G)
    (hconv : ∃ w : Fin N → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k : Fin N, w k = 1 ∧
      G_val = ∑ k : Fin N, w k • G_pts k) :
    IsRupert (V_of G_val) := by
  obtain ⟨ω, τ_vec, hrows⟩ := lemmaM_family ρ c G_pts s τ hτ_sym hpair G_val hconv
  exact isRupert_of_motionCert (V_of G_val) u₀ d ω τ_vec hu (hcert G_val ω τ_vec hrows)

end MotionCertWiring

/-! ### 4. Satisfiability for Lemma M (`N = 2`, `m = 1`) -/

section Sat

noncomputable def sat_ρ : Fin 1 → ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ :=
  ![LinearMap.mul ℝ ℝ]

noncomputable def sat_c : Fin 1 → ℝ³ := ![!₂[1, 0, 0]]
def sat_G : Fin 2 → ℝ := ![1, 2]
def sat_s : Fin 2 → ℝ := ![1, 3]
noncomputable def sat_τ : Fin 2 → Fin 2 → ℝ³ :=
  ![![!₂[0, 0, 0], !₂[-1, 0, 0]], ![!₂[-1, 0, 0], !₂[0, 0, 0]]]

/-- Explicit rational satisfiability instance for `lemmaM_family` (`N = 2`, `m = 1`, `s₀ ≠ s₁`):
for every `G_val ∈ conv(1, 2)`, there exist `σ : ℝ` and `τ_out : ℝ³` with `0 < σ * G_val + ⟪τ_out, c₀⟫`. -/
theorem sat_lemmaM (G_val : ℝ)
    (hconv : ∃ w : Fin 2 → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k : Fin 2, w k = 1 ∧
      G_val = ∑ k : Fin 2, w k • sat_G k) :
    ∃ (σ : ℝ) (τ_out : ℝ³), ∀ r : Fin 1, 0 < sat_ρ r σ G_val + ⟪τ_out, sat_c r⟫ := by
  refine lemmaM_family sat_ρ sat_c sat_G sat_s sat_τ ?_ ?_ G_val hconv
  · intro k j; fin_cases k <;> fin_cases j <;> dsimp <;> rfl
  · intro r k j hkj
    fin_cases r; fin_cases k <;> fin_cases j
    · norm_num [sat_ρ, sat_c, sat_G, sat_s, sat_τ, PiLp.inner_apply, Fin.sum_univ_three]
    · norm_num [sat_ρ, sat_c, sat_G, sat_s, sat_τ, PiLp.inner_apply, Fin.sum_univ_three]
    · exfalso; revert hkj; decide
    · norm_num [sat_ρ, sat_c, sat_G, sat_s, sat_τ, PiLp.inner_apply, Fin.sum_univ_three]

end Sat

end Minimality.FreedomAlgebra
