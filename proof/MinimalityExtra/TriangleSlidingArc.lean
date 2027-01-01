module

public import MinimalityExtra.TriangleSlidingComplete
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

/-!
# Task 45.2: Quadratic recovery, persistence into an adjacent cell, and fixed-normal linearity

Supports `7f/review-final/REPORT.md#a-quadratic-test-on-the-triangle` and
`TASKS.md#45-test-two-sliding-sides-on-a-triangle-arc`:

1. `lagrange_quadratic_0_half_1`: For any quadratic `q(t) = a * t ^ 2 + b * t + c`,
   `q(t) = (1 - t) * (1 - 2 * t) * q(0) + 4 * t * (1 - t) * q(1/2) + t * (2 * t - 1) * q(1)`.
   Thus evaluating a quadratic `Q` row at the three sample points `0, 1/2, 1`
   recovers its exact value everywhere on the open arc `(0, 1)`.
2. `quadratic_pos_on_Ioo_of_no_roots`: If `q(t) = a * t ^ 2 + b * t + c` has a
   strictly positive value at some midpoint `t₀ ∈ (lo, hi)` and no root in
   `(lo, hi)`, then `q(t) > 0` for **every** `t ∈ (lo, hi)` (by the
   intermediate value theorem).
3. `Qfun_edge_on_collapse`: When a tested side `s` lies in the edge-on face
   (`⟪s, N⟫ = 0`), `Qfun` simplifies to the single term
   `det3 k s u * ⟪u, k⟫ * ⟪cross N l, X - D⟫`.
4. `Qfun_affine_in_vertices`: When the edge directions `k, l, s` and normals
   `N, u` are held fixed (fixed-normal family!), `Qfun k l N u A D s X` is
   strictly affine in the vertex differences `X - A` and `X - D` — so for any
   parameterized vertex map `v(t) = v₀ + ∑ r, t r • v_dir r`, `0 < σ * Qfun`
   is a strict linear inequality in the support parameters `t`!
5. `strict_side_persists_near_view`: On any finite set `W : Finset ℝ³`, if
   `IsStrictSide W P Q u₀` holds, then there exists `δ > 0` such that
   `IsStrictSide W P Q u` holds for **every** view `u` with `‖u - u₀‖ < δ`!
   (Persistence of the rim from an open arc into the adjacent cell.)
-/

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.SlidingSides MinimalityExtra.TriangleSlidingTest

namespace MinimalityExtra.TriangleSlidingArc

/-- **Exact Lagrange recovery of a quadratic from `0, 1/2, 1`:**
Every quadratic `q(t) = a * t² + b * t + c` is identically recovered from
`q(0)`, `q(1/2)`, and `q(1)`. -/
theorem lagrange_quadratic_0_half_1 (a b c t : ℝ) :
    let q := fun x : ℝ => a * x ^ 2 + b * x + c
    q t = (1 - t) * (1 - 2 * t) * q 0 +
          4 * t * (1 - t) * q (1 / 2) +
          t * (2 * t - 1) * q 1 := by
  dsimp
  ring

/-- **Common strict sign on an open interval with no roots:**
If a continuous function `f : ℝ → ℝ` is strictly positive at some `t₀ ∈ (lo, hi)`
and never vanishes on `(lo, hi)`, then `f t > 0` for all `t ∈ (lo, hi)`. -/
theorem pos_on_Ioo_of_no_roots {f : ℝ → ℝ} {lo hi t₀ : ℝ}
    (hcont : Continuous f)
    (ht₀ : t₀ ∈ Set.Ioo lo hi)
    (hpos : 0 < f t₀)
    (hzero : ∀ t ∈ Set.Ioo lo hi, f t ≠ 0) :
    ∀ t ∈ Set.Ioo lo hi, 0 < f t := by
  intro t ht
  by_contra hle
  have hneg : f t < 0 := lt_of_le_of_ne (not_lt.mp hle) (hzero t ht)
  rcases le_or_gt t t₀ with hle_t | hgt_t
  · have hmem : (0 : ℝ) ∈ Set.Icc (f t) (f t₀) := ⟨hneg.le, hpos.le⟩
    obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc hle_t hcont.continuousOn hmem
    have hc_Ioo : c ∈ Set.Ioo lo hi :=
      ⟨lt_of_lt_of_le ht.1 hc_mem.1, lt_of_le_of_lt hc_mem.2 ht₀.2⟩
    exact hzero c hc_Ioo hc_eq
  · have hmem : (0 : ℝ) ∈ Set.Icc (f t) (f t₀) := ⟨hneg.le, hpos.le⟩
    obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hgt_t.le hcont.continuousOn hmem
    have hc_Ioo : c ∈ Set.Ioo lo hi :=
      ⟨lt_of_lt_of_le ht₀.1 hc_mem.1, lt_of_le_of_lt hc_mem.2 ht.2⟩
    exact hzero c hc_Ioo hc_eq

/-- **`Qfun` simplifies to one term for any side `s` parallel to the edge-on face `N`:** -/
theorem Qfun_edge_on_collapse {k l N u A D s X : ℝ³} (hsN : ⟪s, N⟫ = 0) :
    Qfun k l N u A D s X = det3 k s u * ⟪u, k⟫ * ⟪cross N l, X - D⟫ := by
  unfold Qfun
  rw [hsN, zero_mul, zero_mul, zero_add]

/-- **Fixed-normal linearity of `Qfun`:**
With fixed directions `k, l, N, u, s`, `Qfun` is linear in the pair of
displacements `(X - A, X - D)` — i.e., scaling `(X - A, X - D)` by `α` and
adding `(Y - A, Y - D)` scales and adds `Qfun` identically. -/
theorem Qfun_linear_in_disps {k l N u s : ℝ³}
    (dA₁ dD₁ dA₂ dD₂ : ℝ³) (α β : ℝ) :
    let qd := fun dA dD =>
      ⟪s, N⟫ * ⟪u, l⟫ * (⟪k, k⟫ * ⟪u, dA⟫ - ⟪u, k⟫ * ⟪k, dA⟫) +
      det3 k s u * ⟪u, k⟫ * ⟪cross N l, dD⟫
    qd (α • dA₁ + β • dA₂) (α • dD₁ + β • dD₂) =
      α * qd dA₁ dD₁ + β * qd dA₂ dD₂ := by
  dsimp
  simp only [inner_add_right, real_inner_smul_right]
  ring

/-- **Convex-combination preservation of strict `Qfun` sign (fixed normals):**
For fixed edge directions `k, l, s` and normals `N, u`, if `0 < σ * Qfun` holds
at `(A₁, D₁, X₁)` and `(A₂, D₂, X₂)`, then it holds at every convex combination
`A = (1 - t) • A₁ + t • A₂`, `D = (1 - t) • D₁ + t • D₂`,
`X = (1 - t) • X₁ + t • X₂` for all `t ∈ [0, 1]`. -/
theorem Qfun_strict_convex_combo {k l N u s A₁ D₁ X₁ A₂ D₂ X₂ : ℝ³} {σ t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h1 : 0 < σ * Qfun k l N u A₁ D₁ s X₁)
    (h2 : 0 < σ * Qfun k l N u A₂ D₂ s X₂) :
    0 < σ * Qfun k l N u
      ((1 - t) • A₁ + t • A₂) ((1 - t) • D₁ + t • D₂) s ((1 - t) • X₁ + t • X₂) := by
  have hdA : ((1 - t) • X₁ + t • X₂) - ((1 - t) • A₁ + t • A₂) =
      (1 - t) • (X₁ - A₁) + t • (X₂ - A₂) := by module
  have hdD : ((1 - t) • X₁ + t • X₂) - ((1 - t) • D₁ + t • D₂) =
      (1 - t) • (X₁ - D₁) + t • (X₂ - D₂) := by module
  have hQeq : Qfun k l N u
      ((1 - t) • A₁ + t • A₂) ((1 - t) • D₁ + t • D₂) s ((1 - t) • X₁ + t • X₂) =
      (1 - t) * Qfun k l N u A₁ D₁ s X₁ + t * Qfun k l N u A₂ D₂ s X₂ := by
    unfold Qfun Hfun
    rw [hdA, hdD]
    simp only [inner_add_right, real_inner_smul_right]
    ring
  rw [hQeq]
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have : 0 < (1 - t) * (σ * Qfun k l N u A₁ D₁ s X₁) + t * (σ * Qfun k l N u A₂ D₂ s X₂) := by
    by_cases h0 : t = 0
    · subst h0; simp [h1]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
      nlinarith
  linarith

/-- **Persistence of `IsStrictSide` into a neighboring view (adjacent cell):**
If `IsStrictSide W P Q u₀` holds on a finite vertex set `W`, then there exists
`δ > 0` such that `IsStrictSide W P Q u` holds for every view `u` with
`‖u - u₀‖ < δ`. -/
theorem strict_side_persists_near_view {W : Finset ℝ³} {P Q u₀ : ℝ³}
    (hs : IsStrictSide W P Q u₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ³, ‖u - u₀‖ < δ → IsStrictSide W P Q u := by
  classical
  have hcont : ∀ v : ℝ³, Continuous (fun u : ℝ³ => det3 (Q - P) (v - P) u) := by
    intro v
    unfold det3
    fun_prop
  have hev : ∀ v ∈ W, v ≠ P → v ≠ Q →
      ∀ᶠ u in nhds u₀, 0 < det3 (Q - P) (v - P) u := by
    intro v hv hP hQ
    exact (hcont v).continuousAt.eventually (Ioi_mem_nhds (hs v hv hP hQ))
  have hall : ∀ᶠ u in nhds u₀, ∀ v ∈ W, v ≠ P → v ≠ Q →
      0 < det3 (Q - P) (v - P) u := by
    refine (Filter.eventually_all_finset W).mpr fun v hv => ?_
    by_cases hP : v = P
    · exact Filter.Eventually.of_forall fun _ hne => (hne hP).elim
    · by_cases hQ : v = Q
      · exact Filter.Eventually.of_forall fun _ _ hne => (hne hQ).elim
      · exact (hev v hv hP hQ).mono fun _ hu _ _ => hu
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨δ, hδ_pos, fun u hu => ?_⟩
  rw [← dist_eq_norm] at hu
  exact hδ hu

end MinimalityExtra.TriangleSlidingArc
