module

public import Minimality.Type29TieS1
public import Minimality.Type29ChamberJ

/-!
# Type 29: T2 (`s = 1`, `q > 0`, `a ≤ h`, `⟪U, B⟫ = 0`)

Along `v = x 6 - x 4 = t (x 1 - x 5)` with `z_i = ⟪x_i - x 6, x 6 - x 4⟫`:
* `z3 = 0` (from `⟪U, B⟫ = 0`), `z4 = -⟪B, B⟫ < 0`, `z5 = -⟪B, C⟫ ≥ 0`, `z5 - z1 = ⟪B, B⟫ / t > 0`.
* `z0 = (1 - h) z1 + (b / t) ⟪B, B⟫ + a (z1 - z4)`.

Three theorems, and the wall `WallS1bN` from them:
* `t2_A`: `0 < z0`, view `(x 6 - x 4, x 6 - x 5, x 1 - x 0)` on rim `03415`.
* `t2_B`: `z0 < 0`, view `(x 6 - x 4, -((x 4 - x 1) + ε (x 0 - x 1)), 0)` on rim `01463`.
* `t2_C`: `z0 = 0`, view `(x 6 - x 4, x 6 - x 3, x 6 - x 5)` on rim `03415`, unless `h = 1` and `⟪U, C⟫ = 0`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.TieS1b
open Minimality.H29.Edge34 Minimality.EdgeTie Minimality.SVC Minimality.SVCC Minimality.LexCell

section geom
variable {x : Fin 7 → ℝ³}

/-- **T2 case A (`z0 > 0`)**: view `(x 6 - x 4, x 6 - x 5, x 1 - x 0)` on the 5-vertex rim `03415`. -/
theorem t2_A (N : NF29 x) (hs : N.s = 1) (hg : 0 < g5 N)
    (hUB : ⟪x 3 - x 6, x 4 - x 6⟫ = 0)
    (hz0 : 0 < ⟪x 0 - x 6, x 6 - x 4⟫) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  have hD := stageG_D2pos N
  set F := s0x_fac29 N.facets with hF
  have r6 : x 6 - x 4 = (-N.t) • (x 1 - x 5) := by
    rw [N.x6, N.x1, N.x4, N.x5, hs]; simp only [nfP]; module
  have z1 : ⟪F.N 1, x 6 - x 4⟫ = 0 := by
    rw [r6, real_inner_smul_right, edge_zero F 1 (by decide) (by decide), mul_zero]
  have z5 : ⟪F.N 5, x 6 - x 4⟫ = 0 := edge_zero F 5 (by decide) (by decide)
  have z7 : ⟪F.N 7, x 6 - x 4⟫ = 0 := edge_zero F 7 (by decide) (by decide)
  have n2 : ⟪F.N 2, x 6 - x 4⟫ < 0 := by
    rw [r6, real_inner_smul_right, hF, facing_eq, slk15_2]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos N.ht) (mul_pos hD hg)
  have n0 : ⟪F.N 0, x 6 - x 4⟫ < 0 := by
    rw [r6, real_inner_smul_right]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos N.ht) (edge_pos F 0 (by decide) (by decide))
  have n4 : ⟪F.N 4, x 6 - x 4⟫ < 0 := edge_neg F 4 (by decide) (by decide)
  have n6 : ⟪F.N 6, x 6 - x 4⟫ < 0 := edge_neg F 6 (by decide) (by decide)
  have p3 : 0 < ⟪F.N 3, x 6 - x 4⟫ := by
    rw [r6, real_inner_smul_right]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos N.ht) (edge_neg F 3 (by decide) (by decide))
  have p8 : 0 < ⟪F.N 8, x 6 - x 4⟫ := edge_pos F 8 (by decide) (by decide)
  have n1d : ⟪F.N 1, x 6 - x 5⟫ < 0 := edge_neg F 1 (by decide) (by decide)
  have z5d : ⟪F.N 5, x 6 - x 5⟫ = 0 := edge_zero F 5 (by decide) (by decide)
  have p5e : 0 < ⟪F.N 5, x 1 - x 0⟫ := edge_pos F 5 (by decide) (by decide)
  have p7d : 0 < ⟪F.N 7, x 6 - x 5⟫ := edge_pos F 7 (by decide) (by decide)
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
    (c := (![0, 3, 4, 1, 5] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![0, 3, 4, 1, 5] : Fin 5 → Fin 7) := by decide
        exact h) (U := {3, 5, 7, 8}) (Dn := {0, 1, 2, 4, 6})
    (by unfold S0xCycUD; decide) (x 6 - x 4) (x 6 - x 5) (x 1 - x 0)
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl p3
        | exact Or.inr ⟨z5, Or.inr ⟨z5d, p5e⟩⟩
        | exact Or.inr ⟨z7, Or.inl p7d⟩
        | exact Or.inl p8)
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl (neg_pos.2 n0)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact z1, Or.inl (neg_pos.2 n1d)⟩
        | exact Or.inl (neg_pos.2 n2)
        | exact Or.inl (neg_pos.2 n4)
        | exact Or.inl (neg_pos.2 n6))
  have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have eB : ∀ y : ℝ³, ⟪y, x 6 - x 4⟫ = -⟪y, x 4 - x 6⟫ := fun y => by rw [← inner_neg_right, neg_sub]
  have k30 : ⟪x 3, x 6 - x 4⟫ < ⟪x 0, x 6 - x 4⟫ := by
    rw [inner_sub_left] at hUB hz0
    have k36 : ⟪x 3, x 6 - x 4⟫ = ⟪x 6, x 6 - x 4⟫ := by rw [eB, eB]; linarith
    linarith
  have k43 : ⟪x 4, x 6 - x 4⟫ < ⟪x 3, x 6 - x 4⟫ := by
    rw [inner_sub_left] at hBB hUB; rw [eB, eB]; linarith
  have k15 : ⟪x 1, x 6 - x 4⟫ < ⟪x 5, x 6 - x 4⟫ := by
    have hp : 0 < ⟪x 1 - x 5, x 1 - x 5⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
    have h : ⟪x 5 - x 1, x 6 - x 4⟫ = N.t * ⟪x 1 - x 5, x 1 - x 5⟫ := by
      rw [r6, real_inner_smul_right, show x 5 - x 1 = -(x 1 - x 5) by abel, inner_neg_left]; ring
    rw [inner_sub_left] at h; linarith [mul_pos N.ht hp]
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  clear z1 z5 z7 n2 n0 n4 n6 p3 p8 n1d z5d p5e p7d F hn hF hD r6 hBB
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · -- (0, 3, 4, 1)
    rcases hc with hc | hc
    · obtain ⟨_, m2, _, _⟩ := key_of_not_clause hc
      have h2 := key_base m2; simp at h2; linarith only [h2, k43]
    · obtain ⟨m1, _, _, _⟩ := key_of_not_clause hc
      have h1 := key_base m1; simp at h1; linarith only [h1, k30]
  · -- (0, 3, 4, 5)
    rcases hc with hc | hc
    · obtain ⟨_, m2, _, _⟩ := key_of_not_clause hc
      have h2 := key_base m2; simp at h2; linarith only [h2, k43]
    · obtain ⟨m1, _, _, _⟩ := key_of_not_clause hc
      have h1 := key_base m1; simp at h1; linarith only [h1, k30]
  · -- (0, 3, 1, 5)
    rcases hc with hc | hc
    · obtain ⟨_, _, _, m4⟩ := key_of_not_clause hc
      have h4 := key_base m4; simp at h4; linarith only [h4, k15]
    · obtain ⟨m1, _, _, _⟩ := key_of_not_clause hc
      have h1 := key_base m1; simp at h1; linarith only [h1, k30]
  · -- (0, 4, 1, 5)
    rcases hc with hc | hc
    · obtain ⟨_, _, _, m4⟩ := key_of_not_clause hc
      have h4 := key_base m4; simp at h4; linarith only [h4, k15]
    · obtain ⟨m1, _, _, _⟩ := key_of_not_clause hc
      have h1 := key_base m1; simp at h1; linarith only [h1, k43, k30]
  · -- (3, 4, 1, 5)
    rcases hc with hc | hc
    · obtain ⟨_, _, _, m4⟩ := key_of_not_clause hc
      have h4 := key_base m4; simp at h4; linarith only [h4, k15]
    · obtain ⟨m1, _, _, _⟩ := key_of_not_clause hc
      have h1 := key_base m1; simp at h1; linarith only [h1, k43]

/-- **T2 case B (`z0 < 0`)**: view `(x 6 - x 4, -((x 4 - x 1) + ε (x 0 - x 1)), 0)`
    on the 5-vertex rim `01463`. -/
theorem t2_B (N : NF29 x) (hb0 : 0 < N.b0) (hs : N.s = 1) (h1 : N.h0 ≤ 1) (hg : 0 < g5 N)
    (hUB : ⟪x 3 - x 6, x 4 - x 6⟫ = 0)
    (hz0 : ⟪x 0 - x 6, x 6 - x 4⟫ < 0) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  have hD := stageG_D2pos N
  set F := s0x_fac29 N.facets with hF
  have r6 : x 6 - x 4 = (-N.t) • (x 1 - x 5) := by
    rw [N.x6, N.x1, N.x4, N.x5, hs]; simp only [nfP]; module
  have z1 : ⟪F.N 1, x 6 - x 4⟫ = 0 := by
    rw [r6, real_inner_smul_right, edge_zero F 1 (by decide) (by decide), mul_zero]
  have z5 : ⟪F.N 5, x 6 - x 4⟫ = 0 := edge_zero F 5 (by decide) (by decide)
  have z7 : ⟪F.N 7, x 6 - x 4⟫ = 0 := edge_zero F 7 (by decide) (by decide)
  have n2 : ⟪F.N 2, x 6 - x 4⟫ < 0 := by
    rw [r6, real_inner_smul_right, hF, facing_eq, slk15_2]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos N.ht) (mul_pos hD hg)
  have n0 : ⟪F.N 0, x 6 - x 4⟫ < 0 := by
    rw [r6, real_inner_smul_right]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos N.ht) (edge_pos F 0 (by decide) (by decide))
  have n4 : ⟪F.N 4, x 6 - x 4⟫ < 0 := edge_neg F 4 (by decide) (by decide)
  have n6 : ⟪F.N 6, x 6 - x 4⟫ < 0 := edge_neg F 6 (by decide) (by decide)
  have p3 : 0 < ⟪F.N 3, x 6 - x 4⟫ := by
    rw [r6, real_inner_smul_right]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos N.ht) (edge_neg F 3 (by decide) (by decide))
  have p8 : 0 < ⟪F.N 8, x 6 - x 4⟫ := edge_pos F 8 (by decide) (by decide)
  obtain ⟨ε, hε, he⟩ : ∃ ε : ℝ, 0 < ε ∧ 0 < 1 - ε * (-N.a0 - N.h0) := by
    refine ⟨1 / (|-N.a0 - N.h0| + 1), by positivity, ?_⟩
    have hpos : 0 < |-N.a0 - N.h0| + 1 := by positivity
    rw [sub_pos, div_mul_eq_mul_div, one_mul, div_lt_one hpos]
    linarith [le_abs_self (-N.a0 - N.h0)]
  set d : ℝ³ := -((x 4 - x 1) + ε • (x 0 - x 1)) with hd_def
  have p1d : 0 < ⟪F.N 1, d⟫ := by
    rw [hd_def, inner_neg_right, inner_add_right, real_inner_smul_right,
      edge_zero F 1 (i := 0) (j := 1) (by decide) (by decide)]
    linarith [edge_neg F 1 (i := 4) (j := 1) (by decide) (by decide)]
  have p5d : 0 < ⟪F.N 5, d⟫ := by
    rw [hd_def, inner_neg_right, inner_add_right, real_inner_smul_right,
      edge_zero F 5 (i := 4) (j := 1) (by decide) (by decide)]
    nlinarith [edge_neg F 5 (i := 0) (j := 1) (by decide) (by decide)]
  have n7d : ⟪F.N 7, d⟫ < 0 := by
    rw [hd_def, inner_neg_right, inner_add_right, real_inner_smul_right,
      hF, facing_eq, facing_eq, slk_346, slk_346, slk_346]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, hs]
    have := mul_pos hD (mul_pos N.ht he)
    linarith
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
    (c := (![0, 1, 4, 6, 3] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![0, 1, 4, 6, 3] : Fin 5 → Fin 7) := by decide
        exact h) (U := {1, 3, 5, 8}) (Dn := {0, 2, 4, 7})
    (by unfold S0xCycUD; decide) (x 6 - x 4) d 0
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inr ⟨z1, Or.inl p1d⟩
        | exact Or.inl p3
        | exact Or.inr ⟨z5, Or.inl p5d⟩
        | exact Or.inl p8)
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl (neg_pos.2 n0)
        | exact Or.inl (neg_pos.2 n2)
        | exact Or.inl (neg_pos.2 n4)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact z7, Or.inl (neg_pos.2 n7d)⟩)
  have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have eB : ∀ y : ℝ³, ⟪y, x 6 - x 4⟫ = -⟪y, x 4 - x 6⟫ := fun y => by rw [← inner_neg_right, neg_sub]
  have k46 : ⟪x 4, x 6 - x 4⟫ < ⟪x 6, x 6 - x 4⟫ := by
    rw [inner_sub_left] at hBB; rw [eB, eB]; linarith
  have k63 : ⟪x 6, x 6 - x 4⟫ = ⟪x 3, x 6 - x 4⟫ := by
    rw [inner_sub_left] at hUB; rw [eB, eB]; linarith
  have k06 : ⟪x 0, x 6 - x 4⟫ < ⟪x 6, x 6 - x 4⟫ := by rw [inner_sub_left] at hz0; linarith
  have r0 : x 0 - x 1 = N.h0 • (x 3 - x 4) - N.b0 • (x 1 - x 5) + (-N.a0 - N.h0) • (x 1 - x 4) := by
    rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have hz0_eq : N.t * ⟪x 0 - x 6, x 6 - x 4⟫ =
      N.t * ((1 - N.h0) * ⟪x 1 - x 6, x 6 - x 4⟫ + (-N.a0) * ⟪x 1 - x 4, x 6 - x 4⟫) +
      N.b0 * ⟪x 4 - x 6, x 4 - x 6⟫ := by
    have h := congrArg (fun y => ⟪y, x 6 - x 4⟫) r0
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at h
    have hb_eq : N.t * ⟪x 1 - x 5, x 6 - x 4⟫ = -⟪x 4 - x 6, x 4 - x 6⟫ := by
      rw [← real_inner_smul_left, show N.t • (x 1 - x 5) = -(x 6 - x 4) by rw [r6]; module,
        inner_neg_left, show x 6 - x 4 = -(x 4 - x 6) by abel, inner_neg_left, inner_neg_right,
        neg_neg]
    have h3 : ⟪x 3, x 6 - x 4⟫ = ⟪x 6, x 6 - x 4⟫ := k63.symm
    have hsub : ⟪x 0 - x 6, x 6 - x 4⟫ = ⟪x 0, x 6 - x 4⟫ - ⟪x 6, x 6 - x 4⟫ := inner_sub_left _ _ _
    have hsub1 : ⟪x 1 - x 6, x 6 - x 4⟫ = ⟪x 1, x 6 - x 4⟫ - ⟪x 6, x 6 - x 4⟫ := inner_sub_left _ _ _
    have hsub14 : ⟪x 1 - x 4, x 6 - x 4⟫ = ⟪x 1, x 6 - x 4⟫ - ⟪x 4, x 6 - x 4⟫ := inner_sub_left _ _ _
    rw [hsub, hsub1, hsub14]
    rw [inner_sub_left] at hb_eq
    linear_combination N.t * h + N.t * N.h0 * h3 - N.b0 * hb_eq
  have k16 : ⟪x 1, x 6 - x 4⟫ < ⟪x 6, x 6 - x 4⟫ := by
    by_contra hge; push Not at hge
    have hz1 : 0 ≤ ⟪x 1 - x 6, x 6 - x 4⟫ := by rw [inner_sub_left]; linarith
    have hz14 : 0 < ⟪x 1 - x 4, x 6 - x 4⟫ := by rw [inner_sub_left]; linarith
    have hp1 : 0 ≤ (1 - N.h0) * ⟪x 1 - x 6, x 6 - x 4⟫ := mul_nonneg (sub_nonneg.2 h1) hz1
    have hp2 : 0 < (-N.a0) * ⟪x 1 - x 4, x 6 - x 4⟫ := mul_pos (neg_pos.2 N.ha0) hz14
    have hp3 : 0 < N.b0 * ⟪x 4 - x 6, x 4 - x 6⟫ := mul_pos hb0 hBB
    have hlt : N.t * ⟪x 0 - x 6, x 6 - x 4⟫ < 0 := mul_neg_of_pos_of_neg N.ht hz0
    nlinarith [N.ht]
  have bad : ⟪x 4, x 6 - x 4⟫ ≤ ⟪x 1, x 6 - x 4⟫ → ⟪x 0, x 6 - x 4⟫ ≤ ⟪x 1, x 6 - x 4⟫ → False := by
    intro h41 h01
    have hz1 : ⟪x 1 - x 6, x 6 - x 4⟫ < 0 := by rw [inner_sub_left]; linarith
    have hz14 : 0 ≤ ⟪x 1 - x 4, x 6 - x 4⟫ := by rw [inner_sub_left]; linarith
    have hz01 : ⟪x 0 - x 6, x 6 - x 4⟫ ≤ ⟪x 1 - x 6, x 6 - x 4⟫ := by
      rw [inner_sub_left, inner_sub_left]; linarith
    have hp1 : ⟪x 1 - x 6, x 6 - x 4⟫ ≤ (1 - N.h0) * ⟪x 1 - x 6, x 6 - x 4⟫ := by
      nlinarith [N.hh0, hz1]
    have hp2 : 0 ≤ (-N.a0) * ⟪x 1 - x 4, x 6 - x 4⟫ := mul_nonneg (neg_pos.2 N.ha0).le hz14
    have hp3 : 0 < N.b0 * ⟪x 4 - x 6, x 4 - x 6⟫ := mul_pos hb0 hBB
    nlinarith [N.ht]
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  clear z1 z5 z7 n2 n0 n4 n6 p3 p8 p1d p5d n7d F hn hF hD r6 hBB r0 hz0_eq
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · -- (0, 1, 4, 6)
    rcases hc with hc | hc
    · obtain ⟨_, _, m3, _⟩ := key_of_not_clause hc
      have h3 := key_base m3; simp at h3; linarith only [h3, k06]
    · obtain ⟨m1, _, m3, _⟩ := key_of_not_clause hc
      have h1 := key_base m1; have h3 := key_base m3; simp at h1 h3
      exact bad (by linarith only [h3]) (by linarith only [h1])
  · -- (0, 1, 4, 3)
    rcases hc with hc | hc
    · obtain ⟨_, _, m3, _⟩ := key_of_not_clause hc
      have h3 := key_base m3; simp at h3; linarith only [h3, k06, k63]
    · obtain ⟨m1, _, m3, _⟩ := key_of_not_clause hc
      have h1 := key_base m1; have h3 := key_base m3; simp at h1 h3
      exact bad (by linarith only [h3]) (by linarith only [h1])
  · -- (0, 1, 6, 3)
    rcases hc with hc | hc
    · obtain ⟨_, _, m3, _⟩ := key_of_not_clause hc
      have h3 := key_base m3; simp at h3; linarith only [h3, k06, k63]
    · obtain ⟨_, _, m3, _⟩ := key_of_not_clause hc
      have h3 := key_base m3; simp at h3; linarith only [h3, k16]
  · -- (0, 4, 6, 3)
    rcases hc with hc | hc
    · obtain ⟨_, _, m3, _⟩ := key_of_not_clause hc
      have h3 := key_base m3; simp at h3; linarith only [h3, k06, k63]
    · obtain ⟨_, _, m3, _⟩ := key_of_not_clause hc
      have h3 := key_base m3; simp at h3; linarith only [h3, k46]
  · -- (1, 4, 6, 3)
    rcases hc with hc | hc
    · obtain ⟨_, _, m3, _⟩ := key_of_not_clause hc
      have h3 := key_base m3; simp at h3; linarith only [h3, k16, k63]
    · obtain ⟨_, _, m3, _⟩ := key_of_not_clause hc
      have h3 := key_base m3; simp at h3; linarith only [h3, k46]

/-- **T2 case C (`z0 = 0`)**: view `(x 6 - x 4, x 6 - x 3, x 6 - x 5)` on rim `03415`.
    Uses `⟪x 0 - x 3, x 6 - x 3⟫ = (1 - h) ⟪U, U⟫ - (1 + a - h) ⟪U, C⟫ > 0`. -/
theorem t2_C (N : NF29 x) (hs : N.s = 1) (h1 : N.h0 ≤ 1) (hg : 0 < g5 N)
    (hL : -N.a0 ≤ N.h0) (hOB : OB6 x)
    (hUB : ⟪x 3 - x 6, x 4 - x 6⟫ = 0)
    (hz0 : ⟪x 0 - x 6, x 6 - x 4⟫ = 0)
    (hstrict : N.h0 < 1 ∨ ⟪x 3 - x 6, x 5 - x 6⟫ < 0) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  have hD := stageG_D2pos N
  set F := s0x_fac29 N.facets with hF
  have r6 : x 6 - x 4 = (-N.t) • (x 1 - x 5) := by
    rw [N.x6, N.x1, N.x4, N.x5, hs]; simp only [nfP]; module
  have z1 : ⟪F.N 1, x 6 - x 4⟫ = 0 := by
    rw [r6, real_inner_smul_right, edge_zero F 1 (by decide) (by decide), mul_zero]
  have z5 : ⟪F.N 5, x 6 - x 4⟫ = 0 := edge_zero F 5 (by decide) (by decide)
  have z7 : ⟪F.N 7, x 6 - x 4⟫ = 0 := edge_zero F 7 (by decide) (by decide)
  have n2 : ⟪F.N 2, x 6 - x 4⟫ < 0 := by
    rw [r6, real_inner_smul_right, hF, facing_eq, slk15_2]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos N.ht) (mul_pos hD hg)
  have n0 : ⟪F.N 0, x 6 - x 4⟫ < 0 := by
    rw [r6, real_inner_smul_right]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos N.ht) (edge_pos F 0 (by decide) (by decide))
  have n4 : ⟪F.N 4, x 6 - x 4⟫ < 0 := edge_neg F 4 (by decide) (by decide)
  have n6 : ⟪F.N 6, x 6 - x 4⟫ < 0 := edge_neg F 6 (by decide) (by decide)
  have p3 : 0 < ⟪F.N 3, x 6 - x 4⟫ := by
    rw [r6, real_inner_smul_right]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos N.ht) (edge_neg F 3 (by decide) (by decide))
  have p8 : 0 < ⟪F.N 8, x 6 - x 4⟫ := edge_pos F 8 (by decide) (by decide)
  have n1d : ⟪F.N 1, x 6 - x 3⟫ ≤ 0 := by
    rw [hF, facing_eq, slk_015, slk_015]
    refine mul_nonpos_of_nonneg_of_nonpos hD.le ?_
    simp [hs]; linarith only [hL]
  have n1e : ⟪F.N 1, x 6 - x 5⟫ < 0 := edge_neg F 1 (by decide) (by decide)
  have p5d : 0 < ⟪F.N 5, x 6 - x 3⟫ := edge_pos F 5 (by decide) (by decide)
  have z7d : ⟪F.N 7, x 6 - x 3⟫ = 0 := edge_zero F 7 (by decide) (by decide)
  have p7e : 0 < ⟪F.N 7, x 6 - x 5⟫ := edge_pos F 7 (by decide) (by decide)
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
    (c := (![0, 3, 4, 1, 5] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![0, 3, 4, 1, 5] : Fin 5 → Fin 7) := by decide
        exact h) (U := {3, 5, 7, 8}) (Dn := {0, 1, 2, 4, 6})
    (by unfold S0xCycUD; decide) (x 6 - x 4) (x 6 - x 3) (x 6 - x 5)
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl p3
        | exact Or.inr ⟨z5, Or.inl p5d⟩
        | exact Or.inr ⟨z7, Or.inr ⟨z7d, p7e⟩⟩
        | exact Or.inl p8)
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl (neg_pos.2 n0)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact z1,
            by rcases lt_or_eq_of_le n1d with hlt | heq
               · exact Or.inl (neg_pos.2 hlt)
               · exact Or.inr ⟨by rw [neg_eq_zero]; exact heq, neg_pos.2 n1e⟩⟩
        | exact Or.inl (neg_pos.2 n2)
        | exact Or.inl (neg_pos.2 n4)
        | exact Or.inl (neg_pos.2 n6))
  have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hUU : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have eB : ∀ y : ℝ³, ⟪y, x 6 - x 4⟫ = -⟪y, x 4 - x 6⟫ := fun y => by rw [← inner_neg_right, neg_sub]
  have k30_eq : ⟪x 3, x 6 - x 4⟫ = ⟪x 0, x 6 - x 4⟫ := by
    rw [inner_sub_left] at hUB hz0
    have k36 : ⟪x 3, x 6 - x 4⟫ = ⟪x 6, x 6 - x 4⟫ := by rw [eB, eB]; linarith
    linarith
  have k43 : ⟪x 4, x 6 - x 4⟫ < ⟪x 3, x 6 - x 4⟫ := by
    rw [inner_sub_left] at hBB hUB; rw [eB, eB]; linarith
  have k15 : ⟪x 1, x 6 - x 4⟫ < ⟪x 5, x 6 - x 4⟫ := by
    have hp : 0 < ⟪x 1 - x 5, x 1 - x 5⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
    have h : ⟪x 5 - x 1, x 6 - x 4⟫ = N.t * ⟪x 1 - x 5, x 1 - x 5⟫ := by
      rw [r6, real_inner_smul_right, show x 5 - x 1 = -(x 1 - x 5) by abel, inner_neg_left]; ring
    rw [inner_sub_left] at h; linarith [mul_pos N.ht hp]
  have k30_d : ⟪x 3, x 6 - x 3⟫ < ⟪x 0, x 6 - x 3⟫ := by
    have r03 : N.t • (x 0 - x 3) = (N.t * (N.h0 - 1)) • (x 3 - x 6) +
        (N.t * (1 + -N.a0 - N.h0)) • (x 5 - x 6) +
        (1 + -N.a0 - N.h0 + N.t * N.a0 - N.b0) • (x 4 - x 6) := by
      rw [N.x0, N.x3, N.x4, N.x5, N.x6, hs]; simp only [nfP]; module
    have h := congrArg (fun y => ⟪y, x 6 - x 3⟫) r03
    have hBU : ⟪x 4 - x 6, x 6 - x 3⟫ = 0 := by
      rw [show x 6 - x 3 = -(x 3 - x 6) by abel, inner_neg_right, real_inner_comm, hUB, neg_zero]
    have hUU' : ⟪x 3 - x 6, x 6 - x 3⟫ = -⟪x 3 - x 6, x 3 - x 6⟫ := by
      rw [show x 6 - x 3 = -(x 3 - x 6) by abel, inner_neg_right]
    have hCU' : ⟪x 5 - x 6, x 6 - x 3⟫ = -⟪x 3 - x 6, x 5 - x 6⟫ := by
      rw [show x 6 - x 3 = -(x 3 - x 6) by abel, inner_neg_right, real_inner_comm]
    simp only [inner_add_left, real_inner_smul_left, hBU, hUU', hCU', mul_zero, add_zero] at h
    have h1ah : 0 < 1 + -N.a0 - N.h0 := by linarith only [h1, N.ha0]
    have hpos : 0 < (1 - N.h0) * ⟪x 3 - x 6, x 3 - x 6⟫ -
        (1 + -N.a0 - N.h0) * ⟪x 3 - x 6, x 5 - x 6⟫ := by
      rcases hstrict with hhlt | hUC
      · linarith only [mul_pos (sub_pos.2 hhlt) hUU,
          mul_nonpos_of_nonneg_of_nonpos h1ah.le hOB.2.1]
      · linarith only [mul_nonneg (sub_nonneg.2 h1) hUU.le,
          mul_neg_of_pos_of_neg h1ah hUC]
    have ht_pos : 0 < N.t * ⟪x 0 - x 3, x 6 - x 3⟫ := by
      have e : N.t * ⟪x 0 - x 3, x 6 - x 3⟫ =
          N.t * ((1 - N.h0) * ⟪x 3 - x 6, x 3 - x 6⟫ -
            (1 + -N.a0 - N.h0) * ⟪x 3 - x 6, x 5 - x 6⟫) := by linarith only [h]
      rw [e]; exact mul_pos N.ht hpos
    have hlt := pos_of_mul_pos_right ht_pos N.ht.le
    rw [inner_sub_left] at hlt; linarith only [hlt]
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  clear z1 z5 z7 n2 n0 n4 n6 p3 p8 n1d n1e p5d z7d p7e F hn hF hD r6 hBB hUU
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · -- (0, 3, 4, 1)
    rcases hc with hc | hc
    · obtain ⟨_, m2, _, _⟩ := key_of_not_clause hc
      have h2 := key_base m2; simp at h2; linarith only [h2, k43]
    · obtain ⟨m1, _, _, _⟩ := key_of_not_clause hc
      have h1 := key_base m1; simp at h1
      have t1 := key_tilt m1 (by simp; linarith only [h1, k30_eq]); simp at t1
      linarith only [t1, k30_d]
  · -- (0, 3, 4, 5)
    rcases hc with hc | hc
    · obtain ⟨_, m2, _, _⟩ := key_of_not_clause hc
      have h2 := key_base m2; simp at h2; linarith only [h2, k43]
    · obtain ⟨m1, _, _, _⟩ := key_of_not_clause hc
      have h1 := key_base m1; simp at h1
      have t1 := key_tilt m1 (by simp; linarith only [h1, k30_eq]); simp at t1
      linarith only [t1, k30_d]
  · -- (0, 3, 1, 5)
    rcases hc with hc | hc
    · obtain ⟨_, _, _, m4⟩ := key_of_not_clause hc
      have h4 := key_base m4; simp at h4; linarith only [h4, k15]
    · obtain ⟨m1, _, _, _⟩ := key_of_not_clause hc
      have h1 := key_base m1; simp at h1
      have t1 := key_tilt m1 (by simp; linarith only [h1, k30_eq]); simp at t1
      linarith only [t1, k30_d]
  · -- (0, 4, 1, 5)
    rcases hc with hc | hc
    · obtain ⟨_, _, _, m4⟩ := key_of_not_clause hc
      have h4 := key_base m4; simp at h4; linarith only [h4, k15]
    · obtain ⟨m1, _, _, _⟩ := key_of_not_clause hc
      have h1 := key_base m1; simp at h1; linarith only [h1, k43, k30_eq]
  · -- (3, 4, 1, 5)
    rcases hc with hc | hc
    · obtain ⟨_, _, _, m4⟩ := key_of_not_clause hc
      have h4 := key_base m4; simp at h4; linarith only [h4, k15]
    · obtain ⟨m1, _, _, _⟩ := key_of_not_clause hc
      have h1 := key_base m1; simp at h1; linarith only [h1, k43]

end geom

section wall
variable {x : Fin 7 → ℝ³}

/-- **Wall S1b**: `s = 1` and `0 < q` only with `h = 1` and `x3 - x6` orthogonal to the plane of 1456. -/
def WallS1bN (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  N.s = 1 → -N.a2 * (1 - N.h0) < -N.a0 * (1 - N.h2) → N.h0 = 1 ∧ ⟪x 3 - x 6, x 5 - x 6⟫ = 0

theorem wallS1b_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (hW : TieS1.WallS1N x N) : WallS1bN x N := by
  intro hs hq
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hq' : 0 < g5 N := by unfold g5; linarith
  obtain ⟨hL, hUB⟩ := hW hs hq
  have no : ¬ LexAny29 (s0x_fac29 N.facets) := fun h => hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj h)
  have z0 : ⟪x 0 - x 6, x 6 - x 4⟫ = 0 := by
    rcases lt_trichotomy 0 ⟪x 0 - x 6, x 6 - x 4⟫ with h | h | h
    · exact (no (t2_A N hs hq' hUB h)).elim
    · exact h.symm
    · exact (no (t2_B N hD.hb0 hs h1 hq' hUB h)).elim
  have hs' := fun h => no (t2_C N hs h1 hq' hL hD.hOB hUB z0 h)
  exact ⟨le_antisymm h1 (not_lt.1 fun h => hs' (Or.inl h)), le_antisymm hD.hOB.2.1 (not_lt.1 fun h => hs' (Or.inr h))⟩

end wall

/-- The open statement `ChamberJ.StageGOpen29Q31` with one more hypothesis, the wall `WallS1bN`. -/
def StageGOpen29Q32 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → WallS1bN x N → False

theorem stageGOpen29Q31_of_Q32 (hQ : StageGOpen29Q32) : ChamberJ.StageGOpen29Q31 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ
    (wallS1b_of N hI hD hWS)

end Minimality.H29.TieS1b
