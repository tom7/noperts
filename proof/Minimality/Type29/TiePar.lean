module

public import Minimality.Type29.ChamberMH

/-!
# Type 29: the tie with parallel facets 012 and 346

`s < 1`, `H = M` and `f07 = Y2`.  With `U = x3 - x6`, `B = x4 - x6`, `C = x5 - x6`, `K = ⟪x1 - x4, B⟫`:
* `hX`: `t (a - h) = (1 - s) b`;  `hV`: `b (k - c) = e (a - h)`;  `hgz`: `t (k - c) = (1 - s) e`.
* `x2 - x0 = (k - h) U + m B`, `m = (b + e)/t - (k - h) > 0` (`m_pos`).

`⟪U, B⟫ < 0`: the rim 12364 at `x6 - x4` (`par_lex`).  `⟪U, B⟫ = 0` (`par_closed`): the rims 0143 and 12364 at `x2 - x0` (`r2_step1`, `r1_step1`) leave
`z1 = z4` and `K ≤ 0`; with OB6 this forces `⟪U, C⟫ = 0` and `K = 0`, so `U` is normal to the facet 1456, and the view `U` works (`lu_be_pos`, `lu_be_zero`).
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts

namespace Minimality.H29.TiePar
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.SVC Minimality.SVCC Minimality.LexCell

section geom
variable {x : Fin 7 → ℝ³}

/-- **The facets 012 and 346 are parallel** (`hX`, `hV`, `hgz`): the rim 12364 at the view `x6 - x4`, tilted by `x1 - x3`.  There `z1 < z2`, `z4 < z6 < z3`, off `⟪U, B⟫ = 0`. -/
theorem par_lex (N : NF29 x) (hb0 : 0 < N.b0) (hst : 1 < N.s + N.t) (hs : N.s < 1) (hkh : N.h0 < N.h2)
    (hX : N.t * (-N.a0 - N.h0) = (1 - N.s) * N.b0) (hV : N.b0 * (N.h2 - -N.a2) = -N.b2 * (-N.a0 - N.h0)) (hgz : N.t * (N.h2 - -N.a2) = (1 - N.s) * -N.b2)
    (hbt : 0 < N.t * -N.a0 - (N.s - 1) * (1 - N.b0 - N.h0)) (hbe : 0 ≤ N.s * N.h2 - (1 - N.t) * -N.a2 - N.s * -N.b2)
    (hUB : ⟪x 3 - x 6, x 4 - x 6⟫ < 0) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  have hD := stageG_D2pos N
  set F := s0x_fac29 N.facets with hF
  have z0 : ⟪F.N 0, x 6 - x 4⟫ = 0 := by
    rw [hF, facing_eq, slk_012, slk_012]; simp
    right
    linear_combination (-N.h0) * hgz - N.h2 * hX
  have z5 : ⟪F.N 5, x 6 - x 4⟫ = 0 := edge_zero F 5 (by decide) (by decide)
  have z7 : ⟪F.N 7, x 6 - x 4⟫ = 0 := edge_zero F 7 (by decide) (by decide)
  have p1 : 0 < ⟪F.N 1, x 6 - x 4⟫ := by
    rw [hF, facing_eq, slk_015, slk_015]; refine mul_pos hD ?_
    simp; linarith [mul_pos N.hh0 (sub_pos.2 hs)]
  have p2 : 0 < ⟪F.N 2, x 6 - x 4⟫ := by
    rw [hF, facing_eq, slk_023, slk_023]; refine mul_pos hD ?_
    have j : 0 < N.b0 * (N.t * (N.h2 - N.h0)) := mul_pos hb0 (mul_pos N.ht (sub_pos.2 hkh))
    refine pos_of_mul_pos_right (lt_of_lt_of_eq j ?_) hb0.le
    simp
    left
    refine mul_left_cancel₀ hb0.ne' ?_
    linear_combination (N.b0 * (1 - N.h2) + -N.b2 * (1 - N.h0)) * hX + N.t * (1 - N.h0) * hV
  have p3 : 0 < ⟪F.N 3, x 6 - x 4⟫ := by
    rw [hF, facing_eq, slk_035, slk_035]; refine mul_pos hD ?_
    simp; linarith
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
    (c := (![1, 2, 3, 6, 4] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![1, 2, 3, 6, 4] : Fin 5 → Fin 7) := by decide
        exact h) (U := {0, 1, 2, 3, 5, 8}) (Dn := {4, 6, 7})
    (by unfold S0xCycUD; decide) (x 6 - x 4) (x 1 - x 3) 0
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl p1
        | exact Or.inl p2
        | exact Or.inl p3
        | exact Or.inl (edge_pos F _ (by decide) (by decide))
        | exact Or.inr ⟨z0, Or.inl (edge_pos F _ (by decide) (by decide))⟩
        | exact Or.inr ⟨z5, Or.inl (edge_pos F _ (by decide) (by decide))⟩)
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl (neg_pos.2 (edge_neg F _ (by decide) (by decide)))
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact z7, Or.inl (neg_pos.2 (edge_neg F _ (by decide) (by decide)))⟩)
  have hp : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hsg : 0 < N.s + N.t - 1 := by linarith
  have e : ∀ y : ℝ³, ⟪y, x 6 - x 4⟫ = -⟪y, x 4 - x 6⟫ := fun y => by rw [← inner_neg_right, neg_sub]
  have k46 : ⟪x 4, x 6 - x 4⟫ < ⟪x 6, x 6 - x 4⟫ := by
    rw [inner_sub_left] at hp; rw [e, e]; linarith
  have k63 : ⟪x 6, x 6 - x 4⟫ < ⟪x 3, x 6 - x 4⟫ := by
    rw [inner_sub_left] at hUB; rw [e, e]; linarith
  have r2 : (N.s + N.t - 1) • (x 2 - x 1) = ((N.s + N.t - 1) * N.h2) • (x 3 - x 6) +
      (-(N.s * N.h2 - (1 - N.t) * -N.a2 - N.s * -N.b2)) • (x 4 - x 6) + (-(N.t * (N.h2 - -N.a2) - (1 - N.s) * -N.b2)) • (x 5 - x 6) := by
    rw [N.x1, N.x2, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have k12 : ⟪x 1, x 6 - x 4⟫ < ⟪x 2, x 6 - x 4⟫ := by
    have h := congrArg (fun y => ⟪y, x 4 - x 6⟫) r2
    rw [show N.t * (N.h2 - -N.a2) - (1 - N.s) * -N.b2 = 0 by linarith] at h
    simp only [inner_add_left, real_inner_smul_left, neg_zero, zero_mul, add_zero] at h
    have g1 := mul_pos (mul_pos hsg (N.hh0.trans hkh)) (neg_pos.2 hUB)
    have g2 := mul_nonneg hbe hp.le
    have g3 : (N.s + N.t - 1) * ⟪x 2 - x 1, x 4 - x 6⟫ < 0 := by linarith
    have g4 := neg_of_mul_neg_right g3 hsg.le
    rw [inner_sub_left] at g4
    rw [e, e]; linarith
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have m1 : ⟪x _, x 6 - x 4⟫ ≤ ⟪x _, x 6 - x 4⟫ := key_base m1
      have m2 : ⟪x _, x 6 - x 4⟫ ≤ ⟪x _, x 6 - x 4⟫ := key_base m2
      have m3 : ⟪x _, x 6 - x 4⟫ ≤ ⟪x _, x 6 - x 4⟫ := key_base m3
      have m4 : ⟪x _, x 6 - x 4⟫ ≤ ⟪x _, x 6 - x 4⟫ := key_base m4
      simp at m1 m2 m3 m4
      linarith only [k12, m1, k63, m4, k46, m2]

/-- **T1 Step 2 (`K = 0`, `be > 0`)**: `U` is normal to facet `1456` (`⟪U, B⟫ = ⟪U, C⟫ = 0`),
    `⟪B, C⟫ < 0`.  The 3-level lex view `(U, -B, -C)` on the 6-vertex rim `021465` is unimodal. -/
theorem lu_be_pos (N : NF29 x) (hb0 : 0 < N.b0) (hst : 1 < N.s + N.t) (hs : N.s < 1)
    (hX : N.t * (-N.a0 - N.h0) = (1 - N.s) * N.b0)
    (hV : N.b0 * (N.h2 - -N.a2) = -N.b2 * (-N.a0 - N.h0))
    (hgz : N.t * (N.h2 - -N.a2) = (1 - N.s) * -N.b2)
    (hbe : 0 < N.s * N.h2 - (1 - N.t) * -N.a2 - N.s * -N.b2)
    (hUB : ⟪x 3 - x 6, x 4 - x 6⟫ = 0)
    (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0)
    (hBC : ⟪x 4 - x 6, x 5 - x 6⟫ < 0) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  have hD := stageG_D2pos N
  set F := s0x_fac29 N.facets with hF
  have hsg : 0 < N.s + N.t - 1 := by linarith
  have hte : 0 < N.t * N.h2 - -N.b2 := by
    have e : (N.s + N.t - 1) * (N.t * N.h2 - -N.b2) = N.t * (N.s * N.h2 - (1 - N.t) * -N.a2 - N.s * -N.b2) := by
      linear_combination -(1 - N.t) * hgz
    have j : 0 < (N.s + N.t - 1) * (N.t * N.h2 - -N.b2) := by rw [e]; exact mul_pos N.ht hbe
    exact pos_of_mul_pos_right j hsg.le
  -- Facet signs at (U, -B, -C) = (x3 - x6, x6 - x4, x6 - x5)
  have z0U : ⟪F.N 0, x 3 - x 6⟫ = 0 := by
    rw [hF, facing_eq, slk_012, slk_012]; simp
    right
    linear_combination N.h2 * hX + N.h0 * hgz + hV
  have z0B : ⟪F.N 0, x 6 - x 4⟫ = 0 := by
    rw [hF, facing_eq, slk_012, slk_012]; simp
    right
    linear_combination (-N.h2) * hX - N.h0 * hgz
  have n0C : ⟪F.N 0, x 6 - x 5⟫ < 0 := by
    rw [hF, facing_eq, slk_012, slk_012]
    have hH : 0 < N.b0 * N.h2 + N.h0 * -N.b2 := by linarith [N.hF4]
    have hZt : N.t * (N.h2 * -N.a0 - N.h0 * -N.a2) = (1 - N.s) * (N.b0 * N.h2 + N.h0 * -N.b2) := by
      linear_combination N.h2 * hX + N.h0 * hgz
    have hval : 0 < (N.b0 * N.h2 + N.h0 * -N.b2) * N.s + (N.h2 * -N.a0 - N.h0 * -N.a2) * (N.t - 1) := by
      have e : N.t * ((N.b0 * N.h2 + N.h0 * -N.b2) * N.s + (N.h2 * -N.a0 - N.h0 * -N.a2) * (N.t - 1)) =
          (N.b0 * N.h2 + N.h0 * -N.b2) * (N.s + N.t - 1) := by
        linear_combination (N.t - 1) * hZt
      have j : 0 < N.t * ((N.b0 * N.h2 + N.h0 * -N.b2) * N.s + (N.h2 * -N.a0 - N.h0 * -N.a2) * (N.t - 1)) := by
        rw [e]; exact mul_pos hH hsg
      exact pos_of_mul_pos_right j N.ht.le
    refine mul_neg_of_pos_of_neg hD ?_
    simp; linarith
  have n1U : ⟪F.N 1, x 3 - x 6⟫ < 0 := by
    rw [hF, facing_eq, slk_015, slk_015]
    refine mul_neg_of_pos_of_neg hD ?_
    simp
    have h1 : 0 < N.t * (-N.a0 - N.h0 * N.s) := by
      have e : N.t * (-N.a0 - N.h0 * N.s) = (1 - N.s) * (N.b0 + N.t * N.h0) := by linear_combination hX
      rw [e]; exact mul_pos (sub_pos.2 hs) (add_pos hb0 (mul_pos N.ht N.hh0))
    have := pos_of_mul_pos_right h1 N.ht.le
    linarith
  have p2U : 0 < ⟪F.N 2, x 3 - x 6⟫ := edge_pos F 2 (by decide) (by decide)
  have p3U : 0 < ⟪F.N 3, x 3 - x 6⟫ := edge_pos F 3 (by decide) (by decide)
  have p4U : 0 < ⟪F.N 4, x 3 - x 6⟫ := by
    rw [hF, facing_eq, slk_124, slk_124]; refine mul_pos hD ?_
    simp; linarith
  have n5U : ⟪F.N 5, x 3 - x 6⟫ < 0 := edge_neg F 5 (by decide) (by decide)
  have p6U : 0 < ⟪F.N 6, x 3 - x 6⟫ := edge_pos F 6 (by decide) (by decide)
  have z7U : ⟪F.N 7, x 3 - x 6⟫ = 0 := edge_zero F 7 (by decide) (by decide)
  have z7B : ⟪F.N 7, x 6 - x 4⟫ = 0 := edge_zero F 7 (by decide) (by decide)
  have p7C : 0 < ⟪F.N 7, x 6 - x 5⟫ := edge_pos F 7 (by decide) (by decide)
  have z8U : ⟪F.N 8, x 3 - x 6⟫ = 0 := edge_zero F 8 (by decide) (by decide)
  have p8B : 0 < ⟪F.N 8, x 6 - x 4⟫ := edge_pos F 8 (by decide) (by decide)
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr6, hc⟩ := exists_sep F hn (k := 6) (by norm_num)
    (c := (![0, 2, 1, 4, 6, 5] : ZMod 6 → Fin 7))
    (by have h : Function.Injective (![0, 2, 1, 4, 6, 5] : Fin 6 → Fin 7) := by decide
        exact h) (U := {2, 3, 4, 6, 7, 8}) (Dn := {0, 1, 5})
    (by unfold S0xCycUD; decide) (x 3 - x 6) (x 6 - x 4) (x 6 - x 5)
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl p2U
        | exact Or.inl p3U
        | exact Or.inl p4U
        | exact Or.inl p6U
        | exact Or.inr ⟨z7U, Or.inr ⟨z7B, p7C⟩⟩
        | exact Or.inr ⟨z8U, Or.inl p8B⟩)
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact z0U, Or.inr ⟨by rw [neg_eq_zero]; exact z0B, neg_pos.2 n0C⟩⟩
        | exact Or.inl (neg_pos.2 n1U)
        | exact Or.inl (neg_pos.2 n5U))
  -- Depth relations along (U, -B, -C):
  have hUU : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have r1 : (N.s + N.t - 1) • (x 1 - x 6) = N.s • (x 4 - x 6) + N.t • (x 5 - x 6) := by
    rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have r0 : (N.s + N.t - 1) • (x 0 - x 6) = ((N.s + N.t - 1) * N.h0) • (x 3 - x 6) +
      (N.s * (1 - N.h0) + (1 - N.t) * -N.a0 - N.s * N.b0) • (x 4 - x 6) +
      (N.t * (1 - N.h0) + N.t * -N.a0 - (1 - N.s) * N.b0) • (x 5 - x 6) := by
    rw [N.x0, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have r2 : (N.s + N.t - 1) • (x 2 - x 6) = ((N.s + N.t - 1) * N.h2) • (x 3 - x 6) +
      (N.s * (1 - N.h2) + (1 - N.t) * -N.a2 + N.s * -N.b2) • (x 4 - x 6) +
      (N.t * (1 - N.h2) + N.t * -N.a2 + (1 - N.s) * -N.b2) • (x 5 - x 6) := by
    rw [N.x2, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have hBU : ⟪x 4 - x 6, x 3 - x 6⟫ = 0 := by rw [real_inner_comm]; exact hUB
  have hCU : ⟪x 5 - x 6, x 3 - x 6⟫ = 0 := by rw [real_inner_comm]; exact hUC
  have u1 : ⟪x 1, x 3 - x 6⟫ = ⟪x 6, x 3 - x 6⟫ := by
    have h := congrArg (fun y => ⟪y, x 3 - x 6⟫) r1
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, hBU, hCU] at h
    have h' : ⟪x 1 - x 6, x 3 - x 6⟫ = 0 := (mul_eq_zero.1 (by linarith)).resolve_left hsg.ne'
    rw [inner_sub_left] at h'; linarith
  have u4 : ⟪x 4, x 3 - x 6⟫ = ⟪x 6, x 3 - x 6⟫ := by rw [inner_sub_left] at hBU; linarith
  have u5 : ⟪x 5, x 3 - x 6⟫ = ⟪x 6, x 3 - x 6⟫ := by rw [inner_sub_left] at hCU; linarith
  have u0 : ⟪x 6, x 3 - x 6⟫ < ⟪x 0, x 3 - x 6⟫ := by
    have h := congrArg (fun y => ⟪y, x 3 - x 6⟫) r0
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hBU, hCU] at h
    have h' : ⟪x 0 - x 6, x 3 - x 6⟫ = N.h0 * ⟪x 3 - x 6, x 3 - x 6⟫ :=
      mul_left_cancel₀ hsg.ne' (by linarith)
    rw [inner_sub_left] at h'; linarith [mul_pos N.hh0 hUU]
  have u2 : ⟪x 6, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ := by
    have h := congrArg (fun y => ⟪y, x 3 - x 6⟫) r2
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hBU, hCU] at h
    have h' : ⟪x 2 - x 6, x 3 - x 6⟫ = N.h2 * ⟪x 3 - x 6, x 3 - x 6⟫ :=
      mul_left_cancel₀ hsg.ne' (by linarith)
    rw [inner_sub_left] at h'; linarith [mul_pos N.hh2 hUU]
  have eB : ∀ y : ℝ³, ⟪y, x 6 - x 4⟫ = -⟪y, x 4 - x 6⟫ := fun y => by rw [← inner_neg_right, neg_sub]
  have b46 : ⟪x 4, x 6 - x 4⟫ < ⟪x 6, x 6 - x 4⟫ := by
    rw [inner_sub_left] at hBB; rw [eB, eB]; linarith
  have b65 : ⟪x 6, x 6 - x 4⟫ < ⟪x 5, x 6 - x 4⟫ := by
    rw [real_inner_comm] at hBC; rw [inner_sub_left] at hBC; rw [eB, eB]; linarith
  -- At level 1, idx 0,1 (vertices 0,2) are strictly > idx 2,3,4,5 (vertices 1,4,6,5) which are all equal.
  -- At level 2, idx 3 (4) < idx 4 (6) < idx 5 (5).
  let zU : ZMod 6 → ℝ := fun t => ⟪x ((![0, 2, 1, 4, 6, 5] : ZMod 6 → Fin 7) t), x 3 - x 6⟫
  let zB : ZMod 6 → ℝ := fun t => ⟪x ((![0, 2, 1, 4, 6, 5] : ZMod 6 → Fin 7) t), x 6 - x 4⟫
  have zU_hi : ∀ t : ℕ, t < 2 → ⟪x 6, x 3 - x 6⟫ < zU t := by
    intro t ht; interval_cases t <;> simpa [zU]
  have zU_lo : ∀ t : ℕ, 2 ≤ t → t < 6 → zU t = ⟪x 6, x 3 - x 6⟫ := by
    intro t h2 h6; interval_cases t <;> simp [zU, u1, u4, u5]
  have zB_inc : ∀ a b : ℕ, 3 ≤ a → a < b → b < 6 → zB a < zB b := by
    intro a b ha hab hb
    have ha6 : a < 6 := by omega
    interval_cases a <;> interval_cases b <;> simp [zB] <;> linarith only [b46, b65]
  rcases hc with hc | hc
  · -- m1: j ≤ i, m2: j ≤ l, m3: r ≤ i, m4: r ≤ l
    obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
    have h2 : zU j ≤ zU l := key_base m2
    have hl2 : 2 ≤ l := by omega
    have hj2 : 2 ≤ j := by
      by_contra h; push Not at h
      linarith only [zU_hi j h, zU_lo l hl2 (by omega), h2, h, hl2, hlr, hr6]
    have hl3 : 3 ≤ l := by omega
    have t4 : zB r ≤ zB l := key_tilt m4 (by linarith only [zU_lo r (by omega) hr6, zU_lo l hl2 (by omega), hlr, hr6, hl3, hl2])
    linarith [zB_inc l r hl3 hlr hr6]
  · -- m1: i ≤ j, m2: i ≤ r, m3: l ≤ j, m4: l ≤ r
    obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
    have h2 : zU i ≤ zU r := key_base m2
    have hr3 : 3 ≤ r := by omega
    have hi2 : 2 ≤ i := by
      by_contra h; push Not at h
      linarith only [zU_hi i h, zU_lo r (by omega) hr6, h2, h, hr6, hr3]
    have h3j : 3 ≤ j := by omega
    have t3 : zB l ≤ zB j := key_tilt m3 (by linarith only [zU_lo l (by omega) (by omega), zU_lo j (by omega) (by omega), hij, hjl, hi2, hlr, hr6, hr3, h3j])
    linarith only [zB_inc j l h3j hjl (by omega), t3, h3j, hjl, hlr, hr6, hr3]

/-- **T1 Step 2 (`K = 0`, `be = 0`)**: `U` is normal to facet `1456` (`⟪U, B⟫ = ⟪U, C⟫ = 0`),
    `⟪B, C⟫ < 0`, `be = 0` (so `t * k = e`, `F4(U) = 0`).
    The 3-level lex view `(U, -B, -C)` on the 5-vertex rim `02465` is unimodal. -/
theorem lu_be_zero (N : NF29 x) (hb0 : 0 < N.b0) (hst : 1 < N.s + N.t) (hs : N.s < 1)
    (hX : N.t * (-N.a0 - N.h0) = (1 - N.s) * N.b0)
    (hV : N.b0 * (N.h2 - -N.a2) = -N.b2 * (-N.a0 - N.h0))
    (hgz : N.t * (N.h2 - -N.a2) = (1 - N.s) * -N.b2)
    (hbe : N.s * N.h2 - (1 - N.t) * -N.a2 - N.s * -N.b2 = 0)
    (hUB : ⟪x 3 - x 6, x 4 - x 6⟫ = 0)
    (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0)
    (hBC : ⟪x 4 - x 6, x 5 - x 6⟫ < 0) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  have hD := stageG_D2pos N
  set F := s0x_fac29 N.facets with hF
  have hsg : 0 < N.s + N.t - 1 := by linarith
  have hte : N.t * N.h2 - -N.b2 = 0 := by
    have e : (N.s + N.t - 1) * (N.t * N.h2 - -N.b2) = N.t * (N.s * N.h2 - (1 - N.t) * -N.a2 - N.s * -N.b2) := by
      linear_combination -(1 - N.t) * hgz
    rw [hbe, mul_zero] at e
    exact (mul_eq_zero.1 e).resolve_left hsg.ne'
  have z0U : ⟪F.N 0, x 3 - x 6⟫ = 0 := by
    rw [hF, facing_eq, slk_012, slk_012]; simp
    right; linear_combination N.h2 * hX + N.h0 * hgz + hV
  have z0B : ⟪F.N 0, x 6 - x 4⟫ = 0 := by
    rw [hF, facing_eq, slk_012, slk_012]; simp
    right; linear_combination (-N.h2) * hX - N.h0 * hgz
  have n0C : ⟪F.N 0, x 6 - x 5⟫ < 0 := by
    rw [hF, facing_eq, slk_012, slk_012]
    have hH : 0 < N.b0 * N.h2 + N.h0 * -N.b2 := by linarith [N.hF4]
    have hZt : N.t * (N.h2 * -N.a0 - N.h0 * -N.a2) = (1 - N.s) * (N.b0 * N.h2 + N.h0 * -N.b2) := by
      linear_combination N.h2 * hX + N.h0 * hgz
    have hval : 0 < (N.b0 * N.h2 + N.h0 * -N.b2) * N.s + (N.h2 * -N.a0 - N.h0 * -N.a2) * (N.t - 1) := by
      have e : N.t * ((N.b0 * N.h2 + N.h0 * -N.b2) * N.s + (N.h2 * -N.a0 - N.h0 * -N.a2) * (N.t - 1)) =
          (N.b0 * N.h2 + N.h0 * -N.b2) * (N.s + N.t - 1) := by
        linear_combination (N.t - 1) * hZt
      have j : 0 < N.t * ((N.b0 * N.h2 + N.h0 * -N.b2) * N.s + (N.h2 * -N.a0 - N.h0 * -N.a2) * (N.t - 1)) := by
        rw [e]; exact mul_pos hH hsg
      exact pos_of_mul_pos_right j N.ht.le
    refine mul_neg_of_pos_of_neg hD ?_
    simp; linarith
  have n1U : ⟪F.N 1, x 3 - x 6⟫ < 0 := by
    rw [hF, facing_eq, slk_015, slk_015]
    refine mul_neg_of_pos_of_neg hD ?_
    simp
    have h1 : 0 < N.t * (-N.a0 - N.h0 * N.s) := by
      have e : N.t * (-N.a0 - N.h0 * N.s) = (1 - N.s) * (N.b0 + N.t * N.h0) := by linear_combination hX
      rw [e]; exact mul_pos (sub_pos.2 hs) (add_pos hb0 (mul_pos N.ht N.hh0))
    have := pos_of_mul_pos_right h1 N.ht.le
    linarith
  have p2U : 0 < ⟪F.N 2, x 3 - x 6⟫ := edge_pos F 2 (by decide) (by decide)
  have p3U : 0 < ⟪F.N 3, x 3 - x 6⟫ := edge_pos F 3 (by decide) (by decide)
  have z4U : ⟪F.N 4, x 3 - x 6⟫ = 0 := by
    rw [hF, facing_eq, slk_124, slk_124]; simp
    right; linarith
  have n4B : ⟪F.N 4, x 6 - x 4⟫ < 0 := edge_neg F 4 (by decide) (by decide)
  have n5U : ⟪F.N 5, x 3 - x 6⟫ < 0 := edge_neg F 5 (by decide) (by decide)
  have p6U : 0 < ⟪F.N 6, x 3 - x 6⟫ := edge_pos F 6 (by decide) (by decide)
  have z7U : ⟪F.N 7, x 3 - x 6⟫ = 0 := edge_zero F 7 (by decide) (by decide)
  have z7B : ⟪F.N 7, x 6 - x 4⟫ = 0 := edge_zero F 7 (by decide) (by decide)
  have p7C : 0 < ⟪F.N 7, x 6 - x 5⟫ := edge_pos F 7 (by decide) (by decide)
  have z8U : ⟪F.N 8, x 3 - x 6⟫ = 0 := edge_zero F 8 (by decide) (by decide)
  have p8B : 0 < ⟪F.N 8, x 6 - x 4⟫ := edge_pos F 8 (by decide) (by decide)
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
    (c := (![0, 2, 4, 6, 5] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![0, 2, 4, 6, 5] : Fin 5 → Fin 7) := by decide
        exact h) (U := {2, 3, 6, 7, 8}) (Dn := {0, 1, 4, 5})
    (by unfold S0xCycUD; decide) (x 3 - x 6) (x 6 - x 4) (x 6 - x 5)
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl p2U
        | exact Or.inl p3U
        | exact Or.inl p6U
        | exact Or.inr ⟨z7U, Or.inr ⟨z7B, p7C⟩⟩
        | exact Or.inr ⟨z8U, Or.inl p8B⟩)
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact z0U, Or.inr ⟨by rw [neg_eq_zero]; exact z0B, neg_pos.2 n0C⟩⟩
        | exact Or.inl (neg_pos.2 n1U)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact z4U, Or.inl (neg_pos.2 n4B)⟩
        | exact Or.inl (neg_pos.2 n5U))
  have hUU : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have r0 : (N.s + N.t - 1) • (x 0 - x 6) = ((N.s + N.t - 1) * N.h0) • (x 3 - x 6) +
      (N.s * (1 - N.h0) + (1 - N.t) * -N.a0 - N.s * N.b0) • (x 4 - x 6) +
      (N.t * (1 - N.h0) + N.t * -N.a0 - (1 - N.s) * N.b0) • (x 5 - x 6) := by
    rw [N.x0, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have r2 : (N.s + N.t - 1) • (x 2 - x 6) = ((N.s + N.t - 1) * N.h2) • (x 3 - x 6) +
      (N.s * (1 - N.h2) + (1 - N.t) * -N.a2 + N.s * -N.b2) • (x 4 - x 6) +
      (N.t * (1 - N.h2) + N.t * -N.a2 + (1 - N.s) * -N.b2) • (x 5 - x 6) := by
    rw [N.x2, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have hBU : ⟪x 4 - x 6, x 3 - x 6⟫ = 0 := by rw [real_inner_comm]; exact hUB
  have hCU : ⟪x 5 - x 6, x 3 - x 6⟫ = 0 := by rw [real_inner_comm]; exact hUC
  have u4 : ⟪x 4, x 3 - x 6⟫ = ⟪x 6, x 3 - x 6⟫ := by rw [inner_sub_left] at hBU; linarith
  have u5 : ⟪x 5, x 3 - x 6⟫ = ⟪x 6, x 3 - x 6⟫ := by rw [inner_sub_left] at hCU; linarith
  have u0 : ⟪x 6, x 3 - x 6⟫ < ⟪x 0, x 3 - x 6⟫ := by
    have h := congrArg (fun y => ⟪y, x 3 - x 6⟫) r0
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hBU, hCU] at h
    have h' : ⟪x 0 - x 6, x 3 - x 6⟫ = N.h0 * ⟪x 3 - x 6, x 3 - x 6⟫ :=
      mul_left_cancel₀ hsg.ne' (by linarith)
    rw [inner_sub_left] at h'; linarith [mul_pos N.hh0 hUU]
  have u2 : ⟪x 6, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ := by
    have h := congrArg (fun y => ⟪y, x 3 - x 6⟫) r2
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hBU, hCU] at h
    have h' : ⟪x 2 - x 6, x 3 - x 6⟫ = N.h2 * ⟪x 3 - x 6, x 3 - x 6⟫ :=
      mul_left_cancel₀ hsg.ne' (by linarith only [h])
    rw [inner_sub_left] at h'; linarith [mul_pos N.hh2 hUU]
  have eB : ∀ y : ℝ³, ⟪y, x 6 - x 4⟫ = -⟪y, x 4 - x 6⟫ := fun y => by rw [← inner_neg_right, neg_sub]
  have b46 : ⟪x 4, x 6 - x 4⟫ < ⟪x 6, x 6 - x 4⟫ := by
    rw [inner_sub_left] at hBB; rw [eB, eB]; linarith
  have b65 : ⟪x 6, x 6 - x 4⟫ < ⟪x 5, x 6 - x 4⟫ := by
    rw [real_inner_comm] at hBC; rw [inner_sub_left] at hBC; rw [eB, eB]; linarith
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have h1 := key_base m1; have h2 := key_base m2; have h3 := key_base m3; have h4 := key_base m4
      simp at h1 h2 h3 h4
      first
        | linarith only [u4, u2, h2, u0, u5, h1]
        | (have t4 := key_tilt m4 (by simp; linarith); simp at t4; linarith)

/-- **T1 Step 1 (`R2`)**: view `(x 2 - x 0, x 2 - x 4, 0)` on the 4-vertex rim `0143`.
    If it fails, then `X ≥ Y` and `z_1 ≥ z_4` (since `p_0 = b/t + h > h`). -/
private theorem r2_step1 (N : NF29 x) (hb0 : 0 < N.b0) (hst : 1 < N.s + N.t) (hkh : N.h0 < N.h2)
    (hX : N.t * (-N.a0 - N.h0) = (1 - N.s) * N.b0)
    (hgz : N.t * (N.h2 - -N.a2) = (1 - N.s) * -N.b2)
    (hm_pos : 0 < (N.b0 + -N.b2) / N.t - (N.h2 - N.h0))
    (hUB : ⟪x 3 - x 6, x 4 - x 6⟫ = 0)
    (hXgeY : ¬ ((N.h2 - N.h0) * ⟪x 3 - x 6, x 3 - x 6⟫ ≥
        ((N.b0 + -N.b2) / N.t - (N.h2 - N.h0)) * ⟪x 4 - x 6, x 4 - x 6⟫ ∧
        ⟪x 4, x 2 - x 0⟫ ≤ ⟪x 1, x 2 - x 0⟫)) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  have hD := stageG_D2pos N
  set F := s0x_fac29 N.facets with hF
  have hsg : 0 < N.s + N.t - 1 := by linarith
  have hm_t : 0 < N.b0 + -N.b2 - N.t * (N.h2 - N.h0) := by
    have := mul_pos N.ht hm_pos
    have e : N.t * ((N.b0 + -N.b2) / N.t - (N.h2 - N.h0)) = N.b0 + -N.b2 - N.t * (N.h2 - N.h0) := by
      field_simp [N.ht.ne']
    linarith
  have z0v : ⟪F.N 0, x 2 - x 0⟫ = 0 := edge_zero F 0 (by decide) (by decide)
  have p0d : 0 < ⟪F.N 0, x 2 - x 4⟫ := edge_pos F 0 (by decide) (by decide)
  have n1v : ⟪F.N 1, x 2 - x 0⟫ < 0 := edge_neg F 1 (by decide) (by decide)
  have z2v : ⟪F.N 2, x 2 - x 0⟫ = 0 := edge_zero F 2 (by decide) (by decide)
  have p2d : 0 < ⟪F.N 2, x 2 - x 4⟫ := edge_pos F 2 (by decide) (by decide)
  have n3v : ⟪F.N 3, x 2 - x 0⟫ < 0 := edge_neg F 3 (by decide) (by decide)
  have p4v : 0 < ⟪F.N 4, x 2 - x 0⟫ := edge_pos F 4 (by decide) (by decide)
  have n5v : ⟪F.N 5, x 2 - x 0⟫ < 0 := by
    rw [hF, facing_eq, slk_1456, slk_1456]
    exact mul_neg_of_pos_of_neg hD (by simp; linarith)
  have p6v : 0 < ⟪F.N 6, x 2 - x 0⟫ := edge_pos F 6 (by decide) (by decide)
  have z7v : ⟪F.N 7, x 2 - x 0⟫ = 0 := by
    rw [hF, facing_eq, slk_346, slk_346]; simp
    right; linear_combination hX + hgz
  have n7d : ⟪F.N 7, x 2 - x 4⟫ < 0 := edge_neg F 7 (by decide) (by decide)
  have n8v : ⟪F.N 8, x 2 - x 0⟫ < 0 := by
    rw [hF, facing_eq, slk_356, slk_356]
    refine mul_neg_of_pos_of_neg hD ?_
    simp
    have e : N.t * ((1 - N.t) * (N.a0 - N.a2) + N.s * (N.b0 - N.b2) - N.s * (N.h2 - N.h0)) =
        (N.s + N.t - 1) * (N.b0 + -N.b2 - N.t * (N.h2 - N.h0)) := by
      linear_combination -(1 - N.t) * (hX + hgz)
    have j : 0 < N.t * ((1 - N.t) * (N.a0 - N.a2) + N.s * (N.b0 - N.b2) - N.s * (N.h2 - N.h0)) := by
      rw [e]; exact mul_pos hsg hm_t
    have := pos_of_mul_pos_right j N.ht.le
    linarith
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr4, hc⟩ := exists_sep F hn (k := 4) (by norm_num)
    (c := (![0, 1, 4, 3] : ZMod 4 → Fin 7))
    (by have h : Function.Injective (![0, 1, 4, 3] : Fin 4 → Fin 7) := by decide
        exact h) (U := {0, 2, 4, 6}) (Dn := {1, 3, 5, 7, 8})
    (by unfold S0xCycUD; decide) (x 2 - x 0) (x 2 - x 4) 0
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inr ⟨z0v, Or.inl p0d⟩
        | exact Or.inr ⟨z2v, Or.inl p2d⟩
        | exact Or.inl p4v
        | exact Or.inl p6v)
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl (neg_pos.2 n1v)
        | exact Or.inl (neg_pos.2 n3v)
        | exact Or.inl (neg_pos.2 n5v)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact z7v, Or.inl (neg_pos.2 n7d)⟩
        | exact Or.inl (neg_pos.2 n8v))
  have hi0 : i = 0 := by omega
  have hj1 : j = 1 := by omega
  have hl2 : l = 2 := by omega
  have hr3 : r = 3 := by omega
  subst hi0 hj1 hl2 hr3
  have hUU : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hBU : ⟪x 4 - x 6, x 3 - x 6⟫ = 0 := by rw [real_inner_comm]; exact hUB
  set m := (N.b0 + -N.b2) / N.t - (N.h2 - N.h0) with hm_def
  have hv_eq : x 2 - x 0 = (N.h2 - N.h0) • (x 3 - x 6) + m • (x 4 - x 6) := by
    rw [N.x0, N.x2, N.x3, N.x4, N.x6]; simp only [nfP, hm_def]
    ext idx; fin_cases idx <;> simp <;> field_simp [N.ht.ne'] <;>
      first | linear_combination N.E₁.ofLp 0 * (hX + hgz)
            | linear_combination N.E₁.ofLp 1 * (hX + hgz)
            | linear_combination N.E₁.ofLp 2 * (hX + hgz)
  have r01 : x 0 - x 1 = N.h0 • (x 3 - x 6) + (-(N.b0 / N.t + N.h0)) • (x 4 - x 6) := by
    rw [N.x0, N.x1, N.x3, N.x4, N.x6]; simp only [nfP]
    ext idx; fin_cases idx <;> simp <;> field_simp [N.ht.ne'] <;>
      first | linear_combination -N.E₁.ofLp 0 * hX
            | linear_combination -N.E₁.ofLp 1 * hX
            | linear_combination -N.E₁.ofLp 2 * hX
  have z36 : ⟪x 3 - x 6, x 2 - x 0⟫ = (N.h2 - N.h0) * ⟪x 3 - x 6, x 3 - x 6⟫ := by
    rw [hv_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, hUB]; ring
  have z46 : ⟪x 4 - x 6, x 2 - x 0⟫ = m * ⟪x 4 - x 6, x 4 - x 6⟫ := by
    rw [hv_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, hBU]; ring
  have z01 : ⟪x 0 - x 1, x 2 - x 0⟫ =
      N.h0 * ((N.h2 - N.h0) * ⟪x 3 - x 6, x 3 - x 6⟫) - (N.b0 / N.t + N.h0) * (m * ⟪x 4 - x 6, x 4 - x 6⟫) := by
    rw [r01, inner_add_left, real_inner_smul_left, real_inner_smul_left, z36, z46]; ring
  rw [inner_sub_left] at z36 z46 z01
  have hp0_gt : N.h0 < N.b0 / N.t + N.h0 := by linarith [div_pos hb0 N.ht]
  have hXpos : 0 < (N.h2 - N.h0) * ⟪x 3 - x 6, x 3 - x 6⟫ := mul_pos (sub_pos.2 hkh) hUU
  have hYpos : 0 < m * ⟪x 4 - x 6, x 4 - x 6⟫ := mul_pos hm_pos hBB
  rcases hc with hc | hc
  · -- m1: 1 ≤ 0, m2: 1 ≤ 4, m3: 3 ≤ 0, m4: 3 ≤ 4
    obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
    have b1 : ⟪x 1, x 2 - x 0⟫ ≤ ⟪x 0, x 2 - x 0⟫ := key_base m1
    have b4 : ⟪x 3, x 2 - x 0⟫ ≤ ⟪x 4, x 2 - x 0⟫ := key_base m4
    have hYgeX : (N.h2 - N.h0) * ⟪x 3 - x 6, x 3 - x 6⟫ ≤ m * ⟪x 4 - x 6, x 4 - x 6⟫ := by linarith
    nlinarith only [N.hh0, z01, b1, z36, z46, hp0_gt, hYpos, b4]
  · -- m1: 0 ≤ 1, m2: 0 ≤ 3, m3: 4 ≤ 1, m4: 4 ≤ 3
    obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
    have b3 : ⟪x 4, x 2 - x 0⟫ ≤ ⟪x 1, x 2 - x 0⟫ := key_base m3
    have b4 : ⟪x 4, x 2 - x 0⟫ ≤ ⟪x 3, x 2 - x 0⟫ := key_base m4
    exact hXgeY ⟨by linarith, b3⟩

/-- **T1 Step 1 (`R1`)**: view `(x 2 - x 0, x 4 - x 6, x 3 - x 1)` on the 5-vertex rim `12364`.
    Given `X ≥ Y` and `z_1 ≥ z_4` (from `r2_step1`), if it fails then `z_1 = z_4` and `K ≤ 0`. -/
private theorem r1_step1 (N : NF29 x) (hst : 1 < N.s + N.t) (hkh : N.h0 < N.h2)
    (hX : N.t * (-N.a0 - N.h0) = (1 - N.s) * N.b0)
    (hgz : N.t * (N.h2 - -N.a2) = (1 - N.s) * -N.b2)
    (hbe : 0 ≤ N.s * N.h2 - (1 - N.t) * -N.a2 - N.s * -N.b2)
    (hm_pos : 0 < (N.b0 + -N.b2) / N.t - (N.h2 - N.h0))
    (hUB : ⟪x 3 - x 6, x 4 - x 6⟫ = 0)
    (hXY : ((N.b0 + -N.b2) / N.t - (N.h2 - N.h0)) * ⟪x 4 - x 6, x 4 - x 6⟫ ≤
        (N.h2 - N.h0) * ⟪x 3 - x 6, x 3 - x 6⟫)
    (hz14 : ⟪x 4, x 2 - x 0⟫ ≤ ⟪x 1, x 2 - x 0⟫)
    (hfail : ¬ (⟪x 1, x 2 - x 0⟫ = ⟪x 4, x 2 - x 0⟫ ∧ ⟪x 1 - x 4, x 4 - x 6⟫ ≤ 0)) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  have hD := stageG_D2pos N
  set F := s0x_fac29 N.facets with hF
  have hsg : 0 < N.s + N.t - 1 := by linarith
  have hm_t : 0 < N.b0 + -N.b2 - N.t * (N.h2 - N.h0) := by
    have := mul_pos N.ht hm_pos
    have e : N.t * ((N.b0 + -N.b2) / N.t - (N.h2 - N.h0)) = N.b0 + -N.b2 - N.t * (N.h2 - N.h0) := by
      field_simp [N.ht.ne']
    linarith
  have hte : 0 ≤ N.t * N.h2 - -N.b2 := by
    have e : (N.s + N.t - 1) * (N.t * N.h2 - -N.b2) =
        N.t * (N.s * N.h2 - (1 - N.t) * -N.a2 - N.s * -N.b2) := by
      linear_combination -(1 - N.t) * hgz
    have hnn : 0 ≤ (N.s + N.t - 1) * (N.t * N.h2 - -N.b2) := by
      rw [e]; exact mul_nonneg N.ht.le hbe
    exact nonneg_of_mul_nonneg_right hnn hsg
  have hp2_lt : N.h2 - -N.b2 / N.t < N.h2 := by
    linarith [div_pos (neg_pos.mpr N.hb2) N.ht]
  have z0v : ⟪F.N 0, x 2 - x 0⟫ = 0 := edge_zero F 0 (by decide) (by decide)
  have z0B : ⟪F.N 0, x 4 - x 6⟫ = 0 := by
    rw [hF, facing_eq, slk_012, slk_012]; simp
    right; linear_combination N.h2 * hX + N.h0 * hgz
  have n0e : ⟪F.N 0, x 3 - x 1⟫ < 0 := edge_neg F 0 (by decide) (by decide)
  have n1v : ⟪F.N 1, x 2 - x 0⟫ < 0 := edge_neg F 1 (by decide) (by decide)
  have z2v : ⟪F.N 2, x 2 - x 0⟫ = 0 := edge_zero F 2 (by decide) (by decide)
  have n2B : ⟪F.N 2, x 4 - x 6⟫ < 0 := by
    rw [hF, facing_eq, slk_023, slk_023]
    refine mul_neg_of_pos_of_neg hD ?_
    simp
    have e : N.a0 * N.t * (1 - N.h2) - N.a2 * N.t * (1 - N.h0) +
        N.b0 * (1 - N.s) * (1 - N.h2) - N.b2 * (1 - N.s) * (1 - N.h0) =
        N.t * (N.h2 - N.h0) := by
      linear_combination -(1 - N.h2) * hX - (1 - N.h0) * hgz
    linarith [mul_pos N.ht (sub_pos.2 hkh)]
  have n3v : ⟪F.N 3, x 2 - x 0⟫ < 0 := edge_neg F 3 (by decide) (by decide)
  have p4v : 0 < ⟪F.N 4, x 2 - x 0⟫ := edge_pos F 4 (by decide) (by decide)
  have n5v : ⟪F.N 5, x 2 - x 0⟫ < 0 := by
    rw [hF, facing_eq, slk_1456, slk_1456]
    exact mul_neg_of_pos_of_neg hD (by simp; linarith)
  have p6v : 0 < ⟪F.N 6, x 2 - x 0⟫ := edge_pos F 6 (by decide) (by decide)
  have z7v : ⟪F.N 7, x 2 - x 0⟫ = 0 := by
    rw [hF, facing_eq, slk_346, slk_346]; simp
    right; linear_combination hX + hgz
  have z7B : ⟪F.N 7, x 4 - x 6⟫ = 0 := edge_zero F 7 (by decide) (by decide)
  have p7e : 0 < ⟪F.N 7, x 3 - x 1⟫ := edge_pos F 7 (by decide) (by decide)
  have n8v : ⟪F.N 8, x 2 - x 0⟫ < 0 := by
    rw [hF, facing_eq, slk_356, slk_356]
    refine mul_neg_of_pos_of_neg hD ?_
    simp
    have e : N.t * ((1 - N.t) * (N.a0 - N.a2) + N.s * (N.b0 - N.b2) - N.s * (N.h2 - N.h0)) =
        (N.s + N.t - 1) * (N.b0 + -N.b2 - N.t * (N.h2 - N.h0)) := by
      linear_combination -(1 - N.t) * (hX + hgz)
    have j : 0 < N.t * ((1 - N.t) * (N.a0 - N.a2) + N.s * (N.b0 - N.b2) - N.s * (N.h2 - N.h0)) := by
      rw [e]; exact mul_pos hsg hm_t
    have := pos_of_mul_pos_right j N.ht.le
    linarith
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
    (c := (![1, 2, 3, 6, 4] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![1, 2, 3, 6, 4] : Fin 5 → Fin 7) := by decide
        exact h) (U := {4, 6, 7}) (Dn := {0, 1, 2, 3, 5, 8})
    (by unfold S0xCycUD; decide) (x 2 - x 0) (x 4 - x 6) (x 3 - x 1)
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl p4v
        | exact Or.inl p6v
        | exact Or.inr ⟨z7v, Or.inr ⟨z7B, p7e⟩⟩)
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact z0v, Or.inr ⟨by rw [neg_eq_zero]; exact z0B, neg_pos.2 n0e⟩⟩
        | exact Or.inl (neg_pos.2 n1v)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact z2v, Or.inl (neg_pos.2 n2B)⟩
        | exact Or.inl (neg_pos.2 n3v)
        | exact Or.inl (neg_pos.2 n5v)
        | exact Or.inl (neg_pos.2 n8v))
  have hUU : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hBU : ⟪x 4 - x 6, x 3 - x 6⟫ = 0 := by rw [real_inner_comm]; exact hUB
  set m := (N.b0 + -N.b2) / N.t - (N.h2 - N.h0) with hm_def
  have hv_eq : x 2 - x 0 = (N.h2 - N.h0) • (x 3 - x 6) + m • (x 4 - x 6) := by
    rw [N.x0, N.x2, N.x3, N.x4, N.x6]; simp only [nfP, hm_def]
    ext idx; fin_cases idx <;> simp <;> field_simp [N.ht.ne'] <;>
      first | linear_combination N.E₁.ofLp 0 * (hX + hgz)
            | linear_combination N.E₁.ofLp 1 * (hX + hgz)
            | linear_combination N.E₁.ofLp 2 * (hX + hgz)
  have r21 : x 2 - x 1 = N.h2 • (x 3 - x 6) + (-(N.h2 - -N.b2 / N.t)) • (x 4 - x 6) := by
    rw [N.x2, N.x1, N.x3, N.x4, N.x6]; simp only [nfP]
    ext idx; fin_cases idx <;> simp <;> field_simp [N.ht.ne'] <;>
      first | linear_combination N.E₁.ofLp 0 * hgz
            | linear_combination N.E₁.ofLp 1 * hgz
            | linear_combination N.E₁.ofLp 2 * hgz
  have z36 : ⟪x 3 - x 6, x 2 - x 0⟫ = (N.h2 - N.h0) * ⟪x 3 - x 6, x 3 - x 6⟫ := by
    rw [hv_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, hUB]; ring
  have z46 : ⟪x 4 - x 6, x 2 - x 0⟫ = m * ⟪x 4 - x 6, x 4 - x 6⟫ := by
    rw [hv_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, hBU]; ring
  have z21 : ⟪x 2 - x 1, x 2 - x 0⟫ =
      N.h2 * ((N.h2 - N.h0) * ⟪x 3 - x 6, x 3 - x 6⟫) - (N.h2 - -N.b2 / N.t) * (m * ⟪x 4 - x 6, x 4 - x 6⟫) := by
    rw [r21, inner_add_left, real_inner_smul_left, real_inner_smul_left, z36, z46]; ring
  rw [inner_sub_left] at z36 z46 z21
  have hXpos : 0 < (N.h2 - N.h0) * ⟪x 3 - x 6, x 3 - x 6⟫ := mul_pos (sub_pos.2 hkh) hUU
  have hYpos : 0 < m * ⟪x 4 - x 6, x 4 - x 6⟫ := mul_pos hm_pos hBB
  have hz12 : ⟪x 1, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫ := by
    have : 0 < N.h2 - (N.h2 - -N.b2 / N.t) := by linarith
    have : 0 < N.h2 * ((N.h2 - N.h0) * ⟪x 3 - x 6, x 3 - x 6⟫) -
        (N.h2 - -N.b2 / N.t) * (m * ⟪x 4 - x 6, x 4 - x 6⟫) := by
      nlinarith only [N.hh2, hp2_lt, hYpos, hXY]
    linarith
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  clear z0v z0B n0e n1v z2v n2B n3v p4v n5v p6v z7v z7B p7e n8v F hn hF
    hsg hm_t hte hp2_lt hUU hBB hBU hv_eq r21 z21 hm_pos hm_def
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · -- (1, 2, 3, 6)
    rcases hc with hc | hc
    · obtain ⟨m1, _, _, _⟩ := key_of_not_clause hc
      have h1 := key_base m1; simp at h1; linarith only [h1, hz12]
    · obtain ⟨_, m2, _, _⟩ := key_of_not_clause hc
      have h2 := key_base m2; simp at h2; linarith only [h2, z46, hz14, hYpos]
  · -- (1, 2, 3, 4)
    rcases hc with hc | hc
    · obtain ⟨m1, _, _, _⟩ := key_of_not_clause hc
      have h1 := key_base m1; simp at h1; linarith only [h1, hz12]
    · obtain ⟨_, m2, _, _⟩ := key_of_not_clause hc
      have h2 := key_base m2; simp at h2
      have heq : ⟪x 1, x 2 - x 0⟫ = ⟪x 4, x 2 - x 0⟫ := by linarith only [h2, hz14]
      have t2 := key_tilt m2 (by simp; exact heq); simp at t2
      exact hfail ⟨heq, by rw [inner_sub_left]; linarith only [t2]⟩
  · -- (1, 2, 6, 4)
    rcases hc with hc | hc
    · obtain ⟨m1, _, _, _⟩ := key_of_not_clause hc
      have h1 := key_base m1; simp at h1; linarith only [h1, hz12]
    · obtain ⟨_, m2, _, _⟩ := key_of_not_clause hc
      have h2 := key_base m2; simp at h2
      have heq : ⟪x 1, x 2 - x 0⟫ = ⟪x 4, x 2 - x 0⟫ := by linarith only [h2, hz14]
      have t2 := key_tilt m2 (by simp; exact heq); simp at t2
      exact hfail ⟨heq, by rw [inner_sub_left]; linarith only [t2]⟩
  · -- (1, 3, 6, 4)
    rcases hc with hc | hc
    · obtain ⟨_, m2, _, _⟩ := key_of_not_clause hc
      have h2 := key_base m2; simp at h2; linarith only [h2, z36, hXpos]
    · obtain ⟨_, m2, _, _⟩ := key_of_not_clause hc
      have h2 := key_base m2; simp at h2
      have heq : ⟪x 1, x 2 - x 0⟫ = ⟪x 4, x 2 - x 0⟫ := by linarith only [h2, hz14]
      have t2 := key_tilt m2 (by simp; exact heq); simp at t2
      exact hfail ⟨heq, by rw [inner_sub_left]; linarith only [t2]⟩
  · -- (2, 3, 6, 4)
    rcases hc with hc | hc
    · obtain ⟨_, m2, _, _⟩ := key_of_not_clause hc
      have h2 := key_base m2; simp at h2; linarith only [h2, z36, hXpos]
    · obtain ⟨_, m2, _, _⟩ := key_of_not_clause hc
      have h2 := key_base m2; simp at h2; linarith only [h2, hz12, hz14]

/-- **T1 positivity of `m`**: on the tie `hX, hgz` with `s < 1`, `s + t > 1`, `b > 0`,
    the two strict facet slacks `f035(x2) > 0` and `f356(x0) > 0` force `m = (b + e)/t - (k - h) > 0`. -/
theorem m_pos (N : NF29 x) (hb0 : 0 < N.b0) (hst : 1 < N.s + N.t) (hs : N.s < 1)
    (hX : N.t * (-N.a0 - N.h0) = (1 - N.s) * N.b0)
    (hgz : N.t * (N.h2 - -N.a2) = (1 - N.s) * -N.b2) :
    0 < (N.b0 + -N.b2) / N.t - (N.h2 - N.h0) := by
  have hD := stageG_D2pos N
  set F := s0x_fac29 N.facets with hF
  have hsg : 0 < N.s + N.t - 1 := by linarith
  have h035 : 0 < -(N.a0) + N.a0 * N.b2 + N.a0 * N.h2 + N.a2 - N.a2 * N.b0 - N.a2 * N.h0 := by
    have p : ⟪F.N 3, x 2 - x 0⟫ < 0 := edge_neg F 3 (by decide) (by decide)
    rw [hF, facing_eq, slk_035, slk_035] at p
    have := neg_of_mul_neg_right p hD.le
    simp at this; linarith
  have h356 : 0 < -(N.a0 - N.a0 * N.t + N.b0 * N.s + N.h0 * N.s - N.s) := by
    have p : ⟪F.N 8, x 0 - x 3⟫ < 0 := edge_neg F 8 (by decide) (by decide)
    rw [hF, facing_eq, slk_356, slk_356] at p
    have := neg_of_mul_neg_right p hD.le
    simp at this; linarith
  have hm_t : 0 < N.b0 + -N.b2 - N.t * (N.h2 - N.h0) := by
    by_contra hM
    push Not at hM
    set M := N.t * (N.h2 - N.h0) - (N.b0 + -N.b2) with hM_def
    have hMnn : 0 ≤ M := by linarith
    set S := N.s + N.t - 1 with hS_def
    have hid356 : N.t * (-(N.a0 - N.a0 * N.t + N.b0 * N.s + N.h0 * N.s - N.s)) =
        N.t * N.s - S * (N.b0 + N.t * N.h0) := by
      linear_combination (1 - N.t) * hX
    have hid035 : N.t * (-(N.a0) + N.a0 * N.b2 + N.a0 * N.h2 + N.a2 - N.a2 * N.b0 - N.a2 * N.h0) =
        -M * (1 - S * N.b0 / N.t) -
        (N.b0 + -N.b2) * (-(N.a0 - N.a0 * N.t + N.b0 * N.s + N.h0 * N.s - N.s)) := by
      have ht_ne : N.t ≠ 0 := N.ht.ne'
      field_simp [ht_ne]
      linear_combination
        (N.t - N.t * N.b2 - N.t * N.h2 + (1 - N.t) * (N.b0 + -N.b2)) * hX +
        (N.t - N.t * N.b0 - N.t * N.h0) * hgz
    by_cases hc : 0 ≤ 1 - S * N.b0 / N.t
    · have ht035 : 0 < N.t * (-(N.a0) + N.a0 * N.b2 + N.a0 * N.h2 + N.a2 - N.a2 * N.b0 - N.a2 * N.h0) :=
        mul_pos N.ht h035
      rw [hid035] at ht035
      have h1 : 0 ≤ M * (1 - S * N.b0 / N.t) := mul_nonneg hMnn hc
      have h2 : 0 < (N.b0 + -N.b2) * (-(N.a0 - N.a0 * N.t + N.b0 * N.s + N.h0 * N.s - N.s)) :=
        mul_pos (by linarith [N.hb2]) h356
      linarith
    · push Not at hc
      have hSb : N.t < S * N.b0 := by
        have := mul_lt_mul_of_pos_left hc N.ht
        have e : N.t * (S * N.b0 / N.t) = S * N.b0 := by field_simp [N.ht.ne']
        linarith
      have ht356 : 0 < N.t * (-(N.a0 - N.a0 * N.t + N.b0 * N.s + N.h0 * N.s - N.s)) :=
        mul_pos N.ht h356
      rw [hid356] at ht356
      have h1 : N.t < S * (N.b0 + N.t * N.h0) := by linarith [hSb, mul_pos hsg (mul_pos N.ht N.hh0)]
      nlinarith only [N.ht, ht356, h1, hst, hs]
  have : 0 < (N.b0 + -N.b2 - N.t * (N.h2 - N.h0)) / N.t := div_pos hm_t N.ht
  have e : (N.b0 + -N.b2 - N.t * (N.h2 - N.h0)) / N.t = (N.b0 + -N.b2) / N.t - (N.h2 - N.h0) := by
    field_simp [N.ht.ne']
  linarith

/-- **T1 (`par_closed`)**: under `hX, hV, hgz`, `t < 1`, `s < 1`, `s + t > 1`, `b > 0`, `h < k`,
    `be ≥ 0`, `⟪U, B⟫ = 0`, and `OB6 x`, `LexAny29 (s0x_fac29 N.facets)` holds.
    (Note: `r1_step1` leaves `z1 = z4` and `K = ⟪x 1 - x 4, B⟫ ≤ 0`. Combined with `OB6`'s
    `⟪U, C⟫ ≤ 0` and `S * ⟪x 1 - x 4, x 2 - x 0⟫ = t * (k - h) * ⟪U, C⟫ + m * S * K`,
    this forces `⟪U, C⟫ = 0` and `K = 0` immediately — so `step3` (`K < 0`) is vacuous under `OB6`,
    and `lu_be_pos` / `lu_be_zero` close the entire tie.) -/
theorem par_closed (N : NF29 x) (hb0 : 0 < N.b0) (hst : 1 < N.s + N.t) (hs : N.s < 1)
    (ht1 : N.t < 1) (hkh : N.h0 < N.h2)
    (hX : N.t * (-N.a0 - N.h0) = (1 - N.s) * N.b0)
    (hV : N.b0 * (N.h2 - -N.a2) = -N.b2 * (-N.a0 - N.h0))
    (hgz : N.t * (N.h2 - -N.a2) = (1 - N.s) * -N.b2)
    (hbe : 0 ≤ N.s * N.h2 - (1 - N.t) * -N.a2 - N.s * -N.b2)
    (hUB : ⟪x 3 - x 6, x 4 - x 6⟫ = 0)
    (hOB : OB6 x) : LexAny29 (s0x_fac29 N.facets) := by
  have hm := m_pos N hb0 hst hs hX hgz
  by_cases h1 : (N.h2 - N.h0) * ⟪x 3 - x 6, x 3 - x 6⟫ ≥
      ((N.b0 + -N.b2) / N.t - (N.h2 - N.h0)) * ⟪x 4 - x 6, x 4 - x 6⟫ ∧
      ⟪x 4, x 2 - x 0⟫ ≤ ⟪x 1, x 2 - x 0⟫
  · by_cases h2 : ⟪x 1, x 2 - x 0⟫ = ⟪x 4, x 2 - x 0⟫ ∧ ⟪x 1 - x 4, x 4 - x 6⟫ ≤ 0
    · set m := (N.b0 + -N.b2) / N.t - (N.h2 - N.h0) with hm_def
      have hv_eq : x 2 - x 0 = (N.h2 - N.h0) • (x 3 - x 6) + m • (x 4 - x 6) := by
        rw [N.x0, N.x2, N.x3, N.x4, N.x6]; simp only [nfP, hm_def]
        ext idx; fin_cases idx <;> simp <;> field_simp [N.ht.ne'] <;>
          first | linear_combination N.E₁.ofLp 0 * (hX + hgz)
                | linear_combination N.E₁.ofLp 1 * (hX + hgz)
                | linear_combination N.E₁.ofLp 2 * (hX + hgz)
      have r14 : (N.s + N.t - 1) • (x 1 - x 4) = (1 - N.t) • (x 4 - x 6) + N.t • (x 5 - x 6) := by
        rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
      have hsg : 0 < N.s + N.t - 1 := by linarith
      have hBU : ⟪x 4 - x 6, x 3 - x 6⟫ = 0 := by rw [real_inner_comm]; exact hUB
      have hCU_eq : N.t * (N.h2 - N.h0) * ⟪x 3 - x 6, x 5 - x 6⟫ +
          m * (N.s + N.t - 1) * ⟪x 1 - x 4, x 4 - x 6⟫ = 0 := by
        have hz : ⟪x 1 - x 4, x 2 - x 0⟫ = 0 := by rw [inner_sub_left]; linarith [h2.1]
        have h := congrArg (fun y => ⟪x 1 - x 4, y⟫) hv_eq
        rw [hz, inner_add_right, real_inner_smul_right, real_inner_smul_right] at h
        have hS : (N.s + N.t - 1) * ⟪x 1 - x 4, x 3 - x 6⟫ = N.t * ⟪x 3 - x 6, x 5 - x 6⟫ := by
          rw [← real_inner_smul_left, r14, inner_add_left, real_inner_smul_left,
            real_inner_smul_left, hBU, mul_zero, zero_add, real_inner_comm]
        have hmul : (N.s + N.t - 1) * ((N.h2 - N.h0) * ⟪x 1 - x 4, x 3 - x 6⟫ +
            m * ⟪x 1 - x 4, x 4 - x 6⟫) = 0 := by rw [← h]; ring
        linear_combination hmul - (N.h2 - N.h0) * hS
      have hle1 : N.t * (N.h2 - N.h0) * ⟪x 3 - x 6, x 5 - x 6⟫ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_pos N.ht (sub_pos.2 hkh)).le hOB.2.1
      have hle2 : m * (N.s + N.t - 1) * ⟪x 1 - x 4, x 4 - x 6⟫ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_pos hm hsg).le h2.2
      have hUC0 : N.t * (N.h2 - N.h0) * ⟪x 3 - x 6, x 5 - x 6⟫ = 0 := by linarith
      have hK0 : m * (N.s + N.t - 1) * ⟪x 1 - x 4, x 4 - x 6⟫ = 0 := by linarith
      have hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0 :=
        (mul_eq_zero.mp hUC0).resolve_left (mul_pos N.ht (sub_pos.2 hkh)).ne'
      have hK : ⟪x 1 - x 4, x 4 - x 6⟫ = 0 :=
        (mul_eq_zero.mp hK0).resolve_left (mul_pos hm hsg).ne'
      have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ :=
        real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
      have hBC : ⟪x 4 - x 6, x 5 - x 6⟫ < 0 := by
        have h := congrArg (fun y => ⟪y, x 4 - x 6⟫) r14
        rw [real_inner_smul_left, hK, mul_zero, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_comm (x 4 - x 6) (x 5 - x 6)] at h
        have : N.t * ⟪x 4 - x 6, x 5 - x 6⟫ = -((1 - N.t) * ⟪x 4 - x 6, x 4 - x 6⟫) := by linarith
        nlinarith only [mul_pos (sub_pos.2 ht1) hBB, N.ht, h, ht1, hBB, hst, hs]
      rcases lt_or_eq_of_le hbe with hpos | heq
      · exact lu_be_pos N hb0 hst hs hX hV hgz hpos hUB hUC hBC
      · exact lu_be_zero N hb0 hst hs hX hV hgz heq.symm hUB hUC hBC
    · exact r1_step1 N hst hkh hX hgz hbe hm hUB h1.1 h1.2 h2
  · exact r2_step1 N hb0 hst hkh hX hgz hm hUB h1

end geom

end Minimality.H29.TiePar
