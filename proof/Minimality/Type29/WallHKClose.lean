module

public import Minimality.SVCLex
public import MathlibSubset
public import Minimality.Type29.TieHK

/-!
# Type 29: Complete closure of the `h = k = 1` tie

Finishes the single remaining branch `1 < s < a, U.Y = 0, U.X ≠ 0` of `TieHK.tieHK_lex`
using two lex views:

1. `j < 0`: `(-Y, -X, Z)` on rim `051463` (6-cycle, `U = {0, 1, 2, 4, 6, 7}`, `Dn = {3, 5, 8}`).
2. `j = 0`: `(-v, Z - Y, Z)` on rim `1235` (4-cycle, `U = {0, 1, 2, 3}`, `Dn = {4, 5, 6, 7, 8}`).

Combined with `TieHK.tieHK_lex`, this gives `wallHK_lex` (no `hUP` hypothesis!) and
`wallHK_false` (under `IsFirstOrderNopert`).

-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts
open Minimality.H29.Edge34 Minimality.EdgeTie Minimality.SVC Minimality.SVCC Minimality.LexCell
open Minimality.H29.TieHK

namespace Minimality.H29.WallHKClose

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- Strict 2-level comparison contradicts reverse `lexKey ≤`. -/
private lemma key_not_rev {q q2 q3 u v : ℝ³}
    (h1 : ⟪u, q⟫ = ⟪v, q⟫) (h2 : ⟪u, q2⟫ < ⟪v, q2⟫)
    (hle : lexKey v q q2 q3 ≤ lexKey u q q2 q3) : False := by
  have hlt : lexKey u q q2 q3 < lexKey v q q2 q3 := by
    rw [lexKey, lexKey, Prod.Lex.lt_iff]
    refine Or.inr ⟨h1, ?_⟩
    rw [Prod.Lex.lt_iff]
    exact Or.inl h2
  exact not_lt_of_ge hle hlt

/-- **Rim `051463`** (`j < 0`): outward signs `U = {0,1,2,4,6,7}`, `Dn = {3,5,8}`,
    and negated depths `z5 < z1`, `z5 < z6`, `z0 < z3 = z6`, `z3 < z6` at `q2`,
    plus either `z1 < z4` or `z6 < z4`. -/
private theorem rim051463 (N : NF29 x) {q q2 q3 : ℝ³}
    (f0 : 0 < ⟪(s0x_fac29 N.facets).N 0, q⟫)
    (f1 : ⟪(s0x_fac29 N.facets).N 1, q⟫ = 0) (f1' : 0 < ⟪(s0x_fac29 N.facets).N 1, q2⟫)
    (f2 : ⟪(s0x_fac29 N.facets).N 2, q⟫ = 0) (f2' : ⟪(s0x_fac29 N.facets).N 2, q2⟫ = 0)
    (f2'' : 0 < ⟪(s0x_fac29 N.facets).N 2, q3⟫)
    (f3 : ⟪(s0x_fac29 N.facets).N 3, q⟫ < 0)
    (f4 : 0 < ⟪(s0x_fac29 N.facets).N 4, q⟫)
    (f5 : ⟪(s0x_fac29 N.facets).N 5, q⟫ = 0) (f5' : ⟪(s0x_fac29 N.facets).N 5, q2⟫ = 0)
    (f5'' : ⟪(s0x_fac29 N.facets).N 5, q3⟫ < 0)
    (f6 : 0 < ⟪(s0x_fac29 N.facets).N 6, q⟫)
    (f7 : 0 < ⟪(s0x_fac29 N.facets).N 7, q⟫)
    (f8 : ⟪(s0x_fac29 N.facets).N 8, q⟫ < 0)
    (z51 : ⟪x 5, q⟫ < ⟪x 1, q⟫)
    (z56 : ⟪x 5, q⟫ < ⟪x 6, q⟫)
    (z03 : ⟪x 0, q⟫ < ⟪x 3, q⟫)
    (z36 : ⟪x 3, q⟫ = ⟪x 6, q⟫) (z36' : ⟪x 3, q2⟫ < ⟪x 6, q2⟫)
    (z4 : ⟪x 1, q⟫ < ⟪x 4, q⟫ ∨ ⟪x 6, q⟫ < ⟪x 4, q⟫) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  set F := s0x_fac29 N.facets with hF
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr6, hc⟩ := exists_sep F hn (k := 6) (by norm_num)
    (c := (![0, 5, 1, 4, 6, 3] : ZMod 6 → Fin 7))
    (by have h : Function.Injective (![0, 5, 1, 4, 6, 3] : Fin 6 → Fin 7) := by decide
        exact h) (U := {0, 1, 2, 4, 6, 7}) (Dn := {3, 5, 8})
    (by unfold S0xCycUD; decide) q q2 q3
    (by
      intro m hm
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | exact Or.inl f0
        | exact Or.inr ⟨f1, Or.inl f1'⟩
        | exact Or.inr ⟨f2, Or.inr ⟨f2', f2''⟩⟩
        | exact Or.inl f4
        | exact Or.inl f6
        | exact Or.inl f7)
    (by
      intro m hm
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | exact Or.inl (neg_pos.2 f3)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact f5,
            Or.inr ⟨by rw [neg_eq_zero]; exact f5', neg_pos.2 f5''⟩⟩
        | exact Or.inl (neg_pos.2 f8))
  -- Note: there are C(6,4) = 15 cyclic quadruples (i,j,l,r) with 0 ≤ i < j < l < r < 6.
  have hcase :
      (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 5) ∨ (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 5) ∨ (i = 0 ∧ j = 1 ∧ l = 4 ∧ r = 5) ∨
      (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 5) ∨
      (i = 0 ∧ j = 2 ∧ l = 4 ∧ r = 5) ∨ (i = 0 ∧ j = 3 ∧ l = 4 ∧ r = 5) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨ (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 5) ∨
      (i = 1 ∧ j = 2 ∧ l = 4 ∧ r = 5) ∨ (i = 1 ∧ j = 3 ∧ l = 4 ∧ r = 5) ∨
      (i = 2 ∧ j = 3 ∧ l = 4 ∧ r = 5) := by
    interval_cases r <;> interval_cases l <;> interval_cases j <;> interval_cases i <;> simp_all
  have z06 : ⟪x 0, q⟫ < ⟪x 6, q⟫ := by linarith
  rcases hcase with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have b1 := key_base m1; have b2 := key_base m2; have b3 := key_base m3; have b4 := key_base m4
      simp at b1 b2 b3 b4 m1 m2 m3 m4
      first
      | exact key_not_rev z36 z36' m4
      | linarith
      | (rcases z4 with h4 | h4 <;> linarith)

/-- **Rim `1235`** (`j = 0`): outward signs `U = {0,1,2,3}`, `Dn = {4,5,6,7,8}`,
    and negated depths `z3 < z1 = z2 = z5`, `z5 < z1` at `q2`. -/
private theorem rim1235 (N : NF29 x) {q q2 q3 : ℝ³}
    (f0 : 0 < ⟪(s0x_fac29 N.facets).N 0, q⟫)
    (f1 : 0 < ⟪(s0x_fac29 N.facets).N 1, q⟫)
    (f2 : ⟪(s0x_fac29 N.facets).N 2, q⟫ = 0) (f2' : 0 < ⟪(s0x_fac29 N.facets).N 2, q2⟫)
    (f3 : ⟪(s0x_fac29 N.facets).N 3, q⟫ = 0) (f3' : ⟪(s0x_fac29 N.facets).N 3, q2⟫ = 0)
    (f3'' : 0 < ⟪(s0x_fac29 N.facets).N 3, q3⟫)
    (f4 : ⟪(s0x_fac29 N.facets).N 4, q⟫ < 0)
    (f5 : ⟪(s0x_fac29 N.facets).N 5, q⟫ = 0) (f5' : ⟪(s0x_fac29 N.facets).N 5, q2⟫ < 0)
    (f6 : ⟪(s0x_fac29 N.facets).N 6, q⟫ < 0)
    (f7 : ⟪(s0x_fac29 N.facets).N 7, q⟫ < 0)
    (f8 : ⟪(s0x_fac29 N.facets).N 8, q⟫ < 0)
    (z31 : ⟪x 3, q⟫ < ⟪x 1, q⟫)
    (z51 : ⟪x 5, q⟫ = ⟪x 1, q⟫) (z51' : ⟪x 5, q2⟫ < ⟪x 1, q2⟫) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  set F := s0x_fac29 N.facets with hF
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr4, hc⟩ := exists_sep F hn (k := 4) (by norm_num)
    (c := (![1, 2, 3, 5] : ZMod 4 → Fin 7))
    (by have h : Function.Injective (![1, 2, 3, 5] : Fin 4 → Fin 7) := by decide
        exact h) (U := {0, 1, 2, 3}) (Dn := {4, 5, 6, 7, 8})
    (by unfold S0xCycUD; decide) q q2 q3
    (by
      intro m hm
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | exact Or.inl f0
        | exact Or.inl f1
        | exact Or.inr ⟨f2, Or.inl f2'⟩
        | exact Or.inr ⟨f3, Or.inr ⟨f3', f3''⟩⟩)
    (by
      intro m hm
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | exact Or.inl (neg_pos.2 f4)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact f5, Or.inl (neg_pos.2 f5')⟩
        | exact Or.inl (neg_pos.2 f6)
        | exact Or.inl (neg_pos.2 f7)
        | exact Or.inl (neg_pos.2 f8))
  have hcase : i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3 := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩
  rcases hc with hc | hc <;>
  · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
    have b1 := key_base m1; have b2 := key_base m2; have b3 := key_base m3; have b4 := key_base m4
    simp at b1 b2 b3 b4 m1 m2 m3 m4
    first
    | exact key_not_rev z51 z51' m2
    | linarith

/-- **Missing `1 < s < a, U.Y = 0, U.X ≠ 0` case of `TieHK.tieHK_lex`**. -/
private theorem tieHK_gt_lex (N : NF29 x) (hOB : OB6 x)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hh1 : h = 1) (hk1 : k = 1) (ht1 : t < 1)
    (hs1 : 1 < s) (hsa : s < a)
    (hUY : ⟪x 3 - x 6, x 5 - x 1⟫ = 0)
    (hUX_ne : ⟪x 3 - x 6, x 4 - x 1⟫ ≠ 0) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  obtain ⟨hDv, hPv, hx2v, hx2D⟩ := step1 N hn L H hh1 hk1 ht1
  have hD := stageG_D2pos N
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hK : 0 < a - c := by have := H.x0F4; rw [hh1, hk1] at this; linarith
  have hYY : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  -- From U.C = -s * U.X + (1 - t) * U.Y ≤ 0, U.Y = 0, U.X ≠ 0, we get U.X > 0.
  have hUX : 0 < ⟪x 3 - x 6, x 4 - x 1⟫ := by
    have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
      rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
    have hd := congrArg (fun w => ⟪x 3 - x 6, w⟫) hC_eq
    simp only [inner_add_right, real_inner_smul_right, hUY] at hd
    have : 0 ≤ s * ⟪x 3 - x 6, x 4 - x 1⟫ := by linarith [hOB.2.1]
    have hge : 0 ≤ ⟪x 3 - x 6, x 4 - x 1⟫ := nonneg_of_mul_nonneg_right this H.hs
    exact lt_of_le_of_ne hge hUX_ne.symm
  -- Z.Y = s * X.Y + t * Y^2 < Y^2, using j = a * X.Y - b * Y^2 ≤ 0 and (1 - t)a - sb > 0.
  have h356 : 0 < (1 - t) * a - s * b := by
    have := H.x0F8; rw [hh1] at this; linarith
  have hZY_lt : ⟪x 3 - x 1, x 5 - x 1⟫ < ⟪x 5 - x 1, x 5 - x 1⟫ := by
    have hZ_eq : x 3 - x 1 = (x 3 - x 6) + s • (x 4 - x 1) + t • (x 5 - x 1) := by
      rw [N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
    have hd := congrArg (fun w => ⟪w, x 5 - x 1⟫) hZ_eq
    simp only [inner_add_left, real_inner_smul_left, hUY] at hd
    have hj : a * ⟪x 4 - x 1, x 5 - x 1⟫ - b * ⟪x 5 - x 1, x 5 - x 1⟫ ≤ 0 := by
      have : ⟪x 5 - x 1, a • (x 4 - x 1) - b • (x 5 - x 1)⟫ =
          a * ⟪x 4 - x 1, x 5 - x 1⟫ - b * ⟪x 5 - x 1, x 5 - x 1⟫ := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (x 4 - x 1)]
      linarith
    have hlt_mul : a * ⟪x 3 - x 1, x 5 - x 1⟫ < a * ⟪x 5 - x 1, x 5 - x 1⟫ := by
      have hj' := mul_nonpos_of_nonneg_of_nonpos H.hs.le hj
      have hd' := congrArg (a * ·) hd
      linarith only [hj', hd', mul_pos h356 hYY]
    exact lt_of_mul_lt_mul_left hlt_mul H.ha.le
  rcases hDv.lt_or_eq with hj_lt | hj_eq
  · -- Case j < 0: view (-Y, -X, Z) on rim 051463.
    have eq1 : -(x 5 - x 1) = Y N 0 1 0 := by simp only [Y]; module
    have eq2 : -(x 4 - x 1) = Y N 1 0 0 := by simp only [Y]; module
    have eq3 : x 3 - x 1 = Y N 0 0 (-1) := by simp only [Y]; module
    have F1 := fun i => inner_N_Y L 0 1 0 i
    have F2 := fun i => inner_N_Y L 1 0 0 i
    have F3 := fun i => inner_N_Y L 0 0 (-1) i
    rw [← eq1] at F1; rw [← eq2] at F2; rw [← eq3] at F3
    have hZ6Y : ⟪x 3 - x 1, x 5 - x 1⟫ = ⟪x 6 - x 1, x 5 - x 1⟫ := by
      have : x 3 - x 1 = (x 3 - x 6) + (x 6 - x 1) := by module
      have := congrArg (fun w => ⟪w, x 5 - x 1⟫) this
      simp only [inner_add_left, hUY] at this; linarith
    have h03Y : ⟪x 3 - x 1, x 5 - x 1⟫ < ⟪x 0 - x 1, x 5 - x 1⟫ := by
      have e0 : x 0 - x 1 = (-a) • (x 4 - x 1) + b • (x 5 - x 1) + (x 3 - x 1) := by
        have ha' : N.a0 = -a := by linarith [L.ha]
        have hb' : N.b0 = b := by linarith [L.hb]
        have hh' : N.h0 = 1 := by linarith [L.hh, hh1]
        rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP, ha', hb', hh']; module
      have hd := congrArg (fun w => ⟪w, x 5 - x 1⟫) e0
      simp only [inner_add_left, real_inner_smul_left] at hd
      have : ⟪x 5 - x 1, a • (x 4 - x 1) - b • (x 5 - x 1)⟫ =
          a * ⟪x 4 - x 1, x 5 - x 1⟫ - b * ⟪x 5 - x 1, x 5 - x 1⟫ := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (x 4 - x 1)]
      linarith
    have hz4 : ⟪x 1, -(x 5 - x 1)⟫ < ⟪x 4, -(x 5 - x 1)⟫ ∨ ⟪x 6, -(x 5 - x 1)⟫ < ⟪x 4, -(x 5 - x 1)⟫ := by
      rcases lt_or_ge ⟪x 4 - x 1, x 5 - x 1⟫ 0 with hu | hu
      · left; simp only [inner_neg_right, inner_sub_left] at hu ⊢; linarith
      · right
        have h6_eq : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by
          rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
        have hd := congrArg (fun w => ⟪w, x 5 - x 1⟫) h6_eq
        simp only [inner_add_left, real_inner_smul_left] at hd
        have : ⟪x 4 - x 1, x 5 - x 1⟫ < ⟪x 6 - x 1, x 5 - x 1⟫ := by
          linarith only [hd, mul_pos H.ht hYY, mul_nonneg (sub_pos.2 hs1).le hu]
        simp only [inner_neg_right, inner_sub_left] at this ⊢; linarith
    refine hn (rim051463 N (q := -(x 5 - x 1)) (q2 := -(x 4 - x 1)) (q3 := x 3 - x 1)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [F1 0]; refine mul_pos hD ?_; simp [ffp, hk1, hh1]; linarith
    · rw [F1 1]; simp [ffp]
    · rw [F2 1]; refine mul_pos hD ?_; simp [ffp, hh1]
    · rw [F1 2]; simp [ffp, hh1, hk1]
    · rw [F2 2]; simp [ffp, hh1, hk1]
    · rw [F3 2]; refine mul_pos hD ?_; simp [ffp, hh1, hk1]; linarith
    · rw [F1 3]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]; linarith [H.ha]
    · rw [F1 4]; refine mul_pos hD ?_; simp [ffp, hk1]
    · rw [F1 5]; simp [ffp]
    · rw [F2 5]; simp [ffp]
    · rw [F3 5]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]
    · rw [F1 6]; refine mul_pos hD ?_; simp [ffp, hk1]; linarith [H.hc]
    · rw [F1 7]; refine mul_pos hD ?_; simp [ffp]; linarith
    · rw [F1 8]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]; linarith [H.hs]
    · simp only [inner_neg_right, inner_sub_left] at hYY ⊢; linarith
    · simp only [inner_neg_right, inner_sub_left] at hZ6Y hZY_lt ⊢; linarith
    · simp only [inner_neg_right, inner_sub_left] at h03Y ⊢; linarith
    · simp only [inner_neg_right, inner_sub_left] at hZ6Y ⊢; linarith
    · simp only [inner_neg_right, inner_sub_left] at hUX ⊢; linarith
    · exact hz4
  · -- Case j = 0: view (-v, Z - Y, Z) on rim 1235.
    set v : ℝ³ := a • (x 4 - x 1) - b • (x 5 - x 1) with hv
    have eq1 : -v = Y N a (-b) 0 := by rw [hv]; simp only [Y]; module
    have eq2 : x 3 - x 5 = Y N 0 1 (-1) := by simp only [Y]; module
    have eq3 : x 3 - x 1 = Y N 0 0 (-1) := by simp only [Y]; module
    have F1 := fun i => inner_N_Y L a (-b) 0 i
    have F2 := fun i => inner_N_Y L 0 1 (-1) i
    have F3 := fun i => inner_N_Y L 0 0 (-1) i
    rw [← eq1] at F1; rw [← eq2] at F2; rw [← eq3] at F3
    have hZ_eq : x 3 - x 1 = (x 3 - x 6) + s • (x 4 - x 1) + t • (x 5 - x 1) := by
      rw [N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
    have hA_eq : x 2 - x 1 = (-c) • (x 4 - x 1) + (-e) • (x 5 - x 1) + (x 3 - x 1) := by
      have hc' : N.a2 = -c := by linarith [L.hc]
      have he' : N.b2 = -e := by linarith [L.he]
      have hk' : N.h2 = 1 := by linarith [L.hk, hk1]
      rw [N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP, hc', he', hk']; module
    have hZv : 0 < ⟪x 3 - x 1, v⟫ := by
      have hd := congrArg (fun w => ⟪w, v⟫) hA_eq
      simp only [inner_add_left, real_inner_smul_left, hx2v, hj_eq] at hd
      have : ⟪x 3 - x 1, v⟫ = c * ⟪x 4 - x 1, v⟫ := by linarith
      rw [this]; exact mul_pos H.hc hPv
    have hs1bta : 0 < (s - 1) * b + t * a := by
      have := H.x0F7; rw [hh1] at this; linarith
    refine hn (rim1235 N (q := -v) (q2 := x 3 - x 5) (q3 := x 3 - x 1)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [F1 0]; refine mul_pos hD ?_; simp [ffp, hh1, hk1]; linarith
    · rw [F1 1]; refine mul_pos hD ?_; simp [ffp, hh1]; linarith [H.ha]
    · rw [F1 2]; simp [ffp, hh1, hk1]
    · rw [F2 2]; refine mul_pos hD ?_; simp [ffp, hh1, hk1]; linarith
    · rw [F1 3]; simp [ffp, hh1]; exact Or.inr (by ring)
    · rw [F2 3]; simp [ffp, hh1]
    · rw [F3 3]; refine mul_pos hD ?_; simp [ffp, hh1]; linarith [H.ha]
    · rw [F1 4]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp, hk1]; linarith [H.hb]
    · rw [F1 5]; simp [ffp]
    · rw [F2 5]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]
    · rw [F1 6]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp, hk1]; linarith
    · rw [F1 7]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]; linarith
    · rw [F1 8]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]; linarith
    · simp only [inner_neg_right, inner_sub_left] at hZv ⊢; linarith
    · simp only [inner_neg_right, inner_sub_left] at hj_eq ⊢; linarith
    · have hsub : ⟪x 5 - x 1, x 3 - x 5⟫ < 0 := by
        have : x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) := by module
        rw [this, inner_sub_right, real_inner_comm (x 3 - x 1) (x 5 - x 1)]
        linarith [hZY_lt]
      rw [inner_sub_left] at hsub
      linarith

/-- **Complete `h = k = 1` closure (`WallHK`)**: no `hUP` hypothesis required! -/
private theorem wallHK_lex (N : NF29 x) (hOB : OB6 x)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hh1 : h = 1) (hk1 : k = 1) (ht1 : t < 1)
    (hnnz : ⟪x 3 - x 6, x 4 - x 6⟫ ≠ 0 ∨ ⟪x 3 - x 6, x 5 - x 6⟫ ≠ 0 ∨ ⟪x 4 - x 6, x 5 - x 6⟫ ≠ 0) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  refine tieHK_lex N hOB L H hh1 hk1 ht1 hnnz (fun hs1 hsa hUY => ?_) |> hn
  by_contra hUX_ne
  exact hn (tieHK_gt_lex N hOB L H hh1 hk1 ht1 hs1 hsa hUY hUX_ne)

/-- `IsFirstOrderNopert` form of `wallHK_lex`. -/
theorem wallHK_false (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hh1 : h = 1) (hk1 : k = 1) (ht1 : t < 1)
    (hnnz : ⟪x 3 - x 6, x 4 - x 6⟫ ≠ 0 ∨ ⟪x 3 - x 6, x 5 - x 6⟫ ≠ 0 ∨ ⟪x 4 - x 6, x 5 - x 6⟫ ≠ 0) :
    False :=
  hN.2 (Minimality.Gen.lexAny_hasInwardMotion _ N.inj (wallHK_lex N hOB L H hh1 hk1 ht1 hnnz))

/-- **`h < k` where the facets 1456 and 023 meet on the main side.** -/
theorem hk_lt (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N)
    (hq : -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) ≤ 0) : N.h0 < N.h2 := by
  have H := cvx_of N hD.ha2 hD.hb0
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hnnz : ⟪x 3 - x 6, x 4 - x 6⟫ ≠ 0 ∨ ⟪x 3 - x 6, x 5 - x 6⟫ ≠ 0 ∨ ⟪x 4 - x 6, x 5 - x 6⟫ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hD.hZ hall
  rcases h1.lt_or_eq with h1 | h1
  · by_contra! hk
    have k1 := mul_le_mul_of_nonneg_left (sub_le_sub_left hk 1) H.ha.le
    have hac : -N.a0 ≤ -N.a2 := le_of_mul_le_mul_right (by linarith) (sub_pos.2 h1)
    linarith [H.x0F4, mul_le_mul_of_nonneg_right hk H.ha.le, mul_le_mul_of_nonneg_left hac H.hh.le]
  · rw [h1] at hq ⊢
    refine lt_of_le_of_ne ?_ fun hk => wallHK_false N hN hD.hOB L H h1 hk.symm (t_lt_one N hN hD) hnnz
    have := nonpos_of_mul_nonpos_right (by linarith : -N.a0 * (1 - N.h2) ≤ 0) H.ha
    linarith

end Minimality.H29.WallHKClose
