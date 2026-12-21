module

public import Minimality.Type29OrdStrict

/-!
# Type 29: `356` tie `(1 - t) * (1 + c) + s * e = s * k` (`HT479a`)

Proves that for any `NF29 x` with `OB6 x`, `¬ LexAny29`, `k * a < h * (1 + c)` (the negation of
`WallH4N`), and the exact `356` tie `(1 - t) * (1 + c) + s * e = s * k` (with the standard
chamber / `Cvx` positivity hypotheses `0 < b, h, c, e, k`, `0 < g = 1 + c - k`, `h < a`,
`1 < s`, `0 < t < 1`, `(s - 1) * e < t * g`, `0 < (1 - t) * a + s * (1 - b - h)`), we get `False`
via a single 3-level lex view on rim `1 - 4 - 3 - 5`:

* Primary direction:   `Y = -((1 + c) • (x 4 - x 1) + e • (x 5 - x 1) - k • (x 3 - x 1))`
  (`v = (1 + c, e, -k)` in `ffp` coords; geometrically `x 2 - x 4`)
* Secondary tilt:      `T = x 6 - x 5` (`vt = (-s, 1 - t, 0)` in `ffp` coords)
* Tertiary tilt:       `W = x 1 - x 5` (`vw = (0, 1, 0)` in `ffp` coords)
* Upper facets:        `{0, 1, 2, 3, 4, 6}` (`012, 015, 023, 035, 124, 234`)
* Lower facets:        `{5, 7, 8}` (`1456, 346, 356`)
* Exact 4-cycle rim:   `1 - 4 - 3 - 5`

In the `OB6` corner basis `(U, B, C) = (x 3 - x 6, x 4 - x 6, x 5 - x 6)`, the tie eliminates `B`:
`S • Y = (k * S) • U + Y2 • C`, where `S = s + t - 1 > 0` and `Y2 = t * g - (s - 1) * e > 0`.
Hence `⟪B, Y⟫ ≤ 0` immediately from `OB6`. Both weak failure orders on `1 - 4 - 3 - 5` fail:
* Case B (`1, 3 ≤ 4, 5`): `0 < t * (S * ⟪Y, Y⟫) ≤ (t * k * S - (1 - t) * Y2) * ⟪B, Y⟫ = S * e * ⟪B, Y⟫ ≤ 0`.
* Case A (`4, 5 ≤ 1, 3`): `z4 ≤ z1` and `z5 ≤ z1` force `⟪B, Y⟫ ≥ 0`, hence `⟪B, Y⟫ = 0`,
  `⟪U, B⟫ = 0`, `⟪B, C⟫ = 0`, and `z4 = z1` at level 1. Then `key_tilt` requires `⟪x 4 - x 1, T⟫ ≤ 0`,
  contradicting `S * ⟪x 4 - x 1, -C⟫ = (1 - t) * ⟪B, C⟫ + t * ⟪C, C⟫ = t * ⟪C, C⟫ > 0`.

No `sorry`, no `native_decide`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG
open Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.Tie356
open Minimality.H29.Edge34 Minimality.EdgeTie Minimality.SVC Minimality.SVCC Minimality.LexCell

section geom
variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

private lemma inner_N_neg (N : NF29 x) (L : Lt N a b h c e k s t) (v0 v1 v2 : ℝ) (i : Fin 9) :
    ⟪(s0x_fac29 N.facets).N i, -(v0 • (x 4 - x 1) + v1 • (x 5 - x 1) + v2 • (x 3 - x 1))⟫ =
      N.D ^ 2 * ffp a b h c e k s t v0 v1 v2 i := by
  have hY : -(v0 • (x 4 - x 1) + v1 • (x 5 - x 1) + v2 • (x 3 - x 1)) = Y N v0 v1 v2 := by
    simp only [Y]
  rw [hY]
  have hY' : Y N v0 v1 v2 = (-v0) • (x 4 - x 1) + (-v1) • (x 5 - x 1) + (-v2) • (x 3 - x 1) := by
    simp only [Y]; module
  rw [hY', inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, facing_eq, facing_eq, facing_eq]
  have ha' : N.a0 = -a := by linarith [L.ha]
  have hb' : N.b0 = b := L.hb.symm
  have hh' : N.h0 = h := L.hh.symm
  have hc' : N.a2 = -c := by linarith [L.hc]
  have he' : N.b2 = -e := by linarith [L.he]
  have hk' : N.h2 = k := L.hk.symm
  have hs' : N.s = s := L.hs.symm
  have ht' : N.t = t := L.ht.symm
  fin_cases i
  · simp [slk_012, ffp, ha', hb', hh', hc', he', hk']; ring
  · simp [slk_015, ffp, ha', hh', hc', hk']; ring
  · simp [slk_023, ffp, ha', hb', hh', hc', he', hk']; ring
  · simp [slk_035, ffp, ha', hb', hh', hc', he', hk']; ring
  · simp [slk_124, ffp, hb', hh', he', hk']; ring
  · simp [slk_1456, ffp, hh', hk']; ring
  · simp [slk_234, ffp, ha', hb', hh', hc', he', hk']; ring
  · simp [slk_346, ffp, ha', hb', hh', hc', he', hk', hs', ht']; ring
  · simp [slk_356, ffp, ha', hb', hh', hc', he', hk', hs', ht']; ring

/-- **HT479a**: On the exact `356` tie `(1 - t) * (1 + c) + s * e = s * k`, `h * (1 + c) ≤ k * a`
    holds under `OB6` and `¬ LexAny29` (removing the tie exception from `WallH4N`). -/
theorem tie356_h4_le (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (hOB : OB6 x)
    (L : Lt N a b h c e k s t)
    (hb : 0 < b) (hh : 0 < h) (hc : 0 < c) (he : 0 < e) (hk : 0 < k)
    (hg : 0 < 1 + c - k) (hha : h < a)
    (hs1 : 1 < s) (ht0 : 0 < t) (ht1 : t < 1)
    (htg : (s - 1) * e < t * (1 + c - k))
    (hx0F8 : 0 < (1 - t) * a + s * (1 - b - h))
    (htie : (1 - t) * (1 + c) + s * e = s * k) :
    h * (1 + c) ≤ k * a := by
  by_contra hlt
  push Not at hlt
  set g : ℝ := 1 + c - k with hg_def
  set n : ℝ := 1 - b - h with hn_def
  set S : ℝ := s + t - 1 with hS_def
  set Y2 : ℝ := t * g - (s - 1) * e with hY2_def
  set X : ℝ³ := x 4 - x 1 with hX_def
  set Yv : ℝ³ := x 5 - x 1 with hYv_def
  set Zv : ℝ³ := x 3 - x 1 with hZv_def
  set U : ℝ³ := x 3 - x 6 with hU_def
  set B : ℝ³ := x 4 - x 6 with hB_def
  set C : ℝ³ := x 5 - x 6 with hC_def
  set Y : ℝ³ := -((1 + c) • X + e • Yv + (-k) • Zv) with hY_def
  set T : ℝ³ := -((-s) • X + (1 - t) • Yv + (0 : ℝ) • Zv) with hT_def
  set W : ℝ³ := -((0 : ℝ) • X + (1 : ℝ) • Yv + (0 : ℝ) • Zv) with hW_def
  have hD2 : 0 < N.D ^ 2 := stageG_D2pos N
  have hS : 0 < S := by dsimp only [S]; linarith only [hs1, ht0]
  have hs : 0 < s := by linarith only [hs1]
  have hY2 : 0 < Y2 := by dsimp only [Y2]; linarith only [htg]
  have h1c : 0 < 1 + c := by linarith only [hc]
  have hH : 0 < k * b + h * e := add_pos (mul_pos hk hb) (mul_pos hh he)
  -- Facet evaluations
  have hff : ∀ i : Fin 9, ⟪(s0x_fac29 N.facets).N i, Y⟫ = N.D ^ 2 * ffp a b h c e k s t (1 + c) e (-k) i := by
    intro i; rw [hY_def]; exact inner_N_neg N L (1 + c) e (-k) i
  have hft : ∀ i : Fin 9, ⟪(s0x_fac29 N.facets).N i, T⟫ = N.D ^ 2 * ffp a b h c e k s t (-s) (1 - t) 0 i := by
    intro i; rw [hT_def]; exact inner_N_neg N L (-s) (1 - t) 0 i
  have hfw : ∀ i : Fin 9, ⟪(s0x_fac29 N.facets).N i, W⟫ = N.D ^ 2 * ffp a b h c e k s t 0 1 0 i := by
    intro i; rw [hW_def]; exact inner_N_neg N L 0 1 0 i
  -- Facet signs for (Y, T, W) partitioning into U = {0,1,2,3,4,6} and Dn = {5,7,8} (rim 1-4-3-5)
  have hU_fac : ∀ i ∈ ({0, 1, 2, 3, 4, 6} : Finset (Fin 9)),
      0 < ⟪(s0x_fac29 N.facets).N i, Y⟫ ∨
      ⟪(s0x_fac29 N.facets).N i, Y⟫ = 0 ∧
        (0 < ⟪(s0x_fac29 N.facets).N i, T⟫ ∨
         ⟪(s0x_fac29 N.facets).N i, T⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N i, W⟫) := by
    intro i hi
    rw [hff i, hft i, hfw i]
    fin_cases i <;> simp at hi
    · left; refine mul_pos hD2 ?_
      simp [ffp]; linarith only [hH, mul_pos (mul_pos hc hh) he, mul_pos (mul_pos hc hk) he]
    · left; refine mul_pos hD2 ?_
      simp [ffp]; linarith only [hlt]
    · left; refine mul_pos hD2 ?_
      have h2 : ffp a b h c e k s t (1 + c) e (-k) 2 = b * g + e * (1 + a - h) := by
        simp [ffp, g]; ring
      change 0 < ffp a b h c e k s t (1 + c) e (-k) 2
      rw [h2]; exact add_pos (mul_pos hb hg) (mul_pos he (by linarith only [hha]))
    · left; refine mul_pos hD2 ?_
      have h3 : s * ffp a b h c e k s t (1 + c) e (-k) 3 = (1 + c) * ((1 - t) * a + s * n) := by
        simp [ffp, n]
        linear_combination -a * htie
      change 0 < ffp a b h c e k s t (1 + c) e (-k) 3
      exact pos_of_mul_pos_right (by rw [h3]; exact mul_pos h1c hx0F8) hs.le
    · right; refine ⟨by simp [ffp]; exact Or.inr (by ring), Or.inl ?_⟩
      refine mul_pos hD2 ?_; simp [ffp]; exact mul_pos (sub_pos.2 ht1) hk
    · right; refine ⟨by simp [ffp]; exact Or.inr (by ring), Or.inl ?_⟩
      refine mul_pos hD2 ?_
      have h6 : ffp a b h c e k s t (-s) (1 - t) 0 6 = s * e + (1 - t) * g := by
        simp [ffp, g]
      change 0 < ffp a b h c e k s t (-s) (1 - t) 0 6
      rw [h6]; exact add_pos (mul_pos hs he) (mul_pos (sub_pos.2 ht1) hg)
  have hDn_fac : ∀ i ∈ ({5, 7, 8} : Finset (Fin 9)),
      0 < -⟪(s0x_fac29 N.facets).N i, Y⟫ ∨
      -⟪(s0x_fac29 N.facets).N i, Y⟫ = 0 ∧
        (0 < -⟪(s0x_fac29 N.facets).N i, T⟫ ∨
         -⟪(s0x_fac29 N.facets).N i, T⟫ = 0 ∧ 0 < -⟪(s0x_fac29 N.facets).N i, W⟫) := by
    intro i hi
    rw [hff i, hft i, hfw i]
    fin_cases i <;> simp at hi
    · left; refine neg_pos.2 (mul_neg_of_pos_of_neg hD2 ?_); simp [ffp]; exact hk
    · left; refine neg_pos.2 (mul_neg_of_pos_of_neg hD2 ?_)
      have h7 : ffp a b h c e k s t (1 + c) e (-k) 7 = -Y2 := by simp [ffp, Y2, g]; ring
      change ffp a b h c e k s t (1 + c) e (-k) 7 < 0
      rw [h7]; linarith only [hY2]
    · right; refine ⟨by simp [ffp]; exact Or.inr (by linear_combination -htie),
        Or.inr ⟨by simp [ffp]; exact Or.inr (by ring), ?_⟩⟩
      refine neg_pos.2 (mul_neg_of_pos_of_neg hD2 ?_); simp [ffp]; exact hs
  -- Extract a 4-point depth obstruction on rim 1-4-3-5
  obtain ⟨i, j, l, r', hij, hjl, hlr, hr4, hcl⟩ := exists_sep (s0x_fac29 N.facets) hn (k := 4) (by norm_num)
    (c := (![1, 4, 3, 5] : ZMod 4 → Fin 7))
    (by have h : Function.Injective (![1, 4, 3, 5] : Fin 4 → Fin 7) := by decide
        exact h)
    (U := {0, 1, 2, 3, 4, 6}) (Dn := {5, 7, 8})
    (by unfold S0xCycUD; decide) Y T W hU_fac hDn_fac
  -- Coordinate identities in the OB6 corner basis (U, B, C)
  have hx6 : x 6 - x 1 = s • X + t • Yv := by
    rw [hX_def, hYv_def, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]
    rw [← L.hs, ← L.ht]; module
  have hB_eq : B = (1 - s) • X - t • Yv := by
    rw [hB_def, show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by module, hx6, ← hX_def]; module
  have hC_eq : C = (-s) • X + (1 - t) • Yv := by
    rw [hC_def, show x 5 - x 6 = (x 5 - x 1) - (x 6 - x 1) by module, hx6, ← hYv_def]; module
  have hT_eq : T = -C := by rw [hT_def, hC_eq]; module
  have hSX : S • X = (t - 1) • B - t • C := by
    rw [hB_eq, hC_eq, hS_def]; module
  have hSYv : S • Yv = (-s) • B + (s - 1) • C := by
    rw [hB_eq, hC_eq, hS_def]; module
  have hZv_eq : Zv = U + s • X + t • Yv := by
    rw [hZv_def, hU_def, show x 3 - x 1 = (x 3 - x 6) + (x 6 - x 1) by module, hx6]; module
  -- Key 356-tie elimination: the B coefficient of S • Y vanishes identically!
  have hSY : S • Y = (k * S) • U + Y2 • C := by
    have h1 : Y = k • U + (k * s - 1 - c) • X + (k * t - e) • Yv := by
      rw [hY_def, hZv_eq]; module
    have hcoefB : (k * s - 1 - c) * (t - 1) + (k * t - e) * (-s) = 0 := by
      linear_combination htie
    have hcoefC : (k * s - 1 - c) * (-t) + (k * t - e) * (s - 1) = Y2 := by
      dsimp only [Y2, g]; ring
    calc S • Y = (k * S) • U + (k * s - 1 - c) • (S • X) + (k * t - e) • (S • Yv) := by
          rw [h1]; module
      _ = (k * S) • U + ((k * s - 1 - c) * (t - 1) + (k * t - e) * (-s)) • B +
            ((k * s - 1 - c) * (-t) + (k * t - e) * (s - 1)) • C := by
          rw [hSX, hSYv]; module
      _ = (k * S) • U + Y2 • C := by rw [hcoefB, hcoefC]; module
  -- Positivity of Y and C
  have hY_ne : Y ≠ 0 := by
    intro h0
    have h4 := hff 0
    rw [h0, inner_zero_right] at h4
    have hpos : 0 < N.D ^ 2 * ffp a b h c e k s t (1 + c) e (-k) 0 := by
      refine mul_pos hD2 ?_
      have : ffp a b h c e k s t (1 + c) e (-k) 0 = k * b + h * e := by simp [ffp]; ring
      rw [this]; exact hH
    linarith only [h4, hpos]
  have hC_ne : C ≠ 0 := by
    intro h0
    have h4 := hft 4
    rw [hT_eq, h0, neg_zero, inner_zero_right] at h4
    have hpos : 0 < N.D ^ 2 * ffp a b h c e k s t (-s) (1 - t) 0 4 := by
      refine mul_pos hD2 ?_; simp [ffp]; exact mul_pos (sub_pos.2 ht1) hk
    linarith only [h4, hpos]
  have hkS : 0 < k * S := mul_pos hk hS
  have hYY : 0 < S * ⟪Y, Y⟫ := mul_pos hS (real_inner_self_pos.2 hY_ne)
  have hYY_eq : S * ⟪Y, Y⟫ = k * S * ⟪U, Y⟫ + Y2 * ⟪C, Y⟫ := by
    rw [← real_inner_smul_left, hSY, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hSBY_eq : S * ⟪B, Y⟫ = k * S * ⟪U, B⟫ + Y2 * ⟪B, C⟫ := by
    rw [← real_inner_smul_right, hSY, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm B U]
  have hBY_le : ⟪B, Y⟫ ≤ 0 := by
    have hle : k * S * ⟪U, B⟫ + Y2 * ⟪B, C⟫ ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos hkS.le hOB.1)
        (mul_nonpos_of_nonneg_of_nonpos hY2.le hOB.2.2)
    exact nonpos_of_mul_nonpos_right (by rw [hSBY_eq]; exact hle) hS
  -- Translate depth differences on rim 1-4-3-5
  have h_41 : S * (⟪x 4, Y⟫ - ⟪x 1, Y⟫) = (t - 1) * ⟪B, Y⟫ - t * ⟪C, Y⟫ := by
    rw [← inner_sub_left, ← hX_def, ← real_inner_smul_left, hSX, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left]
  have h_51 : S * (⟪x 5, Y⟫ - ⟪x 1, Y⟫) = -s * ⟪B, Y⟫ + (s - 1) * ⟪C, Y⟫ := by
    rw [← inner_sub_left, ← hYv_def, ← real_inner_smul_left, hSYv, inner_add_left,
      real_inner_smul_left, real_inner_smul_left]
  have h_43 : ⟪x 4, Y⟫ - ⟪x 3, Y⟫ = ⟪B, Y⟫ - ⟪U, Y⟫ := by
    rw [← inner_sub_left, ← inner_sub_left, hB_def, hU_def]; congr 1; module
  -- Case A: 4, 5 ≤ 1, 3 (with tilt T = -C when z4 = z1)
  have no_caseA : ⟪x 4, Y⟫ ≤ ⟪x 1, Y⟫ → ⟪x 5, Y⟫ ≤ ⟪x 1, Y⟫ →
      (⟪x 4, Y⟫ = ⟪x 1, Y⟫ → ⟪x 4, T⟫ ≤ ⟪x 1, T⟫) → False := by
    intro h41 h51 h41t
    have h41_le : (t - 1) * ⟪B, Y⟫ - t * ⟪C, Y⟫ ≤ 0 := by
      rw [← h_41]; exact mul_nonpos_of_nonneg_of_nonpos hS.le (sub_nonpos.2 h41)
    have h51_le : -s * ⟪B, Y⟫ + (s - 1) * ⟪C, Y⟫ ≤ 0 := by
      rw [← h_51]; exact mul_nonpos_of_nonneg_of_nonpos hS.le (sub_nonpos.2 h51)
    have hBY_ge : 0 ≤ ⟪B, Y⟫ := by
      have h1 : (s - 1) * ((t - 1) * ⟪B, Y⟫ - t * ⟪C, Y⟫) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 hs1).le h41_le
      have h2 : t * (-s * ⟪B, Y⟫ + (s - 1) * ⟪C, Y⟫) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht0.le h51_le
      have h3 : S * ⟪B, Y⟫ ≥ 0 := by dsimp only [S]; linarith only [h1, h2]
      exact nonneg_of_mul_nonneg_right h3 hS
    have hBY0 : ⟪B, Y⟫ = 0 := le_antisymm hBY_le hBY_ge
    have hCY0 : ⟪C, Y⟫ = 0 := by
      rw [hBY0] at h41_le h51_le
      have h1 : 0 ≤ ⟪C, Y⟫ := nonneg_of_mul_nonneg_right (by linarith only [h41_le]) ht0
      have h2 : ⟪C, Y⟫ ≤ 0 := nonpos_of_mul_nonpos_right (by linarith only [h51_le]) (sub_pos.2 hs1)
      exact le_antisymm h2 h1
    have hBC0 : ⟪B, C⟫ = 0 := by
      have hsum : k * S * ⟪U, B⟫ + Y2 * ⟪B, C⟫ = 0 := by rw [← hSBY_eq, hBY0, mul_zero]
      have h1 : k * S * ⟪U, B⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hkS.le hOB.1
      have h2 : Y2 * ⟪B, C⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hY2.le hOB.2.2
      exact (mul_eq_zero.1 (by linarith only [hsum, h1, h2])).resolve_left hY2.ne'
    have hz41_eq : ⟪x 4, Y⟫ = ⟪x 1, Y⟫ := by
      have : S * (⟪x 4, Y⟫ - ⟪x 1, Y⟫) = 0 := by rw [h_41, hBY0, hCY0]; ring
      linarith only [(mul_eq_zero.1 this).resolve_left hS.ne']
    have hXT_le : ⟪X, T⟫ ≤ 0 := by
      rw [hX_def, inner_sub_left]; linarith only [h41t hz41_eq]
    have hSXT : S * ⟪X, T⟫ = t * ⟪C, C⟫ := by
      rw [hT_eq, ← real_inner_smul_left, hSX, inner_neg_right, inner_sub_left,
        real_inner_smul_left, real_inner_smul_left, hBC0]
      ring
    have hCC : 0 < t * ⟪C, C⟫ := mul_pos ht0 (real_inner_self_pos.2 hC_ne)
    have hle0 : S * ⟪X, T⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hS.le hXT_le
    linarith only [hSXT, hCC, hle0]
  -- Case B: 1, 3 ≤ 4, 5 (primary level alone suffices!)
  have no_caseB : ⟪x 1, Y⟫ ≤ ⟪x 4, Y⟫ → ⟪x 3, Y⟫ ≤ ⟪x 4, Y⟫ → False := by
    intro h14 h34
    have hUY_le : ⟪U, Y⟫ ≤ ⟪B, Y⟫ := by linarith only [h_43, h34]
    have htc_le : t * ⟪C, Y⟫ ≤ (t - 1) * ⟪B, Y⟫ := by
      have h1 : 0 ≤ (t - 1) * ⟪B, Y⟫ - t * ⟪C, Y⟫ := by
        rw [← h_41]; exact mul_nonneg hS.le (sub_nonneg.2 h14)
      linarith only [h1]
    have hcoef : t * k * S - (1 - t) * Y2 = S * e := by
      dsimp only [S, Y2, g]; linear_combination -t * htie
    have hpos : 0 < t * (S * ⟪Y, Y⟫) := mul_pos ht0 hYY
    have hupper : t * (S * ⟪Y, Y⟫) ≤ (t * k * S - (1 - t) * Y2) * ⟪B, Y⟫ := by
      rw [hYY_eq]
      have h1 : t * k * S * ⟪U, Y⟫ ≤ t * k * S * ⟪B, Y⟫ :=
        mul_le_mul_of_nonneg_left hUY_le (mul_pos (mul_pos ht0 hk) hS).le
      have h2 : Y2 * (t * ⟪C, Y⟫) ≤ Y2 * ((t - 1) * ⟪B, Y⟫) :=
        mul_le_mul_of_nonneg_left htc_le hY2.le
      linarith only [h1, h2]
    rw [hcoef] at hupper
    have hnonpos : S * e * ⟪B, Y⟫ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hS he).le hBY_le
    linarith only [hpos, hupper, hnonpos]
  -- Dispatch the 4-cycle separator
  have hi0 : i = 0 := by omega
  have hj1 : j = 1 := by omega
  have hl2 : l = 2 := by omega
  have hr3' : r' = 3 := by omega
  subst hi0 hj1 hl2 hr3'
  rcases hcl with hcl | hcl
  · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hcl
    have h1 := key_base m1; have h2 := key_base m2; have h3 := key_base m3; have h4 := key_base m4
    simp at h1 h2 h3 h4
    exact no_caseA (by linarith) (by linarith) (fun heq => by
      have := key_tilt m1 (by simp; linarith)
      simp at this; linarith)
  · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hcl
    have h1 := key_base m1; have h2 := key_base m2; have h3 := key_base m3; have h4 := key_base m4
    simp at h1 h2 h3 h4
    exact no_caseB (by linarith) (by linarith)

end geom

section wall
open Finset
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.TieKC Minimality.H29.WallOrd Minimality.H29.WallM Minimality.H29.WallH4 Minimality.H29.WallU Minimality.H29.WallFar Minimality.H29.WallCK Minimality.H29.TieHK Minimality.H29.Coverage2 Minimality.H29.PlanarEC Minimality.H29.SlideReduce Minimality.H29.PlanarS
open Minimality.H29.WallE01 Minimality.H29.TieD1 Minimality.H29.OrdStrict
variable {x : Fin 7 → ℝ³}

/-- **Wall H4 without the 356 tie** (12-20; view and Lean by Hydrogen, HT479a): `h (1 + c) ≤ k a` on the main side off `t c = s e`
only. -/
def WallH4SN (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → N.t * -N.a2 ≠ N.s * -N.b2 →
    N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0

theorem wallH4S_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (hA : ChamberHA.WallHAN N) (h4 : WallH4N N) : WallH4SN N := by
  intro hs hq hJ htie
  by_cases h356 : (1 - N.t) * (1 + -N.a2) + N.s * -N.b2 = N.s * N.h2
  · have H := cvx_of N hD.ha2 hD.hb0
    have h1 := Minimality.SlabH0.h0_le_one N hN hD
    have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
    have hha := hA.ha (by linarith) hhk
    exact tie356_h4_le N (fun h => hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj h)) hD.hOB ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      H.hb H.hh H.hc H.he H.hk (by nlinarith [H.x2F7, H.ht, H.he, hs]) hha hs H.ht ht (by linarith [H.x2F7]) (by linarith [H.x0F8]) h356
  · exact h4 hs hq hJ htie h356

/-- The open statement `OrdStrict.StageGOpen29Q51` with one more hypothesis, the wall `WallH4SN`. -/
def StageGOpen29Q52 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ MoveRegion.RegionMoveN N → ¬ PlanarRegion.RegionPlanarN N → WallKCN N → WallOrdN N → TieS1c.WallQ1N N → WallM.WallMN N → WallH4.WallH4N N → WallU.WallUN N → WallFar.WallFarN N → WallCK.WallCKN N → WallHKN x N → Coverage2.WallK2N N → PlanarEC.WallECN N → SlideReduce.WallSPN N → PlanarS.WallSZN N → WallE01.WallE01N N → TieD1.WallD1N N → OrdStrict.WallOrdSN N → WallH4SN N → False

theorem stageGOpen29Q51_of_Q52 (hQ : StageGOpen29Q52) : OrdStrict.StageGOpen29Q51 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2 hWEC hWSP hWSZ hWE01 hWD1 hWOS
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2 hWEC hWSP hWSZ hWE01 hWD1 hWOS
    (wallH4S_of N hI hD ht hWA hWH4)

end wall

end Minimality.H29.Tie356
