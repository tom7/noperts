module

public import Minimality.Type29WallE01

/-!
# Type 29: `d = 1` tie (`g * n ≥ a * e`, `k < 1`) (`HT475a`)

Proves that for any `NF29 x` with `OB6 x`, `IsNopert`, `k < 1`, `h ≤ 1`, `1 < s`, `t < 1`,
`t * g > (s - 1) * e`, `0 < g = 1 + c - k`, and `g * n ≥ a * e` (including the exact tie
`d = 1`, i.e., `g * n = a * e`), we get `False` via a single lex view:

* Primary direction: `Y = -(g • (x 4 - x 1) + e • (x 5 - x 1))` (`v = (g, e, 0)` in `ffp` coords)
* Secondary tilt: `T = x 3 - x 1` (`vt = (0, 0, -1)` in `ffp` coords)
* Tertiary tilt: `W = 0`
* Upper facets: `{0, 1, 2, 3, 4, 6}` (`012, 015, 023, 035, 124, 234`)
* Lower facets: `{5, 7, 8}` (`1456, 346, 356`)
* Exact 4-cycle rim: `1 - 4 - 3 - 5`

In the `OB6` corner basis `(U, B, C) = (x 3 - x 6, x 4 - x 6, x 5 - x 6)`:
`S • Y = cB • B + cC • C` with `S = s + t - 1 > 0`, `cB = (1 - t) g + s e > 0`,
`cC = t g - (s - 1) e > 0`. Both weak failure orders on `1 - 4 - 3 - 5` immediately
contradict `0 < ⟪Y, Y⟫`:
* `4, 5 ≤ 1, 3`: `⟪B, Y⟫ ≤ ⟪U, Y⟫ ≤ 0` and `⟪C, Y⟫ ≤ ⟪U, Y⟫ ≤ 0` ⇒ `⟪Y, Y⟫ ≤ 0`.
* `1, 3 ≤ 4, 5`: `(1 - t) ⟪B, Y⟫ + t ⟪C, Y⟫ ≤ 0` and `s ⟪B, Y⟫ ≤ (s - 1) ⟪C, Y⟫`
  together with `0 < cB ⟪B, Y⟫ + cC ⟪C, Y⟫` give `S e ⟪C, Y⟫ < 0` ⇒ `⟪C, Y⟫ < 0`
  ⇒ `⟪B, Y⟫ < 0` ⇒ `⟪Y, Y⟫ < 0`.

No `sorry`, no `native_decide`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG
open Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.TieD1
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

/-- **HT475a**: `g * n ≥ a * e` (including the exact tie `d = 1`, `g * n = a * e`) with `k < 1`
    is impossible under `OB6` and `¬ LexAny29`. -/
theorem tieD1_contra (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (hOB : OB6 x)
    (L : Lt N a b h c e k s t)
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (he : 0 < e) (hk : 0 < k)
    (hK : 0 < k * a - h * c) (hH : 0 < k * b + h * e)
    (hg : 0 < 1 + c - k) (hk1 : k < 1) (hh1 : h ≤ 1)
    (hs1 : 1 < s) (ht0 : 0 < t) (ht1 : t < 1)
    (htg : (s - 1) * e < t * (1 + c - k))
    (hd1 : a * e ≤ (1 + c - k) * (1 - b - h)) :
    False := by
  set g : ℝ := 1 + c - k with hg_def
  set n : ℝ := 1 - b - h with hn_def
  set S : ℝ := s + t - 1 with hS_def
  set X : ℝ³ := x 4 - x 1 with hX_def
  set Yv : ℝ³ := x 5 - x 1 with hYv_def
  set Zv : ℝ³ := x 3 - x 1 with hZv_def
  set U : ℝ³ := x 3 - x 6 with hU_def
  set B : ℝ³ := x 4 - x 6 with hB_def
  set C : ℝ³ := x 5 - x 6 with hC_def
  set Y : ℝ³ := -(g • X + e • Yv) with hY_def
  have hY_eq : Y = -(g • X + e • Yv + (0 : ℝ) • Zv) := by simp [hY_def]
  have hT_eq : Zv = -((0 : ℝ) • X + (0 : ℝ) • Yv + (-1 : ℝ) • Zv) := by module
  have hD2 : 0 < N.D ^ 2 := stageG_D2pos N
  have hS : 0 < S := by dsimp only [S]; linarith only [hs1, ht0]
  have hs : 0 < s := by linarith only [hs1]
  have hg_pos : 0 < g := hg
  -- Facet signs for (Y, Zv, 0) partitioning into U = {0,1,2,3,4,6} and Dn = {5,7,8} (rim 1-4-3-5)
  have hff : ∀ i : Fin 9, ⟪(s0x_fac29 N.facets).N i, Y⟫ = N.D ^ 2 * ffp a b h c e k s t g e 0 i := by
    intro i; rw [hY_eq]; exact inner_N_neg N L g e 0 i
  have hft : ∀ i : Fin 9, ⟪(s0x_fac29 N.facets).N i, Zv⟫ = N.D ^ 2 * ffp a b h c e k s t 0 0 (-1) i := by
    intro i; rw [hT_eq]; exact inner_N_neg N L 0 0 (-1) i
  have hU_fac : ∀ i ∈ ({0, 1, 2, 3, 4, 6} : Finset (Fin 9)),
      0 < ⟪(s0x_fac29 N.facets).N i, Y⟫ ∨
      ⟪(s0x_fac29 N.facets).N i, Y⟫ = 0 ∧
        (0 < ⟪(s0x_fac29 N.facets).N i, Zv⟫ ∨
         ⟪(s0x_fac29 N.facets).N i, Zv⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N i, (0 : ℝ³)⟫) := by
    intro i hi
    rw [hff i, hft i]
    fin_cases i <;> simp at hi
    · left; refine mul_pos hD2 ?_; simp [ffp]; nlinarith only [hg_pos, hH, he, hK]
    · left; refine mul_pos hD2 ?_; simp [ffp]; nlinarith only [hg_pos, hh]
    · left; refine mul_pos hD2 ?_; simp [ffp]
      have : g * (b * (1 - k) + e * (1 - h)) + e * (-(c * (1 - h)) + a * (1 - k)) =
          (1 - k) * (g * b + e * (a + 1 - h)) := by dsimp only [g]; ring
      rw [this]
      exact mul_pos (sub_pos.2 hk1) (add_pos (mul_pos hg_pos hb) (mul_pos he (by linarith only [ha, hh1])))
    · have hnn : 0 ≤ ffp a b h c e k s t g e 0 3 := by simp [ffp]; linarith only [hd1]
      rcases hnn.lt_or_eq with hlt | heq
      · left; exact mul_pos hD2 hlt
      · right; refine ⟨by simp; exact Or.inr heq.symm, Or.inl ?_⟩
        refine mul_pos hD2 ?_; simp [ffp]; linarith only [ha]
    · left; refine mul_pos hD2 ?_; simp [ffp]; nlinarith only [he, hk]
    · right; refine ⟨by simp [ffp, g]; exact Or.inr (by ring), Or.inl ?_⟩
      refine mul_pos hD2 ?_; simp [ffp]; linarith only [he]
  have hDn_fac : ∀ i ∈ ({5, 7, 8} : Finset (Fin 9)),
      0 < -⟪(s0x_fac29 N.facets).N i, Y⟫ ∨
      -⟪(s0x_fac29 N.facets).N i, Y⟫ = 0 ∧
        (0 < -⟪(s0x_fac29 N.facets).N i, Zv⟫ ∨
         -⟪(s0x_fac29 N.facets).N i, Zv⟫ = 0 ∧ 0 < -⟪(s0x_fac29 N.facets).N i, (0 : ℝ³)⟫) := by
    intro i hi
    rw [hff i, hft i]
    fin_cases i <;> simp at hi
    · right; refine ⟨by simp [ffp], Or.inl ?_⟩
      simp [ffp]; exact hD2
    · left; refine neg_pos.2 (mul_neg_of_pos_of_neg hD2 ?_); simp [ffp]; linarith only [htg]
    · left; refine neg_pos.2 (mul_neg_of_pos_of_neg hD2 ?_)
      simp [ffp]; nlinarith only [ht1, hg_pos, hs, he]
  -- Extract a 4-point depth obstruction on rim 1-4-3-5
  obtain ⟨i, j, l, r', hij, hjl, hlr, hr4, hc⟩ := exists_sep (s0x_fac29 N.facets) hn (k := 4) (by norm_num)
    (c := (![1, 4, 3, 5] : ZMod 4 → Fin 7))
    (by have h : Function.Injective (![1, 4, 3, 5] : Fin 4 → Fin 7) := by decide
        exact h)
    (U := {0, 1, 2, 3, 4, 6}) (Dn := {5, 7, 8})
    (by unfold S0xCycUD; decide) Y Zv 0 hU_fac hDn_fac
  -- Coordinate identities in the OB6 corner basis (U, B, C)
  have hx6 : x 6 - x 1 = s • X + t • Yv := by
    rw [hX_def, hYv_def, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]
    rw [← L.hs, ← L.ht]; module
  have hB_eq : B = (1 - s) • X - t • Yv := by
    rw [hB_def, show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by module, hx6, ← hX_def]; module
  have hC_eq : C = (-s) • X + (1 - t) • Yv := by
    rw [hC_def, show x 5 - x 6 = (x 5 - x 1) - (x 6 - x 1) by module, hx6, ← hYv_def]; module
  have hSX : S • X = (t - 1) • B - t • C := by
    rw [hB_eq, hC_eq, hS_def]; module
  have hSYv : S • Yv = (-s) • B + (s - 1) • C := by
    rw [hB_eq, hC_eq, hS_def]; module
  set cB : ℝ := (1 - t) * g + s * e with hcB_def
  set cC : ℝ := t * g - (s - 1) * e with hcC_def
  have hcB : 0 < cB := add_pos (mul_pos (sub_pos.2 ht1) hg_pos) (mul_pos hs he)
  have hcC : 0 < cC := by dsimp only [cC]; linarith only [htg]
  have hSY : S • Y = cB • B + cC • C := by
    calc S • Y = -(g • (S • X) + e • (S • Yv)) := by rw [hY_def]; module
      _ = -(g • ((t - 1) • B - t • C) + e • ((-s) • B + (s - 1) • C)) := by rw [hSX, hSYv]
      _ = cB • B + cC • C := by dsimp only [cB, cC]; module
  -- Inner products with Y
  have hY_ne : Y ≠ 0 := by
    intro h0
    have h4 := hff 0
    rw [h0, inner_zero_right] at h4
    have hpos : 0 < N.D ^ 2 * ffp a b h c e k s t g e 0 0 := by
      refine mul_pos hD2 ?_; simp [ffp]; nlinarith only [hg_pos, hH, he, hK]
    linarith only [h4, hpos]
  have hYY : 0 < S * ⟪Y, Y⟫ := mul_pos hS (real_inner_self_pos.2 hY_ne)
  have hYY_eq : S * ⟪Y, Y⟫ = cB * ⟪B, Y⟫ + cC * ⟪C, Y⟫ := by
    rw [← real_inner_smul_left, hSY, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hUY_le : ⟪U, Y⟫ ≤ 0 := by
    have hSUY : S * ⟪U, Y⟫ = cB * ⟪U, B⟫ + cC * ⟪U, C⟫ := by
      rw [← real_inner_smul_right, hSY, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hle : cB * ⟪U, B⟫ + cC * ⟪U, C⟫ ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos hcB.le hOB.1) (mul_nonpos_of_nonneg_of_nonpos hcC.le hOB.2.1)
    exact nonpos_of_mul_nonpos_right (by rw [hSUY]; exact hle) hS
  -- Translate depth inequalities on rim 1-4-3-5
  have h_41 : S * (⟪x 4, Y⟫ - ⟪x 1, Y⟫) = (t - 1) * ⟪B, Y⟫ - t * ⟪C, Y⟫ := by
    rw [← inner_sub_left, ← hX_def, ← real_inner_smul_left, hSX, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left]
  have h_51 : S * (⟪x 5, Y⟫ - ⟪x 1, Y⟫) = -s * ⟪B, Y⟫ + (s - 1) * ⟪C, Y⟫ := by
    rw [← inner_sub_left, ← hYv_def, ← real_inner_smul_left, hSYv, inner_add_left,
      real_inner_smul_left, real_inner_smul_left]
  have h_43 : ⟪x 4, Y⟫ - ⟪x 3, Y⟫ = ⟪B, Y⟫ - ⟪U, Y⟫ := by
    rw [← inner_sub_left, ← inner_sub_left, hB_def, hU_def]
    congr 1; module
  have h_53 : ⟪x 5, Y⟫ - ⟪x 3, Y⟫ = ⟪C, Y⟫ - ⟪U, Y⟫ := by
    rw [← inner_sub_left, ← inner_sub_left, hC_def, hU_def]
    congr 1; module
  have no_caseA : ⟪x 4, Y⟫ ≤ ⟪x 3, Y⟫ → ⟪x 5, Y⟫ ≤ ⟪x 3, Y⟫ → False := by
    intro h43 h53
    have hBY : ⟪B, Y⟫ ≤ 0 := by linarith only [h_43, h43, hUY_le]
    have hCY : ⟪C, Y⟫ ≤ 0 := by linarith only [h_53, h53, hUY_le]
    have : cB * ⟪B, Y⟫ + cC * ⟪C, Y⟫ ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos hcB.le hBY) (mul_nonpos_of_nonneg_of_nonpos hcC.le hCY)
    linarith only [hYY, hYY_eq, this]
  have no_caseB : ⟪x 1, Y⟫ ≤ ⟪x 4, Y⟫ → ⟪x 1, Y⟫ ≤ ⟪x 5, Y⟫ → False := by
    intro h14 h15
    have h41_nn : 0 ≤ (t - 1) * ⟪B, Y⟫ - t * ⟪C, Y⟫ := by
      rw [← h_41]; exact mul_nonneg hS.le (sub_nonneg.2 h14)
    have h51_nn : 0 ≤ -s * ⟪B, Y⟫ + (s - 1) * ⟪C, Y⟫ := by
      rw [← h_51]; exact mul_nonneg hS.le (sub_nonneg.2 h15)
    have h_elim : (t * cB - (1 - t) * cC) * ⟪C, Y⟫ < 0 := by
      have h1 : 0 ≤ cB * ((t - 1) * ⟪B, Y⟫ - t * ⟪C, Y⟫) := mul_nonneg hcB.le h41_nn
      have h2 : 0 < (1 - t) * (cB * ⟪B, Y⟫ + cC * ⟪C, Y⟫) :=
        mul_pos (sub_pos.2 ht1) (by rw [← hYY_eq]; exact hYY)
      linarith only [h1, h2]
    have h_coef : t * cB - (1 - t) * cC = S * e := by dsimp only [cB, cC, S]; ring
    rw [h_coef] at h_elim
    have hCY_neg : ⟪C, Y⟫ < 0 := neg_of_mul_neg_right h_elim (mul_pos hS he).le
    have hBY_neg : ⟪B, Y⟫ < 0 := by
      have h1 : (s - 1) * ⟪C, Y⟫ < 0 := mul_neg_of_pos_of_neg (sub_pos.2 hs1) hCY_neg
      exact neg_of_mul_neg_right (by linarith only [h1, h51_nn]) hs.le
    have : cB * ⟪B, Y⟫ + cC * ⟪C, Y⟫ < 0 :=
      add_neg (mul_neg_of_pos_of_neg hcB hBY_neg) (mul_neg_of_pos_of_neg hcC hCY_neg)
    linarith only [hYY, hYY_eq, this]
  -- Dispatch the 4-cycle separator
  have hi0 : i = 0 := by omega
  have hj1 : j = 1 := by omega
  have hl2 : l = 2 := by omega
  have hr3' : r' = 3 := by omega
  subst hi0 hj1 hl2 hr3'
  rcases hc with hc | hc
  · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
    have h1 := key_base m1; have h2 := key_base m2; have h3 := key_base m3; have h4 := key_base m4
    simp at h1 h2 h3 h4
    exact no_caseA (by linarith) (by linarith)
  · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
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
open Minimality.H29.WallE01
variable {x : Fin 7 → ℝ³}

/-- **Wall D1** (12-20; view and Lean by Hydrogen, HT475a): for `s > 1`, `k < 1`, `g n < a e` (that is `d < 1`, strictly; the tie
`d = 1` left open by the strict cell III is closed, and so is all of `g n ≥ a e`). -/
def WallD1N (N : NF29 x) : Prop :=
  1 < N.s → N.h2 < 1 → (1 + -N.a2 - N.h2) * (1 - N.b0 - N.h0) < -N.a0 * -N.b2

theorem wallD1_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1) : WallD1N N := by
  intro hs hk1
  by_contra hc
  push Not at hc
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  exact tieD1_contra N (fun h => hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj h)) hD.hOB ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    H.ha H.hb H.hh H.he H.hk H.x0F4 (by nlinarith [mul_pos H.hk H.hb, mul_pos H.hh H.he]) (by linarith [H.hc]) hk1 h1 hs H.ht ht
    (by linarith [H.x2F7]) hc

/-- The open statement `WallE01.StageGOpen29Q49` with one more hypothesis, the wall `WallD1N`. -/
def StageGOpen29Q50 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ MoveRegion.RegionMoveN N → ¬ PlanarRegion.RegionPlanarN N → WallKCN N → WallOrdN N → TieS1c.WallQ1N N → WallM.WallMN N → WallH4.WallH4N N → WallU.WallUN N → WallFar.WallFarN N → WallCK.WallCKN N → WallHKN x N → Coverage2.WallK2N N → PlanarEC.WallECN N → SlideReduce.WallSPN N → PlanarS.WallSZN N → WallE01.WallE01N N → WallD1N N → False

theorem stageGOpen29Q49_of_Q50 (hQ : StageGOpen29Q50) : WallE01.StageGOpen29Q49 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2 hWEC hWSP hWSZ hWE01
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2 hWEC hWSP hWSZ hWE01
    (wallD1_of N hI hD ht)

end wall

end Minimality.H29.TieD1
