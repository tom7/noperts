module

public import Minimality.SVCLex
public import MathlibSubset
public import Minimality.Type29.PRows
public import Minimality.Type29.PerpRim
public import Minimality.Type29.Transport

/-!
# Type 29: Strict corner signs `U.C < 0`, `G > 0`, `U.Y ≥ 0`, `U.B < 0`, `a > hs` (`A185` §2 / `HT484a`)

Proves on the main side (with **no** `t * c = s * e` or `m1 = 0` exception):

1. `CP_nonpos` : `⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0` (from `PRows.exchange2` + `(1 - t) * K < s * κ`).
2. `UC_neg`    : `⟪x 3 - x 6, x 5 - x 6⟫ < 0` (via the new lex view `(-C, U, B)` on rim `12364`).
3. `G_pos`     : `0 < t * (c - k) - (s - 1) * e` (**WallGN**, closing shelved `A3`).
4. `wallGN_signs` : `Y.P > 0`, `C.Y > 0`, `D.Y < 0`, `U.Y ≥ 0`, `U.B < 0`, `a > h * s`.

-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.WallGN

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- Strict 2-level comparison contradicts reverse `lexKey ≤`. -/
private lemma key_not_rev {q q2 q3 u v : ℝ³}
    (h1 : ⟪u, q⟫ = ⟪v, q⟫) (h2 : ⟪u, q2⟫ < ⟪v, q2⟫)
    (hle : lexKey v q q2 q3 ≤ lexKey u q q2 q3) : False := by
  have hb : ⟪v, q⟫ ≤ ⟪u, q⟫ := key_base hle
  have hlt : lexKey u q q2 q3 < lexKey v q q2 q3 := by
    rw [lexKey, lexKey, Prod.Lex.lt_iff]
    refine Or.inr ⟨h1, ?_⟩
    rw [Prod.Lex.lt_iff]
    exact Or.inl h2
  exact not_lt_of_ge hle hlt

/-- **New rim `12364`**: proves `LexAny29` from outward signs `U = {4, 6, 7}`, `Dn = {0, 1, 2, 3, 5, 8}`
    and depth ordering `z2 ≤ z1 < z4 < z6 < z3` (for `(-C, U, B)`). -/
private theorem rim12364 (N : NF29 x) {q q2 q3 : ℝ³}
    (f0 : ⟪(s0x_fac29 N.facets).N 0, q⟫ < 0)
    (f1 : ⟪(s0x_fac29 N.facets).N 1, q⟫ < 0)
    (f2 : ⟪(s0x_fac29 N.facets).N 2, q⟫ < 0)
    (f3 : ⟪(s0x_fac29 N.facets).N 3, q⟫ < 0)
    (f4 : 0 < ⟪(s0x_fac29 N.facets).N 4, q⟫)
    (f5 : ⟪(s0x_fac29 N.facets).N 5, q⟫ = 0) (f5' : ⟪(s0x_fac29 N.facets).N 5, q2⟫ < 0)
    (f6 : 0 < ⟪(s0x_fac29 N.facets).N 6, q⟫)
    (f7 : 0 < ⟪(s0x_fac29 N.facets).N 7, q⟫)
    (f8 : ⟪(s0x_fac29 N.facets).N 8, q⟫ = 0) (f8' : ⟪(s0x_fac29 N.facets).N 8, q2⟫ = 0)
    (f8'' : ⟪(s0x_fac29 N.facets).N 8, q3⟫ < 0)
    (z14 : ⟪x 1, q⟫ < ⟪x 4, q⟫)
    (z21 : ⟪x 2, q⟫ ≤ ⟪x 1, q⟫)
    (z46 : ⟪x 4, q⟫ = ⟪x 6, q⟫) (z46' : ⟪x 4, q2⟫ < ⟪x 6, q2⟫)
    (z63 : ⟪x 6, q⟫ = ⟪x 3, q⟫) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  set F := s0x_fac29 N.facets with hF
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
    (c := (![1, 2, 3, 6, 4] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![1, 2, 3, 6, 4] : Fin 5 → Fin 7) := by decide
        exact h) (U := {4, 6, 7}) (Dn := {0, 1, 2, 3, 5, 8})
    (by unfold S0xCycUD; decide) q q2 q3
    (by
      intro m hm
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | exact Or.inl f4
        | exact Or.inl f6
        | exact Or.inl f7)
    (by
      intro m hm
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | exact Or.inl (neg_pos.2 f0)
        | exact Or.inl (neg_pos.2 f1)
        | exact Or.inl (neg_pos.2 f2)
        | exact Or.inl (neg_pos.2 f3)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact f5, Or.inl (neg_pos.2 f5')⟩
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact f8,
            Or.inr ⟨by rw [neg_eq_zero]; exact f8', neg_pos.2 f8''⟩⟩)
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      first
      | (have h' := key_base m1; simp at h'; linarith)
      | (have h' := key_base m3; simp at h'; linarith only [z14, z46, h', z21, z63])
      | (simp at m1 m2 m3 m4; exact key_not_rev z46 z46' m4)

/-- **`C.P ≤ 0`** (`A185` (4)), via `PRows.exchange2` + `(1 - t) * K < s * κ`. -/
theorem CP_nonpos (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hs1 : 1 < s)
    (hhk : h < k) (hah : h < a) (hHM : k * b + h * e < a * e + b * c)
    (hordS : (1 - t) * (k * a - h * c) < s * (k * b + h * e - k + h)) :
    ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 := by
  have h1 : N.h0 < -N.a0 := by linarith [L.ha, L.hh]
  have h2 : N.h2 * N.b0 - N.h0 * N.b2 < N.a0 * N.b2 - N.a2 * N.b0 := by
    have : N.h2 * N.b0 - N.h0 * N.b2 - (N.a0 * N.b2 - N.a2 * N.b0) =
        (k * b + h * e) - (a * e + b * c) := by
      rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk]; ring
    linarith
  rcases PRows.exchange2 N hN hOB h1 h2 with ⟨hcp, h05, h02⟩ | ⟨hcp, -, -⟩
  · exfalso
    have hB_eq : x 4 - x 6 = (1 - s) • (x 4 - x 1) - t • (x 5 - x 1) := by
      rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
    have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
      rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
    have hBP_neg : ⟪x 4 - x 6, x 3 - x 4⟫ < 0 := by
      have hP_eq : x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) := by module
      have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ :=
        real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
      rw [hP_eq, inner_sub_right, real_inner_comm (x 3 - x 6) (x 4 - x 6)]
      linarith [hOB.1]
    have h1_ineq : 0 < (s - 1) * ⟪x 4 - x 1, x 3 - x 4⟫ + t * ⟪x 5 - x 1, x 3 - x 4⟫ := by
      have := congrArg (fun v => ⟪v, x 3 - x 4⟫) hB_eq
      simp only [inner_sub_left (_ • _) (_ • _), real_inner_smul_left] at this
      have : 0 < -(⟪x 4 - x 6, x 3 - x 4⟫) := neg_pos.2 hBP_neg
      linarith
    have h2_ineq : s * ⟪x 4 - x 1, x 3 - x 4⟫ ≤ (1 - t) * ⟪x 5 - x 1, x 3 - x 4⟫ := by
      have := congrArg (fun v => ⟪v, x 3 - x 4⟫) hC_eq
      simp only [inner_add_left, real_inner_smul_left] at this
      linarith
    have hS_pos : 0 < s + t - 1 := by linarith [H.hst]
    have hipY_pos : 0 < ⟪x 5 - x 1, x 3 - x 4⟫ := by
      have : 0 < (s + t - 1) * ⟪x 5 - x 1, x 3 - x 4⟫ := by
        have hB := mul_pos H.hs h1_ineq
        have hC := mul_le_mul_of_nonneg_left h2_ineq (sub_nonneg.mpr hs1.le)
        nlinarith only [hB, hC]
      exact pos_of_mul_pos_right this hS_pos.le
    have hK_eq : (k - h) • (x 0 - x 5) + h • (x 0 - x 2) =
        (-(k * a - h * c)) • (x 4 - x 1) + (k * b + h * e - k + h) • (x 5 - x 1) := by
      rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk, N.x0, N.x1, N.x2, N.x4, N.x5]
      simp only [nfP]; module
    have hKx : (k * b + h * e - k + h) * ⟪x 5 - x 1, x 3 - x 4⟫ ≤
        (k * a - h * c) * ⟪x 4 - x 1, x 3 - x 4⟫ := by
      have := congrArg (fun v => ⟪v, x 3 - x 4⟫) hK_eq
      simp only [inner_add_left, real_inner_smul_left] at this
      have hlhs : (k - h) * ⟪x 0 - x 5, x 3 - x 4⟫ + h * ⟪x 0 - x 2, x 3 - x 4⟫ ≤ 0 := by
        nlinarith only [sub_pos.2 hhk, H.hh, h05, h02, hhk]
      linarith
    have hK_pos : 0 < k * a - h * c := H.x0F4
    have : s * (k * b + h * e - k + h) * ⟪x 5 - x 1, x 3 - x 4⟫ ≤
        (1 - t) * (k * a - h * c) * ⟪x 5 - x 1, x 3 - x 4⟫ := by
      nlinarith only [H.hs, hKx, hs1, h2_ineq, hK_pos]
    nlinarith only [this, hordS, hipY_pos]
  · exact hcp

/-- **`U.C < 0`** (`A185` (6)), via the lex view `(-C, U, B)` on rim `12364`. -/
theorem UC_neg (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (hZ : ¬ Z29 x) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (ht1 : t < 1) (hg : 0 < 1 + c - k)
    (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    (hF8 : 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)))
    (hCP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0)
    (hAC : 0 ≤ ⟪x 2 - x 1, x 5 - x 6⟫) :
    ⟪x 3 - x 6, x 5 - x 6⟫ < 0 := by
  by_contra huc_ge
  push Not at huc_ge
  have hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0 := le_antisymm hOB.2.1 huc_ge
  have hBC : ⟪x 4 - x 6, x 5 - x 6⟫ = 0 := by
    have hP : x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) := by module
    have hCP' : ⟪x 5 - x 6, x 3 - x 6⟫ - ⟪x 5 - x 6, x 4 - x 6⟫ ≤ 0 := by
      rw [← inner_sub_right, ← hP]; exact hCP
    rw [real_inner_comm (x 5 - x 6) (x 3 - x 6)] at hUC
    rw [hUC] at hCP'
    have hCB : 0 ≤ ⟪x 5 - x 6, x 4 - x 6⟫ := by linarith
    rw [real_inner_comm (x 4 - x 6) (x 5 - x 6)] at hCB
    exact le_antisymm hOB.2.2 hCB
  have hUB : ⟪x 3 - x 6, x 4 - x 6⟫ < 0 := by
    by_contra hge
    push Not at hge
    exact hZ ⟨le_antisymm hOB.1 hge, hUC, hBC⟩
  have hD := stageG_D2pos N
  have hS : 0 < s + t - 1 := by linarith [H.hst]
  have ht0 : 0 < 1 - t := sub_pos.2 ht1
  have eqC : -(x 5 - x 6) = Y N (-s) (1 - t) 0 := by
    simp only [Y]; rw [N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
  have eqU : x 3 - x 6 = Y N s t (-1) := by
    simp only [Y]; rw [N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
  have eqB : x 4 - x 6 = Y N (s - 1) t 0 := by
    simp only [Y]; rw [N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
  have FC := fun i => inner_N_Y L (-s) (1 - t) 0 i
  have FU := fun i => inner_N_Y L s t (-1) i
  have FB := fun i => inner_N_Y L (s - 1) t 0 i
  rw [← eqC] at FC; rw [← eqU] at FU; rw [← eqB] at FB
  have hCC : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hUU : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have h16_eq : (s + t - 1) • (x 1 - x 6) = s • (x 4 - x 6) + t • (x 5 - x 6) := by
    rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
  have hz16 : ⟪x 1 - x 6, -(x 5 - x 6)⟫ < 0 := by
    have := congrArg (fun v => ⟪v, -(x 5 - x 6)⟫) h16_eq
    simp only [inner_add_left, real_inner_smul_left, inner_neg_right] at this
    rw [hBC] at this
    have hmul : (s + t - 1) * ⟪x 1 - x 6, -(x 5 - x 6)⟫ = -(t * ⟪x 5 - x 6, x 5 - x 6⟫) := by
      simp only [inner_neg_right]
      linarith
    exact neg_of_mul_neg_right (by linarith [mul_pos H.ht hCC]) hS.le
  refine hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj (rim12364 N
    (q := -(x 5 - x 6)) (q2 := x 3 - x 6) (q3 := x 4 - x 6) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_))
  · rw [FC 0]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]; linarith
  · rw [FC 1]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]; linarith [mul_pos H.hs H.hh]
  · rw [FC 2]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]; linarith
  · rw [FC 3]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]
    have h356 : 0 < (1 - t) * a + s * (1 - b - h) := by
      have := H.x0F8; linarith
    linarith
  · rw [FC 4]; refine mul_pos hD ?_; simp [ffp]; linarith [mul_pos H.hk ht0]
  · rw [FC 5]; simp [ffp]
  · rw [FU 5]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]
  · rw [FC 6]; refine mul_pos hD ?_; simp [ffp]; linarith only [mul_pos H.hs H.he, mul_pos hg ht0, hg, ht0]
  · rw [FC 7]; refine mul_pos hD ?_; simp [ffp]; linarith
  · rw [FC 8]; simp [ffp]; exact Or.inr (by ring)
  · rw [FU 8]; simp [ffp]; exact Or.inr (by ring)
  · rw [FB 8]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]; linarith
  · have : ⟪x 4 - x 6, -(x 5 - x 6)⟫ = 0 := by rw [inner_neg_right, hBC, neg_zero]
    rw [inner_sub_left] at this hz16; linarith
  · rw [inner_sub_left] at hAC; simp only [inner_neg_right]; linarith
  · have : ⟪x 4 - x 6, -(x 5 - x 6)⟫ = 0 := by rw [inner_neg_right, hBC, neg_zero]
    rw [inner_sub_left] at this; linarith
  · rw [real_inner_comm (x 4 - x 6) (x 3 - x 6)] at hUB
    rw [inner_sub_left] at hUB; linarith
  · have : ⟪x 3 - x 6, -(x 5 - x 6)⟫ = 0 := by rw [inner_neg_right, hUC, neg_zero]
    rw [inner_sub_left] at this; linarith

/-- **`WallGN`: `G = t(c - k) - (s - 1)e > 0`** (`A185` (7)), closing shelved `A3`. -/
theorem G_pos (N : NF29 x) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (ht1 : t < 1) (hck : k ≤ c)
    (hBC : ⟪x 4 - x 6, x 5 - x 6⟫ ≤ 0)
    (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ < 0)
    (hCP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0)
    (hAC : 0 ≤ ⟪x 2 - x 1, x 5 - x 6⟫) :
    0 < t * (c - k) - (s - 1) * e := by
  have hS : 0 < s + t - 1 := by linarith [H.hst]
  have hCC : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  set S := s + t - 1
  set β := s * k - (1 - t) * c - s * e
  set G := t * (c - k) - (s - 1) * e
  have hA : S • (x 2 - x 1) = (S * k) • (x 3 - x 6) - β • (x 4 - x 6) + G • (x 5 - x 6) := by
    simp only [S, β, G]
    rw [L.hc, L.he, L.hk, L.hs, L.ht, N.x1, N.x2, N.x3, N.x4, N.x5, N.x6]
    simp only [nfP]; module
  have hdot := congrArg (fun v => ⟪v, x 5 - x 6⟫) hA
  simp only [inner_add_left, inner_sub_left (_ • _) (_ • _), real_inner_smul_left] at hdot
  set v0 := -⟪x 3 - x 6, x 5 - x 6⟫
  set w0 := -⟪x 4 - x 6, x 5 - x 6⟫
  have hv0 : 0 < v0 := neg_pos.2 hUC
  have hw0_le : w0 ≤ v0 := by
    have hP : x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) := by module
    rw [hP, inner_sub_right] at hCP
    have h1 : ⟪x 5 - x 6, x 3 - x 6⟫ = ⟪x 3 - x 6, x 5 - x 6⟫ := real_inner_comm _ _
    have h2 : ⟪x 5 - x 6, x 4 - x 6⟫ = ⟪x 4 - x 6, x 5 - x 6⟫ := real_inner_comm _ _
    linarith
  have hw0_nonneg : 0 ≤ w0 := neg_nonneg.2 hBC
  have hSk_β : 0 < S * k - β := by
    have : S * k - β = (1 - t) * (c - k) + s * e := by dsimp [S, β]; ring
    rw [this]; linarith [mul_nonneg (sub_nonneg.2 ht1.le) (sub_nonneg.2 hck), mul_pos H.hs H.he]
  have hGC : 0 < G * ⟪x 5 - x 6, x 5 - x 6⟫ := by
    have h1 : G * ⟪x 5 - x 6, x 5 - x 6⟫ ≥ S * k * v0 - β * w0 := by
      have hAC' : 0 ≤ S * ⟪x 2 - x 1, x 5 - x 6⟫ := mul_nonneg hS.le hAC
      dsimp [v0, w0]; linarith
    rcases le_or_gt β 0 with hβ | hβ
    · have : 0 ≤ -β * w0 := mul_nonneg (neg_nonneg.2 hβ) hw0_nonneg
      linarith only [mul_pos (mul_pos hS H.hk) hv0, h1, this, hS, hv0]
    · nlinarith only [mul_pos hSk_β hv0, h1, hSk_β, hv0, hw0_le, hβ]
  exact pos_of_mul_pos_left hGC hCC.le

end Minimality.H29.WallGN

namespace Minimality.H29.P1A205
open Minimality.H29.WallGN

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- `Transport.rim02365` with the facing of facet 2 allowed to vanish at `q` if it is
    positive at `x 3 - x 1`. -/
private theorem rim02365L (N : NF29 x) {q : ℝ³} (f0 : ⟪(s0x_fac29 N.facets).N 0, q⟫ < 0) (f1 : ⟪(s0x_fac29 N.facets).N 1, q⟫ = 0)
    (f2 : 0 < ⟪(s0x_fac29 N.facets).N 2, q⟫ ∨ (⟪(s0x_fac29 N.facets).N 2, q⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N 2, x 3 - x 1⟫)) (f3 : 0 < ⟪(s0x_fac29 N.facets).N 3, q⟫) (f4 : ⟪(s0x_fac29 N.facets).N 4, q⟫ < 0)
    (f5 : ⟪(s0x_fac29 N.facets).N 5, q⟫ = 0) (f6 : ⟪(s0x_fac29 N.facets).N 6, q⟫ < 0) (f7 : ⟪(s0x_fac29 N.facets).N 7, q⟫ < 0)
    (f8 : 0 < ⟪(s0x_fac29 N.facets).N 8, q⟫) (z65 : ⟪x 6, q⟫ < ⟪x 5, q⟫)
    (z23 : ⟪x 2, q⟫ < ⟪x 3, q⟫) (z36 : ⟪x 3, q⟫ < ⟪x 6, q⟫) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  set F := s0x_fac29 N.facets with hF
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
    (c := (![0, 2, 3, 6, 5] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![0, 2, 3, 6, 5] : Fin 5 → Fin 7) := by decide
        exact h) (U := {2, 3, 8}) (Dn := {0, 1, 4, 5, 6, 7})
    (by unfold S0xCycUD; decide) q (x 3 - x 1) 0
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | (rcases f2 with h2 | ⟨h2, h2'⟩
           · exact Or.inl h2
           · exact Or.inr ⟨h2, Or.inl h2'⟩)
        | exact Or.inl f3
        | exact Or.inl f8)
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl (neg_pos.2 f0)
        | exact Or.inl (neg_pos.2 f4)
        | exact Or.inl (neg_pos.2 f6)
        | exact Or.inl (neg_pos.2 f7)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact f1, Or.inl (neg_pos.2 (edge_neg F _ (by decide) (by decide)))⟩
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact f5, Or.inl (neg_pos.2 (edge_neg F _ (by decide) (by decide)))⟩)
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have m1 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m1
      have m2 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m2
      have m3 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m3
      have m4 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m4
      simp at m1 m2 m3 m4
      linarith only [z36, m4, z23, m3, z65]

/-- `rowUY'` with `q ≤ 0`. -/
private theorem rowUY0 (N : NF29 x) (hN : IsNopert (univ.image x)) (L : Lt N a b h c e k s t)
    (hs1 : 0 < s - 1) (hg : 0 < 1 + c - k) (hq : a * (1 - k) - c * (1 - h) ≤ 0)
    (hCY : 0 < ⟪x 5 - x 6, x 5 - x 1⟫) (hDY : ⟪x 2 - x 3, x 5 - x 1⟫ < 0) :
    0 ≤ ⟪x 3 - x 6, x 5 - x 1⟫ := by
  by_contra hu
  push Not at hu
  have hD := stageG_D2pos N
  simp only [inner_sub_left (x _) (x _) (x 5 - x 1)] at hu hCY hDY
  refine hN.2 (Minimality.Gen.lexAny_isRupert (s0x_fac29 N.facets) N.inj (rim02365L N (q := x 5 - x 1)
    (edge_neg _ 0 (by decide) (by decide)) (edge_zero _ 1 (by decide) (by decide)) ?_
    (edge_pos _ 3 (by decide) (by decide)) (edge_neg _ 4 (by decide) (by decide))
    (edge_zero _ 5 (by decide) (by decide)) ?_ ?_ (edge_pos _ 8 (by decide) (by decide))
    (by linarith) (by linarith) (by linarith)))
  · rcases hq.lt_or_eq with hlt | heq
    · left
      rw [facing_eq, slk_023, slk_023]
      refine lt_of_lt_of_eq (mul_pos hD (neg_pos.2 hlt)) ?_
      rw [L.ha, L.hh, L.hc, L.hk]; simp; left; ring
    · right
      refine ⟨?_, edge_pos _ 2 (by decide) (by decide)⟩
      rw [facing_eq, slk_023, slk_023]
      rw [L.ha, L.hh, L.hc, L.hk] at heq
      simp at heq ⊢
      right
      linear_combination (-1 : ℝ) * heq
  · rw [facing_eq, slk_234, slk_234]
    refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (mul_pos hD hg))
    rw [L.hc, L.hk]; simp; ring
  · rw [facing_eq, slk_346, slk_346]
    refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (mul_pos hD hs1))
    rw [L.hs]; simp; ring

end Minimality.H29.P1A205

namespace Minimality.H29.WallGN

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

end Minimality.H29.WallGN

namespace Minimality.H29.P1A205
open Minimality.H29.WallGN

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

theorem wallGN_signs0 (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (G : GuardT a b h c e k s t)
    (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    (hq : a * (1 - k) - c * (1 - h) ≤ 0)
    (hJ : a * (k - 1) - h * c < 0)
    (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ < 0)
    (hhs : h * s ≤ a) :
    0 < ⟪x 5 - x 1, x 3 - x 4⟫ ∧
    0 < ⟪x 5 - x 6, x 5 - x 1⟫ ∧
    ⟪x 2 - x 3, x 5 - x 1⟫ < 0 ∧
    0 ≤ ⟪x 3 - x 6, x 5 - x 1⟫ ∧
    ⟪x 3 - x 6, x 4 - x 6⟫ < 0 ∧
    h * s < a := by
  have hS : 0 < s + t - 1 := by linarith [H.hst]
  have hs1 : 0 < s - 1 := sub_pos.2 G.hs
  have hah : 0 < a - h := sub_pos.2 G.hah
  have ⟨hYT, hPT⟩ : ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0 ∧ 0 ≤ ⟪x 3 - x 4, TT x a h c e k⟫ := by
    rcases le_or_gt 0 ((1 + c - k) * (b - 1) + e * (a - h)) with hm | hm
    · obtain ⟨h0T, hXT, hPT⟩ := rowsT N hN ha2 hb0 L H G hm
      have e0 : x 0 - x 1 = h • (x 3 - x 4) - (a - h) • (x 4 - x 1) + b • (x 5 - x 1) := by
        rw [L.ha, L.hb, L.hh, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      have hd := congrArg (fun v => ⟪v, TT x a h c e k⟫) e0
      simp only [inner_add_left, inner_sub_left (_ • _) (_ • _), real_inner_smul_left] at hd
      have hYT' : ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0 := by
        have hby : b * ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0 := by
          nlinarith only [hd, h0T, hPT, hXT, H.hh, hah]
        exact nonpos_of_mul_nonpos_right hby H.hb
      exact ⟨hYT', hPT⟩
    · obtain ⟨_, hYT', hPT⟩ := rowsT' N hN ha2 hb0 L H G hm
      exact ⟨hYT', hPT⟩
  have hQP := qP_pos N hN hOB L H G hL hPT
  have hBP : ⟪x 4 - x 6, x 3 - x 4⟫ < 0 := by
    have hP : x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) := by module
    have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ :=
      real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
    rw [hP, inner_sub_right, real_inner_comm (x 3 - x 6) (x 4 - x 6)]
    linarith [hOB.1]
  have hYP : 0 < ⟪x 5 - x 1, x 3 - x 4⟫ := by
    by_contra hy
    push Not at hy
    have hQeq : QQ x h k = (-(k * a - h * c)) • (x 4 - x 1) + (k * b + h * e) • (x 5 - x 1) := by
      rw [QQ_eq N L]; module
    have hd := congrArg (fun v => ⟪v, x 3 - x 4⟫) hQeq
    simp only [inner_add_left, real_inner_smul_left] at hd
    have hH : 0 < k * b + h * e := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
    have hXP : ⟪x 4 - x 1, x 3 - x 4⟫ < 0 := by
      have : 0 < (-(k * a - h * c)) * ⟪x 4 - x 1, x 3 - x 4⟫ := by nlinarith only [H.x0F4, hQP, hd, hy, hH]
      nlinarith only [H.x0F4, this]
    have hB_eq : x 4 - x 6 = (-(s - 1)) • (x 4 - x 1) + (-t) • (x 5 - x 1) := by
      rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
    have hBdot := congrArg (fun v => ⟪v, x 3 - x 4⟫) hB_eq
    simp only [inner_add_left, real_inner_smul_left] at hBdot
    nlinarith only [H.ht, hBP, hBdot, hs1, hXP, hy]
  have hDY : ⟪x 2 - x 3, x 5 - x 1⟫ < 0 := by
    have hTeq : TT x a h c e k = (-(a * (k - 1) - h * c)) • (x 3 - x 4) + (a - h) • (x 2 - x 3) := by
      unfold TT
      rw [L.ha, L.hh, L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
    have hd := congrArg (fun v => ⟪x 5 - x 1, v⟫) hTeq
    simp only [inner_add_right, real_inner_smul_right] at hd
    have hc1 : ⟪x 5 - x 1, x 2 - x 3⟫ = ⟪x 2 - x 3, x 5 - x 1⟫ := real_inner_comm _ _
    have hc2 : ⟪x 5 - x 1, TT x a h c e k⟫ = ⟪TT x a h c e k, x 5 - x 1⟫ := real_inner_comm _ _
    nlinarith only [mul_pos (neg_pos.2 hJ) hYP, hYT, hd, hJ, hYP, hah, hc1]
  have hCY : 0 < ⟪x 5 - x 6, x 5 - x 1⟫ := by
    have hYeq : (s + t - 1) • (x 5 - x 1) = (-s) • (x 4 - x 6) + (s - 1) • (x 5 - x 6) := by
      rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
    have hdC := congrArg (fun v => ⟪x 5 - x 6, v⟫) hYeq
    simp only [inner_add_right, real_inner_smul_right] at hdC
    have hCC : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ :=
      real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
    have hc1 : ⟪x 5 - x 6, x 4 - x 6⟫ = ⟪x 4 - x 6, x 5 - x 6⟫ := real_inner_comm _ _
    have : 0 < (s + t - 1) * ⟪x 5 - x 6, x 5 - x 1⟫ := by
      nlinarith only [mul_pos hs1 hCC, mul_nonneg H.hs.le (neg_nonneg.2 hOB.2.2), hdC, hc1, hs1,
        hCC]
    exact pos_of_mul_pos_right this hS.le
  have hUY := rowUY0 N hN L hs1 G.hg hq hCY hDY
  have hUB : ⟪x 3 - x 6, x 4 - x 6⟫ < 0 := by
    have hYeq : (s + t - 1) • (x 5 - x 1) = (-s) • (x 4 - x 6) + (s - 1) • (x 5 - x 6) := by
      rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
    have hd := congrArg (fun v => ⟪x 3 - x 6, v⟫) hYeq
    simp only [inner_add_right, real_inner_smul_right] at hd
    have : s * ⟪x 3 - x 6, x 4 - x 6⟫ < 0 := by
      have h1 : ⟪x 3 - x 6, x 5 - x 6⟫ < 0 := hUC
      linarith only [mul_neg_of_pos_of_neg hs1 h1, mul_nonneg hS.le hUY, hd, hs1, h1, hS, hUY]
    exact neg_of_mul_neg_right this H.hs.le
  have hahs : h * s < a := by
    by_contra hle
    push Not at hle
    have ha_eq : a = h * s := le_antisymm hle hhs
    have hYY : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
      real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
    have hTeq2 : TT x a h c e k =
        (h * (1 + c - k)) • (x 3 - x 6) + (-(1 + c - k) * (a - h * s)) • (x 4 - x 1) +
        (h * t * (1 + c - k) - e * (a - h)) • (x 5 - x 1) := by
      unfold TT
      rw [L.ha, L.hh, L.hc, L.he, L.hk, L.hs, L.ht, N.x1, N.x3, N.x4, N.x5, N.x6]
      simp only [nfP]; module
    have hd := congrArg (fun v => ⟪x 5 - x 1, v⟫) hTeq2
    simp only [inner_add_right, real_inner_smul_right] at hd
    have hc1 : ⟪x 5 - x 1, x 3 - x 6⟫ = ⟪x 3 - x 6, x 5 - x 1⟫ := real_inner_comm _ _
    have hc2 : ⟪x 5 - x 1, TT x a h c e k⟫ = ⟪TT x a h c e k, x 5 - x 1⟫ := real_inner_comm _ _
    rw [ha_eq] at hd
    have hcvx : 0 < t * (1 + c - k) - (s - 1) * e := H.x2F7
    have hbr : 0 < h * t * (1 + c - k) - e * (h * s - h) := by
      have : h * t * (1 + c - k) - e * (h * s - h) = h * (t * (1 + c - k) - (s - 1) * e) := by ring
      rw [this]; exact mul_pos H.hh hcvx
    have : 0 < (h * t * (1 + c - k) - e * (h * s - h)) * ⟪x 5 - x 1, x 5 - x 1⟫ :=
      mul_pos hbr hYY
    have h1 : ⟪x 5 - x 1, TT x (h * s) h c e k⟫ =
        h * (1 + c - k) * ⟪x 3 - x 6, x 5 - x 1⟫ +
        (h * t * (1 + c - k) - e * (h * s - h)) * ⟪x 5 - x 1, x 5 - x 1⟫ := by
      rw [hd, hc1]; ring
    have h2 : 0 ≤ h * (1 + c - k) * ⟪x 3 - x 6, x 5 - x 1⟫ :=
      mul_nonneg (mul_pos H.hh G.hg).le hUY
    rw [ha_eq] at hYT
    linarith [hYT]
  exact ⟨hYP, hCY, hDY, hUY, hUB, hahs⟩

end Minimality.H29.P1A205

namespace Minimality.H29.WallGN

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- **`Y.P > 0`, `C.Y > 0`, `D.Y < 0`, `U.Y ≥ 0`, `U.B < 0`, `a > h * s`** (`A185` (8)).
    Works for all `m1` (both `m1 > 0` via `rowsT'` and `m1 ≤ 0` via `rowsT`). -/
theorem wallGN_signs (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (G : GuardT a b h c e k s t)
    (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    (hq : a * (1 - k) - c * (1 - h) < 0)
    (hJ : a * (k - 1) - h * c < 0)
    (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ < 0)
    (hhs : h * s ≤ a) :
    0 < ⟪x 5 - x 1, x 3 - x 4⟫ ∧
    0 < ⟪x 5 - x 6, x 5 - x 1⟫ ∧
    ⟪x 2 - x 3, x 5 - x 1⟫ < 0 ∧
    0 ≤ ⟪x 3 - x 6, x 5 - x 1⟫ ∧
    ⟪x 3 - x 6, x 4 - x 6⟫ < 0 ∧
    h * s < a :=
  P1A205.wallGN_signs0 N hN hOB ha2 hb0 L H G hL hq.le hJ hUC hhs

end Minimality.H29.WallGN
