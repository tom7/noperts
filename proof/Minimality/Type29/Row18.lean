module

public import MathlibSubset
public import Minimality.Type29.ChamberGA
public import Minimality.Type29.WallGN

/-!
# Type 29: Row `(18)` from Astra `A186` §3 (`HT486a` (a))

For `k < 1` on the main side, let `p = b(1-k) + e(1-h)`, `q = a(1-k) - c(1-h) < 0`,
`λ = p / (-q) > 0`, `W = X + λ • Y`.  Using the lex view `(W, -Z, 0)` on rims
`036415` (`λ ≥ t/(s-1)`) and `03415` (`λ < t/(s-1)`), we prove

  `⟪x 0 - x 3, W⟫ ≤ 0`.

This yields the N-level wall `Wall18N` / `wall18_of` using only `Q58` antecedents.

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

namespace Minimality.H29.Row18

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- **`Wall18N`**: on the main side with `k < 1`, `(O - Z) . (X + λ Y) ≤ 0` where
    `λ = (b(1-k) + e(1-h)) / (c(1-h) - a(1-k))`. -/
def Wall18N (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.h2 < 1 →
    ⟪x 0 - x 3, (x 4 - x 1) +
      ((N.b0 * (1 - N.h2) + -N.b2 * (1 - N.h0)) /
        -(-N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0))) • (x 5 - x 1)⟫ ≤ 0

/-- Rim **`036415`** (6-cycle): `U = {0, 1, 2, 4, 6, 7}`, `Dn = {3, 5, 8}`,
    depths `z0 < z3 < z6 < z4` and `z5 < z1`. -/
private theorem rim036415 (N : NF29 x) {q q2 q3 : ℝ³}
    (f0 : 0 < ⟪(s0x_fac29 N.facets).N 0, q⟫)
    (f1 : 0 < ⟪(s0x_fac29 N.facets).N 1, q⟫)
    (f2 : ⟪(s0x_fac29 N.facets).N 2, q⟫ = 0) (f2' : 0 < ⟪(s0x_fac29 N.facets).N 2, q2⟫)
    (f3 : ⟪(s0x_fac29 N.facets).N 3, q⟫ < 0)
    (f4 : 0 < ⟪(s0x_fac29 N.facets).N 4, q⟫)
    (f5 : ⟪(s0x_fac29 N.facets).N 5, q⟫ = 0) (f5' : ⟪(s0x_fac29 N.facets).N 5, q2⟫ < 0)
    (f6 : 0 < ⟪(s0x_fac29 N.facets).N 6, q⟫)
    (f7 : 0 < ⟪(s0x_fac29 N.facets).N 7, q⟫ ∨
      (⟪(s0x_fac29 N.facets).N 7, q⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N 7, q2⟫))
    (f8 : ⟪(s0x_fac29 N.facets).N 8, q⟫ < 0)
    (z03 : ⟪x 0, q⟫ < ⟪x 3, q⟫)
    (z36 : ⟪x 3, q⟫ < ⟪x 6, q⟫)
    (z64 : ⟪x 6, q⟫ < ⟪x 4, q⟫)
    (z51 : ⟪x 5, q⟫ < ⟪x 1, q⟫) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  set F := s0x_fac29 N.facets with hF
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr6, hc⟩ := exists_sep F hn (k := 6) (by norm_num)
    (c := (![0, 3, 6, 4, 1, 5] : ZMod 6 → Fin 7))
    (by have h : Function.Injective (![0, 3, 6, 4, 1, 5] : Fin 6 → Fin 7) := by decide
        exact h) (U := {0, 1, 2, 4, 6, 7}) (Dn := {3, 5, 8})
    (by unfold S0xCycUD; decide) q q2 q3
    (by
      intro m hm
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | exact Or.inl f0
        | exact Or.inl f1
        | exact Or.inr ⟨f2, Or.inl f2'⟩
        | exact Or.inl f4
        | exact Or.inl f6
        | (rcases f7 with h7 | ⟨h7, h7'⟩
           · exact Or.inl h7
           · exact Or.inr ⟨h7, Or.inl h7'⟩))
    (by
      intro m hm
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | exact Or.inl (neg_pos.2 f3)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact f5, Or.inl (neg_pos.2 f5')⟩
        | exact Or.inl (neg_pos.2 f8))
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
  rcases hcase with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have b1 := key_base m1; have b2 := key_base m2; have b3 := key_base m3; have b4 := key_base m4
      simp at b1 b2 b3 b4
      linarith

/-- Rim **`03415`** (5-cycle): `U = {0, 1, 2, 4, 6}`, `Dn = {3, 5, 7, 8}`,
    depths `z0 < z3 < z4` and `z5 < z1`. -/
private theorem rim03415 (N : NF29 x) {q q2 q3 : ℝ³}
    (f0 : 0 < ⟪(s0x_fac29 N.facets).N 0, q⟫)
    (f1 : 0 < ⟪(s0x_fac29 N.facets).N 1, q⟫)
    (f2 : ⟪(s0x_fac29 N.facets).N 2, q⟫ = 0) (f2' : 0 < ⟪(s0x_fac29 N.facets).N 2, q2⟫)
    (f3 : ⟪(s0x_fac29 N.facets).N 3, q⟫ < 0)
    (f4 : 0 < ⟪(s0x_fac29 N.facets).N 4, q⟫)
    (f5 : ⟪(s0x_fac29 N.facets).N 5, q⟫ = 0) (f5' : ⟪(s0x_fac29 N.facets).N 5, q2⟫ < 0)
    (f6 : 0 < ⟪(s0x_fac29 N.facets).N 6, q⟫)
    (f7 : ⟪(s0x_fac29 N.facets).N 7, q⟫ < 0)
    (f8 : ⟪(s0x_fac29 N.facets).N 8, q⟫ < 0)
    (z03 : ⟪x 0, q⟫ < ⟪x 3, q⟫)
    (z34 : ⟪x 3, q⟫ < ⟪x 4, q⟫)
    (z51 : ⟪x 5, q⟫ < ⟪x 1, q⟫) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  set F := s0x_fac29 N.facets with hF
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
    (c := (![0, 3, 4, 1, 5] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![0, 3, 4, 1, 5] : Fin 5 → Fin 7) := by decide
        exact h) (U := {0, 1, 2, 4, 6}) (Dn := {3, 5, 7, 8})
    (by unfold S0xCycUD; decide) q q2 q3
    (by
      intro m hm
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | exact Or.inl f0
        | exact Or.inl f1
        | exact Or.inr ⟨f2, Or.inl f2'⟩
        | exact Or.inl f4
        | exact Or.inl f6)
    (by
      intro m hm
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | exact Or.inl (neg_pos.2 f3)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact f5, Or.inl (neg_pos.2 f5')⟩
        | exact Or.inl (neg_pos.2 f7)
        | exact Or.inl (neg_pos.2 f8))
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have b1 := key_base m1; have b2 := key_base m2; have b3 := key_base m3; have b4 := key_base m4
      simp at b1 b2 b3 b4
      linarith

set_option maxHeartbeats 400000 in
/-- Core letter-level proof of row `(18)` (`A186` §3). -/
private theorem row18 (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hs : 1 < s) (ht : t < 1) (hh1 : h ≤ 1) (hk1 : k < 1) (hg : 0 < 1 + c - k)
    (hq : a * (1 - k) - c * (1 - h) < 0)
    (hCP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0)
    (hYP : 0 < ⟪x 5 - x 1, x 3 - x 4⟫)
    (hUY : 0 ≤ ⟪x 3 - x 6, x 5 - x 1⟫)
    (hUB : ⟪x 3 - x 6, x 4 - x 6⟫ < 0)
    (hYT : ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0)
    (hha : h < a) :
    ⟪x 0 - x 3, (x 4 - x 1) +
      ((b * (1 - k) + e * (1 - h)) / -(a * (1 - k) - c * (1 - h))) • (x 5 - x 1)⟫ ≤ 0 := by
  set p := b * (1 - k) + e * (1 - h) with hp_def
  set q := a * (1 - k) - c * (1 - h) with hq_def
  set g := 1 + c - k with hg_def
  set M := a * e + b * c with hM_def
  set lam := p / (-q) with hlam_def
  set W := (x 4 - x 1) + lam • (x 5 - x 1) with hW_def
  by_contra hcon
  push Not at hcon
  have hnq : 0 < -q := neg_pos.2 hq
  have hp_pos : 0 < p := by
    have : 0 ≤ e * (1 - h) := mul_nonneg H.he.le (by linarith)
    nlinarith only [H.hb, sub_pos.2 hk1, this, hk1]
  have hlam_pos : 0 < lam := div_pos hp_pos hnq
  have hmul : lam * (-q) = p := div_mul_cancel₀ p hnq.ne'
  have hMq : 0 < M + q := by
    have := H.x5F2; dsimp only [M, q]; linarith
  have hM : 0 < M := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hD : 0 < N.D ^ 2 := stageG_D2pos N
  have eqq : -W = Y N 1 lam 0 := by
    simp only [W, Y]; rw [N.x1, N.x4, N.x5]; simp only [nfP]; module
  have eqq2 : x 3 - x 1 = -(Y N 0 0 1) := by
    simp only [Y]; rw [N.x1, N.x3]; simp only [nfP]; module
  have Fq : ∀ i, ⟪(s0x_fac29 N.facets).N i, -W⟫ =
      N.D ^ 2 * ffp a b h c e k s t 1 lam 0 i := by
    intro i; rw [eqq, inner_N_Y L 1 lam 0 i]
  have Fq2 : ∀ i, ⟪(s0x_fac29 N.facets).N i, x 3 - x 1⟫ =
      -(N.D ^ 2) * ffp a b h c e k s t 0 0 1 i := by
    intro i; rw [eqq2, inner_neg_right, inner_N_Y L 0 0 1 i]; ring
  have hf0 : 0 < ⟪(s0x_fac29 N.facets).N 0, -W⟫ := by
    rw [Fq 0, ffp_0]
    have : 0 < (k * b + h * e) + lam * (k * a - h * c) :=
      add_pos (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)) (mul_pos hlam_pos H.x0F4)
    nlinarith only [hD, this]
  have hf1 : 0 < ⟪(s0x_fac29 N.facets).N 1, -W⟫ := by
    rw [Fq 1, ffp_1]; nlinarith only [H.hh, hD]
  have hf2 : ⟪(s0x_fac29 N.facets).N 2, -W⟫ = 0 := by
    rw [Fq 2, ffp_2]
    have h0 : p + lam * q = 0 := by linarith
    have heq : 1 * (b * (1 - k) - -e * (1 - h)) + lam * (-c * (1 - h) - -a * (1 - k)) -
        0 * (-a * -e - -c * b) = p + lam * q := by dsimp only [p, q]; ring
    rw [heq, h0, mul_zero]
  have hf2' : 0 < ⟪(s0x_fac29 N.facets).N 2, x 3 - x 1⟫ := by
    rw [Fq2 2, ffp_2]
    have heq : -(N.D ^ 2) * (0 * (b * (1 - k) - -e * (1 - h)) + 0 * (-c * (1 - h) - -a * (1 - k)) -
        1 * (-a * -e - -c * b)) = N.D ^ 2 * M := by dsimp only [M]; ring
    rw [heq]; exact mul_pos hD hM
  have hf3 : ⟪(s0x_fac29 N.facets).N 3, -W⟫ < 0 := by
    rw [Fq 3, ffp_3]
    have h_id : (-q) * ((1 - b - h) - a * lam) = -(1 - h) * (M + q) := by
      calc (-q) * ((1 - b - h) - a * lam)
          = (-q) * (1 - b - h) - a * (lam * (-q)) := by ring
        _ = (-q) * (1 - b - h) - a * p := by rw [hmul]
        _ = -(1 - h) * (M + q) := by dsimp only [p, q, M]; ring
    have hneg : 1 * (1 - b - h) + (lam + 0) * -a < 0 := by
      have : (1 - b - h) - a * lam < 0 := by
        rcases lt_or_eq_of_le hh1 with hh' | hh'
        · have hpos : 0 < (1 - h) * (M + q) := mul_pos (sub_pos.2 hh') hMq
          have hlt : (-q) * ((1 - b - h) - a * lam) < 0 := by linarith
          exact neg_of_mul_neg_right hlt hnq.le
        · exfalso
          have : q = a * (1 - k) := by rw [hq_def, hh']; ring
          linarith [mul_pos H.ha (sub_pos.2 hk1)]
      linarith
    exact mul_neg_of_pos_of_neg hD hneg
  have hf4 : 0 < ⟪(s0x_fac29 N.facets).N 4, -W⟫ := by
    rw [Fq 4, ffp_4]; nlinarith only [mul_pos H.hk hlam_pos, hD, hlam_pos]
  have hf5 : ⟪(s0x_fac29 N.facets).N 5, -W⟫ = 0 := by
    rw [Fq 5, ffp_5]; ring
  have hf5' : ⟪(s0x_fac29 N.facets).N 5, x 3 - x 1⟫ < 0 := by
    rw [Fq2 5, ffp_5]; linarith
  have hf6_gt : 0 < g * lam - e := by
    have h_id : (-q) * (g * lam - e) = (1 - k) * (M + p) := by
      calc (-q) * (g * lam - e)
          = g * (lam * (-q)) - (-q) * e := by ring
        _ = g * p + q * e := by rw [hmul]; ring
        _ = (1 - k) * (M + p) := by dsimp only [p, q, g, M]; ring
    have : 0 < (1 - k) * (M + p) := mul_pos (sub_pos.2 hk1) (add_pos hM hp_pos)
    nlinarith only [h_id, hk1, hq, hp_pos, hMq]
  have hf6 : 0 < ⟪(s0x_fac29 N.facets).N 6, -W⟫ := by
    rw [Fq 6, ffp_6]
    have heq : (1 + 0) * -e + lam * (1 - -c - k) = g * lam - e := by dsimp only [g]; ring
    rw [heq]; exact mul_pos hD hf6_gt
  have hf8 : ⟪(s0x_fac29 N.facets).N 8, -W⟫ < 0 := by
    rw [Fq 8, ffp_8]
    exact mul_neg_of_pos_of_neg hD (by linarith [mul_pos H.hs hlam_pos])
  -- Depth signs at W:
  have hS_pos : 0 < s + t - 1 := by linarith [H.hst]
  have hYY : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hYW : 0 < ⟪x 5 - x 1, W⟫ := by
    have hT_eq : TT x a h c e k = (h * g) • (x 3 - x 4) - (a - h) • (g • (x 4 - x 1) + e • (x 5 - x 1)) := by
      unfold TT; dsimp only [g]; module
    have hgFY : 0 < g * ⟪x 4 - x 1, x 5 - x 1⟫ + e * ⟪x 5 - x 1, x 5 - x 1⟫ := by
      have hd : ⟪x 5 - x 1, TT x a h c e k⟫ =
          (h * g) * ⟪x 5 - x 1, x 3 - x 4⟫ -
            (a - h) * (g * ⟪x 4 - x 1, x 5 - x 1⟫ + e * ⟪x 5 - x 1, x 5 - x 1⟫) := by
        rw [hT_eq, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
            inner_add_right, real_inner_smul_right, real_inner_smul_right,
            real_inner_comm (x 5 - x 1) (x 4 - x 1)]
      have hterm : 0 < (h * g) * ⟪x 5 - x 1, x 3 - x 4⟫ := mul_pos (mul_pos H.hh hg) hYP
      have hprod : 0 < (a - h) * (g * ⟪x 4 - x 1, x 5 - x 1⟫ + e * ⟪x 5 - x 1, x 5 - x 1⟫) := by linarith
      exact pos_of_mul_pos_right hprod (sub_pos.2 hha).le
    have hdW : ⟪x 5 - x 1, W⟫ = ⟪x 4 - x 1, x 5 - x 1⟫ + lam * ⟪x 5 - x 1, x 5 - x 1⟫ := by
      rw [hW_def, inner_add_right, real_inner_smul_right, real_inner_comm (x 5 - x 1) (x 4 - x 1)]
    rw [hdW]
    have hterm : 0 < (g * lam - e) * ⟪x 5 - x 1, x 5 - x 1⟫ := mul_pos hf6_gt hYY
    have : 0 < g * (⟪x 4 - x 1, x 5 - x 1⟫ + lam * ⟪x 5 - x 1, x 5 - x 1⟫) := by linarith
    exact pos_of_mul_pos_right this hg.le
  have hPW : 0 < ⟪x 3 - x 4, W⟫ := by
    have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
      rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
    have hsW : s • W = -(x 5 - x 6) + (1 - t + s * lam) • (x 5 - x 1) := by
      dsimp only [W]; rw [hC_eq]; module
    have hd : s * ⟪x 3 - x 4, W⟫ =
        -⟪x 5 - x 6, x 3 - x 4⟫ + (1 - t + s * lam) * ⟪x 5 - x 1, x 3 - x 4⟫ := by
      rw [← real_inner_smul_right, hsW, inner_add_right, inner_neg_right, real_inner_smul_right,
          real_inner_comm (x 3 - x 4) (x 5 - x 6), real_inner_comm (x 3 - x 4) (x 5 - x 1)]
    have hterm : 0 < (1 - t + s * lam) * ⟪x 5 - x 1, x 3 - x 4⟫ :=
      mul_pos (add_pos (sub_pos.2 ht) (mul_pos H.hs hlam_pos)) hYP
    have : 0 < s * ⟪x 3 - x 4, W⟫ := by linarith
    exact pos_of_mul_pos_right this H.hs.le
  have z03 : ⟪x 0, -W⟫ < ⟪x 3, -W⟫ := by
    simp only [inner_neg_right]; rw [inner_sub_left] at hcon; linarith
  have z51 : ⟪x 5, -W⟫ < ⟪x 1, -W⟫ := by
    simp only [inner_neg_right]; rw [inner_sub_left] at hYW; linarith
  have z34 : ⟪x 3, -W⟫ < ⟪x 4, -W⟫ := by
    simp only [inner_neg_right]; rw [inner_sub_left] at hPW; linarith
  rcases le_or_gt t ((s - 1) * lam) with h7 | h7
  · -- Case 1: lam ≥ t/(s-1), rim 036415
    have hsm1 : 0 < s - 1 := sub_pos.2 hs
    have hBY : ⟪x 4 - x 6, x 5 - x 1⟫ < 0 := by
      have hB_eq : x 4 - x 6 = (1 - s) • (x 4 - x 1) - t • (x 5 - x 1) := by
        rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
      have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
        rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
      have hSY : (s + t - 1) • (x 5 - x 1) = (-s) • (x 4 - x 6) + (s - 1) • (x 5 - x 6) := by
        rw [hB_eq, hC_eq]; module
      have hd := congrArg (fun v => ⟪x 4 - x 6, v⟫) hSY
      rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hd
      have h1' : 0 < s * ⟪x 4 - x 6, x 4 - x 6⟫ := mul_pos H.hs hBB
      have h2' : (s - 1) * ⟪x 4 - x 6, x 5 - x 6⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsm1.le hOB.2.2
      have : (s + t - 1) * ⟪x 4 - x 6, x 5 - x 1⟫ < 0 := by linarith
      exact neg_of_mul_neg_right this hS_pos.le
    have hWeqB : (s - 1) • W = -(x 4 - x 6) + ((s - 1) * lam - t) • (x 5 - x 1) := by
      have hB_eq : x 4 - x 6 = (1 - s) • (x 4 - x 1) - t • (x 5 - x 1) := by
        rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
      dsimp only [W]; rw [hB_eq]; module
    have hUW : 0 < ⟪x 3 - x 6, W⟫ := by
      have hd : (s - 1) * ⟪x 3 - x 6, W⟫ =
          -⟪x 3 - x 6, x 4 - x 6⟫ + ((s - 1) * lam - t) * ⟪x 3 - x 6, x 5 - x 1⟫ := by
        rw [← real_inner_smul_right, hWeqB, inner_add_right, inner_neg_right, real_inner_smul_right]
      have h2' : 0 ≤ ((s - 1) * lam - t) * ⟪x 3 - x 6, x 5 - x 1⟫ := mul_nonneg (by linarith) hUY
      have : 0 < (s - 1) * ⟪x 3 - x 6, W⟫ := by linarith
      exact pos_of_mul_pos_right this hsm1.le
    have hBW : ⟪x 4 - x 6, W⟫ < 0 := by
      have hd : (s - 1) * ⟪x 4 - x 6, W⟫ =
          -⟪x 4 - x 6, x 4 - x 6⟫ + ((s - 1) * lam - t) * ⟪x 4 - x 6, x 5 - x 1⟫ := by
        rw [← real_inner_smul_right, hWeqB, inner_add_right, inner_neg_right, real_inner_smul_right]
      have h2' : ((s - 1) * lam - t) * ⟪x 4 - x 6, x 5 - x 1⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hBY.le
      have : (s - 1) * ⟪x 4 - x 6, W⟫ < 0 := by linarith
      exact neg_of_mul_neg_right this hsm1.le
    have z36 : ⟪x 3, -W⟫ < ⟪x 6, -W⟫ := by
      rw [inner_neg_right, inner_neg_right]; rw [inner_sub_left] at hUW; linarith
    have z64 : ⟪x 6, -W⟫ < ⟪x 4, -W⟫ := by
      rw [inner_neg_right, inner_neg_right]; rw [inner_sub_left] at hBW; linarith
    have hf7 : 0 < ⟪(s0x_fac29 N.facets).N 7, -W⟫ ∨
        (⟪(s0x_fac29 N.facets).N 7, -W⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N 7, x 3 - x 1⟫) := by
      rcases lt_or_eq_of_le h7 with h7_lt | h7_eq
      · left; rw [Fq 7, ffp_7]; exact mul_pos hD (by linarith)
      · right
        refine ⟨?_, ?_⟩
        · rw [Fq 7, ffp_7]; have : lam * (s - 1) - (1 + 0) * t = 0 := by linarith
          rw [this, mul_zero]
        · rw [Fq2 7, ffp_7]; have : -(N.D ^ 2) * (0 * (s - 1) - (0 + 1) * t) = N.D ^ 2 * t := by ring
          rw [this]; exact mul_pos hD H.ht
    exact hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj
      (rim036415 (q3 := 0) N hf0 hf1 hf2 hf2' hf3 hf4 hf5 hf5' hf6 hf7 hf8 z03 z36 z64 z51))
  · -- Case 2: lam < t/(s-1), rim 03415
    have hf7 : ⟪(s0x_fac29 N.facets).N 7, -W⟫ < 0 := by
      rw [Fq 7, ffp_7]; exact mul_neg_of_pos_of_neg hD (by linarith)
    exact hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj
      (rim03415 (q3 := 0) N hf0 hf1 hf2 hf2' hf3 hf4 hf5 hf5' hf6 hf7 hf8 z03 z34 z51))

/-- **`wall18_of`**: proves `Wall18N` from `Q58` antecedents. -/
theorem wall18_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hGA : ChamberGA.WallGAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hCK : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → N.h2 ≤ -N.a2)
    (hH4 : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0)
    (hU : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2))) :
    Wall18N N := by
  intro hs hq hJ hk1
  set a := -N.a0; set b := N.b0; set h := N.h0
  set c := -N.a2; set e := -N.b2; set k := N.h2
  set s := N.s; set t := N.t
  have H : Cvx a b h c e k s t := cvx_of N hD.ha2 hD.hb0
  have L : Lt N a b h c e k s t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : h ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : h < k := Edge34.hk_of H h1 hq
  have hha : h < a := hA.ha (by linarith) hhk
  have hHM : k * b + h * e < a * e + b * c := by
    have := hMH hs.le (by linarith) hhk; linarith [mul_comm b k]
  have hordS : (1 - t) * (k * a - h * c) < s * (k * b + h * e - k + h) := by
    have := hOS hs.le hq hJ; linarith
  have hLpos : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c) := by
    linarith only [mul_pos H.hs (sub_pos.2 hhk), hordS, hhk]
  have hck : k ≤ c := hCK hs hq
  have hg : 0 < 1 + c - k := by linarith
  have h4' : h * (1 + c) ≤ k * a := hH4 hs hq hJ
  have hu : 0 ≤ (1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k)) := hU hs hq hJ
  have hal : 0 < h * c + a * (1 - k) := by linarith
  have hJ' : a * (k - 1) - h * c < 0 := by linarith
  have hG : GuardT a b h c e k s t := ⟨hs, ht, hg, hhk, hha, hHM, hck, h4', hal, hu⟩
  have hF8 : 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)) := by
    have := Edge34.F8_aux H ht h1 hq; linarith
  have hCP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 :=
    WallGN.CP_nonpos N hN hD.hOB L H hs hhk hha hHM hordS
  obtain ⟨hAC, -⟩ := Transport.rowsC N hN hD.ha2 hD.hb0 L H ht hg hLpos hF8
  have hUC : ⟪x 3 - x 6, x 5 - x 6⟫ < 0 :=
    WallGN.UC_neg N hN hD.hOB hD.hZ L H ht hg hLpos hF8 hCP hAC
  have hhs : h * s ≤ a := (hGA hs.le (by linarith) hhk).has
  obtain ⟨hYP, -, -, hUY, hUB, -⟩ :=
    WallGN.wallGN_signs N hN hD.hOB hD.ha2 hD.hb0 L H hG hLpos hq hJ' hUC hhs
  have hYT : ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0 := by
    rcases le_or_gt 0 ((1 + c - k) * (b - 1) + e * (a - h)) with hm | hm
    · obtain ⟨h0T, hXT, hPT⟩ := Transport.rowsT N hN hD.ha2 hD.hb0 L H hG hm
      have e0 : x 0 - x 1 = h • (x 3 - x 4) - (a - h) • (x 4 - x 1) + b • (x 5 - x 1) := by
        rw [L.ha, L.hb, L.hh, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      have hd := congrArg (fun v => ⟪v, TT x a h c e k⟫) e0
      simp only [inner_add_left, inner_sub_left (_ • _) (_ • _), real_inner_smul_left] at hd
      have hby : b * ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0 := by
        nlinarith only [hd, h0T, hPT, hXT, H.hh, sub_pos.2 hha, hha]
      exact nonpos_of_mul_nonpos_right hby H.hb
    · exact (Transport.rowsT' N hN hD.ha2 hD.hb0 L H hG hm).2.1
  exact row18 N hN hD.hOB L H hs ht h1 hk1 hg hq hCP hYP hUY hUB hYT hha

end Minimality.H29.Row18
