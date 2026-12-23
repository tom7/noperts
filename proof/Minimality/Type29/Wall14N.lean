module

public import MathlibSubset
public import Minimality.Type29.PerpRim
public import Minimality.Type29.Transport

/-!
# Type 29: Quadratic wall `Wall14N` on `c ≤ k * s` (`A185` §3 / `HT484a` (c))

On the main side with `c ≤ k * s`:
1. `rowW` (self-contained reproof of `MoveRegion.rowW`, matching `Type29/MoveRegion.lean`).
2. `XY_neg`    : `⟪x 4 - x 1, x 5 - x 1⟫ < 0` (`A185` (10)).
3. `AX_nonpos` : `⟪x 2 - x 1, x 4 - x 1⟫ ≤ 0` (`A185` (11)).
4. `wall14`    : `0 < e * (a - h) - h * t * (1 + c - k)` and
                 `(k * s - c) * (1 - t) * (a - h) * (t * (1 + c - k) - (s - 1) * e) <
                  s * (t * (c - k) - (s - 1) * e) * (e * (a - h) - h * t * (1 + c - k))` (`A185` (14)).
5. `wall16`    : `A0 > D0 ∧ (A0 - D0)^2 > 4 * D0` (`A185` (16), eliminating `e` completely).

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

namespace Minimality.H29.Wall14N

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- Tiny perturbation lemma for `rowW`. -/
private lemma eps1 {p q : ℝ} (hp : p < 0) : ∃ d : ℝ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ε ≤ d → p + ε * q < 0 := by
  by_cases hq : q ≤ 0
  · exact ⟨1, one_pos, fun ε hε _ => by nlinarith⟩
  · push Not at hq
    refine ⟨-p / (2 * q), div_pos (neg_pos.2 hp) (by linarith), fun ε _ hε => ?_⟩
    have : ε * q ≤ (-p / (2 * q)) * q := mul_le_mul_of_nonneg_right hε hq.le
    have h2 : (-p / (2 * q)) * q = -p / 2 := by field_simp
    linarith

/-- Self-contained 4-cycle rim `1205`: `U = {0, 1}`, `Dn = {2, 3, 4, 5, 6, 7, 8}`. -/
private theorem rimW1205 (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) {v0 v1 : ℝ³}
    (U : ∀ i ∈ ({0, 1} : Finset (Fin 9)), 0 < ⟪(s0x_fac29 N.facets).N i, v0⟫)
    (Dn : ∀ i ∈ ({2, 3, 4, 5, 6, 7, 8} : Finset (Fin 9)),
      0 < -⟪(s0x_fac29 N.facets).N i, v0⟫ ∨
      (-⟪(s0x_fac29 N.facets).N i, v0⟫ = 0 ∧ 0 < -⟪(s0x_fac29 N.facets).N i, v1⟫))
    (z21 : ⟪x 2, v0⟫ < ⟪x 1, v0⟫) (z15 : ⟪x 1, v0⟫ < ⟪x 5, v0⟫) : False := by
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr4, hc⟩ := exists_sep _ hn (k := 4) (by norm_num)
    (c := (![1, 2, 0, 5] : ZMod 4 → Fin 7))
    (by have h : Function.Injective (![1, 2, 0, 5] : Fin 4 → Fin 7) := by decide
        exact h)
    (U := {0, 1}) (Dn := {2, 3, 4, 5, 6, 7, 8})
    (by unfold S0xCycUD; decide) v0 v1 0
    (fun m hm => Or.inl (U m hm))
    (fun m hm => (Dn m hm).imp id (fun h => ⟨h.1, Or.inl h.2⟩))
  have : i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3 := by omega
  rcases this with ⟨rfl, rfl, rfl, rfl⟩
  rcases hc with hc | hc <;>
  · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
    have b1 := key_base m1; have b2 := key_base m2; have b3 := key_base m3; have b4 := key_base m4
    simp at b1 b2 b3 b4; linarith

/-- Self-contained 5-cycle rim `12305`: `U = {0, 1, 2}`, `Dn = {3, 4, 5, 6, 7, 8}`. -/
private theorem rimW12305 (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) {v0 v1 : ℝ³}
    (U : ∀ i ∈ ({0, 1, 2} : Finset (Fin 9)),
      0 < ⟪(s0x_fac29 N.facets).N i, v0⟫ ∨
      (⟪(s0x_fac29 N.facets).N i, v0⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N i, v1⟫))
    (Dn : ∀ i ∈ ({3, 4, 5, 6, 7, 8} : Finset (Fin 9)),
      0 < -⟪(s0x_fac29 N.facets).N i, v0⟫ ∨
      (-⟪(s0x_fac29 N.facets).N i, v0⟫ = 0 ∧ 0 < -⟪(s0x_fac29 N.facets).N i, v1⟫))
    (z21 : ⟪x 2, v0⟫ < ⟪x 1, v0⟫) (z31 : ⟪x 3, v0⟫ < ⟪x 1, v0⟫)
    (z15 : ⟪x 1, v0⟫ < ⟪x 5, v0⟫) (z30 : ⟪x 3, v0⟫ < ⟪x 0, v0⟫) : False := by
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep _ hn (k := 5) (by norm_num)
    (c := (![1, 2, 3, 0, 5] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![1, 2, 3, 0, 5] : Fin 5 → Fin 7) := by decide
        exact h)
    (U := {0, 1, 2}) (Dn := {3, 4, 5, 6, 7, 8})
    (by unfold S0xCycUD; decide) v0 v1 0
    (fun m hm => (U m hm).imp id (fun h => ⟨h.1, Or.inl h.2⟩))
    (fun m hm => (Dn m hm).imp id (fun h => ⟨h.1, Or.inl h.2⟩))
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have b1 := key_base m1; have b2 := key_base m2; have b3 := key_base m3; have b4 := key_base m4
      simp at b1 b2 b3 b4; linarith

/-- Self-contained 4-cycle rim `1235`: `U = {0, 1, 2, 3}`, `Dn = {4, 5, 6, 7, 8}`. -/
private theorem rimW1235 (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) {v0 v1 : ℝ³}
    (U : ∀ i ∈ ({0, 1, 2, 3} : Finset (Fin 9)),
      0 < ⟪(s0x_fac29 N.facets).N i, v0⟫ ∨
      (⟪(s0x_fac29 N.facets).N i, v0⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N i, v1⟫))
    (Dn : ∀ i ∈ ({4, 5, 6, 7, 8} : Finset (Fin 9)),
      0 < -⟪(s0x_fac29 N.facets).N i, v0⟫ ∨
      (-⟪(s0x_fac29 N.facets).N i, v0⟫ = 0 ∧ 0 < -⟪(s0x_fac29 N.facets).N i, v1⟫))
    (z21 : ⟪x 2, v0⟫ < ⟪x 1, v0⟫) (z31 : ⟪x 3, v0⟫ < ⟪x 1, v0⟫)
    (z15 : ⟪x 1, v0⟫ < ⟪x 5, v0⟫) : False := by
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr4, hc⟩ := exists_sep _ hn (k := 4) (by norm_num)
    (c := (![1, 2, 3, 5] : ZMod 4 → Fin 7))
    (by have h : Function.Injective (![1, 2, 3, 5] : Fin 4 → Fin 7) := by decide
        exact h)
    (U := {0, 1, 2, 3}) (Dn := {4, 5, 6, 7, 8})
    (by unfold S0xCycUD; decide) v0 v1 0
    (fun m hm => (U m hm).imp id (fun h => ⟨h.1, Or.inl h.2⟩))
    (fun m hm => (Dn m hm).imp id (fun h => ⟨h.1, Or.inl h.2⟩))
  have : i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3 := by omega
  rcases this with ⟨rfl, rfl, rfl, rfl⟩
  rcases hc with hc | hc <;>
  · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
    have b1 := key_base m1; have b2 := key_base m2; have b3 := key_base m3; have b4 := key_base m4
    simp at b1 b2 b3 b4; linarith

/-- Reproof of `MoveRegion.rowW0` (strict `b' > 0, Y.W > 0, A.W < 0`). -/
private theorem rowW0 (N : NF29 x) (hN : IsNopert (univ.image x)) (L : Lt N a b h c e k s t)
    (H : Cvx a b h c e k s t) (hs : 1 < s) (hg : 0 < 1 + c - k) (h1 : h ≤ 1)
    (hq : a * (1 - k) - c * (1 - h) ≤ 0) (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    {a' b' : ℝ} (ha : 0 < a') (hb : 0 < b') (hab : s * b' < (1 - t) * a')
    (z5 : 0 < ⟪x 5 - x 1, b' • (x 5 - x 1) - a' • (x 4 - x 1)⟫)
    (z4 : ⟪x 4 - x 1, b' • (x 5 - x 1) - a' • (x 4 - x 1)⟫ < 0)
    (z3 : ⟪x 3 - x 1, b' • (x 5 - x 1) - a' • (x 4 - x 1)⟫ < 0)
    (z2 : ⟪x 2 - x 1, b' • (x 5 - x 1) - a' • (x 4 - x 1)⟫ < 0) : False := by
  have hn : ¬ LexAny29 (s0x_fac29 N.facets) := fun hlex => hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj hlex)
  have hD := stageG_D2pos N
  have eY : b' • (x 5 - x 1) - a' • (x 4 - x 1) = Y N a' (-b') 0 := by simp only [Y]; module
  have eZ : x 3 - x 1 = Y N 0 0 (-1) := by simp only [Y]; module
  have e0 : x 0 - x 1 = h • (x 3 - x 1) - a • (x 4 - x 1) + b • (x 5 - x 1) := by
    rw [L.ha, L.hb, L.hh, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  set W := b' • (x 5 - x 1) - a' • (x 4 - x 1) with hW
  have hK := H.x0F4
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hs1 := sub_pos.2 hs
  have y0 := congrArg (fun y => ⟪y, W⟫) e0
  simp only [inner_add_left, inner_sub_left (_ • _) (_ • _), real_inner_smul_left] at y0
  have d03 : ⟪x 3 - x 1, W⟫ < ⟪x 0 - x 1, W⟫ := by
    linarith [mul_nonneg (sub_nonneg.2 h1) (neg_pos.2 z3).le, mul_pos H.ha (neg_pos.2 z4), mul_pos H.hb z5]
  simp only [inner_sub_left (x _) (x _) W] at z5 z4 z3 z2 d03
  have F := fun i => inner_N_Y L a' (-b') 0 i
  have G := fun i => inner_N_Y L 0 0 (-1) i
  rw [← eY] at F; rw [← eZ] at G
  have p0 : 0 < ⟪(s0x_fac29 N.facets).N 0, W⟫ := by
    rw [F 0]; refine mul_pos hD ?_; simp [ffp]
    have : 0 < s * ((k * b + h * e) * a' - (k * a - h * c) * b') := by
      linarith only [mul_pos hL ha, mul_pos hK (sub_pos.2 hab)]
    linarith only [pos_of_mul_pos_right this H.hs.le]
  have p1 : 0 < ⟪(s0x_fac29 N.facets).N 1, W⟫ := by
    rw [F 1]; refine mul_pos hD ?_; simp [ffp]; linarith only [mul_pos H.hh ha]
  have n4 : ⟪(s0x_fac29 N.facets).N 4, W⟫ < 0 := by
    rw [F 4]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]; linarith only [mul_pos H.hk hb]
  have n5 : ⟪(s0x_fac29 N.facets).N 5, W⟫ = 0 := by rw [F 5]; simp [ffp]
  have n5' : ⟪(s0x_fac29 N.facets).N 5, x 3 - x 1⟫ < 0 := by
    rw [G 5]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]
  have n6 : ⟪(s0x_fac29 N.facets).N 6, W⟫ < 0 := by
    rw [F 6]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]; linarith only [mul_pos H.he ha, mul_pos hg hb]
  have n7 : ⟪(s0x_fac29 N.facets).N 7, W⟫ < 0 := by
    rw [F 7]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]; linarith only [mul_pos H.ht ha, mul_pos hs1 hb]
  have n8 : ⟪(s0x_fac29 N.facets).N 8, W⟫ < 0 := by
    rw [F 8]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]; linarith
  have p2' : 0 < ⟪(s0x_fac29 N.facets).N 2, x 3 - x 1⟫ := by
    rw [G 2]; refine mul_pos hD ?_; simp [ffp]; linarith
  have p3' : 0 < ⟪(s0x_fac29 N.facets).N 3, x 3 - x 1⟫ := by
    rw [G 3]; refine mul_pos hD ?_; simp [ffp]; linarith only [H.ha]
  have lnk : 0 ≤ a * ⟪(s0x_fac29 N.facets).N 2, W⟫ + (a * (1 - k) - c * (1 - h)) * ⟪(s0x_fac29 N.facets).N 3, W⟫ := by
    rw [F 2, F 3]
    have : 0 ≤ N.D ^ 2 * (a' * ((1 - h) * ((a * e + b * c) + (a * (1 - k) - c * (1 - h))))) :=
      mul_nonneg hD.le (mul_nonneg ha.le (mul_nonneg (sub_nonneg.2 h1) H.x5F2.le))
    refine le_of_le_of_eq this ?_; simp [ffp]; ring
  rcases lt_or_ge ⟪(s0x_fac29 N.facets).N 2, W⟫ 0 with n2 | p2
  · have n3 : ⟪(s0x_fac29 N.facets).N 3, W⟫ < 0 := by
      by_contra h'; push Not at h'
      linarith [mul_pos H.ha (neg_pos.2 n2), mul_nonneg (neg_nonneg.2 hq) h']
    exact rimW1205 N hn (v0 := W) (v1 := x 3 - x 1)
      (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact p0 | exact p1)
      (fun i hi => by
        fin_cases i <;> first
          | exact absurd hi (by decide)
          | exact Or.inl (neg_pos.2 n2)
          | exact Or.inl (neg_pos.2 n3)
          | exact Or.inl (neg_pos.2 n4)
          | exact Or.inr ⟨by rw [neg_eq_zero]; exact n5, neg_pos.2 n5'⟩
          | exact Or.inl (neg_pos.2 n6)
          | exact Or.inl (neg_pos.2 n7)
          | exact Or.inl (neg_pos.2 n8))
      (by linarith) (by linarith)
  · rcases lt_or_ge ⟪(s0x_fac29 N.facets).N 3, W⟫ 0 with n3 | p3
    · exact rimW12305 N hn (v0 := W) (v1 := x 3 - x 1)
        (fun i hi => by
          fin_cases i <;> first
            | exact absurd hi (by decide)
            | exact Or.inl p0 | exact Or.inl p1
            | exact (p2.lt_or_eq.elim Or.inl (fun h0 => Or.inr ⟨h0.symm, p2'⟩)))
        (fun i hi => by
          fin_cases i <;> first
            | exact absurd hi (by decide)
            | exact Or.inl (neg_pos.2 n3)
            | exact Or.inl (neg_pos.2 n4)
            | exact Or.inr ⟨by rw [neg_eq_zero]; exact n5, neg_pos.2 n5'⟩
            | exact Or.inl (neg_pos.2 n6)
            | exact Or.inl (neg_pos.2 n7)
            | exact Or.inl (neg_pos.2 n8))
        (by linarith) (by linarith) (by linarith) (by linarith)
    · exact rimW1235 N hn (v0 := W) (v1 := x 3 - x 1)
        (fun i hi => by
          fin_cases i <;> first
            | exact absurd hi (by decide)
            | exact Or.inl p0 | exact Or.inl p1
            | exact (p2.lt_or_eq.elim Or.inl (fun h0 => Or.inr ⟨h0.symm, p2'⟩))
            | exact (p3.lt_or_eq.elim Or.inl (fun h0 => Or.inr ⟨h0.symm, p3'⟩)))
        (fun i hi => by
          fin_cases i <;> first
            | exact absurd hi (by decide)
            | exact Or.inl (neg_pos.2 n4)
            | exact Or.inr ⟨by rw [neg_eq_zero]; exact n5, neg_pos.2 n5'⟩
            | exact Or.inl (neg_pos.2 n6)
            | exact Or.inl (neg_pos.2 n7)
            | exact Or.inl (neg_pos.2 n8))
        (by linarith) (by linarith) (by linarith)

/-- Reproof of `MoveRegion.rowW` (allows `b' = 0` and `Y.W = 0`). -/
theorem rowW (N : NF29 x) (hN : IsNopert (univ.image x)) (L : Lt N a b h c e k s t)
    (H : Cvx a b h c e k s t) (hs : 1 < s) (hg : 0 < 1 + c - k) (h1 : h ≤ 1)
    (hq : a * (1 - k) - c * (1 - h) ≤ 0) (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    {a' b' : ℝ} (ha : 0 < a') (hb : 0 ≤ b') (hab : s * b' < (1 - t) * a')
    (z5 : 0 ≤ ⟪x 5 - x 1, b' • (x 5 - x 1) - a' • (x 4 - x 1)⟫)
    (z4 : ⟪x 4 - x 1, b' • (x 5 - x 1) - a' • (x 4 - x 1)⟫ < 0)
    (z3 : ⟪x 3 - x 1, b' • (x 5 - x 1) - a' • (x 4 - x 1)⟫ < 0) :
    0 ≤ ⟪x 2 - x 1, b' • (x 5 - x 1) - a' • (x 4 - x 1)⟫ := by
  by_contra z2
  push Not at z2
  have hyy : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  obtain ⟨d1, h1', k1⟩ := eps1 (q := ⟪x 4 - x 1, x 5 - x 1⟫) z4
  obtain ⟨d2, h2', k2⟩ := eps1 (q := ⟪x 3 - x 1, x 5 - x 1⟫) z3
  obtain ⟨d3, h3', k3⟩ := eps1 (q := ⟪x 2 - x 1, x 5 - x 1⟫) z2
  obtain ⟨d4, h4', k4⟩ := eps1 (q := s) (sub_neg.2 hab)
  set ε := min (min d1 d2) (min d3 d4)
  have h0 : 0 < ε := lt_min (lt_min h1' h2') (lt_min h3' h4')
  have l1 : ε ≤ d1 := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : ε ≤ d2 := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : ε ≤ d3 := (min_le_right _ _).trans (min_le_left _ _)
  have l4 : ε ≤ d4 := (min_le_right _ _).trans (min_le_right _ _)
  have eW : (b' + ε) • (x 5 - x 1) - a' • (x 4 - x 1) =
      (b' • (x 5 - x 1) - a' • (x 4 - x 1)) + ε • (x 5 - x 1) := by module
  refine rowW0 N hN L H hs hg h1 hq hL ha (b' := b' + ε) (by linarith) (by linarith only [k4 ε h0 l4])
    ?_ ?_ ?_ ?_ <;> rw [eW, inner_add_right, real_inner_smul_right]
  · linarith [mul_pos h0 hyy]
  · exact k1 ε h0 l1
  · exact k2 ε h0 l2
  · exact k3 ε h0 l3

/-- **`X.Y < 0`** on `c ≤ k * s` (`A185` (10)). -/
private theorem XY_neg (N : NF29 x) (hN : IsNopert (univ.image x)) (L : Lt N a b h c e k s t)
    (H : Cvx a b h c e k s t) (hs : 1 < s) (hg : 0 < 1 + c - k) (h1 : h ≤ 1)
    (hq : a * (1 - k) - c * (1 - h) ≤ 0) (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    (hcks : c ≤ k * s)
    (hCY : 0 < ⟪x 5 - x 6, x 5 - x 1⟫) (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ < 0)
    (hUY : 0 ≤ ⟪x 3 - x 6, x 5 - x 1⟫) :
    ⟪x 4 - x 1, x 5 - x 1⟫ < 0 := by
  by_contra hxy_ge
  push Not at hxy_ge
  have hYY : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  set ν := ⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫
  have hν_nn : 0 ≤ ν := div_nonneg hxy_ge hYY.le
  have hν_lt : s * ν < 1 - t := by
    have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
      rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
    have hd := congrArg (fun v => ⟪v, x 5 - x 1⟫) hC_eq
    simp only [inner_add_left, real_inner_smul_left] at hd
    have : 0 < ((1 - t) - s * ν) * ⟪x 5 - x 1, x 5 - x 1⟫ := by
      have hnv : ν * ⟪x 5 - x 1, x 5 - x 1⟫ = ⟪x 4 - x 1, x 5 - x 1⟫ := div_mul_cancel₀ _ hYY.ne'
      have h1' : s * (ν * ⟪x 5 - x 1, x 5 - x 1⟫) = s * ⟪x 4 - x 1, x 5 - x 1⟫ := by rw [hnv]
      linarith
    linarith only [pos_of_mul_pos_left this hYY.le]
  set W := ν • (x 5 - x 1) - (1 : ℝ) • (x 4 - x 1)
  have hYW : ⟪x 5 - x 1, W⟫ = 0 := by
    dsimp [W]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (x 4 - x 1)]
    have hnv : ν * ⟪x 5 - x 1, x 5 - x 1⟫ = ⟪x 4 - x 1, x 5 - x 1⟫ := div_mul_cancel₀ _ hYY.ne'
    linarith
  have hXW : ⟪x 4 - x 1, W⟫ < 0 := by
    -- Strict Cauchy-Schwarz for independent X, Y (x 4 - x 1, x 5 - x 1).
    have hW_ne : W ≠ 0 := by
      intro h0
      have h12 : N.E₁ = ν • N.E₂ := by
        have hsub : x 4 - x 1 = ν • (x 5 - x 1) := by
          dsimp [W] at h0; simpa [one_smul] using (sub_eq_zero.1 h0).symm
        rw [N.x1, N.x4, N.x5] at hsub; simp only [nfP] at hsub
        simpa using hsub
      have hdet : det3 N.E₁ N.E₂ N.E₃ = 0 := by
        rw [h12]; unfold det3 cross
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring
      exact N.hD hdet
    have hWW : 0 < ⟪W, W⟫ := real_inner_self_pos.2 hW_ne
    have hWW_eq : ⟪W, W⟫ = -⟪x 4 - x 1, W⟫ := by
      have h1' : ⟪ν • (x 5 - x 1) - (1 : ℝ) • (x 4 - x 1), W⟫ = -⟪x 4 - x 1, W⟫ := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hYW]; ring
      exact h1'
    linarith only [hWW, hWW_eq]
  have hUW : ⟪x 3 - x 6, W⟫ < 0 := by
    have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
      rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
    have hWeq : s • W = (x 5 - x 6) - (1 - t - s * ν) • (x 5 - x 1) := by
      dsimp [W]; rw [hC_eq]; module
    have hd := congrArg (fun v => ⟪x 3 - x 6, v⟫) hWeq
    simp only [inner_sub_right (x 3 - x 6), real_inner_smul_right] at hd
    have h1' : s * ⟪x 3 - x 6, W⟫ < 0 := by
      have hUW_neg : 0 ≤ (1 - t - s * ν) * ⟪x 3 - x 6, x 5 - x 1⟫ :=
        mul_nonneg (sub_pos.2 hν_lt).le hUY
      have h0 : s * ⟪x 3 - x 6, W⟫ = ⟪x 3 - x 6, x 5 - x 6⟫ - (1 - t - s * ν) * ⟪x 3 - x 6, x 5 - x 1⟫ := by
        have h := congrArg (fun v => ⟪x 3 - x 6, v⟫) hWeq
        rw [real_inner_smul_right, inner_sub_right (x 3 - x 6) (x 5 - x 6), real_inner_smul_right] at h
        exact h
      linarith only [h0, hUW_neg, hUC]
    exact neg_of_mul_neg_right h1' H.hs.le
  have hZW : ⟪x 3 - x 1, W⟫ < 0 := by
    have hZ_eq : x 3 - x 1 = (x 3 - x 6) + s • (x 4 - x 1) + t • (x 5 - x 1) := by
      rw [N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
    have hd := congrArg (fun v => ⟪v, W⟫) hZ_eq
    simp only [inner_add_left, real_inner_smul_left, hYW] at hd
    linarith only [mul_pos H.hs (neg_pos.2 hXW), hUW, hd, hXW]
  have hAW_ge := rowW N hN L H hs hg h1 hq hL one_pos hν_nn (by linarith) hYW.ge hXW hZW
  have hA_eq : x 2 - x 1 = k • (x 3 - x 6) + (k * s - c) • (x 4 - x 1) + (k * t - e) • (x 5 - x 1) := by
    rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
  have hd := congrArg (fun v => ⟪v, W⟫) hA_eq
  simp only [inner_add_left, real_inner_smul_left, hYW] at hd
  have : ⟪x 2 - x 1, W⟫ < 0 := by
    linarith only [mul_pos H.hk (neg_pos.2 hUW), mul_nonneg (sub_nonneg.2 hcks) (neg_pos.2 hXW).le,
      hAW_ge, hd, hUW, hcks, hXW]
  linarith

set_option maxHeartbeats 800000 in
/-- **`Wall14N`**: on `c ≤ k * s`, `e(a - h) - htg > 0` and the quadratic wall `(14)` holds (`A185` (14)). -/
theorem wall14 (N : NF29 x) (hN : IsNopert (univ.image x)) (L : Lt N a b h c e k s t)
    (H : Cvx a b h c e k s t) (hs : 1 < s) (ht1 : t < 1) (hg : 0 < 1 + c - k) (h1 : h ≤ 1)
    (hah : h < a) (hhs : h * s < a) (hq : a * (1 - k) - c * (1 - h) ≤ 0)
    (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    (hG : 0 < t * (c - k) - (s - 1) * e) (hcks : c ≤ k * s)
    (hCP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0) (hYP : 0 < ⟪x 5 - x 1, x 3 - x 4⟫)
    (hCY : 0 < ⟪x 5 - x 6, x 5 - x 1⟫) (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ < 0)
    (hUY : 0 ≤ ⟪x 3 - x 6, x 5 - x 1⟫)
    (hUB : ⟪x 3 - x 6, x 4 - x 6⟫ < 0)
    (hYT : ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0) :
    0 < e * (a - h) - h * t * (1 + c - k) ∧
    (k * s - c) * (1 - t) * (a - h) * (t * (1 + c - k) - (s - 1) * e) <
      s * (t * (c - k) - (s - 1) * e) * (e * (a - h) - h * t * (1 + c - k)) := by
  have hs1 : 0 < s - 1 := sub_pos.2 hs
  have ht0 : 0 < 1 - t := sub_pos.2 ht1
  have hah_pos : 0 < a - h := sub_pos.2 hah
  have hahs_pos : 0 < a - h * s := sub_pos.2 hhs
  have hYY : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hXX : 0 < ⟪x 4 - x 1, x 4 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hXY := XY_neg N hN L H hs hg h1 hq hL hcks hCY hUC hUY
  -- Normalized coordinates (dividing by Y^2 > 0)
  set z := -⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫
  set xv := ⟪x 4 - x 1, x 4 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫
  set u := ⟪x 3 - x 6, x 4 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫
  have hz_pos : 0 < z := div_pos (neg_pos.2 hXY) hYY
  have hUX : 0 < ⟪x 3 - x 6, x 4 - x 1⟫ := by
    have hXeq : (s + t - 1) • (x 4 - x 1) = (-(1 - t)) • (x 4 - x 6) + (-t) • (x 5 - x 6) := by
      rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
    have hd := congrArg (fun v => ⟪x 3 - x 6, v⟫) hXeq
    simp only [inner_add_right, real_inner_smul_right] at hd
    exact pos_of_mul_pos_right (a := s + t - 1) (by
      have h1' : 0 < -(1 - t) * ⟪x 3 - x 6, x 4 - x 6⟫ := by nlinarith only [ht0, hUB]
      have h2' : 0 < -t * ⟪x 3 - x 6, x 5 - x 6⟫ := by nlinarith only [H.ht, hUC]
      have h0 : (s + t - 1) * ⟪x 3 - x 6, x 4 - x 1⟫ =
          -(1 - t) * ⟪x 3 - x 6, x 4 - x 6⟫ + -t * ⟪x 3 - x 6, x 5 - x 6⟫ := by
        have := congrArg (fun v => ⟪x 3 - x 6, v⟫) hXeq
        rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right] at this
        exact this
      linarith only [h0, h1', h2']) (by linarith only [H.hst])
  have hu_pos : 0 < u := div_pos hUX hYY
  -- (11) A.X ≤ 0 from rowW with a' = 1, b' = 0.
  have hZX : 0 < ⟪x 3 - x 1, x 4 - x 1⟫ := by
    have hXP : 0 ≤ ⟪x 4 - x 1, x 3 - x 4⟫ := by
      have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
        rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
      have hd := congrArg (fun v => ⟪v, x 3 - x 4⟫) hC_eq
      simp only [inner_add_left, real_inner_smul_left] at hd
      have hmul : 0 ≤ s * ⟪x 4 - x 1, x 3 - x 4⟫ := by
        have h1' : 0 ≤ (1 - t) * ⟪x 5 - x 1, x 3 - x 4⟫ := mul_nonneg ht0.le hYP.le
        linarith [hd, hCP]
      exact nonneg_of_mul_nonneg_right hmul H.hs
    have : x 3 - x 1 = (x 3 - x 4) + (x 4 - x 1) := by module
    rw [this, inner_add_left, real_inner_comm (x 4 - x 1) (x 3 - x 4)]; linarith only [hXX, hXP]
  have hAX_ge := rowW N hN L H hs hg h1 hq hL one_pos le_rfl (by linarith)
    (by simp only [zero_smul, one_smul, zero_sub, inner_neg_right]; rw [real_inner_comm]; linarith only [hXY])
    (by simp only [zero_smul, one_smul, zero_sub, inner_neg_right]; linarith only [hXX])
    (by simp only [zero_smul, one_smul, zero_sub, inner_neg_right]; linarith only [hZX])
  simp only [zero_smul, one_smul, zero_sub, inner_neg_right] at hAX_ge
  have hAX : ⟪x 2 - x 1, x 4 - x 1⟫ ≤ 0 := by linarith
  set r := k * s - c
  set f := k * t - e
  set G := t * (c - k) - (s - 1) * e
  set g := 1 + c - k
  have hf_id : (s - 1) * f = G + t * r := by dsimp [f, G, r]; ring
  have hr_nn : 0 ≤ r := sub_nonneg.2 hcks
  have hck_pos : 0 < c - k := by
    have : 0 < t * (c - k) := by linarith only [mul_pos hs1 H.he, hG]
    exact pos_of_mul_pos_right this H.ht.le
  -- (12a): g(a - hs)z ≤ e(a - h) - htg
  have h12a : g * (a - h * s) * z ≤ e * (a - h) - h * t * g := by
    have hTeq2 : TT x a h c e k =
        (h * g) • (x 3 - x 6) + (-(g * (a - h * s))) • (x 4 - x 1) +
        (h * t * g - e * (a - h)) • (x 5 - x 1) := by
      unfold TT; dsimp [g]
      rw [L.ha, L.hh, L.hc, L.he, L.hk, L.hs, L.ht, N.x1, N.x3, N.x4, N.x5, N.x6]
      simp only [nfP]; module
    have hd := congrArg (fun v => ⟪x 5 - x 1, v⟫) hTeq2
    simp only [inner_add_right, real_inner_smul_right] at hd
    have hc1 : ⟪x 5 - x 1, x 3 - x 6⟫ = ⟪x 3 - x 6, x 5 - x 1⟫ := real_inner_comm _ _
    have hc2 : ⟪x 5 - x 1, x 4 - x 1⟫ = ⟪x 4 - x 1, x 5 - x 1⟫ := real_inner_comm _ _
    have hzz : z * ⟪x 5 - x 1, x 5 - x 1⟫ = -⟪x 4 - x 1, x 5 - x 1⟫ := div_mul_cancel₀ _ hYY.ne'
    have hmul : (g * (a - h * s) * z - (e * (a - h) - h * t * g)) * ⟪x 5 - x 1, x 5 - x 1⟫ ≤ 0 := by
      have hterm1 : (g * (a - h * s) * z) * ⟪x 5 - x 1, x 5 - x 1⟫ =
          -(g * (a - h * s)) * ⟪x 4 - x 1, x 5 - x 1⟫ := by
        calc (g * (a - h * s) * z) * ⟪x 5 - x 1, x 5 - x 1⟫
            = g * (a - h * s) * (z * ⟪x 5 - x 1, x 5 - x 1⟫) := by ring
          _ = g * (a - h * s) * (-⟪x 4 - x 1, x 5 - x 1⟫) := by rw [hzz]
          _ = -(g * (a - h * s)) * ⟪x 4 - x 1, x 5 - x 1⟫ := by ring
      have hterm2 : 0 ≤ h * g * ⟪x 3 - x 6, x 5 - x 1⟫ := mul_nonneg (mul_pos H.hh hg).le hUY
      have hd' : ⟪x 5 - x 1, TT x a h c e k⟫ =
          h * g * ⟪x 3 - x 6, x 5 - x 1⟫ +
          -(g * (a - h * s)) * ⟪x 4 - x 1, x 5 - x 1⟫ +
          (h * t * g - e * (a - h)) * ⟪x 5 - x 1, x 5 - x 1⟫ := by
        rw [hd, hc1, hc2]
      linarith only [hYT, hd', hterm1, hterm2]
    linarith only [nonpos_of_mul_nonpos_left hmul hYY]
  have hbr_pos : 0 < e * (a - h) - h * t * g := by
    linarith only [mul_pos (mul_pos hg hahs_pos) hz_pos, h12a]
  -- (12b): ku + rx ≤ fz
  have h12b : k * u + r * xv ≤ f * z := by
    have hA_eq : x 2 - x 1 = k • (x 3 - x 6) + r • (x 4 - x 1) + f • (x 5 - x 1) := by
      dsimp [r, f]
      rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5, N.x6]
      simp only [nfP]; rw [← L.hs, ← L.ht]; module
    have hd := congrArg (fun v => ⟪v, x 4 - x 1⟫) hA_eq
    simp only [inner_add_left, real_inner_smul_left] at hd
    have hmul : (k * u + r * xv - f * z) * ⟪x 5 - x 1, x 5 - x 1⟫ ≤ 0 := by
      have h1' : u * ⟪x 5 - x 1, x 5 - x 1⟫ = ⟪x 3 - x 6, x 4 - x 1⟫ := div_mul_cancel₀ _ hYY.ne'
      have h2' : xv * ⟪x 5 - x 1, x 5 - x 1⟫ = ⟪x 4 - x 1, x 4 - x 1⟫ := div_mul_cancel₀ _ hYY.ne'
      have h3' : z * ⟪x 5 - x 1, x 5 - x 1⟫ = -⟪x 4 - x 1, x 5 - x 1⟫ := div_mul_cancel₀ _ hYY.ne'
      have hc1 : ⟪x 5 - x 1, x 4 - x 1⟫ = ⟪x 4 - x 1, x 5 - x 1⟫ := real_inner_comm _ _
      have hsum : (k * u + r * xv - f * z) * ⟪x 5 - x 1, x 5 - x 1⟫ =
          k * ⟪x 3 - x 6, x 4 - x 1⟫ + r * ⟪x 4 - x 1, x 4 - x 1⟫ + f * ⟪x 5 - x 1, x 4 - x 1⟫ := by
        rw [show (k * u + r * xv - f * z) * ⟪x 5 - x 1, x 5 - x 1⟫ =
          k * (u * ⟪x 5 - x 1, x 5 - x 1⟫) + r * (xv * ⟪x 5 - x 1, x 5 - x 1⟫) -
          f * (z * ⟪x 5 - x 1, x 5 - x 1⟫) by ring, h1', h2', h3', hc1]; ring
      linarith only [hAX, hd, hsum]
    linarith only [nonpos_of_mul_nonpos_left hmul hYY]
  -- (13): s G z > r (1 - t) (t - (s - 1) z)
  have h13 : r * (1 - t) * (t - (s - 1) * z) < s * G * z := by
    have hXP_eq : ⟪x 4 - x 1, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ = u + (s - 1) * xv - t * z := by
      have hP : x 3 - x 4 = (x 3 - x 6) + (s - 1) • (x 4 - x 1) + t • (x 5 - x 1) := by
        rw [N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
      have hd := congrArg (fun v => ⟪v, x 4 - x 1⟫) hP
      simp only [inner_add_left, real_inner_smul_left] at hd
      have hc1 : ⟪x 3 - x 4, x 4 - x 1⟫ = ⟪x 4 - x 1, x 3 - x 4⟫ := real_inner_comm _ _
      have hc2 : ⟪x 5 - x 1, x 4 - x 1⟫ = ⟪x 4 - x 1, x 5 - x 1⟫ := real_inner_comm _ _
      have h1' : u * ⟪x 5 - x 1, x 5 - x 1⟫ = ⟪x 3 - x 6, x 4 - x 1⟫ := div_mul_cancel₀ _ hYY.ne'
      have h2' : xv * ⟪x 5 - x 1, x 5 - x 1⟫ = ⟪x 4 - x 1, x 4 - x 1⟫ := div_mul_cancel₀ _ hYY.ne'
      have h3' : z * ⟪x 5 - x 1, x 5 - x 1⟫ = -⟪x 4 - x 1, x 5 - x 1⟫ := div_mul_cancel₀ _ hYY.ne'
      have hP' : ⟪x 4 - x 1, x 3 - x 4⟫ = ⟪x 3 - x 6, x 4 - x 1⟫ + (s - 1) * ⟪x 4 - x 1, x 4 - x 1⟫ + t * ⟪x 4 - x 1, x 5 - x 1⟫ := by
        rw [← hc1, hd, hc2]
      field_simp [hYY.ne']
      rw [show ⟪x 5 - x 1, x 5 - x 1⟫ * (u + (s - 1) * xv - t * z) =
        u * ⟪x 5 - x 1, x 5 - x 1⟫ + (s - 1) * (xv * ⟪x 5 - x 1, x 5 - x 1⟫) -
        t * (z * ⟪x 5 - x 1, x 5 - x 1⟫) by ring, h1', h2', h3', hP']; ring
    have hYP_lb : t - (s - 1) * z ≤ ⟪x 5 - x 1, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ := by
      have hP : x 3 - x 4 = (x 3 - x 6) + (s - 1) • (x 4 - x 1) + t • (x 5 - x 1) := by
        rw [N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
      have hd := congrArg (fun v => ⟪x 5 - x 1, v⟫) hP
      simp only [inner_add_right, real_inner_smul_right] at hd
      have hc1 : ⟪x 5 - x 1, x 3 - x 6⟫ = ⟪x 3 - x 6, x 5 - x 1⟫ := real_inner_comm _ _
      have hc2 : ⟪x 5 - x 1, x 4 - x 1⟫ = ⟪x 4 - x 1, x 5 - x 1⟫ := real_inner_comm _ _
      have hzz : z * ⟪x 5 - x 1, x 5 - x 1⟫ = -⟪x 4 - x 1, x 5 - x 1⟫ := div_mul_cancel₀ _ hYY.ne'
      have hmul : (t - (s - 1) * z) * ⟪x 5 - x 1, x 5 - x 1⟫ ≤ ⟪x 5 - x 1, x 3 - x 4⟫ := by
        rw [show (t - (s - 1) * z) * ⟪x 5 - x 1, x 5 - x 1⟫ =
          t * ⟪x 5 - x 1, x 5 - x 1⟫ - (s - 1) * (z * ⟪x 5 - x 1, x 5 - x 1⟫) by ring, hzz]
        have hd' : ⟪x 5 - x 1, x 3 - x 4⟫ = ⟪x 3 - x 6, x 5 - x 1⟫ + (s - 1) * ⟪x 4 - x 1, x 5 - x 1⟫ + t * ⟪x 5 - x 1, x 5 - x 1⟫ := by
          rw [hd, hc1, hc2]
        linarith only [hd', hUY]
      exact (le_div_iff₀ hYY).2 hmul
    have hCP_norm : (1 - t) * (⟪x 5 - x 1, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) ≤
        s * (⟪x 4 - x 1, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) := by
      have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
        rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
      have hd := congrArg (fun v => ⟪v, x 3 - x 4⟫) hC_eq
      simp only [inner_add_left, real_inner_smul_left] at hd
      have : (1 - t) * ⟪x 5 - x 1, x 3 - x 4⟫ ≤ s * ⟪x 4 - x 1, x 3 - x 4⟫ := by linarith
      have hdvd := div_le_div_of_nonneg_right this hYY.le
      rw [mul_div_assoc, mul_div_assoc] at hdvd
      exact hdvd
    have hrXP : r * (⟪x 4 - x 1, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) < G * z := by
      rw [hXP_eq]
      have hrid : r - k * (s - 1) = -(c - k) := by dsimp [r]; ring
      have hfid : (s - 1) * f - r * t = G := by linarith only [hf_id]
      nlinarith only [mul_nonneg hs1.le (sub_nonneg.2 h12b), mul_pos hck_pos hu_pos]
    have h_l : r * (1 - t) * (t - (s - 1) * z) ≤
        r * ((1 - t) * (⟪x 5 - x 1, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYP_lb ht0.le) hr_nn
    have h_m : r * ((1 - t) * (⟪x 5 - x 1, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫)) ≤
        s * (r * (⟪x 4 - x 1, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫)) := by
      have := mul_le_mul_of_nonneg_left hCP_norm hr_nn; linarith
    have h_r : s * (r * (⟪x 4 - x 1, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫)) < s * (G * z) :=
      mul_lt_mul_of_pos_left hrXP H.hs
    linarith
  -- (14): substitute the upper bound on z from h12a into h13!
  have h14 : r * (1 - t) * (a - h) * (t * g - (s - 1) * e) <
      s * G * (e * (a - h) - h * t * g) := by
    have hcoeff : 0 < s * G + r * (1 - t) * (s - 1) := by
      nlinarith only [mul_pos H.hs hG, mul_nonneg hr_nn (mul_pos ht0 hs1).le]
    have hstep1 : r * (1 - t) * t < (s * G + r * (1 - t) * (s - 1)) * z := by linarith
    have hstep2 : g * (a - h * s) * (r * (1 - t) * t) <
        (s * G + r * (1 - t) * (s - 1)) * (e * (a - h) - h * t * g) := by
      nlinarith only [mul_pos hg hahs_pos, h12a, hcoeff, h13, hg, hahs_pos]
    have hdiff :
        s * G * (e * (a - h) - h * t * g) - r * (1 - t) * (a - h) * (t * g - (s - 1) * e) =
        (s * G + r * (1 - t) * (s - 1)) * (e * (a - h) - h * t * g) -
        g * (a - h * s) * (r * (1 - t) * t) := by ring
    linarith
  exact ⟨hbr_pos, h14⟩

end Minimality.H29.Wall14N
