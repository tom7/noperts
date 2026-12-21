module

public import Minimality.Type29WallGN

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.P1A205

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- Copy of `Transport.rim02365` with the facing of facet 2 allowed to vanish at `q` if it is
    positive at `x 3 - x 1`. -/
theorem rim02365L (N : NF29 x) {q : ℝ³} (f0 : ⟪(s0x_fac29 N.facets).N 0, q⟫ < 0) (f1 : ⟪(s0x_fac29 N.facets).N 1, q⟫ = 0)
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
      linarith


/-- Copy of `WallGN.rowUY'` with non-strict `hq`. -/
theorem rowUY0 (N : NF29 x) (hN : IsNopert (univ.image x)) (L : Lt N a b h c e k s t)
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
          nlinarith [hd, h0T, hPT, hXT, H.hh, hah]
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
      have : 0 < (-(k * a - h * c)) * ⟪x 4 - x 1, x 3 - x 4⟫ := by nlinarith [H.x0F4]
      nlinarith [H.x0F4]
    have hB_eq : x 4 - x 6 = (-(s - 1)) • (x 4 - x 1) + (-t) • (x 5 - x 1) := by
      rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
    have hBdot := congrArg (fun v => ⟪v, x 3 - x 4⟫) hB_eq
    simp only [inner_add_left, real_inner_smul_left] at hBdot
    nlinarith [H.ht]
  have hDY : ⟪x 2 - x 3, x 5 - x 1⟫ < 0 := by
    have hTeq : TT x a h c e k = (-(a * (k - 1) - h * c)) • (x 3 - x 4) + (a - h) • (x 2 - x 3) := by
      unfold TT
      rw [L.ha, L.hh, L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
    have hd := congrArg (fun v => ⟪x 5 - x 1, v⟫) hTeq
    simp only [inner_add_right, real_inner_smul_right] at hd
    have hc1 : ⟪x 5 - x 1, x 2 - x 3⟫ = ⟪x 2 - x 3, x 5 - x 1⟫ := real_inner_comm _ _
    have hc2 : ⟪x 5 - x 1, TT x a h c e k⟫ = ⟪TT x a h c e k, x 5 - x 1⟫ := real_inner_comm _ _
    nlinarith [mul_pos (neg_pos.2 hJ) hYP]
  have hCY : 0 < ⟪x 5 - x 6, x 5 - x 1⟫ := by
    have hYeq : (s + t - 1) • (x 5 - x 1) = (-s) • (x 4 - x 6) + (s - 1) • (x 5 - x 6) := by
      rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
    have hdC := congrArg (fun v => ⟪x 5 - x 6, v⟫) hYeq
    simp only [inner_add_right, real_inner_smul_right] at hdC
    have hCC : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ :=
      real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
    have hc1 : ⟪x 5 - x 6, x 4 - x 6⟫ = ⟪x 4 - x 6, x 5 - x 6⟫ := real_inner_comm _ _
    have : 0 < (s + t - 1) * ⟪x 5 - x 6, x 5 - x 1⟫ := by
      nlinarith [mul_pos hs1 hCC, mul_nonneg H.hs.le (neg_nonneg.2 hOB.2.2)]
    exact pos_of_mul_pos_right this hS.le
  have hUY := rowUY0 N hN L hs1 G.hg hq hCY hDY
  have hUB : ⟪x 3 - x 6, x 4 - x 6⟫ < 0 := by
    have hYeq : (s + t - 1) • (x 5 - x 1) = (-s) • (x 4 - x 6) + (s - 1) • (x 5 - x 6) := by
      rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
    have hd := congrArg (fun v => ⟪x 3 - x 6, v⟫) hYeq
    simp only [inner_add_right, real_inner_smul_right] at hd
    have : s * ⟪x 3 - x 6, x 4 - x 6⟫ < 0 := by
      have h1 : ⟪x 3 - x 6, x 5 - x 6⟫ < 0 := hUC
      nlinarith [mul_neg_of_pos_of_neg hs1 h1, mul_nonneg hS.le hUY]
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
