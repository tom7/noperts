module

public import Minimality.Type29PlanarRegion

/-!
# Type 29: the tie `k = 1 + c`, `s < 1`, `h ≤ 1`, `h < a` (`HT468a`, `A177.txt` §1)

Given `k = 1 + c`, `s < 1`, `h ≤ 1`, `h < a`, `Cvx`, and the three equal depths from
`Minimality.H29.edgeTieResid` (`ah1`):
`⟪x 0 - x 1, x 5 - x 1⟫ = ⟪x 2 - x 1, x 5 - x 1⟫ = ⟪x 4 - x 1, x 5 - x 1⟫`,
proves `LexAny29 (s0x_fac29 N.facets)` using two 3-level lex views (no `OB6` needed):
* `⟪x 2 - x 4, x 4 - x 1⟫ < 0`: view `(-D, -P, -Q)` on rim `05642` (adjacent minima `5, 6`).
* `0 ≤ ⟪x 2 - x 4, x 4 - x 1⟫`: view `(-W, Q, 0)` where `W = P - r • D`,
  `r = ⟪P, D⟫ / ⟪D, D⟫`, on rim `1235` or `12365` (adjacent minima `2, 3`).

Note: `Minimality.Type29Far` is imported directly (since `Type29FarRegion`, `Type29MoveRegion`,
and `Type29PlanarRegion` transitively depend on `Type29ChamberJ`, which does not compile against
`ht456-work`'s older `ChamberMH.WallMHN`).
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.TieKC
open Minimality.H29.Edge34 Minimality.EdgeTie Minimality.SVC Minimality.SVCC Minimality.LexCell

section geom
variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- Exact evaluation of `⟪(s0x_fac29 N.facets).N i, -(v0 • (x 4 - x 1) + v1 • (x 5 - x 1) + v2 • (x 3 - x 1))⟫`
    in terms of `ffp`. -/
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

/-- **T4 (`A177.txt` §1)**: on `k = 1 + c`, `s < 1`, `h ≤ 1`, `h < a`, with the equal-depth
    conclusion of `edgeTieResid.ah1`, `LexAny29 (s0x_fac29 N.facets)` holds. -/
theorem tieKC_lex (N : NF29 x) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hkc : k = 1 + c) (hs1 : s < 1) (hh1 : h ≤ 1) (hah : h < a)
    (hV : h * (1 + c + e) < k * (1 + a - b))
    (heq04 : ⟪x 0 - x 1, x 5 - x 1⟫ = ⟪x 4 - x 1, x 5 - x 1⟫)
    (heq24 : ⟪x 2 - x 1, x 5 - x 1⟫ = ⟪x 4 - x 1, x 5 - x 1⟫) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  have hD2 : 0 < N.D ^ 2 := stageG_D2pos N
  set F := s0x_fac29 N.facets with hF
  set P : ℝ³ := x 4 - x 1 with hP_def
  set D : ℝ³ := x 5 - x 1 with hD_def
  set Q : ℝ³ := x 3 - x 1 with hQ_def
  set E : ℝ³ := x 2 - x 4 with hE_def
  have hDD : 0 < ⟪D, D⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  set r : ℝ := ⟪P, D⟫ / ⟪D, D⟫ with hr_def
  set d : ℝ := e / k with hd_def
  set A : ℝ := 1 + a - h with hA_def
  have hA : 0 < A := by rw [hA_def]; linarith
  have hPD : ⟪P, D⟫ = r * ⟪D, D⟫ := by rw [hr_def, div_mul_cancel₀ _ hDD.ne']
  -- Coordinate expansions in origin x1
  have hx0 : x 0 - x 1 = (-a) • P + b • D + h • Q := by
    rw [hP_def, hD_def, hQ_def, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]
    rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh]; module
  have hx2 : x 2 - x 1 = (-c) • P + (-e) • D + k • Q := by
    rw [hP_def, hD_def, hQ_def, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]
    rw [show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk]; module
  have hx6 : x 6 - x 1 = s • P + t • D := by
    rw [hP_def, hD_def, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]
    rw [← L.hs, ← L.ht]; module
  have hQD : ⟪Q, D⟫ = (r + d) * ⟪D, D⟫ := by
    have e2 := congrArg (fun y => ⟪y, D⟫) hx2
    simp only [inner_add_left, real_inner_smul_left] at e2
    have e2' : k * ⟪Q, D⟫ = (k * r + e) * ⟪D, D⟫ := by
      rw [heq24, hPD] at e2
      have hkc' : k = 1 + c := hkc
      rw [hkc'] at e2 ⊢
      linarith only [e2]
    have e2'' : k * ⟪Q, D⟫ = k * ((r + d) * ⟪D, D⟫) := by
      rw [e2', hd_def]; field_simp [H.hk.ne']
    exact mul_left_cancel₀ H.hk.ne' e2''
  have hAr : A * r = b + h * d := by
    have e0 := congrArg (fun y => ⟪y, D⟫) hx0
    simp only [inner_add_left, real_inner_smul_left] at e0
    have e0' : (A * r - (b + h * d)) * ⟪D, D⟫ = 0 := by
      rw [heq04, hPD, hQD] at e0
      have : A * r = 1 * r + a * r - h * r := by rw [hA_def]; ring
      linarith only [e0, this]
    have := (mul_eq_zero.mp e0').resolve_right hDD.ne'
    linarith
  have hr0 : 0 < r := by
    have hpos : 0 < b + h * d := add_pos H.hb (mul_pos H.hh (div_pos H.he H.hk))
    exact pos_of_mul_pos_right (by linarith only [hAr, hpos]) hA.le
  have hr1 : r < 1 := by
    have hk_pos := H.hk
    have hbd : b + h * d < A := by
      have : k * (b + h * d) < k * A := by
        rw [hd_def]
        have : k * (b + h * (e / k)) = k * b + h * e := by field_simp [hk_pos.ne']
        rw [this, hA_def]
        rw [hkc] at hV ⊢
        linarith only [hV]
      exact lt_of_mul_lt_mul_left this hk_pos.le
    have : A * r < A * 1 := by linarith only [hAr, hbd]
    exact lt_of_mul_lt_mul_left this hA.le
  have hED : ⟪E, D⟫ = 0 := by
    have : E = (x 2 - x 1) - (x 4 - x 1) := by rw [hE_def]; abel
    rw [this, inner_sub_left]; linarith only [heq24]
  have hE_eq : E = k • (Q - P - d • D) := by
    have : E = (x 2 - x 1) - P := by rw [hE_def, hP_def]; abel
    rw [this, hx2, hd_def, hkc]; simp only [smul_sub, smul_smul]
    rw [mul_div_cancel₀ _ (by linarith only [H.hk, hkc] : 1 + c ≠ 0)]; module
  -- Case split on ⟪E, P⟫
  have hD_neg : -D = -((0 : ℝ) • (x 4 - x 1) + (1 : ℝ) • (x 5 - x 1) + (0 : ℝ) • (x 3 - x 1)) := by
    rw [hD_def]; module
  have hP_neg : -P = -((1 : ℝ) • (x 4 - x 1) + (0 : ℝ) • (x 5 - x 1) + (0 : ℝ) • (x 3 - x 1)) := by
    rw [hP_def]; module
  have hQ_neg : -Q = -((0 : ℝ) • (x 4 - x 1) + (0 : ℝ) • (x 5 - x 1) + (1 : ℝ) • (x 3 - x 1)) := by
    rw [hQ_def]; module
  rcases lt_or_ge ⟪E, P⟫ 0 with hEP | hEP
  · -- Case 1: ⟪E, P⟫ < 0, view (-D, -P, -Q) on rim 05642
    have h0D : 0 < ⟪F.N 0, -D⟫ := by
      rw [hF, hD_neg, inner_N_neg N L]
      refine mul_pos hD2 ?_; simp [ffp]; linarith [H.x0F4]
    have z1D : ⟪F.N 1, -D⟫ = 0 := by
      rw [hF, hD_neg, inner_N_neg N L]; simp [ffp]
    have p1P : 0 < ⟪F.N 1, -P⟫ := by
      rw [hF, hP_neg, inner_N_neg N L]
      refine mul_pos hD2 ?_; simp [ffp]; exact H.hh
    have n2D : ⟪F.N 2, -D⟫ < 0 := by
      rw [hF, hD_neg, inner_N_neg N L]
      refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]
      have : -c * (1 - h) - -a * (1 - k) = -c * A := by rw [hA_def, hkc]; ring
      nlinarith only [this, H.hc, hA]
    have n3D : ⟪F.N 3, -D⟫ < 0 := by
      rw [hF, hD_neg, inner_N_neg N L]
      refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]; exact H.ha
    have p4D : 0 < ⟪F.N 4, -D⟫ := by
      rw [hF, hD_neg, inner_N_neg N L]
      refine mul_pos hD2 ?_; simp [ffp]; exact H.hk
    have z5D : ⟪F.N 5, -D⟫ = 0 := by
      rw [hF, hD_neg, inner_N_neg N L]; simp [ffp]
    have z5P : ⟪F.N 5, -P⟫ = 0 := by
      rw [hF, hP_neg, inner_N_neg N L]; simp [ffp]
    have p5Q : 0 < ⟪F.N 5, -Q⟫ := by
      rw [hF, hQ_neg, inner_N_neg N L]
      refine mul_pos hD2 ?_; simp [ffp]
    have z6D : ⟪F.N 6, -D⟫ = 0 := by
      rw [hF, hD_neg, inner_N_neg N L]; simp [ffp, hkc]
    have n6P : ⟪F.N 6, -P⟫ < 0 := by
      rw [hF, hP_neg, inner_N_neg N L]
      refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]; exact H.he
    have n7D : ⟪F.N 7, -D⟫ < 0 := by
      rw [hF, hD_neg, inner_N_neg N L]
      refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]; linarith only [hs1]
    have n8D : ⟪F.N 8, -D⟫ < 0 := by
      rw [hF, hD_neg, inner_N_neg N L]
      refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]; exact H.hs
    obtain ⟨i, j, l, r', hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
      (c := (![0, 5, 6, 4, 2] : ZMod 5 → Fin 7))
      (by have h : Function.Injective (![0, 5, 6, 4, 2] : Fin 5 → Fin 7) := by decide
          exact h) (U := {0, 1, 4, 5}) (Dn := {2, 3, 6, 7, 8})
      (by unfold S0xCycUD; decide) (-D) (-P) (-Q)
      (by
        intro idx hi
        fin_cases idx <;> first
          | exact absurd hi (by decide)
          | exact Or.inl h0D
          | exact Or.inr ⟨z1D, Or.inl p1P⟩
          | exact Or.inl p4D
          | exact Or.inr ⟨z5D, Or.inr ⟨z5P, p5Q⟩⟩)
      (by
        intro idx hi
        fin_cases idx <;> first
          | exact absurd hi (by decide)
          | exact Or.inl (neg_pos.2 n2D)
          | exact Or.inl (neg_pos.2 n3D)
          | exact Or.inr ⟨by rw [neg_eq_zero]; exact z6D, Or.inl (neg_pos.2 n6P)⟩
          | exact Or.inl (neg_pos.2 n7D)
          | exact Or.inl (neg_pos.2 n8D))
    -- Depths at D (since simp strips negation from -D, -P):
    have z50 : ⟪x 0, D⟫ < ⟪x 5, D⟫ := by
      have : ⟪x 5 - x 0, D⟫ > 0 := by
        have e1 : x 5 - x 0 = D - (x 0 - x 1) := by rw [hD_def]; abel
        rw [e1, inner_sub_left, heq04, hPD]; nlinarith only [hDD, hr1]
      rw [inner_sub_left] at this; linarith
    have z64 : ⟪x 4, D⟫ < ⟪x 6, D⟫ := by
      have : ⟪x 6 - x 4, D⟫ > 0 := by
        have e1 : x 6 - x 4 = (x 6 - x 1) - P := by rw [hP_def]; abel
        rw [e1, hx6, inner_sub_left, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, hPD]
        have hst : 0 < t - (1 - s) * r := by nlinarith only [H.hst, hs1, hr1]
        nlinarith only [hDD, hst]
      rw [inner_sub_left] at this; linarith
    have z42_1 : ⟪x 2, D⟫ = ⟪x 4, D⟫ := by
      have := heq24; rw [inner_sub_left, inner_sub_left] at this; linarith
    have z40_1 : ⟪x 0, D⟫ = ⟪x 4, D⟫ := by
      have := heq04; rw [inner_sub_left, inner_sub_left] at this; linarith
    have z42_2 : ⟪x 2, P⟫ < ⟪x 4, P⟫ := by
      have : ⟪x 2 - x 4, P⟫ < 0 := hEP
      rw [inner_sub_left] at this; linarith
    have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r' = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r' = 4) ∨
        (i = 0 ∧ j = 1 ∧ l = 3 ∧ r' = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r' = 4) ∨
        (i = 1 ∧ j = 2 ∧ l = 3 ∧ r' = 4) := by omega
    rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rcases hc with hc | hc <;>
      · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
        have m1 := key_base m1; have m2 := key_base m2; have m3 := key_base m3; have m4 := key_base m4
        simp at m1 m2 m3 m4; linarith
    · rcases hc with hc | hc <;>
      · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
        have m1 := key_base m1; have m2 := key_base m2; have m3 := key_base m3; have m4 := key_base m4
        simp at m1 m2 m3 m4; linarith
    · rcases hc with hc | hc
      · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
        have m1 := key_base m1; have m2 := key_base m2; have m3 := key_base m3
        have m4 := key_tilt m4 (by simp; linarith)
        simp at m1 m2 m3 m4; linarith
      · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
        have m1 := key_base m1; have m2 := key_base m2; have m3 := key_base m3; have m4 := key_base m4
        simp at m1 m2 m3 m4; linarith
    · rcases hc with hc | hc
      · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
        have m1 := key_base m1; have m2 := key_base m2; have m3 := key_base m3
        have m4 := key_tilt m4 (by simp; linarith)
        simp at m1 m2 m3 m4; linarith
      · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
        have m1 := key_base m1; have m2 := key_base m2; have m3 := key_base m3; have m4 := key_base m4
        simp at m1 m2 m3 m4; linarith
    · rcases hc with hc | hc
      · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
        have m1 := key_base m1; have m2 := key_base m2; have m3 := key_base m3; have m4 := key_base m4
        simp at m1 m2 m3 m4; linarith
      · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
        have m1 := key_base m1; have m2 := key_base m2; have m3 := key_base m3
        have m4 := key_tilt m4 (by simp; linarith)
        simp at m1 m2 m3 m4; linarith
  · -- Case 2: 0 ≤ ⟪E, P⟫, view (-W, Q, 0) where W = P - r • D, rim 1235 or 12365
    set W : ℝ³ := P - r • D with hW_def
    have hWD : ⟪W, D⟫ = 0 := by rw [hW_def, inner_sub_left, real_inner_smul_left, hPD]; ring
    have hW_ne : W ≠ 0 := by
      intro h0
      have hP_eq : P = r • D := sub_eq_zero.mp h0
      have hpos : 0 < ⟪F.N 1, -P⟫ := by
        rw [hF, hP_neg, inner_N_neg N L]
        refine mul_pos hD2 ?_; simp [ffp]; exact H.hh
      have hzero : ⟪F.N 1, -P⟫ = 0 := by
        rw [hP_eq, inner_neg_right, real_inner_smul_right,
          edge_zero F 1 (by decide) (by decide), mul_zero, neg_zero]
      linarith
    have hWW : 0 < ⟪W, W⟫ := real_inner_self_pos.2 hW_ne
    have hPW : ⟪P, W⟫ = ⟪W, W⟫ := by
      have : P = W + r • D := by rw [hW_def]; abel
      rw [this, inner_add_left, real_inner_smul_left, real_inner_comm W D, hWD]; ring
    have hEW : ⟪E, W⟫ = ⟪E, P⟫ := by
      rw [hW_def, inner_sub_right, real_inner_smul_right, hED]; ring
    have hQW : ⟪Q, W⟫ = ⟪W, W⟫ + ⟪E, P⟫ / k := by
      have he1 : k • (Q - P - d • D) = E := hE_eq.symm
      have he2 := congrArg (fun y => ⟪y, W⟫) he1
      simp only [real_inner_smul_left, inner_sub_left] at he2
      rw [hPW, real_inner_comm W D, hWD, hEW] at he2
      have : k * ⟪Q, W⟫ = k * (⟪W, W⟫ + ⟪E, P⟫ / k) := by
        have hk' := H.hk.ne'; field_simp [hk']; linarith only [he2]
      exact mul_left_cancel₀ H.hk.ne' this
    -- Facet signs at (-W, Q, 0)
    have hnegW : -W = -((1 : ℝ) • (x 4 - x 1) + (-r) • (x 5 - x 1) + (0 : ℝ) • (x 3 - x 1)) := by
      rw [hW_def, hP_def, hD_def]; module
    have hposQ : Q = -((0 : ℝ) • (x 4 - x 1) + (0 : ℝ) • (x 5 - x 1) + (-1 : ℝ) • (x 3 - x 1)) := by
      rw [hQ_def]; module
    have p0W : 0 < ⟪F.N 0, -W⟫ := by
      rw [hF, hnegW, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp]
      have hH_eq : k * b + h * e = r * (k * A) := by
        have : k * (A * r) = k * (b + h * d) := congrArg (k * ·) hAr
        rw [hd_def] at this
        have h' : k * (b + h * (e / k)) = k * b + h * e := by field_simp [H.hk.ne']
        linarith only [this, h']
      have hval : 1 * (k * b - h * -e) + -r * (h * -c - k * -a) = r * (k - h) := by
        have : k * A - (k * a - h * c) = k - h := by rw [hA_def, hkc]; ring
        have h1 : 1 * (k * b - h * -e) + -r * (h * -c - k * -a) =
            (k * b + h * e) - r * (k * a - h * c) := by ring
        rw [h1, hH_eq, ← mul_sub, this]
      have hkh : 0 < k - h := by linarith only [hh1, H.hc, hkc]
      linarith only [hval, mul_pos hr0 hkh]
    have p1W : 0 < ⟪F.N 1, -W⟫ := by
      rw [hF, hnegW, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp]; exact H.hh
    have p2W : 0 < ⟪F.N 2, -W⟫ := by
      rw [hF, hnegW, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp]
      have e2 : 1 * (b * (1 - k) - -e * (1 - h)) + -r * (-c * (1 - h) - -a * (1 - k)) =
          e * (1 - h) + c * h * d := by
        have h1 : b - A * r = -(h * d) := by linarith only [hAr]
        have h2 : (1 - k) = -c := by linarith only [hkc]
        have h3 : (1 - k) * b + r * (c * (1 - h) - a * (1 - k)) = c * h * d := by
          rw [h2]
          have h4 : (-c) * b + r * (c * (1 - h) - a * (-c)) = -c * (b - A * r) := by
            rw [hA_def]; ring
          rw [h4, h1]; ring
        linarith only [h3]
      nlinarith only [e2, mul_nonneg H.he.le (sub_nonneg.2 hh1),
        mul_pos (mul_pos H.hc H.hh) (div_pos H.he H.hk)]
    have p3W : 0 < ⟪F.N 3, -W⟫ := by
      rw [hF, hnegW, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp]
      have e3 : 1 * (1 - b - h) + -r * -a = (1 - h) * (1 - r) + h * d := by
        have : 1 - b - h + a * r = (1 - h) * (1 - r) + (A * r - b) := by rw [hA_def]; ring
        linarith only [this, hAr]
      nlinarith only [e3, mul_nonneg (sub_nonneg.2 hh1) (sub_pos.2 hr1).le,
        mul_pos H.hh (div_pos H.he H.hk)]
    have n4W : ⟪F.N 4, -W⟫ < 0 := by
      rw [hF, hnegW, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]
      exact mul_pos hr0 H.hk
    have z5W : ⟪F.N 5, -W⟫ = 0 := by
      rw [hF, hnegW, inner_N_neg N L]; simp [ffp]
    have n5Q : ⟪F.N 5, Q⟫ < 0 := by
      rw [hF, hposQ, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]
    have n6W : ⟪F.N 6, -W⟫ < 0 := by
      rw [hF, hnegW, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp, hkc]
      exact H.he
    have n7W : ⟪F.N 7, -W⟫ < 0 := by
      rw [hF, hnegW, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]
      nlinarith only [H.hst, hs1, hr1]
    have h8W : ⟪F.N 8, -W⟫ = N.D ^ 2 * (t - 1 + s * r) := by
      rw [hF, hnegW, inner_N_neg N L]; simp only [ffp, Fin.isValue, Matrix.cons_val]; ring
    -- Depths at W (since simp strips negation from -W):
    have z12 : ⟪x 1, W⟫ < ⟪x 2, W⟫ := by
      have : 0 < ⟪x 2 - x 1, W⟫ := by
        have e1 : x 2 - x 1 = P + E := by rw [hP_def, hE_def]; abel
        rw [e1, inner_add_left, hPW, hEW]; linarith only [hWW, hEP]
      rw [inner_sub_left] at this; linarith
    have z13 : ⟪x 1, W⟫ < ⟪x 3, W⟫ := by
      have : 0 < ⟪x 3 - x 1, W⟫ := by
        rw [← hQ_def, hQW]; linarith only [hWW, div_nonneg hEP H.hk.le]
      rw [inner_sub_left] at this; linarith
    have z51 : ⟪x 5, W⟫ = ⟪x 1, W⟫ := by
      have : ⟪x 5 - x 1, W⟫ = 0 := by rw [← hD_def, real_inner_comm W D, hWD]
      rw [inner_sub_left] at this; linarith
    rcases lt_or_ge (t - 1 + s * r) 0 with h8 | h8
    · -- Subcase 2a: 356 < 0, rim 1235
      have n8W : ⟪F.N 8, -W⟫ < 0 := by rw [h8W]; exact mul_neg_of_pos_of_neg hD2 h8
      obtain ⟨i, j, l, r', hij, hjl, hlr, hr4, hc⟩ := exists_sep F hn (k := 4) (by norm_num)
        (c := (![1, 2, 3, 5] : ZMod 4 → Fin 7))
        (by have h : Function.Injective (![1, 2, 3, 5] : Fin 4 → Fin 7) := by decide
            exact h) (U := {0, 1, 2, 3}) (Dn := {4, 5, 6, 7, 8})
        (by unfold S0xCycUD; decide) (-W) Q 0
        (by
          intro idx hi
          fin_cases idx <;> first
            | exact absurd hi (by decide)
            | exact Or.inl p0W | exact Or.inl p1W | exact Or.inl p2W | exact Or.inl p3W)
        (by
          intro idx hi
          fin_cases idx <;> first
            | exact absurd hi (by decide)
            | exact Or.inl (neg_pos.2 n4W)
            | exact Or.inr ⟨by rw [neg_eq_zero]; exact z5W, Or.inl (neg_pos.2 n5Q)⟩
            | exact Or.inl (neg_pos.2 n6W)
            | exact Or.inl (neg_pos.2 n7W)
            | exact Or.inl (neg_pos.2 n8W))
      have : i = 0 ∧ j = 1 ∧ l = 2 ∧ r' = 3 := by omega
      rcases this with ⟨rfl, rfl, rfl, rfl⟩
      rcases hc with hc | hc <;>
      · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
        have m1 := key_base m1; have m2 := key_base m2; have m3 := key_base m3; have m4 := key_base m4
        simp at m1 m2 m3 m4; linarith
    · -- Subcase 2b: 356 ≥ 0 (tilt Q makes 356 > 0), rim 12365
      have p8Q : 0 < ⟪F.N 8, Q⟫ := by
        rw [hF, hposQ, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp]; exact H.hs
      have p8 : 0 < ⟪F.N 8, -W⟫ ∨ ⟪F.N 8, -W⟫ = 0 ∧ 0 < ⟪F.N 8, Q⟫ := by
        rcases h8.lt_or_eq with hlt | heq
        · left; rw [h8W]; exact mul_pos hD2 hlt
        · right; exact ⟨by rw [h8W, show t - 1 + s * r = 0 by linarith only [heq], mul_zero], p8Q⟩
      have z16 : ⟪x 1, W⟫ < ⟪x 6, W⟫ := by
        have : 0 < ⟪x 6 - x 1, W⟫ := by
          rw [hx6, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            hPW, real_inner_comm W D, hWD]
          nlinarith only [H.hs, hWW]
        rw [inner_sub_left] at this; linarith
      have z63 : ⟪x 6, W⟫ < ⟪x 3, W⟫ := by
        have : 0 < ⟪x 3 - x 6, W⟫ := by
          have e1 : x 3 - x 6 = Q - (x 6 - x 1) := by rw [hQ_def]; abel
          rw [e1, hx6, inner_sub_left, inner_add_left,
            real_inner_smul_left, real_inner_smul_left, hPW, real_inner_comm W D, hWD, hQW]
          nlinarith only [hs1, hWW, div_nonneg hEP H.hk.le]
        rw [inner_sub_left] at this; linarith
      obtain ⟨i, j, l, r', hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
        (c := (![1, 2, 3, 6, 5] : ZMod 5 → Fin 7))
        (by have h : Function.Injective (![1, 2, 3, 6, 5] : Fin 5 → Fin 7) := by decide
            exact h) (U := {0, 1, 2, 3, 8}) (Dn := {4, 5, 6, 7})
        (by unfold S0xCycUD; decide) (-W) Q 0
        (by
          intro idx hi
          fin_cases idx <;> first
            | exact absurd hi (by decide)
            | exact Or.inl p0W | exact Or.inl p1W | exact Or.inl p2W | exact Or.inl p3W
            | exact (by rcases p8 with hlt | ⟨heq, hq⟩
                        · exact Or.inl hlt
                        · exact Or.inr ⟨heq, Or.inl hq⟩))
        (by
          intro idx hi
          fin_cases idx <;> first
            | exact absurd hi (by decide)
            | exact Or.inl (neg_pos.2 n4W)
            | exact Or.inr ⟨by rw [neg_eq_zero]; exact z5W, Or.inl (neg_pos.2 n5Q)⟩
            | exact Or.inl (neg_pos.2 n6W)
            | exact Or.inl (neg_pos.2 n7W))
      have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r' = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r' = 4) ∨
          (i = 0 ∧ j = 1 ∧ l = 3 ∧ r' = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r' = 4) ∨
          (i = 1 ∧ j = 2 ∧ l = 3 ∧ r' = 4) := by omega
      rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      · rcases hc with hc | hc <;>
        · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
          have m1 := key_base m1; have m2 := key_base m2; have m3 := key_base m3; have m4 := key_base m4
          simp at m1 m2 m3 m4; linarith

end geom

section wall
variable {x : Fin 7 → ℝ³}

/-- **Wall KC**: for `s < 1` the edge `x1 x5` is not parallel to the facet 234. -/
def WallKCN (N : NF29 x) : Prop := N.s < 1 → N.a2 + N.h2 < 1

theorem wallKC_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1) (hA : ChamberHA.WallHAN N) : WallKCN N := by
  intro hs
  refine lt_of_le_of_ne (Minimality.SlabAH.a2_add_h2_le_one N hN hD ht) fun hk => ?_
  have hn : ¬ LexAny29 (s0x_fac29 N.facets) := fun h => hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj h)
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hc := neg_pos.2 hD.ha2
  have hhk : N.h0 < N.h2 := by linarith
  have ha := hA.ha (by linarith [mul_pos (neg_pos.2 N.ha0) hc, mul_nonneg hc.le (sub_nonneg.2 h1), congrArg (fun z => N.a0 * z) hk]) hhk
  rcases Minimality.SlabAH.slab_ah_boundary N hD hn hk with h | ⟨e0, e2⟩
  · linarith
  · refine hn (tieKC_lex N ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (cvx_of N hD.ha2 hD.hb0) (by linarith) hs h1 ha ?_ ?_ ?_)
    · have := hD.hV; unfold NF29.V at this; linarith
    · rw [inner_sub_left, inner_sub_left, e0]
    · rw [inner_sub_left, inner_sub_left, e2]

open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie

/-- The open statement `PlanarRegion.StageGOpen29Q35` with one more hypothesis, the wall `WallKCN`. -/
def StageGOpen29Q36 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ MoveRegion.RegionMoveN N → ¬ PlanarRegion.RegionPlanarN N → WallKCN N → False

theorem stageGOpen29Q35_of_Q36 (hQ : StageGOpen29Q36) : PlanarRegion.StageGOpen29Q35 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl
    (wallKC_of N hI hD ht hWA)

end wall

end Minimality.H29.TieKC
