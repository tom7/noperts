module

public import Minimality.Type29TiePar

/-!
# Type 29: the pentagon `20564` at the far end of the line of `234` (A175, sections 2c and 2e)

Setting: `Lt N a b h c e k s t`, `Cvx a b h c e k s t`, `t < 1`, `1 < s`, `0 < g = 1 + c - k`,
`q = a * (1 - k) - c * (1 - h) ≤ 0`, `J = a * (k - 1) - h * c < 0`.

Two lemmas:
* `row_D` (`k < 1`): at `D = x 2 - x 3`, if `0 < ⟪B, D⟫`, `0 < ⟪C, D⟫`, `0 < ⟪x 0 - x 5, D⟫`,
  then `⟪x 2 - x 4, D⟫ ≤ 0`. View `(D, -P, Y)` = `(x 2 - x 3, x 4 - x 3, x 5 - x 1)` on rim `20564`.
* `row_R` (`1 ≤ k`): the same with `Rn = -((1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1))`
  (a positive multiple of `R`, avoiding division by `g` and `1 - t + s * e / g`).
  View `(Rn, -P, Y)` on rim `20564`; at `k = 1` the form `023` vanishes, and `-P` decides it.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.Far
open Minimality.H29.Edge34 Minimality.EdgeTie Minimality.SVC Minimality.SVCC Minimality.LexCell

section geom
variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- The rim `20564` contradicts `z6 < z5 < z0` and `z6 < z4 < z2` for any 3-level lex view
    `(v0, v1, v2)` realizing the signs `U = {0, 1, 4, 5}`, `Dn = {2, 3, 6, 7, 8}`. -/
private lemma rim20564_contra (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets))
    {v0 v1 v2 : ℝ³}
    (hU : ∀ t ∈ ({0, 1, 4, 5} : Finset (Fin 9)),
      0 < ⟪(s0x_fac29 N.facets).N t, v0⟫ ∨
      ⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧
        (0 < ⟪(s0x_fac29 N.facets).N t, v1⟫ ∨
         ⟪(s0x_fac29 N.facets).N t, v1⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N t, v2⟫))
    (hDn : ∀ t ∈ ({2, 3, 6, 7, 8} : Finset (Fin 9)),
      0 < -⟪(s0x_fac29 N.facets).N t, v0⟫ ∨
      -⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧
        (0 < -⟪(s0x_fac29 N.facets).N t, v1⟫ ∨
         -⟪(s0x_fac29 N.facets).N t, v1⟫ = 0 ∧ 0 < -⟪(s0x_fac29 N.facets).N t, v2⟫))
    (hBD : 0 < ⟪x 4 - x 6, v0⟫)
    (hCD : 0 < ⟪x 5 - x 6, v0⟫)
    (h05D : 0 < ⟪x 0 - x 5, v0⟫)
    (h24D : 0 < ⟪x 2 - x 4, v0⟫) : False := by
  set F := s0x_fac29 N.facets with hF
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
    (c := (![2, 0, 5, 6, 4] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![2, 0, 5, 6, 4] : Fin 5 → Fin 7) := by decide
        exact h) (U := {0, 1, 4, 5}) (Dn := {2, 3, 6, 7, 8})
    (by unfold S0xCycUD; decide) v0 v1 v2 hU hDn
  have z64 : ⟪x 6, v0⟫ < ⟪x 4, v0⟫ := by rw [inner_sub_left] at hBD; linarith
  have z65 : ⟪x 6, v0⟫ < ⟪x 5, v0⟫ := by rw [inner_sub_left] at hCD; linarith
  have z50 : ⟪x 5, v0⟫ < ⟪x 0, v0⟫ := by rw [inner_sub_left] at h05D; linarith
  have z42 : ⟪x 4, v0⟫ < ⟪x 2, v0⟫ := by rw [inner_sub_left] at h24D; linarith
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have m1 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m1
      have m2 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m2
      have m3 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m3
      have m4 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m4
      simp at m1 m2 m3 m4
      linarith

/-- Exact evaluation of `⟪(s0x_fac29 N.facets).N i, Y N v0 v1 v2⟫ = N.D ^ 2 * ffp ... i`. -/
private lemma inner_N_Y (N : NF29 x) (L : Lt N a b h c e k s t) (v0 v1 v2 : ℝ) (i : Fin 9) :
    ⟪(s0x_fac29 N.facets).N i, Y N v0 v1 v2⟫ = N.D ^ 2 * ffp a b h c e k s t v0 v1 v2 i := by
  have hY : Y N v0 v1 v2 = (-v0) • (x 4 - x 1) + (-v1) • (x 5 - x 1) + (-v2) • (x 3 - x 1) := by
    simp only [Y]; module
  rw [hY, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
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

/-- **Row D (`A175.txt` §2e, `k < 1`)**: at `D = x 2 - x 3`, if `0 < ⟪B, D⟫`, `0 < ⟪C, D⟫`,
    and `0 < ⟪x 0 - x 5, D⟫`, then `⟪x 2 - x 4, D⟫ ≤ 0`. -/
theorem row_D (N : NF29 x) (hN : IsNopert (univ.image x))
    (L : Lt N a b h c e k s t) (hg : 0 < 1 + c - k)
    (hJ : a * (k - 1) - h * c < 0) (hk1 : k < 1)
    (hBD : 0 < ⟪x 4 - x 6, x 2 - x 3⟫)
    (hCD : 0 < ⟪x 5 - x 6, x 2 - x 3⟫)
    (h05D : 0 < ⟪x 0 - x 5, x 2 - x 3⟫) :
    ⟪x 2 - x 4, x 2 - x 3⟫ ≤ 0 := by
  by_contra h24
  push Not at h24
  have hD := stageG_D2pos N
  have hn : ¬ LexAny29 (s0x_fac29 N.facets) := fun hlex => hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj hlex)
  set F := s0x_fac29 N.facets with hF
  have p0 : 0 < ⟪F.N 0, x 2 - x 3⟫ := edge_pos F 0 (by decide) (by decide)
  have p1 : 0 < ⟪F.N 1, x 2 - x 3⟫ := by
    rw [hF, facing_eq, slk_015, slk_015]; refine mul_pos hD ?_; simp
    rw [show N.a0 = -a by linarith [L.ha], ← L.hh, show N.a2 = -c by linarith [L.hc], ← L.hk]; linarith
  have p4 : 0 < ⟪F.N 4, x 2 - x 3⟫ := edge_pos F 4 (by decide) (by decide)
  have p5 : 0 < ⟪F.N 5, x 2 - x 3⟫ := by
    rw [hF, facing_eq, slk_1456, slk_1456]; refine mul_pos hD ?_; simp
    rw [← L.hk]; linarith
  have z2 : ⟪F.N 2, x 2 - x 3⟫ = 0 := edge_zero F 2 (by decide) (by decide)
  have n2P : ⟪F.N 2, x 4 - x 3⟫ < 0 := edge_neg F 2 (by decide) (by decide)
  have n3 : ⟪F.N 3, x 2 - x 3⟫ < 0 := edge_neg F 3 (by decide) (by decide)
  have z6 : ⟪F.N 6, x 2 - x 3⟫ = 0 := edge_zero F 6 (by decide) (by decide)
  have z6P : ⟪F.N 6, x 4 - x 3⟫ = 0 := edge_zero F 6 (by decide) (by decide)
  have n6Y : ⟪F.N 6, x 5 - x 1⟫ < 0 := by
    rw [hF, facing_eq, slk_234, slk_234]; refine mul_neg_of_pos_of_neg hD ?_; simp
    rw [show N.a2 = -c by linarith [L.hc], ← L.hk]; linarith
  have n7 : ⟪F.N 7, x 2 - x 3⟫ < 0 := edge_neg F 7 (by decide) (by decide)
  have n8 : ⟪F.N 8, x 2 - x 3⟫ < 0 := edge_neg F 8 (by decide) (by decide)
  exact rim20564_contra N hn
    (fun i hi => by
      fin_cases i <;> first
        | exact absurd hi (by decide)
        | exact Or.inl p0
        | exact Or.inl p1
        | exact Or.inl p4
        | exact Or.inl p5)
    (fun i hi => by
      fin_cases i <;> first
        | exact absurd hi (by decide)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact z2, Or.inl (neg_pos.2 n2P)⟩
        | exact Or.inl (neg_pos.2 n3)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact z6, Or.inr ⟨by rw [neg_eq_zero]; exact z6P, neg_pos.2 n6Y⟩⟩
        | exact Or.inl (neg_pos.2 n7)
        | exact Or.inl (neg_pos.2 n8))
    hBD hCD h05D h24

/-- **Row R (`A175.txt` §§2c, 2e, `1 ≤ k`)**: at `Rn = -((1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1))`
    (a positive multiple of `R`), if `0 < ⟪B, Rn⟫`, `0 < ⟪C, Rn⟫`, and `0 < ⟪x 0 - x 5, Rn⟫`,
    then `⟪x 2 - x 4, Rn⟫ ≤ 0`. At `k = 1`, form `023` vanishes and `-P = x 4 - x 3` decides it. -/
theorem row_R (N : NF29 x) (hN : IsNopert (univ.image x))
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (ht1 : t < 1) (hg : 0 < 1 + c - k) (hh1 : h ≤ 1)
    (hk1 : 1 ≤ k)
    (hBR : 0 < ⟪x 4 - x 6, -((1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1))⟫)
    (hCR : 0 < ⟪x 5 - x 6, -((1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1))⟫)
    (h05R : 0 < ⟪x 0 - x 5, -((1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1))⟫) :
    ⟪x 2 - x 4, -((1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1))⟫ ≤ 0 := by
  by_contra h24
  push Not at h24
  have hD := stageG_D2pos N
  have hn : ¬ LexAny29 (s0x_fac29 N.facets) := fun hlex => hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj hlex)
  set F := s0x_fac29 N.facets with hF
  set g := 1 + c - k with hg_def
  set Rn : ℝ³ := -(g • (x 4 - x 1) + e • (x 5 - x 1)) with hRn_def
  have hRnY : Rn = Y N g e 0 := by simp only [hRn_def, Y]; module
  have p0 : 0 < ⟪F.N 0, Rn⟫ := by
    rw [hF, hRnY, inner_N_Y N L]; refine mul_pos hD ?_; simp [ffp]
    have h1 := mul_pos hg (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he))
    have h2 := mul_pos H.he H.x0F4
    linarith
  have p1 : 0 < ⟪F.N 1, Rn⟫ := by
    rw [hF, hRnY, inner_N_Y N L]; refine mul_pos hD ?_; simp [ffp]
    exact mul_pos hg H.hh
  have p4 : 0 < ⟪F.N 4, Rn⟫ := by
    rw [hF, hRnY, inner_N_Y N L]; refine mul_pos hD ?_; simp [ffp]
    exact mul_pos H.he H.hk
  have z5 : ⟪F.N 5, Rn⟫ = 0 := by
    rw [hF, hRnY, inner_N_Y N L]; simp [ffp]
  have p5P : 0 < ⟪F.N 5, x 4 - x 3⟫ := edge_pos F 5 (by decide) (by decide)
  have np2 : ⟪F.N 2, Rn⟫ ≤ 0 := by
    rw [hF, hRnY, inner_N_Y N L]; refine mul_nonpos_of_nonneg_of_nonpos hD.le ?_; simp [ffp]
    have hval : 0 ≤ (k - 1) * (b * g + e * (1 - h) + a * e) := by
      apply mul_nonneg (sub_nonneg.2 hk1)
      have h1 := mul_pos H.hb hg
      have h2 : 0 ≤ e * (1 - h) := mul_nonneg H.he.le (sub_nonneg.2 hh1)
      have h3 := mul_pos H.ha H.he
      linarith
    have e2 : g * (b * (1 - k) - -e * (1 - h)) + e * (-c * (1 - h) - -a * (1 - k)) - 0 * (-a * -e - -c * b) =
        -((k - 1) * (b * g + e * (1 - h) + a * e)) := by rw [hg_def]; ring
    linarith
  have n2P : ⟪F.N 2, x 4 - x 3⟫ < 0 := edge_neg F 2 (by decide) (by decide)
  have n3 : ⟪F.N 3, Rn⟫ < 0 := by
    rw [hF, hRnY, inner_N_Y N L]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]
    have h0_3 : b + h - 1 - a < 0 := by
      have := N.t345_0
      rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh] at this; linarith
    have hpos : 0 < g * (b + h - 1) + a * e := by
      rw [hg_def]
      nlinarith only [H.x2F3, h0_3, sub_nonneg.2 hk1]
    linarith
  have z6 : ⟪F.N 6, Rn⟫ = 0 := by
    rw [hF, hRnY, inner_N_Y N L]; simp only [ffp, hg_def, Fin.isValue, Matrix.cons_val]
    ring
  have z6P : ⟪F.N 6, x 4 - x 3⟫ = 0 := edge_zero F 6 (by decide) (by decide)
  have n6Y : ⟪F.N 6, x 5 - x 1⟫ < 0 := by
    rw [hF, facing_eq, slk_234, slk_234]; refine mul_neg_of_pos_of_neg hD ?_; simp
    rw [show N.a2 = -c by linarith [L.hc], ← L.hk]; linarith
  have n7 : ⟪F.N 7, Rn⟫ < 0 := by
    rw [hF, hRnY, inner_N_Y N L]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]
    linarith [H.x2F7]
  have n8 : ⟪F.N 8, Rn⟫ < 0 := by
    rw [hF, hRnY, inner_N_Y N L]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]
    nlinarith only [mul_pos hg (sub_pos.2 ht1), mul_pos H.he H.hs]
  exact rim20564_contra N hn
    (fun i hi => by
      fin_cases i <;> first
        | exact absurd hi (by decide)
        | exact Or.inl p0
        | exact Or.inl p1
        | exact Or.inl p4
        | exact Or.inr ⟨z5, Or.inl p5P⟩)
    (fun i hi => by
      fin_cases i <;> first
        | exact absurd hi (by decide)
        | (rcases lt_or_eq_of_le np2 with hlt | heq
           · exact Or.inl (neg_pos.2 hlt)
           · exact Or.inr ⟨by rw [neg_eq_zero]; exact heq, Or.inl (neg_pos.2 n2P)⟩)
        | exact Or.inl (neg_pos.2 n3)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact z6, Or.inr ⟨by rw [neg_eq_zero]; exact z6P, neg_pos.2 n6Y⟩⟩
        | exact Or.inl (neg_pos.2 n7)
        | exact Or.inl (neg_pos.2 n8))
    hBR hCR h05R h24

end geom

end Minimality.H29.Far
