module

public import Minimality.Type24CoreWalls
public import Minimality.SegmentGerm

/-!
# Type24CorePieces: Carbon's pieces `P2a` and `P2b` as Lean region lemmas (Task GK)

Formalizes Carbon A91's `cell0164` corner-ray (`P2a`) and `0345`-ridge (`P2b`) region lemmas
via `SegmentGerm.not_wallE_of_germ_E1` / `not_wallE_of_germ_E0`:

* **GK1 (`not_wallE_0164_of_P2a`):** On `CbarIn x`, `0 < t0_nB x`, `t0_s8 x < 0`, `G_ab < 0`,
  `G_bc < 0`, and `min (-G_ab) (-G_bc) < ⟪x 4 - x 1, x 1 - x 2⟫`, at least one of
  `WallE_cell0164_t0_02_12 x F` or `WallE_cell0164_t5_12_62 x F` fails (hence `¬ CoreWallE x F`).
  Generic values use only `t0_02_12`; a single tie `z_4(r_2) = max(-G_ab, -G_bc)` is broken on
  `t0_02_12` or `t5_12_62` because `{x 0 - x 2, x 1 - x 2, x 6 - x 2}` spans `ℝ³`
  (`det3_e026_ne F`) while `0 < oblX2 x 4`.
* **GK2 (`not_wallE_0164t3_of_P2b`):** On `CbarIn x`, `oblX0 x 3 < oblX0 x 4`,
  `oblX2 x 4 < oblX2 x 3`, `oblX6 x 3 < oblX6 x 4`,
  `(oblX0 x 4 - oblX0 x 3) + (oblX2 x 4 - oblX2 x 3) < omega5 x * (oblX6 x 4 - oblX6 x 3)`,
  and `DepthPat (⟪x 0 - x 1, x 4 - x 3⟫) (⟪x 6 - x 1, x 4 - x 3⟫) (⟪x 4 - x 1, x 4 - x 3⟫)`,
  `WallE_cell0164_t3_03_43 x F` fails (hence `¬ CoreWallE x F`).
* **GK3 (`not_wallE_0164_of_P2a_tie`):** Branch 2 of `P2a` (`G_bc = 0`, `G_ab < 0`, `G_ac < 0`,
  `z_4(r_2) ≠ 0`, `z_4(r_2) ≠ -G_ab`), where `¬ WallE_cell0164_t0_02_12 x F` holds via
  `GermAtE1` using the edge `1–6` tie broken at `E0 = x 0 - x 2`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.TwoCone

namespace Minimality.T24.Cell

variable {x : Fin 7 → ℝ³}

/-- Numerator of the facet-`8` inner product at `x 1 - x 2`:
`⟪-F.N 8, x 1 - x 2⟫` has the sign of `-t0_s8 x`. -/
noncomputable def t0_s8 (x : Fin 7 → ℝ³) : ℝ :=
  oblX0 x 4 * (oblX6 x 3 - 1) - oblX0 x 3 * (oblX6 x 4 - 1)

/-- Carbon's three crown-free depth patterns at `E1 = x 4 - x 3` for `cell0164` (`[0, 1, 6, 4]`). -/
def DepthPat (z0 z6 z4 : ℝ) : Prop :=
  (0 < z0 ∧ 0 < z6 ∧ min z0 z6 < z4 ∧ z4 ≠ max z0 z6) ∨
  (z0 * z6 < 0 ∧ z4 ≠ 0 ∧ z4 ≠ z0 ∧ z4 ≠ z6) ∨
  (z0 < 0 ∧ z6 < 0 ∧ z4 < max z0 z6 ∧ z4 ≠ min z0 z6)

/-! ## Facet germs at `r_2 := x 1 - x 2` for `cell0164.t0_02_12` and `cell0164.t5_12_62` -/

private lemma fac_pos_at_r2 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hnB : 0 < t0_nB x) (hs8 : t0_s8 x < 0) :
    0 < ⟪-F.N 3, x 1 - x 2⟫ ∧ 0 < ⟪F.N 4, x 1 - x 2⟫ ∧ 0 < ⟪-F.N 8, x 1 - x 2⟫ := by
  have T := type24OfFac F
  refine ⟨?_, ?_, ?_⟩
  · -- facet 3 (`0345`)
    have hDbc : 0 < t0_Delta_bc x := t0_Delta_bc_pos F
    have e4 := fac_eval F 3 4
    have e5 := fac_eval F 3 5
    rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e4
    rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e5
    have hmul : t0_Delta_bc x * ⟪-F.N 3, x 1 - x 2⟫ = t0_nB x * (-F.f 3 (x 1)) := by
      rw [inner_neg_left, ← F.hN 3 (x 1) (x 2)]
      unfold t0_Delta_bc t0_nB
      linear_combination oblX6 x 5 * e4 - oblX6 x 4 * e5
    have hf1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
    have hpos : 0 < t0_Delta_bc x * ⟪-F.N 3, x 1 - x 2⟫ := by rw [hmul]; nlinarith
    exact pos_of_mul_pos_right hpos hDbc.le
  · -- facet 4 (`046`)
    have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
    have e4 := fac_eval F 4 4
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
    have heq4 := T.eq4
    have hmul : oblX2 x 4 * ⟪F.N 4, x 1 - x 2⟫ = (oblX2 x 4 * omega4 x) * (-F.f 4 (x 1)) := by
      rw [← F.hN 4 (x 1) (x 2)]
      linear_combination e4 - F.f 4 (x 1) * heq4
    have hf1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
    have hω4 : 0 < omega4 x := hC.2.1
    have hpos : 0 < oblX2 x 4 * ⟪F.N 4, x 1 - x 2⟫ := by
      rw [hmul]; exact mul_pos (mul_pos hb4 hω4) (neg_pos.mpr hf1)
    exact pos_of_mul_pos_right hpos hb4.le
  · -- facet 8 (`346`)
    have hd8 : 0 < t0_d8 x := t0_d8_pos F
    have e3 := fac_eval F 8 3
    have e4 := fac_eval F 8 4
    rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
    rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
    have hmul : t0_d8 x * ⟪-F.N 8, x 1 - x 2⟫ = (-t0_s8 x) * (-F.f 8 (x 1)) := by
      rw [inner_neg_left, ← F.hN 8 (x 1) (x 2)]
      unfold t0_d8 t0_s8
      linear_combination oblX0 x 3 * e4 - oblX0 x 4 * e3
    have hf1 : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
    have hpos : 0 < t0_d8 x * ⟪-F.N 8, x 1 - x 2⟫ := by rw [hmul]; nlinarith
    exact pos_of_mul_pos_right hpos hd8.le

private lemma germ_fac_0164_t0_at_E1 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hnB : 0 < t0_nB x) (hs8 : t0_s8 x < 0) :
    GermAtE1 (wall_cell0164_t0_02_12 F).fac (wall_cell0164_t0_02_12 F).E0
      (wall_cell0164_t0_02_12 F).E1 := by
  have ⟨h3, h4, h8⟩ := fac_pos_at_r2 F hC hnB hs8
  intro i
  fin_cases i
  · exact Or.inl h3
  · exact Or.inl h4
  · exact Or.inl h8

private lemma germ_fac_0164_t5_at_E0 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hnB : 0 < t0_nB x) (hs8 : t0_s8 x < 0) :
    GermAtE0 (wall_cell0164_t5_12_62 F).fac (wall_cell0164_t5_12_62 F).E0
      (wall_cell0164_t5_12_62 F).E1 := by
  have ⟨h3, h4, h8⟩ := fac_pos_at_r2 F hC hnB hs8
  intro i
  fin_cases i
  · exact Or.inl h3
  · exact Or.inl h4
  · exact Or.inl h8

/-! ## Basis non-vanishing on `{x 0 - x 2, x 1 - x 2, x 6 - x 2}` -/

private lemma ne_zero_on_02_12_62 (F : S0xFac 9 s0x_S24 x) {v : ℝ³} (hv : v ≠ 0) :
    ⟪v, x 0 - x 2⟫ ≠ 0 ∨ ⟪v, x 1 - x 2⟫ ≠ 0 ∨ ⟪v, x 6 - x 2⟫ ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨h0, h1, h6⟩
  have hdet : det3 (x 0 - x 2) (x 1 - x 2) (x 6 - x 2) ≠ 0 := by
    have heq : det3 (x 0 - x 2) (x 1 - x 2) (x 6 - x 2) =
        -det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    rw [heq]
    exact neg_ne_zero.mpr (det3_e026_ne F)
  have hlin : ∀ u : ℝ³, ⟪v, u⟫ = 0 := by
    intro u
    let e0 := x 0 - x 2
    let e1 := x 1 - x 2
    let e6 := x 6 - x 2
    let D := det3 e0 e1 e6
    have hu : D • u = det3 u e1 e6 • e0 + det3 e0 u e6 • e1 +
        det3 e0 e1 u • e6 := by
      ext k
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl <;>
        dsimp only [D, e0, e1, e6] <;>
        simp only [det3_expand, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] <;> ring
    have hDu : D * ⟪v, u⟫ = 0 := by
      have e : D * ⟪v, u⟫ = ⟪v, D • u⟫ := by rw [inner_smul_right]
      rw [e, hu, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right, h0, h1, h6]
      ring
    exact (mul_eq_zero.mp hDu).resolve_left hdet
  have hvv := hlin v
  rw [real_inner_self_eq_norm_sq] at hvv
  exact hv (norm_eq_zero.mp (sq_eq_zero_iff.mp hvv))

private lemma x4_sub_x0_ne (F : S0xFac 9 s0x_S24 x) : x 4 - x 0 ≠ 0 := by
  intro h
  have T := type24OfFac F
  have h4 := T.rep 4
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have e := congrArg (fun w => det3 (x 0 - x 1) (w - x 1) (x 6 - x 1)) (sub_eq_zero.mp h)
  have e4 : x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
      oblX6 x 4 • (x 6 - x 1) := by rw [h4]; abel
  rw [e4] at e
  have hdet4 : det3 (x 0 - x 1) (oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
      oblX6 x 4 • (x 6 - x 1)) (x 6 - x 1) =
      oblX2 x 4 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hdet0 : det3 (x 0 - x 1) (x 0 - x 1) (x 6 - x 1) = 0 := by
    simp only [det3_expand]; ring
  rw [hdet4, hdet0] at e
  have hne := (mul_eq_zero.mp e).resolve_right (det3_e026_ne F)
  linarith

private lemma x4_sub_x6_ne (F : S0xFac 9 s0x_S24 x) : x 4 - x 6 ≠ 0 := by
  intro h
  have T := type24OfFac F
  have h4 := T.rep 4
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have e := congrArg (fun w => det3 (x 0 - x 1) (w - x 1) (x 6 - x 1)) (sub_eq_zero.mp h)
  have e4 : x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
      oblX6 x 4 • (x 6 - x 1) := by rw [h4]; abel
  rw [e4] at e
  have hdet4 : det3 (x 0 - x 1) (oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
      oblX6 x 4 • (x 6 - x 1)) (x 6 - x 1) =
      oblX2 x 4 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hdet6 : det3 (x 0 - x 1) (x 6 - x 1) (x 6 - x 1) = 0 := by
    simp only [det3_expand]; ring
  rw [hdet4, hdet6] at e
  have hne := (mul_eq_zero.mp e).resolve_right (det3_e026_ne F)
  linarith

/-! ## GK1: `P2a` branch 1 (`not_wallE_0164_of_P2a`) -/

/-- **GK1 (`P2a` branch 1):** On `CbarIn x` with `0 < t0_nB x`, `t0_s8 x < 0`,
`⟪x 0 - x 1, x 2 - x 1⟫ < 0`, `⟪x 2 - x 1, x 6 - x 1⟫ < 0`, and
`min (-⟪x 0 - x 1, x 2 - x 1⟫) (-⟪x 2 - x 1, x 6 - x 1⟫) < ⟪x 4 - x 1, x 1 - x 2⟫`,
at least one of `WallE_cell0164_t0_02_12 x F` or `WallE_cell0164_t5_12_62 x F` fails. -/
theorem not_wallE_0164_of_P2a (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hnB : 0 < t0_nB x) (hs8 : t0_s8 x < 0)
    (hab : ⟪x 0 - x 1, x 2 - x 1⟫ < 0) (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ < 0)
    (hz4 : min (-⟪x 0 - x 1, x 2 - x 1⟫) (-⟪x 2 - x 1, x 6 - x 1⟫) < ⟪x 4 - x 1, x 1 - x 2⟫) :
    ¬ WallE_cell0164_t0_02_12 x F ∨ ¬ WallE_cell0164_t5_12_62 x F := by
  set r2 := x 1 - x 2
  set z0 := ⟪x 0 - x 1, r2⟫
  set z6 := ⟪x 6 - x 1, r2⟫
  set z4 := ⟪x 4 - x 1, r2⟫
  have hz0_eq : z0 = -⟪x 0 - x 1, x 2 - x 1⟫ := by
    simp only [z0, r2, show x 1 - x 2 = -(x 2 - x 1) by abel, inner_neg_right]
  have hz6_eq : z6 = -⟪x 2 - x 1, x 6 - x 1⟫ := by
    simp only [z6, r2, show x 1 - x 2 = -(x 2 - x 1) by abel, inner_neg_right, real_inner_comm]
  have hz0 : 0 < z0 := by rw [hz0_eq]; linarith
  have hz6 : 0 < z6 := by rw [hz6_eq]; linarith
  have hz4' : min z0 z6 < z4 := by rw [hz0_eq, hz6_eq]; exact hz4
  have hfac0 := germ_fac_0164_t0_at_E1 F hC hnB hs8
  have hfac5 := germ_fac_0164_t5_at_E0 F hC hnB hs8
  -- Helper: if all 4 rForm values are > 0 at r2 for some (i0, L), t0_02_12 fails
  have kill_t0_strict : ∀ (i0 : ZMod 4) (L : ℕ),
      (∀ j : ZMod 4, 0 < ⟪rForm (fun i => x (cell0164.r i)) i0 L j, r2⟫) →
      ¬ WallE_cell0164_t0_02_12 x F := by
    intro i0 L hr
    exact not_wallE_of_germ_E1 F cell0164 (wall_cell0164_t0_02_12 F) _ hfac0
      (Or.inl ⟨i0, L, fun j => Or.inl (hr j)⟩)
  -- Case split on whether z4 ties z0 or z6
  by_cases hne0 : z4 = z0
  · -- Tie z4 = z0 (so z6 < z4 = z0)
    have hz60 : z6 < z0 := by
      rcases min_lt_iff.mp (hne0 ▸ hz4') with hlt | hlt
      · exact absurd hlt (lt_irrefl _)
      · exact hlt
    have hnz := ne_zero_on_02_12_62 F (x4_sub_x0_ne F)
    have h40_r2 : ⟪x 4 - x 0, r2⟫ = 0 := by
      rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, inner_sub_left]
      change z4 - z0 = 0; linarith
    rcases hnz with hE0 | hR2 | hE1
    · left
      rcases lt_or_gt_of_ne hE0 with hlt | hgt
      · refine not_wallE_of_germ_E1 F cell0164 (wall_cell0164_t0_02_12 F) _ hfac0
          (Or.inl ⟨1, 3, fun j => ?_⟩)
        fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
        · left; change 0 < ⟪x 0 - x 1, r2⟫; exact hz0
        · left; change 0 < ⟪x 6 - x 1, r2⟫; exact hz6
        · left; change 0 < ⟪x 4 - x 6, r2⟫
          rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
        · right; refine ⟨?_, ?_⟩
          · change ⟪x 0 - x 4, r2⟫ = 0
            rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left, h40_r2, neg_zero]
          · change 0 < ⟪x 0 - x 4, x 0 - x 2⟫
            rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left]; linarith
      · refine not_wallE_of_germ_E1 F cell0164 (wall_cell0164_t0_02_12 F) _ hfac0
          (Or.inl ⟨1, 2, fun j => ?_⟩)
        fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
        · left; change 0 < ⟪x 0 - x 1, r2⟫; exact hz0
        · left; change 0 < ⟪x 6 - x 1, r2⟫; exact hz6
        · left; change 0 < ⟪x 4 - x 6, r2⟫
          rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
        · right; exact ⟨h40_r2, hgt⟩
    · exact absurd h40_r2 hR2
    · right
      rcases lt_or_gt_of_ne hE1 with hlt | hgt
      · refine not_wallE_of_germ_E0 F cell0164 (wall_cell0164_t5_12_62 F) _ hfac5
          (Or.inl ⟨1, 3, fun j => ?_⟩)
        fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
        · left; change 0 < ⟪x 0 - x 1, r2⟫; exact hz0
        · left; change 0 < ⟪x 6 - x 1, r2⟫; exact hz6
        · left; change 0 < ⟪x 4 - x 6, r2⟫
          rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
        · right; refine ⟨?_, ?_⟩
          · change ⟪x 0 - x 4, r2⟫ = 0
            rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left, h40_r2, neg_zero]
          · change 0 < ⟪x 0 - x 4, x 6 - x 2⟫
            rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left]; linarith
      · refine not_wallE_of_germ_E0 F cell0164 (wall_cell0164_t5_12_62 F) _ hfac5
          (Or.inl ⟨1, 2, fun j => ?_⟩)
        fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
        · left; change 0 < ⟪x 0 - x 1, r2⟫; exact hz0
        · left; change 0 < ⟪x 6 - x 1, r2⟫; exact hz6
        · left; change 0 < ⟪x 4 - x 6, r2⟫
          rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
        · right; exact ⟨h40_r2, hgt⟩
  · by_cases hne6 : z4 = z6
    · -- Tie z4 = z6 (so z0 < z4 = z6)
      have hz06 : z0 < z6 := by
        rcases min_lt_iff.mp (hne6 ▸ hz4') with hlt | hlt
        · exact hlt
        · exact absurd hlt (lt_irrefl _)
      have hnz := ne_zero_on_02_12_62 F (x4_sub_x6_ne F)
      have h46_r2 : ⟪x 4 - x 6, r2⟫ = 0 := by
        rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, inner_sub_left]
        change z4 - z6 = 0; linarith
      rcases hnz with hE0 | hR2 | hE1
      · left
        rcases lt_or_gt_of_ne hE0 with hlt | hgt
        · refine not_wallE_of_germ_E1 F cell0164 (wall_cell0164_t0_02_12 F) _ hfac0
            (Or.inl ⟨1, 1, fun j => ?_⟩)
          fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
          · left; change 0 < ⟪x 0 - x 1, r2⟫; exact hz0
          · left; change 0 < ⟪x 6 - x 1, r2⟫; exact hz6
          · right; refine ⟨?_, ?_⟩
            · change ⟪x 6 - x 4, r2⟫ = 0
              rw [show x 6 - x 4 = -(x 4 - x 6) by abel, inner_neg_left, h46_r2, neg_zero]
            · change 0 < ⟪x 6 - x 4, x 0 - x 2⟫
              rw [show x 6 - x 4 = -(x 4 - x 6) by abel, inner_neg_left]; linarith
          · left; change 0 < ⟪x 4 - x 0, r2⟫
            rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
        · refine not_wallE_of_germ_E1 F cell0164 (wall_cell0164_t0_02_12 F) _ hfac0
            (Or.inl ⟨1, 2, fun j => ?_⟩)
          fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
          · left; change 0 < ⟪x 0 - x 1, r2⟫; exact hz0
          · left; change 0 < ⟪x 6 - x 1, r2⟫; exact hz6
          · right; exact ⟨h46_r2, hgt⟩
          · left; change 0 < ⟪x 4 - x 0, r2⟫
            rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
      · exact absurd h46_r2 hR2
      · right
        rcases lt_or_gt_of_ne hE1 with hlt | hgt
        · refine not_wallE_of_germ_E0 F cell0164 (wall_cell0164_t5_12_62 F) _ hfac5
            (Or.inl ⟨1, 1, fun j => ?_⟩)
          fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
          · left; change 0 < ⟪x 0 - x 1, r2⟫; exact hz0
          · left; change 0 < ⟪x 6 - x 1, r2⟫; exact hz6
          · right; refine ⟨?_, ?_⟩
            · change ⟪x 6 - x 4, r2⟫ = 0
              rw [show x 6 - x 4 = -(x 4 - x 6) by abel, inner_neg_left, h46_r2, neg_zero]
            · change 0 < ⟪x 6 - x 4, x 6 - x 2⟫
              rw [show x 6 - x 4 = -(x 4 - x 6) by abel, inner_neg_left]; linarith
          · left; change 0 < ⟪x 4 - x 0, r2⟫
            rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
        · refine not_wallE_of_germ_E0 F cell0164 (wall_cell0164_t5_12_62 F) _ hfac5
            (Or.inl ⟨1, 2, fun j => ?_⟩)
          fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
          · left; change 0 < ⟪x 0 - x 1, r2⟫; exact hz0
          · left; change 0 < ⟪x 6 - x 1, r2⟫; exact hz6
          · right; exact ⟨h46_r2, hgt⟩
          · left; change 0 < ⟪x 4 - x 0, r2⟫
            rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
    · -- Generic case: z4 ≠ z0 and z4 ≠ z6, so z4 > min z0 z6 gives one of 3 strict unimodal orders
      left
      rcases lt_or_gt_of_ne hne0 with h40 | h04
      · -- z4 < z0, hence z6 < z4 < z0
        have hz64 : z6 < z4 := by
          rcases min_lt_iff.mp hz4' with h04 | h64
          · exact absurd h04 (not_lt.mpr h40.le)
          · exact h64
        refine kill_t0_strict 1 3 (fun j => ?_)
        fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
        · change 0 < ⟪x 0 - x 1, r2⟫; exact hz0
        · change 0 < ⟪x 6 - x 1, r2⟫; exact hz6
        · change 0 < ⟪x 4 - x 6, r2⟫
          rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
        · change 0 < ⟪x 0 - x 4, r2⟫
          rw [show x 0 - x 4 = (x 0 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
      · rcases lt_or_gt_of_ne hne6 with h46 | h64
        · -- z0 < z4 < z6
          refine kill_t0_strict 1 1 (fun j => ?_)
          fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
          · change 0 < ⟪x 0 - x 1, r2⟫; exact hz0
          · change 0 < ⟪x 6 - x 1, r2⟫; exact hz6
          · change 0 < ⟪x 6 - x 4, r2⟫
            rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
          · change 0 < ⟪x 4 - x 0, r2⟫
            rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
        · -- max z0 z6 < z4
          refine kill_t0_strict 1 2 (fun j => ?_)
          fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
          · change 0 < ⟪x 0 - x 1, r2⟫; exact hz0
          · change 0 < ⟪x 6 - x 1, r2⟫; exact hz6
          · change 0 < ⟪x 4 - x 6, r2⟫
            rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
          · change 0 < ⟪x 4 - x 0, r2⟫
            rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith

/-- Corollary: `P2a` branch 1 rules out `CoreWallE x F`. -/
theorem not_coreWallE_of_P2a (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hnB : 0 < t0_nB x) (hs8 : t0_s8 x < 0)
    (hab : ⟪x 0 - x 1, x 2 - x 1⟫ < 0) (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ < 0)
    (hz4 : min (-⟪x 0 - x 1, x 2 - x 1⟫) (-⟪x 2 - x 1, x 6 - x 1⟫) < ⟪x 4 - x 1, x 1 - x 2⟫) :
    ¬ CoreWallE x F := by
  intro hCore
  rcases not_wallE_0164_of_P2a F hC hnB hs8 hab hbc hz4 with h0 | h5
  · exact h0 hCore.1.2.2.1
  · exact h5 hCore.1.2.2.2.1

/-! ## GK3: `P2a` branch 2 (`G_bc = 0`, `G_ab < 0`, `G_ac < 0`, `z_4(r_2) ≠ 0`, `z_4(r_2) ≠ -G_ab`) -/

/-- **GK3 (`P2a` branch 2):** On `CbarIn x` with `0 < t0_nB x`, `t0_s8 x < 0`,
`⟪x 2 - x 1, x 6 - x 1⟫ = 0`, `⟪x 0 - x 1, x 2 - x 1⟫ < 0`, `⟪x 0 - x 1, x 6 - x 1⟫ < 0`,
and `⟪x 4 - x 1, x 1 - x 2⟫ ∉ {0, -⟪x 0 - x 1, x 2 - x 1⟫}`,
`WallE_cell0164_t0_02_12 x F` fails via `GermAtE1`. -/
theorem not_wallE_0164_of_P2a_branch2 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hnB : 0 < t0_nB x) (hs8 : t0_s8 x < 0)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ = 0)
    (hab : ⟪x 0 - x 1, x 2 - x 1⟫ < 0) (hac : ⟪x 0 - x 1, x 6 - x 1⟫ < 0)
    (hz40 : ⟪x 4 - x 1, x 1 - x 2⟫ ≠ 0)
    (hz4ab : ⟪x 4 - x 1, x 1 - x 2⟫ ≠ -⟪x 0 - x 1, x 2 - x 1⟫) :
    ¬ WallE_cell0164_t0_02_12 x F := by
  set r2 := x 1 - x 2
  set z0 := ⟪x 0 - x 1, r2⟫
  set z4 := ⟪x 4 - x 1, r2⟫
  have hz0_eq : z0 = -⟪x 0 - x 1, x 2 - x 1⟫ := by
    simp only [z0, r2, show x 1 - x 2 = -(x 2 - x 1) by abel, inner_neg_right]
  have hz0 : 0 < z0 := by rw [hz0_eq]; linarith
  have hz6 : ⟪x 6 - x 1, r2⟫ = 0 := by
    simp only [r2, show x 1 - x 2 = -(x 2 - x 1) by abel, inner_neg_right, real_inner_comm, hbc, neg_zero]
  have hj1_E1 : ⟪x 1 - x 6, r2⟫ = 0 := by
    rw [show x 1 - x 6 = -(x 6 - x 1) by abel, inner_neg_left, hz6, neg_zero]
  have hj1_E0 : 0 < ⟪x 1 - x 6, x 0 - x 2⟫ := by
    rw [show x 1 - x 6 = -(x 6 - x 1) by abel,
      show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by abel,
      inner_neg_left, inner_sub_right]
    linarith [real_inner_comm (x 6 - x 1) (x 0 - x 1), real_inner_comm (x 6 - x 1) (x 2 - x 1)]
  have hfac0 := germ_fac_0164_t0_at_E1 F hC hnB hs8
  rcases lt_or_gt_of_ne hz40 with h4neg | h4pos
  · -- z4 < 0 < z0 : (i0 = 3, L = 1)
    refine not_wallE_of_germ_E1 F cell0164 (wall_cell0164_t0_02_12 F) _ hfac0
      (Or.inl ⟨3, 1, fun j => ?_⟩)
    fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
    · left; change 0 < ⟪x 0 - x 1, r2⟫; exact hz0
    · right; exact ⟨hj1_E1, hj1_E0⟩
    · left; change 0 < ⟪x 6 - x 4, r2⟫
      rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, inner_sub_left, hz6]; linarith
    · left; change 0 < ⟪x 0 - x 4, r2⟫
      rw [show x 0 - x 4 = (x 0 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
  · rcases lt_or_gt_of_ne (hz0_eq ▸ hz4ab : z4 ≠ z0) with h40 | h04
    · -- 0 < z4 < z0 : (i0 = 2, L = 2)
      refine not_wallE_of_germ_E1 F cell0164 (wall_cell0164_t0_02_12 F) _ hfac0
        (Or.inl ⟨2, 2, fun j => ?_⟩)
      fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
      · left; change 0 < ⟪x 0 - x 1, r2⟫; exact hz0
      · right; exact ⟨hj1_E1, hj1_E0⟩
      · left; change 0 < ⟪x 4 - x 6, r2⟫
        rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, inner_sub_left, hz6]; linarith
      · left; change 0 < ⟪x 0 - x 4, r2⟫
        rw [show x 0 - x 4 = (x 0 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
    · -- 0 < z0 < z4 : (i0 = 2, L = 1)
      refine not_wallE_of_germ_E1 F cell0164 (wall_cell0164_t0_02_12 F) _ hfac0
        (Or.inl ⟨2, 1, fun j => ?_⟩)
      fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
      · left; change 0 < ⟪x 0 - x 1, r2⟫; exact hz0
      · right; exact ⟨hj1_E1, hj1_E0⟩
      · left; change 0 < ⟪x 4 - x 6, r2⟫
        rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, inner_sub_left, hz6]; linarith
      · left; change 0 < ⟪x 4 - x 0, r2⟫
        rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith

/-- Corollary: `P2a` branch 2 rules out `CoreWallE x F`. -/
theorem not_coreWallE_of_P2a_branch2 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hnB : 0 < t0_nB x) (hs8 : t0_s8 x < 0)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ = 0)
    (hab : ⟪x 0 - x 1, x 2 - x 1⟫ < 0) (hac : ⟪x 0 - x 1, x 6 - x 1⟫ < 0)
    (hz40 : ⟪x 4 - x 1, x 1 - x 2⟫ ≠ 0)
    (hz4ab : ⟪x 4 - x 1, x 1 - x 2⟫ ≠ -⟪x 0 - x 1, x 2 - x 1⟫) :
    ¬ CoreWallE x F :=
  fun hCore => not_wallE_0164_of_P2a_branch2 F hC hnB hs8 hbc hab hac hz40 hz4ab hCore.1.2.2.1

/-! ## GK2: `P2b` (`not_wallE_0164t3_of_P2b`) -/

private lemma germ_fac_0164_t3_at_E1 (F : S0xFac 9 s0x_S24 x)
    (ha : oblX0 x 3 < oblX0 x 4) (hb : oblX2 x 4 < oblX2 x 3) (hc : oblX6 x 3 < oblX6 x 4)
    (h2 : (oblX0 x 4 - oblX0 x 3) + (oblX2 x 4 - oblX2 x 3) < omega5 x * (oblX6 x 4 - oblX6 x 3)) :
    GermAtE1 (wall_cell0164_t3_03_43 F).fac (wall_cell0164_t3_03_43 F).E0
      (wall_cell0164_t3_03_43 F).E1 := by
  have T := type24OfFac F
  have e40 := fac_eval F 0 4
  have e30 := fac_eval F 0 3
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e40 e30
  have h0 : 0 < ⟪-F.N 0, x 4 - x 3⟫ := by
    rw [inner_neg_left, ← F.hN 0 (x 4) (x 3)]
    have heq : F.f 0 (x 4) - F.f 0 (x 3) = (oblX6 x 4 - oblX6 x 3) * F.f 0 (x 6) := by
      linear_combination e40 - e30
    have hf6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
    rw [heq]; nlinarith
  have e41 := fac_eval F 1 4
  have e31 := fac_eval F 1 3
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at e41 e31
  have h1 : 0 < ⟪F.N 1, x 4 - x 3⟫ := by
    rw [← F.hN 1 (x 4) (x 3)]
    have heq : F.f 1 (x 4) - F.f 1 (x 3) = (oblX2 x 4 - oblX2 x 3) * F.f 1 (x 2) := by
      linear_combination e41 - e31
    have hf2 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
    rw [heq]; nlinarith
  have e45 := fac_eval F 5 4
  have e35 := fac_eval F 5 3
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e45 e35
  have h5 : 0 < ⟪-F.N 5, x 4 - x 3⟫ := by
    rw [inner_neg_left, ← F.hN 5 (x 4) (x 3)]
    have heq : F.f 5 (x 4) - F.f 5 (x 3) = (oblX0 x 4 - oblX0 x 3) * F.f 5 (x 0) := by
      linear_combination e45 - e35
    have hf0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    rw [heq]; nlinarith
  have h2_pos : 0 < ⟪-F.N 2, x 4 - x 3⟫ := by
    have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
    have e52 := fac_eval F 2 5
    rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e52
    have heq5 := T.eq5
    have h61 : F.f 2 (x 6) - F.f 2 (x 1) = omega5 x * F.f 2 (x 1) := by
      have hmul : oblX6 x 5 * (F.f 2 (x 6) - F.f 2 (x 1)) =
          oblX6 x 5 * (omega5 x * F.f 2 (x 1)) := by
        linear_combination -e52 + F.f 2 (x 1) * heq5
      exact mul_left_cancel₀ hc5.ne' hmul
    have e42 := fac_eval F 2 4
    have e32 := fac_eval F 2 3
    rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e42 e32
    have hf1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
    rw [inner_neg_left, ← F.hN 2 (x 4) (x 3)]
    have heq : F.f 2 (x 4) - F.f 2 (x 3) =
        (omega5 x * (oblX6 x 4 - oblX6 x 3) - (oblX0 x 4 - oblX0 x 3) -
          (oblX2 x 4 - oblX2 x 3)) * F.f 2 (x 1) := by
      linear_combination e42 - e32 + (oblX6 x 4 - oblX6 x 3) * h61
    rw [heq]; nlinarith
  intro i
  fin_cases i
  · exact Or.inl h0
  · exact Or.inl h1
  · exact Or.inl h2_pos
  · exact Or.inl h5

/-- **GK2 (`P2b`):** On the `0345`-ridge germ at `E1 = x 4 - x 3` with Carbon's three
crown-free depth patterns `DepthPat`, `WallE_cell0164_t3_03_43 x F` fails. -/
theorem not_wallE_0164t3_of_P2b (F : S0xFac 9 s0x_S24 x)
    (ha : oblX0 x 3 < oblX0 x 4) (hb : oblX2 x 4 < oblX2 x 3) (hc : oblX6 x 3 < oblX6 x 4)
    (h2 : (oblX0 x 4 - oblX0 x 3) + (oblX2 x 4 - oblX2 x 3) < omega5 x * (oblX6 x 4 - oblX6 x 3))
    (hdep : DepthPat ⟪x 0 - x 1, x 4 - x 3⟫ ⟪x 6 - x 1, x 4 - x 3⟫ ⟪x 4 - x 1, x 4 - x 3⟫) :
    ¬ WallE_cell0164_t3_03_43 x F := by
  set E1 := x 4 - x 3
  set z0 := ⟪x 0 - x 1, E1⟫
  set z6 := ⟪x 6 - x 1, E1⟫
  set z4 := ⟪x 4 - x 1, E1⟫
  have hfac := germ_fac_0164_t3_at_E1 F ha hb hc h2
  have kill : ∀ (i0 : ZMod 4) (L : ℕ),
      (∀ j : ZMod 4, 0 < ⟪rForm (fun i => x (cell0164.r i)) i0 L j, E1⟫) →
      ¬ WallE_cell0164_t3_03_43 x F := by
    intro i0 L hr
    exact not_wallE_of_germ_E1 F cell0164 (wall_cell0164_t3_03_43 F) _ hfac
      (Or.inl ⟨i0, L, fun j => Or.inl (hr j)⟩)
  rcases hdep with ⟨hz0, hz6, hz4min, hz4max⟩ | ⟨hprod, hz40, hz4z0, hz4z6⟩ |
      ⟨hz0, hz6, hz4max, hz4min⟩
  · -- Pattern 1: 0 < z0, 0 < z6, min z0 z6 < z4, z4 ≠ max z0 z6
    rcases lt_or_gt_of_ne hz4max with h4lt | h4gt
    · -- z4 < max z0 z6: either z0 < z4 < z6 or z6 < z4 < z0
      rcases le_or_gt z0 z6 with h06 | h60
      · have hz04 : z0 < z4 := by
          rcases min_lt_iff.mp hz4min with h | h
          · exact h
          · rw [max_eq_right h06] at h4lt; exact absurd (h.trans h4lt) (lt_irrefl _)
        have hz46 : z4 < z6 := by rwa [max_eq_right h06] at h4lt
        refine kill 1 1 (fun j => ?_)
        fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
        · change 0 < ⟪x 0 - x 1, E1⟫; exact hz0
        · change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
        · change 0 < ⟪x 6 - x 4, E1⟫
          rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
        · change 0 < ⟪x 4 - x 0, E1⟫
          rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
      · have hz64 : z6 < z4 := by
          rcases min_lt_iff.mp hz4min with h | h
          · rw [max_eq_left h60.le] at h4lt; exact absurd (h.trans h4lt) (lt_irrefl _)
          · exact h
        have hz40 : z4 < z0 := by rwa [max_eq_left h60.le] at h4lt
        refine kill 1 3 (fun j => ?_)
        fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
        · change 0 < ⟪x 0 - x 1, E1⟫; exact hz0
        · change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
        · change 0 < ⟪x 4 - x 6, E1⟫
          rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
        · change 0 < ⟪x 0 - x 4, E1⟫
          rw [show x 0 - x 4 = (x 0 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
    · -- max z0 z6 < z4
      have hz04 : z0 < z4 := lt_of_le_of_lt (le_max_left _ _) h4gt
      have hz64 : z6 < z4 := lt_of_le_of_lt (le_max_right _ _) h4gt
      refine kill 1 2 (fun j => ?_)
      fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
      · change 0 < ⟪x 0 - x 1, E1⟫; exact hz0
      · change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
      · change 0 < ⟪x 4 - x 6, E1⟫
        rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
      · change 0 < ⟪x 4 - x 0, E1⟫
        rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
  · -- Pattern 2: z0 * z6 < 0 and z4 ∉ {0, z0, z6}
    rcases mul_neg_iff.mp hprod with ⟨hz0, hz6⟩ | ⟨hz0, hz6⟩
    · -- z6 < 0 < z0
      rcases lt_or_gt_of_ne hz4z6 with h46 | h64
      · refine kill 3 1 (fun j => ?_)
        fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
        · change 0 < ⟪x 0 - x 1, E1⟫; exact hz0
        · change 0 < ⟪x 1 - x 6, E1⟫
          rw [show x 1 - x 6 = -(x 6 - x 1) by abel, inner_neg_left]; linarith
        · change 0 < ⟪x 6 - x 4, E1⟫
          rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
        · change 0 < ⟪x 0 - x 4, E1⟫
          rw [show x 0 - x 4 = (x 0 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
      · rcases lt_or_gt_of_ne hz4z0 with h40 | h04
        · refine kill 2 2 (fun j => ?_)
          fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
          · change 0 < ⟪x 0 - x 1, E1⟫; exact hz0
          · change 0 < ⟪x 1 - x 6, E1⟫
            rw [show x 1 - x 6 = -(x 6 - x 1) by abel, inner_neg_left]; linarith
          · change 0 < ⟪x 4 - x 6, E1⟫
            rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
          · change 0 < ⟪x 0 - x 4, E1⟫
            rw [show x 0 - x 4 = (x 0 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
        · refine kill 2 1 (fun j => ?_)
          fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
          · change 0 < ⟪x 0 - x 1, E1⟫; exact hz0
          · change 0 < ⟪x 1 - x 6, E1⟫
            rw [show x 1 - x 6 = -(x 6 - x 1) by abel, inner_neg_left]; linarith
          · change 0 < ⟪x 4 - x 6, E1⟫
            rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
          · change 0 < ⟪x 4 - x 0, E1⟫
            rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
    · -- z0 < 0 < z6
      rcases lt_or_gt_of_ne hz4z0 with h40 | h04
      · refine kill 3 3 (fun j => ?_)
        fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
        · change 0 < ⟪x 1 - x 0, E1⟫
          rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
        · change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
        · change 0 < ⟪x 6 - x 4, E1⟫
          rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
        · change 0 < ⟪x 0 - x 4, E1⟫
          rw [show x 0 - x 4 = (x 0 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
      · rcases lt_or_gt_of_ne hz4z6 with h46 | h64
        · refine kill 0 2 (fun j => ?_)
          fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
          · change 0 < ⟪x 1 - x 0, E1⟫
            rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
          · change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
          · change 0 < ⟪x 6 - x 4, E1⟫
            rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
          · change 0 < ⟪x 4 - x 0, E1⟫
            rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
        · refine kill 0 3 (fun j => ?_)
          fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
          · change 0 < ⟪x 1 - x 0, E1⟫
            rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
          · change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
          · change 0 < ⟪x 4 - x 6, E1⟫
            rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
          · change 0 < ⟪x 4 - x 0, E1⟫
            rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
  · -- Pattern 3: z0 < 0, z6 < 0, z4 < max z0 z6, z4 ≠ min z0 z6
    rcases lt_or_gt_of_ne hz4min with h4lt | h4gt
    · -- z4 < min z0 z6
      have hz40 : z4 < z0 := lt_of_lt_of_le h4lt (min_le_left _ _)
      have hz46 : z4 < z6 := lt_of_lt_of_le h4lt (min_le_right _ _)
      refine kill 3 2 (fun j => ?_)
      fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
      · change 0 < ⟪x 1 - x 0, E1⟫
        rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
      · change 0 < ⟪x 1 - x 6, E1⟫
        rw [show x 1 - x 6 = -(x 6 - x 1) by abel, inner_neg_left]; linarith
      · change 0 < ⟪x 6 - x 4, E1⟫
        rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
      · change 0 < ⟪x 0 - x 4, E1⟫
        rw [show x 0 - x 4 = (x 0 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
    · rcases le_or_gt z0 z6 with h06 | h60
      · have hz04 : z0 < z4 := by rwa [min_eq_left h06] at h4gt
        have hz46 : z4 < z6 := by rwa [max_eq_right h06] at hz4max
        refine kill 0 1 (fun j => ?_)
        fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
        · change 0 < ⟪x 1 - x 0, E1⟫
          rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
        · change 0 < ⟪x 1 - x 6, E1⟫
          rw [show x 1 - x 6 = -(x 6 - x 1) by abel, inner_neg_left]; linarith
        · change 0 < ⟪x 6 - x 4, E1⟫
          rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
        · change 0 < ⟪x 4 - x 0, E1⟫
          rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
      · have hz64 : z6 < z4 := by rwa [min_eq_right h60.le] at h4gt
        have hz40 : z4 < z0 := by rwa [max_eq_left h60.le] at hz4max
        refine kill 2 3 (fun j => ?_)
        fin_cases j <;> dsimp only <;> (try (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)))
        · change 0 < ⟪x 1 - x 0, E1⟫
          rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
        · change 0 < ⟪x 1 - x 6, E1⟫
          rw [show x 1 - x 6 = -(x 6 - x 1) by abel, inner_neg_left]; linarith
        · change 0 < ⟪x 4 - x 6, E1⟫
          rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
        · change 0 < ⟪x 0 - x 4, E1⟫
          rw [show x 0 - x 4 = (x 0 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith

/-- Corollary: `P2b` rules out `CoreWallE x F`. -/
theorem not_coreWallE_of_P2b (F : S0xFac 9 s0x_S24 x)
    (ha : oblX0 x 3 < oblX0 x 4) (hb : oblX2 x 4 < oblX2 x 3) (hc : oblX6 x 3 < oblX6 x 4)
    (h2 : (oblX0 x 4 - oblX0 x 3) + (oblX2 x 4 - oblX2 x 3) < omega5 x * (oblX6 x 4 - oblX6 x 3))
    (hdep : DepthPat ⟪x 0 - x 1, x 4 - x 3⟫ ⟪x 6 - x 1, x 4 - x 3⟫ ⟪x 4 - x 1, x 4 - x 3⟫) :
    ¬ CoreWallE x F :=
  fun hCore => not_wallE_0164t3_of_P2b F ha hb hc h2 hdep hCore.1.2.2.2.2.1

/-! ## Satisfiability witnesses (pure-coordinate / algebraic) -/

/-- Explicit rational witness showing `DepthPat` and the `P2b` shape inequalities are satisfiable. -/
example : ∃ a3 a4 b3 b4 c3 c4 w5 z0 z6 z4 : ℝ,
    0 < w5 ∧ a3 < a4 ∧ b4 < b3 ∧ c3 < c4 ∧ (a4 - a3) + (b4 - b3) < w5 * (c4 - c3) ∧
    DepthPat z0 z6 z4 :=
  ⟨1 / 2, 1, 1, 1 / 2, 1 / 2, 2, 1, 1, 2, 3, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

end Minimality.T24.Cell
