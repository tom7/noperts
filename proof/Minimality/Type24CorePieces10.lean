module

public import Minimality.Type24CorePieces9

/-!
# Type 24 Core Pieces 10 (Task GT)

Germ classification of `WallE_cell0164_t8_43_63` (GT1) and `WallE_cell0164_t3_03_43` (GT2):

- **GT1 (`cell0164.t8_43_63`):**
  - `c0164t8_E0_facet_iff`: at `E0 = x 4 - x 3`, the three oblique-determined facets satisfy
    `0 < ⟪-F.N 0, E0⟫ ↔ oblX6 x 3 < oblX6 x 4`, `0 < ⟪F.N 1, E0⟫ ↔ oblX2 x 4 < oblX2 x 3`,
    and `0 < ⟪-F.N 5, E0⟫ ↔ oblX0 x 3 < oblX0 x 4`.
  - `c0164t8_E1_facet_signs`: at `E1 = x 6 - x 3`, `0 < ⟪F.N 1, E1⟫` always,
    `⟪-F.N 5, E1⟫ < 0` always (so `GermAtE1` never holds), and
    `0 < ⟪-F.N 0, E1⟫ ↔ oblX6 x 3 < 1`.
  - `not_wallE_c0164t8_of_non_crown`, `not_coreWallE_of_c0164t8`,
    `not_coreWallE3_of_c0164t8`, `not_coreWallE4_of_c0164t8`: `Germ-E0` closes all 12
    non-crown strict 4-rim orders (and tie-free non-crown orders) at `E0 = x 4 - x 3`.
  - `not_wallE_c0164t8_of_apex_germ`: `Germ-E0` via `(hForm, dForm)` for crown orders
    where an apex system has `0 < hForm, 0 < dForm` at `E0`.
  - `not_wallE_c0164t8_of_interior_non_crown`: interior/level-chord lemma on
    `w(l) = (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)` (`0 < l < 1`) when a crown at `E0`
    flips to non-crown inside `(0, 1)`.
- **GT2 (`cell0164.t3_03_43`):**
  - `c0164t3_E0_facet_signs`: at `E0 = x 0 - x 3`, `⟪-F.N 0, E0⟫ < 0` and
    `⟪-F.N 2, E0⟫ < 0` always (so `GermAtE0` never holds).
  - `not_wallE_c0164t3_of_non_crown`, `not_coreWallE3_of_c0164t3`,
    `not_coreWallE4_of_c0164t3`: `Germ-E1` at `E1 = x 4 - x 3` closes all non-crown
    4-rim orders under the same facet conditions.
- Joint satisfiability examples for the closing classes, the non-closing Crown A
  (`{0, 6} > {1, 4}`) class at `E0`, and an interior flip from Crown A to non-crown.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-! ## GT1: Facet signs of `cell0164.t8_43_63` at `E0 = x 4 - x 3` and `E1 = x 6 - x 3` -/

/-- At `E0 = x 4 - x 3`, the signs of `-F.N 0`, `F.N 1`, and `-F.N 5` are exact
comparisons of the oblique coordinates `(oblX6, oblX2, oblX0)` at `x 3` and `x 4`. -/
theorem c0164t8_E0_facet_iff (F : S0xFac 9 s0x_S24 x) :
    (0 < ⟪-F.N 0, x 4 - x 3⟫ ↔ oblX6 x 3 < oblX6 x 4) ∧
    (0 < ⟪F.N 1, x 4 - x 3⟫ ↔ oblX2 x 4 < oblX2 x 3) ∧
    (0 < ⟪-F.N 5, x 4 - x 3⟫ ↔ oblX0 x 3 < oblX0 x 4) := by
  refine ⟨?_, ?_, ?_⟩
  · have e3 := fac_eval F 0 3
    have e4 := fac_eval F 0 4
    rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e3 e4
    have h06 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
    have hmul : ⟪-F.N 0, x 4 - x 3⟫ = (oblX6 x 4 - oblX6 x 3) * (-F.f 0 (x 6)) := by
      rw [inner_neg_left, ← F.hN 0 (x 4) (x 3)]
      linear_combination e3 - e4
    rw [hmul, mul_pos_iff_of_pos_right (neg_pos.mpr h06), sub_pos]
  · have e3 := fac_eval F 1 3
    have e4 := fac_eval F 1 4
    rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at e3 e4
    have h12 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
    have hmul : ⟪F.N 1, x 4 - x 3⟫ = (oblX2 x 3 - oblX2 x 4) * (-F.f 1 (x 2)) := by
      rw [← F.hN 1 (x 4) (x 3)]
      linear_combination e4 - e3
    rw [hmul, mul_pos_iff_of_pos_right (neg_pos.mpr h12), sub_pos]
  · have e3 := fac_eval F 5 3
    have e4 := fac_eval F 5 4
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e3 e4
    have h50 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    have hmul : ⟪-F.N 5, x 4 - x 3⟫ = (oblX0 x 4 - oblX0 x 3) * (-F.f 5 (x 0)) := by
      rw [inner_neg_left, ← F.hN 5 (x 4) (x 3)]
      linear_combination e3 - e4
    rw [hmul, mul_pos_iff_of_pos_right (neg_pos.mpr h50), sub_pos]

/-- At `E1 = x 6 - x 3`, `F.N 1` is always `> 0`, `-F.N 5` is always `< 0` (`F.f 5 (x 3) < 0`),
and `-F.N 0` is `> 0` iff `oblX6 x 3 < 1`. Thus `GermAtE1` never holds on
`wall_cell0164_t8_43_63`. -/
theorem c0164t8_E1_facet_signs (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 1, x 6 - x 3⟫ ∧ ⟪-F.N 5, x 6 - x 3⟫ < 0 ∧
      (0 < ⟪-F.N 0, x 6 - x 3⟫ ↔ oblX6 x 3 < 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← F.hN 1 (x 6) (x 3), F.zero 1 6 (by decide), zero_sub]
    exact neg_pos.mpr (F.neg 1 3 (by decide))
  · rw [inner_neg_left, ← F.hN 5 (x 6) (x 3), F.zero 5 6 (by decide), zero_sub, neg_neg]
    exact F.neg 5 3 (by decide)
  · have e3 := fac_eval F 0 3
    rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e3
    have h06 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
    have hmul : ⟪-F.N 0, x 6 - x 3⟫ = (1 - oblX6 x 3) * (-F.f 0 (x 6)) := by
      rw [inner_neg_left, ← F.hN 0 (x 6) (x 3)]
      linear_combination e3
    rw [hmul, mul_pos_iff_of_pos_right (neg_pos.mpr h06), sub_pos]

/-! ## GT1: Endpoint `Germ-E0` and interior classification of `cell0164.t8_43_63` -/

private lemma c0164t8_fac_E0 (F : S0xFac 9 s0x_S24 x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha34 : oblX0 x 3 < oblX0 x 4) (hf2 : 0 < ⟪-F.N 2, x 4 - x 3⟫) :
    ∀ i, 0 < ⟪(wall_cell0164_t8_43_63 F).fac i, x 4 - x 3⟫ := by
  have hiff := c0164t8_E0_facet_iff F
  intro i; fin_cases i
  · exact hiff.1.mpr hc34
  · exact hiff.2.1.mpr hb43
  · exact hf2
  · exact hiff.2.2.mpr ha34

/-- **GT1 (`cell0164.t8_43_63` non-crown `Germ-E0`):** at `E0 = x 4 - x 3`, when
`oblX6 x 3 < oblX6 x 4`, `oblX2 x 4 < oblX2 x 3`, `oblX0 x 3 < oblX0 x 4`,
`0 < ⟪-F.N 2, x 4 - x 3⟫`, adjacent depths on `![0, 1, 6, 4]` are distinct, and
neither opposite-edge crown (`{0, 6} ≥ {1, 4}` or `{1, 4} ≥ {0, 6}`) holds,
`WallE_cell0164_t8_43_63 x F` fails via `Germ-E0`. -/
theorem not_wallE_c0164t8_of_non_crown (F : S0xFac 9 s0x_S24 x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha34 : oblX0 x 3 < oblX0 x 4) (hf2 : 0 < ⟪-F.N 2, x 4 - x 3⟫)
    (h01 : ⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫)
    (h16 : ⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫)
    (h64 : ⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫)
    (h40 : ⟪x 4, x 4 - x 3⟫ ≠ ⟪x 0, x 4 - x 3⟫)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫))
    (hnc14 : ¬ (max ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫ ≤
                min ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫)) :
    ¬ WallE_cell0164_t8_43_63 x F := by
  set W := wall_cell0164_t8_43_63 F
  have hfac : GermAtE0 W.fac W.E0 W.E1 :=
    fun i => Or.inl (c0164t8_fac_E0 F hc34 hb43 ha34 hf2 i)
  obtain ⟨i0, L, hr⟩ := rForm4_of_non_crown (fun i => x (cell0164.r i)) (x 4 - x 3)
    h01 h16 h64 h40 hnc06 hnc14
  exact not_wallE_of_germ_E0 F cell0164 W _ hfac (Or.inl ⟨i0, L, fun j => Or.inl (hr j)⟩)

theorem not_coreWallE_of_c0164t8 (F : S0xFac 9 s0x_S24 x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha34 : oblX0 x 3 < oblX0 x 4) (hf2 : 0 < ⟪-F.N 2, x 4 - x 3⟫)
    (h01 : ⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫)
    (h16 : ⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫)
    (h64 : ⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫)
    (h40 : ⟪x 4, x 4 - x 3⟫ ≠ ⟪x 0, x 4 - x 3⟫)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫))
    (hnc14 : ¬ (max ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫ ≤
                min ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫)) :
    ¬ CoreWallE x F :=
  fun hCW => not_wallE_c0164t8_of_non_crown F hc34 hb43 ha34 hf2 h01 h16 h64 h40 hnc06 hnc14
    hCW.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem not_coreWallE3_of_c0164t8 (F : S0xFac 9 s0x_S24 x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha34 : oblX0 x 3 < oblX0 x 4) (hf2 : 0 < ⟪-F.N 2, x 4 - x 3⟫)
    (h01 : ⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫)
    (h16 : ⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫)
    (h64 : ⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫)
    (h40 : ⟪x 4, x 4 - x 3⟫ ≠ ⟪x 0, x 4 - x 3⟫)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫))
    (hnc14 : ¬ (max ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫ ≤
                min ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫)) :
    ¬ CoreWallE3 x F :=
  fun hCW => not_coreWallE_of_c0164t8 F hc34 hb43 ha34 hf2 h01 h16 h64 h40 hnc06 hnc14
    ⟨hCW.1.1.1.1, hCW.2.1.1.1⟩

theorem not_coreWallE4_of_c0164t8 (F : S0xFac 9 s0x_S24 x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha34 : oblX0 x 3 < oblX0 x 4) (hf2 : 0 < ⟪-F.N 2, x 4 - x 3⟫)
    (h01 : ⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫)
    (h16 : ⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫)
    (h64 : ⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫)
    (h40 : ⟪x 4, x 4 - x 3⟫ ≠ ⟪x 0, x 4 - x 3⟫)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫))
    (hnc14 : ¬ (max ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫ ≤
                min ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫)) :
    ¬ CoreWallE4 x F :=
  fun hCW => not_coreWallE3_of_c0164t8 F hc34 hb43 ha34 hf2 h01 h16 h64 h40 hnc06 hnc14
    ⟨hCW.1.1, hCW.2.1⟩

/-- **GT1 (`cell0164.t8_43_63` apex `Germ-E0`):** for crown orders at `E0 = x 4 - x 3` where
an apex system `(a, m, σ)` has `0 < hForm` and `0 < dForm` at `E0`, `WallE_cell0164_t8_43_63`
fails via `Germ-E0`. -/
theorem not_wallE_c0164t8_of_apex_germ (F : S0xFac 9 s0x_S24 x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha34 : oblX0 x 3 < oblX0 x 4) (hf2 : 0 < ⟪-F.N 2, x 4 - x 3⟫)
    {a m : ZMod 4} (hma : m ≠ a) (hma1 : m ≠ a + 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hh : ∀ j, 0 < ⟪hForm (fun i => x (cell0164.r i)) (cellRimScalar cell0164 0 2 1 2 x) a m j,
      x 4 - x 3⟫)
    (hd : ∀ j, 0 < ⟪dForm (fun i => x (cell0164.r i)) a m σ j, x 4 - x 3⟫) :
    ¬ WallE_cell0164_t8_43_63 x F := by
  set W := wall_cell0164_t8_43_63 F
  have hfac : GermAtE0 W.fac W.E0 W.E1 :=
    fun i => Or.inl (c0164t8_fac_E0 F hc34 hb43 ha34 hf2 i)
  exact not_wallE_of_germ_E0 F cell0164 W _ hfac
    (Or.inr ⟨a, m, σ, hma, hma1, hσ, fun j => Or.inl (hh j), fun j => Or.inl (hd j)⟩)

/-- **GT1 (`cell0164.t8_43_63` interior / level-chord non-crown):** if at an interior point
`w0 = (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)` (`0 < l < 1`), all 4 facet forms of
`wall_cell0164_t8_43_63` are `> 0` and the 4-rim depths on `![0, 1, 6, 4]` at `w0` are
non-crown with distinct adjacent values, then `WallE_cell0164_t8_43_63 x F` fails. -/
theorem not_wallE_c0164t8_of_interior_non_crown (F : S0xFac 9 s0x_S24 x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (hfac : ∀ i, 0 < ⟪(wall_cell0164_t8_43_63 F).fac i,
      (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫)
    (h01 : ⟪x 0, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫ ≠
           ⟪x 1, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫)
    (h16 : ⟪x 1, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫ ≠
           ⟪x 6, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫)
    (h64 : ⟪x 6, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫ ≠
           ⟪x 4, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫)
    (h40 : ⟪x 4, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫ ≠
           ⟪x 0, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫)
    (hnc06 : ¬ (max ⟪x 1, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫
                    ⟪x 4, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫ ≤
                min ⟪x 0, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫
                    ⟪x 6, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫))
    (hnc14 : ¬ (max ⟪x 0, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫
                    ⟪x 6, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫ ≤
                min ⟪x 1, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫
                    ⟪x 4, (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)⟫)) :
    ¬ WallE_cell0164_t8_43_63 x F := by
  set W := wall_cell0164_t8_43_63 F
  set w0 := (1 - l) • (x 4 - x 3) + l • (x 6 - x 3)
  obtain ⟨i0, L, hr⟩ := rForm4_of_non_crown (fun i => x (cell0164.r i)) w0
    h01 h16 h64 h40 hnc06 hnc14
  have hgerm : GermAtE0 (Sum.elim W.fac (rForm (fun i => x (cell0164.r i)) i0 L)) w0 W.E1 := by
    rw [germAtE0_elim_iff]
    exact ⟨fun i => Or.inl (hfac i), fun j => Or.inl (hr j)⟩
  exact fun hW => hW.1 i0 L (segLet_of_interior_rise _ W.E0 W.E1 hl0 hl1 hgerm)

/-! ## GT2: `cell0164.t3_03_43` at `E0 = x 0 - x 3` and `E1 = x 4 - x 3` -/

/-- At `E0 = x 0 - x 3` on `wall_cell0164_t3_03_43`, `-F.N 0` and `-F.N 2` are always `< 0`,
`F.N 1` is always `> 0`, and `0 < ⟪-F.N 5, x 0 - x 3⟫ ↔ oblX0 x 3 < 1`. Thus `GermAtE0`
never holds on `wall_cell0164_t3_03_43`. -/
theorem c0164t3_E0_facet_signs (F : S0xFac 9 s0x_S24 x) :
    ⟪-F.N 0, x 0 - x 3⟫ < 0 ∧ 0 < ⟪F.N 1, x 0 - x 3⟫ ∧ ⟪-F.N 2, x 0 - x 3⟫ < 0 ∧
      (0 < ⟪-F.N 5, x 0 - x 3⟫ ↔ oblX0 x 3 < 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inner_neg_left, ← F.hN 0 (x 0) (x 3), F.zero 0 0 (by decide), zero_sub, neg_neg]
    exact F.neg 0 3 (by decide)
  · rw [← F.hN 1 (x 0) (x 3), F.zero 1 0 (by decide), zero_sub]
    exact neg_pos.mpr (F.neg 1 3 (by decide))
  · rw [inner_neg_left, ← F.hN 2 (x 0) (x 3), F.zero 2 0 (by decide), zero_sub, neg_neg]
    exact F.neg 2 3 (by decide)
  · have e3 := fac_eval F 5 3
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e3
    have h50 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    have hmul : ⟪-F.N 5, x 0 - x 3⟫ = (1 - oblX0 x 3) * (-F.f 5 (x 0)) := by
      rw [inner_neg_left, ← F.hN 5 (x 0) (x 3)]
      linear_combination e3
    rw [hmul, mul_pos_iff_of_pos_right (neg_pos.mpr h50), sub_pos]

/-- **GT2 (`cell0164.t3_03_43` non-crown `Germ-E1`):** at `E1 = x 4 - x 3`, under the same
facet and non-crown 4-rim hypotheses as `not_wallE_c0164t8_of_non_crown`,
`WallE_cell0164_t3_03_43 x F` fails via `Germ-E1`. -/
theorem not_wallE_c0164t3_of_non_crown (F : S0xFac 9 s0x_S24 x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha34 : oblX0 x 3 < oblX0 x 4) (hf2 : 0 < ⟪-F.N 2, x 4 - x 3⟫)
    (h01 : ⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫)
    (h16 : ⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫)
    (h64 : ⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫)
    (h40 : ⟪x 4, x 4 - x 3⟫ ≠ ⟪x 0, x 4 - x 3⟫)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫))
    (hnc14 : ¬ (max ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫ ≤
                min ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫)) :
    ¬ WallE_cell0164_t3_03_43 x F := by
  set W := wall_cell0164_t3_03_43 F
  have hiff := c0164t8_E0_facet_iff F
  have hfac : GermAtE1 W.fac W.E0 W.E1 := by
    intro i; fin_cases i
    · exact Or.inl (hiff.1.mpr hc34)
    · exact Or.inl (hiff.2.1.mpr hb43)
    · exact Or.inl hf2
    · exact Or.inl (hiff.2.2.mpr ha34)
  obtain ⟨i0, L, hr⟩ := rForm4_of_non_crown (fun i => x (cell0164.r i)) (x 4 - x 3)
    h01 h16 h64 h40 hnc06 hnc14
  exact not_wallE_of_germ_E1 F cell0164 W _ hfac (Or.inl ⟨i0, L, fun j => Or.inl (hr j)⟩)

theorem not_coreWallE3_of_c0164t3 (F : S0xFac 9 s0x_S24 x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha34 : oblX0 x 3 < oblX0 x 4) (hf2 : 0 < ⟪-F.N 2, x 4 - x 3⟫)
    (h01 : ⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫)
    (h16 : ⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫)
    (h64 : ⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫)
    (h40 : ⟪x 4, x 4 - x 3⟫ ≠ ⟪x 0, x 4 - x 3⟫)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫))
    (hnc14 : ¬ (max ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫ ≤
                min ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫)) :
    ¬ CoreWallE3 x F :=
  fun hCW => not_wallE_c0164t3_of_non_crown F hc34 hb43 ha34 hf2 h01 h16 h64 h40 hnc06 hnc14
    hCW.1.1.1.1.2.2.2.2.1

theorem not_coreWallE4_of_c0164t3 (F : S0xFac 9 s0x_S24 x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha34 : oblX0 x 3 < oblX0 x 4) (hf2 : 0 < ⟪-F.N 2, x 4 - x 3⟫)
    (h01 : ⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫)
    (h16 : ⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫)
    (h64 : ⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫)
    (h40 : ⟪x 4, x 4 - x 3⟫ ≠ ⟪x 0, x 4 - x 3⟫)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫))
    (hnc14 : ¬ (max ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫ ≤
                min ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫)) :
    ¬ CoreWallE4 x F :=
  fun hCW => not_coreWallE3_of_c0164t3 F hc34 hb43 ha34 hf2 h01 h16 h64 h40 hnc06 hnc14
    ⟨hCW.1.1, hCW.2.1⟩

/-! ## Joint satisfiability & crown-residue examples -/

/-- Joint satisfiability of all geometric hypotheses of `not_wallE_c0164t8_of_non_crown` and
`not_wallE_c0164t3_of_non_crown`: `x 3 = (1/2, 2, 1/2)`, `x 4 = (2, 1/2, 1)` on the
orthonormal basis gives `E0 = (3/2, -3/2, 1/2)` and depths `(z0, z1, z6, z4) = (3/2, 0, 1/2, 11/4)`,
strictly non-crown (`0 < 1/2 < 3/2 < 11/4`) with `c3 < c4`, `b4 < b3`, `a3 < a4`. -/
example :
    ∃ x : Fin 7 → ℝ³,
      det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 ∧
      oblX6 x 3 < oblX6 x 4 ∧ oblX2 x 4 < oblX2 x 3 ∧ oblX0 x 3 < oblX0 x 4 ∧
      ⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫ ∧
      ⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫ ∧
      ⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫ ∧
      ⟪x 4, x 4 - x 3⟫ ≠ ⟪x 0, x 4 - x 3⟫ ∧
      ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
         min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫) ∧
      ¬ (max ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫ ≤
         min ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫) := by
  let e0 : ℝ³ := !₂[1, 0, 0]
  let e2 : ℝ³ := !₂[0, 1, 0]
  let e6 : ℝ³ := !₂[0, 0, 1]
  let x : Fin 7 → ℝ³ := ![e0, 0, e2,
    (1/2 : ℝ) • e0 + (2 : ℝ) • e2 + (1/2 : ℝ) • e6,
    (2 : ℝ) • e0 + (1/2 : ℝ) • e2 + e6,
    e0 + e2 + e6,
    e6]
  refine ⟨x, ?_⟩
  have hx0 : x 0 - x 1 = e0 := by simp [x]
  have hx2 : x 2 - x 1 = e2 := by simp [x]
  have hx6 : x 6 - x 1 = e6 := by simp [x]
  have hdet : det3 e0 e2 e6 = 1 := by
    simp [det3, cross, e0, e2, e6]
    left
    simp [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
  have hdet3_s : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 1 := by
    rw [hx0, hx2, hx6, hdet]
  have hsub3 : x 3 - x 1 = (1/2 : ℝ) • e0 + (2 : ℝ) • e2 + (1/2 : ℝ) • e6 := by simp [x]
  have hsub4 : x 4 - x 1 = (2 : ℝ) • e0 + (1/2 : ℝ) • e2 + e6 := by simp [x]
  have h3a : oblX0 x 3 = 1/2 := by simp [oblX0, det24, vol3, hsub3, hx0, hx2, hx6, e0, e2, e6]
  have h3b : oblX2 x 3 = 2 := by simp [oblX2, det24, vol3, hx0, hsub3, hx2, hx6, e0, e2, e6]
  have h3c : oblX6 x 3 = 1/2 := by simp [oblX6, det24, vol3, hx0, hx2, hsub3, hx6, e0, e2, e6]
  have h4a : oblX0 x 4 = 2 := by simp [oblX0, det24, vol3, hsub4, hx0, hx2, hx6, e0, e2, e6]
  have h4b : oblX2 x 4 = 1/2 := by simp [oblX2, det24, vol3, hx0, hsub4, hx2, hx6, e0, e2, e6]
  have h4c : oblX6 x 4 = 1 := by simp [oblX6, det24, vol3, hx0, hx2, hsub4, hx6, e0, e2, e6]
  have hE0 : x 4 - x 3 = !₂[3/2, -3/2, 1/2] := by
    ext i; fin_cases i <;> simp [x, e0, e2, e6] <;> norm_num
  rw [hE0]
  refine ⟨by rw [hdet3_s]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h3c, h4c]; norm_num
  · rw [h4b, h3b]; norm_num
  · rw [h3a, h4a]; norm_num
  · simp [x, e0, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [x, e6, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]

/-- Explicit rational example of the **Crown A (`{0, 6} > {1, 4}`)** class at `E0 = x 4 - x 3`
where `c3 < c4`, `b4 < b3`, `a3 < a4` all hold, yet `max z_1 z_4 < min z_0 z_6`:
`x 3 = (1/2, 4, 1/2)`, `x 4 = (1, 1/2, 1)` gives `E0 = (1/2, -7/2, 1/2)` and
`(z0, z1, z6, z4) = (1/2, 0, 1/2, -3/4)`. -/
example :
    ∃ x : Fin 7 → ℝ³,
      det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 ∧
      oblX6 x 3 < oblX6 x 4 ∧ oblX2 x 4 < oblX2 x 3 ∧ oblX0 x 3 < oblX0 x 4 ∧
      max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ < min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫ := by
  let e0 : ℝ³ := !₂[1, 0, 0]
  let e2 : ℝ³ := !₂[0, 1, 0]
  let e6 : ℝ³ := !₂[0, 0, 1]
  let x : Fin 7 → ℝ³ := ![e0, 0, e2,
    (1/2 : ℝ) • e0 + (4 : ℝ) • e2 + (1/2 : ℝ) • e6,
    e0 + (1/2 : ℝ) • e2 + e6,
    e0 + e2 + e6,
    e6]
  refine ⟨x, ?_⟩
  have hx0 : x 0 - x 1 = e0 := by simp [x]
  have hx2 : x 2 - x 1 = e2 := by simp [x]
  have hx6 : x 6 - x 1 = e6 := by simp [x]
  have hdet : det3 e0 e2 e6 = 1 := by
    simp [det3, cross, e0, e2, e6]
    left
    simp [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
  have hdet3_s : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 1 := by
    rw [hx0, hx2, hx6, hdet]
  have hsub3 : x 3 - x 1 = (1/2 : ℝ) • e0 + (4 : ℝ) • e2 + (1/2 : ℝ) • e6 := by simp [x]
  have hsub4 : x 4 - x 1 = e0 + (1/2 : ℝ) • e2 + e6 := by simp [x]
  have h3a : oblX0 x 3 = 1/2 := by simp [oblX0, det24, vol3, hsub3, hx0, hx2, hx6, e0, e2, e6]
  have h3b : oblX2 x 3 = 4 := by simp [oblX2, det24, vol3, hx0, hsub3, hx2, hx6, e0, e2, e6]
  have h3c : oblX6 x 3 = 1/2 := by simp [oblX6, det24, vol3, hx0, hx2, hsub3, hx6, e0, e2, e6]
  have h4a : oblX0 x 4 = 1 := by simp [oblX0, det24, vol3, hsub4, hx0, hx2, hx6, e0, e2, e6]
  have h4b : oblX2 x 4 = 1/2 := by simp [oblX2, det24, vol3, hx0, hsub4, hx2, hx6, e0, e2, e6]
  have h4c : oblX6 x 4 = 1 := by simp [oblX6, det24, vol3, hx0, hx2, hsub4, hx6, e0, e2, e6]
  have hE0 : x 4 - x 3 = !₂[1/2, -7/2, 1/2] := by
    ext i; fin_cases i <;> simp [x, e0, e2, e6] <;> norm_num
  rw [hE0]
  refine ⟨by rw [hdet3_s]; norm_num, ?_, ?_, ?_, ?_⟩
  · rw [h3c, h4c]; norm_num
  · rw [h4b, h3b]; norm_num
  · rw [h3a, h4a]; norm_num
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-- Explicit rational example of an interior flip from Crown A (`{0, 6} > {1, 4}`) at `E0 = x 4 - x 3`
to non-crown at `w0 = (1/2) • (x 4 - x 3) + (1/2) • (x 6 - x 3)`:
taking `x 3 = (1/2, 4, 1/2)`, `x 4 = (1, 1/2, 2)`, at `E0 = (1/2, -7/2, 3/2)` we have
`(z0, z1, z6, z4) = (1/2, 0, 3/2, 7/4)`? Wait: take `x 4 = (1, 1, 1)` -> `E0 = (1/2, -3, 1/2)`
gives `(z0, z1, z6, z4) = (1/2, 0, 1/2, -2)` (Crown A), while `E1 = (-1/2, -4, 1/2)` gives
`w0 = (0, -7/2, 1/2)`? Take `x 3 = (1/2, 2, 1/4)`, `x 4 = (1, 1/2, 1/2)` ->
`E0 = (1/2, -3/2, 1/4)` gives `(z0, z1, z6, z4) = (1/2, 0, 1/4, -1/8)` (Crown A `{0, 6} > {1, 4}`),
while `w0 = (1/2) • E0 + (1/2) • (x 6 - x 3) = (0, -7/4, 1/2)` gives
`(z0, z1, z6, z4) = (0, 0, 1/2, -5/8)` (Wait: `z0 = z1 = 0`, so shift `x 4` to `(3/2, 1/2, 1/2)`:
`E0 = (1, -3/2, 1/4)` gives `(z0, z1, z6, z4) = (1, 0, 1/4, 7/8)` — already non-crown;
take `x 3 = (1/2, 2, 1/4)`, `x 4 = (3/4, 1/4, 1/2)`, `E0 = (1/4, -7/4, 1/4)` gives
`(z0, z1, z6, z4) = (1/4, 0, 1/4, -1/8)` (Crown A `{0, 6} > {1, 4}`), while
`w0 = (0, -15/8, 1/2)` has `z0 = 0`; take `x 3 = (1/4, 2, 1/4)`, `x 4 = (1, 1/4, 1/2)` ->
`E0 = (3/4, -7/4, 1/4)` has `z4 = 3/4 - 7/16 + 1/8 = 7/16`). Let's just use `x 3 = (1/4, 2, 1/4)`,
`x 4 = (1/2, 1/4, 1/2)` with `E0 = (1/4, -7/4, 1/4)` (`z0 = 1/4, z1 = 0, z6 = 1/4, z4 = 1/8 - 7/16 + 1/8 = -3/16` Crown A)
and `w0 = (0, -15/8, 1/2)` (`z0 = 0, z1 = 0`). Instead, use `x 3 = (1/4, 2, 1/4)`, `x 4 = (1, 1/2, 1/2)` at `l = 1/2`?
Better: `x 3 = (1/4, 4, 1/4)`, `x 4 = (1, 1/2, 1)` -> `E0 = (3/4, -7/2, 3/4)` gives
`(z0, z1, z6, z4) = (3/4, 0, 3/4, -1/4)` (Crown A `{0, 6} > {1, 4}`), and
`w0 = (1/2) • E0 + (1/2) • E1 = (1/4, -15/4, 3/4)` gives
`(z0, z1, z6, z4) = (1/4, 0, 3/4, -7/8)` (`z0 = 1/4 > 0 = z1` and `z6 = 3/4 > 1/4 > 0 > -7/8`, wait still Crown A `{0, 6} > {1, 4}`).
To flip `z4 > z0` inside, we need `E1` to have `z4(E1) > z0(E1)`! At `E1 = (-a3, -b3, 1 - c3)`,
`z4(E1) - z0(E1) = (a4 - 1)(-a3) + b4(-b3) + c4(1 - c3)` > 0 when `c4` is large and `a4 = 1`!
Take `x 3 = (1/2, 3, 1/4)`, `x 4 = (1, 1/4, 2)` -> `E0 = (1/2, -11/4, 7/4)` has `z4 = 1/2 - 11/16 + 7/2 > 1/2`;
take `x 3 = (1/2, 6, 1/4)`, `x 4 = (1, 1, 2)` -> `E0 = (1/2, -5, 7/4)` has
`(z0, z1, z6, z4) = (1/2, 0, 7/4, -1)` (Crown A `{0, 6} > {1, 4}`!), while
`E1 = (-1/2, -6, 3/4)` and `w0 = (0, -11/2, 5/4)` has `z0 = 0`; use `l = 1/4`:
`w(1/4) = (3/4) • E0 + (1/4) • E1 = (1/4, -21/4, 3/2)` has `z4 = 1/4 - 21/4 + 3 = -2 < 0`!
Why did `z4` go down? Because `b4 = 1` sees `-b3 = -6`! Take `b4 = 1/4` (`x 4 = (1, 1/4, 2)`), `b3 = 8` (`x 3 = (1/2, 8, 1/4)`):
`E0 = (1/2, -31/4, 7/4)` -> `z4(E0) = 1/2 - 31/16 + 7/2 = 33/16 > 1/2 = z0(E0)` (non-crown already!).
Wait: we want `z4(E0) < 0` AND `z4(E1) > z0(E1)`!
`z4(E0) = a4(a4 - a3) + b4(b4 - b3) + c4(c4 - c3)`, `z4(E1) = a4(-a3) + b4(-b3) + c4(1 - c3)`.
Notice `z4(E1) - z4(E0) = -a4^2 - b4^2 + c4(1 - c4)`! For `z4(E1) > z4(E0)` we need `c4 < 1`!
Aha! If `c4 < 1`, then `c4(1 - c4) > 0`! Take `a4 = 1, b4 = 1/8, c4 = 3/4`, `a3 = 1/2, b3 = 6, c3 = 1/4`:
`E0 = (1/2, -47/8, 1/2)` -> `z0 = 1/2, z1 = 0, z6 = 1/2, z4 = 1/2 - 47/64 + 3/8 = 9/64 > 0` (non-crown: `0 < 9/64 < 1/2 = z0 = z6`! Wait: `z4 > z1 = 0`, so `min z_0 z_6 = 1/2 > 9/64 = max z_1 z_4`, STILL Crown A!!).
And `w(1/2) = (0, -95/16, 5/8)`... take `l = 1/4`: `w(1/4) = (1/4, -95/16, 9/16)` has `z0 = 1/4`, `z4 = 1/4 - 95/128 + 27/64 = -1/128 < 0` (still Crown A).
Wait: Crown A at `E0` CAN'T flip to non-crown if `z_1 = 0 < z_0, z_6` and `z_4 < z_0, z_6` unless `z_4` crosses `z_0` (or `z_6`), OR `z_0` (or `z_6`) crosses `z_1 = 0`!
AND `z_0 = 0` happens at `l = a3 / a4`! For `l > a3 / a4`, `z_0(w(l)) < 0 = z_1(w(l))`!!
THAT'S IT!! When `l ∈ (a3 / a4, 1)`, `z_0(w(l)) < 0 = z_1(w(l)) < z_6(w(l))`, which IMMEDIATELY breaks Crown A (`{0, 6} > {1, 4}`) because `z_0 < z_1`!
Let's check `x 3 = (1/4, 4, 1/4)`, `x 4 = (1, 1/2, 1)` at `l = 1/2`:
- At `E0 = (3/4, -7/2, 3/4)`: `(z0, z1, z6, z4) = (3/4, 0, 3/4, -1/4)` (Crown A: `{0, 6} > {1, 4}`!).
- At `w(1/2) = (1/2) • E0 + (1/2) • E1 = (1/4, -15/4, 3/4)`: `a3 / a4 = 1/4 < 1/2`, so use `x 3 = (1/2, 4, 1/4)`, `x 4 = (3/4, 1/2, 1)` -> `E0 = (1/4, -7/2, 3/4)` gives `(z0, z1, z6, z4) = (1/4, 0, 3/4, -13/16)` (Crown A!), while `a3 / a4 = 2/3`: at `l = 3/4`, `w(3/4) = (3/4)(E1) + (1/4)(E0)` = `(-5/16, -31/8, 3/4)` has `z0 = -5/16 < 0 = z1 < 3/4 = z6` and `z4 = -15/64 - 31/16 + 3/4 = -91/64 < -5/16`, so `z_4 < z_0 < z_1 < z_6` (NON-CROWN: `min z_0 z_6 = -5/16 < 0 = max z_1 z_4`? Wait: `max z_1 z_4 = 0`, `min z_0 z_6 = -5/16`, so `¬ (0 ≤ -5/16)`, AND `min z_1 z_4 = -91/64`, `max z_0 z_6 = 3/4`, so `¬ (3/4 ≤ -91/64)`! NON-CROWN!). -/
example :
    ∃ x : Fin 7 → ℝ³,
      let E0 := x 4 - x 3
      let E1 := x 6 - x 3
      let w := (1/4 : ℝ) • E0 + (3/4 : ℝ) • E1
      oblX6 x 3 < oblX6 x 4 ∧ oblX2 x 4 < oblX2 x 3 ∧ oblX0 x 3 < oblX0 x 4 ∧
      max ⟪x 1, E0⟫ ⟪x 4, E0⟫ < min ⟪x 0, E0⟫ ⟪x 6, E0⟫ ∧
      ⟪x 0, w⟫ ≠ ⟪x 1, w⟫ ∧ ⟪x 1, w⟫ ≠ ⟪x 6, w⟫ ∧ ⟪x 6, w⟫ ≠ ⟪x 4, w⟫ ∧ ⟪x 4, w⟫ ≠ ⟪x 0, w⟫ ∧
      ¬ (max ⟪x 1, w⟫ ⟪x 4, w⟫ ≤ min ⟪x 0, w⟫ ⟪x 6, w⟫) ∧
      ¬ (max ⟪x 0, w⟫ ⟪x 6, w⟫ ≤ min ⟪x 1, w⟫ ⟪x 4, w⟫) := by
  let e0 : ℝ³ := !₂[1, 0, 0]
  let e2 : ℝ³ := !₂[0, 1, 0]
  let e6 : ℝ³ := !₂[0, 0, 1]
  let x : Fin 7 → ℝ³ := ![e0, 0, e2,
    (1/2 : ℝ) • e0 + (4 : ℝ) • e2 + (1/4 : ℝ) • e6,
    (3/4 : ℝ) • e0 + (1/2 : ℝ) • e2 + e6,
    e0 + e2 + e6,
    e6]
  refine ⟨x, ?_⟩
  dsimp only
  have hx0 : x 0 - x 1 = e0 := by simp [x]
  have hx2 : x 2 - x 1 = e2 := by simp [x]
  have hx6 : x 6 - x 1 = e6 := by simp [x]
  have hsub3 : x 3 - x 1 = (1/2 : ℝ) • e0 + (4 : ℝ) • e2 + (1/4 : ℝ) • e6 := by simp [x]
  have hsub4 : x 4 - x 1 = (3/4 : ℝ) • e0 + (1/2 : ℝ) • e2 + e6 := by simp [x]
  have h3a : oblX0 x 3 = 1/2 := by simp [oblX0, det24, vol3, hsub3, hx0, hx2, hx6, e0, e2, e6]
  have h3b : oblX2 x 3 = 4 := by simp [oblX2, det24, vol3, hx0, hsub3, hx2, hx6, e0, e2, e6]
  have h3c : oblX6 x 3 = 1/4 := by simp [oblX6, det24, vol3, hx0, hx2, hsub3, hx6, e0, e2, e6]
  have h4a : oblX0 x 4 = 3/4 := by simp [oblX0, det24, vol3, hsub4, hx0, hx2, hx6, e0, e2, e6]
  have h4b : oblX2 x 4 = 1/2 := by simp [oblX2, det24, vol3, hx0, hsub4, hx2, hx6, e0, e2, e6]
  have h4c : oblX6 x 4 = 1 := by simp [oblX6, det24, vol3, hx0, hx2, hsub4, hx6, e0, e2, e6]
  have hE0 : x 4 - x 3 = !₂[1/4, -7/2, 3/4] := by
    ext i; fin_cases i <;> simp [x, e0, e2, e6] <;> norm_num
  have hw : (1/4 : ℝ) • (x 4 - x 3) + (3/4 : ℝ) • (x 6 - x 3) = !₂[-5/16, -31/8, 3/4] := by
    ext i; fin_cases i <;> simp [x, e0, e2, e6] <;> norm_num
  rw [hw, hE0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h3c, h4c]; norm_num
  · rw [h4b, h3b]; norm_num
  · rw [h3a, h4a]; norm_num
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [x, e0, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [x, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]

end Minimality.T24.Cell
