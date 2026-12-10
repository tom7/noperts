import Minimality.LexCell
import Minimality.MidQuad2

/-!
# Middle piece triple tie `T056`, obtuse part (`T056Obtuse.lean`, HT153)

Formalizes the obtuse remainder of `T056` (`t056_s162_REPORT.md` §4 + `t056_s165_REPORT.md` §3):
* Facet-sign derivations from `F : S0xFac 9 s0x_S24 x` and identities `E1..E3` for
  `b56 = x 6 - x 5` and `b* = x 6 - P` (`P = x 0 + α₂ (x 5 - x 0) + β₂ (x 6 - x 0) = x 2 - γ₂ u`).
* `isRupert_T056_view56p` (`T1A`: `b = x 6 - x 5`, `d1 = u`, `d2 = 0`, rims `![0, 4, 3, 2]` / `![0, 4, 3, 2, 1]`).
* `isRupert_T056_view56m` (`T1B`: `b = x 6 - x 5`, `d1 = -u`, `d2 = 0`, rims `![0, 4, 3, 2]` / `![0, 4, 3, 2, 1]`).
* `isRupert_T056_bStar_gt` (`β₂ > 1`: `b*`, `d1 = -u`, `d2 = -(x 5 - x 0)`, triangle rim `![2, 5, 3]` via `silL_of_cell` + `s0x_sil_isRupert_lex`).
* `isRupert_T056_bStar_lt` (`β₂ < 1`: `b*`, `d1 = -u`, `d2 = x 5 - x 0`, rims `![0, 4, 3, 2]` / `![0, 4, 3, 2, 1]`).
* `isRupert_T056_bStar_eq1` (`β₂ = 1`: `b*`, `d1 = x 6 - x 0`, `d2 = -u`, rim `![0, 2, 3, 4]`).
* `isRupert_T056_obtuse`: combined dispatcher over `T1A`, `T1B`, and `β₂ < 1 / = 1 / > 1`.
-/

namespace Minimality.T056Obtuse

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.T24.SAT Minimality.LexCell

private def c0432 : ZMod 4 → Fin 7 := ![0, 4, 3, 2]
private def c04321 : ZMod 5 → Fin 7 := ![0, 4, 3, 2, 1]
private def c253 : ZMod 3 → Fin 7 := ![2, 5, 3]
private def c0234 : ZMod 4 → Fin 7 := ![0, 2, 3, 4]

private lemma inj_c0432 : Function.Injective c0432 := by
  intro i j h
  have hZ : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
  rcases hZ i with rfl | rfl | rfl | rfl <;> rcases hZ j with rfl | rfl | rfl | rfl <;>
    simp_all [c0432]

private lemma inj_c04321 : Function.Injective c04321 := by
  intro i j h
  have hZ : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  rcases hZ i with rfl | rfl | rfl | rfl | rfl <;> rcases hZ j with rfl | rfl | rfl | rfl | rfl <;>
    simp_all [c04321]

private lemma inj_c253 : Function.Injective c253 := by
  intro i j h
  have hZ : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  rcases hZ i with rfl | rfl | rfl <;> rcases hZ j with rfl | rfl | rfl <;>
    simp_all [c253]

private lemma inj_c0234 : Function.Injective c0234 := by
  intro i j h
  have hZ : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
  rcases hZ i with rfl | rfl | rfl | rfl <;> rcases hZ j with rfl | rfl | rfl | rfl <;>
    simp_all [c0234]

/-! ## Route T1A: view `56 + u` (`b = x 6 - x 5`, `d1 = x 3 - x 2`, `d2 = 0`) -/

/-- **HT153 (`isRupert_T056_view56p`)**: `T1A` view `b = x 6 - x 5`, `d1 = x 3 - x 2`, `d2 = 0`.
Facet signs for `B, C, D, E, F, G, H, I` are derived directly from `F : S0xFac`; facet `A`
dispatches to `![0, 4, 3, 2]` (`U = {0,1,4,5,7,8}`) or `![0, 4, 3, 2, 1]` (`Dn = {0,2,3,6}`). -/
theorem isRupert_T056_view56p {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hR4 : RobUniLex (fun i : ZMod 4 =>
      (⟪x (c0432 i), x 6 - x 5⟫, ⟪x (c0432 i), x 3 - x 2⟫, (0 : ℝ))))
    (hR5 : RobUniLex (fun i : ZMod 5 =>
      (⟪x (c04321 i), x 6 - x 5⟫, ⟪x (c04321 i), x 3 - x 2⟫, (0 : ℝ)))) :
    IsRupert (univ.image x) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  let b : ℝ³ := x 6 - x 5
  let d1 : ℝ³ := x 3 - x 2
  have hU_base : ∀ t ∈ ({1, 4, 5, 7, 8} : Finset (Fin 9)),
      LexPos3 ⟪F.N t, b⟫ ⟪F.N t, d1⟫ 0 := by
    intro t ht
    left; dsimp [b]
    fin_cases t <;> simp at ht <;>
    · rw [F.inner_sub, F.zero _ 6 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg _ 5 (by decide))
  have hD_base : ∀ t ∈ ({2, 3, 6} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, d1⟫) 0 := by
    intro t ht
    left; dsimp [b]
    fin_cases t <;> simp at ht <;>
    · rw [F.inner_sub, F.zero _ 5 (by decide), sub_zero]
      exact neg_pos.mpr (F.neg _ 6 (by decide))
  have hA_ne : ⟪F.N 0, b⟫ ≠ 0 ∨ ⟪F.N 0, d1⟫ ≠ 0 := by
    right; dsimp [d1]
    rw [F.inner_sub, F.zero 0 2 (by decide), sub_zero]
    exact (F.neg 0 3 (by decide)).ne
  by_cases hA_pos : LexPos3 ⟪F.N 0, b⟫ ⟪F.N 0, d1⟫ 0
  · have hcyc : S0xCycUD s0x_S24 c0432 {0, 1, 4, 5, 7, 8} {2, 3, 6} := by decide
    refine LexCell.isRupert_of_lexCell (k := 4) (by norm_num) F hx inj_c0432 hcyc b d1 0 ?_ ?_
      (by simpa only [inner_zero_right] using hR4)
    · intro t ht
      have ht' : t = 0 ∨ t ∈ ({1, 4, 5, 7, 8} : Finset (Fin 9)) := by
        simpa [Finset.mem_insert] using ht
      rcases ht' with rfl | ht'
      · simpa only [inner_zero_right] using hA_pos
      · simpa only [inner_zero_right] using hU_base t ht'
    · intro t ht; simpa only [inner_zero_right, neg_zero] using hD_base t ht
  · have hA_neg : LexPos3 (-⟪F.N 0, b⟫) (-⟪F.N 0, d1⟫) 0 := by
      rcases lt_trichotomy ⟪F.N 0, b⟫ 0 with h | h | h
      · exact Or.inl (neg_pos.mpr h)
      · have hd1 : ⟪F.N 0, d1⟫ ≠ 0 := hA_ne.resolve_left (not_not.mpr h)
        rcases lt_or_gt_of_ne hd1 with h1 | h1
        · exact Or.inr ⟨by rw [h, neg_zero], Or.inl (neg_pos.mpr h1)⟩
        · exact absurd (Or.inr ⟨h, Or.inl h1⟩) hA_pos
      · exact absurd (Or.inl h) hA_pos
    have hcyc : S0xCycUD s0x_S24 c04321 {1, 4, 5, 7, 8} {0, 2, 3, 6} := by decide
    refine LexCell.isRupert_of_lexCell (k := 5) (by norm_num) F hx inj_c04321 hcyc b d1 0 ?_ ?_
      (by simpa only [inner_zero_right] using hR5)
    · intro t ht; simpa only [inner_zero_right] using hU_base t ht
    · intro t ht
      have ht' : t = 0 ∨ t ∈ ({2, 3, 6} : Finset (Fin 9)) := by
        simpa [Finset.mem_insert] using ht
      rcases ht' with rfl | ht'
      · simpa only [inner_zero_right, neg_zero] using hA_neg
      · simpa only [inner_zero_right, neg_zero] using hD_base t ht'

/-! ## Route T1B: view `56 - u` (`b = x 6 - x 5`, `d1 = x 2 - x 3`, `d2 = 0`) -/

/-- **HT153 (`isRupert_T056_view56m`)**: `T1B` view `b = x 6 - x 5`, `d1 = -(x 3 - x 2)`, `d2 = 0`. -/
theorem isRupert_T056_view56m {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hR4 : RobUniLex (fun i : ZMod 4 =>
      (⟪x (c0432 i), x 6 - x 5⟫, ⟪x (c0432 i), -(x 3 - x 2)⟫, (0 : ℝ))))
    (hR5 : RobUniLex (fun i : ZMod 5 =>
      (⟪x (c04321 i), x 6 - x 5⟫, ⟪x (c04321 i), -(x 3 - x 2)⟫, (0 : ℝ)))) :
    IsRupert (univ.image x) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  let b : ℝ³ := x 6 - x 5
  let d1 : ℝ³ := -(x 3 - x 2)
  have hU_base : ∀ t ∈ ({1, 4, 5, 7, 8} : Finset (Fin 9)),
      LexPos3 ⟪F.N t, b⟫ ⟪F.N t, d1⟫ 0 := by
    intro t ht
    left; dsimp [b]
    fin_cases t <;> simp at ht <;>
    · rw [F.inner_sub, F.zero _ 6 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg _ 5 (by decide))
  have hD_base : ∀ t ∈ ({2, 3, 6} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, d1⟫) 0 := by
    intro t ht
    left; dsimp [b]
    fin_cases t <;> simp at ht <;>
    · rw [F.inner_sub, F.zero _ 5 (by decide), sub_zero]
      exact neg_pos.mpr (F.neg _ 6 (by decide))
  have hA_ne : ⟪F.N 0, b⟫ ≠ 0 ∨ ⟪F.N 0, d1⟫ ≠ 0 := by
    right; dsimp [d1]
    rw [inner_neg_right, F.inner_sub, F.zero 0 2 (by decide), sub_zero]
    exact neg_ne_zero.mpr (F.neg 0 3 (by decide)).ne
  by_cases hA_pos : LexPos3 ⟪F.N 0, b⟫ ⟪F.N 0, d1⟫ 0
  · have hcyc : S0xCycUD s0x_S24 c0432 {0, 1, 4, 5, 7, 8} {2, 3, 6} := by decide
    refine LexCell.isRupert_of_lexCell (k := 4) (by norm_num) F hx inj_c0432 hcyc b d1 0 ?_ ?_
      (by simpa only [inner_zero_right] using hR4)
    · intro t ht
      have ht' : t = 0 ∨ t ∈ ({1, 4, 5, 7, 8} : Finset (Fin 9)) := by
        simpa [Finset.mem_insert] using ht
      rcases ht' with rfl | ht'
      · simpa only [inner_zero_right] using hA_pos
      · simpa only [inner_zero_right] using hU_base t ht'
    · intro t ht; simpa only [inner_zero_right, neg_zero] using hD_base t ht
  · have hA_neg : LexPos3 (-⟪F.N 0, b⟫) (-⟪F.N 0, d1⟫) 0 := by
      rcases lt_trichotomy ⟪F.N 0, b⟫ 0 with h | h | h
      · exact Or.inl (neg_pos.mpr h)
      · have hd1 : ⟪F.N 0, d1⟫ ≠ 0 := hA_ne.resolve_left (not_not.mpr h)
        rcases lt_or_gt_of_ne hd1 with h1 | h1
        · exact Or.inr ⟨by rw [h, neg_zero], Or.inl (neg_pos.mpr h1)⟩
        · exact absurd (Or.inr ⟨h, Or.inl h1⟩) hA_pos
      · exact absurd (Or.inl h) hA_pos
    have hcyc : S0xCycUD s0x_S24 c04321 {1, 4, 5, 7, 8} {0, 2, 3, 6} := by decide
    refine LexCell.isRupert_of_lexCell (k := 5) (by norm_num) F hx inj_c04321 hcyc b d1 0 ?_ ?_
      (by simpa only [inner_zero_right] using hR5)
    · intro t ht; simpa only [inner_zero_right] using hU_base t ht
    · intro t ht
      have ht' : t = 0 ∨ t ∈ ({2, 3, 6} : Finset (Fin 9)) := by
        simpa [Finset.mem_insert] using ht
      rcases ht' with rfl | ht'
      · simpa only [inner_zero_right, neg_zero] using hA_neg
      · simpa only [inner_zero_right, neg_zero] using hD_base t ht'

/-! ## Identities E1, E2, E3 for `b* = x 6 - P` -/

private lemma bStar_E1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {al2 be2 : ℝ} {P : ℝ³}
    (hP1 : P = x 0 + al2 • (x 5 - x 0) + be2 • (x 6 - x 0)) (f : Fin 9) :
    ⟪F.N f, x 6 - P⟫ = (1 - be2) * (F.f f (x 6) - F.f f (x 0)) - al2 * (F.f f (x 5) - F.f f (x 0)) := by
  have hsub : x 6 - P = (1 - be2) • (x 6 - x 0) - al2 • (x 5 - x 0) := by
    rw [hP1]; module
  rw [hsub, inner_sub_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

private lemma bStar_E2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {ga2 : ℝ} {P : ℝ³}
    (hP2 : P = x 2 - ga2 • (x 3 - x 2)) (f : Fin 9) :
    ⟪F.N f, x 6 - P⟫ = (F.f f (x 6) - F.f f (x 2)) + ga2 * ⟪F.N f, x 3 - x 2⟫ := by
  have hsub : x 6 - P = (x 6 - x 2) + ga2 • (x 3 - x 2) := by
    rw [hP2]; module
  rw [hsub, inner_add_right, real_inner_smul_right, F.inner_sub]

private lemma bStar_E3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {ga2 : ℝ} {P : ℝ³}
    (hP2 : P = x 2 - ga2 • (x 3 - x 2)) (f : Fin 9) :
    ⟪F.N f, x 6 - P⟫ = (F.f f (x 6) - F.f f (x 3)) + (ga2 + 1) * ⟪F.N f, x 3 - x 2⟫ := by
  have hsub : x 6 - P = (x 6 - x 3) + (ga2 + 1) • (x 3 - x 2) := by
    rw [hP2]; module
  rw [hsub, inner_add_right, real_inner_smul_right, F.inner_sub]

private lemma bStar_common_signs {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {al2 be2 ga2 : ℝ} {P : ℝ³}
    (hal2 : 0 < al2) (hga2_neg : ga2 < 0) (hga2_gt : -1 < ga2)
    (hP1 : P = x 0 + al2 • (x 5 - x 0) + be2 • (x 6 - x 0))
    (hP2 : P = x 2 - ga2 • (x 3 - x 2))
    (huF : ⟪F.N 5, x 3 - x 2⟫ < 0) (huG : ⟪F.N 6, x 3 - x 2⟫ = 0)
    (huH : ⟪F.N 7, x 3 - x 2⟫ = 0) (huI : 0 < ⟪F.N 8, x 3 - x 2⟫) :
    0 < ⟪F.N 1, x 6 - P⟫ ∧ 0 < ⟪F.N 4, x 6 - P⟫ ∧ 0 < ⟪F.N 5, x 6 - P⟫ ∧
    0 < ⟪F.N 8, x 6 - P⟫ ∧ ⟪F.N 6, x 6 - P⟫ < 0 ∧ ⟪F.N 7, x 6 - P⟫ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bStar_E1 F hP1 1, F.zero 1 0 (by decide), F.zero 1 6 (by decide), sub_self, mul_zero,
      sub_zero, zero_sub, ← mul_neg]
    exact mul_pos hal2 (neg_pos.mpr (F.neg 1 5 (by decide)))
  · rw [bStar_E1 F hP1 4, F.zero 4 0 (by decide), F.zero 4 6 (by decide), sub_self, mul_zero,
      sub_zero, zero_sub, ← mul_neg]
    exact mul_pos hal2 (neg_pos.mpr (F.neg 4 5 (by decide)))
  · rw [bStar_E2 F hP2 5, F.zero 5 2 (by decide), F.zero 5 6 (by decide), sub_self, zero_add]
    exact mul_pos_of_neg_of_neg hga2_neg huF
  · rw [bStar_E3 F hP2 8, F.zero 8 3 (by decide), F.zero 8 6 (by decide), sub_self, zero_add]
    exact mul_pos (by linarith) huI
  · rw [bStar_E2 F hP2 6, F.zero 6 2 (by decide), huG, mul_zero, add_zero, sub_zero]
    exact F.neg 6 6 (by decide)
  · rw [bStar_E2 F hP2 7, F.zero 7 2 (by decide), F.zero 7 6 (by decide), huH, mul_zero,
      sub_self, add_zero]

private lemma bStar_H_e5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {al2 be2 ga2 : ℝ} {P : ℝ³}
    (hal2 : 0 < al2)
    (hP1 : P = x 0 + al2 • (x 5 - x 0) + be2 • (x 6 - x 0))
    (hP2 : P = x 2 - ga2 • (x 3 - x 2))
    (huH : ⟪F.N 7, x 3 - x 2⟫ = 0) :
    al2 * ⟪F.N 7, x 5 - x 0⟫ = (1 - be2) * (-F.f 7 (x 0)) := by
  have h0 : ⟪F.N 7, x 6 - P⟫ = 0 := by
    rw [bStar_E2 F hP2 7, F.zero 7 2 (by decide), F.zero 7 6 (by decide), huH, mul_zero,
      sub_self, add_zero]
  rw [bStar_E1 F hP1 7, F.zero 7 6 (by decide), zero_sub] at h0
  rw [F.inner_sub]; linarith

/-! ## Route T2' (`β₂ > 1`): triangle rim `![2, 5, 3]` -/

/-- **HT153 (`isRupert_T056_bStar_gt`)**: for `β₂ > 1`, `b* = x 6 - P` with tilt `-(x 5 - x 0)`
closes via the triangle rim `![2, 5, 3]` (`U = {0,1,2,3,4,5,7,8}`, `Dn = {6}`) directly from
`F`, `E1..E3`, and the middle `u`-signs (`⟪F.N 5, u⟫ < 0`, `⟪F.N 6, u⟫ = ⟪F.N 7, u⟫ = 0`,
`0 < ⟪F.N 8, u⟫`). -/
theorem isRupert_T056_bStar_gt {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {al2 be2 ga2 : ℝ} {P : ℝ³}
    (hal2 : 0 < al2) (hbe2 : 1 < be2) (hga2_neg : ga2 < 0) (hga2_gt : -1 < ga2)
    (hP1 : P = x 0 + al2 • (x 5 - x 0) + be2 • (x 6 - x 0))
    (hP2 : P = x 2 - ga2 • (x 3 - x 2))
    (huF : ⟪F.N 5, x 3 - x 2⟫ < 0) (huG : ⟪F.N 6, x 3 - x 2⟫ = 0)
    (huH : ⟪F.N 7, x 3 - x 2⟫ = 0) (huI : 0 < ⟪F.N 8, x 3 - x 2⟫) :
    IsRupert (univ.image x) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  let b : ℝ³ := x 6 - P
  let d1 : ℝ³ := x 3 - x 2
  let d2 : ℝ³ := -(x 5 - x 0)
  obtain ⟨hB, hE, hF, hI, hG, hH⟩ :=
    bStar_common_signs F hal2 hga2_neg hga2_gt hP1 hP2 huF huG huH huI
  have hA : 0 < ⟪F.N 0, b⟫ := by
    dsimp [b]
    rw [bStar_E1 F hP1 0, F.zero 0 0 (by decide), sub_zero]
    have h1 : 0 ≤ (1 - be2) * F.f 0 (x 6) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (F.neg 0 6 (by decide)).le
    have h2 : 0 < -al2 * F.f 0 (x 5) := by
      rw [neg_mul, ← mul_neg]; exact mul_pos hal2 (neg_pos.mpr (F.neg 0 5 (by decide)))
    linarith
  have hC : 0 < ⟪F.N 2, b⟫ := by
    dsimp [b]
    rw [bStar_E1 F hP1 2, F.zero 2 0 (by decide), F.zero 2 5 (by decide), sub_self, mul_zero,
      sub_zero, sub_zero]
    exact mul_pos_of_neg_of_neg (by linarith) (F.neg 2 6 (by decide))
  have hD : 0 < ⟪F.N 3, b⟫ := by
    dsimp [b]
    rw [bStar_E1 F hP1 3, F.zero 3 0 (by decide), F.zero 3 5 (by decide), sub_self, mul_zero,
      sub_zero, sub_zero]
    exact mul_pos_of_neg_of_neg (by linarith) (F.neg 3 6 (by decide))
  have hH_d2 : 0 < ⟪F.N 7, d2⟫ := by
    dsimp [d2]
    rw [inner_neg_right]
    have heq := bStar_H_e5 F hal2 hP1 hP2 huH
    have hpos : 0 < (be2 - 1) * (-F.f 7 (x 0)) :=
      mul_pos (by linarith) (neg_pos.mpr (F.neg 7 0 (by decide)))
    nlinarith
  let U0 : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 7, 8}
  let Dn0 : Finset (Fin 9) := {6}
  have hcyc : S0xCycUD s0x_S24 c253 U0 Dn0 := by decide
  have hU_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ U0, 0 < ⟪F.N t, b + ε • d1 + ε ^ 2 • d2⟫ := by
    refine Filter.eventually_all_finset U0 |>.2 fun t ht => ?_
    have hl : LexPos3 ⟪F.N t, b⟫ ⟪F.N t, d1⟫ ⟪F.N t, d2⟫ := by
      fin_cases t <;> simp [U0] at ht
      · exact Or.inl hA
      · exact Or.inl hB
      · exact Or.inl hC
      · exact Or.inl hD
      · exact Or.inl hE
      · exact Or.inl hF
      · exact Or.inr ⟨hH, Or.inr ⟨huH, hH_d2⟩⟩
      · exact Or.inl hI
    filter_upwards [LexCell.ev_lexPos3 hl] with ε hε
    simpa only [inner_add_right, real_inner_smul_right] using hε
  have hD_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Dn0, ⟪F.N t, b + ε • d1 + ε ^ 2 • d2⟫ < 0 := by
    refine Filter.eventually_all_finset Dn0 |>.2 fun t ht => ?_
    have ht6 : t = 6 := by simpa [Dn0] using ht
    subst ht6
    filter_upwards [LexCell.ev_lexPos3 (Or.inl (neg_pos.mpr hG) : LexPos3 (-⟪F.N 6, b⟫) (-⟪F.N 6, d1⟫) (-⟪F.N 6, d2⟫))] with ε hε
    simp only [inner_add_right, real_inner_smul_right] at hε ⊢
    linarith
  obtain ⟨ε, hUε, hDε⟩ := (hU_ev.and hD_ev).exists
  have hcell : CellAt F U0 Dn0 (b + ε • d1 + ε ^ 2 • d2) := ⟨hUε, hDε⟩
  have hne : b + ε • d1 + ε ^ 2 • d2 ≠ 0 := by
    intro h0
    have h6 := hDε 6 (by simp [Dn0])
    rw [h0, inner_zero_right] at h6
    exact lt_irrefl 0 h6
  obtain ⟨D⟩ := silL_of_cell F hcyc hcell.cellLe hcell
  have hR : RobUni (fun i : ZMod 3 => ⟪x (c253 i), b + ε • d1 + ε ^ 2 • d2⟫) := by
    intro B b' c' d' hb' hbc' hcd' hd'
    omega
  exact s0x_sil_isRupert_lex (by norm_num : 3 ≤ 3) hx inj_c253 hne D hR

/-! ## Route T2' (`β₂ < 1`): rims `![0, 4, 3, 2]` / `![0, 4, 3, 2, 1]` -/

/-- **HT153 (`isRupert_T056_bStar_lt`)**: for `0 < β₂ < 1`, `b* = x 6 - P` with tilt `d1 = -u`,
`d2 = x 5 - x 0`. Derives `B, C, D, E, F, G, H, I` signs from `F` + `E1..E3` and dispatches `A`. -/
theorem isRupert_T056_bStar_lt {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {al2 be2 ga2 : ℝ} {P : ℝ³}
    (hal2 : 0 < al2) (hbe2_lt : be2 < 1) (hga2_neg : ga2 < 0) (hga2_gt : -1 < ga2)
    (hP1 : P = x 0 + al2 • (x 5 - x 0) + be2 • (x 6 - x 0))
    (hP2 : P = x 2 - ga2 • (x 3 - x 2))
    (huF : ⟪F.N 5, x 3 - x 2⟫ < 0) (huG : ⟪F.N 6, x 3 - x 2⟫ = 0)
    (huH : ⟪F.N 7, x 3 - x 2⟫ = 0) (huI : 0 < ⟪F.N 8, x 3 - x 2⟫)
    (hR4 : RobUniLex (fun i : ZMod 4 =>
      (⟪x (c0432 i), x 6 - P⟫, ⟪x (c0432 i), -(x 3 - x 2)⟫, ⟪x (c0432 i), x 5 - x 0⟫)))
    (hR5 : RobUniLex (fun i : ZMod 5 =>
      (⟪x (c04321 i), x 6 - P⟫, ⟪x (c04321 i), -(x 3 - x 2)⟫, ⟪x (c04321 i), x 5 - x 0⟫))) :
    IsRupert (univ.image x) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  let b : ℝ³ := x 6 - P
  let d1 : ℝ³ := -(x 3 - x 2)
  let d2 : ℝ³ := x 5 - x 0
  obtain ⟨hB, hE, hF, hI, hG, hH⟩ :=
    bStar_common_signs F hal2 hga2_neg hga2_gt hP1 hP2 huF huG huH huI
  have hC : ⟪F.N 2, b⟫ < 0 := by
    dsimp [b]
    rw [bStar_E1 F hP1 2, F.zero 2 0 (by decide), F.zero 2 5 (by decide), sub_self, mul_zero,
      sub_zero, sub_zero]
    exact mul_neg_of_pos_of_neg (by linarith) (F.neg 2 6 (by decide))
  have hD : ⟪F.N 3, b⟫ < 0 := by
    dsimp [b]
    rw [bStar_E1 F hP1 3, F.zero 3 0 (by decide), F.zero 3 5 (by decide), sub_self, mul_zero,
      sub_zero, sub_zero]
    exact mul_neg_of_pos_of_neg (by linarith) (F.neg 3 6 (by decide))
  have hH_d2 : 0 < ⟪F.N 7, d2⟫ := by
    dsimp [d2]
    have heq := bStar_H_e5 F hal2 hP1 hP2 huH
    have hpos : 0 < (1 - be2) * (-F.f 7 (x 0)) :=
      mul_pos (by linarith) (neg_pos.mpr (F.neg 7 0 (by decide)))
    nlinarith
  have hU_base : ∀ t ∈ ({1, 4, 5, 7, 8} : Finset (Fin 9)),
      LexPos3 ⟪F.N t, b⟫ ⟪F.N t, d1⟫ ⟪F.N t, d2⟫ := by
    intro t ht
    fin_cases t <;> simp at ht
    · exact Or.inl hB
    · exact Or.inl hE
    · exact Or.inl hF
    · exact Or.inr ⟨hH, Or.inr ⟨by dsimp [d1]; rw [inner_neg_right, huH, neg_zero], hH_d2⟩⟩
    · exact Or.inl hI
  have hD_base : ∀ t ∈ ({2, 3, 6} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, d1⟫) (-⟪F.N t, d2⟫) := by
    intro t ht
    fin_cases t <;> simp at ht
    · exact Or.inl (neg_pos.mpr hC)
    · exact Or.inl (neg_pos.mpr hD)
    · exact Or.inl (neg_pos.mpr hG)
  have hA_ne : ⟪F.N 0, b⟫ ≠ 0 ∨ ⟪F.N 0, d1⟫ ≠ 0 := by
    right; dsimp [d1]
    rw [inner_neg_right, F.inner_sub, F.zero 0 2 (by decide), sub_zero]
    exact neg_ne_zero.mpr (F.neg 0 3 (by decide)).ne
  by_cases hA_pos : LexPos3 ⟪F.N 0, b⟫ ⟪F.N 0, d1⟫ ⟪F.N 0, d2⟫
  · have hcyc : S0xCycUD s0x_S24 c0432 {0, 1, 4, 5, 7, 8} {2, 3, 6} := by decide
    refine LexCell.isRupert_of_lexCell (k := 4) (by norm_num) F hx inj_c0432 hcyc b d1 d2 ?_ ?_ hR4
    · intro t ht
      have ht' : t = 0 ∨ t ∈ ({1, 4, 5, 7, 8} : Finset (Fin 9)) := by
        simpa [Finset.mem_insert] using ht
      rcases ht' with rfl | ht'
      · exact hA_pos
      · exact hU_base t ht'
    · exact hD_base
  · have hA_neg : LexPos3 (-⟪F.N 0, b⟫) (-⟪F.N 0, d1⟫) (-⟪F.N 0, d2⟫) := by
      rcases lt_trichotomy ⟪F.N 0, b⟫ 0 with h | h | h
      · exact Or.inl (neg_pos.mpr h)
      · have hd1 : ⟪F.N 0, d1⟫ ≠ 0 := hA_ne.resolve_left (not_not.mpr h)
        rcases lt_or_gt_of_ne hd1 with h1 | h1
        · exact Or.inr ⟨by rw [h, neg_zero], Or.inl (neg_pos.mpr h1)⟩
        · exact absurd (Or.inr ⟨h, Or.inl h1⟩) hA_pos
      · exact absurd (Or.inl h) hA_pos
    have hcyc : S0xCycUD s0x_S24 c04321 {1, 4, 5, 7, 8} {0, 2, 3, 6} := by decide
    refine LexCell.isRupert_of_lexCell (k := 5) (by norm_num) F hx inj_c04321 hcyc b d1 d2 ?_ ?_ hR5
    · exact hU_base
    · intro t ht
      have ht' : t = 0 ∨ t ∈ ({2, 3, 6} : Finset (Fin 9)) := by
        simpa [Finset.mem_insert] using ht
      rcases ht' with rfl | ht'
      · exact hA_neg
      · exact hD_base t ht'

/-! ## Route T2' (`β₂ = 1`): `(b*, +e6, -u)`, rim `![0, 2, 3, 4]` -/

/-- **HT153 (`isRupert_T056_bStar_eq1`)**: boundary `β₂ = 1`, using `(b*, x 6 - x 0, -(x 3 - x 2))`
with rim `![0, 2, 3, 4]` (`U = {0, 1, 4, 5, 7, 8}`, `Dn = {2, 3, 6}`). -/
theorem isRupert_T056_bStar_eq1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {al2 ga2 : ℝ} {P : ℝ³}
    (hal2 : 0 < al2) (hga2_neg : ga2 < 0) (hga2_gt : -1 < ga2)
    (hP1 : P = x 0 + al2 • (x 5 - x 0) + (1 : ℝ) • (x 6 - x 0))
    (hP2 : P = x 2 - ga2 • (x 3 - x 2))
    (huF : ⟪F.N 5, x 3 - x 2⟫ < 0) (huG : ⟪F.N 6, x 3 - x 2⟫ = 0)
    (huH : ⟪F.N 7, x 3 - x 2⟫ = 0) (huI : 0 < ⟪F.N 8, x 3 - x 2⟫)
    (hR4 : RobUniLex (fun i : ZMod 4 =>
      (⟪x (c0234 i), x 6 - P⟫, ⟪x (c0234 i), x 6 - x 0⟫, ⟪x (c0234 i), -(x 3 - x 2)⟫))) :
    IsRupert (univ.image x) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  let b : ℝ³ := x 6 - P
  let d1 : ℝ³ := x 6 - x 0
  let d2 : ℝ³ := -(x 3 - x 2)
  obtain ⟨hB, hE, hF, hI, hG, hH⟩ :=
    bStar_common_signs F hal2 hga2_neg hga2_gt hP1 hP2 huF huG huH huI
  have hA : 0 < ⟪F.N 0, b⟫ := by
    dsimp [b]
    rw [bStar_E1 F hP1 0, sub_self, zero_mul, zero_sub, F.zero 0 0 (by decide), sub_zero, ← mul_neg]
    exact mul_pos hal2 (neg_pos.mpr (F.neg 0 5 (by decide)))
  have hC0 : ⟪F.N 2, b⟫ = 0 := by
    dsimp [b]
    rw [bStar_E1 F hP1 2, sub_self, zero_mul, F.zero 2 5 (by decide), F.zero 2 0 (by decide), sub_self, mul_zero, sub_self]
  have hD0 : ⟪F.N 3, b⟫ = 0 := by
    dsimp [b]
    rw [bStar_E1 F hP1 3, sub_self, zero_mul, F.zero 3 5 (by decide), F.zero 3 0 (by decide), sub_self, mul_zero, sub_self]
  have hC1 : 0 < -⟪F.N 2, d1⟫ := by
    dsimp [d1]; rw [F.inner_sub, F.zero 2 0 (by decide), sub_zero]
    exact neg_pos.mpr (F.neg 2 6 (by decide))
  have hD1 : 0 < -⟪F.N 3, d1⟫ := by
    dsimp [d1]; rw [F.inner_sub, F.zero 3 0 (by decide), sub_zero]
    exact neg_pos.mpr (F.neg 3 6 (by decide))
  have hH1 : 0 < ⟪F.N 7, d1⟫ := by
    dsimp [d1]; rw [F.inner_sub, F.zero 7 6 (by decide), zero_sub]
    exact neg_pos.mpr (F.neg 7 0 (by decide))
  let U0 : Finset (Fin 9) := {0, 1, 4, 5, 7, 8}
  let Dn0 : Finset (Fin 9) := {2, 3, 6}
  have hcyc : S0xCycUD s0x_S24 c0234 U0 Dn0 := by decide
  refine LexCell.isRupert_of_lexCell (k := 4) (by norm_num) F hx inj_c0234 hcyc b d1 d2 ?_ ?_ hR4
  · intro t ht
    have ht' : t = 0 ∨ t = 1 ∨ t = 4 ∨ t = 5 ∨ t = 7 ∨ t = 8 := by
      simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ht; exact ht
    rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hA
    · exact Or.inl hB
    · exact Or.inl hE
    · exact Or.inl hF
    · exact Or.inr ⟨hH, Or.inl hH1⟩
    · exact Or.inl hI
  · intro t ht
    have ht' : t = 2 ∨ t = 3 ∨ t = 6 := by
      simp only [Dn0, Finset.mem_insert, Finset.mem_singleton] at ht; exact ht
    rcases ht' with rfl | rfl | rfl
    · exact Or.inr ⟨by rw [hC0, neg_zero], Or.inl hC1⟩
    · exact Or.inr ⟨by rw [hD0, neg_zero], Or.inl hD1⟩
    · exact Or.inl (neg_pos.mpr hG)

/-! ## Combined T056 obtuse dispatcher -/

/-- **HT153 (`isRupert_T056_obtuse`)**: closes the obtuse remainder of `T056` by dispatching
to `T1A` (`56 + u`), `T1B` (`56 - u`), or `T2'` (`β₂ < 1 / = 1 / > 1`). -/
theorem isRupert_T056_obtuse {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {al2 be2 ga2 : ℝ} {P : ℝ³}
    (hal2 : 0 < al2) (hga2_neg : ga2 < 0) (hga2_gt : -1 < ga2)
    (hP1 : P = x 0 + al2 • (x 5 - x 0) + be2 • (x 6 - x 0))
    (hP2 : P = x 2 - ga2 • (x 3 - x 2))
    (huF : ⟪F.N 5, x 3 - x 2⟫ < 0) (huG : ⟪F.N 6, x 3 - x 2⟫ = 0)
    (huH : ⟪F.N 7, x 3 - x 2⟫ = 0) (huI : 0 < ⟪F.N 8, x 3 - x 2⟫)
    (hR_bStar_lt4 : be2 < 1 → RobUniLex (fun i : ZMod 4 =>
      (⟪x (c0432 i), x 6 - P⟫, ⟪x (c0432 i), -(x 3 - x 2)⟫, ⟪x (c0432 i), x 5 - x 0⟫)))
    (hR_bStar_lt5 : be2 < 1 → RobUniLex (fun i : ZMod 5 =>
      (⟪x (c04321 i), x 6 - P⟫, ⟪x (c04321 i), -(x 3 - x 2)⟫, ⟪x (c04321 i), x 5 - x 0⟫)))
    (hR_bStar_eq1 : be2 = 1 → RobUniLex (fun i : ZMod 4 =>
      (⟪x (c0234 i), x 6 - P⟫, ⟪x (c0234 i), x 6 - x 0⟫, ⟪x (c0234 i), -(x 3 - x 2)⟫))) :
    IsRupert (univ.image x) := by
  rcases lt_trichotomy be2 1 with hlt | rfl | hgt
  · exact isRupert_T056_bStar_lt F hal2 hlt hga2_neg hga2_gt hP1 hP2 huF huG huH huI
      (hR_bStar_lt4 hlt) (hR_bStar_lt5 hlt)
  · exact isRupert_T056_bStar_eq1 F hal2 hga2_neg hga2_gt hP1 hP2 huF huG huH huI
      (hR_bStar_eq1 rfl)
  · exact isRupert_T056_bStar_gt F hal2 hgt hga2_neg hga2_gt hP1 hP2 huF huG huH huI

end Minimality.T056Obtuse

#print axioms Minimality.T056Obtuse.isRupert_T056_view56p
#print axioms Minimality.T056Obtuse.isRupert_T056_view56m
#print axioms Minimality.T056Obtuse.isRupert_T056_bStar_gt
#print axioms Minimality.T056Obtuse.isRupert_T056_bStar_lt
#print axioms Minimality.T056Obtuse.isRupert_T056_bStar_eq1
#print axioms Minimality.T056Obtuse.isRupert_T056_obtuse
