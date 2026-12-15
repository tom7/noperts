module

public import Minimality.AlmostVertical
public import Minimality.Type24EPHide
public import Minimality.Type24WDCell
public import Minimality.Sym24Transport

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# E10 (A472): Almost-Vertical Edge-Plane certificate on the facet circle 025

View `w` (the negative of Carbon's `u(delta)`, tilted so that facet 025 is strictly up): chamber `H`
(facets `0..4` up, `5..8` down), hexagonal rim `1-2-5-3-4-6` (= `cH`), vertex `0` hidden, rim edge `1 -> 2`
(`a = 0`), transition vertex `t* = x 4`.  Depth order along `w`: `z2, z5, z3 < z4 < z6, z1`; `D = <x2 - x1, w> < 0`.
-/

namespace Minimality.E10AV

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Sym

/-- depth ratio, `Dl > 0` side: `z_a < z_b` and `D < 0` give `0 < zeta_a - zeta_b`. -/
theorem ratio_up (a b p q w : ℝ³) (hD : ⟪q - p, w⟫ < 0) (h : ⟪a, w⟫ < ⟪b, w⟫) :
    0 < 1 * (⟪a - p, w⟫ / ⟪q - p, w⟫ - ⟪b - p, w⟫ / ⟪q - p, w⟫) := by
  rw [one_mul, ← sub_div]
  apply div_pos_of_neg_of_neg _ hD
  rw [inner_sub_left, inner_sub_left]; linarith

/-- depth ratio, `Dl < 0` side: `z_b < z_a` and `D < 0` give `0 < zeta_b - zeta_a`. -/
theorem ratio_dn (a b p q w : ℝ³) (hD : ⟪q - p, w⟫ < 0) (h : ⟪b, w⟫ < ⟪a, w⟫) :
    0 < 1 * (⟪b - p, w⟫ / ⟪q - p, w⟫ - ⟪a - p, w⟫ / ⟪q - p, w⟫) := by
  rw [one_mul, ← sub_div]
  apply div_pos_of_neg_of_neg _ hD
  rw [inner_sub_left, inner_sub_left]; linarith

theorem key_plus : ∀ i j : ZMod 6, i ≠ 0 → (j = i ∨ j = i + 1) → j ≠ 4 →
    (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨
    (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 5) ∨ (i = 5 ∧ j = 0) := by decide

theorem key_t : ∀ i j : ZMod 6, i ≠ 0 → (j = i ∨ j = i + 1) → j = 4 →
    (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) := by decide

/-- **E10 (A472), almost-vertical Edge-Plane certificate on circle 025.**  Chamber `H` (patterns `0..4` up,
`5..8` down) at `w`, rim `cH = 1,2,5,3,4,6` (orientation test `hor`), `x 0` hidden in a projected triangle
(raw form), rim edge `1 -> 2` with `<x2 - x1, w> < 0`, transition vertex `x 4`.  Per rim edge `i`
(`Dl_i = det3 (e_i) (x2 - x1) w`): edges `2->5`, `5->3`, `3->4` have `Dl < 0`, edges `4->6`, `6->1` have `Dl > 0`;
depths `z2, z5, z3 < z4 < z6, z1`; two rows at `t* = x4` on the edges `3->4`, `4->6` with free `(c, s)`. -/
theorem e10_av {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (w : ℝ³) (c s : ℝ)
    (hN0 : 0 < ⟪F.N 0, w⟫) (hN1 : 0 < ⟪F.N 1, w⟫) (hN2 : 0 < ⟪F.N 2, w⟫) (hN3 : 0 < ⟪F.N 3, w⟫)
    (hN4 : 0 < ⟪F.N 4, w⟫) (hN5 : ⟪F.N 5, w⟫ < 0) (hN6 : ⟪F.N 6, w⟫ < 0) (hN7 : ⟪F.N 7, w⟫ < 0)
    (hN8 : ⟪F.N 8, w⟫ < 0)
    (hor : 0 < Split.det3 (x 2 - x 1) (x 5 - x 1) w)
    (h0 : ∃ p ∈ univ.image x, ∃ q ∈ univ.image x, ∃ r ∈ univ.image x,
      0 < Split.det3 (q - p) (r - p) w ∧ 0 < Split.det3 (q - p) (x 0 - p) w ∧
      0 < Split.det3 (r - q) (x 0 - q) w ∧ 0 < Split.det3 (p - r) (x 0 - r) w)
    (hD : ⟪x 2 - x 1, w⟫ < 0)
    (hDl1 : Split.det3 (x 5 - x 2) (x 2 - x 1) w < 0)
    (hDl2 : Split.det3 (x 3 - x 5) (x 2 - x 1) w < 0)
    (hDl3 : Split.det3 (x 4 - x 3) (x 2 - x 1) w < 0)
    (hDl4 : 0 < Split.det3 (x 6 - x 4) (x 2 - x 1) w)
    (hDl5 : 0 < Split.det3 (x 1 - x 6) (x 2 - x 1) w)
    (hz2 : ⟪x 2, w⟫ < ⟪x 4, w⟫) (hz5 : ⟪x 5, w⟫ < ⟪x 4, w⟫) (hz3 : ⟪x 3, w⟫ < ⟪x 4, w⟫)
    (hz6 : ⟪x 4, w⟫ < ⟪x 6, w⟫) (hz1 : ⟪x 4, w⟫ < ⟪x 1, w⟫)
    (hrow3 : 0 < c * Split.det3 (x 4 - x 3) (x 2 - x 1) w +
      s * Split.edgePlaneSpin (fun i => x (T24.EH.cH i)) w 0 3 4)
    (hrow4 : 0 < c * Split.det3 (x 6 - x 4) (x 2 - x 1) w +
      s * Split.edgePlaneSpin (fun i => x (T24.EH.cH i)) w 0 4 4) :
    Gen.EdgePlaneAny x := by
  have hfac : ∀ t, (T24.EH.patH t = true → 0 < ⟪F.N t, w⟫) ∧ (T24.EH.patH t = false → ⟪F.N t, w⟫ < 0) := by
    intro t
    fin_cases t <;> simp [T24.EH.patH] <;> assumption
  obtain ⟨hinj, hrim⟩ := T24.EH.strictRimN_of_facets F (by norm_num : 3 ≤ 6) T24.EH.cH T24.EH.cH_inj
    T24.EH.patH T24.EH.cH_cyc w hfac T24.EH.cH (Or.inl rfl) hor
  have hH : Split.HiddenInTriangles x w T24.EH.cH := by
    intro m hm
    have : m = 0 := by
      fin_cases m
      · rfl
      · exact absurd (by decide : (1 : Fin 7) = T24.EH.cH 0) (hm 0)
      · exact absurd (by decide : (2 : Fin 7) = T24.EH.cH 1) (hm 1)
      · exact absurd (by decide : (3 : Fin 7) = T24.EH.cH 3) (hm 3)
      · exact absurd (by decide : (4 : Fin 7) = T24.EH.cH 4) (hm 4)
      · exact absurd (by decide : (5 : Fin 7) = T24.EH.cH 2) (hm 2)
      · exact absurd (by decide : (6 : Fin 7) = T24.EH.cH 5) (hm 5)
    subst this
    exact h0
  refine Gen.edgePlaneAny_of_almostVertical (k := 6) (by norm_num) x w T24.EH.cH hinj hrim hH 0 4
    (ne_of_lt hD) 1 c s ?_ ?_ ?_ ?_
  · intro i hi
    have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact ne_of_lt hDl1
    · exact ne_of_lt hDl2
    · exact ne_of_lt hDl3
    · exact ne_of_gt hDl4
    · exact ne_of_gt hDl5
  · intro i j hi hj hjt hpos
    rcases key_plus i j hi hj hjt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hpos (not_lt.mpr hDl1.le)
    · exact absurd hpos (not_lt.mpr hDl1.le)
    · exact absurd hpos (not_lt.mpr hDl2.le)
    · exact absurd hpos (not_lt.mpr hDl2.le)
    · exact absurd hpos (not_lt.mpr hDl3.le)
    · exact ratio_up (x 4) (x 6) (x 1) (x 2) w hD hz6
    · exact ratio_up (x 4) (x 6) (x 1) (x 2) w hD hz6
    · exact ratio_up (x 4) (x 1) (x 1) (x 2) w hD hz1
  · intro i j hi hj hjt hneg
    rcases key_plus i j hi hj hjt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ratio_dn (x 4) (x 2) (x 1) (x 2) w hD hz2
    · exact ratio_dn (x 4) (x 5) (x 1) (x 2) w hD hz5
    · exact ratio_dn (x 4) (x 5) (x 1) (x 2) w hD hz5
    · exact ratio_dn (x 4) (x 3) (x 1) (x 2) w hD hz3
    · exact ratio_dn (x 4) (x 3) (x 1) (x 2) w hD hz3
    · exact absurd hneg (not_lt.mpr hDl4.le)
    · exact absurd hneg (not_lt.mpr hDl5.le)
    · exact absurd hneg (not_lt.mpr hDl5.le)
  · intro i j hi hj hjt
    rcases key_t i j hi hj hjt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hrow3
    · exact hrow4

end Minimality.E10AV
