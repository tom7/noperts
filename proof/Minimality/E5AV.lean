module

public import Minimality.AlmostVertical
public import Minimality.Type24EPHide
public import Minimality.Type24WDCell
public import Minimality.Sym24Transport

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# E5 (A468 section 1(a)): Almost-Vertical Edge-Plane certificate near the 012/025 vertex

View `w` (the negative of Carbon's `u`, tilted so that facet 025 is strictly up) in the open chamber
`(+ + + + + - - - +)` on facets `0..8`: rim `1-2-5-3-6` (case `N8.(x2-x0) < 0`), vertices `0` and `4` hidden,
rim edge `1 -> 2` (`a = 0`), transition vertex `t* = x 6`.  Depth order along `w`: `z2, z5, z3 < z6 < z1`,
`D = <x2 - x1, w> < 0`.  Mirror `E5'` (046 side): rim `1-6-4-3-2`, hidden `0, 5`, edge `1 -> 6`, `t* = x 2`.
-/

namespace Minimality.E5AV

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Sym

/-- rim `1,2,5,3,6` -/
def c5 : ZMod 5 → Fin 7 := ![1, 2, 5, 3, 6]
/-- facet pattern `(+ + + + + - - - +)` -/
def p5 : Fin 9 → Bool := ![true, true, true, true, true, false, false, false, true]

theorem c5_inj : Function.Injective c5 := by decide
theorem c5_cyc : S0xCycOK s0x_S24 c5 p5 := by decide

theorem ratio_up (a b p q w : ℝ³) (hD : ⟪q - p, w⟫ < 0) (h : ⟪a, w⟫ < ⟪b, w⟫) :
    0 < 1 * (⟪a - p, w⟫ / ⟪q - p, w⟫ - ⟪b - p, w⟫ / ⟪q - p, w⟫) := by
  rw [one_mul, ← sub_div]
  apply div_pos_of_neg_of_neg _ hD
  rw [inner_sub_left, inner_sub_left]; linarith

theorem ratio_dn (a b p q w : ℝ³) (hD : ⟪q - p, w⟫ < 0) (h : ⟪b, w⟫ < ⟪a, w⟫) :
    0 < 1 * (⟪b - p, w⟫ / ⟪q - p, w⟫ - ⟪a - p, w⟫ / ⟪q - p, w⟫) := by
  rw [one_mul, ← sub_div]
  apply div_pos_of_neg_of_neg _ hD
  rw [inner_sub_left, inner_sub_left]; linarith

set_option synthInstance.maxSize 256 in
theorem key_plus : ∀ i j : ZMod 5, i ≠ 0 → (j = i ∨ j = i + 1) → j ≠ 4 →
    (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨
    (i = 4 ∧ j = 0) := by decide

theorem key_t : ∀ i j : ZMod 5, i ≠ 0 → (j = i ∨ j = i + 1) → j = 4 →
    (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) := by decide

/-- **E5 (A468 section 1(a)), almost-vertical Edge-Plane certificate near `u_hat = x2 - x0`.**  Chamber
`(+ + + + + - - - +)` at `w`, rim `c5 = 1,2,5,3,6` (orientation test `hor`), `x 0` and `x 4` hidden in projected
triangles (raw form), rim edge `1 -> 2` with `<x2 - x1, w> < 0`, transition vertex `x 6`.  Per rim edge `i`
(`Dl_i = det3 (e_i) (x2 - x1) w`): edges `2->5`, `5->3`, `3->6` have `Dl < 0`, edge `6->1` has `Dl > 0`;
depths `z2, z5, z3 < z6 < z1`; two rows at `t* = x6` on the edges `3->6`, `6->1` with free `(c, s)`. -/
theorem e5_av {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (w : ℝ³) (c s : ℝ)
    (hN0 : 0 < ⟪F.N 0, w⟫) (hN1 : 0 < ⟪F.N 1, w⟫) (hN2 : 0 < ⟪F.N 2, w⟫) (hN3 : 0 < ⟪F.N 3, w⟫)
    (hN4 : 0 < ⟪F.N 4, w⟫) (hN5 : ⟪F.N 5, w⟫ < 0) (hN6 : ⟪F.N 6, w⟫ < 0) (hN7 : ⟪F.N 7, w⟫ < 0)
    (hN8 : 0 < ⟪F.N 8, w⟫)
    (hor : 0 < Split.det3 (x 2 - x 1) (x 5 - x 1) w)
    (h0 : ∃ p ∈ univ.image x, ∃ q ∈ univ.image x, ∃ r ∈ univ.image x,
      0 < Split.det3 (q - p) (r - p) w ∧ 0 < Split.det3 (q - p) (x 0 - p) w ∧
      0 < Split.det3 (r - q) (x 0 - q) w ∧ 0 < Split.det3 (p - r) (x 0 - r) w)
    (h4 : ∃ p ∈ univ.image x, ∃ q ∈ univ.image x, ∃ r ∈ univ.image x,
      0 < Split.det3 (q - p) (r - p) w ∧ 0 < Split.det3 (q - p) (x 4 - p) w ∧
      0 < Split.det3 (r - q) (x 4 - q) w ∧ 0 < Split.det3 (p - r) (x 4 - r) w)
    (hD : ⟪x 2 - x 1, w⟫ < 0)
    (hDl1 : Split.det3 (x 5 - x 2) (x 2 - x 1) w < 0)
    (hDl2 : Split.det3 (x 3 - x 5) (x 2 - x 1) w < 0)
    (hDl3 : Split.det3 (x 6 - x 3) (x 2 - x 1) w < 0)
    (hDl4 : 0 < Split.det3 (x 1 - x 6) (x 2 - x 1) w)
    (hz2 : ⟪x 2, w⟫ < ⟪x 6, w⟫) (hz5 : ⟪x 5, w⟫ < ⟪x 6, w⟫) (hz3 : ⟪x 3, w⟫ < ⟪x 6, w⟫)
    (hz1 : ⟪x 6, w⟫ < ⟪x 1, w⟫)
    (hrow3 : 0 < c * Split.det3 (x 6 - x 3) (x 2 - x 1) w +
      s * Split.edgePlaneSpin (fun i => x (c5 i)) w 0 3 4)
    (hrow4 : 0 < c * Split.det3 (x 1 - x 6) (x 2 - x 1) w +
      s * Split.edgePlaneSpin (fun i => x (c5 i)) w 0 4 4) :
    Gen.EdgePlaneAny x := by
  have hfac : ∀ t, (p5 t = true → 0 < ⟪F.N t, w⟫) ∧ (p5 t = false → ⟪F.N t, w⟫ < 0) := by
    intro t
    fin_cases t <;> simp [p5] <;> assumption
  obtain ⟨hinj, hrim⟩ := T24.EH.strictRimN_of_facets F (by norm_num : 3 ≤ 5) c5 c5_inj
    p5 c5_cyc w hfac c5 (Or.inl rfl) hor
  have hH : Split.HiddenInTriangles x w c5 := by
    intro m hm
    fin_cases m
    · exact h0
    · exact absurd (by decide : (1 : Fin 7) = c5 0) (hm 0)
    · exact absurd (by decide : (2 : Fin 7) = c5 1) (hm 1)
    · exact absurd (by decide : (3 : Fin 7) = c5 3) (hm 3)
    · exact h4
    · exact absurd (by decide : (5 : Fin 7) = c5 2) (hm 2)
    · exact absurd (by decide : (6 : Fin 7) = c5 4) (hm 4)
  refine Gen.edgePlaneAny_of_almostVertical (k := 5) (by norm_num) x w c5 hinj hrim hH 0 4
    (ne_of_lt hD) 1 c s ?_ ?_ ?_ ?_
  · intro i hi
    have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i; decide
    rcases this with rfl | rfl | rfl | rfl
    · exact ne_of_lt hDl1
    · exact ne_of_lt hDl2
    · exact ne_of_lt hDl3
    · exact ne_of_gt hDl4
  · intro i j hi hj hjt hpos
    rcases key_plus i j hi hj hjt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact absurd hpos (not_lt.mpr hDl1.le)
    · exact absurd hpos (not_lt.mpr hDl1.le)
    · exact absurd hpos (not_lt.mpr hDl2.le)
    · exact absurd hpos (not_lt.mpr hDl2.le)
    · exact absurd hpos (not_lt.mpr hDl3.le)
    · exact ratio_up (x 6) (x 1) (x 1) (x 2) w hD hz1
  · intro i j hi hj hjt hneg
    rcases key_plus i j hi hj hjt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact ratio_dn (x 6) (x 2) (x 1) (x 2) w hD hz2
    · exact ratio_dn (x 6) (x 5) (x 1) (x 2) w hD hz5
    · exact ratio_dn (x 6) (x 5) (x 1) (x 2) w hD hz5
    · exact ratio_dn (x 6) (x 3) (x 1) (x 2) w hD hz3
    · exact ratio_dn (x 6) (x 3) (x 1) (x 2) w hD hz3
    · exact absurd hneg (not_lt.mpr hDl4.le)
  · intro i j hi hj hjt
    rcases key_t i j hi hj hjt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hrow3
    · exact hrow4

/-- **E5' (the `pi24` mirror, 046 side)**: chamber `(N1 N0 N4 N3 N2 > 0; N5 N8 N7 < 0; N6 > 0)`, rim `1-6-4-3-2`
(`c5` transported by `pi24`), hidden `0` and `5`, rim edge `1 -> 6`, transition vertex `x 2`. -/
theorem e5_av_mirror {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (w : ℝ³) (c s : ℝ)
    (hN1 : 0 < ⟪F.N 1, w⟫) (hN0 : 0 < ⟪F.N 0, w⟫) (hN4 : 0 < ⟪F.N 4, w⟫) (hN3 : 0 < ⟪F.N 3, w⟫)
    (hN2 : 0 < ⟪F.N 2, w⟫) (hN5 : ⟪F.N 5, w⟫ < 0) (hN8 : ⟪F.N 8, w⟫ < 0) (hN7 : ⟪F.N 7, w⟫ < 0)
    (hN6 : 0 < ⟪F.N 6, w⟫)
    (hor : 0 < Split.det3 (x 6 - x 1) (x 4 - x 1) w)
    (h0 : ∃ p ∈ univ.image x, ∃ q ∈ univ.image x, ∃ r ∈ univ.image x,
      0 < Split.det3 (q - p) (r - p) w ∧ 0 < Split.det3 (q - p) (x 0 - p) w ∧
      0 < Split.det3 (r - q) (x 0 - q) w ∧ 0 < Split.det3 (p - r) (x 0 - r) w)
    (h5 : ∃ p ∈ univ.image x, ∃ q ∈ univ.image x, ∃ r ∈ univ.image x,
      0 < Split.det3 (q - p) (r - p) w ∧ 0 < Split.det3 (q - p) (x 5 - p) w ∧
      0 < Split.det3 (r - q) (x 5 - q) w ∧ 0 < Split.det3 (p - r) (x 5 - r) w)
    (hD : ⟪x 6 - x 1, w⟫ < 0)
    (hDl1 : Split.det3 (x 4 - x 6) (x 6 - x 1) w < 0)
    (hDl2 : Split.det3 (x 3 - x 4) (x 6 - x 1) w < 0)
    (hDl3 : Split.det3 (x 2 - x 3) (x 6 - x 1) w < 0)
    (hDl4 : 0 < Split.det3 (x 1 - x 2) (x 6 - x 1) w)
    (hz6 : ⟪x 6, w⟫ < ⟪x 2, w⟫) (hz4 : ⟪x 4, w⟫ < ⟪x 2, w⟫) (hz3 : ⟪x 3, w⟫ < ⟪x 2, w⟫)
    (hz1 : ⟪x 2, w⟫ < ⟪x 1, w⟫)
    (hrow3 : 0 < c * Split.det3 (x 2 - x 3) (x 6 - x 1) w +
      s * Split.edgePlaneSpin (fun i => x (pi24 (c5 i))) w 0 3 4)
    (hrow4 : 0 < c * Split.det3 (x 1 - x 2) (x 6 - x 1) w +
      s * Split.edgePlaneSpin (fun i => x (pi24 (c5 i))) w 0 4 4) :
    Gen.EdgePlaneAny x := by
  have mem : ∀ z ∈ (univ.image x : Finset ℝ³), z ∈ (univ.image (x ∘ pi24) : Finset ℝ³) := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.1 hz
    exact mem_image.2 ⟨pi24.symm i, mem_univ _, by simp⟩
  obtain ⟨p, hp, q, hq, r, hr, g1, g2, g3, g4⟩ := h0
  obtain ⟨p', hp', q', hq', r', hr', g1', g2', g3', g4'⟩ := h5
  refine T24.EH.edgePlaneAny_of_comp pi24 (y := x)
    (e5_av (sym24 F) w c s hN1 hN0 hN4 hN3 hN2 hN5 hN8 hN7 hN6 hor
      ⟨p, mem p hp, q, mem q hq, r, mem r hr, g1, g2, g3, g4⟩
      ⟨p', mem p' hp', q', mem q' hq', r', mem r' hr', g1', g2', g3', g4'⟩
      hD hDl1 hDl2 hDl3 hDl4 hz6 hz4 hz3 hz1 hrow3 hrow4)

end Minimality.E5AV
