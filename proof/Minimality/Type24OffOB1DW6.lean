module

public import Minimality.Type24OffOB1DW5
public import Minimality.Type24ViewGen

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the corner `DwRA45` of the double wall (job OSPEC32)

nopert229 notes/OPENSPECIAL-STRATEGY.md section 2t (numerics: tools/genleaves/runs/ospec32).  `dw6_tie` (OSPEC26)
leaves `DwRA45`: double wall, `τ = 0`, `x 4` directly above `x 6`, `x 5` directly above `x 2`, right top angles at
`4` and `5`.  Picture (bottom `z = 0`: `x 1`, `x 2`, `x 6`; top `z = h`: `x 0 x 4 x 3 x 5`): the walls `046 346 025 235`
are vertical, the top quad projects to the cyclic quad `0' 6 3' 2` with diameter `0' 3'`.

- **View A `(vA, N4, x 0 - x 6)`**, `vA = |x 0 - x 4|² (x 4 - x 6) - |x 4 - x 6|² (x 0 - x 4)`: the direction in the
  wall `046` perpendicular to the edge `0 6` (genleaves cell `F4 ∩ T06`), rim `0 5 2 6`.  Eight facet signs are one
  facet evaluation each, from `x 5 - x 2 = x 4 - x 6`, `c4 > 1` (`dw7_c4`) and the cone `x 3 = x 0 + s e4 + t e5`
  with the right angle at `4` (`t ⟪e4, e5⟫ = (1 - s) |e4|²`); the rim needs `⟪e4, e5⟫ > 0` and `⟪x 5 - x 4, x 0 - x 4⟫ > 0`
  (`1 < s + t`).  The one real letter is the facet `236`: `DwC7` (`|e4|² f7(x 4) > |x 4 - x 6|² (f7(x 0) - f7(x 4))`,
  a lower bound on the height).  The right angle at `5` is not used.  Mirror `dw7_viewA_sym` (`DwC7s`).
- Left (`dw7_ra45`): `DwRA45F` = `DwRA45` with both `236` letters failing (the flat part).

Residue: `Q45ResWQW` / **`OpenSpecialQW`** (`openSpecialQW_iff_QV`), with OSPEC25: `Q45ResWR2W` / **`OpenSpecialR2W`**
(`openSpecialR2W_iff_R2V`); chains `..._QW`, `..._R2W`.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section DwRA

open Minimality.LexCell Minimality.T24.ViewGen

/-- The level-1 vector of view A: in the wall `046`, perpendicular to `x 0 - x 6`. -/
noncomputable def dwVA (x : Fin 7 → ℝ³) : ℝ³ :=
  ⟪x 0 - x 4, x 0 - x 4⟫ • (x 4 - x 6) - ⟪x 4 - x 6, x 4 - x 6⟫ • (x 0 - x 4)

/-- The `236` letter of view A (lower bound on the height `|x 4 - x 6|`). -/
def DwC7 (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪x 0 - x 4, x 0 - x 4⟫ * F.f 7 (x 4) - ⟪x 4 - x 6, x 4 - x 6⟫ * (F.f 7 (x 0) - F.f 7 (x 4))

/-- The `236` letter of the mirror view. -/
def DwC7s (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪x 0 - x 5, x 0 - x 5⟫ * F.f 7 (x 5) - ⟪x 5 - x 2, x 5 - x 2⟫ * (F.f 7 (x 0) - F.f 7 (x 5))

private theorem dw7_nA (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, dwVA x⟫ = ⟪x 0 - x 4, x 0 - x 4⟫ * (F.f t (x 4) - F.f t (x 6)) -
      ⟪x 4 - x 6, x 4 - x 6⟫ * (F.f t (x 0) - F.f t (x 4)) := by
  rw [dwVA, inner_sub_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub t 4 6, F.inner_sub t 0 4]

private theorem dw7_rA (y : ℝ³) :
    ⟪y, dwVA x⟫ = ⟪x 0 - x 4, x 0 - x 4⟫ * ⟪y, x 4 - x 6⟫ - ⟪x 4 - x 6, x 4 - x 6⟫ * ⟪y, x 0 - x 4⟫ := by
  rw [dwVA, inner_sub_right, real_inner_smul_right, real_inner_smul_right]

/-- **`x 4` above `x 6` puts `x 4` beyond `x 6` in the bottom frame: `c4 > 1`** (`b4 (G22 - G26) = (c4 - 1)
(G66 - G26)` from the two perpendicularities and `τ = 0`; the acute angles at `2` and `6`). -/
theorem dw7_c4 (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (h46 : DwV46 x)
    (hτ : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (ha6 : 0 < ⟪x 1 - x 6, x 2 - x 6⟫) (ha2 : 0 < ⟪x 1 - x 2, x 6 - x 2⟫) :
    1 < oblX6 x 4 := by
  have T := M4.type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hD : x 6 - x 4 = (x 6 - x 1) - (x 0 - x 1) - (x 4 - x 0) := by abel
  have e2 := h46.1
  have e6 := h46.2
  rw [hD, dw3_e F hw4, inner_sub_left, inner_sub_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left] at e2 e6
  have t2 : ⟪x 0 - x 1, x 2 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, inner_sub_right] at hτ; linarith
  have g66 : ⟪x 1 - x 6, x 2 - x 6⟫ = ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ := by
    rw [show x 1 - x 6 = -(x 6 - x 1) by abel, show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, inner_neg_left,
      inner_sub_right, real_inner_comm (x 2 - x 1) (x 6 - x 1)]; ring
  have g22 : ⟪x 1 - x 2, x 6 - x 2⟫ = ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ := by
    rw [show x 1 - x 2 = -(x 2 - x 1) by abel, show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel, inner_neg_left,
      inner_sub_right]; ring
  have c1 : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have key : (oblX6 x 4 - 1) * ⟪x 1 - x 6, x 2 - x 6⟫ = oblX2 x 4 * ⟪x 1 - x 2, x 6 - x 2⟫ := by
    rw [g66, g22]
    linear_combination e2 - e6 + (oblX6 x 4 - 1) * c1 + t2
  by_contra hc; push Not at hc
  nlinarith only [key, mul_pos hb4 ha2, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - oblX6 x 4) ha6.le]

set_option maxHeartbeats 1000000 in
/-- **View A `(vA, N4, x 0 - x 6)` is a lex cell** on `x 4` above `x 6`, `x 5` above `x 2`, with the right top
angle at `4`, when the facet `236` is up (`DwC7`): rim `0 5 2 6`, up `0345 046 235 236 346`. -/
private theorem dw7_viewA (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hs1 : s < 1) (ht1 : t < 1) (hst : 1 < s + t)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h46 : DwV46 x) (h52 : DwV52 x)
    (hτ : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (ha6 : 0 < ⟪x 1 - x 6, x 2 - x 6⟫) (ha2 : 0 < ⟪x 1 - x 2, x 6 - x 2⟫)
    (hR4 : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hC : DwC7 F) : Gen.LexAny F := by
  have hE := dw6_rect F hw4 hw5 h46 h52
  have o4 := dw6_level F hw4 h46
  have o5 := dw6_level F hw5 h46
  have hc4 := dw7_c4 F hw4 h46 hτ ha6 ha2
  have hE0 : 0 < ⟪x 0 - x 4, x 0 - x 4⟫ := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_neg]
    exact real_inner_self_pos.2 (dw3_e4_ne F)
  have hne : x 4 - x 6 ≠ 0 := by
    intro h
    have e := F.inner_sub 3 4 6
    rw [h, inner_zero_right, F.zero 3 4 (by decide)] at e
    linarith [F.neg 3 6 (by decide)]
  have hH0 : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 hne
  have hEe : ⟪x 0 - x 4, x 0 - x 4⟫ = ⟪x 4 - x 0, x 4 - x 0⟫ := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_neg]
  -- the cone with the right angle at `4`: `t P = (1 - s) E`, `P = ⟪x 4 - x 0, x 5 - x 0⟫`
  have hP : t * ⟪x 4 - x 0, x 5 - x 0⟫ = (1 - s) * ⟪x 0 - x 4, x 0 - x 4⟫ := by
    have h := hR4
    rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, hd, show x 0 - x 4 = -(x 4 - x 0) by abel] at h
    rw [hEe]
    rw [inner_neg_left, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right] at h
    linarith
  have hP0 : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := by
    by_contra hc; push Not at hc
    nlinarith only [hP, mul_pos (sub_pos.2 hs1) hE0, mul_nonneg ht.le (neg_nonneg.2 hc)]
  have hQ0 : ⟪x 4 - x 0, x 5 - x 0⟫ < ⟪x 0 - x 4, x 0 - x 4⟫ := by
    by_contra hc; push Not at hc
    nlinarith only [hP, mul_pos (by linarith : (0:ℝ) < s + t - 1) hE0, mul_le_mul_of_nonneg_left hc ht.le]
  -- facet signs at level 1
  have n0 : ⟪F.N 0, dwVA x⟫ < 0 := by
    rw [dw7_nA, F.zero 0 0 (by decide), dw6_f0 F 4]
    have f6 := F.neg 0 6 (by decide)
    have f4 := F.neg 0 4 (by decide)
    rw [dw6_f0 F 4] at f4
    nlinarith only [mul_nonneg hE0.le (mul_nonneg (sub_pos.2 hc4).le (neg_pos.2 f6).le), mul_pos hH0 (neg_pos.2 f4)]
  have n1 : ⟪F.N 1, dwVA x⟫ < 0 := by
    rw [dw7_nA, F.zero 1 0 (by decide), F.zero 1 6 (by decide)]
    nlinarith only [mul_pos (add_pos hE0 hH0) (neg_pos.2 (F.neg 1 4 (by decide)))]
  have n2 : ⟪F.N 2, dwVA x⟫ < 0 := by
    have z : F.f 2 (x 4) - F.f 2 (x 6) = 0 := by
      rw [← F.inner_sub 2 4 6, ← hE, F.inner_sub 2 5 2, F.zero 2 5 (by decide), F.zero 2 2 (by decide)]; ring
    rw [dw7_nA, z, F.zero 2 0 (by decide)]
    nlinarith only [mul_pos hH0 (neg_pos.2 (F.neg 2 4 (by decide)))]
  have n3 : 0 < ⟪F.N 3, dwVA x⟫ := by
    rw [dw7_nA, F.zero 3 0 (by decide), F.zero 3 4 (by decide)]
    nlinarith only [mul_pos hE0 (neg_pos.2 (F.neg 3 6 (by decide)))]
  have n4 : ⟪F.N 4, dwVA x⟫ = 0 := by
    rw [dw7_nA, F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide)]; ring
  have n5 : ⟪F.N 5, dwVA x⟫ < 0 := by
    rw [dw7_nA, F.zero 5 6 (by decide), bs_f5_obl F 4, hw4]
    have := F.neg 5 0 (by decide)
    nlinarith only [mul_pos hE0 (neg_pos.2 this)]
  have n6 : 0 < ⟪F.N 6, dwVA x⟫ := by
    have z : F.f 6 (x 4) - F.f 6 (x 6) = 0 := by
      rw [← F.inner_sub 6 4 6, ← hE, F.inner_sub 6 5 2, F.zero 6 5 (by decide), F.zero 6 2 (by decide)]; ring
    have a := dw_aff F hd 6
    rw [F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at a
    have f0 := F.neg 6 0 (by decide)
    have k : 0 < F.f 6 (x 4) - F.f 6 (x 0) := by
      by_contra hc; push Not at hc
      nlinarith only [a, mul_pos (sub_pos.2 ht1) (neg_pos.2 f0), mul_nonneg hs.le (neg_nonneg.2 hc)]
    rw [dw7_nA, z]; nlinarith only [mul_pos hH0 k]
  have n7 : 0 < ⟪F.N 7, dwVA x⟫ := by
    rw [dw7_nA, F.zero 7 6 (by decide)]; unfold DwC7 at hC; linarith
  have n8 : 0 < ⟪F.N 8, dwVA x⟫ := by
    rw [dw7_nA, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]
    nlinarith only [mul_pos hH0 (neg_pos.2 (F.neg 8 0 (by decide)))]
  -- rim comparisons at level 1
  have h26 : x 2 - x 6 = x 5 - x 4 := by
    calc x 2 - x 6 = x 5 - x 4 - ((x 5 - x 2) - (x 4 - x 6)) := by abel
      _ = x 5 - x 4 := by rw [hE, sub_self, sub_zero]
  have r26 : ⟪x 2, dwVA x⟫ < ⟪x 6, dwVA x⟫ := by
    have h := dw7_rA (x := x) (x 5 - x 4)
    have l1 : ⟪x 5 - x 4, x 4 - x 6⟫ = 0 := by
      rw [show x 5 - x 4 = (x 5 - x 0) - (x 4 - x 0) by abel, inner_sub_left, o5, o4]; ring
    have l2 : ⟪x 5 - x 4, x 0 - x 4⟫ = ⟪x 0 - x 4, x 0 - x 4⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ := by
      rw [hEe, show x 5 - x 4 = (x 5 - x 0) - (x 4 - x 0) by abel, show x 0 - x 4 = -(x 4 - x 0) by abel,
        inner_neg_right, inner_sub_left, real_inner_comm (x 4 - x 0) (x 5 - x 0)]; ring
    rw [l1, l2, ← h26, inner_sub_left] at h
    nlinarith only [h, mul_pos hH0 (sub_pos.2 hQ0)]
  have r05 : ⟪x 0, dwVA x⟫ < ⟪x 5, dwVA x⟫ := by
    have h := dw7_rA (x := x) (x 0 - x 5)
    have l1 : ⟪x 0 - x 5, x 4 - x 6⟫ = 0 := by
      rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_left, o5]; ring
    have l2 : ⟪x 0 - x 5, x 0 - x 4⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ := by
      rw [show x 0 - x 5 = -(x 5 - x 0) by abel, show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_neg,
        real_inner_comm]
    rw [l1, l2, inner_sub_left] at h
    nlinarith only [h, mul_pos hH0 hP0]
  have r06 : ⟪x 0, dwVA x⟫ = ⟪x 6, dwVA x⟫ := by
    have h := dw7_rA (x := x) (x 0 - x 6)
    have l1 : ⟪x 0 - x 6, x 4 - x 6⟫ = ⟪x 4 - x 6, x 4 - x 6⟫ := by
      rw [show x 0 - x 6 = -(x 4 - x 0) + (x 4 - x 6) by abel, inner_add_left, inner_neg_left, o4]; ring
    have l2 : ⟪x 0 - x 6, x 0 - x 4⟫ = ⟪x 0 - x 4, x 0 - x 4⟫ := by
      have z : ⟪x 4 - x 6, x 0 - x 4⟫ = 0 := by
        rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_right, real_inner_comm, o4, neg_zero]
      rw [show x 0 - x 6 = (x 0 - x 4) + (x 4 - x 6) by abel, inner_add_left, z, add_zero]
    rw [l1, l2, inner_sub_left] at h
    linarith
  exact lexAny_of_view F ![.free, .nrm 4 true, .pair 0 6] ![dwVA x, 0, 0] rimBA
    {3, 4, 6, 7, 8} {0, 1, 2, 5}
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (3, 0, .pos), (4, 0, .zero), (5, 0, .neg), (6, 0, .pos),
      (7, 0, .pos), (8, 0, .pos)]
    ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8⟩
    [[(2, 6, 0, .neg)], [(0, 5, 0, .neg)], [(0, 6, 0, .zero)]] ⟨r26, r05, r06⟩
    [] trivial [] trivial (by decide)

/-- **Mirror of view A: `(vA', N2, x 0 - x 2)`**, `vA' = |x 0 - x 5|² (x 5 - x 2) - |x 5 - x 2|² (x 0 - x 5)`
(`dw7_viewA` for `π24 x`), right top angle at `5`, letter `DwC7s`. -/
private theorem dw7_viewA_sym (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hs1 : s < 1) (ht1 : t < 1) (hst : 1 < s + t)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h46 : DwV46 x) (h52 : DwV52 x)
    (hτ : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (ha6 : 0 < ⟪x 1 - x 6, x 2 - x 6⟫) (ha2 : 0 < ⟪x 1 - x 2, x 6 - x 2⟫)
    (hR5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0) (hC : DwC7s F) : Gen.LexAny F := by
  have o4 : oblX0 (x ∘ Sym.pi24) 4 = oblX0 x 5 := by rw [Sym.oblX0_comp_pi24]; simp
  have o5 : oblX0 (x ∘ Sym.pi24) 5 = oblX0 x 4 := by rw [Sym.oblX0_comp_pi24]; simp
  have hC' : DwC7 (Sym.sym24 F) := by
    unfold DwC7
    simp only [Sym.sym24_f_apply]
    simp only [Function.comp_apply, Sym.sig24_7, Sym.pi24_0, Sym.pi24_4, Sym.pi24_6]
    exact hC
  refine Sym.lexAny_sym F (dw7_viewA (Sym.sym24 F) (by rw [o4, hw5]) (by rw [o5, hw4]) (s := t) (t := s) ht hs ht1
    hs1 (by linarith) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hC')
  · simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
    rw [hd]; abel
  · simp only [DwV46, Function.comp_apply, Sym.pi24_1, Sym.pi24_2, Sym.pi24_4, Sym.pi24_6]
    exact ⟨h52.2, h52.1⟩
  · simp only [DwV52, Function.comp_apply, Sym.pi24_1, Sym.pi24_2, Sym.pi24_5, Sym.pi24_6]
    exact ⟨h46.2, h46.1⟩
  · simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_1, Sym.pi24_2, Sym.pi24_6]
    rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_right, hτ, neg_zero]
  · simpa only [Function.comp_apply, Sym.pi24_1, Sym.pi24_2, Sym.pi24_6] using ha2
  · simpa only [Function.comp_apply, Sym.pi24_1, Sym.pi24_2, Sym.pi24_6] using ha6
  · simpa only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5] using hR5

/-! ### The split of `DwRA45` and the residue -/

/-- The flat part of `DwRA45`: both `236` letters fail (neither view A nor its mirror has `236` up). -/
def DwRA45F (F : S0xFac 9 s0x_S24 x) : Prop := DwRA45 x ∧ ¬ DwC7 F ∧ ¬ DwC7s F

/-- **`DwRA45` splits**: view A, its mirror, or the flat part `DwRA45F`. -/
private theorem dw7_ra45 (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : 1 < s + t) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hS : DwSpec x)
    (hτ : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (hR : DwRA45 x) : Gen.LexAny F ∨ DwRA45F F := by
  have ht1 := dw_t_lt_one F hs hd hw4 hw5 b2
  have hs1 := dw_s_lt_one F ht hd hw4 hw5 b1
  obtain ⟨a6, a2⟩ := dw4_angles F hw4 hw5 hS
  obtain ⟨h46, h52, hR5, hR4⟩ := hR
  by_cases hC : DwC7 F
  · exact Or.inl (dw7_viewA F hw4 hw5 hs ht hs1 ht1 hst hd h46 h52 hτ a6 a2 hR4 hC)
  by_cases hC' : DwC7s F
  · exact Or.inl (dw7_viewA_sym F hw4 hw5 hs ht hs1 ht1 hst hd h46 h52 hτ a6 a2 hR5 hC')
  exact Or.inr ⟨⟨h46, h52, hR5, hR4⟩, hC, hC'⟩

/-- `Q45ResWQV` with its double-wall piece inside the flat part `DwRA45F`. -/
def Q45ResWQW (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWQV F ∧ (oblX0 x 4 = 1 → oblX0 x 5 = 1 → DwRA45F F)

/-- The double-wall piece of `Q45ResWQV` on the hole lies in `DwRA45F` (`dw7_ra45`). -/
theorem dwRA45F_of_resQV {F : S0xFac 9 s0x_S24 x}
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) (hr : Q45ResWQV F) (hF : HoleFull x F)
    (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1) : DwRA45F F := by
  obtain ⟨⟨⟨⟨hP, hQ⟩, hT⟩, -⟩, hRA⟩ := hr
  obtain ⟨hS, -⟩ := hQ hw4 hw5
  obtain ⟨s, t, hs, ht, hst, hd, -⟩ := hP
  rcases dw7_ra45 F hw4 hw5 b1 b2 hs ht hst hd hS (hT hw4 hw5) (hRA hw4 hw5) with hL | h
  · exact (hF.1.2.2.2.1 hL).elim
  · exact h

/-- `Q45ResWR2V` (OSPEC24 + OSPEC25 + OSPEC26) with the double-wall piece inside `DwRA45F`. -/
def Q45ResWR2W (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR2V F ∧ (oblX0 x 4 = 1 → oblX0 x 5 = 1 → DwRA45F F)

end DwRA

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

end Minimality.T24.Cell
