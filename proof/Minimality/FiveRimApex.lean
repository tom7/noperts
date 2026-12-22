module

public import Minimality.FiveRim
public import Minimality.SameView
public import Minimality.LexCell
public import Minimality.Type24HiddenCone
public import Minimality.RimOrder

/-!
# ER: Lemma A5, the apex edge of a 5-rim

The k = 5 analogue of the Q4 two-end lemma.

Setting: `R : ZMod 5 → ℝ³`, a view `u`, a strictly convex screen rim with orientation sign `ρ`
(`StrictConvex5 R u ρ`, the hcyc form of `SplitApex.lean`), the five 4-subsets non-coplanar.

Shape-only data (constant on a cell): for each of the five quartets the diagonal that passes in
front along `u` (Lemma 20.26, `FrontDiag`, here in its det3 Cramer form `DiagFront`).  A labelling
`p k = a + k ε` of the rim (start `a`, direction `ε = ±1`) is an APEX LABELLING (`ApexPat R u a ε`)
when the five quartets have the front diagonals of Fable's bipyramid pattern, in 1-based labels
r1..r5 = p 0..p 4:
  omit 5: 13 over 24;  omit 4: 13 over 25;  omit 3: 14 over 25;  omit 2: 14 over 35;
  omit 1: 35 over 24.
Then: the non-edge of conv(R) is (r3, r5) = (p 2, p 4), the apex edge is (r1, r2) = (p 0, p 1),
the upper apex is `r1 = R a` and the lower apex `r2 = R (a + ε)`.

A5 (i): injective non-unimodal depths force `z r1 > z r2` (and one of five edge-sign vectors).
A5 (ii): `z r1 < z r2` (strict, other ties allowed) forces `RobUni z`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Minimality Minimality.H21

namespace Minimality.A5

/-- `[y, c]` passes in front of `[a, b]` along `u` (Lemma 20.26, Cramer form: the two
determinants `[c - y, b - a, y - a]` and `[c - y, b - a, u]` have the same sign).  Invariant under
swapping `y, c` and under swapping `a, b`. -/
def DiagFront (y c a b u : ℝ³) : Prop :=
  0 < det3 (c - y) (b - a) (y - a) * det3 (c - y) (b - a) u

/-- The depth is the view pairing. -/
noncomputable def depth (R : ZMod 5 → ℝ³) (u : ℝ³) : ZMod 5 → ℝ := fun i => ⟪R i, u⟫

/-- The five 4-subsets are non-coplanar: for each omitted vertex `m`, the quartet
`m+1, m+2, m+3, m+4` spans a 3-dimensional simplex. -/
def NonCoplanar5 (R : ZMod 5 → ℝ³) : Prop :=
  ∀ m : ZMod 5,
    det3 (R (m + 2) - R (m + 1)) (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 1)) ≠ 0

/-- The apex labelling of the rim from start `a` and direction `ε = ±1`, `p k = a + k ε`
(0-based; `p 0 = r1`, `p 1 = r2`): the five front diagonals of the bipyramid pattern. -/
def ApexPat (R : ZMod 5 → ℝ³) (u : ℝ³) (a ε : ZMod 5) : Prop :=
  (ε = 1 ∨ ε = -1) ∧
  -- omit r5: 13 over 24
  DiagFront (R a) (R (a + 2 * ε)) (R (a + ε)) (R (a + 3 * ε)) u ∧
  -- omit r4: 13 over 25
  DiagFront (R a) (R (a + 2 * ε)) (R (a + 4 * ε)) (R (a + ε)) u ∧
  -- omit r3: 14 over 25
  DiagFront (R a) (R (a + 3 * ε)) (R (a + ε)) (R (a + 4 * ε)) u ∧
  -- omit r2: 14 over 35
  DiagFront (R a) (R (a + 3 * ε)) (R (a + 2 * ε)) (R (a + 4 * ε)) u ∧
  -- omit r1: 35 over 24
  DiagFront (R (a + 2 * ε)) (R (a + 4 * ε)) (R (a + ε)) (R (a + 3 * ε)) u

/-! ### Bridges to the tree -/

/-- `DiagFront` is `FrontDiag` for the crossing diagonals of a strictly convex quartet
(Lemma 20.26, `QuadTestR'.frontDiag` / `frontDiag_of_rim`).  Stated for the 5-rim quartet omitting `m`:
corners `m+1, m+2, m+3, m+4`, diagonals `[m+1, m+3]`, `[m+2, m+4]`. -/
private theorem zmod5_add_ne (m a b : ZMod 5) (h : a ≠ b) : m + a ≠ m + b :=
  fun h' => h (by linear_combination h')

private theorem zmod5_add_eq (a b c d : ZMod 5) (h : b + c = d) : a + b + c = a + d := by
  rw [add_assoc, h]

private theorem zmod5_add_zero (a b c : ZMod 5) (h : b + c = 0) : a + b + c = a := by
  rw [add_assoc, h, add_zero]

private noncomputable def quartDet (R : ZMod 5 → ℝ³) (m : ZMod 5) : ℝ :=
  det3 (R (m + 2) - R (m + 1)) (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 1))

private theorem quartDet_sum_zero (R : ZMod 5 → ℝ³) :
    quartDet R 0 + quartDet R 1 + quartDet R 2 + quartDet R 3 + quartDet R 4 = 0 := by
  simp only [quartDet, det3_expand, PiLp.sub_apply]
  have h01 : (0 + 1 : ZMod 5) = 1 := rfl
  have h02 : (0 + 2 : ZMod 5) = 2 := rfl
  have h03 : (0 + 3 : ZMod 5) = 3 := rfl
  have h04 : (0 + 4 : ZMod 5) = 4 := rfl
  have h12 : (1 + 2 : ZMod 5) = 3 := rfl
  have h13 : (1 + 3 : ZMod 5) = 4 := rfl
  have h14 : (1 + 4 : ZMod 5) = 0 := rfl
  have h22 : (2 + 2 : ZMod 5) = 4 := rfl
  have h23 : (2 + 3 : ZMod 5) = 0 := rfl
  have h24 : (2 + 4 : ZMod 5) = 1 := rfl
  have h32 : (3 + 2 : ZMod 5) = 0 := rfl
  have h33 : (3 + 3 : ZMod 5) = 1 := rfl
  have h34 : (3 + 4 : ZMod 5) = 2 := rfl
  have h42 : (4 + 2 : ZMod 5) = 1 := rfl
  have h43 : (4 + 3 : ZMod 5) = 2 := rfl
  have h44 : (4 + 4 : ZMod 5) = 3 := rfl
  rw [h01, h02, h03, h04, h12, h13, h14, h22, h23, h24, h32, h33, h34, h42, h43, h44,
    show (1 + 1 : ZMod 5) = 2 from rfl, show (2 + 1 : ZMod 5) = 3 from rfl,
    show (3 + 1 : ZMod 5) = 4 from rfl, show (4 + 1 : ZMod 5) = 0 from rfl]
  ring

private theorem quartDet_vec_sum_zero (R : ZMod 5 → ℝ³) :
    quartDet R 0 • R 0 + quartDet R 1 • R 1 + quartDet R 2 • R 2 +
      quartDet R 3 • R 3 + quartDet R 4 • R 4 = 0 := by
  ext k
  have hk : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
    quartDet, det3_expand, PiLp.sub_apply,
    show (0 + 1 : ZMod 5) = 1 from rfl, show (0 + 2 : ZMod 5) = 2 from rfl,
    show (0 + 3 : ZMod 5) = 3 from rfl, show (0 + 4 : ZMod 5) = 4 from rfl,
    show (1 + 1 : ZMod 5) = 2 from rfl, show (1 + 2 : ZMod 5) = 3 from rfl,
    show (1 + 3 : ZMod 5) = 4 from rfl, show (1 + 4 : ZMod 5) = 0 from rfl,
    show (2 + 1 : ZMod 5) = 3 from rfl, show (2 + 2 : ZMod 5) = 4 from rfl,
    show (2 + 3 : ZMod 5) = 0 from rfl, show (2 + 4 : ZMod 5) = 1 from rfl,
    show (3 + 1 : ZMod 5) = 4 from rfl, show (3 + 2 : ZMod 5) = 0 from rfl,
    show (3 + 3 : ZMod 5) = 1 from rfl, show (3 + 4 : ZMod 5) = 2 from rfl,
    show (4 + 1 : ZMod 5) = 0 from rfl, show (4 + 2 : ZMod 5) = 1 from rfl,
    show (4 + 3 : ZMod 5) = 2 from rfl, show (4 + 4 : ZMod 5) = 3 from rfl]
  rcases hk k with rfl | rfl | rfl <;> ring

private theorem quartDet_proj_zero (R : ZMod 5 → ℝ³) (u : ℝ³) (i : ZMod 5) :
    quartDet R (i + 2) * det3 (R (i + 1) - R i) (R (i + 2) - R i) u +
    quartDet R (i + 3) * det3 (R (i + 1) - R i) (R (i + 3) - R i) u +
    quartDet R (i + 4) * det3 (R (i + 1) - R i) (R (i + 4) - R i) u = 0 := by
  have hsum := quartDet_sum_zero R
  have hv := quartDet_vec_sum_zero R
  have hi : ∀ j : ZMod 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
  have hdiff : quartDet R i • (R i - R i) + quartDet R (i + 1) • (R (i + 1) - R i) +
      quartDet R (i + 2) • (R (i + 2) - R i) + quartDet R (i + 3) • (R (i + 3) - R i) +
      quartDet R (i + 4) • (R (i + 4) - R i) = 0 := by
    rcases hi i with rfl | rfl | rfl | rfl | rfl
    · simp only [show (0 + 1 : ZMod 5) = 1 from rfl, show (0 + 2 : ZMod 5) = 2 from rfl,
        show (0 + 3 : ZMod 5) = 3 from rfl, show (0 + 4 : ZMod 5) = 4 from rfl]
      rw [smul_sub, smul_sub, smul_sub, smul_sub, smul_sub]
      calc (quartDet R 0 • R 0 - quartDet R 0 • R 0) + (quartDet R 1 • R 1 - quartDet R 1 • R 0) +
            (quartDet R 2 • R 2 - quartDet R 2 • R 0) + (quartDet R 3 • R 3 - quartDet R 3 • R 0) +
            (quartDet R 4 • R 4 - quartDet R 4 • R 0)
          = (quartDet R 0 • R 0 + quartDet R 1 • R 1 + quartDet R 2 • R 2 +
              quartDet R 3 • R 3 + quartDet R 4 • R 4) -
            (quartDet R 0 + quartDet R 1 + quartDet R 2 + quartDet R 3 + quartDet R 4) • R 0 := by
            module
        _ = 0 := by rw [hv, hsum, zero_smul, sub_zero]
    · simp only [show (1 + 1 : ZMod 5) = 2 from rfl, show (1 + 2 : ZMod 5) = 3 from rfl,
        show (1 + 3 : ZMod 5) = 4 from rfl, show (1 + 4 : ZMod 5) = 0 from rfl]
      rw [smul_sub, smul_sub, smul_sub, smul_sub, smul_sub]
      calc (quartDet R 1 • R 1 - quartDet R 1 • R 1) + (quartDet R 2 • R 2 - quartDet R 2 • R 1) +
            (quartDet R 3 • R 3 - quartDet R 3 • R 1) + (quartDet R 4 • R 4 - quartDet R 4 • R 1) +
            (quartDet R 0 • R 0 - quartDet R 0 • R 1)
          = (quartDet R 0 • R 0 + quartDet R 1 • R 1 + quartDet R 2 • R 2 +
              quartDet R 3 • R 3 + quartDet R 4 • R 4) -
            (quartDet R 0 + quartDet R 1 + quartDet R 2 + quartDet R 3 + quartDet R 4) • R 1 := by
            module
        _ = 0 := by rw [hv, hsum, zero_smul, sub_zero]
    · simp only [show (2 + 1 : ZMod 5) = 3 from rfl, show (2 + 2 : ZMod 5) = 4 from rfl,
        show (2 + 3 : ZMod 5) = 0 from rfl, show (2 + 4 : ZMod 5) = 1 from rfl]
      rw [smul_sub, smul_sub, smul_sub, smul_sub, smul_sub]
      calc (quartDet R 2 • R 2 - quartDet R 2 • R 2) + (quartDet R 3 • R 3 - quartDet R 3 • R 2) +
            (quartDet R 4 • R 4 - quartDet R 4 • R 2) + (quartDet R 0 • R 0 - quartDet R 0 • R 2) +
            (quartDet R 1 • R 1 - quartDet R 1 • R 2)
          = (quartDet R 0 • R 0 + quartDet R 1 • R 1 + quartDet R 2 • R 2 +
              quartDet R 3 • R 3 + quartDet R 4 • R 4) -
            (quartDet R 0 + quartDet R 1 + quartDet R 2 + quartDet R 3 + quartDet R 4) • R 2 := by
            module
        _ = 0 := by rw [hv, hsum, zero_smul, sub_zero]
    · simp only [show (3 + 1 : ZMod 5) = 4 from rfl, show (3 + 2 : ZMod 5) = 0 from rfl,
        show (3 + 3 : ZMod 5) = 1 from rfl, show (3 + 4 : ZMod 5) = 2 from rfl]
      rw [smul_sub, smul_sub, smul_sub, smul_sub, smul_sub]
      calc (quartDet R 3 • R 3 - quartDet R 3 • R 3) + (quartDet R 4 • R 4 - quartDet R 4 • R 3) +
            (quartDet R 0 • R 0 - quartDet R 0 • R 3) + (quartDet R 1 • R 1 - quartDet R 1 • R 3) +
            (quartDet R 2 • R 2 - quartDet R 2 • R 3)
          = (quartDet R 0 • R 0 + quartDet R 1 • R 1 + quartDet R 2 • R 2 +
              quartDet R 3 • R 3 + quartDet R 4 • R 4) -
            (quartDet R 0 + quartDet R 1 + quartDet R 2 + quartDet R 3 + quartDet R 4) • R 3 := by
            module
        _ = 0 := by rw [hv, hsum, zero_smul, sub_zero]
    · simp only [show (4 + 1 : ZMod 5) = 0 from rfl, show (4 + 2 : ZMod 5) = 1 from rfl,
        show (4 + 3 : ZMod 5) = 2 from rfl, show (4 + 4 : ZMod 5) = 3 from rfl]
      rw [smul_sub, smul_sub, smul_sub, smul_sub, smul_sub]
      calc (quartDet R 4 • R 4 - quartDet R 4 • R 4) + (quartDet R 0 • R 0 - quartDet R 0 • R 4) +
            (quartDet R 1 • R 1 - quartDet R 1 • R 4) + (quartDet R 2 • R 2 - quartDet R 2 • R 4) +
            (quartDet R 3 • R 3 - quartDet R 3 • R 4)
          = (quartDet R 0 • R 0 + quartDet R 1 • R 1 + quartDet R 2 • R 2 +
              quartDet R 3 • R 3 + quartDet R 4 • R 4) -
            (quartDet R 0 + quartDet R 1 + quartDet R 2 + quartDet R 3 + quartDet R 4) • R 4 := by
            module
        _ = 0 := by rw [hv, hsum, zero_smul, sub_zero]
  have e := congrArg (fun X => det3 (R (i + 1) - R i) X u) hdiff
  simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul] at e ⊢
  linear_combination e

private theorem diagFront_iff_quartDet_neg (R : ZMod 5 → ℝ³) (u : ℝ³) (ρ : ℝ)
    (hcvx : StrictConvex5 R u ρ) (m : ZMod 5) :
    DiagFront (R (m + 1)) (R (m + 3)) (R (m + 2)) (R (m + 4)) u ↔ ρ * quartDet R m < 0 := by
  have q1 := hcvx (m + 1) (m + 3) (zmod5_add_ne m 3 1 (by decide))
    (by rw [add_assoc]; exact zmod5_add_ne m 3 (1 + 1) (by decide))
  have q3 := hcvx (m + 3) (m + 1) (zmod5_add_ne m 1 3 (by decide))
    (by rw [add_assoc]; exact zmod5_add_ne m 1 (3 + 1) (by decide))
  rw [zmod5_add_eq m 1 1 2 rfl] at q1
  rw [zmod5_add_eq m 3 1 4 rfl] at q3
  have hΔ : ρ * det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) u =
      ρ * det3 (R (m + 2) - R (m + 1)) (R (m + 3) - R (m + 1)) u +
      ρ * det3 (R (m + 4) - R (m + 3)) (R (m + 1) - R (m + 3)) u := by
    have h : det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) u =
        det3 (R (m + 2) - R (m + 1)) (R (m + 3) - R (m + 1)) u +
        det3 (R (m + 4) - R (m + 3)) (R (m + 1) - R (m + 3)) u := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    rw [h, mul_add]
  have hA : 0 < ρ * det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) u := by linarith
  have hnum : det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) (R (m + 1) - R (m + 2)) =
      -quartDet R m := by
    simp only [quartDet, det3_expand, PiLp.sub_apply]; ring
  have hρ_ne : ρ ≠ 0 := by intro h0; simp [h0] at hA
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_ne_zero hρ_ne
  rw [DiagFront, hnum]
  constructor
  · intro h
    have hmul : 0 < (- (ρ * quartDet R m)) *
        (ρ * det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) u) := by
      have heq : (- (ρ * quartDet R m)) *
          (ρ * det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) u) =
          ρ ^ 2 * (-quartDet R m * det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) u) := by ring
      rw [heq]; exact mul_pos hρ2 h
    have := pos_of_mul_pos_left hmul hA.le
    linarith
  · intro h
    have hmul : 0 < ρ ^ 2 *
        (-quartDet R m * det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) u) := by
      have heq : ρ ^ 2 *
          (-quartDet R m * det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) u) =
          (- (ρ * quartDet R m)) *
            (ρ * det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) u) := by ring
      rw [heq]; exact mul_pos (by linarith) hA
    exact pos_of_mul_pos_right hmul hρ2.le

private theorem diagFront_iff_quartDet_pos (R : ZMod 5 → ℝ³) (u : ℝ³) (ρ : ℝ)
    (hcvx : StrictConvex5 R u ρ) (m : ZMod 5) :
    DiagFront (R (m + 2)) (R (m + 4)) (R (m + 1)) (R (m + 3)) u ↔ 0 < ρ * quartDet R m := by
  have heq : DiagFront (R (m + 2)) (R (m + 4)) (R (m + 1)) (R (m + 3)) u ↔
      det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) (R (m + 1) - R (m + 2)) *
        det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) u < 0 := by
    simp only [DiagFront]
    have h2 : det3 (R (m + 4) - R (m + 2)) (R (m + 3) - R (m + 1)) u =
        -det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) u := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    have h1' : det3 (R (m + 4) - R (m + 2)) (R (m + 3) - R (m + 1)) (R (m + 2) - R (m + 1)) =
        det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) (R (m + 1) - R (m + 2)) := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    rw [h1', h2]
    constructor <;> intro h <;> linarith
  rw [heq]
  have q1 := hcvx (m + 1) (m + 3) (zmod5_add_ne m 3 1 (by decide))
    (by rw [add_assoc]; exact zmod5_add_ne m 3 (1 + 1) (by decide))
  have q3 := hcvx (m + 3) (m + 1) (zmod5_add_ne m 1 3 (by decide))
    (by rw [add_assoc]; exact zmod5_add_ne m 1 (3 + 1) (by decide))
  rw [zmod5_add_eq m 1 1 2 rfl] at q1
  rw [zmod5_add_eq m 3 1 4 rfl] at q3
  have hΔ : ρ * det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) u =
      ρ * det3 (R (m + 2) - R (m + 1)) (R (m + 3) - R (m + 1)) u +
      ρ * det3 (R (m + 4) - R (m + 3)) (R (m + 1) - R (m + 3)) u := by
    have h : det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) u =
        det3 (R (m + 2) - R (m + 1)) (R (m + 3) - R (m + 1)) u +
        det3 (R (m + 4) - R (m + 3)) (R (m + 1) - R (m + 3)) u := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    rw [h, mul_add]
  have hA : 0 < ρ * det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) u := by linarith
  have hnum : det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) (R (m + 1) - R (m + 2)) =
      -quartDet R m := by
    simp only [quartDet, det3_expand, PiLp.sub_apply]; ring
  have hρ_ne : ρ ≠ 0 := by intro h0; simp [h0] at hA
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_ne_zero hρ_ne
  rw [hnum]
  constructor
  · intro h
    have hmul : 0 < (ρ * quartDet R m) *
        (ρ * det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) u) := by
      have heq' : (ρ * quartDet R m) *
          (ρ * det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) u) =
          -(ρ ^ 2 * (-quartDet R m * det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) u)) := by ring
      rw [heq']; exact neg_pos.mpr (mul_neg_of_pos_of_neg hρ2 h)
    exact pos_of_mul_pos_left hmul hA.le
  · intro h
    have hmul : 0 < -(ρ ^ 2 * (-quartDet R m * det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) u)) := by
      have heq' : -(ρ ^ 2 * (-quartDet R m * det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) u)) =
          (ρ * quartDet R m) *
            (ρ * det3 (R (m + 3) - R (m + 1)) (R (m + 4) - R (m + 2)) u) := by ring
      rw [heq']; exact mul_pos h hA
    nlinarith [hρ2]

private theorem diagFront_swap_d {y c a b u : ℝ³} :
    DiagFront y c a b u ↔ DiagFront c y a b u := by
  simp only [DiagFront]
  have h1 : det3 (y - c) (b - a) (c - a) = -det3 (c - y) (b - a) (y - a) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have h2 : det3 (y - c) (b - a) u = -det3 (c - y) (b - a) u := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  rw [h1, h2, neg_mul_neg]

private theorem diagFront_swap_e {y c a b u : ℝ³} :
    DiagFront y c a b u ↔ DiagFront y c b a u := by
  simp only [DiagFront]
  have h1 : det3 (c - y) (a - b) (y - b) = -det3 (c - y) (b - a) (y - a) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have h2 : det3 (c - y) (a - b) u = -det3 (c - y) (b - a) u := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  rw [h1, h2, neg_mul_neg]

private theorem apexPat_iff_quartDet (R : ZMod 5 → ℝ³) (u : ℝ³) (ρ : ℝ)
    (hcvx : StrictConvex5 R u ρ) (hnc : NonCoplanar5 R) (a ε : ZMod 5) :
    ApexPat R u a ε ↔
      (ε = 1 ∧ 0 < ρ * quartDet R a ∧ 0 < ρ * quartDet R (a + 1) ∧
        ρ * quartDet R (a + 2) < 0 ∧ 0 < ρ * quartDet R (a + 3) ∧ ρ * quartDet R (a + 4) < 0) ∨
      (ε = -1 ∧ ρ * quartDet R a < 0 ∧ 0 < ρ * quartDet R (a + 1) ∧
        ρ * quartDet R (a + 2) < 0 ∧ 0 < ρ * quartDet R (a + 3) ∧ ρ * quartDet R (a + 4) < 0) := by
  have hne : ∀ m, ρ * quartDet R m ≠ 0 := by
    intro m
    have hρ : ρ ≠ 0 := by
      have h0 := hcvx 0 2 (by decide) (by decide)
      intro h0'; simp [h0'] at h0
    exact mul_ne_zero hρ (hnc m)
  have e11 : a + 1 + 1 = a + 2 := zmod5_add_eq a 1 1 2 rfl
  have e12 : a + 1 + 2 = a + 3 := zmod5_add_eq a 1 2 3 rfl
  have e13 : a + 1 + 3 = a + 4 := zmod5_add_eq a 1 3 4 rfl
  have e14 : a + 1 + 4 = a := zmod5_add_zero a 1 4 rfl
  have e21 : a + 2 + 1 = a + 3 := zmod5_add_eq a 2 1 3 rfl
  have e22 : a + 2 + 2 = a + 4 := zmod5_add_eq a 2 2 4 rfl
  have e23 : a + 2 + 3 = a := zmod5_add_zero a 2 3 rfl
  have e24 : a + 2 + 4 = a + 1 := zmod5_add_eq a 2 4 1 rfl
  have e31 : a + 3 + 1 = a + 4 := zmod5_add_eq a 3 1 4 rfl
  have e32 : a + 3 + 2 = a := zmod5_add_zero a 3 2 rfl
  have e33 : a + 3 + 3 = a + 1 := zmod5_add_eq a 3 3 1 rfl
  have e34 : a + 3 + 4 = a + 2 := zmod5_add_eq a 3 4 2 rfl
  have e41 : a + 4 + 1 = a := zmod5_add_zero a 4 1 rfl
  have e42 : a + 4 + 2 = a + 1 := zmod5_add_eq a 4 2 1 rfl
  have e43 : a + 4 + 3 = a + 2 := zmod5_add_eq a 4 3 2 rfl
  have e44 : a + 4 + 4 = a + 3 := zmod5_add_eq a 4 4 3 rfl
  have m1 : a + (-1 : ZMod 5) = a + 4 := by rw [show (-1 : ZMod 5) = 4 from rfl]
  have m2 : a + 2 * (-1 : ZMod 5) = a + 3 := by rw [show (2 * (-1 : ZMod 5)) = 3 from rfl]
  have m3 : a + 3 * (-1 : ZMod 5) = a + 2 := by rw [show (3 * (-1 : ZMod 5)) = 2 from rfl]
  have m4 : a + 4 * (-1 : ZMod 5) = a + 1 := by rw [show (4 * (-1 : ZMod 5)) = 1 from rfl]
  have p1 : a + (1 : ZMod 5) = a + 1 := rfl
  have p2 : a + 2 * (1 : ZMod 5) = a + 2 := by rw [mul_one]
  have p3 : a + 3 * (1 : ZMod 5) = a + 3 := by rw [mul_one]
  have p4 : a + 4 * (1 : ZMod 5) = a + 4 := by rw [mul_one]
  constructor
  · rintro ⟨hε | hε, d1, d2, d3, d4, d5⟩
    · subst hε
      left; refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [p2, p4, p3] at d5
        exact (diagFront_iff_quartDet_pos R u ρ hcvx a).1 d5
      · rw [p3, p2, p4, diagFront_swap_d] at d4
        have h := (diagFront_iff_quartDet_pos R u ρ hcvx (a + 1)).1
        rw [e12, e14, e11, e13] at h
        exact h d4
      · rw [p3, p4, diagFront_swap_d, diagFront_swap_e] at d3
        have h := (diagFront_iff_quartDet_neg R u ρ hcvx (a + 2)).1
        rw [e21, e23, e22, e24] at h
        exact h d3
      · rw [p2, p4] at d2
        have h := (diagFront_iff_quartDet_pos R u ρ hcvx (a + 3)).1
        rw [e32, e34, e31, e33] at h
        exact h d2
      · rw [p2, p3] at d1
        have h := (diagFront_iff_quartDet_neg R u ρ hcvx (a + 4)).1
        rw [e41, e43, e42, e44] at h
        exact h d1
    · subst hε
      right; refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [m2, m4, m1, m3, diagFront_swap_d, diagFront_swap_e] at d5
        exact (diagFront_iff_quartDet_neg R u ρ hcvx a).1 d5
      · rw [m2, m1, m3, diagFront_swap_d, diagFront_swap_e] at d1
        have h := (diagFront_iff_quartDet_pos R u ρ hcvx (a + 1)).1
        rw [e12, e14, e11, e13] at h
        exact h d1
      · rw [m2, m4, m1, diagFront_swap_d, diagFront_swap_e] at d2
        have h := (diagFront_iff_quartDet_neg R u ρ hcvx (a + 2)).1
        rw [e21, e23, e22, e24] at h
        exact h d2
      · rw [m3, m1, m4] at d3
        have h := (diagFront_iff_quartDet_pos R u ρ hcvx (a + 3)).1
        rw [e32, e34, e31, e33] at h
        exact h d3
      · rw [m3, m2, m4, diagFront_swap_e] at d4
        have h := (diagFront_iff_quartDet_neg R u ρ hcvx (a + 4)).1
        rw [e41, e43, e42, e44] at h
        exact h d4
  · rintro (⟨rfl, h0, h1, h2, h3, h4⟩ | ⟨rfl, h0, h1, h2, h3, h4⟩)
    · refine ⟨Or.inl rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [p2, p3]
        have h := (diagFront_iff_quartDet_neg R u ρ hcvx (a + 4)).2 h4
        rwa [e41, e43, e42, e44] at h
      · rw [p2, p4]
        have h := (diagFront_iff_quartDet_pos R u ρ hcvx (a + 3)).2 h3
        rwa [e32, e34, e31, e33] at h
      · rw [p3, p4, diagFront_swap_d, diagFront_swap_e]
        have h := (diagFront_iff_quartDet_neg R u ρ hcvx (a + 2)).2 h2
        rwa [e21, e23, e22, e24] at h
      · rw [p3, p2, p4, diagFront_swap_d]
        have h := (diagFront_iff_quartDet_pos R u ρ hcvx (a + 1)).2 h1
        rwa [e12, e14, e11, e13] at h
      · rw [p2, p4, p3]
        exact (diagFront_iff_quartDet_pos R u ρ hcvx a).2 h0
    · refine ⟨Or.inr rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [m2, m1, m3, diagFront_swap_d, diagFront_swap_e]
        have h := (diagFront_iff_quartDet_pos R u ρ hcvx (a + 1)).2 h1
        rwa [e12, e14, e11, e13] at h
      · rw [m2, m4, m1, diagFront_swap_d, diagFront_swap_e]
        have h := (diagFront_iff_quartDet_neg R u ρ hcvx (a + 2)).2 h2
        rwa [e21, e23, e22, e24] at h
      · rw [m3, m1, m4]
        have h := (diagFront_iff_quartDet_pos R u ρ hcvx (a + 3)).2 h3
        rwa [e32, e34, e31, e33] at h
      · rw [m3, m2, m4, diagFront_swap_e]
        have h := (diagFront_iff_quartDet_neg R u ρ hcvx (a + 4)).2 h4
        rwa [e41, e43, e42, e44] at h
      · rw [m2, m4, m1, m3, diagFront_swap_d, diagFront_swap_e]
        exact (diagFront_iff_quartDet_neg R u ρ hcvx a).2 h0

/-! ### Lemma A5 -/

private theorem strictConvex5_reparam (R : ZMod 5 → ℝ³) (u : ℝ³) (ρ : ℝ) (a ε : ZMod 5)
    (hcvx : StrictConvex5 R u ρ) (hε : ε = 1 ∨ ε = -1) :
    StrictConvex5 (fun k : ZMod 5 => R (a + k * ε)) u (if ε = 1 then ρ else -ρ) := by
  rcases hε with rfl | rfl
  · simp only [↓reduceIte, mul_one]
    intro i j hij hj1
    have h := hcvx (a + i) (a + j) (fun h' => hij (by linear_combination h'))
      (fun h' => hj1 (by linear_combination h'))
    rwa [show a + i + 1 = a + (i + 1) from by ring] at h
  · have hne : (-1 : ZMod 5) ≠ 1 := by decide
    simp only [hne, ↓reduceIte]
    intro i j hij hj1
    have h := hcvx (a + (i + 1) * (-1)) (a + j * (-1))
      (fun h' => hj1 (by linear_combination -h'))
      (fun h' => hij (by linear_combination -h'))
    rw [show a + (i + 1) * (-1) + 1 = a + i * (-1) from by ring] at h
    have heq : det3 (R (a + (i + 1) * (-1)) - R (a + i * (-1)))
        (R (a + j * (-1)) - R (a + i * (-1))) u =
        -det3 (R (a + i * (-1)) - R (a + (i + 1) * (-1)))
          (R (a + j * (-1)) - R (a + (i + 1) * (-1))) u := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    rw [heq]; linarith

private theorem robUni_of_reparam {z : ZMod 5 → ℝ} (a ε : ZMod 5) (hε : ε = 1 ∨ ε = -1)
    (hR : RobUni (fun k : ZMod 5 => z (a + k * ε))) : RobUni z := by
  intro B b c d hb hc hd hdk
  rcases hε with rfl | rfl
  · have h := hR (B - a) b c d hb hc hd hdk
    simpa only [mul_one, show a + (B - a) = B from by ring,
      show a + (B - a + (b : ZMod 5)) = B + b from by ring,
      show a + (B - a + (c : ZMod 5)) = B + c from by ring,
      show a + (B - a + (d : ZMod 5)) = B + d from by ring] using h
  · have hbc : 0 < c - b := Nat.sub_pos_of_lt hc
    have hcd : c - b < c := by omega
    have hdb : c < c + (5 - d) := by omega
    have hdk' : c + (5 - d) < 5 := by omega
    have h := hR (a - (B + c)) (c - b) c (c + (5 - d)) hbc hcd hdb hdk'
    have e0 : a + (a - (B + c)) * (-1) = B + c := by ring
    have e1 : a + (a - (B + c) + ((c - b : ℕ) : ZMod 5)) * (-1) = B + b := by
      rw [Nat.cast_sub hc.le]; ring
    have e2 : a + (a - (B + c) + (c : ZMod 5)) * (-1) = B := by ring
    have e3 : a + (a - (B + c) + ((c + (5 - d) : ℕ) : ZMod 5)) * (-1) = B + d := by
      rw [Nat.cast_add, Nat.cast_sub hdk.le, show ((5 : ℕ) : ZMod 5) = 0 from rfl]; ring
    dsimp only at h
    rw [e0, e1, e2, e3] at h
    intro ⟨h1, h2, h3, h4⟩
    exact h ⟨h2, h1, h4, h3⟩

/-! ### Cell corollary (the closed-cell leaf with one strict row) -/

end Minimality.A5
