module

public import MinimalityExtra.ThreefoldFace
public import MinimalityExtra.TipPiercing
public import MinimalityExtra.CappedOctahedron.Statements1

/-!
# Two sides slide next to a right-angled tip

Proofs of `TwoSidesSlideNextToARightAngledTip`, `SixTestsForRightAnglesAtTheTip`, `SixTestsWithAnotherTip` and `PointsOnThreeDiagonalsOfBoxLocally`.

The seven points are the tip `0`, the three edges `p 0`, `p 1`, `p 2`, perpendicular to each other, and three points with the coordinates `q 0`, `q 1`, `q 2` in this basis. The view is `p 0 + t p 1`, tilted a little toward `p 2`. The
squares of the lengths of `p 0` and `p 1` are written as `t s` and `r s`. Then all conditions of `ThreefoldFace.isLocallyRupert_of_tilt` are polynomial identities.

- `Pentagon`, `side01` ... `side40`: the shadow is a pentagon.
- `of_slides`: the sliding sides, for a basis of positive orientation. `of_slides'`: for all bases.
- `inside`: for a solid of the type of the Septopert, the last vertex is inside the pentagon.
- `exists_order`: for the points on three diagonals of a box, one of the six orders is good. `of_order` is the test for this order, and `triangle` the case with a triangular shadow. -/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.RightAngledTip

open ThreefoldEdge ThreefoldFace
open TipPiercing hiding comb

/-! ## Coordinates -/

/-- The coordinates of the seven points. -/
def cs (q : Fin 3 → Fin 3 → ℝ) : Fin 7 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], q 0, q 1, q 2, ![0, 0, 0]]

section Values
variable (q : Fin 3 → Fin 3 → ℝ)
theorem cs0 : cs q 0 = ![1, 0, 0] := rfl
theorem cs1 : cs q 1 = ![0, 1, 0] := rfl
theorem cs2 : cs q 2 = ![0, 0, 1] := rfl
theorem cs3 : cs q 3 = q 0 := rfl
theorem cs4 : cs q 4 = q 1 := rfl
theorem cs5 : cs q 5 = q 2 := rfl
theorem cs6 : cs q 6 = ![0, 0, 0] := rfl
end Values

/-- The inner product in the coordinates, for perpendicular edges with the squared lengths `W₀`, `W₁`, `W₂`. -/
def ip (W₀ W₁ W₂ : ℝ) (a b : Fin 3 → ℝ) : ℝ := W₀ * a 0 * b 0 + W₁ * a 1 * b 1 + W₂ * a 2 * b 2

/-- `heightAboveSide` in the coordinates. -/
def sideHeight (W₀ W₁ W₂ : ℝ) (a b u v : Fin 3 → ℝ) : ℝ :=
  ip W₀ W₁ W₂ u (v - a) * ip W₀ W₁ W₂ (b - a) (b - a) - ip W₀ W₁ W₂ u (b - a) * ip W₀ W₁ W₂ (b - a) (v - a)

/-- Perpendicular edges with the squared lengths `W₀`, `W₁`, `W₂`. -/
structure Perp (p : Fin 3 → ℝ³) (W₀ W₁ W₂ : ℝ) : Prop where
  h0 : ⟪p 0, p 0⟫ = W₀
  h1 : ⟪p 1, p 1⟫ = W₁
  h2 : ⟪p 2, p 2⟫ = W₂
  h01 : ⟪p 0, p 1⟫ = 0
  h02 : ⟪p 0, p 2⟫ = 0
  h12 : ⟪p 1, p 2⟫ = 0

theorem Perp.inner {p : Fin 3 → ℝ³} {W₀ W₁ W₂ : ℝ} (hp : Perp p W₀ W₁ W₂) (a b : Fin 3 → ℝ) : ⟪comb p a, comb p b⟫ = ip W₀ W₁ W₂ a b := by
  simp only [comb, ip, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (p 0) (p 1), real_inner_comm (p 0) (p 2), real_inner_comm (p 1) (p 2), hp.h0, hp.h1, hp.h2, hp.h01, hp.h02, hp.h12]; ring

theorem Perp.height {p : Fin 3 → ℝ³} {W₀ W₁ W₂ : ℝ} (hp : Perp p W₀ W₁ W₂) (a b u v : Fin 3 → ℝ) :
    heightAboveSide (comb p a) (comb p b) (comb p u) (comb p v) = sideHeight W₀ W₁ W₂ a b u v := by
  have h : ∀ a b u v : ℝ³, heightAboveSide a b u v = ⟪u, v - a⟫ * ⟪b - a, b - a⟫ - ⟪u, b - a⟫ * ⟪b - a, v - a⟫ := fun a b u v => by
    simp only [heightAboveSide, MinimalityExtra.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [h]; simp only [comb_sub, hp.inner, sideHeight]

theorem Perp.det_ne {p : Fin 3 → ℝ³} {W₀ W₁ W₂ : ℝ} (hp : Perp p W₀ W₁ W₂) (h0 : 0 < W₀) (h1 : 0 < W₁) (h2 : 0 < W₂) : det3 (p 0) (p 1) (p 2) ≠ 0 := fun k => by
  have := gram (p 0) (p 1) (p 2) (p 0) (p 1) (p 2)
  rw [k, real_inner_comm (p 0) (p 1), real_inner_comm (p 0) (p 2), real_inner_comm (p 1) (p 2), hp.h0, hp.h1, hp.h2, hp.h01, hp.h02, hp.h12] at this
  have h := mul_pos h0 (mul_pos h1 h2)
  linarith

theorem Perp.neg {p : Fin 3 → ℝ³} {W₀ W₁ W₂ : ℝ} (hp : Perp p W₀ W₁ W₂) : Perp (fun i => -p i) W₀ W₁ W₂ := by
  constructor <;> simp only [inner_neg_neg]
  exacts [hp.h0, hp.h1, hp.h2, hp.h01, hp.h02, hp.h12]

/-! ## The pentagon -/

/-- The shadow along `p 0 + t p 1`, after a small tilt toward `p 2`, is the pentagon `0, 1, 3, 2, 4`. -/
structure Pentagon (q : Fin 3 → Fin 3 → ℝ) (t : ℝ) : Prop where
  t0 : 0 < t
  y0 : 0 < q 0 2
  y1 : q 0 2 < 1
  z0 : 0 < q 1 2
  z1 : q 1 2 < 1
  C : 1 - q 0 2 < q 0 1 - t * q 0 0
  E : t * (1 - q 1 2) < t * q 1 0 - q 1 1
  s01 : 0 < q 2 2
  s13 : q 0 2 * (q 2 1 - t * q 2 0 - 1) < (q 0 1 - t * q 0 0 - 1) * q 2 2
  s32 : (1 - q 0 2) * (q 2 1 - t * q 2 0) < (q 0 1 - t * q 0 0) * (1 - q 2 2)
  s24 : -(1 - q 1 2) * (q 2 1 - t * q 2 0) < (t * q 1 0 - q 1 1) * (1 - q 2 2)
  s40 : 0 < (t * q 1 0 - q 1 1 - t) * q 2 2 + q 1 2 * (q 2 1 - t * q 2 0 + t)

/-- The point `k` is to the left of the line from `i` to `j`, after a small tilt toward `p 2`. -/
def OnLeft (q : Fin 3 → Fin 3 → ℝ) (t : ℝ) (i j k : Fin 7) : Prop :=
  0 < dd (cs q j - cs q i) (cs q k - cs q i) ![1, t, 0] ∨
    dd (cs q j - cs q i) (cs q k - cs q i) ![1, t, 0] = 0 ∧ 0 < dd (cs q j - cs q i) (cs q k - cs q i) ![0, 0, 1]

/-- Writes out the coordinates. -/
local macro "vals" : tactic => `(tactic|
  simp only [sideHeight, ip, dd, cs0, cs1, cs2, cs3, cs4, cs5, cs6, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])

/-- The value at the side is the given positive number. -/
local macro "val" h:term : tactic => `(tactic|
  exact fun _ _ => Or.inl (lt_of_lt_of_eq $h (by vals; ring)))

section Sides

variable {q : Fin 3 → Fin 3 → ℝ} {t : ℝ} (H : Pentagon q t)
include H

theorem Pentagon.t1 : 0 < 1 + t := by linarith [H.t0]
theorem Pentagon.y' : 0 < 1 - q 0 2 := sub_pos.2 H.y1
theorem Pentagon.z' : 0 < 1 - q 1 2 := sub_pos.2 H.z1
theorem Pentagon.C' : 0 < q 0 1 - t * q 0 0 - (1 - q 0 2) := sub_pos.2 H.C
theorem Pentagon.E' : 0 < t * q 1 0 - q 1 1 - t * (1 - q 1 2) := sub_pos.2 H.E
theorem Pentagon.C0 : 0 < q 0 1 - t * q 0 0 := H.y'.trans H.C
theorem Pentagon.E0 : 0 < t * q 1 0 - q 1 1 := (mul_pos H.t0 H.z').trans H.E

theorem Pentagon.side01 : ∀ k, k ≠ 0 → k ≠ 1 → OnLeft q t 0 1 k := by
  refine forall_seven ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun h _ => absurd rfl h
  · exact fun _ h => absurd rfl h
  · val H.t1
  · val (mul_pos H.t1 H.y0)
  · val (mul_pos H.t1 H.z0)
  · val (mul_pos H.t1 H.s01)
  · exact fun _ _ => Or.inr ⟨by vals; ring, by vals; norm_num⟩

theorem Pentagon.side13 : ∀ k, k ≠ 1 → k ≠ 3 → OnLeft q t 1 3 k := by
  refine forall_seven ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · val (mul_pos H.y0 H.t1)
  · exact fun h _ => absurd rfl h
  · val H.C'
  · exact fun _ h => absurd rfl h
  · val (add_pos (mul_pos H.C' H.z0) (mul_pos H.y0 (add_pos H.E0 H.z')))
  · val (sub_pos.2 H.s13)
  · val H.y0

theorem Pentagon.side32 : ∀ k, k ≠ 3 → k ≠ 2 → OnLeft q t 3 2 k := by
  refine forall_seven ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · val (add_pos H.C0 (mul_pos H.t0 H.y'))
  · val H.C'
  · exact fun _ h => absurd rfl h
  · exact fun h _ => absurd rfl h
  · val (add_pos (mul_pos H.C0 H.z') (mul_pos H.E0 H.y'))
  · val (sub_pos.2 H.s32)
  · val H.C0

theorem Pentagon.side24 : ∀ k, k ≠ 2 → k ≠ 4 → OnLeft q t 2 4 k := by
  refine forall_seven ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · val H.E'
  · val (add_pos H.E0 H.z')
  · exact fun h _ => absurd rfl h
  · val (add_pos (mul_pos H.C0 H.z') (mul_pos H.E0 H.y'))
  · exact fun _ h => absurd rfl h
  · val (sub_pos.2 H.s24)
  · val H.E0

theorem Pentagon.side40 : ∀ k, k ≠ 4 → k ≠ 0 → OnLeft q t 4 0 k := by
  refine forall_seven ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ h => absurd rfl h
  · val (mul_pos H.z0 H.t1)
  · val H.E'
  · val (add_pos (mul_pos H.E' H.y0) (mul_pos H.z0 (add_pos H.C0 (mul_pos H.t0 H.y'))))
  · exact fun h _ => absurd rfl h
  · val H.s40
  · val (mul_pos H.z0 H.t0)

end Sides

/-! ## Two sides slide -/

/-- The conditions for the sliding sides. The squared lengths of the edges are `t s`, `r s` and `w`. -/
structure Slides (q : Fin 3 → Fin 3 → ℝ) (t r s w : ℝ) : Prop extends Pentagon q t where
  r0 : 0 < r
  r1 : r < 1
  s0 : 0 < s
  w0 : 0 < w
  a0 : 0 < q 0 0
  a1 : 0 < q 1 1
  h : 0 ≤ q 0 0 + q 0 1 - 1
  l : 0 ≤ q 1 0 + q 1 1 - 1
  m : 0 ≤ q 1 0 + q 1 2 - 1
  two : w * (1 - q 1 2) * (q 1 0 + r * (q 1 1 + q 1 2 - 1)) < r * s * (t * q 1 0 - q 1 1) * q 1 0
  three : r * s * (q 0 0 + q 0 1 - 1) * (q 1 0 + r * q 1 1) * ((q 0 1 - t * q 0 0) * (1 - q 1 2) + (t * q 1 0 - q 1 1) * (1 - q 0 2)) <
    (1 - r) * (1 - q 0 2) * (r * s * (t * q 1 0 - q 1 1) * (q 0 1 * q 1 0 - q 0 0 * q 1 1) +
      w * (1 - q 1 2) * ((1 - q 1 2) * (q 0 0 + r * q 0 1) - (1 - q 0 2) * (q 1 0 + r * q 1 1)))

/-- **Two sides slide**, for a basis of positive orientation. -/
theorem of_slides {q : Fin 3 → Fin 3 → ℝ} {t r s w : ℝ} {p : Fin 3 → ℝ³} (H : Slides q t r s w) (hp : Perp p (t * s) (r * s) w) (hD : 0 < det3 (p 0) (p 1) (p 2)) :
    Opens fun i => comb p (cs q i) := by
  intro V hV
  have hm : ∀ i, i ≠ 6 → comb p (cs q i) ∈ V := hV.mem
  have side : ∀ i j, i ≠ 6 → j ≠ 6 → (∀ k, k ≠ i → k ≠ j → OnLeft q t i j k) → ∀ v ∈ V,
      v ≠ comb p (cs q i) → v ≠ comb p (cs q j) → 0 < det3 (comb p (cs q j) - comb p (cs q i)) (v - comb p (cs q i)) (comb p ![1, t, 0]) ∨
        det3 (comb p (cs q j) - comb p (cs q i)) (v - comb p (cs q i)) (comb p ![1, t, 0]) = 0 ∧
          0 < det3 (comb p (cs q j) - comb p (cs q i)) (v - comb p (cs q i)) (comb p ![0, 0, 1]) := fun i j hi hj h => hV.left hi hj fun k k1 k2 => by
    simp only [comb_sub, det3_comb]
    exact (h k k1 k2).imp (mul_pos hD) fun h => ⟨by rw [h.1, mul_zero], mul_pos hD h.2⟩
  have P := H.toPentagon
  have ts := mul_pos P.t0 H.s0
  have rs := mul_pos H.r0 H.s0
  have r' := sub_pos.2 H.r1
  have ra := mul_pos H.r0 H.a1
  have b0 : 0 < q 1 0 := (mul_pos_iff_of_pos_left P.t0).1 (by linarith [P.E0, H.a1])
  have hQ : 0 < q 1 0 + r * q 1 1 := add_pos b0 ra
  refine isLocallyRupert_of_tilt (a := comb p (cs q 0)) (b := comb p (cs q 1)) (c := comb p (cs q 3)) (d := comb p (cs q 2)) (e := comb p (cs q 4))
    (u := comb p ![1, t, 0]) (w := comb p ![0, 0, 1]) (σ := 1) (hm 0 (by decide)) (hm 1 (by decide)) (hm 3 (by decide)) (hm 2 (by decide)) (hm 4 (by decide)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons]
    exact ⟨side 0 1 (by decide) (by decide) P.side01, side 1 3 (by decide) (by decide) P.side13, side 3 2 (by decide) (by decide) P.side32, side 2 4 (by decide) (by decide) P.side24, side 4 0 (by decide) (by decide) P.side40, by simp⟩
  all_goals simp only [comb_sub, det3_comb, hp.inner, hp.height, one_mul]
  · exact mul_pos hD (lt_of_lt_of_eq (mul_pos P.z' P.t1) (by vals; ring))
  · exact lt_of_lt_of_eq (mul_pos ts r') (by vals; ring)
  · exact lt_of_lt_of_eq (mul_pos ts (add_pos_of_pos_of_nonneg (mul_pos r' H.a0) (mul_nonneg H.r0.le H.h))) (by vals; ring)
  · exact lt_of_lt_of_eq (mul_pos ts H.r0) (by vals; ring)
  · exact lt_of_lt_of_eq (mul_pos ts hQ) (by vals; ring)
  · exact lt_of_lt_of_eq (mul_pos ts (sub_pos.2 H.two)) (by vals; ring)
  · refine neg_pos.1 (lt_of_lt_of_eq (mul_pos ts (add_pos (mul_pos (mul_pos rs H.a1) P.E0) (mul_pos (mul_pos H.w0 P.z') (add_pos_of_nonneg_of_pos H.m ra)))) ?_)
    vals; ring
  · have k := mul_pos ts (mul_pos rs P.t1)
    rcases H.l.lt_or_eq with h | h
    · exact Or.inl (lt_of_lt_of_eq (mul_pos k h) (by vals; ring))
    · refine Or.inr ⟨Eq.trans ?_ (show t * s * (r * s * (1 + t)) * (q 1 0 + q 1 1 - 1) = 0 by rw [← h, mul_zero]), lt_of_lt_of_eq (mul_pos (mul_pos H.w0 P.z0) (add_pos ts rs)) (by vals; ring)⟩
      vals; ring
  · refine sub_pos.1 (lt_of_lt_of_eq (mul_pos hD (mul_pos (mul_pos P.t1 (mul_pos ts ts)) (sub_pos.2 H.three))) ?_)
    vals; ring

/-- **Two sides slide**, for all bases, and with a shift. -/
theorem of_slides' {q : Fin 3 → Fin 3 → ℝ} {t r s w : ℝ} {p : Fin 3 → ℝ³} (a : ℝ³) (H : Slides q t r s w) (hp : Perp p (t * s) (r * s) w) :
    Opens fun i => a + comb p (cs q i) := by
  refine Opens.add ?_ a
  rcases lt_or_gt_of_ne (hp.det_ne (mul_pos H.t0 H.s0) (mul_pos H.r0 H.s0) H.w0) with hD | hD
  · refine Opens.of_neg ?_
    have := of_slides H hp.neg (by rw [det_neg]; linarith)
    convert this using 2 with i
    simp only [comb]; module
  · exact of_slides H hp hD

/-- The seven points in the coordinates. -/
theorem points {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} (hq : Coordinates x q) : ∀ i, x 6 + comb (fun l => ![x 0, x 1, x 2] l - x 6) (cs q i) = x i := by
  have h0 := hq 0
  have h1 := hq 1
  have h2 := hq 2
  rw [Fin.sum_univ_three] at h0 h1 h2
  refine forall_seven ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [comb, cs0]
  · simp [comb, cs1]
  · simp [comb, cs2]
  · exact add_eq_of_eq_sub' h0.symm
  · exact add_eq_of_eq_sub' h1.symm
  · exact add_eq_of_eq_sub' h2.symm
  · simp [comb, cs6]

/-- **Two sides slide**, for the seven points. -/
theorem opens_of_pentagon {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t r : ℝ} (hq : Coordinates x q) (h01 : ⟪x 0 - x 6, x 1 - x 6⟫ = 0) (h02 : ⟪x 0 - x 6, x 2 - x 6⟫ = 0) (h12 : ⟪x 1 - x 6, x 2 - x 6⟫ = 0) (h2 : x 2 ≠ x 6)
    (r0 : 0 < r) (r1 : r < 1) (h1 : x 1 ≠ x 6) (e : t * ‖x 1 - x 6‖ ^ 2 = r * ‖x 0 - x 6‖ ^ 2) (I : Pentagon q t) (a0 : 0 < q 0 0) (a1 : 0 < q 1 1) (hh : 1 ≤ q 0 0 + q 0 1) (hl : 1 ≤ q 1 1 + q 1 0) (hm : 1 ≤ q 1 0 + q 1 2)
    (two : ‖x 2 - x 6‖ ^ 2 * (1 - q 1 2) * (q 1 0 + r * (q 1 1 + q 1 2 - 1)) < ‖x 1 - x 6‖ ^ 2 * (t * q 1 0 - q 1 1) * q 1 0)
    (three : ‖x 1 - x 6‖ ^ 2 * (q 0 0 + q 0 1 - 1) * (q 1 0 + r * q 1 1) * ((q 0 1 - t * q 0 0) * (1 - q 1 2) + (t * q 1 0 - q 1 1) * (1 - q 0 2)) <
      (1 - r) * (1 - q 0 2) * (‖x 1 - x 6‖ ^ 2 * (t * q 1 0 - q 1 1) * (q 0 1 * q 1 0 - q 0 0 * q 1 1) +
        ‖x 2 - x 6‖ ^ 2 * (1 - q 1 2) * ((1 - q 1 2) * (q 0 0 + r * q 0 1) - (1 - q 0 2) * (q 1 0 + r * q 1 1)))) : Opens x := by
  have W1 : 0 < ‖x 1 - x 6‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 h1)) 2
  have k1 : r * (‖x 1 - x 6‖ ^ 2 / r) = ‖x 1 - x 6‖ ^ 2 := mul_div_cancel₀ _ r0.ne'
  have k0 : t * (‖x 1 - x 6‖ ^ 2 / r) = ‖x 0 - x 6‖ ^ 2 := by rw [← mul_div_assoc, e, mul_div_cancel_left₀ _ r0.ne']
  have H : Slides q t r (‖x 1 - x 6‖ ^ 2 / r) (‖x 2 - x 6‖ ^ 2) :=
    ⟨I, r0, r1, div_pos W1 r0, pow_pos (norm_pos_iff.2 (sub_ne_zero.2 h2)) 2, a0, a1,
      by linarith only [hh], by linarith only [hl], by linarith only [hm], by rw [k1]; exact two, by rw [k1]; exact three⟩
  have := of_slides' (p := fun l => ![x 0, x 1, x 2] l - x 6) (x 6) H ⟨(real_inner_self_eq_norm_sq _).trans k0.symm, (real_inner_self_eq_norm_sq _).trans k1.symm, real_inner_self_eq_norm_sq _, h01, h02, h12⟩
  simpa only [points hq] using this

theorem _root_.MinimalityExtra.twoSidesSlideNextToARightAngledTip : TwoSidesSlideNextToARightAngledTip := by
  intro x q t r C E hq h01 h02 h12 h2 r0 r1 t0 h1 e hC hE ⟨y0, y1, z0, z1, c, e', s01, s13, s32, s24, s40⟩ ⟨a0, a1, hh, hl, hm⟩ two three
  subst hC hE
  exact (opens_of_pentagon hq h01 h02 h12 h2 r0 r1 h1 e ⟨t0, y0, y1, z0, z1, c, e', s01, s13, s32, s24, s40⟩ a0 a1 hh hl hm two three).self

/-! ## Solids of the type of the Septopert -/

/-- The value at the line from `x 3` to `x 2`, by the values of the normals of the faces at this edge. -/
theorem line32 {t a b y X Y Z φ m n : ℝ} (e1 : a * φ + b + y = 1) (e2 : a * m + b * n + y = 1) (hn : n < 1) (ha : 0 < a) (hC : 1 - y < b - t * a) (hg : 0 < m + t * n)
    (k1 : X * φ + Y + Z < 1) (k2 : X * m + Y * n + Z < 1) : (1 - y) * (Y - t * X) < (b - t * a) * (1 - Z) := by
  have hφ : φ + t < 0 := by
    have : 0 < a * -(φ + t) := by linarith
    linarith [(mul_pos_iff_of_pos_left ha).1 this]
  have h := mul_pos ha (add_pos (mul_pos hg (sub_pos.2 k1)) (mul_pos (neg_pos.2 hφ) (sub_pos.2 k2)))
  refine sub_pos.1 ((mul_pos_iff_of_pos_left (sub_pos.2 hn)).1 (lt_of_lt_of_eq h ?_))
  linear_combination (1 - Y - Z + t * X) * e2 - (1 - Z - n * Y + t * n * X) * e1

/-- If the shadow along `x 0 + t x 1` has the corners `x 3` and `x 4` outside of the triangle `x 0`, `x 1`, `x 2`, then it is a pentagon, and `x 5` is inside. -/
theorem inside {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {τ f g : Fin 3 → ℝ³} (H : Solid x q τ f g) (P : Pos x g) {t : ℝ} (ht : 0 < t) (hC : 1 - q 0 2 < q 0 1 - t * q 0 0) (hE : t * (1 - q 1 2) < t * q 1 0 - q 1 1) :
    Pentagon q t := by
  obtain ⟨⟨a0, a1, y0⟩, ⟨b0, b1, z0⟩, c0, c1, s⟩ := H.pos
  obtain ⟨-, ⟨d0, d1, -⟩, -, ⟨-, k0⟩, ⟨-, k1⟩, -⟩ := H.next
  obtain ⟨⟨R0, R1, R2⟩, ⟨-, x02⟩, ⟨-, x12⟩, x20, x21⟩ := H.excess
  have g13 := (same H.g1 (i := 1) (j := 3) (by decide) (by decide)).trans H.ng1
  have g15 := (same H.g1 (i := 1) (j := 5) (by decide) (by decide)).trans H.ng1
  have g04 := (same H.g0 (i := 0) (j := 4) (by decide) (by decide)).trans H.ng0
  have g05 := (same H.g0 (i := 0) (j := 5) (by decide) (by decide)).trans H.ng0
  have g23 := (same H.g2 (i := 2) (j := 3) (by decide) (by decide)).trans H.ng2
  have g24 := (same H.g2 (i := 2) (j := 4) (by decide) (by decide)).trans H.ng2
  have g25 := (less H.g2 (i := 2) (j := 5) (by decide) (by decide)).trans_eq H.ng2
  have m1 := (less H.g2 (i := 2) (j := 0) (by decide) (by decide)).trans_eq H.ng2
  have n1 := (less H.g2 (i := 2) (j := 1) (by decide) (by decide)).trans_eq H.ng2
  rw [H.a0, TipPiercing.comb, H.ng1] at g13
  rw [H.a2, TipPiercing.comb, H.ng1] at g15
  rw [H.a1, TipPiercing.comb, H.ng0] at g04
  rw [H.a2, TipPiercing.comb, H.ng0] at g05
  rw [H.a0, TipPiercing.comb, H.ng2] at g23
  rw [H.a1, TipPiercing.comb, H.ng2] at g24
  rw [H.a2, TipPiercing.comb, H.ng2] at g25
  obtain ⟨p01, p02, p10, p12, p20, p21⟩ := P
  have y1 : q 0 2 < 1 := by linarith [mul_pos a0 p20, mul_pos a1 p21]
  have z1 : q 1 2 < 1 := by linarith only [g24, mul_pos b0 p20, mul_pos b1 p21]
  -- the minors
  have M0 : 0 < q 0 2 * q 2 0 - q 0 0 * q 2 2 := by
    refine (mul_pos_iff_of_pos_left (mul_pos R0 R2)).1 (lt_of_lt_of_eq (add_pos (mul_pos (mul_pos y0 R2) (sub_pos.2 x20)) (mul_pos (mul_pos R2 a0) (sub_pos.2 x02))) ?_); ring
  have M1 : 0 < q 1 2 * q 2 1 - q 1 1 * q 2 2 := by
    refine (mul_pos_iff_of_pos_left (mul_pos R1 R2)).1 (lt_of_lt_of_eq (add_pos (mul_pos (mul_pos z0 R2) (sub_pos.2 x21)) (mul_pos (mul_pos R2 b1) (sub_pos.2 x12))) ?_); ring
  refine ⟨ht, y0, y1, z0, z1, hC, hE, s, ?_, ?_, ?_, ?_⟩
  · refine sub_pos.1 (lt_of_lt_of_eq (mul_pos (add_pos p10 ht) M0) ?_)
    linear_combination q 0 2 * g15 - q 2 2 * g13
  · exact line32 (φ := ⟪f 0, x 0 - x 6⟫) (m := ⟪g 2, x 0 - x 6⟫) (n := ⟪g 2, x 1 - x 6⟫) (by linarith only [d0])
      (by linarith only [g23]) n1 a0 hC (add_pos p20 (mul_pos ht p21)) k0 (by linarith only [g25])
  · -- the same with the first two coordinates exchanged, and `1 / t`
    have i := inv_mul_cancel₀ ht.ne'
    have it := inv_pos.2 ht
    have hE' : 1 - q 1 2 < q 1 0 - t⁻¹ * q 1 1 := by
      have := mul_lt_mul_of_pos_left hE it
      linear_combination this + (q 1 0 - (1 - q 1 2)) * i
    have h := line32 (t := t⁻¹) (φ := ⟪f 1, x 1 - x 6⟫) (m := ⟪g 2, x 1 - x 6⟫) (n := ⟪g 2, x 0 - x 6⟫) (a := q 1 1) (b := q 1 0) (y := q 1 2) (X := q 2 1) (Y := q 2 0) (Z := q 2 2)
      (by linarith only [d1]) (by linarith only [g24]) m1 b1 hE' (add_pos p21 (mul_pos it p20)) (by linarith) (by linarith)
    have := mul_lt_mul_of_pos_left h ht
    linear_combination this + ((1 - q 1 2) * q 2 1 - q 1 1 * (1 - q 2 2)) * i
  · refine lt_of_lt_of_eq (mul_pos (add_pos one_pos (mul_pos ht p01)) M1) ?_
    linear_combination t * q 1 2 * g05 - t * q 2 2 * g04

/-- Three different indices are a permutation of `0, 1, 2`. -/
theorem exists_perm : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → ∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ e 1 = j ∧ e 2 = k := by decide

theorem _root_.MinimalityExtra.sixTestsWithAnotherTip : SixTestsWithAnotherTip := by
  intro x q h hq hp hperp i j k hij hjk hik W t r C E hW r0 r1 ht hC hE c e two three V hV hV'
  refine Opens.between (x := x) ?_ hV hV'
  by_contra hN
  obtain ⟨τ, f, g, H⟩ := exists_solid h hq
  have key := six_of (N := fun x => ¬ Opens x) not_swap' not_cycle' (C := fun x q => (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
      ⟪x 0 - x 6, x 1 - x 6⟫ = 0 → ⟪x 0 - x 6, x 2 - x 6⟫ = 0 → ⟪x 1 - x 6, x 2 - x 6⟫ = 0 → t = r * ‖x 0 - x 6‖ ^ 2 / ‖x 1 - x 6‖ ^ 2 → C = q 0 1 - t * q 0 0 → E = t * q 1 0 - q 1 1 →
      1 - q 0 2 < C → t * (1 - q 1 2) < E →
      ‖x 2 - x 6‖ ^ 2 * (1 - q 1 2) * (q 1 0 + r * (q 1 1 + q 1 2 - 1)) < ‖x 1 - x 6‖ ^ 2 * E * q 1 0 →
      ‖x 1 - x 6‖ ^ 2 * (q 0 0 + q 0 1 - 1) * (q 1 0 + r * q 1 1) * (C * (1 - q 1 2) + E * (1 - q 0 2)) <
        (1 - r) * (1 - q 0 2) * (‖x 1 - x 6‖ ^ 2 * E * (q 0 1 * q 1 0 - q 0 0 * q 1 1) +
          ‖x 2 - x 6‖ ^ 2 * (1 - q 1 2) * ((1 - q 1 2) * (q 0 0 + r * q 0 1) - (1 - q 0 2) * (q 1 0 + r * q 1 1))) → False)
    (fun {x q τ f g} H P hN hq h01 h02 h12 ht hC hE c e two three => by
      have inj := H.injective
      have n (i : Fin 7) (hi : i ≠ 6) : 0 < ‖x i - x 6‖ := norm_pos_iff.2 (sub_ne_zero.2 (inj.ne hi))
      have t0 : 0 < t := by rw [ht]; exact div_pos (mul_pos r0 (pow_pos (n 0 (by decide)) 2)) (pow_pos (n 1 (by decide)) 2)
      have I := inside H P t0 (hC ▸ c) (hE ▸ e)
      have g0 := H.coordinates' P h01.le h02.le h12.le hN
      have g1 := H.swap.coordinates' P.swap ((real_inner_comm _ _).trans h01).le h12.le h02.le (not_swap' hN)
      have g2 := H.swap.one' (not_swap' hN)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at g1 g2
      subst hC hE
      refine hN (opens_of_pentagon hq h01 h02 h12 (inj.ne (by decide)) r0 r1 (inj.ne (by decide)) ?_ I H.pos.1.1 H.pos.2.1.2.1 g0 g1 g2.le two three)
      rw [ht, div_mul_cancel₀ _ (pow_pos (n 1 (by decide)) 2).ne'])
    H (H.positive hp) hN i j k hij hjk hik
  have hq' : ∀ l, ![x 3, x 4, x 5] l - x 6 = q l i • (![x 0, x 1, x 2] i - x 6) + q l j • (![x 0, x 1, x 2] j - x 6) + q l k • (![x 0, x 1, x 2] k - x 6) := fun l => by
    obtain ⟨σ, rfl, rfl, rfl⟩ := exists_perm i j k hij hjk hik
    exact (hq l).trans ((Equiv.sum_comp σ fun m => q l m • (![x 0, x 1, x 2] m - x 6)).symm.trans (Fin.sum_univ_three _))
  simp only [hW] at ht two three
  refine key (fun l => ?_) (hperp i j hij) (hperp i k hik) (hperp j k hjk) ht hC hE c e two three
  rw [Fin.sum_univ_three]
  fin_cases l
  exacts [hq' i, hq' j, hq' k]

theorem _root_.MinimalityExtra.sixTestsForRightAnglesAtTheTip : SixTestsForRightAnglesAtTheTip := fun x q h hq hp hperp i j k hij hjk hik W t r C E hW r0 r1 ht hC hE c e two three =>
  sixTestsWithAnotherTip x q h hq hp hperp i j k hij hjk hik W t r C E hW r0 r1 ht hC hE c e two three _ (image_between x).1 (image_between x).2

/-- The coordinates of the solids with a symmetry of order 3. -/
def sym (z x : ℝ) : Fin 3 → Fin 3 → ℝ := ![![z, x, x], ![x, z, x], ![x, x, z]]

/-- The conditions can hold together, with `x 3` and `x 4` higher than `x 0` and `x 1`. -/
theorem instance_slides : Slides (sym (13 / 50) (19 / 25)) (4 / 5) (4 / 5) 1 (4 / 5) ∧ 0 < sym (13 / 50) (19 / 25) 0 0 + sym (13 / 50) (19 / 25) 0 1 - 1 := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [sym]

/-- The SeptopertM7 with right angles at the tip satisfies the conditions for no view: The last inequality is false for all `r`. The three edges have the same length, so `t = r`. -/
theorem septopertM7_not_slides (r s : ℝ) : ¬ Slides (sym (2 / 7) (11 / 14)) r r s (r * s) := fun H => by
  have h := H.three
  have rs := mul_pos H.r0 H.s0
  simp only [sym, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  linarith [mul_pos rs (by linarith only [sq_nonneg (r - 57 / 89)] : 0 < 89 * r ^ 2 - 114 * r + 40)]

/-! ## Points on three diagonals of a box -/

/-- The solid of `PointsOnThreeDiagonalsOfBoxLocally`. -/
noncomputable def solid (a : ℝ³) (p : Fin 3 → ℝ³) (d : Fin 3 → ℝ) : Finset ℝ³ :=
  {a} ∪ Finset.univ.image (fun i => a + p i) ∪ Finset.univ.image fun i => a + (d i • p i + (1 - d i) • (∑ j, p j - p i))

/-- The coordinates of the three points. -/
def dq (d : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ := ![![d 0, 1 - d 0, 1 - d 0], ![1 - d 1, d 1, 1 - d 1], ![1 - d 2, 1 - d 2, d 2]]

theorem solid_eq (a : ℝ³) (p : Fin 3 → ℝ³) (d : Fin 3 → ℝ) : solid a p d = Finset.univ.image fun i => a + comb p (cs (dq d) i) := by
  have e : ∀ i : Fin 3, d i • p i + (1 - d i) • (∑ j, p j - p i) = comb p (dq d i) := fun i => by
    rw [Fin.sum_univ_three]
    fin_cases i
    · change d 0 • p 0 + (1 - d 0) • (p 0 + p 1 + p 2 - p 0) = d 0 • p 0 + (1 - d 0) • p 1 + (1 - d 0) • p 2; module
    · change d 1 • p 1 + (1 - d 1) • (p 0 + p 1 + p 2 - p 1) = (1 - d 1) • p 0 + d 1 • p 1 + (1 - d 1) • p 2; module
    · change d 2 • p 2 + (1 - d 2) • (p 0 + p 1 + p 2 - p 2) = (1 - d 2) • p 0 + (1 - d 2) • p 1 + d 2 • p 2; module
  have b0 : comb p (cs (dq d) 0) = p 0 := by simp [comb, cs0]
  have b1 : comb p (cs (dq d) 1) = p 1 := by simp [comb, cs1]
  have b2 : comb p (cs (dq d) 2) = p 2 := by simp [comb, cs2]
  have b6 : comb p (cs (dq d) 6) = 0 := by simp [comb, cs6]
  ext y
  simp only [solid, e, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ((rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact ⟨6, by rw [b6, add_zero]⟩
    · fin_cases i
      exacts [⟨0, by rw [b0]; rfl⟩, ⟨1, by rw [b1]; rfl⟩, ⟨2, by rw [b2]; rfl⟩]
    · fin_cases i
      exacts [⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
  · rintro ⟨i, rfl⟩
    revert i
    exact forall_seven (.inl (.inr ⟨0, by rw [b0]⟩)) (.inl (.inr ⟨1, by rw [b1]⟩)) (.inl (.inr ⟨2, by rw [b2]⟩)) (.inr ⟨0, rfl⟩) (.inr ⟨1, rfl⟩) (.inr ⟨2, rfl⟩) (.inl (.inl (by rw [b6, add_zero])))

/-- The order of the edges does not matter. -/
theorem solid_perm (a : ℝ³) (p : Fin 3 → ℝ³) (d : Fin 3 → ℝ) (e : Equiv.Perm (Fin 3)) : solid a (p ∘ e) (d ∘ e) = solid a p d := by
  have h : ∀ f : Fin 3 → ℝ³, Finset.univ.image (fun i => f (e i)) = Finset.univ.image f := fun f => by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, h⟩ => ⟨e i, h⟩, fun ⟨i, h⟩ => ⟨e.symm i, by rw [e.apply_symm_apply]; exact h⟩⟩
  have s : ∑ j, (p ∘ e) j = ∑ j, p j := Equiv.sum_comp e p
  simp only [solid, s]
  exact congrArg₂ _ (congrArg₂ _ rfl (h fun i => a + p i)) (h fun i => a + (d i • p i + (1 - d i) • (∑ j, p j - p i)))

/-- The test for the edges `p 0` and `p 1`. -/
theorem slides {d : Fin 3 → ℝ} {t r s w : ℝ} (d0 : 0 < d 0) (d1 : 0 < d 1) (d2 : 0 < d 2) (h0 : d 0 < 1 / 2) (h1 : d 1 < 1 / 2) (h2 : d 2 < 1 / 2) (t0 : 0 < t) (r0 : 0 < r) (r1 : r < 1) (s0 : 0 < s) (w0 : 0 < w)
    (hE : d 1 < t * (1 - 2 * d 1)) (hC : t * d 0 < 1 - 2 * d 0) (hw : (r * s + w) * d 1 < t * (r * s) * (1 - d 1)) : Slides (dq d) t r s w := by
  have u0 : 0 < 1 - 2 * d 0 := by linarith
  have u1 : 0 < 1 - 2 * d 1 := by linarith
  have u2 : 0 < 1 - 2 * d 2 := by linarith
  have v0 : 0 < 1 - d 0 := by linarith
  have v1 : 0 < 1 - d 1 := by linarith
  have v2 : 0 < 1 - d 2 := by linarith
  have r' : 0 < 1 - r := by linarith
  have t1 : 0 < 1 + t := by linarith
  have q00 : dq d 0 0 = d 0 := rfl
  have q01 : dq d 0 1 = 1 - d 0 := rfl
  have q02 : dq d 0 2 = 1 - d 0 := rfl
  have q10 : dq d 1 0 = 1 - d 1 := rfl
  have q11 : dq d 1 1 = d 1 := rfl
  have q12 : dq d 1 2 = 1 - d 1 := rfl
  have q20 : dq d 2 0 = 1 - d 2 := rfl
  have q21 : dq d 2 1 = 1 - d 2 := rfl
  have q22 : dq d 2 2 = d 2 := rfl
  have hw' : 0 < r * s * (t * (1 - d 1) - d 1) - w * d 1 := by linarith
  refine ⟨⟨t0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, r0, r1, s0, w0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [q00, q01, q02, q10, q11, q12, q20, q21, q22]
  any_goals linarith
  · refine sub_pos.1 (lt_of_lt_of_eq (add_pos (mul_pos d2 u0) (mul_pos t0 (by linarith : 0 < 1 - d 0 - d 2))) ?_); ring
  · refine sub_pos.1 (lt_of_lt_of_eq (mul_pos v2 u0) ?_); ring
  · refine sub_pos.1 (lt_of_lt_of_eq (mul_pos v2 (mul_pos t0 u1)) ?_); ring
  · refine lt_of_lt_of_eq (add_pos (by linarith : 0 < 1 - d 1 - d 2) (mul_pos (mul_pos t0 d2) u1)) ?_; ring
  · refine sub_pos.1 (lt_of_lt_of_eq (mul_pos v1 hw') ?_); ring
  · have h := add_pos (mul_pos (by linarith : 0 < 1 - d 0 - d 1) hw') (mul_pos (mul_pos w0 d1) (mul_pos u0 (add_pos v1 (mul_pos r0 d1))))
    refine sub_pos.1 (lt_of_lt_of_eq (mul_pos (mul_pos r' d0) h) ?_); ring

/-- An order of the edges for which two sides can slide. Here `c i = d i / (1 - d i)`, and `W i` is the squared length of the edge `i`. -/
structure GoodOrder (c W : Fin 3 → ℝ) (i j k : Fin 3) : Prop where
  h1 : c j * W j < (1 - c j) * W i
  h2 : c j * (W j + W k) < W i
  h3 : c i * c j * (W j + W k) < (1 - c i) * W j

/-- One of two orders satisfies the last condition: Else the sum of the inequalities says that the sum of the `c` is larger than 1. -/
theorem h3_or {a b c V W : ℝ} (ha : a < 1) (hb : 0 < b) (hc : 0 < c) (hs : a + b + c ≤ 1) (hV : 0 < V) (hW : 0 < W) :
    a * b * (V + W) < (1 - a) * V ∨ a * c * (W + V) < (1 - a) * W := by
  by_contra! h
  have h1 : 0 ≤ (V + W) * (a * (b + c) - (1 - a)) := by linarith [h.1, h.2]
  have h2 := nonneg_of_mul_nonneg_right h1 (add_pos hV hW)
  have h3 := mul_pos (sub_pos.2 ha) (add_pos hb hc)
  linarith

/-- The first two conditions, if `c j < 1 / 2` and `i` is the longest edge. -/
theorem h12 {b U V W : ℝ} (hb : 0 < b) (hb' : b < 1 / 2) (hU : 0 < U) (h1 : V ≤ U) (h2 : W ≤ U) : b * V < (1 - b) * U ∧ b * (V + W) < U := by
  have k1 := mul_le_mul_of_nonneg_left h1 hb.le
  have k2 := mul_le_mul_of_nonneg_left h2 hb.le
  have k3 := mul_pos (sub_pos.2 hb') hU
  constructor <;> linarith

/-- The first two conditions, if `i` is the second longest edge and `c i` is large, and if the order of the longest edge and `i` is not good. -/
theorem h12' {a b c U V W : ℝ} (ha : 0 < a) (hb : 1 / 2 ≤ b) (hc : 0 < c) (hs : a + b + c ≤ 1) (hV : 0 < V) (h2 : W ≤ V) (h : (1 - b) * U ≤ b * V ∨ U ≤ b * (V + W)) :
    a * U < (1 - a) * V ∧ a * (U + W) < V ∧ c * (U + W) < V := by
  have hb' : 0 < 1 - b := by linarith
  -- in both cases `(1 - b) U ≤ b V`
  have key : (1 - b) * U ≤ b * V := h.elim id fun h => by
    have k1 := mul_le_mul_of_nonneg_left h hb'.le
    have k2 := mul_le_mul_of_nonneg_left h2 (mul_pos hb' (by linarith : 0 < b)).le
    have k3 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ b) (by linarith : 0 ≤ 2 * b - 1)) hV.le
    linarith
  have one : ∀ e, 0 < e → e < 1 - b → e * U < b * V ∧ e * W ≤ e * V := fun e he he' => by
    refine ⟨?_, mul_le_mul_of_nonneg_left h2 he.le⟩
    rcases le_or_gt U 0 with hU | hU
    · linarith [mul_nonneg he.le (neg_nonneg.2 hU), mul_pos (by linarith : 0 < b) hV]
    · linarith [mul_lt_mul_of_pos_right he' hU]
  obtain ⟨a1, a2⟩ := one a ha (by linarith)
  obtain ⟨c1, c2⟩ := one c hc (by linarith)
  have k1 := mul_nonneg (by linarith : 0 ≤ 1 - a - b) hV.le
  have k2 := mul_nonneg (by linarith : 0 ≤ 1 - c - b) hV.le
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- One of the orders is good. -/
theorem exists_good {c W : Fin 3 → ℝ} (hc : ∀ i, 0 < c i) (hW : ∀ i, 0 < W i) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hs : c i + c j + c k ≤ 1) (h1 : W j ≤ W i) (h2 : W k ≤ W j) :
    ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ GoodOrder c W i j k := by
  have ci := hc i
  have cj := hc j
  have ck := hc k
  have Wi := hW i
  have Wj := hW j
  have Wk := hW k
  rcases lt_or_ge (c j) (1 / 2) with bj | bj
  · obtain ⟨a1, a2⟩ := h12 cj bj Wi h1 (h2.trans h1)
    rcases lt_or_ge (c i) (1 / 2) with bi | bi
    · refine ⟨i, j, k, hij, hjk, hik, a1, a2, ?_⟩
      have k1 := mul_le_mul_of_nonneg_left h2 (mul_pos ci cj).le
      have k2 := mul_pos (mul_pos ci (sub_pos.2 bj)) Wj
      have k3 := mul_pos (sub_pos.2 bi) Wj
      linarith
    · obtain ⟨b1, b2⟩ := h12 ck (by linarith) Wi (h2.trans h1) h1
      rcases h3_or (by linarith) cj ck hs Wj Wk with h | h
      · exact ⟨i, j, k, hij, hjk, hik, a1, a2, h⟩
      · exact ⟨i, k, j, hik, hjk.symm, hij, b1, b2, h⟩
  · by_cases h : (1 - c j) * W i ≤ c j * W j ∨ W i ≤ c j * (W j + W k)
    · obtain ⟨a1, a2, a3⟩ := h12' ci bj ck hs Wj h2 h
      have b1 := (h12 ck (by linarith) Wj h2 h2).1
      rcases h3_or (a := c j) (by linarith) ci ck (by linarith) Wi Wk with h | h
      · exact ⟨j, i, k, hij.symm, hik, hjk, a1, a2, h⟩
      · exact ⟨j, k, i, hjk, hik.symm, hij.symm, b1, by linarith, h⟩
    · rw [not_or, not_le, not_le] at h
      refine ⟨i, j, k, hij, hjk, hik, h.1, h.2, ?_⟩
      have k1 := mul_le_mul_of_nonneg_left h2 (mul_pos ci cj).le
      have k2 := mul_pos (mul_pos ci (by linarith : 0 < 1 - c i - c j)) Wj
      have k3 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - 2 * c i) (by linarith : 0 ≤ 1 - c i)) Wj.le
      linarith

theorem exists_order {c W : Fin 3 → ℝ} (hc : ∀ i, 0 < c i) (hW : ∀ i, 0 < W i) (hs : c 0 + c 1 + c 2 ≤ 1) : ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ GoodOrder c W i j k := by
  rcases le_total (W 0) (W 1) with a | a <;> rcases le_total (W 1) (W 2) with b | b <;> rcases le_total (W 0) (W 2) with e | e
  · exact exists_good hc hW (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide) (by linarith) b a
  · exact exists_good hc hW (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide) (by linarith) b a
  · exact exists_good hc hW (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) (by linarith) b e
  · exact exists_good hc hW (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) (by linarith) a e
  · exact exists_good hc hW (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) (by linarith) e a
  · exact exists_good hc hW (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) (by linarith) e b
  · exact exists_good hc hW (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (by linarith) a b
  · exact exists_good hc hW (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (by linarith) a b

/-- The view for a good order. -/
theorem exists_view {c₀ c₁ U V W : ℝ} (h0 : 0 < c₀) (h1 : 0 < c₁) (hs : c₀ + c₁ < 1) (hV : 0 < V) (k1 : c₁ * V < (1 - c₁) * U) (k2 : c₁ * (V + W) < U) (k3 : c₀ * c₁ * (V + W) < (1 - c₀) * V) :
    ∃ t, 0 < t ∧ c₁ < t * (1 - c₁) ∧ c₁ * (V + W) < t * V ∧ t * V < U ∧ t * c₀ < 1 - c₀ := by
  have u1 : 0 < 1 - c₁ := by linarith
  have e1 : c₁ / (1 - c₁) < U / V := (div_lt_div_iff₀ u1 hV).2 (by linarith)
  have e2 : c₁ / (1 - c₁) < (1 - c₀) / c₀ := (div_lt_div_iff₀ u1 h0).2 (by linarith)
  have e3 : c₁ * (V + W) / V < U / V := div_lt_div_of_pos_right k2 hV
  have e4 : c₁ * (V + W) / V < (1 - c₀) / c₀ := (div_lt_div_iff₀ hV h0).2 (by linarith)
  obtain ⟨t, ht, ht'⟩ := exists_between (max_lt (lt_min e1 e2) (lt_min e3 e4))
  obtain ⟨a1, a2⟩ := max_lt_iff.1 ht
  obtain ⟨b1, b2⟩ := lt_min_iff.1 ht'
  exact ⟨t, (div_pos h1 u1).trans a1, (div_lt_iff₀ u1).1 a1, (div_lt_iff₀ hV).1 a2, (lt_div_iff₀ hV).1 b1, (lt_div_iff₀ h0).1 b2⟩

/-- **The triangular shadow.** -/
theorem triangle (a : ℝ³) {p : Fin 3 → ℝ³} {d : Fin 3 → ℝ} (hD : det3 (p 0) (p 1) (p 2) ≠ 0) (hd : ∀ i, 0 < d i ∧ d i < 1) (hc : 1 < d 0 / (1 - d 0) + d 1 / (1 - d 1) + d 2 / (1 - d 2)) : IsLocallyRupert (solid a p d) := by
  have R : ∀ i, 0 < 1 - d i := fun i => sub_pos.2 (hd i).2
  obtain ⟨S, hS⟩ : ∃ S, S = d 0 / (1 - d 0) + d 1 / (1 - d 1) + d 2 / (1 - d 2) := ⟨_, rfl⟩
  rw [← hS] at hc
  have S0 : 0 < S := one_pos.trans hc
  -- the view has the coordinates `v`, with the sum 1
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → ℝ, ∀ i, v i = d i / (1 - d i) / S := ⟨_, fun _ => rfl⟩
  have v0 : ∀ i, 0 < v i := fun i => by rw [hv]; exact div_pos (div_pos (hd i).1 (R i)) S0
  have hs : v 0 + v 1 + v 2 = 1 := by rw [hv, hv, hv, ← add_div, ← add_div, ← hS, div_self S0.ne']
  have own : ∀ i, 0 < d i - (1 - d i) * v i := fun i => by rw [hv]; exact coef (R i) hc (hd i).1 (R i) (mul_comm _ _).le
  have other : ∀ i j, v j < 1 → 0 < 1 - d i - (1 - d i) * v j := fun i j h => by linarith [mul_pos (R i) (sub_pos.2 h)]
  have v1 : v 0 < 1 ∧ v 1 < 1 ∧ v 2 < 1 := ⟨by linarith [v0 1, v0 2], by linarith [v0 0, v0 2], by linarith [v0 0, v0 1]⟩
  have key : ∀ (c : Fin 3 → ℝ) (r : ℝ), c 0 + c 1 + c 2 = r + 1 → 0 < c 0 - r * v 0 → 0 < c 1 - r * v 1 → 0 < c 2 - r * v 2 →
      ∃ t α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧ a + comb p c + t • comb p v = α • (a + p 0) + β • (a + p 1) + γ • (a + p 2) := by
    intro c r h h0 h1 h2
    have hs' : c 0 - r * v 0 + (c 1 - r * v 1) + (c 2 - r * v 2) = 1 := by linear_combination h - r * hs
    refine ⟨-r, _, _, _, h0, h1, h2, hs', ?_⟩
    have : (1 : ℝ) • a = (c 0 - r * v 0 + (c 1 - r * v 1) + (c 2 - r * v 2)) • a := by rw [hs']
    rw [one_smul] at this
    nth_rewrite 1 [this]
    simp only [comb]; module
  have e0 : a + comb p (cs (dq d) 0) = a + p 0 := by simp [comb, cs0]
  have e1 : a + comb p (cs (dq d) 1) = a + p 1 := by simp [comb, cs1]
  have e2 : a + comb p (cs (dq d) 2) = a + p 2 := by simp [comb, cs2]
  have m : ∀ i, a + comb p (cs (dq d) i) ∈ solid a p d := fun i => by rw [solid_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine triangularShadowLocally _ (Minimality.TriangularShadow.hasTriangularShadow_of_weights (u := comb p v) (a := a + p 0) (b := a + p 1) (c := a + p 2) (e0 ▸ m 0) (e1 ▸ m 1) (e2 ▸ m 2) ?_ ?_)
  · have : Minimality.det3 (a + p 1 - (a + p 0)) (a + p 2 - (a + p 0)) (comb p v) = (v 0 + v 1 + v 2) * det3 (p 0) (p 1) (p 2) := by
      rw [← det_eq]; simp only [comb, det3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [this, hs, one_mul]; exact hD
  · intro y hy n0 n1 n2
    rw [solid_eq] at hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    revert i
    refine forall_seven ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun _ h _ _ => absurd e0 h
    · exact fun _ _ h _ => absurd e1 h
    · exact fun _ _ _ h => absurd e2 h
    · exact fun _ _ _ _ => key (dq d 0) (1 - d 0) (show d 0 + (1 - d 0) + (1 - d 0) = _ by ring) (own 0) (other 0 1 v1.2.1) (other 0 2 v1.2.2)
    · exact fun _ _ _ _ => key (dq d 1) (1 - d 1) (show 1 - d 1 + d 1 + (1 - d 1) = _ by ring) (other 1 0 v1.1) (own 1) (other 1 2 v1.2.2)
    · exact fun _ _ _ _ => key (dq d 2) (1 - d 2) (show 1 - d 2 + (1 - d 2) + d 2 = _ by ring) (other 2 0 v1.1) (other 2 1 v1.2.1) (own 2)
    · exact fun _ _ _ _ => key ![0, 0, 0] (-1) (by simp) (by simpa using v0 0) (by simpa using v0 1) (by simpa using v0 2)

/-- The first order is good. -/
theorem of_order (a : ℝ³) {p : Fin 3 → ℝ³} {d : Fin 3 → ℝ} (hp : ∀ i, p i ≠ 0) (h : ∀ i j, i ≠ j → ⟪p i, p j⟫ = 0) (hd : ∀ i, 0 < d i ∧ d i < 1) (hs : d 0 / (1 - d 0) + d 1 / (1 - d 1) + d 2 / (1 - d 2) ≤ 1)
    (G : GoodOrder (fun i => d i / (1 - d i)) (fun i => ⟪p i, p i⟫) 0 1 2) : IsLocallyRupert (solid a p d) := by
  have R : ∀ i, 0 < 1 - d i := fun i => sub_pos.2 (hd i).2
  have W : ∀ i, 0 < ⟪p i, p i⟫ := fun i => real_inner_self_pos.2 (hp i)
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ℝ, ∀ i, c i = d i / (1 - d i) := ⟨_, fun _ => rfl⟩
  have e : ∀ i, c i * (1 - d i) = d i := fun i => by rw [hc, div_mul_cancel₀ _ (R i).ne']
  have c0 : ∀ i, 0 < c i := fun i => by rw [hc]; exact div_pos (hd i).1 (R i)
  obtain ⟨g1, g2, g3⟩ := G
  simp only [← hc] at hs g1 g2 g3
  have half : ∀ i, c i < 1 → d i < 1 / 2 := fun i hi => by linarith [mul_lt_mul_of_pos_right hi (R i), e i]
  obtain ⟨t, t0, t1, t2, t3, t4⟩ := exists_view (c0 0) (c0 1) (by linarith [c0 2]) (W 1) g1 g2 g3
  -- `r s = W 1`, `t s = W 0`
  have s0 : 0 < ⟪p 0, p 0⟫ / t := div_pos (W 0) t0
  have ts : t * (⟪p 0, p 0⟫ / t) = ⟪p 0, p 0⟫ := mul_div_cancel₀ _ t0.ne'
  have rs : ⟪p 1, p 1⟫ / (⟪p 0, p 0⟫ / t) * (⟪p 0, p 0⟫ / t) = ⟪p 1, p 1⟫ := div_mul_cancel₀ _ s0.ne'
  have r1 : ⟪p 1, p 1⟫ / (⟪p 0, p 0⟫ / t) < 1 := by rw [div_lt_one s0, lt_div_iff₀ t0]; linarith
  have H : Slides (dq d) t (⟪p 1, p 1⟫ / (⟪p 0, p 0⟫ / t)) (⟪p 0, p 0⟫ / t) ⟪p 2, p 2⟫ := by
    refine slides (hd 0).1 (hd 1).1 (hd 2).1 (half 0 (by linarith [c0 1, c0 2])) (half 1 (by linarith [c0 0, c0 2])) (half 2 (by linarith [c0 0, c0 1])) t0 (div_pos (W 1) s0) r1 s0 (W 2) ?_ ?_ ?_
    · linear_combination mul_lt_mul_of_pos_right t1 (R 1) - (1 + t) * e 1
    · linear_combination mul_lt_mul_of_pos_right t4 (R 0) - (1 + t) * e 0
    · rw [rs]
      linear_combination mul_lt_mul_of_pos_right t2 (R 1) - (⟪p 1, p 1⟫ + ⟪p 2, p 2⟫) * e 1
  rw [solid_eq]
  exact (of_slides' a H ⟨ts.symm, rs.symm, rfl, h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)⟩).self

theorem _root_.MinimalityExtra.pointsOnThreeDiagonalsOfBoxLocally : PointsOnThreeDiagonalsOfBoxLocally := by
  intro a p d hp h hd
  change IsLocallyRupert (solid a p d)
  have W : ∀ i, 0 < ⟪p i, p i⟫ := fun i => real_inner_self_pos.2 (hp i)
  rcases lt_or_ge 1 (d 0 / (1 - d 0) + d 1 / (1 - d 1) + d 2 / (1 - d 2)) with hc | hc
  · exact triangle a (Perp.det_ne ⟨rfl, rfl, rfl, h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)⟩ (W 0) (W 1) (W 2)) hd hc
  obtain ⟨i, j, k, hij, hjk, hik, G⟩ := exists_order (c := fun i => d i / (1 - d i)) (W := fun i => ⟪p i, p i⟫) (fun i => div_pos (hd i).1 (sub_pos.2 (hd i).2)) W hc
  obtain ⟨e, h0, h1, h2⟩ := exists_perm i j k hij hjk hik
  rw [← solid_perm a p d e]
  refine of_order a (fun i => hp (e i)) (fun i j hij => h _ _ (e.injective.ne hij)) (fun i => hd (e i)) ?_ ?_
  · have := Equiv.sum_comp e fun i => d i / (1 - d i)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
    exact this.trans_le hc
  · obtain ⟨g1, g2, g3⟩ := G
    subst h0 h1 h2
    exact ⟨g1, g2, g3⟩

end MinimalityExtra.RightAngledTip
