module

public import MinimalityExtra.TricappedParallelFaceForms
public import Mathlib.Tactic.LinearCombination

/-!
# The two polynomials are positive

* `endBody_pos`: the polynomial of the two ends of the range `q ≤ x ≤ 1`.
* `mainBody_pos`: the polynomial of the range `x ≤ q`. Its proof first takes away three squares.

The coefficients are checked by the kernel; the definitions are in the previous file.
-/

@[expose] public section

namespace Minimality.ParallelFace

open Minimality.OneClose.Positive Minimality.OneClose.Positive.Coeffs

/-- `endForm` with `V = R₀ = 1` in the nested coefficient lists. -/
def endL (z : Bool) : R5 :=
  endForm z (C (C (C (C (C 1))))) (X (C (C (C (C 1))))) (C (X (C (C (C 1))))) (C (C (X (C (C 1))))) (C (C (C (X (C 1)))))
    (C (C (C (C (C 1))))) (C (C (C (C (X 1)))))

theorem endL_pos (z : Bool) : pos5 (endL z) = true := by cases z <;> decide +kernel

theorem mainL_high : (mainL.l.drop 3).all pos5 = true := by decide +kernel

theorem mainL_pos : pos6 mainL = true := by
  rw [pos6, ← List.take_append_drop 3 mainL.l, List.all_append, mainL_low, mainL_high, Bool.and_self]

theorem intHom : IsHom (fun a : ℤ => (a : ℝ)) :=
  ⟨Int.cast_zero, fun a b => Int.cast_add a b, fun a => Int.cast_neg a, fun a b => Int.cast_mul a b⟩

theorem subHom {α : Type} [Add α] [Neg α] [Mul α] [Zero α] {e : α → ℝ} (h : IsHom e) (x : ℝ) (a b : Coeffs α) :
    ev e x (a - b) = ev e x a - ev e x b := by
  change ev e x (a + -b) = _
  rw [(isHom h x).add, (isHom h x).neg, sub_eq_add_neg]

theorem endForm_nonneg (z : Bool) {B D0 G0 I0 y : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D0) (hG : 0 ≤ G0) (hI : 0 ≤ I0) (hy : 0 ≤ y) :
    0 ≤ endForm z 1 B D0 G0 I0 1 y := by
  have H1 := isHom intHom y
  have H2 := isHom H1 I0
  have H3 := isHom H2 G0
  have H4 := isHom H3 D0
  have H5 := isHom H4 B
  have N1 : ∀ p, pos1 p = true → 0 ≤ ev (fun a : ℤ => (a : ℝ)) y p := fun p hp =>
    ev_nonneg y (fun a ha => Int.cast_nonneg (of_decide_eq_true ha)) hy p hp
  have N2 := fun p (hp : pos2 p = true) => ev_nonneg I0 N1 hI p hp
  have N3 := fun p (hp : pos3 p = true) => ev_nonneg G0 N2 hG p hp
  have N4 := fun p (hp : pos4 p = true) => ev_nonneg D0 N3 hD p hp
  have N5 := ev_nonneg B N4 hB (endL z) (endL_pos z)
  refine N5.trans_eq ?_
  unfold endL
  rw [map_endForm _ H5.add (subHom H4 B) H5.mul]
  simp only [ev_C, ev_X, intHom, H1, H2, H3, H4, Int.cast_one]

theorem mainForm_nonneg {B D0 G0 Z0 I0 y : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D0) (hG : 0 ≤ G0) (hZ : 0 ≤ Z0) (hI : 0 ≤ I0)
    (hy : 0 ≤ y) : 0 ≤ mainForm 1 B D0 G0 Z0 I0 1 y := by
  have H1 := isHom intHom B
  have H2 := isHom H1 D0
  have H3 := isHom H2 G0
  have H4 := isHom H3 Z0
  have H5 := isHom H4 I0
  have H6 := isHom H5 y
  have N1 : ∀ p, pos1 p = true → 0 ≤ ev (fun a : ℤ => (a : ℝ)) B p := fun p hp =>
    ev_nonneg B (fun a ha => Int.cast_nonneg (of_decide_eq_true ha)) hB p hp
  have N2 := fun p (hp : pos2 p = true) => ev_nonneg D0 N1 hD p hp
  have N3 := fun p (hp : pos3 p = true) => ev_nonneg G0 N2 hG p hp
  have N4 := fun p (hp : pos4 p = true) => ev_nonneg Z0 N3 hZ p hp
  have N5 := fun p (hp : pos5 p = true) => ev_nonneg I0 N4 hI p hp
  have N6 := ev_nonneg y N5 hy mainL mainL_pos
  refine N6.trans_eq ?_
  unfold mainL
  rw [map_mainForm _ H6.add (subHom H5 y) H6.mul]
  simp only [ev_C, ev_X, intHom, H1, H2, H3, H4, H5, Int.cast_one]

theorem endBody_hom (k m a R u t q p s r c x : ℝ) :
    endBody (k * a) (m * R) (k * u) (k * t) (k * q) (k * p) (k * s) (m * r) (k * m * c) (k * x) =
      k ^ 5 * m ^ 2 * endBody a R u t q p s r c x := by
  simp only [endBody]; ring

theorem mainBody_hom (k m a R u t x q p s r c v : ℝ) :
    mainBody (k * a) (m * R) (k * u) (k * t) (k * x) (k * q) (k * p) (k * s) (m * r) (k * m * c) (k * v) =
      k ^ 7 * m ^ 3 * mainBody a R u t x q p s r c v := by
  simp only [mainBody]; ring

/-- The polynomial of the two ends is positive, at `x = q` and at `x = 1`. -/
theorem endBody_pos {u v t q p s r c x : ℝ} (v0 : 0 < v) (vu : v ≤ u) (ut : u ≤ t) (tq : t ≤ q) (q1 : q ≤ 1) (r0 : 0 ≤ r)
    (r1 : r < 1) (ep : p = 1 - v) (es : s = 1 - u) (ec : c = u + s * r) (ex : x = q ∨ x = 1) :
    0 < endBody 1 1 u t q p s r c x := by
  obtain ⟨z, hz⟩ : ∃ z : Bool, x = cond z 1 q := by
    rcases ex with h | h
    exacts [⟨false, h⟩, ⟨true, h⟩]
  obtain ⟨k, hk, k0⟩ : ∃ k : ℝ, k * v = 1 ∧ 0 < k := ⟨v⁻¹, inv_mul_cancel₀ v0.ne', inv_pos.2 v0⟩
  obtain ⟨m, hm, m0⟩ : ∃ m : ℝ, m * (1 - r) = 1 ∧ 0 < m :=
    ⟨(1 - r)⁻¹, inv_mul_cancel₀ (sub_pos.2 r1).ne', inv_pos.2 (sub_pos.2 r1)⟩
  have N := endForm_nonneg z (B := k * (u - v)) (D0 := k * (t - u)) (G0 := k * (q - t)) (I0 := k * (1 - q)) (y := m * r)
    (mul_nonneg k0.le (by linarith)) (mul_nonneg k0.le (by linarith)) (mul_nonneg k0.le (by linarith))
    (mul_nonneg k0.le (by linarith)) (mul_nonneg m0.le r0)
  have e1 : 1 + k * (u - v) = k * u := by linear_combination -hk
  have e2 : k * u + k * (t - u) = k * t := by ring
  have e3 : k * t + k * (q - t) = k * q := by ring
  have e4 : k * q + k * (1 - q) = k * 1 := by ring
  have e5 : 1 + m * r = m * 1 := by linear_combination -hm
  have e6 : k * 1 - k * u = k * s := by rw [es]; ring
  have e7 : k * 1 - 1 = k * p := by rw [ep]; linear_combination hk
  have e8 : k * u * (m * 1) + k * s * (m * r) = k * m * c := by rw [ec]; ring
  have e9 : cond z (k * 1) (k * q) = k * x := by rw [hz]; cases z <;> rfl
  simp only [endForm, e1, e2, e3, e4, e5, e6, e7, e8, e9] at N
  rw [endBody_hom] at N
  refine pos_of_mul_pos_right (a := k ^ 5 * m ^ 2) ?_ (by positivity)
  linarith

theorem squares_nonneg {B D0 Z0 r : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D0) (hZ : 0 ≤ Z0) (hr : 0 ≤ r) : 0 ≤ squares 1 B D0 Z0 r := by
  have a := mul_self_nonneg (Z0 - (B + B))
  have b := mul_self_nonneg (Z0 - B)
  simp only [squares, times]
  positivity

/-- The polynomial of the range `x ≤ q` is positive. -/
theorem mainBody_pos {u v t x q p s r c : ℝ} (v0 : 0 < v) (vu : v ≤ u) (ut : u ≤ t) (tx : t ≤ x) (xq : x ≤ q) (q1 : q ≤ 1)
    (r0 : 0 < r) (r1 : r < 1) (ep : p = 1 - v) (es : s = 1 - u) (ec : c = u + s * r) : 0 < mainBody 1 1 u t x q p s r c v := by
  obtain ⟨k, hk, k0⟩ : ∃ k : ℝ, k * v = 1 ∧ 0 < k := ⟨v⁻¹, inv_mul_cancel₀ v0.ne', inv_pos.2 v0⟩
  obtain ⟨m, hm, m0⟩ : ∃ m : ℝ, m * (1 - r) = 1 ∧ 0 < m :=
    ⟨(1 - r)⁻¹, inv_mul_cancel₀ (sub_pos.2 r1).ne', inv_pos.2 (sub_pos.2 r1)⟩
  have B0 : 0 ≤ k * (u - v) := mul_nonneg k0.le (by linarith)
  have D0 : 0 ≤ k * (t - u) := mul_nonneg k0.le (by linarith)
  have Z0 : 0 ≤ k * (q - x) := mul_nonneg k0.le (by linarith)
  have y0 : 0 < m * r := mul_pos m0 r0
  have N := mainForm_nonneg (B := k * (u - v)) (D0 := k * (t - u)) (G0 := k * (x - t)) (Z0 := k * (q - x)) (I0 := k * (1 - q))
    (y := m * r) B0 D0 (mul_nonneg k0.le (by linarith)) Z0 (mul_nonneg k0.le (by linarith)) y0.le
  have S := squares_nonneg B0 D0 Z0 y0.le
  have e1 : 1 + k * (u - v) = k * u := by linear_combination -hk
  have e2 : k * u + k * (t - u) = k * t := by ring
  have e3 : k * t + k * (x - t) = k * x := by ring
  have e4 : k * x + k * (q - x) = k * q := by ring
  have e4' : k * q + k * (1 - q) = k * 1 := by ring
  have e5 : 1 + m * r = m * 1 := by linear_combination -hm
  have e6 : k * 1 - k * u = k * s := by rw [es]; ring
  have e7 : k * 1 - 1 = k * p := by rw [ep]; linear_combination hk
  have e8 : k * u * (m * 1) + k * s * (m * r) = k * m * c := by rw [ec]; ring
  simp only [mainForm, e1, e2, e3, e4, e4', e5, e6, e7, e8, times] at N
  have hkv : mainBody (k * 1) (m * 1) (k * u) (k * t) (k * x) (k * q) (k * p) (k * s) (m * r) (k * m * c) 1 =
      k ^ 7 * m ^ 3 * mainBody 1 1 u t x q p s r c v := by rw [← hk, mainBody_hom]
  rw [hkv] at N
  refine pos_of_mul_pos_right (a := k ^ 7 * m ^ 3) ?_ (by positivity)
  have : (0:ℝ) < 1 * 1 * 1 * 1 * 1 * 1 * 1 * 1 * 1 * (m * r) := by linarith
  linarith

end Minimality.ParallelFace
