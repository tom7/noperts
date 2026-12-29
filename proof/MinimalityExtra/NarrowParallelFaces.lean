module

public import MinimalityExtra
public import EuclideanSpaceNotation
public import MinimalityExtra.FiveWrongOrders
public import MinimalityExtra.TwoMirrorLabels
public import MinimalityExtra.EdgeShadowRules
public import MinimalityExtra.PentagonAlongAnApexEdge
public import MinimalityExtra.TwoOutlinesAtAnEdge
public import MinimalityExtra.EdgeShadow

@[expose] public section

open scoped RealInnerProductSpace
open Finset MinimalityExtra
open MinimalityExtra.FiveWrongOrders (pt Loc side_of)
open Minimality.TricappedViews (on off)
open MinimalityExtra.EdgeViewOfABipyramid (rename)

/-!
# Two parallel faces of a bipyramid over a pentagon: the narrow case

Proof of `narrow_case`. `Chart`: the coordinates with the origin `3`; the ten faces are explicit linear forms. Without an outline
`0 5 2 6` one has `c ≤ 1 - J b` (`Chart.cJb`). If no view has the outline `3 5 0 6` either, two mirror labels apply
(`Chart.twoLabels`). Otherwise one of four theorems applies (`Chart.caseI` to `Chart.caseIV`).
-/

namespace MinimalityExtra.NarrowParallelFaces

variable {y : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {G : ℝ³} {J c k d f b m : ℝ}

/-! ### Coordinates with the origin `3` -/

private theorem pt_congr {a b c a' b' c' : ℝ} (h1 : a = a') (h2 : b = b') (h3 : c = c') : pt y a b c = pt y a' b' c' := by rw [h1, h2, h3]

private theorem pt_add (a b c a' b' c' : ℝ) : pt y a b c + pt y a' b' c' = pt y (a + a') (b + b') (c + c') := by
  simp only [pt]; module

private theorem pt_sub (a b c a' b' c' : ℝ) : pt y a b c - pt y a' b' c' = pt y (a - a') (b - b') (c - c') := by
  simp only [pt]; module

private theorem pt_smul (r a b c : ℝ) : r • pt y a b c = pt y (r * a) (r * b) (r * c) := by
  simp only [pt]; module

private theorem det_pt (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) : det3 (pt y a1 a2 a3) (pt y b1 b2 b3) (pt y c1 c2 c3) =
    (a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)) * det3 (y 5 - y 3) (y 4 - y 3) (y 6 - y 3) := by
  simp only [pt, det3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring

private theorem inner_pt (G : ℝ³) (a b c : ℝ) : ⟪G, pt y a b c⟫ = a * ⟪G, y 5 - y 3⟫ + b * ⟪G, y 4 - y 3⟫ + c * ⟪G, y 6 - y 3⟫ := by
  simp only [pt, inner_add_right, real_inner_smul_right]

/-- The chart of the narrow case. -/
structure Chart (y : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (J c k d f b m : ℝ) : Prop where
  a0 : IsOuterNormal y {0, 1, 5} (U 0)
  a1 : IsOuterNormal y {1, 2, 5} (U 1)
  a2 : IsOuterNormal y {2, 3, 5} (U 2)
  a3 : IsOuterNormal y {3, 4, 5} (U 3)
  a4 : IsOuterNormal y {0, 4, 5} (U 4)
  b0 : IsOuterNormal y {0, 1, 6} (V 0)
  b1 : IsOuterNormal y {1, 2, 6} (V 1)
  b2 : IsOuterNormal y {2, 3, 6} (V 2)
  b3 : IsOuterNormal y {3, 4, 6} (V 3)
  b4 : IsOuterNormal y {0, 4, 6} (V 4)
  v0 : y 0 - y 3 = pt y J c k
  v1 : y 1 - y 3 = pt y 1 (-d) f
  v2 : y 2 - y 3 = pt y 1 (-b) m
  det : det3 (y 5 - y 3) (y 4 - y 3) (y 6 - y 3) ≠ 0
  J0 : 0 < J
  J1 : J < 1
  c0 : 0 < c
  k0 : 0 < k
  d0 : 0 < d
  db : d < b
  df : d < f
  m0 : 0 < m
  mb : m < b
  mf : m < f
  s : 1 - J - k + J * f < 0
  t : (b - d) * k + (1 - J - c) * (f - m) < 0

variable (C : Chart y U V J c k d f b m)
include C

private theorem Chart.p0 : y 0 = y 3 + pt y J c k := by rw [← C.v0]; abel
private theorem Chart.p1 : y 1 = y 3 + pt y 1 (-d) f := by rw [← C.v1]; abel
private theorem Chart.p2 : y 2 = y 3 + pt y 1 (-b) m := by rw [← C.v2]; abel
omit C in
private theorem Chart.p3 (_C : Chart y U V J c k d f b m) : y 3 = y 3 + pt y 0 0 0 := by simp [pt]
omit C in
private theorem Chart.p4 (_C : Chart y U V J c k d f b m) : y 4 = y 3 + pt y 0 1 0 := by simp [pt]
omit C in
private theorem Chart.p5 (_C : Chart y U V J c k d f b m) : y 5 = y 3 + pt y 1 0 0 := by simp [pt]
omit C in
private theorem Chart.p6 (_C : Chart y U V J c k d f b m) : y 6 = y 3 + pt y 0 0 1 := by simp [pt]

omit C in
private theorem Chart.diff (_C : Chart y U V J c k d f b m) {i j : Fin 7} {a b c a' b' c' x1 x2 x3 : ℝ} (hi : y i = y 3 + pt y a b c) (hj : y j = y 3 + pt y a' b' c')
    (h1 : a - a' = x1) (h2 : b - b' = x2) (h3 : c - c' = x3) : y i - y j = pt y x1 x2 x3 := by
  rw [hi, hj, add_sub_add_left_eq_sub, pt_sub, h1, h2, h3]

private theorem Chart.g : 0 < J + c - 1 := by
  have := C.t; have := mul_pos (sub_pos.2 C.db) C.k0
  have h : 0 < (J + c - 1) * (f - m) := by linarith
  exact pos_of_mul_pos_left h (sub_pos.2 C.mf).le

private theorem Chart.e : 0 < c + J * d := add_pos C.c0 (mul_pos C.J0 C.d0)

private theorem Chart.bfdm : 0 < b * f - d * m := by
  nlinarith only [mul_lt_mul_of_pos_left C.mf (C.d0.trans C.db), mul_lt_mul_of_pos_right C.db C.m0]

private theorem Chart.dkcf : 0 < d * k + c * f := add_pos (mul_pos C.d0 C.k0) (mul_pos C.c0 (C.d0.trans C.df))

/-! ### The ten faces -/

/-- The normal `G` is a positive multiple of the form `(A, B, C)` in the coordinates. -/
private def Form (y : Fin 7 → ℝ³) (G : ℝ³) (A B C : ℝ) : Prop := ∃ l : ℝ, 0 < l ∧ ∀ α β γ : ℝ, ⟪G, pt y α β γ⟫ = l * (A * α + B * β + C * γ)

omit C in
private theorem Form.of {A B C l : ℝ} (hl : 0 < l) (h1 : ⟪G, y 5 - y 3⟫ = l * A) (h2 : ⟪G, y 4 - y 3⟫ = l * B) (h3 : ⟪G, y 6 - y 3⟫ = l * C) :
    Form y G A B C := ⟨l, hl, fun α β γ => by rw [inner_pt, h1, h2, h3]; ring⟩

omit C in
private theorem Form.pos {A B C α β γ : ℝ} (h : Form y G A B C) (s : 0 < A * α + B * β + C * γ) : 0 < ⟪G, pt y α β γ⟫ := by
  obtain ⟨l, hl, h⟩ := h; rw [h]; exact mul_pos hl s

omit C in
private theorem Form.neg {A B C α β γ : ℝ} (h : Form y G A B C) (s : A * α + B * β + C * γ < 0) : ⟪G, pt y α β γ⟫ < 0 := by
  obtain ⟨l, hl, h⟩ := h; rw [h]; exact mul_neg_of_pos_of_neg hl s

omit C in
private theorem Form.zero {A B C α β γ : ℝ} (h : Form y G A B C) (s : A * α + B * β + C * γ = 0) : ⟪G, pt y α β γ⟫ = 0 := by
  obtain ⟨l, _, h⟩ := h; rw [h, s, mul_zero]

omit C in
private theorem Chart.onf (_C : Chart y U V J c k d f b m) {t : Finset (Fin 7)} {a b c : ℝ} (h : IsOuterNormal y t G) (i j : Fin 7) (e : y i - y j = pt y a b c)
    (hi : i ∈ t := by decide) (hj : j ∈ t := by decide) : a * ⟪G, y 5 - y 3⟫ + b * ⟪G, y 4 - y 3⟫ + c * ⟪G, y 6 - y 3⟫ = 0 := by
  rw [← inner_pt, ← e]; exact on h i j hi hj

omit C in
private theorem Chart.offf (_C : Chart y U V J c k d f b m) {t : Finset (Fin 7)} {a b c : ℝ} (h : IsOuterNormal y t G) (i j : Fin 7) (e : y i - y j = pt y a b c)
    (hi : i ∉ t := by decide) (hj : j ∈ t := by decide) : a * ⟪G, y 5 - y 3⟫ + b * ⟪G, y 4 - y 3⟫ + c * ⟪G, y 6 - y 3⟫ < 0 := by
  rw [← inner_pt, ← e]; exact off h i j hi hj

private theorem Chart.U0 : Form y (U 0) (d * k + c * f) (f * (1 - J)) (d * (1 - J)) := by
  have h0 := C.onf C.a0 0 5 (C.diff C.p0 C.p5 (x1 := J - 1) (x2 := c) (x3 := k) rfl (by ring) (by ring))
  have h1 := C.onf C.a0 1 5 (C.diff C.p1 C.p5 (x1 := 0) (x2 := -d) (x3 := f) (by ring) (by ring) (by ring))
  have h2 := C.offf C.a0 3 5 (C.diff C.p3 C.p5 (x1 := -1) (x2 := 0) (x3 := 0) (by ring) (by ring) (by ring))
  have := C.dkcf.ne'
  refine Form.of (l := ⟪U 0, y 5 - y 3⟫ / (d * k + c * f)) (div_pos (by linarith) C.dkcf) (by field_simp) ?_ ?_ <;> field_simp
  · linear_combination f * h0 - k * h1
  · linear_combination d * h0 + c * h1

private theorem Chart.U1 : Form y (U 1) 1 0 0 := by
  have h0 := C.onf C.a1 1 5 (C.diff C.p1 C.p5 (x1 := 0) (x2 := -d) (x3 := f) (by ring) (by ring) (by ring))
  have h1 := C.onf C.a1 2 5 (C.diff C.p2 C.p5 (x1 := 0) (x2 := -b) (x3 := m) (by ring) (by ring) (by ring))
  have h2 := C.offf C.a1 3 5 (C.diff C.p3 C.p5 (x1 := -1) (x2 := 0) (x3 := 0) (by ring) (by ring) (by ring))
  have e1 : (b * f - d * m) * ⟪U 1, y 4 - y 3⟫ = 0 := by linear_combination m * h0 - f * h1
  have e2 : (b * f - d * m) * ⟪U 1, y 6 - y 3⟫ = 0 := by linear_combination b * h0 - d * h1
  have z1 := (mul_eq_zero.1 e1).resolve_left C.bfdm.ne'
  have z2 := (mul_eq_zero.1 e2).resolve_left C.bfdm.ne'
  exact Form.of (l := ⟪U 1, y 5 - y 3⟫) (by linarith) (by ring) (by rw [z1]; ring) (by rw [z2]; ring)

private theorem Chart.U2 : Form y (U 2) 0 (-m) (-b) := by
  have h0 := C.onf C.a2 5 3 (C.diff C.p5 C.p3 (x1 := 1) (x2 := 0) (x3 := 0) (by ring) (by ring) (by ring))
  have h1 := C.onf C.a2 2 3 (C.diff C.p2 C.p3 (x1 := 1) (x2 := -b) (x3 := m) (by ring) (by ring) (by ring))
  have h2 := C.offf C.a2 4 3 (C.diff C.p4 C.p3 (x1 := 0) (x2 := 1) (x3 := 0) (by ring) (by ring) (by ring))
  have := C.m0.ne'
  refine Form.of (l := -⟪U 2, y 4 - y 3⟫ / m) (div_pos (by linarith) C.m0) (by linarith) (by field_simp) ?_
  field_simp
  linear_combination h1 - h0

private theorem Chart.U3 : Form y (U 3) 0 0 (-1) := by
  have h0 := C.onf C.a3 5 3 (C.diff C.p5 C.p3 (x1 := 1) (x2 := 0) (x3 := 0) (by ring) (by ring) (by ring))
  have h1 := C.onf C.a3 4 3 (C.diff C.p4 C.p3 (x1 := 0) (x2 := 1) (x3 := 0) (by ring) (by ring) (by ring))
  have h2 := C.offf C.a3 6 3 (C.diff C.p6 C.p3 (x1 := 0) (x2 := 0) (x3 := 1) (by ring) (by ring) (by ring))
  exact Form.of (l := -⟪U 3, y 6 - y 3⟫) (by linarith) (by linarith) (by linarith) (by ring)

private theorem Chart.U4 : Form y (U 4) k k (-(J + c - 1)) := by
  have h0 := C.onf C.a4 5 4 (C.diff C.p5 C.p4 (x1 := 1) (x2 := -1) (x3 := 0) (by ring) (by ring) (by ring))
  have h1 := C.onf C.a4 0 4 (C.diff C.p0 C.p4 (x1 := J) (x2 := c - 1) (x3 := k) (by ring) (by ring) (by ring))
  have h2 := C.offf C.a4 3 4 (C.diff C.p3 C.p4 (x1 := 0) (x2 := -1) (x3 := 0) (by ring) (by ring) (by ring))
  have := C.k0.ne'
  refine Form.of (l := ⟪U 4, y 4 - y 3⟫ / k) (div_pos (by linarith) C.k0) ?_ (by field_simp) ?_ <;> field_simp
  · linear_combination h0
  · linear_combination h1 - J * h0

private theorem Chart.V0 : Form y (V 0) ((c + J * d) * (1 - f) + d * (1 - J - k + J * f)) (1 - J - k + J * f) (c + J * d) := by
  have h0 := C.onf C.b0 0 6 (C.diff C.p0 C.p6 (x1 := J) (x2 := c) (x3 := k - 1) (by ring) (by ring) (by ring))
  have h1 := C.onf C.b0 1 6 (C.diff C.p1 C.p6 (x1 := 1) (x2 := -d) (x3 := f - 1) (by ring) (by ring) (by ring))
  have h2 := C.offf C.b0 3 6 (C.diff C.p3 C.p6 (x1 := 0) (x2 := 0) (x3 := -1) (by ring) (by ring) (by ring))
  have := C.e.ne'
  refine Form.of (l := ⟪V 0, y 6 - y 3⟫ / (c + J * d)) (div_pos (by linarith) C.e) ?_ ?_ (by field_simp) <;> field_simp
  · linear_combination d * h0 + c * h1
  · linear_combination h0 - J * h1

private theorem Chart.V1 : Form y (V 1) ((b - d) * (1 - f) - d * (f - m)) (-(f - m)) (b - d) := by
  have h0 := C.onf C.b1 1 6 (C.diff C.p1 C.p6 (x1 := 1) (x2 := -d) (x3 := f - 1) (by ring) (by ring) (by ring))
  have h1 := C.onf C.b1 2 6 (C.diff C.p2 C.p6 (x1 := 1) (x2 := -b) (x3 := m - 1) (by ring) (by ring) (by ring))
  have h2 := C.offf C.b1 3 6 (C.diff C.p3 C.p6 (x1 := 0) (x2 := 0) (x3 := -1) (by ring) (by ring) (by ring))
  have l0 := sub_pos.2 C.db
  have := l0.ne'
  refine Form.of (l := ⟪V 1, y 6 - y 3⟫ / (b - d)) (div_pos (by linarith) l0) ?_ ?_ (by field_simp) <;> field_simp
  · linear_combination b * h0 - d * h1
  · linear_combination h0 - h1

private theorem Chart.V2 : Form y (V 2) (-b) (-1) 0 := by
  have h0 := C.onf C.b2 6 3 (C.diff C.p6 C.p3 (x1 := 0) (x2 := 0) (x3 := 1) (by ring) (by ring) (by ring))
  have h1 := C.onf C.b2 2 3 (C.diff C.p2 C.p3 (x1 := 1) (x2 := -b) (x3 := m) (by ring) (by ring) (by ring))
  have h2 := C.offf C.b2 4 3 (C.diff C.p4 C.p3 (x1 := 0) (x2 := 1) (x3 := 0) (by ring) (by ring) (by ring))
  have z : ⟪V 2, y 6 - y 3⟫ = 0 := by linarith
  rw [z] at h1
  exact Form.of (l := -⟪V 2, y 4 - y 3⟫) (by linarith) (by linear_combination h1) (by ring) (by rw [z]; ring)

private theorem Chart.V3 : Form y (V 3) (-1) 0 0 := by
  have h0 := C.onf C.b3 6 3 (C.diff C.p6 C.p3 (x1 := 0) (x2 := 0) (x3 := 1) (by ring) (by ring) (by ring))
  have h1 := C.onf C.b3 4 3 (C.diff C.p4 C.p3 (x1 := 0) (x2 := 1) (x3 := 0) (by ring) (by ring) (by ring))
  have h2 := C.offf C.b3 5 3 (C.diff C.p5 C.p3 (x1 := 1) (x2 := 0) (x3 := 0) (by ring) (by ring) (by ring))
  exact Form.of (l := -⟪V 3, y 5 - y 3⟫) (by linarith) (by ring) (by linarith) (by linarith)

private theorem Chart.V4 : Form y (V 4) (1 - c - k) J J := by
  have h0 := C.onf C.b4 6 4 (C.diff C.p6 C.p4 (x1 := 0) (x2 := -1) (x3 := 1) (by ring) (by ring) (by ring))
  have h1 := C.onf C.b4 0 4 (C.diff C.p0 C.p4 (x1 := J) (x2 := c - 1) (x3 := k) (by ring) (by ring) (by ring))
  have h2 := C.offf C.b4 3 4 (C.diff C.p3 C.p4 (x1 := 0) (x2 := -1) (x3 := 0) (by ring) (by ring) (by ring))
  have := C.J0.ne'
  refine Form.of (l := ⟪V 4, y 4 - y 3⟫ / J) (div_pos (by linarith) C.J0) ?_ (by field_simp) ?_ <;> field_simp
  · linear_combination h1 - k * h0
  · linear_combination h0

/-! ### The missing center at `1` -/

/-- The signs of a view from which the outline is `0 5 2 6`, near `5 - h 4 + (h - (1 - c - k) / J) 6`. -/
private theorem Chart.view1 (h1 : ℝ) (hm : h1 = d ∨ h1 = (1 - c) / J) (hd : d ≤ h1) (h0 : (1 - c) / J ≤ h1) (hb : h1 < b) : ∃ u, HasOutline y u ![0, 5, 2, 6] := by
  have J0 := C.J0; have g := C.g; have fm := sub_pos.2 C.mf; have db := sub_pos.2 C.db; have e := C.e
  have b0 : 0 < b := C.d0.trans C.db
  set I : ℝ := (1 - c - k) / J with hI
  have JI : J * I = 1 - c - k := by rw [hI]; field_simp
  have Jh : 1 - c ≤ J * h1 := by rw [div_le_iff₀ J0] at h0; linarith
  set r : ℝ := h1 - I with hr
  have rf : f < r := by
    have : J * f < J * r := by rw [hr, mul_sub, JI]; linarith [C.s, C.J1]
    exact lt_of_mul_lt_mul_left this J0.le
  have P0 : 0 < (d * k + c * f) * 1 + f * (1 - J) * -h1 + d * (1 - J) * r := by
    rcases hm with hm | hm
    · have e1 : (d * k + c * f) * 1 + f * (1 - J) * -h1 + d * (1 - J) * r = d * (1 - J) * (r - f) + (d * k + c * f) := by
        rw [hm]; ring
      rw [e1]
      exact add_pos (mul_pos (mul_pos C.d0 (sub_pos.2 C.J1)) (sub_pos.2 rf)) C.dkcf
    · have Jh1 : J * h1 = 1 - c := by rw [hm]; field_simp
      have e1 : J * ((d * k + c * f) * 1 + f * (1 - J) * -h1 + d * (1 - J) * r) = d * k + f * (J + c - 1) := by
        rw [hr]; linear_combination (-(f * (1 - J)) + d * (1 - J)) * Jh1 - d * (1 - J) * JI
      have : 0 < J * ((d * k + c * f) * 1 + f * (1 - J) * -h1 + d * (1 - J) * r) := by
        rw [e1]; exact add_pos (mul_pos C.d0 C.k0) (mul_pos (C.d0.trans C.df) g)
      exact pos_of_mul_pos_right this J0.le
  have Q0 : 0 < ((c + J * d) * (1 - f) + d * (1 - J - k + J * f)) * 1 + (1 - J - k + J * f) * -h1 + (c + J * d) * r := by
    have := mul_nonneg (sub_nonneg.2 hd) (neg_nonneg.2 C.s.le)
    nlinarith only [this, mul_pos e (show 0 < r - f + 1 by linarith)]
  have Q1 : 0 < ((b - d) * (1 - f) - d * (f - m)) * 1 + -(f - m) * -h1 + (b - d) * r := by
    have := mul_nonneg (sub_nonneg.2 hd) fm.le
    nlinarith only [this, mul_pos db (show 0 < r - f + 1 by linarith)]
  have N2 : 0 * 1 + -m * -h1 + -b * r < 0 := by
    nlinarith only [mul_lt_mul_of_pos_left hb C.m0, mul_lt_mul_of_pos_left (C.mf.trans rf) b0]
  have N4 : k * 1 + k * -h1 + -(J + c - 1) * r ≤ 0 := by
    have e1 : J * (k * 1 + k * -h1 + -(J + c - 1) * r) = -((J * h1 - (1 - c)) * (J + c + k - 1)) := by
      rw [hr]; linear_combination (J + c - 1) * JI
    have : J * (k * 1 + k * -h1 + -(J + c - 1) * r) ≤ 0 := by
      rw [e1, neg_nonpos]; exact mul_nonneg (by linarith) (by linarith [C.k0])
    exact nonpos_of_mul_nonpos_right this J0
  have V2 : -b * 1 + -1 * -h1 + 0 * r < 0 := by linarith
  have key : ∀ᶠ τ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < (d * k + c * f) * 1 + f * (1 - J) * -(h1 + 2 * τ) + d * (1 - J) * (r + τ) ∧
      0 < ((c + J * d) * (1 - f) + d * (1 - J - k + J * f)) * 1 + (1 - J - k + J * f) * -(h1 + 2 * τ) + (c + J * d) * (r + τ) ∧
      0 < ((b - d) * (1 - f) - d * (f - m)) * 1 + -(f - m) * -(h1 + 2 * τ) + (b - d) * (r + τ) ∧
      0 * 1 + -m * -(h1 + 2 * τ) + -b * (r + τ) < 0 ∧ -b * 1 + -1 * -(h1 + 2 * τ) + 0 * (r + τ) < 0 := by
    have P : ∀ F : ℝ → ℝ, Continuous F → 0 < F 0 → ∀ᶠ τ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < F τ := fun F hF h =>
      (hF.continuousAt.eventually_const_lt h).filter_mono nhdsWithin_le_nhds
    have N : ∀ F : ℝ → ℝ, Continuous F → F 0 < 0 → ∀ᶠ τ : ℝ in nhdsWithin 0 (Set.Ioi 0), F τ < 0 := fun F hF h =>
      (hF.continuousAt.eventually_lt_const h).filter_mono nhdsWithin_le_nhds
    refine (P _ (by fun_prop) ?_).and ((P _ (by fun_prop) ?_).and ((P _ (by fun_prop) ?_).and ((N _ (by fun_prop) ?_).and (N _ (by fun_prop) ?_)))) <;>
      simp only [mul_zero, add_zero] <;> assumption
  obtain ⟨τ, ⟨p0, q0, q1, n2, v2⟩, τ0⟩ := (key.and self_mem_nhdsWithin).exists
  replace τ0 : 0 < τ := τ0
  set u := pt y 1 (-(h1 + 2 * τ)) (r + τ) with hu
  have rτ : 0 < r + τ := by linarith [C.d0.trans C.df]
  have u1 : 0 < ⟪U 1, u⟫ := C.U1.pos (by linarith)
  have u3 : ⟪U 3, u⟫ < 0 := C.U3.neg (by linarith)
  have u4 : ⟪U 4, u⟫ < 0 := C.U4.neg (by
    have := mul_pos τ0 (show 0 < 2 * k + (J + c - 1) - k + k by linarith [C.k0])
    nlinarith only [N4, mul_pos τ0 C.k0, mul_pos τ0 g])
  have v3 : ⟪V 3, u⟫ < 0 := C.V3.neg (by linarith)
  have v4 : ⟪V 4, u⟫ < 0 := C.V4.neg (by
    have e4 : (1 - c - k) * 1 + J * -(h1 + 2 * τ) + J * (r + τ) = -(J * τ) := by rw [hr]; linear_combination -JI
    rw [e4]; exact neg_lt_zero.2 (mul_pos J0 τ0))
  have U0p : 0 < ⟪U 0, u⟫ := C.U0.pos p0
  have V0p : 0 < ⟪V 0, u⟫ := C.V0.pos q0
  have V1p : 0 < ⟪V 1, u⟫ := C.V1.pos q1
  have U2n : ⟪U 2, u⟫ < 0 := C.U2.neg n2
  have V2n : ⟪V 2, u⟫ < 0 := C.V2.neg v2
  have un : u ≠ 0 := fun h => by rw [h, inner_zero_right] at u1; exact lt_irrefl _ u1
  exact ⟨u, Minimality.QuadOutline.outline4 un (side_of 0 5 C.a0 C.a4 U0p u4) (side_of 5 2 C.a1 C.a2 u1 U2n)
    (side_of 2 6 C.b1 C.b2 V1p V2n) (side_of 6 0 C.b0 C.b4 V0p v4)⟩

/-- Without an outline `0 5 2 6`, `c ≤ 1 - J b`. -/
private theorem Chart.cJb (hB : ¬ ∃ u, HasOutline y u ![0, 5, 2, 6]) : c ≤ 1 - J * b := by
  by_contra h
  rw [not_le] at h
  refine hB (C.view1 (max d ((1 - c) / J)) (max_choice _ _) (le_max_left _ _) (le_max_right _ _) (max_lt C.db ?_))
  rw [div_lt_iff₀ C.J0]; linarith

/-! ### The reversed chart -/

/-- Reversing the pentagon and exchanging the apexes gives a chart again. -/
private theorem Chart.mir : Chart (fun i => y ((![0, 4, 3, 2, 1, 6, 5] : Fin 7 → Fin 7) i)) ![V 4, V 3, V 2, V 1, V 0] ![U 4, U 3, U 2, U 1, U 0]
    (1 - J) ((m * (c + J * b) + b * (k - 1 + J * (1 - m))) / (b * f - d * m))
    (((c + J * b) * (f - m) - (b - d) * (k - 1 + J * (1 - m))) / (b * f - d * m))
    ((b - m) / (b * f - d * m)) ((b - d + f - m) / (b * f - d * m)) (b / (b * f - d * m)) ((b - d) / (b * f - d * m)) := by
  have D := C.bfdm
  set Δ : ℝ := b * f - d * m with hΔ
  have D' := D.ne'
  clear_value Δ
  have J0 := C.J0; have J1 := C.J1; have c0 := C.c0; have m0 := C.m0
  have b0 : 0 < b := C.d0.trans C.db
  have K : 0 < k - 1 + J * (1 - m) := by
    have := mul_pos J0 (sub_pos.2 C.mf); nlinarith only [C.s, this]
  have c' : 0 < c + J * b := add_pos c0 (mul_pos J0 b0)
  have eq3 : (fun i => y ((![0, 4, 3, 2, 1, 6, 5] : Fin 7 → Fin 7) i)) 3 = y 2 := rfl
  have V5 : y 6 - y 2 = pt y (-1) b (1 - m) := C.diff C.p6 C.p2 (by ring) (by ring) (by ring)
  have V4' : y 1 - y 2 = pt y 0 (b - d) (f - m) := C.diff C.p1 C.p2 (by ring) (by ring) (by ring)
  have V6 : y 5 - y 2 = pt y 0 b (-m) := C.diff C.p5 C.p2 (by ring) (by ring) (by ring)
  refine ⟨rename C.b4 _ (by decide), rename C.b3 _ (by decide), rename C.b2 _ (by decide), rename C.b1 _ (by decide), rename C.b0 _ (by decide),
    rename C.a4 _ (by decide), rename C.a3 _ (by decide), rename C.a2 _ (by decide), rename C.a1 _ (by decide), rename C.a0 _ (by decide),
    ?_, ?_, ?_, ?_, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change y 0 - y 2 = (1 - J) • (y 6 - y 2) + _ • (y 1 - y 2) + _ • (y 5 - y 2)
    rw [C.diff C.p0 C.p2 (x1 := J - 1) (x2 := c + b) (x3 := k - m) rfl (by ring) rfl, V5, V4', V6]
    simp only [pt_smul, pt_add]
    refine pt_congr (by ring) ?_ ?_ <;> field_simp <;> simp only [hΔ] <;> ring
  · change y 4 - y 2 = (1 : ℝ) • (y 6 - y 2) + _ • (y 1 - y 2) + _ • (y 5 - y 2)
    rw [C.diff C.p4 C.p2 (x1 := -1) (x2 := b + 1) (x3 := -m) (by ring) (by ring) (by ring), V5, V4', V6]
    simp only [pt_smul, pt_add]
    refine pt_congr (by ring) ?_ ?_ <;> field_simp <;> simp only [hΔ] <;> ring
  · change y 3 - y 2 = (1 : ℝ) • (y 6 - y 2) + _ • (y 1 - y 2) + _ • (y 5 - y 2)
    rw [C.diff C.p3 C.p2 (x1 := -1) (x2 := b) (x3 := -m) (by ring) (by ring) (by ring), V5, V4', V6]
    simp only [pt_smul, pt_add]
    refine pt_congr (by ring) ?_ ?_ <;> field_simp <;> simp only [hΔ] <;> ring
  · change det3 (y 6 - y 2) (y 1 - y 2) (y 5 - y 2) ≠ 0
    rw [V5, V4', V6, det_pt]
    refine mul_ne_zero ?_ C.det
    have : (-1) * ((b - d) * -m - (f - m) * b) - b * (0 * -m - (f - m) * 0) + (1 - m) * (0 * b - (b - d) * 0) = Δ := by rw [hΔ]; ring
    rw [this]; exact D'
  · exact div_pos (add_pos (mul_pos m0 c') (mul_pos b0 K)) D
  · refine div_pos ?_ D
    have h1 : 0 < (1 - J + J * b) * (f - m) := mul_pos (by have := mul_pos J0 b0; linarith) (sub_pos.2 C.mf)
    have h2 : 0 ≤ (b - d) * (1 - J + J * m) := mul_nonneg (sub_pos.2 C.db).le (by have := mul_pos J0 m0; linarith)
    nlinarith only [C.t, h1, h2]
  · exact div_pos (sub_pos.2 C.mb) D
  · exact div_lt_div_of_pos_right (by linarith) D
  · exact div_lt_div_of_pos_right (by linarith [C.df]) D
  · exact div_pos (sub_pos.2 C.db) D
  · exact div_lt_div_of_pos_right (by linarith [C.d0]) D
  · exact div_lt_div_of_pos_right (by linarith [C.mf]) D
  · have e : 1 - (1 - J) - ((c + J * b) * (f - m) - (b - d) * (k - 1 + J * (1 - m))) / Δ + (1 - J) * ((b - d + f - m) / Δ)
        = ((b - d) * k + (1 - J - c) * (f - m)) / Δ := by field_simp; rw [hΔ]; ring
    rw [e]; exact div_neg_of_neg_of_pos C.t D
  · have e : (b / Δ - (b - m) / Δ) *
          (((c + J * b) * (f - m) - (b - d) * (k - 1 + J * (1 - m))) / Δ) +
        (1 - (1 - J) - (m * (c + J * b) + b * (k - 1 + J * (1 - m))) / Δ) *
          ((b - d + f - m) / Δ - (b - d) / Δ)
        = (1 - J - k + J * f) / Δ := by field_simp; rw [hΔ]; ring
    rw [e]; exact div_neg_of_neg_of_pos C.s D

omit C in
/-- An outline `0 5 2 6` of the reversed solid is an outline `3 5 0 6` of the solid. -/
private theorem Chart.mir_outline (_C : Chart y U V J c k d f b m) {u : ℝ³} (h : HasOutline (fun i => y ((![0, 4, 3, 2, 1, 6, 5] : Fin 7 → Fin 7) i)) u ![0, 5, 2, 6]) :
    HasOutline y u ![3, 5, 0, 6] := by
  have side : ∀ a b : Fin 7, Minimality.TricappedViews.Side (fun i => y ((![0, 4, 3, 2, 1, 6, 5] : Fin 7 → Fin 7) i)) u a b →
      Minimality.TricappedViews.Side y u ((![0, 4, 3, 2, 1, 6, 5] : Fin 7 → Fin 7) a) ((![0, 4, 3, 2, 1, 6, 5] : Fin 7 → Fin 7) b) := by
    rintro a b ⟨n, h1, h2, h3⟩
    have inv : ∀ j : Fin 7, (![0, 4, 3, 2, 1, 6, 5] : Fin 7 → Fin 7) ((![0, 4, 3, 2, 1, 6, 5] : Fin 7 → Fin 7) j) = j := by decide
    refine ⟨n, h1, h2, fun j ja jb => ?_⟩
    have := h3 ((![0, 4, 3, 2, 1, 6, 5] : Fin 7 → Fin 7) j) (fun e => ja (by rw [← e, inv])) (fun e => jb (by rw [← e, inv]))
    simpa only [inv] using this
  have W := MinimalityExtra.CentersOfABipyramid.cen_of h
  exact Minimality.QuadOutline.outline4 W.u0 (side 2 6 W.dq) (side 6 0 W.bq.symm) (side 0 5 W.bp) (side 5 2 W.dp.symm)

/-! ### No center at `4`: two mirror labels -/

private theorem Chart.twoLabels (hB : c ≤ 1 - J * b) (hE : k * b ≤ b * f - (c + d) * m) : Loc y := by
  have J0 := C.J0; have J1 := C.J1; have c0 := C.c0; have k0 := C.k0; have d0 := C.d0; have m0 := C.m0
  have b0 : 0 < b := d0.trans C.db
  have f0 : 0 < f := d0.trans C.df
  have g := C.g; have e := C.e; have t := C.t; have s := C.s; have D := C.bfdm
  have b1 : b < 1 := by
    have : J * b < J * 1 := by linarith
    exact lt_of_mul_lt_mul_left this J0.le
  have kf : k < f := by
    have : k * b < f * b := by
      have := mul_pos (add_pos c0 d0) m0; linarith
    exact lt_of_mul_lt_mul_right this b0.le
  have f1 : 1 < f := by
    have : 0 < (1 - J) * (f - 1) := by
      have e1 : (1 - J) * (f - 1) = (f - k) + (k - 1 - J * f + J) := by ring
      rw [e1]; linarith
    have := pos_of_mul_pos_right this (sub_pos.2 J1).le
    linarith
  have k1 : 1 < k := by
    have := mul_pos J0 (sub_pos.2 f1); nlinarith only [s, this]
  have fm := sub_pos.2 C.mf; have db := sub_pos.2 C.db; have df := sub_pos.2 C.df
  set D1 : ℝ := c * f + d * (J + k - 1) with hD1
  set D2 : ℝ := J + c + k - 1 with hD2
  set W : ℝ := (c + J * d) * (f - m) + (b - d) * (1 - J - k + J * f) with hW
  set n2 : ℝ := (f - m) * (1 - c - J * b) + (b - d) * (k + J * (1 - m)) with hn2
  set d2 : ℝ := (1 - b) * (f - m) + (b - d) * (1 - m) with hd2
  have D10 : 0 < D1 := by
    have := mul_pos c0 f0; have := mul_pos d0 (show 0 < J + k - 1 by linarith); linarith
  have D20 : 0 < D2 := by linarith
  have W0 : 0 < W := by
    have h := C.V0.neg (α := 1) (β := -b) (γ := m - 1) (by
      have h2 := off C.b0 2 6
      rw [C.diff C.p2 C.p6 (x1 := 1) (x2 := -b) (x3 := m - 1) (by ring) (by ring) (by ring)] at h2
      obtain ⟨l, l0, h⟩ := C.V0
      rw [h] at h2
      exact neg_of_mul_neg_right h2 l0.le)
    have h2 := off C.b0 2 6
    rw [C.diff C.p2 C.p6 (x1 := 1) (x2 := -b) (x3 := m - 1) (by ring) (by ring) (by ring)] at h2
    obtain ⟨l, l0, hf⟩ := C.V0
    rw [hf] at h2
    have h3 := neg_of_mul_neg_right h2 l0.le
    have : ((c + J * d) * (1 - f) + d * (1 - J - k + J * f)) * 1 + (1 - J - k + J * f) * -b + (c + J * d) * (m - 1) = -W := by
      rw [hW]; ring
    linarith
  have d20 : 0 < d2 := by
    have := mul_pos (sub_pos.2 b1) fm; have := mul_pos db (show 0 < 1 - m by linarith [C.mb]); linarith
  have n20 : 0 < n2 := by
    have := mul_nonneg fm.le (show 0 ≤ 1 - c - J * b by linarith)
    have := mul_pos db (add_pos k0 (mul_pos J0 (show 0 < 1 - m by linarith [C.mb]))); linarith
  have D1' := D10.ne'; have D2' := D20.ne'; have W' := W0.ne'; have d2' := d20.ne'; have k' := k0.ne'
  have f1' : f - 1 ≠ 0 := by linarith
  have K : 0 < k * (1 - d) - (J + c - 1) * (f - 1) := by
    have h1 : (J + c - 1) * (f - 1) ≤ J * (1 - b) * (f - 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : (1 - b) * (J * (f - 1)) < (1 - b) * k := mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left (show 1 - b ≤ 1 - d by linarith [C.db]) k0.le
    linarith
  have wu : k - 1 < f - 1 := by linarith
  refine Loc.of_comp (σ := ![4, 3, 2, 1, 0, 5, 6]) (by decide) ?_
  refine bipyramidWithTwoMirrorLabelsIsLocallyRupert _ ![U 3, U 2, U 1, U 0, U 4] ![V 3, V 2, V 1, V 0, V 4]
    (D1 / W) ((b * f - d * m) / W) ((1 - J) * (b * f - d * m) / W) ((J * d + c) / D1) (d / D1) ((c * f + d * k) / D1)
    ((J * d - J * f + J + c + k - 1) / D1) ((f - d) / D1) ((J * f + c * f + d * k - f) / D1) ((f - k) / (f - 1))
    (D2 / k) (1 / k) (J / k) ((J * m + b * k + c * m - m) / D2) ((b - m) / D2) ((J * b - J * m + D2) / D2)
    ((J * f + c * f + d * k - f) / D2) ((f - d) / D2) ((J * d - J * f + J + c + k - 1) / D2) (n2 / d2)
    (rename C.a3 _ (by decide)) (rename C.a2 _ (by decide)) (rename C.a1 _ (by decide)) (rename C.a0 _ (by decide)) (rename C.a4 _ (by decide))
    (rename C.b3 _ (by decide)) (rename C.b2 _ (by decide)) (rename C.b1 _ (by decide)) (rename C.b0 _ (by decide)) (rename C.b4 _ (by decide))
    ?_ ?_
  · refine ⟨?_, ?_, ?_, div_pos df D10, div_pos d0 D10, ?_, ?_, ?_, div_pos (by linarith) (by linarith), ?_, ?_, ?_, ?_⟩
    · change y 5 - y 1 = _ • (y 2 - y 1) + _ • (y 0 - y 1) - _ • (y 6 - y 1)
      rw [C.diff C.p5 C.p1 (x1 := 0) (x2 := d) (x3 := -f) (by ring) (by ring) (by ring),
        C.diff C.p2 C.p1 (x1 := 0) (x2 := d - b) (x3 := m - f) (by ring) (by ring) rfl,
        C.diff C.p0 C.p1 (x1 := J - 1) (x2 := c + d) (x3 := k - f) rfl (by ring) rfl,
        C.diff C.p6 C.p1 (x1 := -1) (x2 := d) (x3 := 1 - f) (by ring) (by ring) rfl]
      simp only [pt_smul, pt_add, pt_sub]
      refine pt_congr ?_ ?_ ?_ <;> field_simp <;> simp only [hW, hD1] <;> ring
    · change y 4 - y 1 = _ • (y 5 - y 1) + _ • (y 0 - y 1) + _ • (y 6 - y 1)
      rw [C.diff C.p4 C.p1 (x1 := -1) (x2 := 1 + d) (x3 := -f) (by ring) (by ring) (by ring),
        C.diff C.p5 C.p1 (x1 := 0) (x2 := d) (x3 := -f) (by ring) (by ring) (by ring),
        C.diff C.p0 C.p1 (x1 := J - 1) (x2 := c + d) (x3 := k - f) rfl (by ring) rfl,
        C.diff C.p6 C.p1 (x1 := -1) (x2 := d) (x3 := 1 - f) (by ring) (by ring) rfl]
      simp only [pt_smul, pt_add]
      refine pt_congr ?_ ?_ ?_ <;> field_simp <;> simp only [hD1] <;> ring
    · change y 3 - y 1 = _ • (y 5 - y 1) - _ • (y 0 - y 1) + _ • (y 6 - y 1)
      rw [C.diff C.p3 C.p1 (x1 := -1) (x2 := d) (x3 := -f) (by ring) (by ring) (by ring),
        C.diff C.p5 C.p1 (x1 := 0) (x2 := d) (x3 := -f) (by ring) (by ring) (by ring),
        C.diff C.p0 C.p1 (x1 := J - 1) (x2 := c + d) (x3 := k - f) rfl (by ring) rfl,
        C.diff C.p6 C.p1 (x1 := -1) (x2 := d) (x3 := 1 - f) (by ring) (by ring) rfl]
      simp only [pt_smul, pt_add, pt_sub]
      refine pt_congr ?_ ?_ ?_ <;> field_simp <;> simp only [hD1] <;> ring
    · exact div_lt_div_of_pos_right (by linarith) D10
    · rw [div_lt_one D10, hD1]
      have h1 := mul_lt_mul_of_pos_right (show 1 < c + J by linarith) (show 0 < f - 1 by linarith)
      have h2 : (1 - d) * (k - 1) ≤ 1 * (k - 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    · field_simp; simp only [hD1]; ring
    · have e1 : (1 - J) * (b * f - d * m) / W - (b * f - d * m) / W * ((f - k) / (f - 1))
          = (b * f - d * m) * (k - 1 + J - J * f) / (W * (f - 1)) := by field_simp; ring
      have : 0 < (b * f - d * m) * (k - 1 + J - J * f) / (W * (f - 1)) :=
        div_pos (mul_pos D (by linarith)) (mul_pos W0 (by linarith))
      linarith
    · have e1 : (1 - (J * d + c) / D1) * ((1 - J) * (b * f - d * m) / W) - (D1 / W - 1) * ((c * f + d * k) / D1)
          = (b * f - (c + d) * m - k * b) / W := by field_simp; simp only [hW, hD1]; ring
      have : 0 ≤ (b * f - (c + d) * m - k * b) / W := div_nonneg (by linarith) W0.le
      linarith
    · have e1 : (c * f + d * k) / D1 - 1 + (J * d + c) / D1 - (J * d + c) / D1 * ((1 - J) * (b * f - d * m) / W - D1 / W + 1)
          = (c + d - b * (1 - J)) / W := by field_simp; simp only [hW, hD1]; ring
      have : 0 ≤ (c + d - b * (1 - J)) / W := by
        refine div_nonneg ?_ W0.le
        have := mul_le_mul_of_nonneg_right b1.le (sub_pos.2 J1).le
        linarith
      linarith
    · have e1 : (J * d + c) / D1 + (c * f + d * k) / D1 - (d / D1 + 1) = c / D1 := by field_simp; simp only [hD1]; ring
      have := div_pos c0 D10
      linarith
  · refine ⟨?_, ?_, ?_, div_pos df D20, div_pos (sub_pos.2 C.mb) D20, ?_, ?_, ?_, div_pos n20 d20, ?_, ?_, ?_, ?_⟩
    · change y 6 - y 4 = _ • (y 3 - y 4) + _ • (y 0 - y 4) - _ • (y 5 - y 4)
      rw [C.diff C.p6 C.p4 (x1 := 0) (x2 := -1) (x3 := 1) (by ring) (by ring) (by ring),
        C.diff C.p3 C.p4 (x1 := 0) (x2 := -1) (x3 := 0) (by ring) (by ring) (by ring),
        C.diff C.p0 C.p4 (x1 := J) (x2 := c - 1) (x3 := k) (by ring) rfl (by ring),
        C.diff C.p5 C.p4 (x1 := 1) (x2 := -1) (x3 := 0) (by ring) (by ring) (by ring)]
      simp only [pt_smul, pt_add, pt_sub]
      refine pt_congr ?_ ?_ ?_ <;> field_simp <;> simp only [hD2] <;> ring
    · change y 1 - y 4 = _ • (y 6 - y 4) + _ • (y 0 - y 4) + _ • (y 5 - y 4)
      rw [C.diff C.p1 C.p4 (x1 := 1) (x2 := -d - 1) (x3 := f) (by ring) (by ring) (by ring),
        C.diff C.p6 C.p4 (x1 := 0) (x2 := -1) (x3 := 1) (by ring) (by ring) (by ring),
        C.diff C.p0 C.p4 (x1 := J) (x2 := c - 1) (x3 := k) (by ring) rfl (by ring),
        C.diff C.p5 C.p4 (x1 := 1) (x2 := -1) (x3 := 0) (by ring) (by ring) (by ring)]
      simp only [pt_smul, pt_add]
      refine pt_congr ?_ ?_ ?_ <;> field_simp <;> simp only [hD2] <;> ring
    · change y 2 - y 4 = _ • (y 6 - y 4) - _ • (y 0 - y 4) + _ • (y 5 - y 4)
      rw [C.diff C.p2 C.p4 (x1 := 1) (x2 := -b - 1) (x3 := m) (by ring) (by ring) (by ring),
        C.diff C.p6 C.p4 (x1 := 0) (x2 := -1) (x3 := 1) (by ring) (by ring) (by ring),
        C.diff C.p0 C.p4 (x1 := J) (x2 := c - 1) (x3 := k) (by ring) rfl (by ring),
        C.diff C.p5 C.p4 (x1 := 1) (x2 := -1) (x3 := 0) (by ring) (by ring) (by ring)]
      simp only [pt_smul, pt_add, pt_sub]
      refine pt_congr ?_ ?_ ?_ <;> field_simp <;> simp only [hD2] <;> ring
    · have e1 : (J * f + c * f + d * k - f) / D2 - (J * m + b * k + c * m - m) / D2
          = -((b - d) * k + (1 - J - c) * (f - m)) / D2 := by field_simp; ring
      have : 0 < -((b - d) * k + (1 - J - c) * (f - m)) / D2 := div_pos (by linarith) D20
      linarith
    · have e1 : 1 - (J * f + c * f + d * k - f) / D2 = (k * (1 - d) - (J + c - 1) * (f - 1)) / D2 := by
        field_simp; simp only [hD2]; ring
      have := div_pos K D20
      linarith
    · field_simp; simp only [hD2, hn2, hd2]; ring
    · have e1 : J / k - 1 / k * (n2 / d2) = -((b - d) * k + (1 - J - c) * (f - m)) / (k * d2) * 1 := by
        field_simp; simp only [hn2, hd2]; ring
      have : 0 < -((b - d) * k + (1 - J - c) * (f - m)) / (k * d2) * 1 := by
        rw [mul_one]; exact div_pos (by linarith) (mul_pos k0 d20)
      linarith
    · have e1 : (1 - (J * m + b * k + c * m - m) / D2) * (J / k) - (D2 / k - 1) * ((J * b - J * m + D2) / D2)
          = (1 - c - J * b) / k := by field_simp; simp only [hD2]; ring
      have : 0 ≤ (1 - c - J * b) / k := div_nonneg (by linarith) k0.le
      linarith
    · have e1 : (J * b - J * m + D2) / D2 - 1 + (J * m + b * k + c * m - m) / D2
          - (J * m + b * k + c * m - m) / D2 * (J / k - D2 / k + 1) = (b * k - m * (1 - c)) / k := by
        field_simp; simp only [hD2]; ring
      have : 0 ≤ (b * k - m * (1 - c)) / k := by
        refine div_nonneg ?_ k0.le
        have h1 := mul_le_mul_of_nonneg_left (show 1 - c ≤ 1 by linarith) m0.le
        have h2 := mul_le_mul_of_nonneg_left k1.le b0.le
        linarith [C.mb]
      linarith
    · have e1 : (J * m + b * k + c * m - m) / D2 + (J * b - J * m + D2) / D2 - ((b - m) / D2 + 1)
          = (b * (J + k - 1) + c * m) / D2 := by field_simp; ring
      have : 0 < (b * (J + k - 1) + c * m) / D2 :=
        div_pos (add_pos (mul_pos b0 (by linarith)) (mul_pos c0 m0)) D20
      linarith

/-! ### The four cases with a center at `4` -/

/-- Case `H > s`: An apex edge at a narrow vertex. -/
private theorem Chart.caseI (hB : c ≤ 1 - J * b) (hX : (J + c) * (f - 1) - (1 - d) * (k - 1) < 0) : Loc y := by
  have b0 : 0 < b := C.d0.trans C.db
  have b1 : b < 1 := by
    have : J * b < J * 1 := by linarith [C.g]
    exact lt_of_mul_lt_mul_left this C.J0.le
  refine Loc.of_comp (σ := ![3, 4, 0, 1, 2, 5, 6]) (by decide) ?_
  refine bipyramidWithAnApexEdgeAtANarrowVertexIsLocallyRupert _ ![U 3, U 4, U 0, U 1, U 2] ![V 3, V 4, V 0, V 1, V 2]
    (rename C.a3 _ (by decide)) (rename C.a4 _ (by decide))
    (rename C.b3 _ (by decide)) (rename C.b4 _ (by decide)) (rename C.b0 _ (by decide)) (rename C.b2 _ (by decide)) ?_ ?_ ?_
  · change 0 ≤ det3 (y 5 - y 3) (y 6 - y 3) (y 4 - y 3) * det3 (y 5 - y 3) (y 6 - y 3) (y 0 - y 3)
    have e1 : det3 (y 5 - y 3) (y 6 - y 3) (y 0 - y 3) = c * det3 (y 5 - y 3) (y 6 - y 3) (y 4 - y 3) := by
      rw [C.v0]; simp only [pt, det3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [e1, mul_left_comm]
    exact mul_nonneg C.c0.le (mul_self_nonneg _)
  · change 0 < ⟪V 0, y 5 - y 4⟫
    rw [C.diff C.p5 C.p4 (x1 := 1) (x2 := -1) (x3 := 0) (by ring) (by ring) (by ring)]
    refine C.V0.pos ?_
    have e1 : ((c + J * d) * (1 - f) + d * (1 - J - k + J * f)) * 1 + (1 - J - k + J * f) * -1 + (c + J * d) * 0
        = -((J + c) * (f - 1) - (1 - d) * (k - 1)) := by ring
    linarith
  · change 0 < ⟪V 2, y 5 - y 4⟫
    rw [C.diff C.p5 C.p4 (x1 := 1) (x2 := -1) (x3 := 0) (by ring) (by ring) (by ring)]
    exact C.V2.pos (by linarith)

/-- Case `H ≤ s` and `a + l s ≥ 1`: A pentagon shadow along an apex edge. -/
private theorem Chart.caseII (hB : c ≤ 1 - J * b) (hu : 1 < f) (hw : 1 < k) (hE : b * f - m * d < m * c + b * k)
    (hZ : 0 ≤ (c + b * J) * (f - 1) - (b - d) * (k - 1) - m * (c + J * d)) : Loc y := by
  have J0 := C.J0; have J1 := C.J1; have c0 := C.c0; have k0 := C.k0; have d0 := C.d0; have m0 := C.m0
  have b0 : 0 < b := d0.trans C.db
  have f0 : 0 < f := d0.trans C.df
  have g := C.g; have e := C.e; have t := C.t; have s := C.s; have D := C.bfdm; have df := sub_pos.2 C.df
  have b1 : b < 1 := by
    have : J * b < J * 1 := by linarith
    exact lt_of_mul_lt_mul_left this J0.le
  set D1 : ℝ := c * f + d * (J + k - 1) with hD1
  set D2 : ℝ := J + c + k - 1 with hD2
  set Dp : ℝ := J * d - J * f + J + c + k - 1 with hDp
  set K : ℝ := m * c + b * k with hK
  set n : ℝ := b * f - m * d with hn
  have D10 : 0 < D1 := by
    have := mul_pos c0 f0; have := mul_pos d0 (show 0 < J + k - 1 by linarith); linarith
  have D20 : 0 < D2 := by linarith
  have Dp0 : 0 < Dp := by
    have := mul_pos J0 d0; linarith
  have K0 : 0 < K := add_pos (mul_pos m0 c0) (mul_pos b0 k0)
  have n0 : 0 < n := by rw [hn, mul_comm m d]; exact D
  set b' : ℝ := D2 / Dp with hb'
  have b'0 : 0 < b' := div_pos D20 Dp0
  set h : ℝ := b' - b' * n / K with hh
  have h0 : 0 < h := by
    have e1 : h = b' * (K - n) / K := by rw [hh]; field_simp
    rw [e1]; exact div_pos (mul_pos b'0 (by linarith)) K0
  have E2 : J * (f - d) * K < D2 * n := by
    have P0 : 0 < b * (f * (J + c - 1) + f * k * (1 - J) + J * d * k) := by
      refine mul_pos b0 ?_
      have := mul_pos f0 g; have := mul_pos (mul_pos f0 k0) (sub_pos.2 J1); have := mul_pos (mul_pos J0 d0) k0
      linarith
    have P1 : 0 < b * ((1 - J) * (f - d) * (k + c - 1)) :=
      mul_pos b0 (mul_pos (mul_pos (sub_pos.2 J1) df) (by linarith))
    have id : b * (D2 * n - J * (f - d) * K)
        = (b - m) * (b * (f * (J + c - 1) + f * k * (1 - J) + J * d * k)) + m * (b * ((1 - J) * (f - d) * (k + c - 1))) := by
      simp only [hD2, hn, hK]; ring
    have : 0 < b * (D2 * n - J * (f - d) * K) := by
      rw [id]; exact add_pos (mul_pos (sub_pos.2 C.mb) P0) (mul_pos m0 P1)
    have := pos_of_mul_pos_right this b0.le
    linarith
  have h1 : h ≤ 1 := by
    have e1 : 1 - h = (D2 * n - J * (f - d) * K) / (Dp * K) := by
      rw [hh, hb']; field_simp; simp only [hD2, hDp]; ring
    have : 0 ≤ (D2 * n - J * (f - d) * K) / (Dp * K) := div_nonneg (by linarith) (mul_pos Dp0 K0).le
    linarith
  have D1' := D10.ne'; have D2' := D20.ne'; have Dp' := Dp0.ne'; have K' := K0.ne'
  refine Loc.of_comp (σ := ![2, 3, 4, 0, 1, 5, 6]) (by decide) ?_
  refine bipyramidWithAPentagonShadowAlongAnApexEdgeIsLocallyRupert _ ![U 2, U 3, U 4, U 0, U 1] ![V 2, V 3, V 4, V 0, V 1]
    (D1 / Dp) b' ((J * f + c * f + d * k - f) / Dp) ((J * d + c) / D1) (c / D1) ((c * f + d * k) / D1)
    ((c * f + d * (J + k - 1) - b * (k - 1 + J - J * f) - m * (c + J * d)) / D1) ((b * (J + k - 1) + c * m) / D1)
    ((1 - J) * (b * f - d * m) / D1) h
    (rename C.a2 _ (by decide)) (rename C.a3 _ (by decide)) (rename C.a4 _ (by decide)) (rename C.a0 _ (by decide)) (rename C.a1 _ (by decide))
    (rename C.b2 _ (by decide)) (rename C.b3 _ (by decide)) (rename C.b4 _ (by decide)) (rename C.b0 _ (by decide)) (rename C.b1 _ (by decide))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h0 h1 ?_
  · change y 5 - y 0 = _ • (y 4 - y 0) + _ • (y 1 - y 0) - _ • (y 6 - y 0)
    rw [C.diff C.p5 C.p0 (x1 := 1 - J) (x2 := -c) (x3 := -k) rfl (by ring) (by ring),
      C.diff C.p4 C.p0 (x1 := -J) (x2 := 1 - c) (x3 := -k) (by ring) rfl (by ring),
      C.diff C.p1 C.p0 (x1 := 1 - J) (x2 := -d - c) (x3 := f - k) rfl rfl rfl,
      C.diff C.p6 C.p0 (x1 := -J) (x2 := -c) (x3 := 1 - k) (by ring) (by ring) rfl]
    simp only [hb', pt_smul, pt_add, pt_sub]
    refine pt_congr ?_ ?_ ?_ <;> field_simp <;> simp only [hD1, hD2, hDp] <;> ring
  · change y 2 - y 0 = _ • (y 5 - y 0) + _ • (y 1 - y 0) + _ • (y 6 - y 0)
    rw [C.diff C.p2 C.p0 (x1 := 1 - J) (x2 := -b - c) (x3 := m - k) rfl rfl rfl,
      C.diff C.p5 C.p0 (x1 := 1 - J) (x2 := -c) (x3 := -k) rfl (by ring) (by ring),
      C.diff C.p1 C.p0 (x1 := 1 - J) (x2 := -d - c) (x3 := f - k) rfl rfl rfl,
      C.diff C.p6 C.p0 (x1 := -J) (x2 := -c) (x3 := 1 - k) (by ring) (by ring) rfl]
    simp only [pt_smul, pt_add]
    refine pt_congr ?_ ?_ ?_ <;> field_simp <;> simp only [hD1] <;> ring
  · change y 3 - y 0 = _ • (y 5 - y 0) - _ • (y 1 - y 0) + _ • (y 6 - y 0)
    rw [C.diff C.p3 C.p0 (x1 := -J) (x2 := -c) (x3 := -k) (by ring) (by ring) (by ring),
      C.diff C.p5 C.p0 (x1 := 1 - J) (x2 := -c) (x3 := -k) rfl (by ring) (by ring),
      C.diff C.p1 C.p0 (x1 := 1 - J) (x2 := -d - c) (x3 := f - k) rfl rfl rfl,
      C.diff C.p6 C.p0 (x1 := -J) (x2 := -c) (x3 := 1 - k) (by ring) (by ring) rfl]
    simp only [pt_smul, pt_add, pt_sub]
    refine pt_congr ?_ ?_ ?_ <;> field_simp <;> simp only [hD1] <;> ring
  · exact div_pos (add_pos (mul_pos b0 (by linarith)) (mul_pos c0 m0)) D10
  · exact div_pos c0 D10
  · refine div_le_div_of_nonneg_right ?_ D10.le
    have e1 : c * f + d * (J + k - 1) - b * (k - 1 + J - J * f) - m * (c + J * d) - (J * d + c)
        = (c + b * J) * (f - 1) - (b - d) * (k - 1) - m * (c + J * d) := by ring
    linarith
  · rw [div_lt_one D10, hD1]
    have := mul_pos b0 (show 0 < k - 1 + J - J * f by linarith)
    have := mul_pos m0 e
    linarith
  · have e1 : (c * f + d * (J + k - 1) - b * (k - 1 + J - J * f) - m * (c + J * d)) / D1 * ((J * f + c * f + d * k - f) / Dp)
        - (1 - J) * (b * f - d * m) / D1
        = (J * (b * f - d * m) + -((b - d) * k + (1 - J - c) * (f - m))) / Dp := by
      field_simp; simp only [hD1, hDp]; ring
    have : 0 ≤ (J * (b * f - d * m) + -((b - d) * k + (1 - J - c) * (f - m))) / Dp :=
      div_nonneg (add_nonneg (mul_pos J0 D).le (by linarith)) Dp0.le
    linarith
  · change ⟪U 1, y 4 - y 0⟫ < 0
    rw [C.diff C.p4 C.p0 (x1 := -J) (x2 := 1 - c) (x3 := -k) (by ring) rfl (by ring)]
    exact C.U1.neg (by linarith)
  · change 0 < ⟪V 1, y 3 - y 5⟫
    rw [C.diff C.p3 C.p5 (x1 := -1) (x2 := 0) (x3 := 0) (by ring) (by ring) (by ring)]
    refine C.V1.pos ?_
    have h1 := mul_pos (sub_pos.2 C.db) (sub_pos.2 hu)
    have h2 := mul_pos d0 (sub_pos.2 C.mf)
    linarith
  · left
    change ⟪U 2, b' • (y 1 - y 0) - (y 5 - y 0)⟫ ≤ 0
    rw [C.diff C.p5 C.p0 (x1 := 1 - J) (x2 := -c) (x3 := -k) rfl (by ring) (by ring),
      C.diff C.p1 C.p0 (x1 := 1 - J) (x2 := -d - c) (x3 := f - k) rfl rfl rfl]
    simp only [pt_smul, pt_sub]
    obtain ⟨l, l0, hf⟩ := C.U2
    rw [hf]
    refine mul_nonpos_of_nonneg_of_nonpos l0.le ?_
    have e1 : 0 * (b' * (1 - J) - (1 - J)) + -m * (b' * (-d - c) - -c) + -b * (b' * (f - k) - -k)
        = -((D2 * n - J * (f - d) * K) / Dp) := by
      rw [hb']; field_simp; simp only [hD2, hDp, hn, hK]; ring
    rw [e1, neg_nonpos]
    exact div_nonneg (by linarith) Dp0.le
  · change b' • (y 1 - y 0) - h • (y 5 - y 0) ∈ closure {u | 0 < ⟪U 2, u⟫ ∧ ⟪U 3, u⟫ < 0 ∧ 0 < ⟪U 0, u⟫ ∧ 0 < ⟪V 2, u⟫ ∧ ⟪V 3, u⟫ < 0 ∧ ⟪V 4, u⟫ < 0}
    have ew : b' • (y 1 - y 0) - h • (y 5 - y 0)
        = (b' / K) • pt y (n * (1 - J)) (-(b * (c * f + d * k))) (m * (c * f + d * k)) := by
      rw [C.diff C.p5 C.p0 (x1 := 1 - J) (x2 := -c) (x3 := -k) rfl (by ring) (by ring),
        C.diff C.p1 C.p0 (x1 := 1 - J) (x2 := -d - c) (x3 := f - k) rfl rfl rfl]
      simp only [pt_smul, pt_sub]
      refine pt_congr ?_ ?_ ?_ <;> rw [hh] <;> field_simp <;> simp only [hn, hK] <;> ring
    rw [ew]
    have r0 : 0 < b' / K := div_pos b'0 K0
    set q : ℝ := c * f + d * k with hq
    have q0 : 0 < q := add_pos (mul_pos c0 f0) (mul_pos d0 k0)
    have V2p : 0 < -b * (n * (1 - J)) + -1 * -(b * q) + 0 * (m * q) := by
      have e1 : -b * (n * (1 - J)) + -1 * -(b * q) + 0 * (m * q) = b * (q - n * (1 - J)) := by ring
      rw [e1]
      refine mul_pos b0 (sub_pos.2 ?_)
      have h1 := mul_le_mul_of_nonneg_left (show n ≤ f by
        have := mul_le_mul_of_nonneg_right b1.le f0.le; have := mul_pos m0 d0; linarith) (sub_pos.2 J1).le
      have h2 := mul_lt_mul_of_pos_right (show 1 - J < c by linarith) f0
      have := mul_pos d0 k0
      linarith
    have V3n : -1 * (n * (1 - J)) + 0 * -(b * q) + 0 * (m * q) < 0 := by
      have := mul_pos n0 (sub_pos.2 J1); linarith
    have V4n : (1 - c - k) * (n * (1 - J)) + J * -(b * q) + J * (m * q) < 0 := by
      have h1 := mul_neg_of_neg_of_pos (show 1 - c - k < 0 by linarith) (mul_pos n0 (sub_pos.2 J1))
      have h2 := mul_pos (mul_pos J0 (sub_pos.2 C.mb)) q0
      linarith
    have U3n : 0 * (n * (1 - J)) + 0 * -(b * q) + -1 * (m * q) < 0 := by
      have := mul_pos m0 q0; linarith
    refine mem_closure_of_tendsto (f := fun τ : ℝ => (b' / K) • pt y (n * (1 - J) + τ) (-(b * q) - τ) (m * q))
      (b := nhdsWithin 0 (Set.Ioi 0)) ?_ ?_
    · have : Continuous fun τ : ℝ => (b' / K) • pt y (n * (1 - J) + τ) (-(b * q) - τ) (m * q) := by
        unfold pt; fun_prop
      have h2 := this.tendsto 0
      simp only [add_zero, sub_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · have N : ∀ F : ℝ → ℝ, Continuous F → F 0 < 0 → ∀ᶠ τ : ℝ in nhdsWithin 0 (Set.Ioi 0), F τ < 0 := fun F hF h =>
        (hF.continuousAt.eventually_lt_const h).filter_mono nhdsWithin_le_nhds
      have P : ∀ F : ℝ → ℝ, Continuous F → 0 < F 0 → ∀ᶠ τ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < F τ := fun F hF h =>
        (hF.continuousAt.eventually_const_lt h).filter_mono nhdsWithin_le_nhds
      have E1 := P (fun τ => -b * (n * (1 - J) + τ) + -1 * (-(b * q) - τ) + 0 * (m * q)) (by fun_prop) (by simpa only [add_zero, sub_zero] using V2p)
      have E2 := N (fun τ => -1 * (n * (1 - J) + τ) + 0 * (-(b * q) - τ) + 0 * (m * q)) (by fun_prop) (by simpa only [add_zero, sub_zero] using V3n)
      have E3 := N (fun τ => (1 - c - k) * (n * (1 - J) + τ) + J * (-(b * q) - τ) + J * (m * q)) (by fun_prop) (by simpa only [add_zero, sub_zero] using V4n)
      filter_upwards [E1, E2, E3, self_mem_nhdsWithin] with τ e1 e2 e3 τ0
      replace τ0 : 0 < τ := τ0
      simp only [real_inner_smul_right]
      refine ⟨mul_pos r0 (C.U2.pos ?_), mul_neg_of_pos_of_neg r0 (C.U3.neg ?_), mul_pos r0 (C.U0.pos ?_),
        mul_pos r0 (C.V2.pos e1), mul_neg_of_pos_of_neg r0 (C.V3.neg e2), mul_neg_of_pos_of_neg r0 (C.V4.neg e3)⟩
      · have e4 : 0 * (n * (1 - J) + τ) + -m * (-(b * q) - τ) + -b * (m * q) = m * τ := by ring
        rw [e4]; exact mul_pos m0 τ0
      · linarith
      · have e4 : (d * k + c * f) * (n * (1 - J) + τ) + f * (1 - J) * (-(b * q) - τ) + d * (1 - J) * (m * q)
            = τ * (d * k + f * (J + c - 1)) := by simp only [hq, hn]; ring
        rw [e4]; exact mul_pos τ0 (add_pos (mul_pos d0 k0) (mul_pos f0 g))

/-- Case `H < s` and `a + l s < 1`: An outline next to the apex edge. -/
private theorem Chart.caseIII (hB : c ≤ 1 - J * b) (hu : 1 < f) (hw : 1 < k) (hX : 0 < (J + c) * (f - 1) - (1 - d) * (k - 1))
    (hZ : (c + b * J) * (f - 1) - (b - d) * (k - 1) - m * (c + J * d) < 0) : Loc y := by
  have J0 := C.J0; have J1 := C.J1; have c0 := C.c0; have k0 := C.k0; have d0 := C.d0; have m0 := C.m0
  have b0 : 0 < b := d0.trans C.db
  have f0 : 0 < f := d0.trans C.df
  have g := C.g; have e := C.e; have t := C.t; have s := C.s; have D := C.bfdm
  have b1 : b < 1 := by
    have : J * b < J * 1 := by linarith
    exact lt_of_mul_lt_mul_left this J0.le
  have m1 : m < 1 := C.mb.trans b1
  have c1 : c < 1 := by have := mul_pos J0 b0; linarith
  set X : ℝ := (J + c) * (f - 1) - (1 - d) * (k - 1) with hXd
  set D1 : ℝ := c * f + d * (J + k - 1) with hD1
  set D2 : ℝ := J + c + k - 1 with hD2
  set Dp : ℝ := J * d - J * f + J + c + k - 1 with hDp
  set Rr : ℝ := (J + c - 1) * f + d * k with hRr
  have D10 : 0 < D1 := by
    have := mul_pos c0 f0; have := mul_pos d0 (show 0 < J + k - 1 by linarith); linarith
  have D20 : 0 < D2 := by linarith
  have Dp0 : 0 < Dp := by
    have := mul_pos J0 d0; linarith
  have R0 : 0 < Rr := add_pos (mul_pos g f0) (mul_pos d0 k0)
  have XJ : J * X < (k - 1) * (c + J * d) := by
    have h1 := mul_neg_of_pos_of_neg (show 0 < J + c by linarith) (show J * (f - 1) - (k - 1) < 0 by linarith)
    have e1 : J * X - (k - 1) * (c + J * d) = (J + c) * (J * (f - 1) - (k - 1)) := by rw [hXd]; ring
    linarith
  have gJ : J + c - 1 ≤ J * (1 - b) := by linarith
  have gX : (J + c - 1) * X ≤ (1 - b) * ((k - 1) * (c + J * d)) := by
    have h1 := mul_le_mul_of_nonneg_right gJ hX.le
    have h2 := mul_le_mul_of_nonneg_left XJ.le (sub_pos.2 b1).le
    linarith
  have cX : c * X < D1 := by
    have idn : (J + c) * (D1 - c * X) = (c + J * d) * D2 - c * ((J + c - 1) * X) := by simp only [hD1, hD2, hXd]; ring
    have h1 := mul_le_mul_of_nonneg_left gX c0.le
    have h2 : c * (1 - b) * (k - 1) < D2 := by
      have h3 : c * (1 - b) ≤ 1 := by
        have := mul_le_mul c1.le (show 1 - b ≤ 1 by linarith) (sub_pos.2 b1).le zero_le_one
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ k - 1 by linarith)
      linarith
    have h5 := mul_lt_mul_of_pos_left h2 e
    have : 0 < (J + c) * (D1 - c * X) := by rw [idn]; linarith
    have := pos_of_mul_pos_right this (by linarith)
    linarith
  have em : X < (c + J * d) * m := by
    have h1 : (1 - b) * (J * X) < (1 - b) * ((k - 1) * (c + J * d)) := mul_lt_mul_of_pos_left XJ (sub_pos.2 b1)
    have h2 := mul_neg_of_pos_of_neg (show 0 < J + c by linarith) hZ
    have idn : (J + c) * ((c + b * J) * (f - 1) - (b - d) * (k - 1) - m * (c + J * d))
        = (c + b * J) * X + (k - 1) * (1 - b) * (c + J * d) - (J + c) * ((c + J * d) * m) := by rw [hXd]; ring
    have : (J + c) * X < (J + c) * ((c + J * d) * m) := by linarith
    exact lt_of_mul_lt_mul_left this (by linarith)
  have bke : b * k * (c + J * d) ≤ D1 - c * X := by
    have idn : (J + c) * (D1 - c * X) = (c + J * d) * D2 - c * ((J + c - 1) * X) := by simp only [hD1, hD2, hXd]; ring
    have h1 := mul_le_mul_of_nonneg_left gX c0.le
    have h2 : (J + c) * (b * k) ≤ D2 - c * (1 - b) * (k - 1) := by
      have idm : D2 - c * (1 - b) * (k - 1) - (J + c) * (b * k) = (J + c) * (1 - b) + (k - 1) * (1 - c - J * b) := by
        rw [hD2]; ring
      have := mul_nonneg (show 0 ≤ J + c by linarith) (sub_pos.2 b1).le
      have := mul_nonneg (show 0 ≤ k - 1 by linarith) (show 0 ≤ 1 - c - J * b by linarith)
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 e.le
    have : (J + c) * (b * k * (c + J * d)) ≤ (J + c) * (D1 - c * X) := by rw [idn]; linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have q3 : (b * k + c * m) * X < m * D1 := by
    have h1 := mul_lt_mul_of_pos_left em (mul_pos b0 k0)
    have h2 := mul_le_mul_of_nonneg_left bke m0.le
    linarith
  have K : 0 < k * (1 - d) - (J + c - 1) * (f - 1) := by
    have h1 := mul_le_mul_of_nonneg_right gJ (show 0 ≤ f - 1 by linarith)
    have h2 : (1 - b) * (J * (f - 1)) < (1 - b) * k := mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left (show 1 - b ≤ 1 - d by linarith [C.db]) k0.le
    linarith
  have D1' := D10.ne'; have D2' := D20.ne'; have R' := R0.ne'
  refine Loc.of_comp (σ := ![3, 2, 1, 0, 4, 6, 5]) (by decide) ?_
  refine bipyramidWithAnOutlineNextToTheApexEdge35IsLocallyRupert _
    (D2 / Rr) (D1 / Rr) (Dp / Rr) ((b * k + m * (J + c - 1)) / D2) ((b * (J + k - 1) + c * m) / D2) ((D2 + J * (b - m)) / D2)
    (k / D2) (c / D2) (J / D2) ?_ ?_ ?_ ?_ ?_ (div_pos k0 D20) (div_pos c0 D20)
    (div_pos (add_pos (mul_pos b0 (by linarith)) (mul_pos c0 m0)) D20) (div_pos J0 D20) (div_pos Dp0 R0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · change y 6 - y 0 = _ • (y 1 - y 0) + _ • (y 4 - y 0) - _ • (y 5 - y 0)
    rw [C.diff C.p6 C.p0 (x1 := -J) (x2 := -c) (x3 := 1 - k) (by ring) (by ring) rfl,
      C.diff C.p1 C.p0 (x1 := 1 - J) (x2 := -d - c) (x3 := f - k) rfl rfl rfl,
      C.diff C.p4 C.p0 (x1 := -J) (x2 := 1 - c) (x3 := -k) (by ring) rfl (by ring),
      C.diff C.p5 C.p0 (x1 := 1 - J) (x2 := -c) (x3 := -k) rfl (by ring) (by ring)]
    simp only [pt_smul, pt_add, pt_sub]
    refine pt_congr ?_ ?_ ?_ <;> field_simp <;> simp only [hD1, hD2, hDp, hRr] <;> ring
  · change y 3 - y 0 = _ • (y 6 - y 0) + _ • (y 4 - y 0) + _ • (y 5 - y 0)
    rw [C.diff C.p3 C.p0 (x1 := -J) (x2 := -c) (x3 := -k) (by ring) (by ring) (by ring),
      C.diff C.p6 C.p0 (x1 := -J) (x2 := -c) (x3 := 1 - k) (by ring) (by ring) rfl,
      C.diff C.p4 C.p0 (x1 := -J) (x2 := 1 - c) (x3 := -k) (by ring) rfl (by ring),
      C.diff C.p5 C.p0 (x1 := 1 - J) (x2 := -c) (x3 := -k) rfl (by ring) (by ring)]
    simp only [pt_smul, pt_add]
    refine pt_congr ?_ ?_ ?_ <;> field_simp <;> simp only [hD2] <;> ring
  · change y 2 - y 0 = _ • (y 6 - y 0) - _ • (y 4 - y 0) + _ • (y 5 - y 0)
    rw [C.diff C.p2 C.p0 (x1 := 1 - J) (x2 := -b - c) (x3 := m - k) rfl rfl rfl,
      C.diff C.p6 C.p0 (x1 := -J) (x2 := -c) (x3 := 1 - k) (by ring) (by ring) rfl,
      C.diff C.p4 C.p0 (x1 := -J) (x2 := 1 - c) (x3 := -k) (by ring) rfl (by ring),
      C.diff C.p5 C.p0 (x1 := 1 - J) (x2 := -c) (x3 := -k) rfl (by ring) (by ring)]
    simp only [pt_smul, pt_add, pt_sub]
    refine pt_congr ?_ ?_ ?_ <;> field_simp <;> simp only [hD2] <;> ring
  · change det3 (y 6 - y 0) (y 4 - y 0) (y 5 - y 0) ≠ 0
    rw [C.diff C.p6 C.p0 (x1 := -J) (x2 := -c) (x3 := 1 - k) (by ring) (by ring) rfl,
      C.diff C.p4 C.p0 (x1 := -J) (x2 := 1 - c) (x3 := -k) (by ring) rfl (by ring),
      C.diff C.p5 C.p0 (x1 := 1 - J) (x2 := -c) (x3 := -k) rfl (by ring) (by ring), det_pt]
    refine mul_ne_zero ?_ C.det
    have : -J * ((1 - c) * -k - -k * -c) - -c * (-J * -k - -k * (1 - J)) + (1 - k) * (-J * -c - (1 - c) * (1 - J)) = D2 := by
      rw [hD2]; ring
    rw [this]; exact D2'
  · rw [one_lt_div R0]
    have e1 : D2 - Rr = k * (1 - d) - (J + c - 1) * (f - 1) := by rw [hD2, hRr]; ring
    linarith
  · refine div_lt_div_of_pos_right ?_ R0
    have e1 : D1 - Dp = X := by simp only [hD1, hDp, hXd]; ring
    linarith
  · rw [← add_div, div_lt_one D20, hD2]; linarith
  · have e1 : D1 / Rr * ((b * k + m * (J + c - 1)) / D2) - (b * (J + k - 1) + c * m) / D2 = (1 - J) * (b * f - d * m) / Rr := by
      field_simp; simp only [hD1, hD2, hRr]; ring
    have := div_pos (mul_pos (sub_pos.2 J1) D) R0
    linarith
  · have e1 : D1 / Rr * ((D2 + J * (b - m)) / D2) - (b * (J + k - 1) + c * m) / D2 * (Dp / Rr)
        = ((c + J * d) * (f - m) + (b - d) * (1 - J - k + J * f)) / Rr := by
      field_simp; simp only [hD1, hD2, hDp]; ring
    have : 0 < ((c + J * d) * (f - m) + (b - d) * (1 - J - k + J * f)) / Rr := by
      refine div_pos ?_ R0
      have hU := off C.b0 2 6
      rw [C.diff C.p2 C.p6 (x1 := 1) (x2 := -b) (x3 := m - 1) (by ring) (by ring) (by ring)] at hU
      obtain ⟨l, l0, hf⟩ := C.V0
      rw [hf] at hU
      have h3 := neg_of_mul_neg_right hU l0.le
      have e2 : ((c + J * d) * (1 - f) + d * (1 - J - k + J * f)) * 1 + (1 - J - k + J * f) * -b + (c + J * d) * (m - 1)
          = -((c + J * d) * (f - m) + (b - d) * (1 - J - k + J * f)) := by ring
      linarith
    linarith
  · have e1 : c / D2 * (Dp / Rr) - D1 / Rr * (1 - k / D2 - J / D2) = (D1 - c * X) / (D2 * Rr) := by
      field_simp; simp only [hD1, hD2, hDp, hXd]; ring
    have : 0 ≤ (D1 - c * X) / (D2 * Rr) := div_nonneg (by linarith) (mul_pos D20 R0).le
    linarith
  · have e1 : (1 - (b * k + m * (J + c - 1)) / D2) * (D1 / Rr * (J / D2) + c / D2 * (Dp / Rr))
        - (1 - k / D2) * (D1 / Rr * ((D2 + J * (b - m)) / D2) - (b * (J + k - 1) + c * m) / D2 * (Dp / Rr))
        = (c + J * d) * ((D2 - b * k - m * (J + c - 1)) - (J + c - 1) * ((f - m) + (b - d) * ((1 - J - k + J * f) / (c + J * d)))) / (D2 * Rr) := by
      have := e.ne'
      field_simp; simp only [hD1, hD2, hDp]; ring
    have als : (f - m) + (b - d) * ((1 - J - k + J * f) / (c + J * d)) < 1 := by
      have e2 : (f - m) + (b - d) * ((1 - J - k + J * f) / (c + J * d)) - 1
          = ((c + b * J) * (f - 1) - (b - d) * (k - 1) - m * (c + J * d)) / (c + J * d) := by
        have := e.ne'; field_simp; ring
      have := div_neg_of_neg_of_pos hZ e
      linarith
    have : 0 < (c + J * d) * ((D2 - b * k - m * (J + c - 1)) - (J + c - 1) * ((f - m) + (b - d) * ((1 - J - k + J * f) / (c + J * d)))) / (D2 * Rr) := by
      refine div_pos (mul_pos e ?_) (mul_pos D20 R0)
      have h1 := mul_lt_mul_of_pos_left als g
      have h2 : m * (J + c - 1) ≤ 1 * (J * (1 - b)) := mul_le_mul m1.le gJ g.le zero_le_one
      have h3 := mul_lt_mul_of_pos_right (show J < k by linarith) (sub_pos.2 b1)
      have e3 : D2 - b * k - (J + c - 1) = k * (1 - b) + b * 0 := by rw [hD2]; ring
      have h4 : m * (J + c - 1) < k * (1 - b) := by linarith
      linarith
    linarith
  · have e1 : k / D2 * (D1 / Rr - D1 / Rr * ((D2 + J * (b - m)) / D2) + (b * (J + k - 1) + c * m) / D2 * (Dp / Rr))
        - (b * k + m * (J + c - 1)) / D2 * (D1 / Rr - D1 / Rr * (J / D2) - c / D2 * (Dp / Rr))
        = (m * D1 - (b * k + c * m) * X) / (D2 * Rr) := by
      field_simp; simp only [hD1, hD2, hDp, hXd]; ring
    have : 0 < (m * D1 - (b * k + c * m) * X) / (D2 * Rr) := div_pos (by linarith) (mul_pos D20 R0)
    linarith

/-- Case `H = s` and `a + l s < 1`: Views from the neighbors to the apexes. -/
private theorem Chart.caseIV (hB : c ≤ 1 - J * b) (hw : 1 < k) (hX : (J + c) * (f - 1) - (1 - d) * (k - 1) = 0) : Loc y := by
  have J0 := C.J0; have J1 := C.J1; have c0 := C.c0; have d0 := C.d0; have m0 := C.m0
  have b0 : 0 < b := d0.trans C.db
  have g := C.g; have e := C.e; have t := C.t
  have b1 : b < 1 := by
    have : J * b < J * 1 := by linarith
    exact lt_of_mul_lt_mul_left this J0.le
  have D2 : 0 < J + c + k - 1 := by linarith
  have al : 0 ≤ (f - m) * (c + J - 1 + d) + (b - d) * (f - k) := by
    have h1 : (b - d) * (k - 1) + (b - d) < (f - m) * (J + c - 1) := by
      have e1 : (b - d) * (k - 1) + (b - d) = (b - d) * k := by ring
      linarith
    have h2 : 0 < (f - m) * (J + c) - (b - d) * (k - 1) := by
      have := sub_pos.2 C.mf; have := sub_pos.2 C.db
      linarith
    have e2 : (J + c) * ((f - m) * (c + J - 1 + d) + (b - d) * (f - k))
        = (J + c - 1 + d) * ((f - m) * (J + c) - (b - d) * (k - 1)) := by
      have e3 : (J + c) * (f - 1) = (1 - d) * (k - 1) := by linarith
      linear_combination (b - d) * e3
    have : 0 ≤ (J + c) * ((f - m) * (c + J - 1 + d) + (b - d) * (f - k)) := by
      rw [e2]; exact mul_nonneg (by linarith) h2.le
    exact nonneg_of_mul_nonneg_right this (by linarith)
  have W : 0 < (c + J * d) * (f - m) + (b - d) * (1 - J - k + J * f) := by
    have hU := off C.b0 2 6
    rw [C.diff C.p2 C.p6 (x1 := 1) (x2 := -b) (x3 := m - 1) (by ring) (by ring) (by ring)] at hU
    obtain ⟨l, l0, hf⟩ := C.V0
    rw [hf] at hU
    have h3 := neg_of_mul_neg_right hU l0.le
    have e2 : ((c + J * d) * (1 - f) + d * (1 - J - k + J * f)) * 1 + (1 - J - k + J * f) * -b + (c + J * d) * (m - 1)
        = -((c + J * d) * (f - m) + (b - d) * (1 - J - k + J * f)) := by ring
    linarith
  refine Loc.of_comp (σ := ![4, 0, 1, 2, 3, 5, 6]) (by decide) ?_
  refine bipyramidWithViewsFromNeighborsToTheApexesIsLocallyRupert _ ![U 4, U 0, U 1, U 2, U 3] ![V 4, V 0, V 1, V 2, V 3]
    (rename C.a4 _ (by decide)) (rename C.a0 _ (by decide)) (rename C.a1 _ (by decide)) (rename C.a2 _ (by decide)) (rename C.a3 _ (by decide))
    (rename C.b4 _ (by decide)) (rename C.b0 _ (by decide)) (rename C.b1 _ (by decide)) (rename C.b2 _ (by decide)) (rename C.b3 _ (by decide))
    ?_ ?_ ?_ ?_ (Or.inr (Or.inr ?_))
  · change 0 ≤ det3 (y 5 - y 0) (y 6 - y 0) (y 4 - y 0) * det3 (y 5 - y 0) (y 6 - y 0) (y 3 - y 0)
    rw [C.diff C.p5 C.p0 (x1 := 1 - J) (x2 := -c) (x3 := -k) rfl (by ring) (by ring),
      C.diff C.p6 C.p0 (x1 := -J) (x2 := -c) (x3 := 1 - k) (by ring) (by ring) rfl,
      C.diff C.p4 C.p0 (x1 := -J) (x2 := 1 - c) (x3 := -k) (by ring) rfl (by ring),
      C.diff C.p3 C.p0 (x1 := -J) (x2 := -c) (x3 := -k) (by ring) (by ring) (by ring), det_pt, det_pt]
    have : 0 ≤ (J + c + k - 1) * c * det3 (y 5 - y 3) (y 4 - y 3) (y 6 - y 3) ^ 2 := mul_nonneg (mul_nonneg D2.le c0.le) (sq_nonneg _)
    exact this.trans_eq (by ring)
  · change 0 ≤ ⟪V 0, y 5 - y 4⟫
    rw [C.diff C.p5 C.p4 (x1 := 1) (x2 := -1) (x3 := 0) (by ring) (by ring) (by ring)]
    refine (C.V0.zero ?_).ge
    linear_combination -hX
  · change 0 ≤ ⟪V 2, y 5 - y 4⟫
    rw [C.diff C.p5 C.p4 (x1 := 1) (x2 := -1) (x3 := 0) (by ring) (by ring) (by ring)]
    exact (C.V2.pos (by linarith)).le
  · change 0 < ⟪U 3, y 6 - y 0⟫
    rw [C.diff C.p6 C.p0 (x1 := -J) (x2 := -c) (x3 := 1 - k) (by ring) (by ring) rfl]
    exact C.U3.pos (by linarith)
  · change det3 (y 1 - y 0) (y 2 - y 1) (y 6 - y 0) * det3 (y 1 - y 0) (y 2 - y 1) (y 5 - y 4) ≤ 0
    rw [C.diff C.p1 C.p0 (x1 := 1 - J) (x2 := -d - c) (x3 := f - k) rfl rfl rfl,
      C.diff C.p2 C.p1 (x1 := 0) (x2 := d - b) (x3 := m - f) (by ring) (by ring) rfl,
      C.diff C.p6 C.p0 (x1 := -J) (x2 := -c) (x3 := 1 - k) (by ring) (by ring) rfl,
      C.diff C.p5 C.p4 (x1 := 1) (x2 := -1) (x3 := 0) (by ring) (by ring) (by ring), det_pt, det_pt]
    have : 0 ≤ ((c + J * d) * (f - m) + (b - d) * (1 - J - k + J * f)) * ((f - m) * (c + J - 1 + d) + (b - d) * (f - k))
        * det3 (y 5 - y 3) (y 4 - y 3) (y 6 - y 3) ^ 2 := mul_nonneg (mul_nonneg W.le al) (sq_nonneg _)
    refine (neg_nonpos.2 this).trans_eq' ?_
    ring

/-! ### A center at `4` -/

/-- With a center at `4`, the face `015` leaves room for the view in the plane of `345`: `b f - m d < m c + b k`. -/
private theorem Chart.centerE (hE : ∃ u, HasOutline y u ![3, 5, 0, 6]) : b * f - m * d < m * c + b * k := by
  obtain ⟨u, hu⟩ := hE
  have J0 := C.J0; have J1 := C.J1; have c0 := C.c0; have k0 := C.k0; have d0 := C.d0; have m0 := C.m0
  have b0 : 0 < b := d0.trans C.db
  have f0 : 0 < f := d0.trans C.df
  have g := C.g; have e := C.e; have s := C.s; have D := C.bfdm
  have k1 : 0 < J + k - 1 := by have := mul_pos J0 f0; linarith
  have D2 : 0 < J + c + k - 1 := by linarith
  have D1 : 0 < c * f + d * (J + k - 1) := add_pos (mul_pos c0 f0) (mul_pos d0 k1)
  have det2 := mul_self_pos.2 C.det
  have o1 : 0 < det3 (y 5 - y 0) (y 6 - y 0) (y 1 - y 0) * det3 (y 5 - y 0) (y 6 - y 0) (y 2 - y 0) := by
    rw [C.diff C.p5 C.p0 (x1 := 1 - J) (x2 := -c) (x3 := -k) rfl (by ring) (by ring),
      C.diff C.p6 C.p0 (x1 := -J) (x2 := -c) (x3 := 1 - k) (by ring) (by ring) rfl,
      C.diff C.p1 C.p0 (x1 := 1 - J) (x2 := -d - c) (x3 := f - k) rfl rfl rfl,
      C.diff C.p2 C.p0 (x1 := 1 - J) (x2 := -b - c) (x3 := m - k) rfl rfl rfl, det_pt, det_pt]
    have : 0 < (c * f + d * (J + k - 1)) * (c * m + b * (J + k - 1))
        * (det3 (y 5 - y 3) (y 4 - y 3) (y 6 - y 3) * det3 (y 5 - y 3) (y 4 - y 3) (y 6 - y 3)) :=
      mul_pos (mul_pos D1 (add_pos (mul_pos c0 m0) (mul_pos b0 k1))) det2
    exact this.trans_eq (by ring)
  have o4 : 0 < det3 (y 5 - y 0) (y 6 - y 0) (y 4 - y 0) * det3 (y 5 - y 0) (y 6 - y 0) (y 3 - y 0) := by
    rw [C.diff C.p5 C.p0 (x1 := 1 - J) (x2 := -c) (x3 := -k) rfl (by ring) (by ring),
      C.diff C.p6 C.p0 (x1 := -J) (x2 := -c) (x3 := 1 - k) (by ring) (by ring) rfl,
      C.diff C.p4 C.p0 (x1 := -J) (x2 := 1 - c) (x3 := -k) (by ring) rfl (by ring),
      C.diff C.p3 C.p0 (x1 := -J) (x2 := -c) (x3 := -k) (by ring) (by ring) (by ring), det_pt, det_pt]
    have : 0 < (J + c + k - 1) * c * (det3 (y 5 - y 3) (y 4 - y 3) (y 6 - y 3) * det3 (y 5 - y 3) (y 4 - y 3) (y 6 - y 3)) :=
      mul_pos (mul_pos D2 c0) det2
    exact this.trans_eq (by ring)
  have W : MinimalityExtra.CentersOfABipyramid.Bal y U V :=
    ⟨C.a0, C.a1, C.a2, C.a3, C.a4, C.b0, C.b1, C.b2, C.b3, C.b4, o1, o4⟩
  obtain ⟨w, S, h1, -⟩ := MinimalityExtra.FiveWrongOrders.signs_4 W (MinimalityExtra.CentersOfABipyramid.cen_of hu)
  have det' : Minimality.det3 (y 5 - y 3) (y 4 - y 3) (y 6 - y 3) ≠ 0 := by
    have e : Minimality.det3 (y 5 - y 3) (y 4 - y 3) (y 6 - y 3) = det3 (y 5 - y 3) (y 4 - y 3) (y 6 - y 3) := by
      simp only [Minimality.det3_expand, det3]
    rw [e]; exact C.det
  obtain ⟨α, β, γ, hw⟩ := Minimality.EdgeShadow.exists_coords det' w
  replace hw : w = pt y α β γ := hw
  have pos : ∀ {G : ℝ³} {A B E : ℝ}, Form y G A B E → 0 < ⟪G, w⟫ → 0 < A * α + B * β + E * γ := by
    rintro G A B E ⟨l, l0, hf⟩ h
    rw [hw, hf] at h
    exact pos_of_mul_pos_right h l0.le
  have P0 := pos C.U0 S.ul
  have P1 := pos C.V0 S.vl
  have P2 := pos C.U2 S.uk
  have P3 := pos C.U1 h1
  set σ : ℝ := 1 - J - k + J * f with hσ
  have μ0 : 0 < m * (c + J * d) - σ * b := by
    have := mul_pos m0 e; have := mul_neg_of_neg_of_pos s b0; linarith
  have μ1 : 0 < (1 - J) * (b * f - d * m) := mul_pos (sub_pos.2 J1) D
  have μ2 : 0 < (1 - J) * (f * (c + J * d) - σ * d) := by
    refine mul_pos (sub_pos.2 J1) ?_
    have := mul_pos f0 e; have := mul_neg_of_neg_of_pos s d0; linarith
  have key : (m * c + b * k + d * m - b * f) * (c * f + d * (J + k - 1)) * α
      = (m * (c + J * d) - σ * b) * ((d * k + c * f) * α + f * (1 - J) * β + d * (1 - J) * γ)
        + (1 - J) * (b * f - d * m) * (((c + J * d) * (1 - f) + d * σ) * α + σ * β + (c + J * d) * γ)
        + (1 - J) * (f * (c + J * d) - σ * d) * (0 * α + -m * β + -b * γ) := by rw [hσ]; ring
  have : 0 < (m * c + b * k + d * m - b * f) * (c * f + d * (J + k - 1)) * α := by
    rw [key]; exact add_pos (add_pos (mul_pos μ0 P0) (mul_pos μ1 P1)) (mul_pos μ2 P2)
  have := pos_of_mul_pos_left this (by linarith : (0 : ℝ) ≤ α)
  have := pos_of_mul_pos_left this D1.le
  linarith

/-! ### All together -/

omit C in
/-- **The narrow case of two parallel faces.** A bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. With the
origin at the vertex `3` and the basis `5 - 3`, `4 - 3`, `6 - 3` the vertices `0`, `1`, `2` are `(J, c, k)`, `(1, -d, f)` and
`(1, -b, m)`. If the numbers satisfy the signs below and no view has the outline `0 5 2 6`, then every linear image of the
solid is locally Rupert. The last two inequalities say `1 - J - k + J f < 0` and `(b - d) + (f - m) (1 - J - c) / k < 0`. -/
theorem narrow_case :
  ∀ (y : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (J c k d f b m : ℝ),
    IsOuterNormal y {0, 1, 5} (U 0) → IsOuterNormal y {1, 2, 5} (U 1) → IsOuterNormal y {2, 3, 5} (U 2) →
    IsOuterNormal y {3, 4, 5} (U 3) → IsOuterNormal y {0, 4, 5} (U 4) →
    IsOuterNormal y {0, 1, 6} (V 0) → IsOuterNormal y {1, 2, 6} (V 1) → IsOuterNormal y {2, 3, 6} (V 2) →
    IsOuterNormal y {3, 4, 6} (V 3) → IsOuterNormal y {0, 4, 6} (V 4) →
    y 0 - y 3 = J • (y 5 - y 3) + c • (y 4 - y 3) + k • (y 6 - y 3) →
    y 1 - y 3 = (1 : ℝ) • (y 5 - y 3) - d • (y 4 - y 3) + f • (y 6 - y 3) →
    y 2 - y 3 = (1 : ℝ) • (y 5 - y 3) - b • (y 4 - y 3) + m • (y 6 - y 3) →
    det3 (y 5 - y 3) (y 4 - y 3) (y 6 - y 3) ≠ 0 →
    0 < J → J < 1 → 0 < c → 0 < k → 0 < d → d < b → d < f → 0 < m → m < b → m < f →
    1 - J - k + J * f < 0 →
    (b - d) * k + (1 - J - c) * (f - m) < 0 →
    (¬ ∃ u, HasOutline y u ![0, 5, 2, 6]) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (y i)) := by
  intro y U V J c k d f b m a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 v0 v1 v2 det J0 J1 c0 k0 d0 db df m0 mb mf s t hB
  have v1' : y 1 - y 3 = pt y 1 (-d) f := by rw [v1]; simp only [pt]; module
  have v2' : y 2 - y 3 = pt y 1 (-b) m := by rw [v2]; simp only [pt]; module
  have C : Chart y U V J c k d f b m := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, v0, v1', v2', det, J0, J1, c0, k0, d0, db, df, m0, mb, mf, s, t⟩
  have cJb := C.cJb hB
  have g := C.g
  have bb0 : 0 < b := d0.trans db
  have bb1 : b < 1 := by
    have : J * b < J * 1 := by linarith
    exact lt_of_mul_lt_mul_left this J0.le
  change Loc y
  by_cases hE : ∃ u, HasOutline y u ![3, 5, 0, 6]
  swap
  · refine C.twoLabels cJb ?_
    have h := C.mir.cJb fun ⟨u, h⟩ => hE ⟨u, C.mir_outline h⟩
    have D := C.bfdm
    have e1 : 1 - (1 - J) * (b / (b * f - d * m)) = (b * f - d * m - (1 - J) * b) / (b * f - d * m) := by
      have := D.ne'; field_simp
    rw [e1] at h
    have h' := (div_le_div_iff_of_pos_right D).1 h
    linarith
  by_cases hX : (J + c) * (f - 1) - (1 - d) * (k - 1) < 0
  · exact C.caseI cJb hX
  rw [not_lt] at hX
  have d1 : d < 1 := db.trans bb1
  have hw : 1 < k := by
    by_contra h
    rw [not_lt] at h
    have h1 : J * (f - 1) < k - 1 := by linarith
    have f1 : f < 1 := by
      have : J * (f - 1) < J * 0 := by linarith
      have := lt_of_mul_lt_mul_left this J0.le
      linarith
    have h2 := mul_le_mul_of_nonneg_left (show 1 - k ≤ J * (1 - f) by linarith) (sub_pos.2 d1).le
    have h3 := mul_lt_mul_of_pos_right (show (1 - d) * J < J + c by
      have := mul_pos d0 J0; linarith) (sub_pos.2 f1)
    linarith
  have hu : 1 < f := by
    have := mul_pos (sub_pos.2 d1) (sub_pos.2 hw)
    have : 0 < (J + c) * (f - 1) := by linarith
    have := pos_of_mul_pos_right this (by linarith)
    linarith
  by_cases hZ : 0 ≤ (c + b * J) * (f - 1) - (b - d) * (k - 1) - m * (c + J * d)
  · exact C.caseII cJb hu hw (C.centerE hE) hZ
  rw [not_le] at hZ
  rcases hX.lt_or_eq with hX | hX
  · exact C.caseIII cJb hu hw hX hZ
  · exact C.caseIV cJb hw hX.symm

end MinimalityExtra.NarrowParallelFaces

/-- info: 'MinimalityExtra.NarrowParallelFaces.narrow_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms NarrowParallelFaces.narrow_case
