module

public import MinimalityExtra.OneLabelViews
public import MinimalityExtra.EdgeShadowRules
public import MinimalityExtra.ViewAlongAnEdgeToTheOtherApex

/-!
# A bipyramid over a pentagon without three quadrilateral outlines: the shape

The pentagon is `0 1 2 3 4`, the apices are `5` and `6`. If no view has the quadrilateral around `4`, `0` or `1` as its outline,
and the solid is not locally Rupert for some metric, then the nine numbers of the ten faces satisfy `EdgeToTheOtherApex.Shape`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.ShapeWithoutThreeQuadrilaterals

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring outline_of)
open SweepThroughAFace (view inner_view ValuesAnyG)
open EdgeViewOfABipyramid (rename)
open EdgeToTheOtherApex (Shape)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 R G N vp ve vg : ℝ}

/-- What the faces, the balance of `3` and the label at `3` say about the numbers. -/
structure Label (a b m i d f J c k H s0 s1 : ℝ) : Prop where
  a0 : 0 < a
  b0 : 0 < b
  m0 : 0 < m
  i0 : 0 < i
  d0 : 0 < d
  f0 : 0 < f
  c0 : 0 < c
  k0 : 0 < k
  iJ : i < J
  J1 : J < 1
  e1 : J * H + c * s0 + k = 1
  e2 : i * H - d * s0 + f = 1
  es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k
  s10 : 0 < s1
  s01 : s1 < s0
  s11 : s1 < 1
  R1 : 1 - J < c * s1 + k
  mb : b * s1 < m
  v1 : 1 - f - i * (a - m) < (i * b - d) * s1
  di : d < i * b
  L0 : d * m < b * f

/-! ## The three outlines -/

/-- A view in which the outline is the quadrilateral around `4`. -/
private theorem outline_four (W : Ring x U V a b m i d f J c k) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N) (vp ve vg : ℝ)
    (h3 : 0 < -vg) (h4 : 0 < vp + ve + (1 - J - c) / k * vg) (h9 : 0 < (1 - c - k) / J * vp + ve + vg) (h8 : 0 < -vp)
    (h2 : -(m / b) * ve - vg < 0) (h0 : R * vp + s1 * ve + vg < 0) (h5 : H * vp + s0 * ve + vg < 0) (h7 : -vp - ve / b < 0) :
    ∃ u, HasOutline x u ![3, 5, 0, 6] := by
  have P3 : 0 < ⟪U 3, view x vp ve vg⟫ := by obtain ⟨t, t0, h⟩ := Vs.u3; rw [h]; exact mul_pos t0 h3
  have P4 : 0 < ⟪U 4, view x vp ve vg⟫ := by obtain ⟨t, t0, h⟩ := Vs.u4; rw [h]; exact mul_pos t0 h4
  have P9 : 0 < ⟪V 4, view x vp ve vg⟫ := by obtain ⟨t, t0, h⟩ := Vs.v4; rw [h]; exact mul_pos t0 h9
  have P8 : 0 < ⟪V 3, view x vp ve vg⟫ := by obtain ⟨t, t0, h⟩ := Vs.v3; rw [h]; exact mul_pos t0 h8
  have N2 : ⟪U 2, view x vp ve vg⟫ < 0 := by obtain ⟨t, t0, h⟩ := Vs.u2; rw [h]; exact mul_neg_of_pos_of_neg t0 h2
  have N0 : ⟪U 0, view x vp ve vg⟫ < 0 := by obtain ⟨t, t0, h⟩ := Vs.u0; rw [h]; exact mul_neg_of_pos_of_neg t0 h0
  have N5 : ⟪V 0, view x vp ve vg⟫ < 0 := by obtain ⟨t, t0, h⟩ := Vs.v0; rw [h]; exact mul_neg_of_pos_of_neg t0 h5
  have N7 : ⟪V 2, view x vp ve vg⟫ < 0 := by obtain ⟨t, t0, h⟩ := Vs.v2; rw [h]; exact mul_neg_of_pos_of_neg t0 h7
  have u0 : view x vp ve vg ≠ 0 := fun e => by rw [e, inner_zero_right] at P3; exact lt_irrefl _ P3
  refine ⟨_, outline_of W u0 _ ![3, 4, 9, 8] ![2, 0, 5, 7] (fun j => ?_) (fun j => ?_) (by unfold StoppedWall.ringFaces; decide)⟩
  · fin_cases j
    exacts [P3, P4, P9, P8]
  · fin_cases j
    exacts [N2, N0, N5, N7]

/-- A view in which the outline is the quadrilateral around `0`. -/
private theorem outline_zero (W : Ring x U V a b m i d f J c k) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N) (vp ve vg : ℝ)
    (h4 : 0 < vp + ve + (1 - J - c) / k * vg) (h0 : 0 < R * vp + s1 * ve + vg) (h5 : 0 < H * vp + s0 * ve + vg) (h9 : 0 < (1 - c - k) / J * vp + ve + vg)
    (h3 : -vg < 0) (h1 : vp + (m * G + 1 - a) / b * ve + G * vg < 0) (h6 : N * vp + (N + m - a) / b * ve + vg < 0) (h8 : -vp < 0) :
    ∃ u, HasOutline x u ![4, 5, 1, 6] := by
  have P4 : 0 < ⟪U 4, view x vp ve vg⟫ := by obtain ⟨t, t0, h⟩ := Vs.u4; rw [h]; exact mul_pos t0 h4
  have P0 : 0 < ⟪U 0, view x vp ve vg⟫ := by obtain ⟨t, t0, h⟩ := Vs.u0; rw [h]; exact mul_pos t0 h0
  have P5 : 0 < ⟪V 0, view x vp ve vg⟫ := by obtain ⟨t, t0, h⟩ := Vs.v0; rw [h]; exact mul_pos t0 h5
  have P9 : 0 < ⟪V 4, view x vp ve vg⟫ := by obtain ⟨t, t0, h⟩ := Vs.v4; rw [h]; exact mul_pos t0 h9
  have N3 : ⟪U 3, view x vp ve vg⟫ < 0 := by obtain ⟨t, t0, h⟩ := Vs.u3; rw [h]; exact mul_neg_of_pos_of_neg t0 h3
  have N1 : ⟪U 1, view x vp ve vg⟫ < 0 := by obtain ⟨t, t0, h⟩ := Vs.u1; rw [h]; exact mul_neg_of_pos_of_neg t0 h1
  have N6 : ⟪V 1, view x vp ve vg⟫ < 0 := by obtain ⟨t, t0, h⟩ := Vs.v1; rw [h]; exact mul_neg_of_pos_of_neg t0 h6
  have N8 : ⟪V 3, view x vp ve vg⟫ < 0 := by obtain ⟨t, t0, h⟩ := Vs.v3; rw [h]; exact mul_neg_of_pos_of_neg t0 h8
  have u0 : view x vp ve vg ≠ 0 := fun e => by rw [e, inner_zero_right] at P4; exact lt_irrefl _ P4
  refine ⟨_, outline_of W u0 _ ![4, 0, 5, 9] ![3, 1, 6, 8] (fun j => ?_) (fun j => ?_) (by unfold StoppedWall.ringFaces; decide)⟩
  · fin_cases j
    exacts [P4, P0, P5, P9]
  · fin_cases j
    exacts [N3, N1, N6, N8]

/-- A view in which the outline is the quadrilateral around `1`. -/
private theorem outline_one (W : Ring x U V a b m i d f J c k) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N) (vp ve vg : ℝ)
    (h0 : 0 < R * vp + s1 * ve + vg) (h1 : 0 < vp + (m * G + 1 - a) / b * ve + G * vg) (h6 : 0 < N * vp + (N + m - a) / b * ve + vg) (h5 : 0 < H * vp + s0 * ve + vg)
    (h4 : vp + ve + (1 - J - c) / k * vg < 0) (h2 : -(m / b) * ve - vg < 0) (h7 : -vp - ve / b < 0) (h9 : (1 - c - k) / J * vp + ve + vg < 0) :
    ∃ u, HasOutline x u ![0, 5, 2, 6] := by
  have P0 : 0 < ⟪U 0, view x vp ve vg⟫ := by obtain ⟨t, t0, h⟩ := Vs.u0; rw [h]; exact mul_pos t0 h0
  have P1 : 0 < ⟪U 1, view x vp ve vg⟫ := by obtain ⟨t, t0, h⟩ := Vs.u1; rw [h]; exact mul_pos t0 h1
  have P6 : 0 < ⟪V 1, view x vp ve vg⟫ := by obtain ⟨t, t0, h⟩ := Vs.v1; rw [h]; exact mul_pos t0 h6
  have P5 : 0 < ⟪V 0, view x vp ve vg⟫ := by obtain ⟨t, t0, h⟩ := Vs.v0; rw [h]; exact mul_pos t0 h5
  have N4 : ⟪U 4, view x vp ve vg⟫ < 0 := by obtain ⟨t, t0, h⟩ := Vs.u4; rw [h]; exact mul_neg_of_pos_of_neg t0 h4
  have N2 : ⟪U 2, view x vp ve vg⟫ < 0 := by obtain ⟨t, t0, h⟩ := Vs.u2; rw [h]; exact mul_neg_of_pos_of_neg t0 h2
  have N7 : ⟪V 2, view x vp ve vg⟫ < 0 := by obtain ⟨t, t0, h⟩ := Vs.v2; rw [h]; exact mul_neg_of_pos_of_neg t0 h7
  have N9 : ⟪V 4, view x vp ve vg⟫ < 0 := by obtain ⟨t, t0, h⟩ := Vs.v4; rw [h]; exact mul_neg_of_pos_of_neg t0 h9
  have u0 : view x vp ve vg ≠ 0 := fun e => by rw [e, inner_zero_right] at P0; exact lt_irrefl _ P0
  refine ⟨_, outline_of W u0 _ ![0, 1, 6, 5] ![4, 2, 7, 9] (fun j => ?_) (fun j => ?_) (by unfold StoppedWall.ringFaces; decide)⟩
  · fin_cases j
    exacts [P0, P1, P6, P5]
  · fin_cases j
    exacts [N4, N2, N7, N9]

/-! ## The numbers of the three views -/

private theorem ev_pos {z : ℝ} (g : ℝ → ℝ) (c : Continuous g) (h : 0 < g z) : ∀ᶠ t in 𝓝[>] z, 0 < g t :=
  ((c.tendsto z).eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds

private theorem ev_pos_left {z : ℝ} (g : ℝ → ℝ) (c : Continuous g) (h : 0 < g z) : ∀ᶠ t in 𝓝[<] z, 0 < g t :=
  ((c.tendsto z).eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds

/-- The view `e - x p - z g` when `r > s0`. -/
private theorem numbers_high {r F I : ℝ} (b0 : 0 < b) (s10 : 0 < s1) (s01 : s1 < s0) (s00 : s0 < 1) (F1 : F < 1) (rs : s0 < r) :
    ∃ p z : ℝ, 0 < p ∧ 0 < z ∧ z < r ∧ p < 1 / b ∧ F * z + p < 1 ∧ I * p + z < 1 ∧ s1 < R * p + z ∧ s0 < H * p + z := by
  obtain ⟨z, z1, z2⟩ := exists_between (lt_min rs s00)
  have zr := z2.trans_le (min_le_left _ _)
  have z3 := z2.trans_le (min_le_right _ _)
  have z0 : 0 < z := (s10.trans s01).trans z1
  have Fz : F * z < 1 := by
    have := mul_le_mul_of_nonneg_right F1.le z0.le
    linarith
  have h := ((((ev_pos (z := 0) (fun p => 1 / b - p) (by fun_prop) (by simpa using b0)).and
    (ev_pos (fun p => 1 - F * z - p) (by fun_prop) (by simpa using Fz))).and
    (ev_pos (fun p => 1 - I * p - z) (by fun_prop) (by simpa using z3))).and
    (ev_pos (fun p => R * p + z - s1) (by fun_prop) (by simpa using s01.trans z1))).and
    (ev_pos (fun p => H * p + z - s0) (by fun_prop) (by simpa using z1))
  obtain ⟨p, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, p0⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨p, z, p0, z0, zr, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The view `e - x p - z g` with `z` just below `r`, when `H * X + r > s0`. -/
private theorem numbers_low {r F I : ℝ} (r0 : 0 < r) (rs : r ≤ s0) (s1r : s1 < r) (s00 : s0 < 1) (H0 : 0 < H) (IH : I < H) (R0 : 0 ≤ R)
    (h : s0 < H * min (1 / b) (1 - F * r) + r) :
    ∃ p z : ℝ, 0 < p ∧ 0 < z ∧ z < r ∧ p < 1 / b ∧ F * z + p < 1 ∧ I * p + z < 1 ∧ s1 < R * p + z ∧ s0 < H * p + z := by
  obtain ⟨q, hq⟩ : ∃ q, q = (s0 - r) / H := ⟨_, rfl⟩
  have q0 : 0 ≤ q := hq ▸ div_nonneg (by linarith) H0.le
  have Hq : H * q = s0 - r := by rw [hq, mul_div_cancel₀ _ H0.ne']
  have qX : q < min (1 / b) (1 - F * r) := lt_of_mul_lt_mul_left (a := H) (by linarith) H0.le
  have q1 := qX.trans_le (min_le_left _ _)
  have q2 := qX.trans_le (min_le_right _ _)
  have q3 : I * q + r < 1 := by
    have := mul_le_mul_of_nonneg_right IH.le q0
    linarith
  have h' := ((ev_pos (z := q) (fun p => 1 / b - p) (by fun_prop) (by linarith)).and
    (ev_pos (fun p => 1 - F * r - p) (by fun_prop) (by linarith))).and
    (ev_pos (fun p => 1 - I * p - r) (by fun_prop) (by linarith))
  obtain ⟨p, ⟨⟨h1, h2⟩, h3⟩, qp⟩ := (h'.and self_mem_nhdsWithin).exists
  have qp : q < p := qp
  have p0 : 0 < p := q0.trans_lt qp
  have Hp : s0 - r < H * p := Hq ▸ mul_lt_mul_of_pos_left qp H0
  have Rp : 0 ≤ R * p := mul_nonneg R0 p0.le
  have k := ((((ev_pos_left (z := r) (fun z => z) continuous_id r0).and
    (ev_pos_left (fun z => 1 - F * z - p) (by fun_prop) (by linarith))).and
    (ev_pos_left (fun z => 1 - I * p - z) (by fun_prop) (by linarith))).and
    (ev_pos_left (fun z => R * p + z - s1) (by fun_prop) (by linarith))).and
    (ev_pos_left (fun z => H * p + z - s0) (by fun_prop) (by linarith))
  obtain ⟨z, ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, zr⟩ := (k.and self_mem_nhdsWithin).exists
  exact ⟨p, z, p0, k1, zr, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The view `e + t (p + g)` when `G ≤ 0` and `v < 0`. -/
private theorem numbers_zero {F I u v : ℝ} (s10 : 0 < s1) (s00 : 0 < s0) (u0 : u < 0) (v0 : v < 0) :
    ∃ t : ℝ, 0 < t ∧ 0 < t + 1 + F * t ∧ 0 < R * t + s1 + t ∧ 0 < H * t + s0 + t ∧ 0 < I * t + 1 + t ∧ t + u + G * t < 0 ∧ N * t + v + t < 0 := by
  have h := (((((ev_pos (z := 0) (fun t => t + 1 + F * t) (by fun_prop) (by norm_num)).and
    (ev_pos (fun t => R * t + s1 + t) (by fun_prop) (by simpa using s10))).and
    (ev_pos (fun t => H * t + s0 + t) (by fun_prop) (by simpa using s00))).and
    (ev_pos (fun t => I * t + 1 + t) (by fun_prop) (by norm_num))).and
    (ev_pos (fun t => -(t + u + G * t)) (by fun_prop) (by simpa using u0))).and
    (ev_pos (fun t => -(N * t + v + t)) (by fun_prop) (by simpa using v0))
  obtain ⟨t, ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, t0⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨t, t0, h1, h2, h3, h4, by linarith, by linarith⟩

/-- The view `l p - b e + t g` with `l` just above `1`, from a value of `t`. -/
private theorem view_one (W : Ring x U V a b m i d f J c k) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N) {t : ℝ} (b0 : 0 < b)
    (h0 : 0 < R - b * s1 + t) (h1 : 0 < a + G * (t - m)) (h6 : 0 < a + t - m) (h5 : 0 < H - b * s0 + t)
    (h4 : 1 - b + (1 - J - c) / k * t < 0) (h2 : m < t) (h9 : (1 - c - k) / J - b + t < 0) : ∃ u, HasOutline x u ![0, 5, 2, 6] := by
  have h := (((((ev_pos (z := 1) (fun l => R * l - b * s1 + t) (by fun_prop) (by simpa using h0)).and
    (ev_pos (fun l => l + a - 1 + G * (t - m)) (by fun_prop) (by simpa using h1))).and
    (ev_pos (fun l => N * l - (N + m - a) + t) (by fun_prop) (by
      have e : N * 1 - (N + m - a) + t = a + t - m := by ring
      rw [e]; exact h6))).and
    (ev_pos (fun l => H * l - b * s0 + t) (by fun_prop) (by simpa using h5))).and
    (ev_pos (fun l => -(l - b + (1 - J - c) / k * t)) (by fun_prop) (by linarith))).and
    (ev_pos (fun l => -((1 - c - k) / J * l - b + t)) (by fun_prop) (by linarith))
  obtain ⟨l, ⟨⟨⟨⟨⟨k0, k1⟩, k6⟩, k5⟩, k4⟩, k9⟩, l1⟩ := (h.and self_mem_nhdsWithin).exists
  have l1 : 1 < l := l1
  have bb : b * ((m * G + 1 - a) / b) = m * G + 1 - a := mul_div_cancel₀ _ b0.ne'
  have bv : b * ((N + m - a) / b) = N + m - a := mul_div_cancel₀ _ b0.ne'
  refine outline_one W Vs l (-b) t (by linarith) ?_ ?_ (by linarith) (by linarith) ?_ ?_ (by linarith)
  · have e : l + (m * G + 1 - a) / b * -b + G * t = l + a - 1 + G * (t - m) := by linear_combination -bb
    rw [e]; exact k1
  · have e : N * l + (N + m - a) / b * -b + t = N * l - (N + m - a) + t := by linear_combination -bv
    rw [e]; exact k6
  · have e : -(m / b) * -b - t = m - t := by field_simp
    rw [e]; linarith
  · have e : -l - -b / b = 1 - l := by rw [neg_div, div_self b0.ne']; ring
    rw [e]; linarith

/-! ## Algebra -/

/-- If `I ≥ b - m` and there is no view of the first kind, then `b J + c < 1` and `b k > m (1 - c)`. -/
private theorem wrong_side (b0 : 0 < b) (m0 : 0 < m) (k0 : 0 < k) (J0 : 0 < J) (rs : m / b ≤ s0) (s00 : s0 < 1)
    (IH : (1 - c - k) / J < H) (F1 : (1 - J - c) / k < 1) (I1 : (1 - c - k) / J < 1) (E : 0 < H → H * min (1 / b) (1 - (1 - J - c) / k * (m / b)) + m / b ≤ s0)
    (h : b - m ≤ (1 - c - k) / J) : b * J + c < 1 ∧ m * (1 - c) < b * k := by
  obtain ⟨r, hr⟩ : ∃ r, r = m / b := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = (1 - J - c) / k := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = (1 - c - k) / J := ⟨_, rfl⟩
  have br : b * r = m := by rw [hr, mul_div_cancel₀ _ b0.ne']
  have kF : k * F = 1 - J - c := by rw [hF, mul_div_cancel₀ _ k0.ne']
  have JI : J * I = 1 - c - k := by rw [hI, mul_div_cancel₀ _ J0.ne']
  rw [← hr] at rs E
  rw [← hI] at IH I1 h
  rw [← hF] at F1 E
  have r0 : 0 < r := hr ▸ div_pos m0 b0
  have r1 : r < 1 := rs.trans_lt s00
  have I0 : 0 < I := by
    have := mul_pos b0 (sub_pos.2 r1)
    linarith
  have H0 : 0 < H := I0.trans IH
  have Fr : F * r < 1 := by
    have := mul_le_mul_of_nonneg_right F1.le r0.le
    linarith
  have E := E H0
  have X : 1 - F * r < 1 / b := by
    by_contra! hX
    rw [min_eq_left hX] at E
    have h1 : 1 - r ≤ I * (1 / b) := by
      rw [mul_one_div, le_div_iff₀ b0]; linarith
    have h2 : I * (1 / b) ≤ H * (1 / b) := mul_le_mul_of_nonneg_right IH.le (one_div_pos.2 b0).le
    linarith
  rw [min_eq_right X.le] at E
  have h1 : I * (1 - F * r) + r < 1 := by
    have := mul_lt_mul_of_pos_right IH (sub_pos.2 Fr)
    linarith
  have key : (1 - c) * r < k := by
    have h2 := mul_lt_mul_of_pos_left h1 k0
    have h3 : 0 < (1 - I) * (k - (1 - c) * r) := by
      have e : (1 - I) * (k - (1 - c) * r) = k - k * (I * (1 - F * r) + r) - I * r * (k * F - (1 - J - c)) + r * (J * I - (1 - c - k)) := by ring
      rw [e, kF, JI]; linarith
    exact sub_pos.1 (pos_of_mul_pos_right h3 (sub_pos.2 I1).le)
  constructor
  · have h2 : J * (b - m) ≤ J * I := mul_le_mul_of_nonneg_left h J0.le
    have h3 : 0 < (1 - c - J * b) * (1 - r) := by
      have e : (1 - c - J * b) * (1 - r) = (1 - c - J * (b - b * r)) - (1 - c) * r := by ring
      rw [e, br]; linarith
    have := pos_of_mul_pos_left h3 (sub_pos.2 r1).le
    linarith
  · have h2 := mul_lt_mul_of_pos_left key b0
    have e : b * ((1 - c) * r) = m * (1 - c) := by rw [← br]; ring
    linarith

/-- With `G ≤ 0`, `v ≥ 0` and `N > 0 → I ≤ 0`, the case `b ≤ 1` or `b J + c ≤ 1` gives a view of the first kind. -/
private theorem negative_side {F I v : ℝ} (b0 : 0 < b) (m0 : 0 < m) (i0 : 0 < i) (d0 : 0 < d) (c0 : 0 < c) (k0 : 0 < k) (iJ : i < J) (J1 : J < 1)
    (di : d < i * b) (a1 : 1 < a) (am : a - 1 < m) (rs : m / b ≤ s0) (s00 : s0 < 1) (H1 : H < 1) (hH : i * (H - N) = d * (s0 - v)) (vs : v < s0)
    (bv : b * v = N + m - a) (v0 : 0 ≤ v) (K : b * (1 - i) ≤ d * (a - 1)) (kF : k * F = 1 - J - c) (JI : J * I = 1 - c - k)
    (nar : 0 < N → 0 < I → False) (E : 0 < H → H * min (1 / b) (1 - F * (m / b)) + m / b ≤ s0)
    (hb : b ≤ 1 ∨ b * J + c ≤ 1) : False := by
  obtain ⟨r, hr⟩ : ∃ r, r = m / b := ⟨_, rfl⟩
  have br : b * r = m := by rw [hr, mul_div_cancel₀ _ b0.ne']
  rw [← hr] at rs E
  have r0 : 0 < r := hr ▸ div_pos m0 b0
  have r1 : r < 1 := rs.trans_lt s00
  have s0p : 0 < s0 := r0.trans_le rs
  have i1 : i < 1 := iJ.trans J1
  have J0 : 0 < J := i0.trans iJ
  have mb : m < b := by
    have := mul_lt_mul_of_pos_left r1 b0
    linarith
  have mbs : m ≤ b * s0 := br ▸ mul_le_mul_of_nonneg_left rs b0.le
  -- `b i < 1`
  have bi : b * i < 1 := by
    rcases hb with h | h
    · have := mul_le_mul_of_nonneg_right h i0.le
      linarith
    · have := mul_lt_mul_of_pos_left iJ b0
      linarith
  have β : 1 - i < i * (a - 1) := by
    have h1 := mul_lt_mul_of_pos_right di (sub_pos.2 a1)
    have h2 : b * (1 - i) < b * (i * (a - 1)) := by linarith
    exact lt_of_mul_lt_mul_left h2 b0.le
  have ab : b < a := by
    have h1 : i * b < i * a := by linarith
    exact lt_of_mul_lt_mul_left h1 i0.le
  have Nm : a - m ≤ N := by
    have := mul_nonneg b0.le v0
    linarith
  have N0 : 0 < N := by linarith
  have I0 : I ≤ 0 := not_lt.1 (nar N0)
  have ds : 0 < d * (s0 - v) := mul_pos d0 (sub_pos.2 vs)
  have HN : N < H := by
    have : 0 < i * (H - N) := hH ▸ ds
    exact sub_pos.1 (pos_of_mul_pos_right this i0.le)
  have H0 : 0 < H := N0.trans HN
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = d / i := ⟨_, rfl⟩
  have iδ : i * δ = d := by rw [hδ, mul_div_cancel₀ _ i0.ne']
  have δ0 : 0 < δ := hδ ▸ div_pos d0 i0
  have dδ : d ≤ δ := by
    have := mul_le_mul_of_nonneg_right i1.le δ0.le
    linarith
  have δb : δ < b := lt_of_mul_lt_mul_left (a := i) (by linarith) i0.le
  have Hδ : a - m + δ * s0 ≤ H := by
    have e : H = N + δ * (s0 - v) := by
      have h : i * (H - N - δ * (s0 - v)) = 0 := by linear_combination hH - (s0 - v) * iδ
      have := (mul_eq_zero.1 h).resolve_left i0.ne'
      linarith
    have := mul_nonneg (sub_pos.2 δb).le v0
    linarith
  have δs : 0 < δ * s0 := mul_pos δ0 s0p
  have E := E H0
  rcases le_total (1 / b) (1 - F * r) with hX | hX
  · rw [min_eq_left hX] at E
    have h := mul_le_mul_of_nonneg_left E b0.le
    have e : b * (H * (1 / b) + r) = H + m := by rw [← br]; field_simp
    have := mul_lt_mul_of_pos_left s00 b0
    linarith
  · rw [min_eq_right hX] at E
    have h := mul_le_mul_of_nonneg_left E b0.le
    have e : b * (H * (1 - F * r) + r) = b * H + m - H * F * m := by rw [← br]; ring
    have h1 : b ≤ b * (a - m) + m := by
      have h2 : 0 ≤ b * (a - 1) - m * (b - 1) := by
        rcases le_total b 1 with h | h
        · have := mul_nonneg b0.le (sub_pos.2 a1).le
          have := mul_nonpos_of_nonneg_of_nonpos m0.le (sub_nonpos.2 h)
          linarith
        · have := mul_le_mul mb.le (show b - 1 ≤ a - 1 by linarith) (sub_nonneg.2 h) b0.le
          linarith
      linarith
    have h3 : H * F * m ≤ b * (δ * s0) := by
      rcases le_or_gt F 0 with hF | hF
      · have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos H0.le hF) m0.le
        have := mul_pos b0 δs
        linarith
      · have k1 : 1 - c ≤ k := by
          have := mul_nonpos_of_nonneg_of_nonpos J0.le I0
          linarith
        have h4 : 0 < 1 - J - c := kF ▸ mul_pos k0 hF
        have h5 : F ≤ 1 - J := by
          have h6 : F * k ≤ (1 - J) * k := by
            have h7 := mul_le_mul_of_nonneg_left k1 (sub_pos.2 J1).le
            have h8 := mul_nonneg J0.le c0.le
            linarith
          exact le_of_mul_le_mul_right h6 k0
        have d1 : 1 - i < d := by
          have h6 := mul_lt_mul_of_pos_left (show a - 1 < b from am.trans mb) d0
          have h7 : b * (1 - i) < b * d := by linarith
          exact lt_of_mul_lt_mul_left h7 b0.le
        have h9 : H * F ≤ δ := by
          have := mul_le_mul_of_nonneg_right H1.le hF.le
          linarith
        have h10 := mul_le_mul h9 mbs m0.le δ0.le
        linarith
    have h11 := mul_le_mul_of_nonneg_left Hδ b0.le
    have := mul_lt_mul_of_pos_left s00 b0
    linarith

/-- A value of `t` for `view_one` when `b J + c > 1`. -/
private theorem number_t {F I : ℝ} (b0 : 0 < b) (m0 : 0 < m) (k0 : 0 < k) (kF : k * F = 1 - J - c) (JI : J * I = 1 - c - k)
    (M : 1 < b * J + c) (I1 : I < 1) (IH : I < H) (s00 : s0 < 1) (R1 : 1 < R) (bs : b * s1 < m) (a0 : 0 < a) (tI : m < b - I)
    (G1 : G < 1) (case : 0 < G ∨ G ≤ 0 ∧ 1 < b ∧ 0 < a + G * (b * s0 - H - m)) :
    ∃ t : ℝ, 0 < R - b * s1 + t ∧ 0 < a + G * (t - m) ∧ 0 < a + t - m ∧ 0 < H - b * s0 + t ∧ 1 - b + F * t < 0 ∧ m < t ∧ I - b + t < 0 := by
  have U4 : 1 - b + F * (b - I) < 0 := by
    have e : k * (1 - b + F * (b - I)) = (1 - (b * J + c)) * (1 - I) := by
      have h : k * (1 - b + F * (b - I)) = (1 - (b * J + c)) * (1 - I) + (k * F - (1 - J - c)) * (b - I) + (1 - b) * (J * I - (1 - c - k)) := by ring
      rw [h, kF, JI]; ring
    have h : k * (1 - b + F * (b - I)) < 0 := e ▸ mul_neg_of_neg_of_pos (by linarith) (by linarith)
    exact neg_of_mul_neg_right h k0.le
  have V0 : b * s0 - H < b - I := by
    have := mul_lt_mul_of_pos_left s00 b0
    linarith
  rcases case with G0 | ⟨G0, b1, g0⟩
  · have h := (((ev_pos_left (z := b - I) (fun t => t - m) (by fun_prop) (by linarith)).and
      (ev_pos_left (fun t => a + G * (t - m)) (by fun_prop) (by
        have := mul_pos G0 (sub_pos.2 tI); linarith))).and
      (ev_pos_left (fun t => H - b * s0 + t) (by fun_prop) (by linarith))).and
      (ev_pos_left (fun t => -(1 - b + F * t)) (by fun_prop) (by linarith))
    obtain ⟨t, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := (h.and self_mem_nhdsWithin).exists
    have h5 : t < b - I := h5
    exact ⟨t, by linarith, h2, by linarith, h3, by linarith, by linarith, by linarith⟩
  · obtain ⟨q, hq⟩ : ∃ q, q = max m (b * s0 - H) := ⟨_, rfl⟩
    have qm : m ≤ q := hq ▸ le_max_left _ _
    have qs : b * s0 - H ≤ q := hq ▸ le_max_right _ _
    have qI : q < b - I := hq ▸ max_lt tI V0
    have q4 : 1 - b + F * q < 0 := by
      rcases le_or_gt F 0 with h | h
      · have := mul_nonpos_of_nonpos_of_nonneg h (m0.le.trans qm)
        linarith
      · have := mul_lt_mul_of_pos_left qI h
        linarith
    have q1 : 0 < a + G * (q - m) := by
      rcases max_choice m (b * s0 - H) with h | h
      · rw [hq, h, sub_self, mul_zero, add_zero]; exact a0
      · rw [hq, h]; exact g0
    have h := ((ev_pos (z := q) (fun t => a + G * (t - m)) (by fun_prop) q1).and
      (ev_pos (fun t => -(1 - b + F * t)) (by fun_prop) (by linarith))).and
      (ev_pos (fun t => b - I - t) (by fun_prop) (by linarith))
    obtain ⟨t, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (h.and self_mem_nhdsWithin).exists
    have h4 : q < t := h4
    exact ⟨t, by linarith, h1, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ## The shape -/

/-- The balance of `4`: `d + 1 < i + f`. -/
private theorem balance_four {y : Fin 7 → ℝ³} (W : Ring y U V a b m i d f J c k) (h0 : 0 < J + c + k - 1)
    (o : 0 < det3 (y 5 - y 4) (y 6 - y 4) (y 0 - y 4) * det3 (y 5 - y 4) (y 6 - y 4) (y 1 - y 4)) : d + 1 < i + f := by
  have key : ∀ (y3 y4 y5 y6 z : ℝ³) (α β γ : ℝ), z - y3 = α • (y5 - y3) + β • (y4 - y3) + γ • (y6 - y3) →
      det3 (y5 - y4) (y6 - y4) (z - y4) = (α + β + γ - 1) * det3 (y5 - y3) (y6 - y3) (y4 - y3) := fun y3 y4 y5 y6 z α β γ h => by
    have e1 : y5 - y4 = (y5 - y3) - (y4 - y3) := by abel
    have e2 : y6 - y4 = (y6 - y3) - (y4 - y3) := by abel
    have e3 : z - y4 = (z - y3) - (y4 - y3) := by abel
    rw [e1, e2, e3, h]
    generalize y5 - y3 = p, y4 - y3 = q, y6 - y3 = g
    simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h1 := key (y 3) (y 4) (y 5) (y 6) (y 0) J c k W.hA
  have h2 := key (y 3) (y 4) (y 5) (y 6) (y 1) i (-d) f (by rw [W.hB]; module)
  rw [h1, h2] at o
  have pos : 0 < (J + c + k - 1) * (i + -d + f - 1) := by
    refine pos_of_mul_pos_left (b := det3 (y 5 - y 3) (y 6 - y 3) (y 4 - y 3) ^ 2) (by linear_combination o) (sq_nonneg _)
  linarith [pos_of_mul_pos_right pos h0.le]

/-- The balance of `2`: the vertices `0` and `1` are on the same side of the plane of `2`, `5`, `6`. -/
private theorem balance_two {y : Fin 7 → ℝ³} (W : Ring y U V a b m i d f J c k) (h1 : 0 < b * (i + f - 1) - d * (m - a + 1))
    (o : 0 < det3 (y 5 - y 2) (y 6 - y 2) (y 1 - y 2) * det3 (y 5 - y 2) (y 6 - y 2) (y 0 - y 2)) :
    0 < b * (J + k - 1) + c * (m - a + 1) := by
  have key : ∀ (y2 y3 y4 y5 y6 z : ℝ³) (α β γ : ℝ), y5 - y3 = a • (y2 - y3) + b • (y4 - y3) - m • (y6 - y3) →
      z - y3 = α • (y5 - y3) + β • (y4 - y3) + γ • (y6 - y3) →
      det3 (y5 - y2) (y6 - y2) (z - y2) = (b * (α + γ - 1) + β * (m - a + 1)) * -det3 (y2 - y3) (y6 - y3) (y4 - y3) := fun y2 y3 y4 y5 y6 z α β γ h h' => by
    have e1 : y5 - y2 = (y5 - y3) - (y2 - y3) := by abel
    have e2 : y6 - y2 = (y6 - y3) - (y2 - y3) := by abel
    have e3 : z - y2 = (z - y3) - (y2 - y3) := by abel
    rw [e1, e2, e3, h', h]
    generalize y2 - y3 = p, y4 - y3 = q, y6 - y3 = g
    simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have k0 := key (y 2) (y 3) (y 4) (y 5) (y 6) (y 0) J c k W.hm W.hA
  have k1 := key (y 2) (y 3) (y 4) (y 5) (y 6) (y 1) i (-d) f W.hm (by rw [W.hB]; module)
  rw [k0, k1] at o
  have pos : 0 < (b * (J + k - 1) + c * (m - a + 1)) * (b * (i + f - 1) - d * (m - a + 1)) :=
    pos_of_mul_pos_left (b := det3 (y 2 - y 3) (y 6 - y 3) (y 4 - y 3) ^ 2) (by linear_combination o) (sq_nonneg _)
  exact pos_of_mul_pos_left pos h1.le

/-- The theorem on an apex edge at a narrow vertex, applied to the edge at `2` in both orientations of the apices. -/
private theorem narrow {y : Fin 7 → ℝ³} (W : Ring y U V a b m i d f J c k)
    (bC : 0 ≤ det3 (y 5 - y 2) (y 6 - y 2) (y 3 - y 2) * det3 (y 5 - y 2) (y 6 - y 2) (y 4 - y 2))
    (hL : ¬ ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => A (y j))) :
    (0 < ⟪U 4, y 6 - y 3⟫ → 0 < ⟪U 1, y 6 - y 3⟫ → False) ∧ (0 < ⟪V 4, y 5 - y 3⟫ → 0 < ⟪V 1, y 5 - y 3⟫ → False) := by
  have im : ∀ (σ : Fin 7 → Fin 7), univ.image σ = univ → (∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => A (y (σ j)))) → False := by
    intro σ hσ h
    refine hL fun A => ?_
    have e : (univ.image fun j => A (y (σ j))) = univ.image fun j => A (y j) := by
      conv_rhs => rw [← hσ, image_image]
      rfl
    exact e ▸ h A
  refine ⟨fun h2 h4 => ?_, fun h2 h4 => ?_⟩
  · have sw : ∀ p q r s : ℝ³, det3 p q r * det3 p q s = det3 q p r * det3 q p s := fun p q r s => by simp only [det3]; ring
    refine im ![2, 3, 4, 0, 1, 6, 5] (by decide) ?_
    exact bipyramidWithAnApexEdgeAtANarrowVertexIsLocallyRupert (fun j => y (![2, 3, 4, 0, 1, 6, 5] j)) (fun j => V (j + 2)) (fun j => U (j + 2))
      (rename W.b2 ![2, 3, 4, 0, 1, 6, 5] (by decide)) (rename W.b3 ![2, 3, 4, 0, 1, 6, 5] (by decide)) (rename W.a2 ![2, 3, 4, 0, 1, 6, 5] (by decide))
      (rename W.a3 ![2, 3, 4, 0, 1, 6, 5] (by decide)) (rename W.a4 ![2, 3, 4, 0, 1, 6, 5] (by decide)) (rename W.a1 ![2, 3, 4, 0, 1, 6, 5] (by decide))
      (bC.trans_eq (sw _ _ _ _)) h2 h4
  · refine im ![2, 3, 4, 0, 1, 5, 6] (by decide) ?_
    exact bipyramidWithAnApexEdgeAtANarrowVertexIsLocallyRupert (fun j => y (![2, 3, 4, 0, 1, 5, 6] j)) (fun j => U (j + 2)) (fun j => V (j + 2))
      (rename W.a2 ![2, 3, 4, 0, 1, 5, 6] (by decide)) (rename W.a3 ![2, 3, 4, 0, 1, 5, 6] (by decide)) (rename W.b2 ![2, 3, 4, 0, 1, 5, 6] (by decide))
      (rename W.b3 ![2, 3, 4, 0, 1, 5, 6] (by decide)) (rename W.b4 ![2, 3, 4, 0, 1, 5, 6] (by decide)) (rename W.b1 ![2, 3, 4, 0, 1, 5, 6] (by decide))
      bC h2 h4

/-- **The shape.** A bipyramid over a pentagon with the label of `3`, the balance at `2` and `4`, without a quadrilateral outline
around `4`, `0` and `1`, which is not locally Rupert for some metric, satisfies `Shape`.
Why: one view for each of the three missing outlines, and the theorem on an apex edge at a narrow vertex for the signs of `G` and `N`. -/
theorem shape {y : Fin 7 → ℝ³} (W : Ring y U V a b m i d f J c k) (L : Label a b m i d f J c k H s0 s1) (am : a - 1 < m)
    (bC : 0 ≤ det3 (y 5 - y 2) (y 6 - y 2) (y 3 - y 2) * det3 (y 5 - y 2) (y 6 - y 2) (y 4 - y 2))
    (bC' : 0 < det3 (y 5 - y 2) (y 6 - y 2) (y 1 - y 2) * det3 (y 5 - y 2) (y 6 - y 2) (y 0 - y 2))
    (bE : 0 < det3 (y 5 - y 4) (y 6 - y 4) (y 0 - y 4) * det3 (y 5 - y 4) (y 6 - y 4) (y 1 - y 4))
    (nE : ¬ ∃ u, HasOutline y u ![3, 5, 0, 6]) (nA : ¬ ∃ u, HasOutline y u ![4, 5, 1, 6]) (nB : ¬ ∃ u, HasOutline y u ![0, 5, 2, 6])
    (hL : ¬ ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => A (y j))) : Shape a b m i d f J c k H s0 s1 := by
  have b0 := L.b0
  have m0 := L.m0
  have i0 := L.i0
  have d0 := L.d0
  have c0 := L.c0
  have k0 := L.k0
  have J0 : 0 < J := i0.trans L.iJ
  have i1 : i < 1 := L.iJ.trans L.J1
  have j0 : 0 < 1 - i := sub_pos.2 i1
  have s00 : 0 < s0 := L.s10.trans L.s01
  -- the faces
  obtain ⟨R, hR⟩ : ∃ R : ℝ, (1 - i) * R = f - d * s1 := ⟨_, mul_div_cancel₀ _ j0.ne'⟩
  obtain ⟨R1, nR, H', s0', G, N, A2, B2, Vs, -⟩ := OneLabel.faces W L.es hR
  have D0 : 0 < J * d + c * i := add_pos (mul_pos J0 d0) (mul_pos c0 i0)
  have eH : H' = H := by
    have h : (J * d + c * i) * (H' - H) = 0 := by linear_combination d * A2 - d * L.e1 + c * B2 - c * L.e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left D0.ne')
  have es0 : s0' = s0 := by
    have h : c * (s0' - s0) = 0 := by linear_combination A2 - L.e1 - J * eH
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left c0.ne')
  subst H' s0'
  have s01 := Vs.s01
  have a1 : 1 < a := by
    have : 0 < (a - 1) * R := (sub_pos.2 L.mb).trans nR
    exact sub_pos.1 (pos_of_mul_pos_left this (one_pos.trans R1).le)
  have rs1 : s1 < m / b := by
    rw [lt_div_iff₀ b0, mul_comm]; exact L.mb
  -- the points in the basis of the views
  have P : view y 1 0 0 = y 5 - y 3 := by simp [view]
  have Q : view y 0 0 1 = y 6 - y 3 := by simp [view]
  have Bv : view y i (-d) f = y 1 - y 3 := by rw [view, W.hB]; module
  have PQ : view y 1 0 (-1) = y 5 - y 6 := by rw [view]; module
  have QP : view y (-1) 0 1 = y 6 - y 5 := by rw [view]; module
  have sh : ∀ (n : ℝ³) (p q : Fin 7), ⟪n, y p - y q⟫ = ⟪n, y p - y 3⟫ - ⟪n, y q - y 3⟫ := fun n p q => by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have bb : b * ((m * G + 1 - a) / b) = m * G + 1 - a := mul_div_cancel₀ _ b0.ne'
  have bv : b * ((N + m - a) / b) = N + m - a := mul_div_cancel₀ _ b0.ne'
  obtain ⟨u, hu⟩ : ∃ u, u = (m * G + 1 - a) / b := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (N + m - a) / b := ⟨_, rfl⟩
  rw [← hu] at bb
  rw [← hv] at bv
  have eG : i - d * u + f * G = 1 := by
    obtain ⟨t, t0, h⟩ := Vs.u1
    have e : ⟪U 1, y 1 - y 3⟫ = ⟪U 1, y 5 - y 3⟫ := by
      have := on W.a1 1 5
      rw [sh] at this; linarith
    rw [← Bv, ← P, h, h, ← hu] at e
    have e' := mul_left_cancel₀ t0.ne' e
    linear_combination e'
  have eN : i * N - d * v + f = 1 := by
    obtain ⟨t, t0, h⟩ := Vs.v1
    have e : ⟪V 1, y 1 - y 3⟫ = ⟪V 1, y 6 - y 3⟫ := by
      have := on W.b1 1 6
      rw [sh] at this; linarith
    rw [← Bv, ← Q, h, h, ← hv] at e
    have e' := mul_left_cancel₀ t0.ne' e
    linear_combination e'
  -- three strict inequalities of faces
  have H1 : H < 1 := by
    obtain ⟨t, t0, h⟩ := Vs.v0
    have e : ⟪V 0, y 5 - y 6⟫ < 0 := off W.b0 5 6
    rw [← PQ, h] at e
    have := neg_of_mul_neg_right e t0.le
    linarith
  have F1 : (1 - J - c) / k < 1 := by
    obtain ⟨t, t0, h⟩ := Vs.u4
    have e : ⟪U 4, y 6 - y 5⟫ < 0 := off W.a4 6 5
    rw [← QP, h] at e
    have := neg_of_mul_neg_right e t0.le
    linarith
  have I1 : (1 - c - k) / J < 1 := by
    obtain ⟨t, t0, h⟩ := Vs.v4
    have e : ⟪V 4, y 5 - y 6⟫ < 0 := off W.b4 5 6
    rw [← PQ, h] at e
    have := neg_of_mul_neg_right e t0.le
    linarith
  have JI : J * ((1 - c - k) / J) = 1 - c - k := mul_div_cancel₀ _ J0.ne'
  have kF : k * ((1 - J - c) / k) = 1 - J - c := mul_div_cancel₀ _ k0.ne'
  have IH : (1 - c - k) / J < H := by
    have h : J * ((1 - c - k) / J) < J * H := by
      have := mul_pos c0 (sub_pos.2 s01)
      linarith [L.e1]
    exact lt_of_mul_lt_mul_left h J0.le
  -- no outline around `4`
  have noE : ∀ p z : ℝ, 0 < p → 0 < z → z < m / b → p < 1 / b → (1 - J - c) / k * z + p < 1 → (1 - c - k) / J * p + z < 1 → s1 < R * p + z →
      s0 < H * p + z → False := fun p z p0 z0 zr pb h4 h9 hR' hH => by
    refine nE (outline_four W Vs (-p) 1 (-z) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · have e : - -p - 1 / b = p - 1 / b := by ring
      rw [e]; linarith
  have rs : m / b ≤ s0 := by
    by_contra! h
    obtain ⟨p, z, p0, z0, zr, pb, h4, h9, hR', hH⟩ := numbers_high (R := R) (H := H) (I := (1 - c - k) / J) b0 L.s10 L.s01 s01 F1 h
    exact noE p z p0 z0 zr pb h4 h9 hR' hH
  have E : 0 < H → H * min (1 / b) (1 - (1 - J - c) / k * (m / b)) + m / b ≤ s0 := by
    intro H0
    by_contra! h
    obtain ⟨p, z, p0, z0, zr, pb, h4, h9, hR', hH⟩ :=
      numbers_low (R := R) (div_pos m0 b0) rs rs1 s01 H0 IH (zero_le_one.trans R1.le) h
    exact noE p z p0 z0 zr pb h4 h9 hR' hH
  -- no outline around `0`
  have v0 : G ≤ 0 → 0 ≤ v := by
    intro G0
    by_contra! h
    have u0 : u < 0 := by
      have h1 : b * u < 0 := by
        have := mul_nonpos_of_nonneg_of_nonpos m0.le G0
        linarith
      exact neg_of_mul_neg_right h1 b0.le
    obtain ⟨t, t0, h4, h0, h5, h9, h1, h6⟩ :=
      numbers_zero (R := R) (H := H) (G := G) (N := N) (F := (1 - J - c) / k) (I := (1 - c - k) / J) L.s10 s00 u0 h
    refine nA (outline_zero W Vs t 1 t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · rw [← hu]; linarith
    · rw [← hv]; linarith
    · linarith
  -- the narrow apex edge
  obtain ⟨nFG, nIN⟩ := narrow W bC hL
  have IN : 0 < N → 0 < (1 - c - k) / J → False := fun N0 I0 => by
    refine nIN ?_ ?_
    · obtain ⟨t, t0, h⟩ := Vs.v4
      rw [← P, h]; exact mul_pos t0 (by linarith)
    · obtain ⟨t, t0, h⟩ := Vs.v1
      rw [← P, h]; exact mul_pos t0 (by linarith)
  have FG : 0 < (1 - J - c) / k → 0 < G → False := fun F0 G0 => by
    refine nFG ?_ ?_
    · obtain ⟨t, t0, h⟩ := Vs.u4
      rw [← Q, h]; exact mul_pos t0 (by linarith)
    · obtain ⟨t, t0, h⟩ := Vs.u1
      rw [← Q, h]; exact mul_pos t0 (by linarith)
  have KG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := by linear_combination b * eG + d * bb
  have neg : G ≤ 0 → 1 < b ∧ 1 < b * J + c := by
    intro G0
    have K : b * (1 - i) ≤ d * (a - 1) := by
      have := mul_nonpos_of_nonpos_of_nonneg G0 (sub_pos.2 L.L0).le
      linarith
    have key : b ≤ 1 ∨ b * J + c ≤ 1 → False := negative_side (H := H) (N := N) (v := v) (s0 := s0) b0 m0 i0 d0 c0 k0 L.iJ L.J1 L.di a1 am rs s01 H1
      (by linear_combination L.e2 - eN)
      (by
        have h : (i * b - d) * v < (i * b - d) * s1 := by
          have e : (i * b - d) * v = 1 - f - i * (a - m) := by linear_combination eN + i * bv
          rw [e]; exact L.v1
        exact (lt_of_mul_lt_mul_left h (sub_pos.2 L.di).le).trans L.s01)
      bv (v0 G0) K kF JI IN E
    exact ⟨not_le.1 fun h => key (.inl h), not_le.1 fun h => key (.inr h)⟩
  -- no outline around `1`
  have M1 : b * J + c ≤ 1 := by
    by_contra! M
    have tI : m < b - (1 - c - k) / J := by
      by_contra! h
      exact absurd (wrong_side b0 m0 k0 J0 rs s01 IH F1 I1 E (by linarith)).1 (not_lt.2 M.le)
    have case : 0 < G ∨ G ≤ 0 ∧ 1 < b ∧ 0 < a + G * (b * s0 - H - m) := by
      rcases lt_or_ge 0 G with G0 | G0
      · exact .inl G0
      refine .inr ⟨G0, (neg G0).1, ?_⟩
      have h1 : 0 < d * (1 - G * H + b * (G * s0 - u)) := by
        have e : d * (1 - G * H + b * (G * s0 - u)) = d + b * (1 - i) - G * (b - (b * i - d) * H) := by
          linear_combination b * eG - b * G * L.e2
        have h2 : (b * i - d) * H < b := by
          have h3 := mul_lt_mul_of_pos_left H1 (show 0 < b * i - d by linarith [L.di])
          have h4 := mul_le_mul_of_nonneg_left i1.le b0.le
          linarith
        have := mul_nonpos_of_nonpos_of_nonneg G0 (sub_pos.2 h2).le
        have := mul_pos b0 j0
        linarith
      have h5 := pos_of_mul_pos_right h1 d0.le
      have e : a + G * (b * s0 - H - m) = 1 - G * H + b * (G * s0 - u) := by linear_combination bb
      rw [e]; exact h5
    obtain ⟨t, h0, h1, h6, h5, h4, h2, h9⟩ :=
      number_t (F := (1 - J - c) / k) (R := R) b0 m0 k0 kF JI M I1 IH s01 R1 L.mb L.a0 tI Vs.G1 case
    exact nB (view_one W Vs b0 h0 h1 h6 h5 h4 h2 h9)
  have G0 : 0 < G := by
    by_contra! h
    exact absurd (neg h).2 (not_lt.2 M1)
  have F0 : 1 - J - c ≤ 0 := by
    by_contra! h
    exact FG (div_pos h k0) G0
  have rb : m < b := by
    have h := (div_lt_one b0).1 (rs.trans_lt s01)
    exact h
  have b1 : b ≤ 1 := by
    have h : b * J ≤ 1 * J := by linarith
    exact le_of_mul_le_mul_right h J0
  have T1 : d + 1 < i + f := balance_four W (by have := mul_lt_mul_of_pos_left L.s11 c0; linarith [L.R1]) bE
  have K0 : J * m < k := by
    rcases lt_or_ge ((1 - c - k) / J) (b - m) with h | h
    · have := mul_lt_mul_of_pos_left h J0
      linarith
    · have w := wrong_side b0 m0 k0 J0 rs s01 IH F1 I1 E h
      have h1 : m * (b * J) < b * k := (mul_lt_mul_of_pos_left (by linarith [w.1]) m0).trans w.2
      exact lt_of_mul_lt_mul_left (by linarith : b * (J * m) < b * k) b0.le
  have balC : 0 < b * (J + k - 1) + c * (m - a + 1) := balance_two W (by
    have h1 := mul_lt_mul_of_pos_left (by linarith : d < i + f - 1) b0
    have h2 := mul_lt_mul_of_pos_left (by linarith : m - a + 1 < b) d0
    linarith) bC'
  have u0Q : (1 - J) * (a - m + b * s1) < k + c * s1 := by
    rcases le_or_gt (b * s1) (m - a + 1) with q | q
    · have := mul_le_mul_of_nonneg_left (show a - m + b * s1 ≤ 1 by linarith) (sub_pos.2 L.J1).le
      linarith [L.R1]
    · have h1 : 0 ≤ c - (1 - J) * b := by
        have := mul_le_mul_of_nonneg_left b1 (sub_pos.2 L.J1).le
        linarith
      have h2 := mul_nonneg h1 (sub_pos.2 q).le
      have h3 : 0 < b * (k + c * s1 - (1 - J) * (a - m + b * s1)) := by
        have e : b * (k + c * s1 - (1 - J) * (a - m + b * s1))
            = (b * (J + k - 1) + c * (m - a + 1)) + (c - (1 - J) * b) * (b * s1 - (m - a + 1)) := by ring
        linarith
      exact sub_pos.1 (pos_of_mul_pos_right h3 L.b0.le)
  refine
    { a0 := L.a0, b0 := L.b0, m0 := L.m0, i0 := L.i0, d0 := L.d0, c0 := L.c0, k0 := L.k0, iJ := L.iJ, J1 := L.J1, e1 := L.e1, e2 := L.e2,
      es := L.es, s10 := L.s10, s01 := L.s01, s11 := L.s11, R1 := L.R1, mb := L.mb, v1 := L.v1, di := L.di, M1 := M1, F0 := F0,
      G0 := KG ▸ mul_pos G0 (sub_pos.2 L.L0), b1 := b1, mb' := rb, am := am, u0Q := u0Q, K0 := K0
      side := ?_ }
  rcases le_or_gt ((1 - c - k) / J) (b - m) with h | h
  · left
    have := mul_le_mul_of_nonneg_left h J0.le
    linarith
  · right
    have w := wrong_side b0 m0 k0 J0 rs s01 IH F1 I1 E h.le
    have := mul_lt_mul_of_pos_left h J0
    exact ⟨by linarith, w.1, w.2⟩

end MinimalityExtra.ShapeWithoutThreeQuadrilaterals

/-- info: 'MinimalityExtra.ShapeWithoutThreeQuadrilaterals.shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.ShapeWithoutThreeQuadrilaterals.shape
