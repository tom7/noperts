module

public import MinimalityExtra.ShapeWithoutThreeQuadrilaterals
public import MinimalityExtra.FiveWrongOrders

/-!
# A bipyramid over a pentagon with a label and without three quadrilateral outlines

The pentagon is `x 0 … x 4`, the apices are `x 5` and `x 6`. Suppose that `x 0` and `x 1` are balanced, the plane of `x 2`, `x 5`,
`x 6` has `x 3` and `x 4` on the same side, no view has the outline `1 5 3 6`, `2 5 4 6` or `3 5 0 6`, and there is a label at `x 1`.
Then the solid is locally Rupert for every metric.

- `numbers`: the label gives the nine numbers of the faces and the inequalities `Label`.
- `isLocallyRupert_of_label`: with `ShapeWithoutThreeQuadrilaterals.shape` the view along an edge to the other apex applies.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.LabelWithoutThreeQuadrilaterals

open Minimality.TricappedViews (on off off')
open CentersOfABipyramid (Bal Cen cen_of τ rot)
open EdgeViewOfABipyramid (rename)
open StoppedWall (Ring outline_of)
open SweepThroughAFace (view)
open ShapeWithoutThreeQuadrilaterals (Label shape)

variable {x y : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 : ℝ}

/-- The algebra of a label view: `u`, `v` and `h`, `q` are values of two face normals. -/
private theorem label_algebra {J c k i d f r v u h q ε : ℝ} (c0 : 0 < c) (k0 : 0 < k) (d0 : 0 < d) (f0 : 0 < f) (iJ : i < J) (r0 : 0 < r) (v0 : 0 < v) (uv : u < v)
    (hq : h < q) (hε : r * q < ε) (hA : J * v + c * (r * u) + k * u = v) (hB : i * v - d * (r * u) + f * u = v) (gA : J * h + c * ε + k * q = q) (gB : i * h - d * ε + f * q = q) :
    0 < u ∧ J < 1 ∧ r * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k ∧ 1 - J < c * r + k ∧ (1 - J) * v = (c * r + k) * u := by
  have h1 : (J - i) * (v * q - u * h) = u * ((c + d) * (ε - r * q)) := by linear_combination q * hA - q * hB - u * gA + u * gB
  have h2 : (d * k + c * f) * (v * q - u * h) = (c + d) * v * (q - h) := by linear_combination v * d * gA + v * c * gB - h * d * hA - h * c * hB
  have p2 : 0 < v * q - u * h := pos_of_mul_pos_right (h2 ▸ mul_pos (mul_pos (add_pos c0 d0) v0) (sub_pos.2 hq)) (add_pos (mul_pos d0 k0) (mul_pos c0 f0)).le
  have u0 : 0 < u := pos_of_mul_pos_left (h1 ▸ mul_pos (sub_pos.2 iJ) p2) (mul_pos (add_pos c0 d0) (sub_pos.2 hε)).le
  have e1 : (1 - J) * v = (c * r + k) * u := by linear_combination -hA
  have e2 : (1 - i) * v = (f - d * r) * u := by linear_combination -hB
  have R0 : 0 < c * r + k := add_pos (mul_pos c0 r0) k0
  have J1 : 0 < 1 - J := pos_of_mul_pos_left (e1 ▸ mul_pos R0 u0) v0.le
  refine ⟨u0, sub_pos.1 J1, ?_, ?_, e1⟩
  · refine mul_right_cancel₀ v0.ne' ?_
    linear_combination (r * c + k) * e2 + (r * d - f) * e1
  · refine lt_of_mul_lt_mul_right ?_ v0.le
    rw [e1]; exact mul_lt_mul_of_pos_left uv R0

/-- **From the faces, the balance of `0` and a label at `0` to the numbers**, in the numbering in which the label is at `3`. -/
private theorem numbers (W : Bal x U V) (l1' : ⟪V 0, x 2 - x 3⟫ < 0)
    (l2' : CentersOfABipyramid.Lab (U 2) (V 2) (V 3) (U 4) (x 6 - x 0) (x 1 - x 0)) :
    ∃ a b m i d f J c k H s0 s1 : ℝ, Ring (fun i => x (rot 2 i)) (fun i => U (2 + i)) (fun i => V (2 + i)) a b m i d f J c k ∧
      Label a b m i d f J c k H s0 s1 := by
  obtain ⟨J, c, k, i, d, f, a, b, m, hN⟩ := W.num
  have w := l1'
  obtain ⟨r, r0, l1, l2, l3, l4⟩ := l2'
  have E := fun n => And.intro (CentersOfABipyramid.ev (n := n) hN.hA) (And.intro (CentersOfABipyramid.ev (n := n) hN.hB) (CentersOfABipyramid.ev (n := n) hN.hC))
  simp only [CentersOfABipyramid.view_inner] at l1 l2 l3 l4
  have iJ : i < J := by
    have e := E (V 0)
    rw [on W.b0 1 0, on W.b0 6 0] at e
    rw [← sub_sub_sub_cancel_right (x 2) (x 3) (x 0), inner_sub_right, e.1, e.2.1] at w
    have := off W.b0 5 0
    by_contra! h'
    linarith [mul_nonneg (sub_nonneg.2 h') (neg_pos.2 this).le]
  have a0 : 0 < a := by
    have e := (E (V 0)).2.2
    rw [on W.b0 1 0, on W.b0 6 0, mul_zero, mul_zero, add_zero, add_zero] at e
    exact CentersOfABipyramid.pos_of e (off W.b0 4 0) (off W.b0 5 0)
  -- the face `235`
  have v0 : 0 < ⟪U 2, x 5 - x 0⟫ := off' W.a2 5 0
  have uv : ⟪U 2, x 6 - x 0⟫ < ⟪U 2, x 5 - x 0⟫ := CentersOfABipyramid.ltv W.a2 6 5
  have q0 : 0 < ⟪V 2, x 6 - x 0⟫ := off' W.b2 6 0
  have hq : ⟪V 2, x 5 - x 0⟫ < ⟪V 2, x 6 - x 0⟫ := CentersOfABipyramid.ltv W.b2 5 6
  have ue : ⟪U 2, x 1 - x 0⟫ = r * ⟪U 2, x 6 - x 0⟫ := by linarith
  have A := label_algebra (h := ⟪V 2, x 5 - x 0⟫) (ε := ⟪V 2, x 1 - x 0⟫) hN.c0 hN.k0 hN.d0 hN.f0 iJ r0 v0 uv hq (by linarith)
    (by have := (E (U 2)).1; rw [CentersOfABipyramid.eqv W.a2 2 5, ue] at this; linarith)
    (by have := (E (U 2)).2.1; rw [CentersOfABipyramid.eqv W.a2 3 5, ue] at this; linarith)
    (by have := (E (V 2)).1; rw [CentersOfABipyramid.eqv W.b2 2 6] at this; linarith)
    (by have := (E (V 2)).2.1; rw [CentersOfABipyramid.eqv W.b2 3 6] at this; linarith)
  obtain ⟨u0, J1, es, R1, e1⟩ := A
  have R : Ring (fun i => x (rot 2 i)) (fun i => U (2 + i)) (fun i => V (2 + i)) (1 / a) (b / a) (m / a) i d f J c k :=
    { a0 := rename W.a2 (rot 2) (by decide), a1 := rename W.a3 (rot 2) (by decide), a2 := rename W.a4 (rot 2) (by decide), a3 := rename W.a0 (rot 2) (by decide)
      a4 := rename W.a1 (rot 2) (by decide), b0 := rename W.b2 (rot 2) (by decide), b1 := rename W.b3 (rot 2) (by decide), b2 := rename W.b4 (rot 2) (by decide)
      b3 := rename W.b0 (rot 2) (by decide), b4 := rename W.b1 (rot 2) (by decide)
      hm := by
        change x 5 - x 0 = (1 / a) • (x 4 - x 0) + (b / a) • (x 1 - x 0) - (m / a) • (x 6 - x 0)
        rw [hN.hC, smul_add, smul_add, smul_smul, smul_smul, smul_smul, one_div, inv_mul_cancel₀ a0.ne', div_eq_inv_mul, div_eq_inv_mul]; module
      hA := hN.hA
      hB := by
        change x 3 - x 0 = i • (x 5 - x 0) - d • (x 1 - x 0) + f • (x 6 - x 0)
        rw [hN.hB]; module
      c0 := hN.c0, d0 := hN.d0, iJ := iJ, J1 := J1 }
  obtain ⟨a0', b0', m0', k0, i0, di, L0, -⟩ := R.pos
  refine ⟨1 / a, b / a, m / a, i, d, f, J, c, k, ⟪V 2, x 5 - x 0⟫ / ⟪V 2, x 6 - x 0⟫, ⟪V 2, x 1 - x 0⟫ / ⟪V 2, x 6 - x 0⟫, r, R, ?_⟩
  refine ⟨a0', b0', m0', i0, hN.d0, hN.f0, hN.c0, k0, iJ, J1, ?_, ?_, es, r0, (lt_div_iff₀ q0).2 (by linarith), ?_, R1, ?_, ?_, di, sub_pos.1 L0⟩
  · have := (E (V 2)).1; rw [CentersOfABipyramid.eqv W.b2 2 6] at this
    change J * (_ / _) + c * (_ / _) + k = 1
    field_simp; linarith
  · have := (E (V 2)).2.1; rw [CentersOfABipyramid.eqv W.b2 3 6] at this
    change i * (_ / _) - d * (_ / _) + f = 1
    field_simp; linarith
  · have := CentersOfABipyramid.ltv W.b2 1 6
    refine lt_of_mul_lt_mul_right (a := ⟪V 2, x 6 - x 0⟫) ?_ q0.le
    linarith
  · -- `U 4` is the face `045`
    have e := (E (U 4)).2.2
    rw [CentersOfABipyramid.eqv W.a4 4 0, sub_self, inner_zero_right, CentersOfABipyramid.eqv W.a4 5 0, sub_self, inner_zero_right] at e
    have g := off W.a4 6 0
    change b / a * r < m / a
    rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right a0]
    by_contra! h'
    have h3 := mul_nonneg (sub_nonneg.2 h') (neg_pos.2 g).le
    have h4 := mul_pos hN.b0 l4
    linarith
  · -- `V 3` is the face `346`
    have q1 : 0 < ⟪V 3, x 6 - x 0⟫ := off' W.b3 6 0
    have eB := (E (V 3)).2.1
    have eC := (E (V 3)).2.2
    rw [CentersOfABipyramid.eqv W.b3 3 6] at eB
    rw [CentersOfABipyramid.eqv W.b3 4 6] at eC
    change 1 - f - i * (1 / a - m / a) < (i * (b / a) - d) * r
    change d < i * (b / a) at di
    have t := mul_pos (sub_pos.2 di) l3
    refine lt_of_mul_lt_mul_right ?_ q1.le
    have e5 : (1 - f - i * (1 / a - m / a)) * ⟪V 3, x 6 - x 0⟫ = (i * (b / a) - d) * ⟪V 3, x 1 - x 0⟫ := by
      field_simp
      linear_combination a * eB - i * eC
    rw [e5]; linarith

private theorem center_of_le (R : Ring y U V a b m i d f J c k) (L : Label a b m i d f J c k H s0 s1)
    (h : m ≤ a - 1) (f1 : 1 < i + f) : ∃ w, Cen y 4 1 5 6 w := by
  have j0 : 0 < 1 - i := by linarith [L.iJ, L.J1]
  obtain ⟨S, hS⟩ : ∃ S, (1 - i) * S = f - d * s1 := ⟨(f - d * s1) / (1 - i), by field_simp⟩
  obtain ⟨S1, -, Hf, sf, G, M, -, -, Vs, -⟩ := OneLabel.faces R L.es hS
  obtain ⟨u, hu⟩ : ∃ u, u = (m * G + 1 - a) / b := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (M + m - a) / b := ⟨_, rfl⟩
  have bv : b * v = M + m - a := by rw [hv]; have := L.b0.ne'; field_simp
  have eV : i * M - d * v + f = 1 := by
    obtain ⟨t, t0, h⟩ := Vs.v1
    have h1 : ⟪V 1, y 1 - y 6⟫ = 0 := Minimality.TricappedViews.on R.b1 1 6
    have e : y 1 - y 6 = view y i (-d) f - view y 0 0 1 := by
      have e : y 1 - y 6 = (y 1 - y 3) - (y 6 - y 3) := by abel
      rw [e, R.hB]; unfold view; module
    rw [e, inner_sub_right, h, h, ← hv] at h1
    have h2 : t * (i * M - d * v + f - 1) = 0 := by linear_combination h1
    linarith [(mul_eq_zero.1 h2).resolve_left t0.ne']
  have u0 : u < 0 := by
    have h1 := mul_lt_mul_of_pos_left Vs.G1 L.m0
    rw [hu]; exact div_neg_of_neg_of_pos (by linarith) L.b0
  have v0 : v < 0 := by
    have e : (i * b - d) * v = 1 - f - i * (a - m) := by linear_combination i * bv + eV
    have h1 := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ a - m) L.i0.le
    exact neg_of_mul_neg_right (by linarith : (i * b - d) * v < 0) (sub_pos.2 L.di).le
  have ev : ∀ g : ℝ → ℝ, Continuous g → 0 < g 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g t := fun g c h =>
    ((c.tendsto 0).eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have s00 : 0 < sf := L.s10.trans Vs.ss
  have b0 := L.b0
  obtain ⟨t, t0, e1, e2, e3, e4, e5, e6⟩ : ∃ t : ℝ, 0 < t ∧ 0 < -t - u - G * t ∧ 0 < -t - v - M * t ∧ 0 < S * t + s1 + t ∧
      0 < 1 + t + (1 - J - c) / k * t ∧ 0 < sf + Hf * t + t ∧ 0 < 1 + t + (1 - c - k) / J * t := by
    refine (Eventually.and (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioi 0) <|
      (ev (fun t => -t - u - G * t) (by fun_prop) (by simpa using u0)).and <|
      (ev (fun t => -t - v - M * t) (by fun_prop) (by simpa using v0)).and <|
      (ev (fun t => S * t + s1 + t) (by fun_prop) (by simpa using L.s10)).and <|
      (ev (fun t => 1 + t + (1 - J - c) / k * t) (by fun_prop) (by simp)).and <|
      (ev (fun t => sf + Hf * t + t) (by fun_prop) (by simpa using s00)).and <|
      (ev (fun t => 1 + t + (1 - c - k) / J * t) (by fun_prop) (by simp))).exists
  have p1 : 0 < ⟪U 1, view y (-t) (-1) (-t)⟫ := by
    obtain ⟨s, s0', h⟩ := Vs.u1
    rw [h, ← hu]; exact mul_pos s0' (by linarith)
  have p3 : 0 < ⟪U 3, view y (-t) (-1) (-t)⟫ := by
    obtain ⟨s, s0', h⟩ := Vs.u3
    rw [h]; exact mul_pos s0' (by linarith)
  have p6 : 0 < ⟪V 1, view y (-t) (-1) (-t)⟫ := by
    obtain ⟨s, s0', h⟩ := Vs.v1
    rw [h, ← hv]; exact mul_pos s0' (by linarith)
  have p8 : 0 < ⟪V 3, view y (-t) (-1) (-t)⟫ := by
    obtain ⟨s, s0', h⟩ := Vs.v3
    rw [h]; exact mul_pos s0' (by linarith)
  have n0 : ⟪U 0, view y (-t) (-1) (-t)⟫ < 0 := by
    obtain ⟨s, s0', h⟩ := Vs.u0
    rw [h]; exact mul_neg_of_pos_of_neg s0' (by linarith)
  have n4 : ⟪U 4, view y (-t) (-1) (-t)⟫ < 0 := by
    obtain ⟨s, s0', h⟩ := Vs.u4
    rw [h]; exact mul_neg_of_pos_of_neg s0' (by linarith)
  have n5 : ⟪V 0, view y (-t) (-1) (-t)⟫ < 0 := by
    obtain ⟨s, s0', h⟩ := Vs.v0
    rw [h]; exact mul_neg_of_pos_of_neg s0' (by linarith)
  have n9 : ⟪V 4, view y (-t) (-1) (-t)⟫ < 0 := by
    obtain ⟨s, s0', h⟩ := Vs.v4
    rw [h]; exact mul_neg_of_pos_of_neg s0' (by linarith)
  have w0 : view y (-t) (-1) (-t) ≠ 0 := fun h => by rw [h, inner_zero_right] at p1; exact lt_irrefl _ p1
  have o : HasOutline y (view y (-t) (-1) (-t)) ![4, 5, 1, 6] := by
    refine outline_of R w0 _ ![3, 1, 6, 8] ![4, 0, 5, 9] (fun j => ?_) (fun j => ?_) (by decide)
    · fin_cases j
      exacts [p3, p1, p6, p8]
    · fin_cases j
      exacts [n4, n0, n5, n9]
  exact ⟨_, cen_of o⟩

/-- **A label and three missing quadrilateral outlines.** Why: the numbers of `numbers` satisfy `a - 1 < m`, since otherwise
`x 0` of these numbers has the outline that was excluded; then `shape` and the view along the edge from `2` to `6` apply. -/
theorem isLocallyRupert_of_label (hU : ∀ i : Fin 5, IsOuterNormal x {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 5} (U i))
    (hV : ∀ i : Fin 5, IsOuterNormal x {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 6} (V i))
    (p0 : 0 < det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0))
    (q0 : 0 < det3 (x 5 - x 0) (x 6 - x 0) (x 4 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0))
    (p1 : 0 < det3 (x 5 - x 1) (x 6 - x 1) (x 2 - x 1) * det3 (x 5 - x 1) (x 6 - x 1) (x 3 - x 1))
    (q1 : 0 < det3 (x 5 - x 1) (x 6 - x 1) (x 0 - x 1) * det3 (x 5 - x 1) (x 6 - x 1) (x 4 - x 1))
    (p2 : 0 < det3 (x 5 - x 2) (x 6 - x 2) (x 3 - x 2) * det3 (x 5 - x 2) (x 6 - x 2) (x 4 - x 2))
    (n2 : ¬ ∃ u, HasOutline x u ![1, 5, 3, 6]) (n3 : ¬ ∃ u, HasOutline x u ![2, 5, 4, 6]) (n4 : ¬ ∃ u, HasOutline x u ![3, 5, 0, 6])
    (l : FiveWrongOrders.In x U V) : ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => A (x i)) := by
  by_contra nL
  have sw : ∀ a b c d : ℝ³, det3 a b c * det3 a b d = det3 b a c * det3 b a d := fun a b c d => by simp only [det3]; ring
  have p1' : 0 < det3 (x 6 - x 1) (x 5 - x 1) (x 2 - x 1) * det3 (x 6 - x 1) (x 5 - x 1) (x 3 - x 1) := by rw [← sw]; exact p1
  have q1' : 0 < det3 (x 6 - x 1) (x 5 - x 1) (x 0 - x 1) * det3 (x 6 - x 1) (x 5 - x 1) (x 4 - x 1) := by rw [← sw]; exact q1
  have W : Bal (fun i => x (τ (rot 1 i))) (fun i => V (1 + i)) (fun i => U (1 + i)) :=
    ⟨rename (hV 1) _ (by decide), rename (hV 2) _ (by decide), rename (hV 3) _ (by decide), rename (hV 4) _ (by decide),
      rename (hV 0) _ (by decide), rename (hU 1) _ (by decide), rename (hU 2) _ (by decide), rename (hU 3) _ (by decide),
      rename (hU 4) _ (by decide), rename (hU 0) _ (by decide), p1', q1'⟩
  obtain ⟨a, b, m, i, d, f, J, c, k, H, s0, s1, R, L⟩ := numbers W l.1 l.2
  obtain ⟨y, hy⟩ : ∃ y : Fin 7 → ℝ³, y = fun i => x (τ (rot 3 i)) := ⟨_, rfl⟩
  have e : ∀ i, τ (rot 1 (rot 2 i)) = τ (rot 3 i) := by decide +kernel
  have e' : ∀ i : Fin 5, 1 + (2 + i) = 3 + i := by decide
  simp only [e, e'] at R
  change Ring (fun i => x (τ (rot 3 i))) _ _ a b m i d f J c k at R
  rw [← hy] at R
  have inj : Function.Injective fun i => τ (rot 3 i) := CentersOfABipyramid.τ_inj.comp (CentersOfABipyramid.rot_inj 3)
  have bC : 0 ≤ det3 (y 5 - y 2) (y 6 - y 2) (y 3 - y 2) * det3 (y 5 - y 2) (y 6 - y 2) (y 4 - y 2) := by
    rw [hy]
    change 0 ≤ det3 (x 6 - x 0) (x 5 - x 0) (x 1 - x 0) * det3 (x 6 - x 0) (x 5 - x 0) (x 2 - x 0)
    rw [← sw]; exact p0.le
  have bE : 0 < det3 (y 5 - y 4) (y 6 - y 4) (y 0 - y 4) * det3 (y 5 - y 4) (y 6 - y 4) (y 1 - y 4) := by
    rw [hy]
    change 0 < det3 (x 6 - x 2) (x 5 - x 2) (x 3 - x 2) * det3 (x 6 - x 2) (x 5 - x 2) (x 4 - x 2)
    rw [← sw]; exact p2
  have bC' : 0 < det3 (y 5 - y 2) (y 6 - y 2) (y 1 - y 2) * det3 (y 5 - y 2) (y 6 - y 2) (y 0 - y 2) := by
    rw [hy]
    change 0 < det3 (x 6 - x 0) (x 5 - x 0) (x 4 - x 0) * det3 (x 6 - x 0) (x 5 - x 0) (x 3 - x 0)
    rw [← sw]; exact q0
  have cen : ∀ {u : ℝ³} {b d p q : Fin 7}, Cen y b d p q u → Cen x (τ (rot 3 b)) (τ (rot 3 d)) (τ (rot 3 p)) (τ (rot 3 q)) u := by
    intro u b d p q C
    have back : ∀ {a b : Fin 7}, Minimality.TricappedViews.Side y u a b → Minimality.TricappedViews.Side x u (τ (rot 3 a)) (τ (rot 3 b)) := by
      rintro a b ⟨m, h1, h2, h3⟩
      rw [hy] at h2 h3
      refine ⟨m, h1, h2, fun j ja jb => ?_⟩
      obtain ⟨j, rfl⟩ := (Finite.injective_iff_surjective.1 inj) j
      exact h3 j (fun h => ja (h ▸ rfl)) (fun h => jb (h ▸ rfl))
    exact ⟨C.u0, back C.bp, back C.dp, back C.bq, back C.dq⟩
  have out : ∀ {u : ℝ³} {b d p q : Fin 7}, Cen x b d p q u → HasOutline x u ![b, p, d, q] := fun C => by
    refine ⟨C.u0, fun i => ?_⟩
    fin_cases i
    exacts [C.bp, C.dp.symm, C.dq, C.bq.symm]
  have am : a - 1 < m := by
    by_contra h
    -- balance of the vertex `2`
    have f1 : 1 < i + f := by
      have o : 0 < det3 (y 5 - y 4) (y 6 - y 4) (y 0 - y 4) * det3 (y 5 - y 4) (y 6 - y 4) (y 1 - y 4) := by
        have sw : ∀ a b c d : ℝ³, det3 a b c * det3 a b d = det3 b a c * det3 b a d := fun a b c d => by simp only [det3]; ring
        rw [hy]
        change 0 < det3 (x 6 - x 2) (x 5 - x 2) (x 3 - x 2) * det3 (x 6 - x 2) (x 5 - x 2) (x 4 - x 2)
        rw [← sw]; exact p2
      have key : ∀ (y3 y4 y5 y6 z : ℝ³) (α β γ : ℝ), z - y3 = α • (y5 - y3) + β • (y4 - y3) + γ • (y6 - y3) →
          det3 (y5 - y4) (y6 - y4) (z - y4) = (α + β + γ - 1) * det3 (y5 - y3) (y6 - y3) (y4 - y3) := fun y3 y4 y5 y6 z α β γ h => by
        have e1 : y5 - y4 = (y5 - y3) - (y4 - y3) := by abel
        have e2 : y6 - y4 = (y6 - y3) - (y4 - y3) := by abel
        have e3 : z - y4 = (z - y3) - (y4 - y3) := by abel
        rw [e1, e2, e3, h]
        generalize y5 - y3 = p, y4 - y3 = q, y6 - y3 = g
        simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have h1 := key (y 3) (y 4) (y 5) (y 6) (y 0) J c k R.hA
      have h2 := key (y 3) (y 4) (y 5) (y 6) (y 1) i (-d) f (by rw [R.hB]; module)
      rw [h1, h2] at o
      have pos : 0 < (J + c + k - 1) * (i + -d + f - 1) := by
        refine pos_of_mul_pos_left (b := det3 (y 5 - y 3) (y 6 - y 3) (y 4 - y 3) ^ 2) (by linear_combination o) (sq_nonneg _)
      have h0 : 0 < J + c + k - 1 := by linarith [L.R1, mul_pos L.c0 (sub_pos.2 L.s11)]
      linarith [pos_of_mul_pos_right pos h0.le, L.d0]
    obtain ⟨w, C⟩ := center_of_le R L (not_lt.1 h) f1
    exact n3 ⟨w, out (cen C).swap⟩
  have S : EdgeToTheOtherApex.Shape a b m i d f J c k H s0 s1 := by
    refine shape R L am bC bC' bE (fun ⟨u, h⟩ => n2 ⟨u, ?_⟩) (fun ⟨u, h⟩ => n3 ⟨u, ?_⟩) (fun ⟨u, h⟩ => n4 ⟨u, ?_⟩) (fun h => nL ?_)
    · exact out (cen (cen_of h)).swap
    · exact out (cen (cen_of h)).swap
    · exact out (cen (cen_of h)).swap
    · rw [hy] at h; exact FiveWrongOrders.Loc.of_comp inj h
  refine nL (FiveWrongOrders.Loc.of_comp inj fun A => ?_)
  have h := EdgeToTheOtherApex.isLocallyRupert_of_shape (R.map A) S
  rw [hy] at h
  exact h

end MinimalityExtra.LabelWithoutThreeQuadrilaterals
