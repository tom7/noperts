module

public import MinimalityExtra.BipyramidWithAHiddenFace

/-!
# A bipyramid over a pentagon: two rows from views in the plane of one face

The pentagon is `0 1 2 3 4`, the apices are `5` and `6`. `p`, `e`, `g` are the vectors from `3`
to `5`, `4`, `6`, and `z` is the vector from `3` to `2`. Both views used here lie in the plane of
the face `236`: `w = p - b e + m g = a z` and `p - b e`.

- `values`: the signs and the values of the face normals on a view.
- `rowOne`: the outline `0 5 2 6` next to the view `a z` gives `z·z ≤ z·g`.
- `rowTwo`: the outline `1 2 3 5` next to the view `a z - m g` gives `m (g·z) ≤ a (z·z)`.
- `isLocallyRupert`: the two rows contradict `a < m`.
  `viewsInAFacePlane_isLocallyRupert`: the theorem for every linear image.
- `ex_isLocallyRupert`: a solid that satisfies all hypotheses.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace FacePlaneRows

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring outline_of)
open SweepThroughAFace (view inner_view view_pos view_neg ne_zero_of_pos injective small limit
  quad_front continuous_view)
open HiddenFace (Signs)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k : ℝ}

/-- The solid and the inequalities between its numbers. -/
structure Solid (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k : ℝ) : Prop
    extends Ring x U V a b m i d f J c k where
  am : a < m
  front : c * (1 + m - a) < b * (1 - J - k)
  steep : m * (b * (1 - i) + d) < a * b * f
  alt : (1 - b) * k + m * (1 - J - c) < 0
  wide : 1 - c - k < (b - m) * J
  low : b * (i * (1 - k) - J * (1 - f)) ≤ d * (1 - k) + c * (1 - f) + m * (c * i + d * J)

theorem Solid.map (W : Solid x U V a b m i d f J c k) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Solid (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i))
      (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) a b m i d f J c k :=
  { W.toRing.map A with
    am := W.am, front := W.front, steep := W.steep, alt := W.alt, wide := W.wide, low := W.low }

/-- What the hypotheses say about the numbers on the faces. `R`, `s1` belong to the face `015`,
`H`, `s0` to `016`, `G` to `125`. -/
structure Bounds (a b m J c R s1 H s0 G : ℝ) : Prop where
  R1 : 1 < R
  s10 : 0 < s1
  bs1 : R < b * s1
  b1 : 1 < b
  wide : c < b * (1 - J)
  H1 : H < 1
  ss : s1 < s0
  low : b * s0 ≤ H + m
  steep : m * G < a

theorem values (W : Solid x U V a b m i d f J c k) :
    ∃ R s1 H s0 G N : ℝ, Bounds a b m J c R s1 H s0 G ∧ J * H + c * s0 + k = 1 ∧
      Signs x U V a b m i d f J c k s1 R H s0 G N := by
  have Wr := W.toRing
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := Wr.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have iJ := W.iJ
  have J0 : 0 < J := i0.trans iJ
  have i1 : i < 1 := iJ.trans J1
  have j0 : 0 < 1 - i := sub_pos.2 i1
  have ev := Wr.ev
  have sh : ∀ (n : ℝ³) (p q : Fin 7), ⟪n, x p - x q⟫ = ⟪n, x p - x 3⟫ - ⟪n, x q - x 3⟫ :=
    fun n p q => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have D1 : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 j0) (mul_pos d0 (sub_pos.2 J1))
  obtain ⟨s1, hs1⟩ : ∃ s, s = ((1 - J) * f - (1 - i) * k) / (c * (1 - i) + d * (1 - J)) :=
    ⟨_, rfl⟩
  have es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k := by
    rw [hs1, div_mul_cancel₀ _ D1.ne']
  obtain ⟨R, hR0⟩ : ∃ R, R = (f - d * s1) / (1 - i) := ⟨_, rfl⟩
  have hR : (1 - i) * R = f - d * s1 := by rw [hR0, mul_div_cancel₀ _ j0.ne']
  have eR : (1 - J) * R - k = c * s1 := by
    have h : (1 - i) * ((1 - J) * R - k - c * s1) = 0 := by linear_combination (1 - J) * hR - es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left j0.ne')
  have eR2 : R * (c * (1 - i) + d * (1 - J)) = c * f + d * k := by
    linear_combination c * hR + d * eR
  -- `015`
  obtain ⟨g0, hg0⟩ : ∃ y, y = ⟪U 0, x 6 - x 3⟫ := ⟨_, rfl⟩
  have pre0 : 0 < ⟪U 0, x 5 - x 3⟫ := off' W.a0 5 3
  have U0 : 0 < g0 ∧ ⟪U 0, x 5 - x 3⟫ = R * g0 ∧ ⟪U 0, x 4 - x 3⟫ = s1 * g0 := by
    obtain ⟨p0, hp0⟩ : ∃ y, y = ⟪U 0, x 5 - x 3⟫ := ⟨_, rfl⟩
    obtain ⟨e0, he0⟩ : ∃ y, y = ⟪U 0, x 4 - x 3⟫ := ⟨_, rfl⟩
    have lv : ∀ j : Fin 7, j ∈ ({0, 1, 5} : Finset (Fin 7)) → ⟪U 0, x j - x 3⟫ = p0 :=
      fun j hj => by
        have := on W.a0 j 5 hj
        rw [sh, ← hp0] at this; linarith
    have A1 : J * p0 + c * e0 + k * g0 = p0 := by
      have e := (ev (U 0)).2.1
      rw [lv 0 (by decide), ← hp0, ← he0, ← hg0] at e; linarith
    have B1 : i * p0 - d * e0 + f * g0 = p0 := by
      have e := (ev (U 0)).2.2
      rw [lv 1 (by decide), ← hp0, ← he0, ← hg0] at e; linarith
    have key : (c * f + d * k) * g0 = (c * (1 - i) + d * (1 - J)) * p0 := by
      linear_combination d * A1 + c * B1
    have hp : p0 = R * g0 := by
      have h : (c * (1 - i) + d * (1 - J)) * (p0 - R * g0) = 0 := by
        linear_combination -key - g0 * eR2
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left D1.ne')
    have he : e0 = s1 * g0 := by
      have h : c * (e0 - s1 * g0) = 0 := by linear_combination A1 + (1 - J) * hp + g0 * eR
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left c0.ne')
    have pp : 0 < R * g0 := hp ▸ hp0 ▸ pre0
    have Rp : 0 < R := by
      have f0 : 0 < f :=
        pos_of_mul_pos_right (show 0 < b * f by linarith [mul_pos d0 m0]) b0.le
      have h : 0 < R * (c * (1 - i) + d * (1 - J)) :=
        eR2 ▸ add_pos (mul_pos c0 f0) (mul_pos d0 k0)
      exact pos_of_mul_pos_left h D1.le
    exact ⟨pos_of_mul_pos_right pp Rp.le, hp0 ▸ hp, he0 ▸ he⟩
  obtain ⟨t0, p0, e0⟩ := U0
  have R1 : 1 < R := by
    have h1 : ⟪U 0, x 6 - x 5⟫ < 0 := off W.a0 6 5
    rw [sh, ← hg0, p0] at h1
    exact lt_of_mul_lt_mul_right (a := g0) (by linarith) t0.le
  -- the two consequences of the front condition
  have T : b * (1 - J) * (R - 1) + c * (1 + m - a) < b * c * s1 := by
    have e : b * c * s1 = b * (1 - J) * (R - 1) + b * (1 - J - k) := by
      linear_combination -b * eR
    linarith [W.front]
  have T' : b * (1 - J) * (R - 1) + c < b * c * s1 := by
    linarith [mul_pos c0 (sub_pos.2 W.am)]
  have wd : c < b * (1 - J) := by
    have h1 : b * c * s1 < b * (1 - J) * R := by
      have h := mul_lt_mul_of_pos_left (show c * s1 < (1 - J) * R by linarith) b0
      linarith
    linarith
  have bs1 : R < b * s1 := by
    refine lt_of_mul_lt_mul_left (a := c) ?_ c0.le
    have h := mul_pos (sub_pos.2 wd) (sub_pos.2 R1)
    linarith
  have s10 : 0 < s1 := pos_of_mul_pos_right (show 0 < b * s1 by linarith) b0.le
  have bgt : 1 < b := by
    rcases le_or_gt (1 - J) c with h | h
    · by_contra hb
      have h1 := mul_le_mul_of_nonneg_right (not_lt.1 hb) (sub_pos.2 J1).le
      linarith
    · by_contra hb
      have h1 := mul_nonneg (show 0 ≤ 1 - b by linarith) k0.le
      have h2 := mul_pos m0 (show 0 < 1 - J - c by linarith)
      linarith [W.alt]
  -- `125`
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (b * (1 - i) - d * (a - 1)) / (b * f - d * m) := ⟨_, rfl⟩
  have eG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := by
    rw [hG, div_mul_cancel₀ _ L0.ne']
  have G0 : m * G < a := by
    refine lt_of_mul_lt_mul_right (a := b * f - d * m) ?_ L0.le
    have e : m * G * (b * f - d * m) = m * (b * (1 - i) - d * (a - 1)) := by
      linear_combination m * eG
    rw [e]; linarith [W.steep]
  obtain ⟨p1, hp1⟩ : ∃ y, y = ⟪U 1, x 5 - x 3⟫ := ⟨_, rfl⟩
  have t1 : 0 < p1 := hp1 ▸ off' W.a1 5 3
  have l1 : ∀ j : Fin 7, j ∈ ({1, 2, 5} : Finset (Fin 7)) → ⟪U 1, x j - x 3⟫ = p1 :=
    fun j hj => by
      have := on W.a1 j 5 hj
      rw [sh, ← hp1] at this; linarith
  have U1 : ⟪U 1, x 4 - x 3⟫ = (m * G + 1 - a) / b * p1 ∧ ⟪U 1, x 6 - x 3⟫ = G * p1 := by
    obtain ⟨e1, he1⟩ : ∃ y, y = ⟪U 1, x 4 - x 3⟫ := ⟨_, rfl⟩
    obtain ⟨g1, hg1⟩ : ∃ y, y = ⟪U 1, x 6 - x 3⟫ := ⟨_, rfl⟩
    have C2 : p1 = a * p1 + b * e1 - m * g1 := by
      have e := (ev (U 1)).1
      rwa [l1 2 (by decide), ← hp1, ← he1, ← hg1] at e
    have B2 : i * p1 - d * e1 + f * g1 = p1 := by
      have e := (ev (U 1)).2.2
      rw [l1 1 (by decide), ← hp1, ← he1, ← hg1] at e; linarith
    have hg : g1 = G * p1 := by
      have h : (b * f - d * m) * (g1 - G * p1) = 0 := by
        linear_combination b * B2 - d * C2 - p1 * eG
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left L0.ne')
    refine ⟨?_, hg1 ▸ hg⟩
    rw [← he1, div_mul_eq_mul_div, eq_div_iff b0.ne']
    linear_combination -C2 + m * hg
  -- `235`
  have U2p : ⟪U 2, x 5 - x 3⟫ = 0 := on W.a2 5 3
  have U2C : ⟪U 2, x 2 - x 3⟫ = 0 := on W.a2 2 3
  obtain ⟨g2, hg2⟩ : ∃ y, y = -⟪U 2, x 6 - x 3⟫ := ⟨_, rfl⟩
  have t2 : 0 < g2 := hg2 ▸ neg_pos.2 (off W.a2 6 3)
  have U2e : ⟪U 2, x 4 - x 3⟫ = -(m / b) * g2 := by
    have e := (ev (U 2)).1
    rw [U2p, U2C] at e
    rw [hg2, neg_mul_neg, div_mul_eq_mul_div, eq_div_iff b0.ne']
    linear_combination -e
  -- `345`, `045`
  have U3p : ⟪U 3, x 5 - x 3⟫ = 0 := on W.a3 5 3
  have U3e : ⟪U 3, x 4 - x 3⟫ = 0 := on W.a3 4 3
  obtain ⟨g3, hg3⟩ : ∃ y, y = -⟪U 3, x 6 - x 3⟫ := ⟨_, rfl⟩
  have t3 : 0 < g3 := hg3 ▸ neg_pos.2 (off W.a3 6 3)
  obtain ⟨p4, hp4⟩ : ∃ y, y = ⟪U 4, x 5 - x 3⟫ := ⟨_, rfl⟩
  have t4 : 0 < p4 := hp4 ▸ off' W.a4 5 3
  have U4e : ⟪U 4, x 4 - x 3⟫ = p4 := by
    have := on W.a4 4 5
    rw [sh, ← hp4] at this; linarith
  have U4g : ⟪U 4, x 6 - x 3⟫ = (1 - J - c) / k * p4 := by
    have eA : ⟪U 4, x 0 - x 3⟫ = p4 := by
      have := on W.a4 0 5
      rw [sh, ← hp4] at this; linarith
    have e := (ev (U 4)).2.1
    rw [eA, U4e, ← hp4] at e
    rw [div_mul_eq_mul_div, eq_div_iff k0.ne']
    linear_combination -e
  -- `016`
  obtain ⟨q0, hq0⟩ : ∃ y, y = ⟪V 0, x 6 - x 3⟫ := ⟨_, rfl⟩
  have Q0 : 0 < q0 := hq0 ▸ off' W.b0 6 3
  obtain ⟨H, hH⟩ : ∃ t, ⟪V 0, x 5 - x 3⟫ = t * q0 := ⟨_, (div_mul_cancel₀ _ Q0.ne').symm⟩
  obtain ⟨s0, hs⟩ : ∃ t, ⟪V 0, x 4 - x 3⟫ = t * q0 := ⟨_, (div_mul_cancel₀ _ Q0.ne').symm⟩
  have lw : ∀ j : Fin 7, j ∈ ({0, 1, 6} : Finset (Fin 7)) → ⟪V 0, x j - x 3⟫ = q0 :=
    fun j hj => by
      have := on W.b0 j 6 hj
      rw [sh, ← hq0] at this; linarith
  have A2 : J * H + c * s0 + k = 1 := by
    have e := (ev (V 0)).2.1
    rw [lw 0 (by decide), ← hq0, hs, hH] at e
    exact mul_right_cancel₀ Q0.ne' (by linear_combination -e)
  have B2 : i * H - d * s0 + f = 1 := by
    have e := (ev (V 0)).2.2
    rw [lw 1 (by decide), ← hq0, hs, hH] at e
    exact mul_right_cancel₀ Q0.ne' (by linear_combination -e)
  have D0 : 0 < c * i + d * J := add_pos (mul_pos c0 i0) (mul_pos d0 J0)
  have H1 : H < 1 := by
    have h : ⟪V 0, x 5 - x 6⟫ < 0 := off W.b0 5 6
    rw [sh, ← hq0, hH] at h
    exact lt_of_mul_lt_mul_right (a := q0) (by linarith) Q0.le
  have ss : s1 < s0 := by
    have HR : J * (R - H) = R - 1 + c * (s0 - s1) := by linear_combination -A2 - eR
    have iR : i * (R - H) = R - 1 - d * (s0 - s1) := by linear_combination -B2 - hR
    have h : (s0 - s1) * (c * i + d * J) = (J - i) * (R - 1) := by
      linear_combination J * iR - i * HR
    have h1 : 0 < (s0 - s1) * (c * i + d * J) := h ▸ mul_pos (sub_pos.2 iJ) (sub_pos.2 R1)
    exact sub_pos.1 (pos_of_mul_pos_left h1 D0.le)
  have low : b * s0 ≤ H + m := by
    have es0 : s0 * (c * i + d * J) = i * (1 - k) - J * (1 - f) := by
      linear_combination i * A2 - J * B2
    have eH : H * (c * i + d * J) = d * (1 - k) + c * (1 - f) := by
      linear_combination d * A2 + c * B2
    refine le_of_mul_le_mul_right ?_ D0
    have e1 : b * s0 * (c * i + d * J) = b * (i * (1 - k) - J * (1 - f)) := by
      rw [mul_assoc, es0]
    have e2 : (H + m) * (c * i + d * J) = d * (1 - k) + c * (1 - f) + m * (c * i + d * J) := by
      rw [add_mul, eH]
    rw [e1, e2]; exact W.low
  -- `126`
  obtain ⟨q1, hq1⟩ : ∃ y, y = ⟪V 1, x 6 - x 3⟫ := ⟨_, rfl⟩
  have Q1 : 0 < q1 := hq1 ▸ off' W.b1 6 3
  obtain ⟨N, hN⟩ : ∃ t, ⟪V 1, x 5 - x 3⟫ = t * q1 := ⟨_, (div_mul_cancel₀ _ Q1.ne').symm⟩
  obtain ⟨t', ht'⟩ : ∃ t, ⟪V 1, x 4 - x 3⟫ = t * q1 := ⟨_, (div_mul_cancel₀ _ Q1.ne').symm⟩
  have lz : ∀ j : Fin 7, j ∈ ({1, 2, 6} : Finset (Fin 7)) → ⟪V 1, x j - x 3⟫ = q1 :=
    fun j hj => by
      have := on W.b1 j 6 hj
      rw [sh, ← hq1] at this; linarith
  have C3 : a = N - b * t' + m := by
    have e2 := (ev (V 1)).1
    rw [hN, ht', ← hq1, lz 2 (by decide)] at e2
    exact mul_right_cancel₀ Q1.ne' (by linear_combination -e2)
  have et' : t' = (N + m - a) / b := by
    rw [eq_div_iff b0.ne']; linear_combination C3
  -- `236`, `346`, `046`
  have V2g : ⟪V 2, x 6 - x 3⟫ = 0 := on W.b2 6 3
  have V2C : ⟪V 2, x 2 - x 3⟫ = 0 := on W.b2 2 3
  obtain ⟨r, hr⟩ : ∃ y, y = -⟪V 2, x 5 - x 3⟫ := ⟨_, rfl⟩
  have V2e : ⟪V 2, x 4 - x 3⟫ < 0 := off W.b2 4 3
  have V2p : ⟪V 2, x 5 - x 3⟫ = b * ⟪V 2, x 4 - x 3⟫ := by
    have e := (ev (V 2)).1
    rw [V2C, V2g] at e; linarith
  have t5 : 0 < r := by
    rw [hr, V2p]; exact neg_pos.2 (mul_neg_of_pos_of_neg b0 V2e)
  have V2e' : ⟪V 2, x 4 - x 3⟫ = -(r / b) := by
    rw [hr, V2p]; field_simp
  have V3e : ⟪V 3, x 4 - x 3⟫ = 0 := on W.b3 4 3
  have V3g : ⟪V 3, x 6 - x 3⟫ = 0 := on W.b3 6 3
  obtain ⟨p8, hp8⟩ : ∃ y, y = -⟪V 3, x 5 - x 3⟫ := ⟨_, rfl⟩
  have t8 : 0 < p8 := hp8 ▸ neg_pos.2 (off W.b3 5 3)
  obtain ⟨g9, hg9⟩ : ∃ y, y = ⟪V 4, x 6 - x 3⟫ := ⟨_, rfl⟩
  have t9 : 0 < g9 := hg9 ▸ off' W.b4 6 3
  have V4e : ⟪V 4, x 4 - x 3⟫ = g9 := by
    have := on W.b4 4 6
    rw [sh, ← hg9] at this; linarith
  have V4p : ⟪V 4, x 5 - x 3⟫ = (1 - c - k) / J * g9 := by
    have eA : ⟪V 4, x 0 - x 3⟫ = g9 := by
      have := on W.b4 0 6
      rw [sh, ← hg9] at this; linarith
    have e := (ev (V 4)).2.1
    rw [eA, V4e, ← hg9] at e
    rw [div_mul_eq_mul_div, eq_div_iff J0.ne']
    linear_combination -e
  refine ⟨R, s1, H, s0, G, N, ⟨R1, s10, bs1, bgt, wd, H1, ss, low, G0⟩, A2,
    ⟨⟨g0, t0, fun vp ve vg => ?_⟩, ⟨p1, t1, fun vp ve vg => ?_⟩, ⟨g2, t2, fun vp ve vg => ?_⟩,
      ⟨g3, t3, fun vp ve vg => ?_⟩, ⟨p4, t4, fun vp ve vg => ?_⟩, ⟨q0, Q0, fun vp ve vg => ?_⟩,
      ⟨q1, Q1, fun vp ve vg => ?_⟩, ⟨r, t5, fun vp ve vg => ?_⟩, ⟨p8, t8, fun vp ve vg => ?_⟩,
      ⟨g9, t9, fun vp ve vg => ?_⟩⟩⟩
  all_goals rw [inner_view]
  · rw [p0, e0, ← hg0]; ring
  · rw [U1.1, U1.2, ← hp1]; ring
  · rw [U2p, U2e, show ⟪U 2, x 6 - x 3⟫ = -g2 by rw [hg2, neg_neg]]; ring
  · rw [U3p, U3e, show ⟪U 3, x 6 - x 3⟫ = -g3 by rw [hg3, neg_neg]]; ring
  · rw [U4e, U4g, ← hp4]; ring
  · rw [hH, hs, ← hq0]; ring
  · rw [hN, ht', et', ← hq1]; ring
  · rw [V2e', V2g, show ⟪V 2, x 5 - x 3⟫ = -r by rw [hr, neg_neg]]; ring
  · rw [V3e, V3g, show ⟪V 3, x 5 - x 3⟫ = -p8 by rw [hp8, neg_neg]]; ring
  · rw [V4p, V4e, ← hg9]; ring

theorem near {q : ℝ → ℝ} (c : ContinuousAt q 0) (h : 0 < q 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < q ε :=
  nhdsWithin_le_nhds (c.eventually (eventually_gt_nhds h))

/-- The row of the quadrilateral `0 5 2 6`, from the views next to `p - b e + m g`. -/
theorem rowOne (W : Solid x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) :
    0 ≤ ⟪view x 1 (-b) m, x 6 - x 2⟫ := by
  have Wr := W.toRing
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := Wr.pos
  obtain ⟨R, s1, H, s0, G, N, B, A2, Vl⟩ := values W
  have c0 := W.c0
  have J0 : 0 < J := i0.trans W.iJ
  have s00 : 0 < s0 := B.s10.trans B.ss
  have bs0 : b * s1 < b * s0 := mul_lt_mul_of_pos_left B.ss b0
  -- the numbers of the crossing of `56` over `02`
  have N0 : 0 < (1 + m) * c - (1 - J - k) * b := by
    have e : (1 - J - k) = c * s0 - J * (1 - H) := by linear_combination -A2
    have h1 := mul_le_mul_of_nonneg_left B.low c0.le
    have h2 := mul_pos (sub_pos.2 B.H1) (add_pos c0 (mul_pos b0 J0))
    rw [e]; linarith
  have E0 : 0 < b * (J + k) + c * (1 + m) :=
    add_pos (mul_pos b0 (add_pos J0 k0)) (mul_pos c0 (by linarith))
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ,
      D = fun ε => (a * (J + k) - 1 - m) * (b - ε) + (1 + m) * (a * c + b) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ, v = fun ε => ((1 + m) * c - (1 - J - k) * (b - ε)) / D ε :=
    ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = fun ε => 1 - a * v ε := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ → ℝ, t = fun ε => (u ε * c - v ε * b) / (b - ε) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ → ℝ, l = fun ε => t ε + u ε * J + v ε := ⟨_, rfl⟩
  have D00 : D 0 = a * (b * (J + k) + c * (1 + m)) := by rw [hD]; ring
  have D0p : 0 < D 0 := D00 ▸ mul_pos a0 E0
  have D0' : D 0 ≠ 0 := D0p.ne'
  have bz : b - 0 ≠ 0 := by simpa using b0.ne'
  have cD : ContinuousAt D 0 := by rw [hD]; fun_prop
  have cv : ContinuousAt v 0 := by rw [hv]; fun_prop (disch := assumption)
  have cu : ContinuousAt u 0 := by rw [hu]; fun_prop
  have ct : ContinuousAt t 0 := by rw [ht]; fun_prop (disch := assumption)
  have cl : ContinuousAt l 0 := by rw [hl]; fun_prop
  have v00 : v 0 = ((1 + m) * c - (1 - J - k) * b) / D 0 := by simp [hv]
  have v0p : 0 < v 0 := v00 ▸ div_pos N0 D0p
  have u00 : u 0 = b / (b * (J + k) + c * (1 + m)) := by
    have e : v 0 * D 0 = (1 + m) * c - (1 - J - k) * b := by
      rw [v00, div_mul_cancel₀ _ D0']
    rw [hu, eq_div_iff E0.ne']
    rw [D00] at e
    linear_combination -e
  have u0p : 0 < u 0 := u00 ▸ div_pos b0 E0
  have u01 : 0 < 1 - u 0 := by
    have e : 1 - u 0 = a * v 0 := by rw [hu]; ring
    exact e ▸ mul_pos a0 v0p
  have t0p : 0 < t 0 := by
    have e : u 0 * c - v 0 * b
        = b * (b * (1 - J - k) - c * (1 + m - a)) / (a * (b * (J + k) + c * (1 + m))) := by
      rw [u00, v00, D00]; field_simp; ring
    have h : 0 < u 0 * c - v 0 * b :=
      e ▸ div_pos (mul_pos b0 (sub_pos.2 W.front)) (mul_pos a0 E0)
    have et : t 0 = (u 0 * c - v 0 * b) / b := by simp [ht]
    exact et ▸ div_pos h b0
  have l0p : 0 < l 0 := by
    have e : l 0 = t 0 + u 0 * J + v 0 := by rw [hl]
    rw [e]; linarith [mul_pos u0p J0]
  -- `1 - l = m t + k u + m v`
  have l1e : ∀ ε, D ε ≠ 0 → b - ε ≠ 0 → 1 - l ε - u ε * k - v ε * m = t ε * m := by
    intro ε hD0 hb0
    have ev' : v ε * D ε = (1 + m) * c - (1 - J - k) * (b - ε) := by
      rw [hv]; exact div_mul_cancel₀ _ hD0
    have et : t ε * (b - ε) = u ε * c - v ε * b := by rw [ht]; exact div_mul_cancel₀ _ hb0
    have eu : u ε = 1 - a * v ε := by rw [hu]
    have el : l ε = t ε + u ε * J + v ε := by rw [hl]
    have eD : D ε = (a * (J + k) - 1 - m) * (b - ε) + (1 + m) * (a * c + b) := by rw [hD]
    have h : (1 - u ε * (J + k) - v ε * (1 + m) - t ε * (1 + m)) * (b - ε) = 0 := by
      rw [eD] at ev'
      rw [eu] at et ⊢
      linear_combination ev' - (1 + m) * et
    have h' := (mul_eq_zero.1 h).resolve_right hb0
    rw [el]; linear_combination h'
  have l01 : 0 < 1 - l 0 := by
    have h := l1e 0 D0' bz
    have h1 := mul_pos t0p m0
    have h2 := mul_pos u0p k0
    have h3 := mul_pos v0p m0
    linarith
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ⟪view x 1 (ε - b) m, x 6 - x 2⟫ := by
    have A0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < R * 1 + s1 * (ε - b) + m := by
      refine small (by fun_prop) ?_
      have h1 : b * s1 < 1 + m := by linarith [B.low, B.H1]
      linarith [B.R1]
    have A1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 + (m * G + 1 - a) / b * (ε - b) + G * m := by
      refine small (by fun_prop) ?_
      have e : 1 + (m * G + 1 - a) / b * (0 - b) + G * m = a := by
        have := b0.ne'
        field_simp; ring
      rw [e]; exact a0
    have A4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(1 + (ε - b) + (1 - J - c) / k * m) := by
      refine small (by fun_prop) ?_
      have e : -(1 + (0 - b) + (1 - J - c) / k * m) = -((1 - b) * k + m * (1 - J - c)) / k := by
        have := k0.ne'
        field_simp; ring
      rw [e]; exact div_pos (neg_pos.2 W.alt) k0
    have A6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < N * 1 + (N + m - a) / b * (ε - b) + m := by
      refine small (by fun_prop) ?_
      have e : N * 1 + (N + m - a) / b * (0 - b) + m = a := by
        have := b0.ne'
        field_simp; ring
      rw [e]; exact a0
    have A9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -((1 - c - k) / J * 1 + (ε - b) + m) := by
      refine small (by fun_prop) ?_
      have h : (1 - c - k) / J < b - m := (div_lt_iff₀ J0).2 W.wide
      linarith
    have B1 := near cD D0p
    have B2 := near cv v0p
    have B3 := near cu u0p
    have B4 := near (continuousAt_const.sub cu) u01
    have B5 := near ct t0p
    have B6 := near cl l0p
    have B7 := near (continuousAt_const.sub cl) l01
    have B8 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < b - ε := small (by fun_prop) (by simpa using b0)
    filter_upwards [A0, A1, A4, A6, A9, B1, B3, B4, B5, B6, B7, B8, self_mem_nhdsWithin] with ε
      a0' a1 a4 a6 a9 b1 b3 b4 b5 b6 b7 b8 (ε0 : 0 < ε)
    obtain ⟨w, hw⟩ : ∃ w, w = view x 1 (ε - b) m := ⟨_, rfl⟩
    have p0 : 0 < ⟪U 0, w⟫ := hw ▸ view_pos Vl.u0 a0'
    have p1 : 0 < ⟪U 1, w⟫ := hw ▸ view_pos Vl.u1 a1
    have p2 : ⟪U 2, w⟫ < 0 := hw ▸ view_neg Vl.u2 (by
      have e : -(m / b) * (ε - b) - m = -(ε * m / b) := by
        have := b0.ne'
        field_simp; ring
      rw [e]; exact neg_neg_of_pos (div_pos (mul_pos ε0 m0) b0))
    have p4 : ⟪U 4, w⟫ < 0 := hw ▸ view_neg Vl.u4 (by linarith)
    have p5 : 0 < ⟪V 0, w⟫ := hw ▸ view_pos Vl.v0 (by
      have := mul_pos s00 ε0
      linarith [B.low])
    have p6 : 0 < ⟪V 1, w⟫ := hw ▸ view_pos Vl.v1 a6
    have p7 : ⟪V 2, w⟫ < 0 := hw ▸ view_neg Vl.v2 (by
      have e : -(1 : ℝ) - (ε - b) / b = -(ε / b) := by
        have := b0.ne'
        field_simp; ring
      rw [e]; exact neg_neg_of_pos (div_pos ε0 b0))
    have p9 : ⟪V 4, w⟫ < 0 := hw ▸ view_neg Vl.v4 (by linarith)
    have ho : HasOutline x w ![0, 5, 2, 6] := by
      refine outline_of Wr (ne_zero_of_pos p0) _ ![0, 1, 6, 5] ![4, 2, 7, 9]
        (fun j => ?_) (fun j => ?_) (by unfold StoppedWall.ringFaces; decide)
      · fin_cases j
        exacts [p0, p1, p6, p5]
      · fin_cases j
        exacts [p4, p2, p7, p9]
    have eg := l1e ε b1.ne' b8.ne'
    have et : t ε * (b - ε) = u ε * c - v ε * b := by rw [ht]; exact div_mul_cancel₀ _ b8.ne'
    have eu : u ε = 1 - a * v ε := by rw [hu]
    have el : l ε = t ε + u ε * J + v ε := by rw [hl]
    have ev' : (1 - u ε) * a⁻¹ = v ε := by
      rw [eu]; have := a0.ne'; field_simp; ring
    have cross : l ε • x (![0, 5, 2, 6] 1) + (1 - l ε) • x (![0, 5, 2, 6] 3) -
        (u ε • x (![0, 5, 2, 6] 0) + (1 - u ε) • x (![0, 5, 2, 6] 2)) = t ε • w := by
      change l ε • x 5 + (1 - l ε) • x 6 - (u ε • x 0 + (1 - u ε) • x 2) = t ε • w
      have e0 : x 0 = x 3 + (x 0 - x 3) := by abel
      have e5 : x 5 = x 3 + (x 5 - x 3) := by abel
      have e6 : x 6 = x 3 + (x 6 - x 3) := by abel
      have eC : x 2 = x 3 + a⁻¹ • ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) := by
        have e : x 2 - x 3 = a⁻¹ • ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) := by
          rw [eq_inv_smul_iff₀ a0.ne']
          conv_rhs => rw [W.hm]
          module
        rw [← e]; abel
      rw [eC, e0, e5, e6, W.hA, hw, SweepThroughAFace.view]
      generalize x 5 - x 3 = p
      generalize x 4 - x 3 = e
      generalize x 6 - x 3 = g
      match_scalars
      · ring
      · linear_combination el - ev'
      · linear_combination eg - m * ev'
      · linear_combination et + b * ev'
    have h := quad_front (injective Wr) (by decide) ho hL b6.le (sub_nonneg.1 b7.le) b3.le
      (sub_nonneg.1 b4.le) b5 cross
    change max ⟪x 0, w⟫ ⟪x 2, w⟫ ≤ min ⟪x 5, w⟫ ⟪x 6, w⟫ at h
    rw [← hw]
    exact SweepThroughAFace.rise (le_min_iff.1 (max_le_iff.1 h).2).2
  have cont : Continuous fun ε => view x 1 (ε - b) m :=
    continuous_view (by fun_prop) (by fun_prop) (by fun_prop)
  have h := limit cont ev
  rwa [zero_sub] at h

/-- The row of the quadrilateral `1 2 3 5`, from the views next to `p - b e`. -/
theorem rowTwo (W : Solid x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) :
    0 ≤ ⟪view x 1 (-b) 0, x 2 - x 3⟫ := by
  have Wr := W.toRing
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := Wr.pos
  obtain ⟨R, s1, H, s0, G, N, B, A2, Vl⟩ := values W
  have d0 := W.d0
  have J0 : 0 < J := i0.trans W.iJ
  have s00 : 0 < s0 := B.s10.trans B.ss
  have bs0 : b * s1 < b * s0 := mul_lt_mul_of_pos_left B.ss b0
  have f0 : 0 < f := pos_of_mul_pos_right (show 0 < b * f by linarith [mul_pos d0 m0]) b0.le
  -- the numbers of the crossing of `25` over `13`
  obtain ⟨L, hL'⟩ : ∃ L, L = b * f - d * m := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ,
      D = fun ε => (f - i * ε) * L + (b * f - ε * (f + d)) * ((a - 1) * f + i * m) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ → ℝ, t = fun ε => f * L / D ε := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ, v = fun ε => f * (b * f - ε * (f + d)) / D ε := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = fun ε => (m * (b * f - ε * (f + d)) - ε * L) / D ε :=
    ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = a * b * f + m * (b * i - d) := ⟨_, rfl⟩
  have E0 : 0 < E := hE ▸ add_pos (mul_pos (mul_pos a0 b0) f0)
    (mul_pos m0 (sub_pos.2 (by rw [mul_comm]; exact di)))
  have L0' : 0 < L := hL' ▸ L0
  have D00 : D 0 = f * E := by rw [hD, hE, hL']; ring
  have D0p : 0 < D 0 := D00 ▸ mul_pos f0 E0
  have D0' : D 0 ≠ 0 := D0p.ne'
  have cD : ContinuousAt D 0 := by rw [hD]; fun_prop
  have ct : ContinuousAt t 0 := by rw [ht]; fun_prop (disch := assumption)
  have cv : ContinuousAt v 0 := by rw [hv]; fun_prop (disch := assumption)
  have cu : ContinuousAt u 0 := by rw [hu]; fun_prop (disch := assumption)
  have t0p : 0 < t 0 := by
    have e : t 0 = f * L / D 0 := by rw [ht]
    exact e ▸ div_pos (mul_pos f0 L0') D0p
  have v00 : v 0 = b * f / E := by
    have e : v 0 = f * (b * f) / D 0 := by simp [hv]
    rw [e, D00, mul_div_mul_left _ _ f0.ne']
  have v0p : 0 < v 0 := v00 ▸ div_pos (mul_pos b0 f0) E0
  have u00 : u 0 = m * b / E := by
    have e : u 0 = f * (m * b) / D 0 := by
      have : u 0 = m * (b * f) / D 0 := by simp [hu]
      rw [this]; ring
    rw [e, D00, mul_div_mul_left _ _ f0.ne']
  have u0p : 0 < u 0 := u00 ▸ div_pos (mul_pos m0 b0) E0
  have u01 : 0 < 1 - u 0 := by
    rw [u00, sub_pos, div_lt_one E0, hE]; linarith [W.steep]
  have l01 : 0 < 1 - a * v 0 := by
    have e : a * v 0 = a * b * f / E := by rw [v00]; ring
    rw [e, sub_pos, div_lt_one E0, hE]
    linarith [mul_pos m0 (sub_pos.2 (show d < b * i by rw [mul_comm]; exact di))]
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ⟪view x 1 (ε - b) ε, x 2 - x 3⟫ := by
    have A0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(R * 1 + s1 * (ε - b) + ε) := by
      refine small (by fun_prop) ?_
      linarith [B.bs1]
    have A1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 + (m * G + 1 - a) / b * (ε - b) + G * ε := by
      refine small (by fun_prop) ?_
      have e : 1 + (m * G + 1 - a) / b * (0 - b) + G * 0 = a - m * G := by
        have := b0.ne'
        field_simp; ring
      rw [e]; exact sub_pos.2 B.steep
    have A2' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(m / b) * (ε - b) - ε := by
      refine small (by fun_prop) ?_
      have e : -(m / b) * (0 - b) - 0 = m := by
        have := b0.ne'
        field_simp; ring
      rw [e]; exact m0
    have A4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(1 + (ε - b) + (1 - J - c) / k * ε) := by
      refine small (by fun_prop) ?_
      linarith [B.b1]
    have A5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(H * 1 + s0 * (ε - b) + ε) := by
      refine small (by fun_prop) ?_
      linarith [B.bs1, B.R1, B.H1]
    have A6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(N * 1 + (N + m - a) / b * (ε - b) + ε) := by
      refine small (by fun_prop) ?_
      have e : -(N * 1 + (N + m - a) / b * (0 - b) + 0) = m - a := by
        have := b0.ne'
        field_simp; ring
      rw [e]; exact sub_pos.2 W.am
    have A9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -((1 - c - k) / J * 1 + (ε - b) + ε) := by
      refine small (by fun_prop) ?_
      have h : (1 - c - k) / J < b - m := (div_lt_iff₀ J0).2 W.wide
      linarith
    have B1 := near cD D0p
    have B2 := near ct t0p
    have B3 := near cv v0p
    have B4 := near cu u0p
    have B5 := near (continuousAt_const.sub cu) u01
    have B6 := near (continuousAt_const.sub (continuousAt_const.mul cv)) l01
    filter_upwards [A0, A1, A2', A4, A5, A6, A9, B1, B2, B3, B4, B5, B6, self_mem_nhdsWithin]
      with ε a0' a1 a2 a4 a5 a6 a9 b1 b2 b3 b4 b5 b6 (ε0 : 0 < ε)
    obtain ⟨w, hw⟩ : ∃ w, w = view x 1 (ε - b) ε := ⟨_, rfl⟩
    have p0 : ⟪U 0, w⟫ < 0 := hw ▸ view_neg Vl.u0 (by linarith)
    have p1 : 0 < ⟪U 1, w⟫ := hw ▸ view_pos Vl.u1 a1
    have p2 : 0 < ⟪U 2, w⟫ := hw ▸ view_pos Vl.u2 a2
    have p3 : ⟪U 3, w⟫ < 0 := hw ▸ view_neg Vl.u3 (by linarith)
    have p5 : ⟪V 0, w⟫ < 0 := hw ▸ view_neg Vl.v0 (by linarith)
    have p6 : ⟪V 1, w⟫ < 0 := hw ▸ view_neg Vl.v1 (by linarith)
    have p7 : ⟪V 2, w⟫ < 0 := hw ▸ view_neg Vl.v2 (by
      have e : -(1 : ℝ) - (ε - b) / b = -(ε / b) := by
        have := b0.ne'
        field_simp; ring
      rw [e]; exact neg_neg_of_pos (div_pos ε0 b0))
    have ho : HasOutline x w ![1, 2, 3, 5] := by
      refine outline_of Wr (ne_zero_of_pos p1) _ ![1, 2, 2, 1] ![6, 7, 3, 0]
        (fun j => ?_) (fun j => ?_) (by unfold StoppedWall.ringFaces; decide)
      · fin_cases j
        exacts [p1, p2, p2, p1]
      · fin_cases j
        exacts [p6, p7, p3, p0]
    have et : t ε * D ε = f * L := by rw [ht]; exact div_mul_cancel₀ _ b1.ne'
    have ev' : v ε * D ε = f * (b * f - ε * (f + d)) := by
      rw [hv]; exact div_mul_cancel₀ _ b1.ne'
    have eu : u ε * D ε = m * (b * f - ε * (f + d)) - ε * L := by
      rw [hu]; exact div_mul_cancel₀ _ b1.ne'
    have eD : D ε = (f - i * ε) * L + (b * f - ε * (f + d)) * ((a - 1) * f + i * m) := by
      rw [hD]
    have E1 : v ε + (1 - a * v ε) - u ε * i = t ε := by
      refine mul_right_cancel₀ b1.ne' ?_
      have h : f * ((v ε + (1 - a * v ε) - u ε * i) * D ε - t ε * D ε) = 0 := by
        have h' : (1 - a) * (v ε * D ε) + D ε - i * (u ε * D ε) - t ε * D ε = 0 := by
          rw [ev', eu, et, eD]; ring
        linear_combination f * h'
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left f0.ne')
    have E2 : -(v ε * b) + u ε * d = t ε * (ε - b) := by
      refine mul_right_cancel₀ b1.ne' ?_
      have e1 : (-(v ε * b) + u ε * d) * D ε = -(b * (v ε * D ε)) + d * (u ε * D ε) := by ring
      have e2 : t ε * (ε - b) * D ε = (ε - b) * (t ε * D ε) := by ring
      rw [e1, e2, ev', eu, et, hL']; ring
    have E3 : v ε * m - u ε * f = t ε * ε := by
      refine mul_right_cancel₀ b1.ne' ?_
      have e1 : (v ε * m - u ε * f) * D ε = m * (v ε * D ε) - f * (u ε * D ε) := by ring
      have e2 : t ε * ε * D ε = ε * (t ε * D ε) := by ring
      rw [e1, e2, ev', eu, et]; ring
    have ea : a * v ε * a⁻¹ = v ε := by have := a0.ne'; field_simp
    have cross : (a * v ε) • x (![1, 2, 3, 5] 1) + (1 - a * v ε) • x (![1, 2, 3, 5] 3) -
        (u ε • x (![1, 2, 3, 5] 0) + (1 - u ε) • x (![1, 2, 3, 5] 2)) = t ε • w := by
      change (a * v ε) • x 2 + (1 - a * v ε) • x 5 - (u ε • x 1 + (1 - u ε) • x 3) = t ε • w
      have e1 : x 1 = x 3 + (x 1 - x 3) := by abel
      have e5 : x 5 = x 3 + (x 5 - x 3) := by abel
      have eC : x 2 = x 3 + a⁻¹ • ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) := by
        have e : x 2 - x 3 = a⁻¹ • ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) := by
          rw [eq_inv_smul_iff₀ a0.ne']
          conv_rhs => rw [W.hm]
          module
        rw [← e]; abel
      rw [eC, e1, e5, W.hB, hw, SweepThroughAFace.view]
      generalize x 5 - x 3 = p
      generalize x 4 - x 3 = e
      generalize x 6 - x 3 = g
      match_scalars
      · ring
      · linear_combination E1 + ea
      · linear_combination E2 - b * ea
      · linear_combination E3 + m * ea
    have h := quad_front (injective Wr) (by decide) ho hL (mul_pos a0 b3).le
      (sub_nonneg.1 b6.le) b4.le (sub_nonneg.1 b5.le) b2 cross
    change max ⟪x 1, w⟫ ⟪x 3, w⟫ ≤ min ⟪x 2, w⟫ ⟪x 5, w⟫ at h
    rw [← hw]
    exact SweepThroughAFace.rise (le_min_iff.1 (max_le_iff.1 h).2).1
  have cont : Continuous fun ε => view x 1 (ε - b) ε :=
    continuous_view (by fun_prop) (by fun_prop) (by fun_prop)
  have h := limit cont ev
  rwa [zero_sub] at h

/-- The theorem for one solid. -/
theorem isLocallyRupert (W : Solid x U V a b m i d f J c k) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  have Wr := W.toRing
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := Wr.pos
  have r1 := rowOne W hL
  have r2 := rowTwo W hL
  obtain ⟨z, hz⟩ : ∃ z, z = x 2 - x 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = x 6 - x 3 := ⟨_, rfl⟩
  have z0 : z ≠ 0 := by
    rw [hz, sub_ne_zero]
    exact fun h => absurd (injective Wr h) (by decide)
  have w1 : view x 1 (-b) m = a • z := by
    rw [hz, SweepThroughAFace.view]
    conv_lhs => rw [W.hm]
    module
  have w2 : view x 1 (-b) 0 = a • z - m • g := by
    have e : view x 1 (-b) 0 = view x 1 (-b) m - m • g := by
      rw [hg]; simp only [SweepThroughAFace.view]; module
    rw [e, w1]
  have e62 : x 6 - x 2 = g - z := by rw [hg, hz, sub_sub_sub_cancel_right]
  rw [w1, e62, real_inner_smul_left, inner_sub_right] at r1
  rw [w2, ← hz, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm z g] at r2
  have zz : 0 < ⟪z, z⟫ := real_inner_self_pos.2 z0
  have h1 : ⟪z, z⟫ ≤ ⟪z, g⟫ := sub_nonneg.1 (nonneg_of_mul_nonneg_right r1 a0)
  have h2 := mul_le_mul_of_nonneg_left h1 m0.le
  have h3 := mul_lt_mul_of_pos_right W.am zz
  linarith

end FacePlaneRows

open FacePlaneRows in
/-- The theorem for every linear image. -/
theorem viewsInAFacePlane_isLocallyRupert (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³)
    (a b m i d f J c k : ℝ)
    (a0 : IsOuterNormal x {0, 1, 5} (U 0)) (a1 : IsOuterNormal x {1, 2, 5} (U 1))
    (a2 : IsOuterNormal x {2, 3, 5} (U 2)) (a3 : IsOuterNormal x {3, 4, 5} (U 3))
    (a4 : IsOuterNormal x {0, 4, 5} (U 4)) (b0 : IsOuterNormal x {0, 1, 6} (V 0))
    (b1 : IsOuterNormal x {1, 2, 6} (V 1)) (b2 : IsOuterNormal x {2, 3, 6} (V 2))
    (b3 : IsOuterNormal x {3, 4, 6} (V 3)) (b4 : IsOuterNormal x {0, 4, 6} (V 4))
    (hm : x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3))
    (hA : x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3))
    (hB : x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3))
    (c0 : 0 < c) (d0 : 0 < d) (iJ : i < J) (J1 : J < 1) (am : a < m)
    (front : c * (1 + m - a) < b * (1 - J - k)) (steep : m * (b * (1 - i) + d) < a * b * f)
    (alt : (1 - b) * k + m * (1 - J - c) < 0) (wide : 1 - c - k < (b - m) * J)
    (low : b * (i * (1 - k) - J * (1 - f)) ≤ d * (1 - k) + c * (1 - f) + m * (c * i + d * J))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun j => A (x j)) :=
  have W : Solid x U V a b m i d f J c k :=
    ⟨⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩,
      am, front, steep, alt, wide, low⟩
  FacePlaneRows.isLocallyRupert (W.map A)

namespace FacePlaneRows

noncomputable def exX : Fin 7 → ℝ³ :=
  ![!₂[1 / 2, 9 / 10, 1 / 5], !₂[2 / 5, -9 / 10, 19 / 20], !₂[10 / 63, -68 / 63, 137 / 126],
    !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]

noncomputable def exU : Fin 5 → ℝ³ :=
  ![!₂[1, 71 / 207, 22 / 23], !₂[1, -185 / 59, -138 / 59], !₂[0, -137 / 126, -68 / 63],
    !₂[0, 0, -1], !₂[1, 1, -2]]

noncomputable def exV : Fin 5 → ℝ³ :=
  ![!₂[17 / 18, 59 / 162, 1], !₂[167 / 364, 27 / 182, 1], !₂[-68 / 63, -10 / 63, 0],
    !₂[-1, 0, 0], !₂[-1 / 5, 1, 1]]

theorem ex_face {t : Finset (Fin 7)} {n : ℝ³} {v : ℝ}
    (h : ∀ j, (j ∈ t → ⟪n, exX j⟫ = v) ∧ (j ∉ t → ⟪n, exX j⟫ < v)) : IsOuterNormal exX t n :=
  fun i hi j => ⟨fun hj => ((h j).1 hj).trans ((h i).1 hi).symm,
    fun hj => ((h j).2 hj).trans_eq ((h i).1 hi).symm⟩

/-- A solid that satisfies all hypotheses. -/
theorem ex_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun j => A (exX j)) := by
  refine viewsInAFacePlane_isLocallyRupert exX exU exV (63 / 10) (34 / 5) (137 / 20) (2 / 5)
    (9 / 10) (19 / 20) (1 / 2) (9 / 10) (1 / 5)
    (ex_face (v := 1) ?a0) (ex_face (v := 1) ?a1) (ex_face (v := 0) ?a2)
    (ex_face (v := 0) ?a3) (ex_face (v := 1) ?a4) (ex_face (v := 1) ?b0)
    (ex_face (v := 1) ?b1) (ex_face (v := 0) ?b2) (ex_face (v := 0) ?b3)
    (ex_face (v := 1) ?b4) ?hm ?hA ?hB (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) A
  case hm => ext i; fin_cases i <;> simp [exX] <;> norm_num
  case hA => ext i; fin_cases i <;> simp [exX]
  case hB => ext i; fin_cases i <;> simp [exX]; norm_num
  all_goals
    intro j
    fin_cases j <;> simp [exX, exU, exV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

end FacePlaneRows

end MinimalityExtra
