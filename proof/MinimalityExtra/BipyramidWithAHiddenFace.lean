module

public import MinimalityExtra.BipyramidSweepRows
public import MinimalityExtra.HeightsInAFacePlane
public import MinimalityExtra.PentagonOutline
public import MinimalityExtra.AnglesOfABipyramid

/-!
# A bipyramid over a pentagon with a face hidden along an apex edge

The pentagon is `0 1 2 3 4`, the apices are `5` and `6`. `p`, `e`, `g` are the vectors from `3` to `5`, `4`, `6`. In the view along `g` the
face `125` is not visible: this is the condition `b * (1 - i) ≤ d * (a - 1)`.

- `values`: the signs and the values of the face normals on a view.
- `heights`: from the views in the plane of `015` and from the view perpendicular to `g`.
- `quadRow`: the outline `1 5 4 6` next to the view `e`.
- `pentRow`: the outline `1 5 4 3 2`, or `5 4 3 2 1`, next to the view `g`.
- `isLocallyRupert`: the theorem for one solid. `hiddenFace_isLocallyRupert`: the theorem for every linear image.
- `ex_isLocallyRupert`: a solid that satisfies all hypotheses.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace HiddenFace

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring outline_of ringFaces)
open SweepThroughAFace (view inner_view view_pos view_neg ne_zero_of_pos injective small limit quad_front continuous_view)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k s1 : ℝ}

/-- The solid and the inequalities between its numbers. -/
structure Solid (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 : ℝ) : Prop extends Ring x U V a b m i d f J c k where
  es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k
  s10 : 0 < s1
  K : b * (1 - i) ≤ d * (a - 1)
  fd : f + i < d + 1
  Jc : J + c ≤ 1
  bgt : 1 < b
  v1 : 1 + i * m < f + a * i
  s0m : b * (i * (1 - k) - J * (1 - f)) < m * (c * i + d * J)

theorem Solid.map (W : Solid x U V a b m i d f J c k s1) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Solid (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i))
      a b m i d f J c k s1 :=
  { W.toRing.map A with es := W.es, s10 := W.s10, K := W.K, fd := W.fd, Jc := W.Jc, bgt := W.bgt, v1 := W.v1, s0m := W.s0m }

/-- The values of the ten normals on a view. `R` belongs to the face `015`, `H`, `s0` to `016`, `G` to `125`, `N` to `126`. -/
structure Signs (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 R H s0 G N : ℝ) : Prop where
  u0 : ∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪U 0, view x vp ve vg⟫ = t * (R * vp + s1 * ve + vg)
  u1 : ∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪U 1, view x vp ve vg⟫ = t * (vp + (m * G + 1 - a) / b * ve + G * vg)
  u2 : ∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪U 2, view x vp ve vg⟫ = t * (-(m / b) * ve - vg)
  u3 : ∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪U 3, view x vp ve vg⟫ = t * (-vg)
  u4 : ∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪U 4, view x vp ve vg⟫ = t * (vp + ve + (1 - J - c) / k * vg)
  v0 : ∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪V 0, view x vp ve vg⟫ = t * (H * vp + s0 * ve + vg)
  v1 : ∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪V 1, view x vp ve vg⟫ = t * (N * vp + (N + m - a) / b * ve + vg)
  v2 : ∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪V 2, view x vp ve vg⟫ = t * (-vp - ve / b)
  v3 : ∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪V 3, view x vp ve vg⟫ = t * (-vp)
  v4 : ∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪V 4, view x vp ve vg⟫ = t * ((1 - c - k) / J * vp + ve + vg)

theorem values (W : Solid x U V a b m i d f J c k s1) :
    ∃ R H s0 G N : ℝ, 1 < R ∧ (1 - i) * R = f - d * s1 ∧ G ≤ 0 ∧ N + m - a < 0 ∧ s1 < s0 ∧ b * s0 < m ∧ Signs x U V a b m i d f J c k s1 R H s0 G N := by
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
  have es := W.es
  have sh : ∀ (n : ℝ³) (p q : Fin 7), ⟪n, x p - x q⟫ = ⟪n, x p - x 3⟫ - ⟪n, x q - x 3⟫ := fun n p q => by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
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
    have lv : ∀ j : Fin 7, j ∈ ({0, 1, 5} : Finset (Fin 7)) → ⟪U 0, x j - x 3⟫ = p0 := fun j hj => by
      have := on W.a0 j 5 hj
      rw [sh, ← hp0] at this; linarith
    have A1 : J * p0 + c * e0 + k * g0 = p0 := by
      have e := (ev (U 0)).2.1
      rw [lv 0 (by decide), ← hp0, ← he0, ← hg0] at e; linarith
    have B1 : i * p0 - d * e0 + f * g0 = p0 := by
      have e := (ev (U 0)).2.2
      rw [lv 1 (by decide), ← hp0, ← he0, ← hg0] at e; linarith
    have key : (c * f + d * k) * g0 = (c * (1 - i) + d * (1 - J)) * p0 := by linear_combination d * A1 + c * B1
    have D0 : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 j0) (mul_pos d0 (sub_pos.2 J1))
    have hp : p0 = R * g0 := by
      have h : (c * (1 - i) + d * (1 - J)) * (p0 - R * g0) = 0 := by linear_combination -key - g0 * eR2
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left D0.ne')
    have he : e0 = s1 * g0 := by
      have h : c * (e0 - s1 * g0) = 0 := by linear_combination A1 + (1 - J) * hp + g0 * eR
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left c0.ne')
    have pp : 0 < R * g0 := hp ▸ hp0 ▸ pre0
    have Rp : 0 < R := by
      have h : 0 < R * (c * (1 - i) + d * (1 - J)) := eR2 ▸ add_pos (mul_pos c0 (by
        have h := pos_of_mul_pos_right (show 0 < b * f by linarith [mul_pos d0 m0]) b0.le
        exact h)) (mul_pos d0 k0)
      exact pos_of_mul_pos_left h D0.le
    exact ⟨pos_of_mul_pos_right pp Rp.le, hp0 ▸ hp, he0 ▸ he⟩
  obtain ⟨t0, p0, e0⟩ := U0
  have R1 : 1 < R := by
    have h1 : ⟪U 0, x 6 - x 5⟫ < 0 := off W.a0 6 5
    rw [sh, ← hg0, p0] at h1
    exact lt_of_mul_lt_mul_right (a := g0) (by linarith) t0.le
  -- `125`
  have a1' : 1 < a := by
    have h : 0 < d * (a - 1) := (mul_pos b0 j0).trans_le W.K
    exact sub_pos.1 (pos_of_mul_pos_right h d0.le)
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (b * (1 - i) - d * (a - 1)) / (b * f - d * m) := ⟨_, rfl⟩
  have eG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := by rw [hG, div_mul_cancel₀ _ L0.ne']
  have G0 : G ≤ 0 := hG ▸ div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 W.K) L0.le
  obtain ⟨p1, hp1⟩ : ∃ y, y = ⟪U 1, x 5 - x 3⟫ := ⟨_, rfl⟩
  have t1 : 0 < p1 := hp1 ▸ off' W.a1 5 3
  have l1 : ∀ j : Fin 7, j ∈ ({1, 2, 5} : Finset (Fin 7)) → ⟪U 1, x j - x 3⟫ = p1 := fun j hj => by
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
      have h : (b * f - d * m) * (g1 - G * p1) = 0 := by linear_combination b * B2 - d * C2 - p1 * eG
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
  have lw : ∀ j : Fin 7, j ∈ ({0, 1, 6} : Finset (Fin 7)) → ⟪V 0, x j - x 3⟫ = q0 := fun j hj => by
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
  have ss : s1 < s0 := by
    have HR : J * (R - H) = R - 1 + c * (s0 - s1) := by linear_combination -A2 - eR
    have iR : i * (R - H) = R - 1 - d * (s0 - s1) := by linear_combination -B2 - hR
    have h : (s0 - s1) * (c * i + d * J) = (J - i) * (R - 1) := by linear_combination J * iR - i * HR
    have h1 : 0 < (s0 - s1) * (c * i + d * J) := h ▸ mul_pos (sub_pos.2 iJ) (sub_pos.2 R1)
    exact sub_pos.1 (pos_of_mul_pos_left h1 D0.le)
  have sm : b * s0 < m := by
    have e : s0 * (c * i + d * J) = i * (1 - k) - J * (1 - f) := by linear_combination i * A2 - J * B2
    refine lt_of_mul_lt_mul_right (a := c * i + d * J) ?_ D0.le
    rw [mul_assoc, e]; exact W.s0m
  -- `126`
  obtain ⟨q1, hq1⟩ : ∃ y, y = ⟪V 1, x 6 - x 3⟫ := ⟨_, rfl⟩
  have Q1 : 0 < q1 := hq1 ▸ off' W.b1 6 3
  obtain ⟨N, hN⟩ : ∃ t, ⟪V 1, x 5 - x 3⟫ = t * q1 := ⟨_, (div_mul_cancel₀ _ Q1.ne').symm⟩
  obtain ⟨t', ht'⟩ : ∃ t, ⟪V 1, x 4 - x 3⟫ = t * q1 := ⟨_, (div_mul_cancel₀ _ Q1.ne').symm⟩
  have lz : ∀ j : Fin 7, j ∈ ({1, 2, 6} : Finset (Fin 7)) → ⟪V 1, x j - x 3⟫ = q1 := fun j hj => by
    have := on W.b1 j 6 hj
    rw [sh, ← hq1] at this; linarith
  have C3 : a = N - b * t' + m := by
    have e2 := (ev (V 1)).1
    rw [hN, ht', ← hq1, lz 2 (by decide)] at e2
    exact mul_right_cancel₀ Q1.ne' (by linear_combination -e2)
  have B3 : i * N - d * t' + f = 1 := by
    have e := (ev (V 1)).2.2
    rw [lz 1 (by decide), ← hq1, ht', hN] at e
    exact mul_right_cancel₀ Q1.ne' (by linear_combination -e)
  have et' : t' = (N + m - a) / b := by
    rw [eq_div_iff b0.ne']; linear_combination C3
  have N1 : N + m - a < 0 := by
    have e : (N + m - a) * (i * b - d) = b * (1 + i * m - f - a * i) := by linear_combination b * B3 + d * C3
    have h : (N + m - a) * (i * b - d) < 0 := e ▸ mul_neg_of_pos_of_neg b0 (by linarith [W.v1])
    exact neg_of_mul_neg_left h (sub_pos.2 di).le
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
  refine ⟨R, H, s0, G, N, R1, hR, G0, N1, ss, sm, ⟨⟨g0, t0, fun vp ve vg => ?_⟩, ⟨p1, t1, fun vp ve vg => ?_⟩, ⟨g2, t2, fun vp ve vg => ?_⟩,
    ⟨g3, t3, fun vp ve vg => ?_⟩, ⟨p4, t4, fun vp ve vg => ?_⟩, ⟨q0, Q0, fun vp ve vg => ?_⟩, ⟨q1, Q1, fun vp ve vg => ?_⟩, ⟨r, t5, fun vp ve vg => ?_⟩,
    ⟨p8, t8, fun vp ve vg => ?_⟩, ⟨g9, t9, fun vp ve vg => ?_⟩⟩⟩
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

/-- Vertex relabelling keeps outer normals. -/
theorem outer_comp {t t' : Finset (Fin 7)} {n : ℝ³} (σ : Fin 7 → Fin 7) (h : IsOuterNormal x t' n) (ht : ∀ j, j ∈ t ↔ σ j ∈ t') :
    IsOuterNormal (fun i => x (σ i)) t n :=
  fun _ hi j => ⟨fun hj => (h _ ((ht _).1 hi) (σ j)).1 ((ht j).1 hj), fun hj => (h _ ((ht _).1 hi) (σ j)).2 fun c => hj ((ht j).2 c)⟩

/-- The height of `4` along `6` is at least `s1`, and the angle between the projections is not obtuse. -/
theorem heights (W : Solid x U V a b m i d f J c k s1) (hL : ¬ IsLocallyRupert (univ.image x)) :
    s1 * ⟪x 6 - x 3, x 6 - x 3⟫ ≤ ⟪x 4 - x 3, x 6 - x 3⟫ ∧
      ⟪x 4 - x 3, x 5 - x 3⟫ * ⟪x 6 - x 3, x 6 - x 3⟫ ≤ ⟪x 4 - x 3, x 6 - x 3⟫ * ⟪x 5 - x 3, x 6 - x 3⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.toRing.pos
  obtain ⟨R, H, s0, G, N, R1, hR, G0, N1, ss, sm, Vl⟩ := values W
  have c0 := W.c0
  have d0 := W.d0
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin 7 → Fin 7, σ = ![2, 3, 4, 0, 1, 6, 5] := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin 7 → ℝ³, y = fun i => x (σ i) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Fin 5 → ℝ³, A = ![V 2, V 3, V 4, V 0, V 1] := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin 5 → ℝ³, B = ![U 2, U 3, U 4, U 0, U 1] := ⟨_, rfl⟩
  have n : ∀ {t t' : Finset (Fin 7)} {n : ℝ³}, IsOuterNormal x t' n → (∀ j, j ∈ t ↔ σ j ∈ t') → IsOuterNormal y t n :=
    fun h ht => hy ▸ outer_comp σ h ht
  have a0' : IsOuterNormal y {0, 1, 5} (A 0) := by rw [hA]; exact n W.b2 (by rw [hσ]; decide)
  have a1' : IsOuterNormal y {1, 2, 5} (A 1) := by rw [hA]; exact n W.b3 (by rw [hσ]; decide)
  have a2' : IsOuterNormal y {2, 3, 5} (A 2) := by rw [hA]; exact n W.b4 (by rw [hσ]; decide)
  have a3' : IsOuterNormal y {3, 4, 5} (A 3) := by rw [hA]; exact n W.b0 (by rw [hσ]; decide)
  have a4' : IsOuterNormal y {0, 4, 5} (A 4) := by rw [hA]; exact n W.b1 (by rw [hσ]; decide)
  have b0' : IsOuterNormal y {0, 1, 6} (B 0) := by rw [hB]; exact n W.a2 (by rw [hσ]; decide)
  have b1' : IsOuterNormal y {1, 2, 6} (B 1) := by rw [hB]; exact n W.a3 (by rw [hσ]; decide)
  have b2' : IsOuterNormal y {2, 3, 6} (B 2) := by rw [hB]; exact n W.a4 (by rw [hσ]; decide)
  have b3' : IsOuterNormal y {3, 4, 6} (B 3) := by rw [hB]; exact n W.a0 (by rw [hσ]; decide)
  have b4' : IsOuterNormal y {0, 4, 6} (B 4) := by rw [hB]; exact n W.a1 (by rw [hσ]; decide)
  have y0 : y 0 = x 2 := by rw [hy, hσ]; rfl
  have y1 : y 1 = x 3 := by rw [hy, hσ]; rfl
  have y2 : y 2 = x 4 := by rw [hy, hσ]; rfl
  have y3 : y 3 = x 0 := by rw [hy, hσ]; rfl
  have y4 : y 4 = x 1 := by rw [hy, hσ]; rfl
  have y5 : y 5 = x 6 := by rw [hy, hσ]; rfl
  have y6 : y 6 = x 5 := by rw [hy, hσ]; rfl
  have ew : ∀ s : ℝ, s • (y 5 - y 1) - (y 2 - y 1) = view x 0 (-1) s := fun s => by
    rw [y5, y1, y2, SweepThroughAFace.view]; module
  have hy' : univ.image y = univ.image x := by
    rw [hy]
    change univ.image (x ∘ σ) = univ.image x
    rw [← Finset.image_image, Finset.image_univ_of_surjective]
    rw [hσ]; unfold Function.Surjective; decide
  have det : det3 (x 4 - x 3) (x 6 - x 3) (x 5 - x 3) = det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
    simp only [det3]; ring
  have Δ2 := mul_self_pos.2 (det ▸ Δ)
  have h3 : 0 < det3 (y 2 - y 1) (y 5 - y 1) (y 6 - y 1) * det3 (y 3 - y 1) (y 5 - y 1) (y 6 - y 1) := by
    have e : det3 (x 0 - x 3) (x 6 - x 3) (x 5 - x 3) = c * det3 (x 4 - x 3) (x 6 - x 3) (x 5 - x 3) := by
      rw [W.hA]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [y1, y2, y3, y5, y6, e]
    exact (mul_pos c0 Δ2).trans_eq (by ring)
  have h4 : det3 (y 2 - y 1) (y 5 - y 1) (y 6 - y 1) * det3 (y 4 - y 1) (y 5 - y 1) (y 6 - y 1) < 0 := by
    have e : det3 (x 1 - x 3) (x 6 - x 3) (x 5 - x 3) = -d * det3 (x 4 - x 3) (x 6 - x 3) (x 5 - x 3) := by
      rw [W.hB]; simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [y1, y2, y4, y5, y6, e]
    have := mul_pos d0 Δ2
    linarith
  have s1m : s1 < m / b := by
    rw [lt_div_iff₀ b0]
    linarith [mul_lt_mul_of_pos_left ss b0]
  have s0m : s0 < m / b := by rw [lt_div_iff₀ b0]; linarith
  have hv3 : ⟪B 3, view x 0 (-1) s1⟫ = 0 := by
    rw [hB]; change ⟪U 0, view x 0 (-1) s1⟫ = 0
    obtain ⟨t, _, h⟩ := Vl.u0
    rw [h]; ring
  have hu3 : ⟪A 3, view x 0 (-1) s1⟫ < 0 := by
    rw [hA]; exact view_neg Vl.v0 (by linarith)
  have hu4 : 0 < ⟪A 4, view x 0 (-1) s1⟫ := by
    rw [hA]; refine view_pos Vl.v1 ?_
    have := div_neg_of_neg_of_pos N1 b0
    linarith [W.s10]
  have hv0 : 0 < ⟪B 0, view x 0 (-1) s1⟫ := by
    rw [hB]; exact view_pos Vl.u2 (by linarith)
  have v3n : ⟪B 3, y 1 - y 5⟫ < 0 := by
    have e : y 1 - y 5 = view x 0 0 (-1) := by rw [y1, y5, SweepThroughAFace.view]; module
    rw [e, hB]; exact view_neg Vl.u0 (by linarith)
  have rows := MinimalityExtra.heightsInTheViewsInAFacePlane y A B s1 a0' a1' a2' a3' a4' b0' b1' b2' b3' b4' h3 h4 W.s10
    (by beta_reduce; rw [ew]; exact hv3) (by beta_reduce; rw [ew]; exact hu3) (by beta_reduce; rw [ew]; exact hu4) (by beta_reduce; rw [ew]; exact hv0) v3n (LinearEquiv.refl ℝ ℝ³)
    (by simp only [LinearEquiv.refl_apply]; rw [hy']; exact hL)
  simp only [LinearEquiv.refl_apply, ew] at rows
  have g0 : x 6 - x 3 ≠ 0 := fun h => Δ (by rw [h]; simp [det3])
  have GG : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := real_inner_self_pos.2 g0
  have iv : ∀ s : ℝ, ⟪view x 0 (-1) s, y 5 - y 1⟫ = s * ⟪x 6 - x 3, x 6 - x 3⟫ - ⟪x 4 - x 3, x 6 - x 3⟫ := fun s => by
    rw [y5, y1, real_inner_comm, inner_view, real_inner_comm (x 6 - x 3) (x 4 - x 3)]; ring
  have low : s1 * ⟪x 6 - x 3, x 6 - x 3⟫ ≤ ⟪x 4 - x 3, x 6 - x 3⟫ := by
    have := rows.1
    rw [iv] at this; linarith
  have high : ⟪x 4 - x 3, x 6 - x 3⟫ ≤ s0 * ⟪x 6 - x 3, x 6 - x 3⟫ := by
    have h := rows.2.1 s0 (by
      rw [hA]; change 0 ≤ ⟪V 0, view x 0 (-1) s0⟫
      obtain ⟨t, _, h⟩ := Vl.v0
      rw [h]; exact le_of_eq (by ring)) (by rw [hB]; exact view_pos Vl.u2 (by linarith))
    rw [iv] at h; linarith
  refine ⟨low, ?_⟩
  -- the view perpendicular to `6 - 3` in the plane of the face
  obtain ⟨S, hS⟩ : ∃ S, S = ⟪x 4 - x 3, x 6 - x 3⟫ / ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, rfl⟩
  have eS : S * ⟪x 6 - x 3, x 6 - x 3⟫ = ⟪x 4 - x 3, x 6 - x 3⟫ := by rw [hS, div_mul_cancel₀ _ GG.ne']
  have Sm : S < m / b := (le_of_mul_le_mul_right (eS ▸ high) GG).trans_lt s0m
  obtain ⟨α, Wa⟩ := HeightsInAFacePlane.early_of a0' a1' a2' a3' a4' b0' b1' b2' b3' b4' h3 h4 W.s10
    (by rw [← HeightsInAFacePlane.view_eq, ew]; exact hv3) (by rw [← HeightsInAFacePlane.view_eq, ew]; exact hu3)
    (by rw [← HeightsInAFacePlane.view_eq, ew]; exact hu4) (by rw [← HeightsInAFacePlane.view_eq, ew]; exact hv0) v3n
  obtain ⟨s, Hb⟩ := AnglesOfABipyramid.bip_of a0' a1' a2' a3' a4' b0' b1' b2' b3' b4'
  have eT : TwoWalls.view y (1 - S) = view x 0 (-1) S := by rw [← HeightsInAFacePlane.view_eq, ew]
  have ht : ⟪TwoWalls.view y (1 - S), y 1 - y 5⟫ = 0 := by
    rw [eT, ← neg_sub (y 5), inner_neg_right, iv, eS, sub_self, neg_zero]
  have foot := ((Wa.foot Hb (hy' ▸ hL) ht).2 (by rw [eT, hB]; exact view_pos Vl.u2 (by linarith))).2
  have e65 : y 6 - y 5 = (x 5 - x 3) - (x 6 - x 3) := by rw [y6, y5, sub_sub_sub_cancel_right]
  have fc : ∀ n : ℝ³, ⟪view x 0 (-1) S, n⟫ = ⟪n, view x 0 (-1) S⟫ := fun n => real_inner_comm _ _
  rw [eT, e65, inner_sub_right, fc, fc, inner_view, inner_view] at foot
  have c1 := real_inner_comm (x 4 - x 3) (x 5 - x 3)
  have c2 := real_inner_comm (x 6 - x 3) (x 4 - x 3)
  have c3 := real_inner_comm (x 6 - x 3) (x 5 - x 3)
  have h : ⟪x 4 - x 3, x 5 - x 3⟫ ≤ S * ⟪x 5 - x 3, x 6 - x 3⟫ := by
    linarith
  have := mul_le_mul_of_nonneg_right h GG.le
  rw [← eS]
  linarith

/-- The row of the quadrilateral `1 5 4 6`, from the views next to `e`. -/
theorem quadRow (W : Solid x U V a b m i d f J c k s1) (hL : ¬ IsLocallyRupert (univ.image x)) :
    ⟪x 4 - x 3, x 4 - x 3⟫ ≤ ⟪x 4 - x 3, x 5 - x 3⟫ := by
  have Wr := W.toRing
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := Wr.pos
  obtain ⟨R, H, s0, G, N, R1, hR, G0, N1, ss, sm, Vl⟩ := values W
  have d0 := W.d0
  have i1 : i < 1 := W.iJ.trans W.J1
  have j0 : 0 < 1 - i := sub_pos.2 i1
  have s00 : 0 < s0 := W.s10.trans ss
  have f1 : 1 - i < f := by
    have h := mul_le_mul_of_nonneg_left R1.le j0.le
    linarith [mul_pos d0 W.s10]
  have a1' : 1 < a := by
    have h : 0 < d * (a - 1) := (mul_pos b0 j0).trans_le W.K
    exact sub_pos.1 (pos_of_mul_pos_right h d0.le)
  have T0 : 0 < 1 + d - i - f := by linarith [W.fd]
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ⟪view x ε b ε, x 5 - x 4⟫ := by
    have A1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(ε + (m * G + 1 - a) / b * b + G * ε) := by
      refine small (by fun_prop) ?_
      rw [div_mul_cancel₀ _ b0.ne']
      linarith [mul_nonpos_of_nonneg_of_nonpos m0.le G0]
    have A4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε + b + (1 - J - c) / k * ε := small (by fun_prop) (by simpa using b0)
    have A9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 - c - k) / J * ε + b + ε := small (by fun_prop) (by simpa using b0)
    have A5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < H * ε + s0 * b + ε := small (by fun_prop) (by simpa using mul_pos s00 b0)
    have A6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(N * ε + (N + m - a) / b * b + ε) := by
      refine small (by fun_prop) ?_
      rw [div_mul_cancel₀ _ b0.ne']; linarith
    filter_upwards [A1, A4, A9, A5, A6, self_mem_nhdsWithin] with ε a1 a4 a9 a5 a6 (ε0 : 0 < ε)
    obtain ⟨w, hw⟩ : ∃ w, w = view x ε b ε := ⟨_, rfl⟩
    have p0 : 0 < ⟪U 0, w⟫ := hw ▸ view_pos Vl.u0 (by
      have := mul_pos (one_pos.trans R1) ε0
      linarith [mul_pos W.s10 b0])
    have p1 : ⟪U 1, w⟫ < 0 := hw ▸ view_neg Vl.u1 (by linarith)
    have p3 : ⟪U 3, w⟫ < 0 := hw ▸ view_neg Vl.u3 (by linarith)
    have p4 : 0 < ⟪U 4, w⟫ := hw ▸ view_pos Vl.u4 a4
    have p5 : 0 < ⟪V 0, w⟫ := hw ▸ view_pos Vl.v0 a5
    have p6 : ⟪V 1, w⟫ < 0 := hw ▸ view_neg Vl.v1 (by linarith)
    have p8 : ⟪V 3, w⟫ < 0 := hw ▸ view_neg Vl.v3 (by linarith)
    have p9 : 0 < ⟪V 4, w⟫ := hw ▸ view_pos Vl.v4 a9
    have ho : HasOutline x w ![1, 5, 4, 6] := by
      refine outline_of Wr (ne_zero_of_pos p0) _ ![0, 4, 9, 5] ![1, 3, 8, 6] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
      · fin_cases j
        exacts [p0, p4, p9, p5]
      · fin_cases j
        exacts [p1, p3, p8, p6]
    -- the crossing of `56` over `14`
    have D0 : 0 < b * (i + f) + 2 * ε * (1 + d) :=
      add_pos (mul_pos b0 (by linarith)) (mul_pos (mul_pos two_pos ε0) (by linarith))
    obtain ⟨t, ht⟩ : ∃ t, t = (1 + d - i - f) / (b * (i + f) + 2 * ε * (1 + d)) := ⟨_, rfl⟩
    have t0 : 0 < t := ht ▸ div_pos T0 D0
    have et : t * (b * (i + f) + 2 * ε * (1 + d)) = 1 + d - i - f := by rw [ht, div_mul_cancel₀ _ D0.ne']
    obtain ⟨u, hu⟩ : ∃ u, u = (1 + t * b) / (1 + d) := ⟨_, rfl⟩
    have d1 : 0 < 1 + d := by linarith
    have eu : u * (1 + d) = 1 + t * b := by rw [hu, div_mul_cancel₀ _ d1.ne']
    have u0 : 0 ≤ u := hu ▸ div_nonneg (by linarith [mul_pos t0 b0]) d1.le
    have tb : t * b ≤ d := by
      refine le_of_mul_le_mul_right ?_ D0
      have e : t * b * (b * (i + f) + 2 * ε * (1 + d)) = (1 + d - i - f) * b := by linear_combination b * et
      have h1 := mul_nonneg (mul_nonneg b0.le d1.le) (show 0 ≤ i + f - 1 by linarith)
      have h2 := mul_nonneg d0.le (mul_nonneg ε0.le d1.le)
      rw [e]; linarith
    have u1 : u ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ d1
      rw [eu]; linarith
    have eg : 1 - (u * i + t * ε) - u * f = t * ε := by
      have h : (1 + d) * (1 - u * (i + f) - 2 * t * ε) = 0 := by linear_combination -(i + f) * eu - et
      have h' := (mul_eq_zero.1 h).resolve_left d1.ne'
      linear_combination h'
    have l0 : 0 ≤ u * i + t * ε := add_nonneg (mul_nonneg u0 i0.le) (mul_nonneg t0.le ε0.le)
    have l1 : u * i + t * ε ≤ 1 := by
      have := mul_nonneg u0 (show 0 ≤ f by linarith)
      linarith [mul_pos t0 ε0]
    have cross : (u * i + t * ε) • x (![1, 5, 4, 6] 1) + (1 - (u * i + t * ε)) • x (![1, 5, 4, 6] 3) -
        (u • x (![1, 5, 4, 6] 0) + (1 - u) • x (![1, 5, 4, 6] 2)) = t • w := by
      change (u * i + t * ε) • x 5 + (1 - (u * i + t * ε)) • x 6 - (u • x 1 + (1 - u) • x 4) = t • w
      have e1 : x 1 = x 3 + (x 1 - x 3) := by abel
      have e4 : x 4 = x 3 + (x 4 - x 3) := by abel
      have e5 : x 5 = x 3 + (x 5 - x 3) := by abel
      have e6 : x 6 = x 3 + (x 6 - x 3) := by abel
      rw [e1, e4, e5, e6, W.hB, hw, SweepThroughAFace.view]
      generalize x 5 - x 3 = p
      generalize x 4 - x 3 = e
      generalize x 6 - x 3 = g
      match_scalars
      · ring
      · ring
      · linear_combination eg
      · linear_combination eu
    have h := quad_front (injective Wr) (by decide) ho hL l0 l1 u0 u1 t0 cross
    change max ⟪x 1, w⟫ ⟪x 4, w⟫ ≤ min ⟪x 5, w⟫ ⟪x 6, w⟫ at h
    rw [← hw]
    exact SweepThroughAFace.rise (le_min_iff.1 (max_le_iff.1 h).2).1
  have cont : Continuous fun ε => view x ε b ε := continuous_view (by fun_prop) (by fun_prop) (by fun_prop)
  have h := limit cont ev
  rw [real_inner_comm, inner_view] at h
  have e : x 5 - x 4 = (x 5 - x 3) - (x 4 - x 3) := by rw [sub_sub_sub_cancel_right]
  simp only [zero_mul, zero_add, add_zero] at h
  rw [e, inner_sub_left, real_inner_comm (x 4 - x 3) (x 5 - x 3)] at h
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h b0)

/-- The row of the pentagon `1 2 5 4 6`, from the views next to `g`. -/
theorem pentRow (W : Solid x U V a b m i d f J c k s1) (hL : ¬ IsLocallyRupert (univ.image x)) :
    ⟪x 5 - x 3, x 6 - x 3⟫ ≤ ⟪x 4 - x 3, x 6 - x 3⟫ := by
  have Wr := W.toRing
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := Wr.pos
  obtain ⟨R, H, s0, G, N, R1, hR, G0, N1, ss, sm, Vl⟩ := values W
  have d0 := W.d0
  have i1 : i < 1 := W.iJ.trans W.J1
  have j0 : 0 < 1 - i := sub_pos.2 i1
  have b1 := W.bgt
  have bb : b ≠ 0 := b0.ne'
  have a1' : 1 < a := by
    have h : 0 < d * (a - 1) := (mul_pos b0 j0).trans_le W.K
    exact sub_pos.1 (pos_of_mul_pos_right h d0.le)
  have f0 : 0 < f := pos_of_mul_pos_right (show 0 < b * f by linarith [mul_pos d0 m0]) b0.le
  obtain ⟨h, hh⟩ : ∃ h, h = (1 + b) / 2 := ⟨_, rfl⟩
  have h1 : 1 < h := by rw [hh]; linarith
  have hb : h < b := by rw [hh]; linarith
  have F0 : 0 ≤ (1 - J - c) / k := div_nonneg (by linarith [W.Jc]) k0.le
  -- the signs next to `g`
  have signs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w, w = view x (-(ε * h)) (ε * b) 1 →
      0 < ⟪U 0, w⟫ ∧ ⟪U 1, w⟫ < 0 ∧ ⟪U 2, w⟫ < 0 ∧ ⟪U 3, w⟫ < 0 ∧ 0 < ⟪U 4, w⟫ ∧ 0 < ⟪V 1, w⟫ ∧ 0 < ⟪V 2, w⟫ ∧ 0 < ⟪V 3, w⟫ := by
    have A0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < R * -(ε * h) + s1 * (ε * b) + 1 := small (by fun_prop) (by simp)
    have A6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < N * -(ε * h) + (N + m - a) / b * (ε * b) + 1 := small (by fun_prop) (by simp)
    filter_upwards [A0, A6, self_mem_nhdsWithin] with ε a0' a6 (ε0 : 0 < ε) w hw
    have eh := mul_pos ε0 (sub_pos.2 h1)
    have eh0 := mul_pos ε0 (one_pos.trans h1)
    refine ⟨hw ▸ view_pos Vl.u0 a0', hw ▸ view_neg Vl.u1 ?_, hw ▸ view_neg Vl.u2 ?_, hw ▸ view_neg Vl.u3 (by linarith),
      hw ▸ view_pos Vl.u4 ?_, hw ▸ view_pos Vl.v1 a6, hw ▸ view_pos Vl.v2 ?_, hw ▸ view_pos Vl.v3 (by linarith)⟩
    · have e : (m * G + 1 - a) / b * (ε * b) = ε * (m * G + 1 - a) := by field_simp
      have h2 := mul_neg_of_pos_of_neg ε0 (show -h + m * G + 1 - a < 0 by linarith [mul_nonpos_of_nonneg_of_nonpos m0.le G0])
      rw [e]; linarith
    · have e : -(m / b) * (ε * b) = -(ε * m) := by field_simp
      have := mul_pos ε0 m0
      rw [e]; linarith
    · have := mul_pos ε0 (sub_pos.2 hb)
      linarith
    · have e : ε * b / b = ε := by field_simp
      rw [e]; linarith
  have cont : Continuous fun ε => view x (-(ε * h)) (ε * b) 1 := continuous_view (by fun_prop) (by fun_prop) (by fun_prop)
  have e0 : view x (-(0 * h)) (0 * b) 1 = x 6 - x 3 := by simp [SweepThroughAFace.view]
  have tend : Tendsto (fun ε => view x (-(ε * h)) (ε * b) 1) (𝓝[>] (0 : ℝ)) (𝓝 (x 6 - x 3)) :=
    e0 ▸ (cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have e1 : x 1 = x 3 + (x 1 - x 3) := by abel
  have e4 : x 4 = x 3 + (x 4 - x 3) := by abel
  have e5 : x 5 = x 3 + (x 5 - x 3) := by abel
  have eC : x 2 = x 3 + a⁻¹ • ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) := by
    have e : x 2 - x 3 = a⁻¹ • ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) := by
      rw [eq_inv_smul_iff₀ a0.ne']
      conv_rhs => rw [W.hm]
      module
    rw [← e]; abel
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (a - 1) * f - (1 - i) * m + (b * f - d * m) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by
    have h1 := mul_pos (sub_pos.2 a1') f0
    have h2 : (1 - i) * m < (a - 1) * f := by
      -- from `b (1 - i) ≤ d (a - 1)` and `d m < b f`
      refine lt_of_mul_lt_mul_left (a := b) ?_ b0.le
      have h3 := mul_le_mul_of_nonneg_right W.K m0.le
      have h4 := mul_lt_mul_of_pos_left (sub_pos.1 L0) (sub_pos.2 a1')
      linarith
    linarith
  have crux : ⟪x 6 - x 3, x 4 - x 5⟫ ≥ 0 := by
    have af : 0 < a * f := mul_pos a0 f0
    rcases le_or_gt (i * m) f with fm | fm
    · -- the outline `1 5 4 3 2`
      have rel : ((b * f - d * m) / δ) • x (![1, 5, 4, 3, 2] 2) + (a * f / δ) • x (![1, 5, 4, 3, 2] 4) =
          (m / δ) • x (![1, 5, 4, 3, 2] 0) + ((f - i * m) / δ) • x (![1, 5, 4, 3, 2] 1) + x (![1, 5, 4, 3, 2] 3) := by
        change ((b * f - d * m) / δ) • x 4 + (a * f / δ) • x 2 = (m / δ) • x 1 + ((f - i * m) / δ) • x 5 + x 3
        rw [eC, e1, e4, e5, W.hB]
        generalize x 5 - x 3 = p
        generalize x 4 - x 3 = e
        generalize x 6 - x 3 = g
        match_scalars
        all_goals (field_simp; try rw [hδ])
        all_goals ring
      have P := pentagonalOutlineInequalities 7 x ![1, 5, 4, 3, 2] (m / δ) ((f - i * m) / δ) ((b * f - d * m) / δ) (a * f / δ)
        (by decide) (div_nonneg m0.le δ0.le) (div_nonneg (sub_nonneg.2 fm) δ0.le) (by field_simp; rw [hδ]; ring) rel hL
      have kk : a * f / δ - m / δ ≤ 1 := by
        rw [← sub_div, div_le_one δ0, hδ]
        have h1 := mul_le_mul_of_nonneg_right fm (sub_pos.2 b1).le
        have h2 := mul_le_mul_of_nonneg_left (show d - i ≤ i * (b - 1) by linarith) m0.le
        linarith
      have h := (P _ (.inr (.inl ⟨kk, rfl⟩))).2 (x 6 - x 3) (mem_closure_of_tendsto tend ?_)
      · exact h
      obtain ⟨M, hM⟩ : ∃ M, M = i + d * (a - 1) / b := ⟨_, rfl⟩
      have eM : M * b = i * b + d * (a - 1) := by rw [hM]; field_simp
      have M1 : 1 ≤ M := by
        refine le_of_mul_le_mul_right ?_ b0
        rw [eM]; linarith [W.K]
      obtain ⟨l, hl⟩ : ∃ l, l = f - d * m / b := ⟨_, rfl⟩
      have el : l * b = f * b - d * m := by rw [hl]; field_simp
      have l0 : 0 < l := pos_of_mul_pos_left (show 0 < l * b by rw [el]; linarith) b0.le
      have B : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 - a * (((1 + m * ε) / (M * (1 + m * ε) + l * ε * (h + a - 1))) * d / b +
          (l / (M * (1 + m * ε) + l * ε * (h + a - 1))) * ε) := by
        have M0 : M ≠ 0 := (one_pos.trans_le M1).ne'
        have c1 : ContinuousAt (fun ε : ℝ => 1 - a * (((1 + m * ε) / (M * (1 + m * ε) + l * ε * (h + a - 1))) * d / b +
            (l / (M * (1 + m * ε) + l * ε * (h + a - 1))) * ε)) 0 := by
          have D : M * (1 + m * 0) + l * 0 * (h + a - 1) ≠ 0 := by simpa using M0
          fun_prop (disch := assumption)
        refine nhdsWithin_le_nhds (c1.eventually (eventually_gt_nhds ?_))
        have e : 1 - a * ((1 + m * 0) / (M * (1 + m * 0) + l * 0 * (h + a - 1)) * d / b + l / (M * (1 + m * 0) + l * 0 * (h + a - 1)) * 0)
            = (M * b - a * d) / (M * b) := by
          simp only [mul_zero, add_zero, zero_mul, mul_one]
          field_simp
        beta_reduce
        rw [e, eM]
        refine div_pos (by linarith) ?_
        have := mul_pos i0 b0
        linarith [mul_pos d0 (sub_pos.2 a1')]
      filter_upwards [signs, B, self_mem_nhdsWithin] with ε S Bε (ε0 : 0 < ε)
      obtain ⟨w, hw⟩ : ∃ w, w = view x (-(ε * h)) (ε * b) 1 := ⟨_, rfl⟩
      obtain ⟨p0, p1, p2, p3, p4, p6, p7, p8⟩ := S w hw
      rw [← hw]
      have ho : HasOutline x w ![1, 5, 4, 3, 2] := by
        refine outline_of Wr (ne_zero_of_pos p0) _ ![0, 4, 8, 7, 6] ![1, 3, 3, 2, 1] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
        · fin_cases j
          exacts [p0, p4, p8, p7, p6]
        · fin_cases j
          exacts [p1, p3, p3, p2, p1]
      obtain ⟨D, hD⟩ : ∃ D, D = M * (1 + m * ε) + l * ε * (h + a - 1) := ⟨_, rfl⟩
      rw [← hD] at Bε
      have me : 0 < 1 + m * ε := by linarith [mul_pos m0 ε0]
      have extra : 0 ≤ l * ε * (h + a - 1) := mul_nonneg (mul_pos l0 ε0).le (by linarith)
      have Dge : 1 + m * ε ≤ D := by
        have := mul_le_mul_of_nonneg_right M1 me.le
        rw [hD]; linarith
      have D0 : 0 < D := me.trans_le Dge
      obtain ⟨t, ht⟩ : ∃ t, t = l / D := ⟨_, rfl⟩
      obtain ⟨la, hla⟩ : ∃ la, la = (1 + m * ε) / D := ⟨_, rfl⟩
      rw [← hla, ← ht] at Bε
      have t0 : 0 < t := ht ▸ div_pos l0 D0
      have la0 : 0 ≤ la := hla ▸ div_nonneg me.le D0.le
      have la1 : la ≤ 1 := by rw [hla, div_le_one D0]; exact Dge
      obtain ⟨ν, hν⟩ : ∃ ν, ν = a * (la * d / b + t * ε) := ⟨_, rfl⟩
      have ν0 : 0 ≤ ν := hν ▸ mul_nonneg a0.le (add_nonneg (div_nonneg (mul_nonneg la0 d0.le) b0.le) (mul_nonneg t0.le ε0.le))
      have ν1 : ν ≤ 1 := by rw [hν]; linarith
      have E1 : la * i - (1 - ν) - ν * a⁻¹ = -(t * (ε * h)) := by
        have key : la * M = 1 - t * ε * (h + a - 1) := by
          rw [hla, ht]; field_simp; rw [hD]; ring
        have e : la * i - (1 - ν) - ν * a⁻¹ = la * M - 1 + t * ε * (a - 1) := by
          rw [hν, hM]; field_simp; ring
        rw [e, key]; ring
      have E2 : -(la * d) + ν * a⁻¹ * b = t * (ε * b) := by
        rw [hν]; field_simp; ring
      have E3 : la * f - ν * a⁻¹ * m = t := by
        have e : ν * a⁻¹ = la * d / b + t * ε := by rw [hν]; field_simp
        have e' : la * f - (la * d / b + t * ε) * m = la * l - t * ε * m := by rw [hl]; ring
        rw [e, e', hla, ht]; field_simp; ring
      refine ⟨ho, la • x 1 + (1 - la) • x 3, ⟨la, 1 - la, la0, sub_nonneg.2 la1, by ring, rfl⟩,
        (1 - ν) • x 5 + ν • x 2, ⟨1 - ν, ν, sub_nonneg.2 ν1, ν0, by ring, rfl⟩, t, t0, ?_⟩
      rw [eC, e1, e5, W.hB, hw, SweepThroughAFace.view]
      generalize x 5 - x 3 = p
      generalize x 4 - x 3 = e
      generalize x 6 - x 3 = g
      match_scalars
      · ring
      · linear_combination E1
      · linear_combination E2
      · linear_combination E3
    · -- the outline `5 4 3 2 1`, seen from the other side
      have rel : (δ / (a * f)) • x (![5, 4, 3, 2, 1] 2) + (m / (a * f)) • x (![5, 4, 3, 2, 1] 4) =
          ((i * m - f) / (a * f)) • x (![5, 4, 3, 2, 1] 0) + ((b * f - d * m) / (a * f)) • x (![5, 4, 3, 2, 1] 1) + x (![5, 4, 3, 2, 1] 3) := by
        change (δ / (a * f)) • x 3 + (m / (a * f)) • x 1 = ((i * m - f) / (a * f)) • x 5 + ((b * f - d * m) / (a * f)) • x 4 + x 2
        rw [eC, e1, e4, e5, W.hB]
        generalize x 5 - x 3 = p
        generalize x 4 - x 3 = e
        generalize x 6 - x 3 = g
        match_scalars
        all_goals (field_simp; try rw [hδ])
        all_goals ring
      have P := pentagonalOutlineInequalities 7 x ![5, 4, 3, 2, 1] ((i * m - f) / (a * f)) ((b * f - d * m) / (a * f)) (δ / (a * f)) (m / (a * f))
        (by decide) (div_nonneg (sub_nonneg.2 fm.le) af.le) (div_nonneg L0.le af.le) (by field_simp; rw [hδ]; ring) rel hL
      have h' := (P _ (.inl rfl)).2 (-(x 6 - x 3)) (mem_closure_of_tendsto tend.neg ?_)
      · change 0 ≤ ⟪-(x 6 - x 3), x 5 - x 4⟫ at h'
        rw [inner_neg_left, ← inner_neg_right, neg_sub] at h'
        exact h'
      have ai : 1 < a * i := by linarith [W.v1]
      obtain ⟨M, hM⟩ : ∃ M, M = b * i + (a - 1) * (1 + d) := ⟨_, rfl⟩
      have M1 : b + a - 1 ≤ M := by rw [hM]; linarith [W.K]
      have M0 : 0 < M := lt_of_lt_of_le (by linarith) M1
      obtain ⟨L, hL'⟩ : ∃ L, L = b * f - d * m := ⟨_, rfl⟩
      have L0' : 0 < L := hL' ▸ L0
      obtain ⟨τf, hτf⟩ : ∃ τf : ℝ → ℝ, τf = fun ε => ((b + a - 1) * (1 + m * ε) - ε * (h + a - 1) * m) /
          (M * (1 + m * ε) + ε * (h + a - 1) * (L - m)) := ⟨_, rfl⟩
      have D00 : M * (1 + m * 0) + 0 * (h + a - 1) * (L - m) ≠ 0 := by simpa using M0.ne'
      have τc : ContinuousAt τf 0 := by
        rw [hτf]; fun_prop (disch := assumption)
      have τ00 : τf 0 = (b + a - 1) / M := by simp [hτf]
      have τp : 0 < τf 0 := τ00 ▸ div_pos (by linarith) M0
      have B1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < τf ε := nhdsWithin_le_nhds (τc.eventually (eventually_gt_nhds τp))
      have B2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < M * (1 + m * ε) + ε * (h + a - 1) * (L - m) :=
        small (by fun_prop) (by simpa using M0)
      -- `ν` is strictly between `0` and `1` at `ε = 0`
      have n0 : 0 < τf 0 * (1 + d) - 1 := by
        rw [τ00, sub_pos, div_mul_eq_mul_div, one_lt_div M0, hM]
        have := mul_pos b0 (show 0 < 1 + d - i by linarith)
        linarith
      have n1 : a * (τf 0 * (1 + d) - 1) < b := by
        have e : τf 0 * (1 + d) - 1 = b * (1 + d - i) / M := by
          rw [τ00]; field_simp; rw [hM]; ring
        rw [e, ← mul_div_assoc, div_lt_iff₀ M0]
        refine lt_of_le_of_lt (le_of_eq (by ring : a * (b * (1 + d - i)) = b * (a * (1 + d - i)))) (mul_lt_mul_of_pos_left ?_ b0)
        have h2 := mul_lt_mul_of_pos_left ai b0
        have h3 : 1 + d < i * (a + b) := by
          have := mul_comm i b
          linarith
        rw [hM]; linarith
      have B3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < τf ε * (1 + d) - 1 := by
        have c1 : ContinuousAt (fun ε => τf ε * (1 + d) - 1) 0 := by fun_prop
        exact nhdsWithin_le_nhds (c1.eventually (eventually_gt_nhds n0))
      have B4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), a * (τf ε * (1 + d) - 1 + (τf ε * (L - m) + m) / (b * (1 + m * ε)) * ε * b) < b := by
        have d1 : b * (1 + m * 0) ≠ 0 := by simpa using bb
        have c1 : ContinuousAt (fun ε => a * (τf ε * (1 + d) - 1 + (τf ε * (L - m) + m) / (b * (1 + m * ε)) * ε * b)) 0 := by
          fun_prop (disch := assumption)
        refine nhdsWithin_le_nhds (c1.eventually (eventually_lt_nhds ?_))
        simpa using n1
      filter_upwards [signs, B1, B2, B3, B4, self_mem_nhdsWithin] with ε S b1' b2 b3 b4 (ε0 : 0 < ε)
      obtain ⟨w, hw⟩ : ∃ w, w = view x (-(ε * h)) (ε * b) 1 := ⟨_, rfl⟩
      obtain ⟨p0, p1, p2, p3, p4, p6, p7, p8⟩ := S w hw
      rw [← hw]
      have neg : ∀ n : ℝ³, ⟪n, w⟫ < 0 → 0 < ⟪n, -w⟫ := fun n h => by rw [inner_neg_right]; linarith
      have pos : ∀ n : ℝ³, 0 < ⟪n, w⟫ → ⟪n, -w⟫ < 0 := fun n h => by rw [inner_neg_right]; linarith
      have ho : HasOutline x (-w) ![5, 4, 3, 2, 1] := by
        refine outline_of Wr (neg_ne_zero.2 (ne_zero_of_pos p0)) _ ![3, 3, 2, 1, 1] ![4, 8, 7, 6, 0] (fun j => ?_) (fun j => ?_)
          (by unfold ringFaces; decide)
        · fin_cases j
          exacts [neg _ p3, neg _ p3, neg _ p2, neg _ p1, neg _ p1]
        · fin_cases j
          exacts [pos _ p4, pos _ p8, pos _ p7, pos _ p6, pos _ p0]
      have me : 0 < 1 + m * ε := by linarith [mul_pos m0 ε0]
      obtain ⟨τ, hτ⟩ : ∃ τ, τ = τf ε := ⟨_, rfl⟩
      rw [← hτ] at b1' b3 b4
      have eτ : τ * (M * (1 + m * ε) + ε * (h + a - 1) * (L - m)) = (b + a - 1) * (1 + m * ε) - ε * (h + a - 1) * m := by
        rw [hτ, hτf]; exact div_mul_cancel₀ _ b2.ne'
      have τ1 : τ ≤ 1 := by
        refine le_of_mul_le_mul_right ?_ b2
        have h2 := mul_nonneg (sub_nonneg.2 M1) me.le
        have h3 := mul_nonneg (mul_nonneg ε0.le (show 0 ≤ h + a - 1 by linarith)) L0'.le
        rw [eτ]; linarith
      obtain ⟨t, ht⟩ : ∃ t, t = (τ * (L - m) + m) / (b * (1 + m * ε)) := ⟨_, rfl⟩
      rw [← ht] at b4
      have t0 : 0 < t := by
        rw [ht]
        refine div_pos ?_ (mul_pos b0 me)
        have h2 := mul_pos b1' L0'
        have h3 := mul_nonneg (sub_nonneg.2 τ1) m0.le
        linarith
      have et : t * (b * (1 + m * ε)) = τ * (L - m) + m := by rw [ht, div_mul_cancel₀ _ (mul_pos b0 me).ne']
      obtain ⟨ν, hν⟩ : ∃ ν, ν = a * (τ * (1 + d) - 1 + t * ε * b) / b := ⟨_, rfl⟩
      have ν0 : 0 ≤ ν := by
        rw [hν]
        refine div_nonneg (mul_nonneg a0.le ?_) b0.le
        linarith [mul_pos (mul_pos t0 ε0) b0]
      have ν1 : ν ≤ 1 := by rw [hν, div_le_one b0]; exact b4.le
      have E3 : τ * f - ν * a⁻¹ * m = t := by
        have e : ν * a⁻¹ = (τ * (1 + d) - 1 + t * ε * b) / b := by rw [hν]; field_simp
        rw [e]; field_simp
        rw [hL'] at et
        linear_combination -et
      have E2 : (1 - τ) - τ * d + ν * a⁻¹ * b = t * (ε * b) := by
        rw [hν]; field_simp; ring
      have E1 : τ * i - (1 - ν) - ν * a⁻¹ = -(t * (ε * h)) := by
        have key : τ * M = b + a - 1 - ε * b * (h + a - 1) * t := by
          have h2 : (1 + m * ε) * (τ * M - (b + a - 1 - ε * b * (h + a - 1) * t)) = 0 := by
            linear_combination eτ + ε * (h + a - 1) * et
          exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left me.ne')
        have e : b * (τ * i - (1 - ν) - ν * a⁻¹) = τ * M - b - a + 1 + (a - 1) * t * ε * b := by
          rw [hν, hM]; field_simp; ring
        refine mul_left_cancel₀ bb ?_
        rw [e, key]; ring
      refine ⟨ho, (1 - ν) • x 5 + ν • x 2, ⟨1 - ν, ν, sub_nonneg.2 ν1, ν0, by ring, rfl⟩,
        (1 - τ) • x 4 + τ • x 1, ⟨1 - τ, τ, sub_nonneg.2 τ1, b1'.le, by ring, rfl⟩, t, t0, ?_⟩
      rw [eC, e1, e4, e5, W.hB, hw, SweepThroughAFace.view]
      generalize x 5 - x 3 = p
      generalize x 4 - x 3 = e
      generalize x 6 - x 3 = g
      match_scalars
      · ring
      · linear_combination -E1
      · linear_combination -E2
      · linear_combination -E3
  have e : x 4 - x 5 = (x 4 - x 3) - (x 5 - x 3) := by rw [sub_sub_sub_cancel_right]
  rw [e, inner_sub_right, real_inner_comm (x 4 - x 3), real_inner_comm (x 5 - x 3)] at crux
  linarith

/-- The theorem for one solid. -/
theorem isLocallyRupert (W : Solid x U V a b m i d f J c k s1) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.toRing.pos
  obtain ⟨low, ang⟩ := heights W hL
  have q := quadRow W hL
  have r := pentRow W hL
  have g0 : x 6 - x 3 ≠ 0 := fun h => Δ (by rw [h]; simp [det3])
  have GG : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := real_inner_self_pos.2 g0
  have eg : 0 < ⟪x 4 - x 3, x 6 - x 3⟫ := (mul_pos W.s10 GG).trans_le low
  -- `e` is not a multiple of `g`
  obtain ⟨S, hS⟩ : ∃ S, S = ⟪x 4 - x 3, x 6 - x 3⟫ / ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, rfl⟩
  have eS : ⟪x 4 - x 3, x 6 - x 3⟫ = S * ⟪x 6 - x 3, x 6 - x 3⟫ := by rw [hS, div_mul_cancel₀ _ GG.ne']
  have perp : (x 4 - x 3) - S • (x 6 - x 3) ≠ 0 := fun h => Δ (by
    rw [sub_eq_zero.1 h]; simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring)
  have pos := real_inner_self_pos.2 perp
  rw [StoppedWall.sq_perp eS] at pos
  have h1 := mul_le_mul_of_nonneg_right q GG.le
  have h2 := mul_le_mul_of_nonneg_left r eg.le
  have h3 := mul_pos pos GG
  have e : (⟪x 4 - x 3, x 4 - x 3⟫ - S * S * ⟪x 6 - x 3, x 6 - x 3⟫) * ⟪x 6 - x 3, x 6 - x 3⟫ =
      ⟪x 4 - x 3, x 4 - x 3⟫ * ⟪x 6 - x 3, x 6 - x 3⟫ - ⟪x 4 - x 3, x 6 - x 3⟫ * ⟪x 4 - x 3, x 6 - x 3⟫ := by
    rw [eS]; ring
  rw [e] at h3
  linarith

end HiddenFace

open HiddenFace in
/-- The theorem for every linear image. -/
theorem hiddenFace_isLocallyRupert (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 : ℝ)
    (a0 : IsOuterNormal x {0, 1, 5} (U 0)) (a1 : IsOuterNormal x {1, 2, 5} (U 1)) (a2 : IsOuterNormal x {2, 3, 5} (U 2))
    (a3 : IsOuterNormal x {3, 4, 5} (U 3)) (a4 : IsOuterNormal x {0, 4, 5} (U 4))
    (b0 : IsOuterNormal x {0, 1, 6} (V 0)) (b1 : IsOuterNormal x {1, 2, 6} (V 1)) (b2 : IsOuterNormal x {2, 3, 6} (V 2))
    (b3 : IsOuterNormal x {3, 4, 6} (V 3)) (b4 : IsOuterNormal x {0, 4, 6} (V 4))
    (hm : x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3))
    (hA : x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3))
    (hB : x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3))
    (c0 : 0 < c) (d0 : 0 < d) (iJ : i < J) (J1 : J < 1) (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (s10 : 0 < s1)
    (K : b * (1 - i) ≤ d * (a - 1)) (fd : f + i < d + 1) (Jc : J + c ≤ 1) (bb : 1 < b) (v1 : 1 + i * m < f + a * i)
    (s0m : b * (i * (1 - k) - J * (1 - f)) < m * (c * i + d * J)) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun j => A (x j)) :=
  have W : Solid x U V a b m i d f J c k s1 := ⟨⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩,
    es, s10, K, fd, Jc, bb, v1, s0m⟩
  HiddenFace.isLocallyRupert (W.map A)

namespace HiddenFace

noncomputable def exX : Fin 7 → ℝ³ :=
  ![!₂[3 / 4, 1 / 4, 127 / 800], !₂[1 / 2, -1, 22 / 25], !₂[1 / 5, -4 / 5, 2 / 5], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]

noncomputable def exU : Fin 5 → ℝ³ := ![!₂[1, 75 / 202, 100 / 101], !₂[1, -63 / 38, -25 / 19], !₂[0, -1 / 2, -1], !₂[0, 0, -1], !₂[1, 1, 0]]

noncomputable def exV : Fin 5 → ℝ³ := ![!₂[697 / 700, 529 / 1400, 1], !₂[-63 / 25, -69 / 50, 1], !₂[-1, -1 / 4, 0], !₂[-1, 0, 0], !₂[473 / 600, 1, 1]]

theorem ex_normal {t : Finset (Fin 7)} {n : ℝ³} {v : ℝ} (h : ∀ j, (j ∈ t → ⟪n, exX j⟫ = v) ∧ (j ∉ t → ⟪n, exX j⟫ < v)) : IsOuterNormal exX t n :=
  fun i hi j => ⟨fun hj => ((h j).1 hj).trans ((h i).1 hi).symm, fun hj => ((h j).2 hj).trans_eq ((h i).1 hi).symm⟩

/-- A solid that satisfies all hypotheses. -/
theorem ex_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun j => A (exX j)) := by
  refine hiddenFace_isLocallyRupert exX exU exV 5 4 2 (1 / 2) 1 (22 / 25) (3 / 4) (1 / 4) (127 / 800) (3 / 8)
    (ex_normal (v := 1) ?a0) (ex_normal (v := 1) ?a1) (ex_normal (v := 0) ?a2) (ex_normal (v := 0) ?a3) (ex_normal (v := 1) ?a4)
    (ex_normal (v := 1) ?b0) (ex_normal (v := 1) ?b1) (ex_normal (v := 0) ?b2) (ex_normal (v := 0) ?b3) (ex_normal (v := 1) ?b4)
    ?hm ?hA ?hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) A
  case hm => ext i; fin_cases i <;> simp [exX] <;> norm_num
  case hA => ext i; fin_cases i <;> simp [exX]
  case hB => ext i; fin_cases i <;> simp [exX]
  all_goals
    intro j
    fin_cases j <;> simp [exX, exU, exV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

end HiddenFace

end MinimalityExtra
