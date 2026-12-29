module

public import MinimalityExtra.StoppedWall
public import MinimalityExtra.QuadOutline

/-!
# A bipyramid over a pentagon with a sweep through a face: the faces

The pentagon is `0 1 2 3 4`, the apices are `5` and `6`. `p`, `e`, `g` are the vectors from `3` to `5`, `4`, `6`.

- `Shape`: the solid and the inequalities between its letters. `Core`: the part of them that gives `Values`.
- `view`: the view with given coefficients at `p`, `e`, `g`.
- `Values`: the values of the ten face normals on a view.
- `Core.values`, `Shape.values`: these values follow from the faces.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra

namespace SweepThroughAFace

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k s1 R : ℝ}

/-- The hypotheses of `Shape` that give `Values`. Here `b`, `J + c` and `k / m` are arbitrary. -/
structure Core (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 R : ℝ) : Prop extends Ring x U V a b m i d f J c k where
  es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k
  K : d * (a - 1) < b * (1 - i)
  hR : (1 - i) * R = f - d * s1
  last : b * (1 - J) * (R - 1) < c * (a - 1 - (m - b * s1))

/-- The faces, the three equations and the inequalities between the letters, without the two that involve the sweep. -/
structure Shape (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 R : ℝ) : Prop extends Ring x U V a b m i d f J c k where
  es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k
  s10 : 0 < s1
  n0 : b * s1 < m
  bge : 1 ≤ b
  Jc : 1 ≤ J + c
  km : J * m < k
  K : d * (a - 1) < b * (1 - i)
  hR : (1 - i) * R = f - d * s1
  last : b * (1 - J) * (R - 1) < c * (a - 1 - (m - b * s1))

/-- The view with the coefficients `vp`, `ve`, `vg` at `p`, `e`, `g`. -/
noncomputable def view (x : Fin 7 → ℝ³) (vp ve vg : ℝ) : ℝ³ := vp • (x 5 - x 3) + ve • (x 4 - x 3) + vg • (x 6 - x 3)

theorem inner_view (n : ℝ³) (vp ve vg : ℝ) : ⟪n, view x vp ve vg⟫ = vp * ⟪n, x 5 - x 3⟫ + ve * ⟪n, x 4 - x 3⟫ + vg * ⟪n, x 6 - x 3⟫ := by
  simp only [view, inner_add_right, real_inner_smul_right]

/-- The values of the ten normals on a view. `H`, `s0` belong to the face `016`, `G` to the face `125`, `N` to the face `126`. -/
structure ValuesAnyG (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 R H s0 G N : ℝ) : Prop where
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
  G1 : G < 1
  N1 : N < 1
  s01 : s0 < 1
  ss : s1 < s0
  HR : J * (R - H) = R - 1 + c * (s0 - s1)

/-- `ValuesAnyG` with the face `125` seen from the outer side at `g`, i.e. `0 < G`. -/
structure Values (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 R H s0 G N : ℝ) : Prop
    extends ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N where
  G0 : 0 < G

theorem Core.values (W : Core x U V a b m i d f J c k s1 R) :
    1 < R ∧ m - b * s1 < a - 1 ∧ ∃ H s0 G N : ℝ, Values x U V a b m i d f J c k s1 R H s0 G N := by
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
  have hR := W.hR
  have es := W.es
  have sh : ∀ (n : ℝ³) (p q : Fin 7), ⟪n, x p - x q⟫ = ⟪n, x p - x 3⟫ - ⟪n, x q - x 3⟫ := fun n p q => by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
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
  have an : m - b * s1 < a - 1 := by
    have h1 : 0 ≤ b * (1 - J) * (R - 1) := mul_nonneg (mul_nonneg b0.le (sub_pos.2 J1).le) (sub_pos.2 R1).le
    have h2 : 0 < c * (a - 1 - (m - b * s1)) := h1.trans_lt W.last
    exact sub_pos.1 (pos_of_mul_pos_right h2 c0.le)
  -- `125`
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (b * (1 - i) - d * (a - 1)) / (b * f - d * m) := ⟨_, rfl⟩
  have eG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := by rw [hG, div_mul_cancel₀ _ L0.ne']
  have G0 : 0 < G := hG ▸ div_pos (sub_pos.2 W.K) L0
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
  have G1 : G < 1 := by
    have h1 : ⟪U 1, x 6 - x 5⟫ < 0 := off W.a1 6 5
    rw [sh, U1.2, ← hp1] at h1
    exact lt_of_mul_lt_mul_right (a := p1) (by linarith) t1.le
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
  have s01 : s0 < 1 := by
    have h1 : ⟪V 0, x 4 - x 6⟫ < 0 := off W.b0 4 6
    rw [sh, hs, ← hq0] at h1
    exact lt_of_mul_lt_mul_right (a := q0) (by linarith) Q0.le
  have HR : J * (R - H) = R - 1 + c * (s0 - s1) := by linear_combination -A2 - eR
  have iR : i * (R - H) = R - 1 - d * (s0 - s1) := by linear_combination -B2 - hR
  have ss : s1 < s0 := by
    have h : (s0 - s1) * (J * d + c * i) = (J - i) * (R - 1) := by linear_combination J * iR - i * HR
    have h1 : 0 < (s0 - s1) * (J * d + c * i) := h ▸ mul_pos (sub_pos.2 iJ) (sub_pos.2 R1)
    exact sub_pos.1 (pos_of_mul_pos_left h1 (add_pos (mul_pos J0 d0) (mul_pos c0 i0)).le)
  -- `126`
  obtain ⟨q1, hq1⟩ : ∃ y, y = ⟪V 1, x 6 - x 3⟫ := ⟨_, rfl⟩
  have Q1 : 0 < q1 := hq1 ▸ off' W.b1 6 3
  obtain ⟨N, hN⟩ : ∃ t, ⟪V 1, x 5 - x 3⟫ = t * q1 := ⟨_, (div_mul_cancel₀ _ Q1.ne').symm⟩
  obtain ⟨t', ht'⟩ : ∃ t, ⟪V 1, x 4 - x 3⟫ = t * q1 := ⟨_, (div_mul_cancel₀ _ Q1.ne').symm⟩
  have lz : ∀ j : Fin 7, j ∈ ({1, 2, 6} : Finset (Fin 7)) → ⟪V 1, x j - x 3⟫ = q1 := fun j hj => by
    have := on W.b1 j 6 hj
    rw [sh, ← hq1] at this; linarith
  have C3 : a = N - b * t' + m := by
    have e := (ev (V 1)).1
    rw [lz 2 (by decide), ← hq1, ht', hN] at e
    have h : a = N - b * t' + m := mul_right_cancel₀ Q1.ne' (b := q1) (by
      have e2 := (ev (V 1)).1
      rw [hN, ht', ← hq1] at e2
      have eC : ⟪V 1, x 2 - x 3⟫ = q1 := lz 2 (by decide)
      rw [eC] at e2
      linear_combination -e2)
    exact h
  have B3 : i * N - d * t' + f = 1 := by
    have e := (ev (V 1)).2.2
    rw [lz 1 (by decide), ← hq1, ht', hN] at e
    exact mul_right_cancel₀ Q1.ne' (by linear_combination -e)
  have et' : t' = (N + m - a) / b := by
    rw [eq_div_iff b0.ne']; linear_combination C3
  have N1 : N < 1 := by
    have e : (1 - N) * (i * b - d) = b * (1 - i) * (R - 1) + d * (a - 1 - (m - b * s1)) := by
      linear_combination -b * B3 - d * C3 - b * hR
    have h : 0 < (1 - N) * (i * b - d) := e ▸ add_pos (mul_pos (mul_pos b0 j0) (sub_pos.2 R1)) (mul_pos d0 (sub_pos.2 an))
    exact sub_pos.1 (pos_of_mul_pos_left h (sub_pos.2 di).le)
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
  obtain ⟨q, hq⟩ : ∃ y, y = ⟪V 4, x 6 - x 3⟫ := ⟨_, rfl⟩
  have t9 : 0 < q := hq ▸ off' W.b4 6 3
  have eE : ⟪V 4, x 4 - x 3⟫ = q := by
    have := on W.b4 4 6
    rw [sh, ← hq] at this; linarith
  have V4p : ⟪V 4, x 5 - x 3⟫ = (1 - c - k) / J * q := by
    have eA : ⟪V 4, x 0 - x 3⟫ = q := by
      have := on W.b4 0 6
      rw [sh, ← hq] at this; linarith
    have e := (ev (V 4)).2.1
    rw [eA, eE, ← hq] at e
    rw [div_mul_eq_mul_div, eq_div_iff J0.ne']
    linear_combination -e
  refine ⟨R1, an, H, s0, G, N, ?_⟩
  exact
    { u0 := ⟨g0, t0, fun _ _ _ => by rw [inner_view, p0, e0, ← hg0]; ring⟩
      u1 := ⟨p1, t1, fun _ _ _ => by rw [inner_view, U1.1, U1.2, ← hp1]; ring⟩
      u2 := ⟨g2, t2, fun _ _ _ => by rw [inner_view, U2p, U2e, show ⟪U 2, x 6 - x 3⟫ = -g2 by rw [hg2, neg_neg]]; ring⟩
      u3 := ⟨g3, t3, fun _ _ _ => by rw [inner_view, U3p, U3e, show ⟪U 3, x 6 - x 3⟫ = -g3 by rw [hg3, neg_neg]]; ring⟩
      u4 := ⟨p4, t4, fun _ _ _ => by rw [inner_view, U4e, U4g, ← hp4]; ring⟩
      v0 := ⟨q0, Q0, fun _ _ _ => by rw [inner_view, hH, hs, ← hq0]; ring⟩
      v1 := ⟨q1, Q1, fun _ _ _ => by rw [inner_view, hN, ht', et', ← hq1]; ring⟩
      v2 := ⟨r, t5, fun _ _ _ => by rw [inner_view, show ⟪V 2, x 5 - x 3⟫ = -r by rw [hr, neg_neg], V2e', V2g]; ring⟩
      v3 := ⟨p8, t8, fun _ _ _ => by rw [inner_view, V3e, V3g, show ⟪V 3, x 5 - x 3⟫ = -p8 by rw [hp8, neg_neg]]; ring⟩
      v4 := ⟨q, t9, fun _ _ _ => by rw [inner_view, V4p, eE, ← hq]; ring⟩
      G0 := G0, G1 := G1, N1 := N1, s01 := s01, ss := ss, HR := HR }

theorem Shape.core (W : Shape x U V a b m i d f J c k s1 R) : Core x U V a b m i d f J c k s1 R :=
  { toRing := W.toRing, es := W.es, K := W.K, hR := W.hR, last := W.last }

theorem Shape.values (W : Shape x U V a b m i d f J c k s1 R) :
    1 < R ∧ m - b * s1 < a - 1 ∧ ∃ H s0 G N : ℝ, Values x U V a b m i d f J c k s1 R H s0 G N :=
  W.core.values

end SweepThroughAFace

end MinimalityExtra
