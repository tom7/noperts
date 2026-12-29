module

public import MinimalityExtra.StoppedWall
public import MinimalityExtra.BipyramidSweepFaces
public import MinimalityExtra.PentagonOutline

/-!
# A bipyramid over a pentagon with one label: two rows

The pentagon is `0 1 2 3 4`, the apices are `5` and `6`. `p`, `e`, `g` are the vectors from `3` to `5`, `4`, `6`.

- `faces`: the values of the face normals on a view, from the faces and a few inequalities.
- `lower_row`: `5` is above `1` in the view `e - t g`, by the quadrilateral `1 5 3 6`.
- `upper_row`: `1` is above `6` in the view `e`, by the pentagon `1 2 5 4 6`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace OneLabel

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring outline_of)
open SweepThroughAFace (view inner_view Values ValuesAnyG)
open PlaneThroughTwoEdges (Bip)
open AnglesOfABipyramid (bip_of)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k s1 R H s0 G N t : ℝ}

theorem faces (W : Ring x U V a b m i d f J c k) (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k)  (hR : (1 - i) * R = f - d * s1) :
    1 < R ∧ m - b * s1 < (a - 1) * R ∧ ∃ H s0 G N : ℝ, J * H + c * s0 + k = 1 ∧ i * H - d * s0 + f = 1 ∧
      ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N ∧ (d * (a - 1) < b * (1 - i) → 0 < G) := by
  have Wr := W
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := Wr.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have iJ := W.iJ
  have J0 : 0 < J := i0.trans iJ
  have i1 : i < 1 := iJ.trans J1
  have j0 : 0 < 1 - i := sub_pos.2 i1
  have ev := Wr.ev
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
  have nR : m - b * s1 < (a - 1) * R := by
    have h1 : ⟪U 0, x 2 - x 5⟫ < 0 := off W.a0 2 5
    rw [sh, p0] at h1
    have e := (ev (U 0)).1
    rw [p0, e0, ← hg0] at e
    have h2 : a * ⟪U 0, x 2 - x 3⟫ < a * (R * g0) := mul_lt_mul_of_pos_left (by linarith) a0
    have h3 : (m - b * s1) * g0 < ((a - 1) * R) * g0 := by linarith
    exact lt_of_mul_lt_mul_right h3 t0.le
  -- `125`
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (b * (1 - i) - d * (a - 1)) / (b * f - d * m) := ⟨_, rfl⟩
  have eG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := by rw [hG, div_mul_cancel₀ _ L0.ne']
  have G0 : d * (a - 1) < b * (1 - i) → 0 < G := fun K => hG ▸ div_pos (sub_pos.2 K) L0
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
    have h1 : ⟪V 1, x 5 - x 6⟫ < 0 := off W.b1 5 6
    rw [sh, hN, ← hq1] at h1
    exact lt_of_mul_lt_mul_right (a := q1) (by linarith) Q1.le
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
  refine ⟨R1, nR, H, s0, G, N, A2, B2, ?_, G0⟩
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
      G1 := G1, N1 := N1, s01 := s01, ss := ss, HR := HR }

/-- `5` is above `1` in the view `e - t g`, where `t` is the value at which the face `125` is seen from the side. -/
theorem lower_row (W : Ring x U V a b m i d f J c k) (Vs : Values x U V a b m i d f J c k s1 R H s0 G N) (hL : ¬ IsLocallyRupert (univ.image x))
    (b0 : 0 < b) (G0 : 0 < G) (R1 : 1 < R) (F1 : (1 - J - c) / k < 1) (δ0 : d + 1 < i + f) (t0 : 0 ≤ t) (ts : t < s1) (s10 : s1 < 1) (ss : s1 < s0) (sm : b * s1 < m)
    (ut : (m * G + 1 - a) / b = G * t) (vt : (N + m - a) / b ≤ t) : 0 ≤ ⟪view x 0 1 (-t), x 5 - x 1⟫ := by
  obtain ⟨ε, ε0, εN⟩ : ∃ ε : ℝ, 0 < ε ∧ 0 < 1 + N * ε := by
    have h : 0 < 1 + |N| := by positivity
    refine ⟨1 / (1 + |N|), one_div_pos.2 h, ?_⟩
    have e : 1 + N * (1 / (1 + |N|)) = (1 + |N| + N) / (1 + |N|) := by field_simp
    rw [e]
    exact div_pos (by linarith [neg_abs_le N]) h
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ³, ∀ δ, w δ = view x (-(ε * δ)) 1 (-(t + δ)) := ⟨_, fun _ => rfl⟩
  have lim : Tendsto w (𝓝[>] 0) (𝓝 (view x 0 1 (-t))) := by
    have c : Continuous fun δ : ℝ => view x (-(ε * δ)) 1 (-(t + δ)) := by unfold view; fun_prop
    have h := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [mul_zero, neg_zero, add_zero] at h
    exact h.congr fun δ => (hw δ).symm
  have cl : IsClosed {v : ℝ³ | 0 ≤ ⟪v, x 5 - x 1⟫} := isClosed_le continuous_const (by fun_prop)
  refine cl.mem_of_tendsto lim ?_
  have ev : ∀ g : ℝ → ℝ, Continuous g → 0 < g 0 → ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < g δ := fun g c h =>
    ((c.tendsto 0).eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have s0t : 0 < s0 - t := by linarith
  filter_upwards [self_mem_nhdsWithin,
    ev (fun δ => s1 - t - δ - R * (ε * δ)) (by fun_prop) (by simpa using ts),
    ev (fun δ => 1 - ε * δ - (1 - J - c) / k * (t + δ)) (by fun_prop) (by
      have h : (1 - J - c) / k * t < 1 := by
        have h1 := mul_le_mul_of_nonneg_right F1.le t0
        linarith
      simpa using h),
    ev (fun δ => s0 - t - δ - H * (ε * δ)) (by fun_prop) (by simpa using s0t),
    ev (fun δ => 1 / b - ε * δ) (by fun_prop) (by simpa using b0),
    ev (fun δ => 1 - t - δ - (1 - c - k) / J * (ε * δ)) (by fun_prop) (by simpa using ts.trans s10)] with δ (δ0' : 0 < δ) e0 e4 e5 e7 e9
  have εδ : 0 < ε * δ := mul_pos ε0 δ0'
  have R0 : 0 < R := one_pos.trans R1
  have rs : t + δ + ε * δ < s1 := by
    have := mul_le_mul_of_nonneg_right R1.le εδ.le
    linarith
  have tδ : 0 < t + δ := by linarith
  -- the signs of the ten normals
  have U0p : 0 < ⟪U 0, w δ⟫ := by
    obtain ⟨p, p0, h⟩ := Vs.u0
    rw [hw, h]; exact mul_pos p0 (by linarith)
  have U1n : ⟪U 1, w δ⟫ < 0 := by
    obtain ⟨p, p0, h⟩ := Vs.u1
    rw [hw, h, ut]
    refine mul_neg_of_pos_of_neg p0 ?_
    linarith [mul_pos G0 δ0']
  have U2n : ⟪U 2, w δ⟫ < 0 := by
    obtain ⟨p, p0, h⟩ := Vs.u2
    rw [hw, h]
    refine mul_neg_of_pos_of_neg p0 ?_
    have h1 : t + δ < m / b := by
      rw [lt_div_iff₀ b0]
      have := mul_lt_mul_of_pos_left (show t + δ < s1 by linarith) b0
      linarith
    linarith
  have U3p : 0 < ⟪U 3, w δ⟫ := by
    obtain ⟨p, p0, h⟩ := Vs.u3
    rw [hw, h]; exact mul_pos p0 (by linarith)
  have U4p : 0 < ⟪U 4, w δ⟫ := by
    obtain ⟨p, p0, h⟩ := Vs.u4
    rw [hw, h]; exact mul_pos p0 (by linarith)
  have V0p : 0 < ⟪V 0, w δ⟫ := by
    obtain ⟨p, p0, h⟩ := Vs.v0
    rw [hw, h]; exact mul_pos p0 (by linarith)
  have V1n : ⟪V 1, w δ⟫ < 0 := by
    obtain ⟨p, p0, h⟩ := Vs.v1
    rw [hw, h]
    refine mul_neg_of_pos_of_neg p0 ?_
    linarith [mul_pos εN δ0']
  have V2n : ⟪V 2, w δ⟫ < 0 := by
    obtain ⟨p, p0, h⟩ := Vs.v2
    rw [hw, h]
    refine mul_neg_of_pos_of_neg p0 ?_
    linarith
  have V3p : 0 < ⟪V 3, w δ⟫ := by
    obtain ⟨p, p0, h⟩ := Vs.v3
    rw [hw, h]; exact mul_pos p0 (by linarith)
  have V4p : 0 < ⟪V 4, w δ⟫ := by
    obtain ⟨p, p0, h⟩ := Vs.v4
    rw [hw, h]; exact mul_pos p0 (by linarith)
  have w0 : w δ ≠ 0 := fun e => by
    rw [e, inner_zero_right] at V3p; exact lt_irrefl _ V3p
  have ho : HasOutline x (w δ) ![1, 5, 3, 6] := by
    refine outline_of W w0 _ ![0, 3, 8, 5] ![1, 2, 7, 6] (fun j => ?_) (fun j => ?_) (by unfold StoppedWall.ringFaces; decide)
    · fin_cases j
      exacts [U0p, U3p, V3p, V0p]
    · fin_cases j
      exacts [U1n, U2n, V2n, V1n]
  obtain ⟨σ, hB⟩ : ∃ s, Bip x s 5 6 U V := bip_of W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4
  have Q := MinimalityExtra.quadrilateralOutlineAlternates x (w δ) ![1, 5, 3, 6] hB.hx (by decide) ho hL
  change max ⟪x 5, w δ⟫ ⟪x 6, w δ⟫ ≤ min ⟪x 1, w δ⟫ ⟪x 3, w δ⟫ ∨ max ⟪x 1, w δ⟫ ⟪x 3, w δ⟫ ≤ min ⟪x 5, w δ⟫ ⟪x 6, w δ⟫ at Q
  -- the crossing of `56` and `13`
  have d0 := W.d0
  have i0 : 0 < i := W.pos.2.2.2.2.1
  have dib : d < i * b := W.pos.2.2.2.2.2.1
  obtain ⟨W0, hW0⟩ : ∃ z, z = i + f - d * (t + δ + ε * δ) := ⟨_, rfl⟩
  have dr : d * (t + δ + ε * δ) ≤ d := mul_le_of_le_one_right d0.le (by linarith)
  have W1 : 1 ≤ W0 := by linarith
  obtain ⟨μ, hμ⟩ : ∃ z, z = 1 / W0 := ⟨_, rfl⟩
  have μ0 : 0 < μ := hμ ▸ one_div_pos.2 (one_pos.trans_le W1)
  have μW : μ * W0 = 1 := by rw [hμ, one_div_mul_cancel (one_pos.trans_le W1).ne']
  have μ1 : μ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left W1 μ0.le
    linarith
  have dε : d * (ε * δ) < i := by
    have h1 : ε * δ * b < 1 := by
      have := mul_lt_mul_of_pos_right (show ε * δ < 1 / b by linarith) b0
      rwa [one_div_mul_cancel b0.ne'] at this
    have h2 := mul_lt_mul_of_pos_right dib εδ
    have h3 := mul_lt_mul_of_pos_left h1 i0
    refine lt_trans h2 ?_
    linarith
  obtain ⟨l, hl⟩ : ∃ z, z = μ * (i - d * (ε * δ)) := ⟨_, rfl⟩
  have l0 : 0 ≤ l := hl ▸ mul_nonneg μ0.le (by linarith)
  have l1 : l ≤ 1 := by
    have h1 : i - d * (ε * δ) ≤ W0 := by
      have h2 : d * (t + δ) ≤ d * s1 := mul_le_mul_of_nonneg_left (by linarith) d0.le
      have h3 : d * s1 ≤ d := mul_le_of_le_one_right d0.le s10.le
      have h4 : d * s1 < f := by
        have h5 : d * (t + δ + ε * δ) ≤ d * s1 := mul_le_mul_of_nonneg_left rs.le d0.le
        have i1 : i < 1 := W.iJ.trans W.J1
        have f0 : d < f := by linarith
        linarith
      linarith
    have := mul_le_mul_of_nonneg_left h1 μ0.le
    linarith
  have cross : l • x 5 + (1 - l) • x 6 - (μ • x 1 + (1 - μ) • x 3) = (μ * d) • w δ := by
    have e1 : x 1 = x 3 + (x 1 - x 3) := by abel
    have e5 : x 5 = x 3 + (x 5 - x 3) := by abel
    have e6 : x 6 = x 3 + (x 6 - x 3) := by abel
    rw [hw, view]
    conv_lhs => rw [e1, e5, e6, W.hB]
    generalize x 5 - x 3 = p
    generalize x 4 - x 3 = e
    generalize x 6 - x 3 = g
    rw [hW0] at μW
    match_scalars <;> (try rw [hl]) <;> first | linear_combination -μW | ring
  have h := congrArg (fun v => ⟪v, w δ⟫) cross
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at h
  have ww : 0 < μ * d * ⟪w δ, w δ⟫ := mul_pos (mul_pos μ0 d0) (real_inner_self_pos.2 w0)
  rcases Q with Q | Q
  · exfalso
    obtain ⟨q1, q2⟩ := max_le_iff.1 Q
    obtain ⟨q11, q13⟩ := le_min_iff.1 q1
    obtain ⟨q21, q23⟩ := le_min_iff.1 q2
    have k1 := mul_le_mul_of_nonneg_left (le_min q11 q13) l0
    have k2 := mul_le_mul_of_nonneg_left (le_min q21 q23) (sub_nonneg.2 l1)
    have k3 := mul_le_mul_of_nonneg_left (min_le_left ⟪x 1, w δ⟫ ⟪x 3, w δ⟫) μ0.le
    have k4 := mul_le_mul_of_nonneg_left (min_le_right ⟪x 1, w δ⟫ ⟪x 3, w δ⟫) (sub_nonneg.2 μ1)
    linarith
  · have := (le_min_iff.1 (le_trans (le_max_left _ _) Q)).1
    rw [inner_sub_right, real_inner_comm (x 5), real_inner_comm (x 1)]
    exact sub_nonneg.2 this

/-- `1` is above `6` in the view `e`. -/
theorem upper_row (W : Ring x U V a b m i d f J c k) (Vs : Values x U V a b m i d f J c k s1 R H s0 G N) (hL : ¬ IsLocallyRupert (univ.image x))
    (b0 : 0 < b) (G0 : 0 < G) (s10 : 0 < s1) (s00 : 0 < s0) (δ0 : d + 1 < i + f) (M0 : m < a - 1 + b)
    (κ : (a + b - 1) * (1 - f) ≤ m * (i - d)) (u0 : 0 ≤ (m * G + 1 - a) / b) (v0 : (N + m - a) / b ≤ 0) (tie : (N + m - a) / b < 0 ∨ N < 0) :
    0 ≤ ⟪view x 0 1 0, x 1 - x 6⟫ := by
  -- a direction that keeps `126` hidden
  obtain ⟨ε, ε0, V1ev⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ), N * δ + (N + m - a) / b + ε * δ < 0 := by
    rcases v0.lt_or_eq with h | h
    · refine ⟨1, one_pos, ?_⟩
      have c : Continuous fun δ : ℝ => N * δ + (N + m - a) / b + 1 * δ := by fun_prop
      exact ((c.tendsto 0).eventually (gt_mem_nhds (by simpa using h))).filter_mono nhdsWithin_le_nhds
    · have N0 : N < 0 := tie.resolve_left (h ▸ lt_irrefl _)
      refine ⟨-N / 2, by linarith, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with δ (δ0' : 0 < δ)
      rw [h]
      linarith [mul_neg_of_neg_of_pos N0 δ0']
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ³, ∀ δ, w δ = view x δ 1 (ε * δ) := ⟨_, fun _ => rfl⟩
  have lim : Tendsto w (𝓝[>] 0) (𝓝 (view x 0 1 0)) := by
    have c : Continuous fun δ : ℝ => view x δ 1 (ε * δ) := by unfold view; fun_prop
    have h := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [mul_zero] at h
    exact h.congr fun δ => (hw δ).symm
  -- the relation between `1`, `2`, `4`, `5`, `6`
  have d0 := W.d0
  have a0 : 0 < a := W.pos.1
  obtain ⟨M, hM⟩ : ∃ z, z = a - 1 + b - m := ⟨_, rfl⟩
  have M0' : 0 < M := by linarith
  obtain ⟨D, hD⟩ : ∃ z, z = i + f - d - 1 := ⟨_, rfl⟩
  have D0 : 0 < D := by linarith
  obtain ⟨lam, hlam⟩ : ∃ z, z = d / b + D / M := ⟨_, rfl⟩
  have lam0 : 0 < lam := hlam ▸ add_pos (div_pos d0 b0) (div_pos D0 M0')
  have bl : 0 < b * lam := mul_pos b0 lam0
  have al : 0 ≤ a * (lam - d / b) := by
    rw [hlam, add_sub_cancel_left]; exact mul_nonneg a0.le (div_pos D0 M0').le
  obtain ⟨cP, hcP⟩ : ∃ z, z = i - d / b + lam := ⟨_, rfl⟩
  obtain ⟨cQ, hcQ⟩ : ∃ z, z = f - d * m / b + m * lam := ⟨_, rfl⟩
  have cQ1 : 1 ≤ cQ := by
    have e : cQ - 1 = (m * (i - d) - (a + b - 1) * (1 - f)) / M := by
      rw [hcQ, hlam, hD, eq_div_iff M0'.ne']
      have h1 := M0'.ne'
      have h2 := b0.ne'
      field_simp
      rw [hM]; ring
    have : 0 ≤ cQ - 1 := e ▸ div_nonneg (by linarith) M0'.le
    linarith
  have rsum : cP + cQ = b * lam + 1 + a * (lam - d / b) := by
    have h1 := M0'.ne'
    have h2 := b0.ne'
    rw [hcP, hcQ, hlam]
    field_simp
    rw [hD, hM]; ring
  have C : x 2 - x 3 = a⁻¹ • ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) := by
    rw [eq_inv_smul_iff₀ a0.ne']
    conv_rhs => rw [W.hm]
    module
  have rel0 : cP • (x 5 - x 3) + cQ • (x 6 - x 3) = (x 1 - x 3) + (a * (lam - d / b)) • (x 2 - x 3) + (b * lam) • (x 4 - x 3) := by
    rw [C, W.hB, hcP, hcQ]
    generalize x 5 - x 3 = p
    generalize x 4 - x 3 = e
    generalize x 6 - x 3 = g
    have h2 := b0.ne'
    match_scalars <;> field_simp <;> ring
  have rel : (cP / (b * lam)) • x (![1, 2, 5, 4, 6] 2) + (cQ / (b * lam)) • x (![1, 2, 5, 4, 6] 4) =
      (1 / (b * lam)) • x (![1, 2, 5, 4, 6] 0) + (a * (lam - d / b) / (b * lam)) • x (![1, 2, 5, 4, 6] 1) + x (![1, 2, 5, 4, 6] 3) := by
    change (cP / (b * lam)) • x 5 + (cQ / (b * lam)) • x 6 = (1 / (b * lam)) • x 1 + (a * (lam - d / b) / (b * lam)) • x 2 + x 4
    have h : cP • x 5 + cQ • x 6 = x 1 + (a * (lam - d / b)) • x 2 + (b * lam) • x 4 := by
      have s : (cP • x 5 + cQ • x 6) - (x 1 + (a * (lam - d / b)) • x 2 + (b * lam) • x 4) =
          (cP • (x 5 - x 3) + cQ • (x 6 - x 3)) - ((x 1 - x 3) + (a * (lam - d / b)) • (x 2 - x 3) + (b * lam) • (x 4 - x 3)) +
            (cP + cQ - (b * lam + 1 + a * (lam - d / b))) • x 3 := by module
      rw [rel0, rsum, sub_self, sub_self, zero_smul, add_zero] at s
      exact sub_eq_zero.1 s
    have h' := congrArg (fun v => (b * lam)⁻¹ • v) h
    simp only [smul_add, smul_smul, inv_mul_cancel₀ bl.ne', one_smul] at h'
    simpa only [div_eq_inv_mul, mul_one] using h'
  have P := pentagonalOutlineInequalities 7 x ![1, 2, 5, 4, 6] (1 / (b * lam)) (a * (lam - d / b) / (b * lam)) (cP / (b * lam)) (cQ / (b * lam))
    (by decide) (div_nonneg zero_le_one bl.le) (div_nonneg al bl.le) (by rw [← add_div, rsum]; field_simp) rel hL
  have k0 : 0 ≤ cQ / (b * lam) - 1 / (b * lam) := by rw [← sub_div]; exact div_nonneg (by linarith) bl.le
  obtain ⟨O, hO⟩ : ∃ O : Set ℝ³, O = {u | HasOutline x u ![1, 2, 5, 4, 6] ∧ ∃ y ∈ segment ℝ (x 1) (x 4), ∃ z ∈ segment ℝ (x 2) (x 6), ∃ t : ℝ, 0 < t ∧ y - z = t • u} := ⟨_, rfl⟩
  have Δ : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 := W.pos.2.2.2.2.2.2.2
  obtain ⟨Δ0, hΔ⟩ : ∃ z, z = det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := ⟨_, rfl⟩
  have inO : ∀ᶠ δ in 𝓝[>] 0, w δ ∈ O := by
    have ev : ∀ g : ℝ → ℝ, Continuous g → 0 < g 0 → ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < g δ := fun g c h =>
      ((c.tendsto 0).eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
    have i0 : 0 < i := W.pos.2.2.2.2.1
    filter_upwards [self_mem_nhdsWithin, V1ev,
      ev (fun δ => R * δ + s1 + ε * δ) (by fun_prop) (by simpa using s10),
      ev (fun δ => δ + 1 + (1 - J - c) / k * (ε * δ)) (by fun_prop) (by simp),
      ev (fun δ => H * δ + s0 + ε * δ) (by fun_prop) (by simpa using s00),
      ev (fun δ => (1 - c - k) / J * δ + 1 + ε * δ) (by fun_prop) (by simp),
      ev (fun δ => i + δ * (i * ε + 1 + d - f)) (by fun_prop) (by simpa using i0)] with δ (δ0' : 0 < δ) e6 e0 e4 e5 e9 eA
    have εδ : 0 < ε * δ := mul_pos ε0 δ0'
    have U0p : 0 < ⟪U 0, w δ⟫ := by
      obtain ⟨p, p0, h⟩ := Vs.u0
      rw [hw, h]; exact mul_pos p0 (by linarith)
    have U1p : 0 < ⟪U 1, w δ⟫ := by
      obtain ⟨p, p0, h⟩ := Vs.u1
      rw [hw, h]
      exact mul_pos p0 (by linarith [mul_pos G0 εδ])
    have U2n : ⟪U 2, w δ⟫ < 0 := by
      obtain ⟨p, p0, h⟩ := Vs.u2
      rw [hw, h]
      have m0 : 0 < m := W.pos.2.2.1
      exact mul_neg_of_pos_of_neg p0 (by linarith [div_pos m0 b0])
    have U3n : ⟪U 3, w δ⟫ < 0 := by
      obtain ⟨p, p0, h⟩ := Vs.u3
      rw [hw, h]; exact mul_neg_of_pos_of_neg p0 (neg_neg_of_pos εδ)
    have U4p : 0 < ⟪U 4, w δ⟫ := by
      obtain ⟨p, p0, h⟩ := Vs.u4
      rw [hw, h]; exact mul_pos p0 (by linarith)
    have V0p : 0 < ⟪V 0, w δ⟫ := by
      obtain ⟨p, p0, h⟩ := Vs.v0
      rw [hw, h]; exact mul_pos p0 (by linarith)
    have V1n : ⟪V 1, w δ⟫ < 0 := by
      obtain ⟨p, p0, h⟩ := Vs.v1
      rw [hw, h]
      exact mul_neg_of_pos_of_neg p0 (by linarith)
    have V2n : ⟪V 2, w δ⟫ < 0 := by
      obtain ⟨p, p0, h⟩ := Vs.v2
      rw [hw, h]
      exact mul_neg_of_pos_of_neg p0 (by linarith [div_pos one_pos b0])
    have V3n : ⟪V 3, w δ⟫ < 0 := by
      obtain ⟨p, p0, h⟩ := Vs.v3
      rw [hw, h]; exact mul_neg_of_pos_of_neg p0 (neg_neg_of_pos δ0')
    have V4p : 0 < ⟪V 4, w δ⟫ := by
      obtain ⟨p, p0, h⟩ := Vs.v4
      rw [hw, h]; exact mul_pos p0 (by linarith)
    have w0 : w δ ≠ 0 := fun e => by
      rw [e, inner_zero_right] at V4p; exact lt_irrefl _ V4p
    have ho : HasOutline x (w δ) ![1, 2, 5, 4, 6] := by
      refine outline_of W w0 _ ![1, 1, 4, 9, 5] ![6, 2, 3, 8, 6] (fun j => ?_) (fun j => ?_) (by unfold StoppedWall.ringFaces; decide)
      · fin_cases j
        exacts [U1p, U1p, U4p, V4p, V0p]
      · fin_cases j
        exacts [V1n, U2n, U3n, V3n, V1n]
    rw [hO]
    refine ⟨ho, ?_⟩
    have hr : Function.Injective (![1, 2, 5, 4, 6] : Fin 5 → Fin 7) := by decide
    obtain ⟨s, hs⟩ := PentagonOutline.turns_of_outline (by decide) hr ho
    have A := PentagonOutline.areas hr hs
    refine PentagonOutline.crossing (s := s) (A 0 1 3 (by decide) (by decide)) (A 0 3 4 (by decide) (by decide)) (A 0 1 4 (by decide) (by decide)) (A 1 3 4 (by decide) (by decide)) ?_
    have h1 : 0 < s * det3 (x 4 - x 1) (x 6 - x 1) (w δ) := A 0 3 4 (by decide) (by decide)
    have e41 : x 4 - x 1 = (x 4 - x 3) - (x 1 - x 3) := by abel
    have e61 : x 6 - x 1 = (x 6 - x 3) - (x 1 - x 3) := by abel
    have e21 : x 2 - x 1 = (x 2 - x 3) - (x 1 - x 3) := by abel
    have d1 : det3 (x 4 - x 1) (x 6 - x 1) (w δ) = (i + δ * (i * ε + 1 + d - f)) * Δ0 := by
      rw [e41, e61, hw, view, W.hB, hΔ]; simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have d2 : PentagonOutline.vol (x 1) (x 2) (x 4) (x 6) = -((D + i * M) / a) * Δ0 := by
      unfold PentagonOutline.vol
      have a1 := a0.ne'
      rw [e21, e41, e61, C, W.hB, hΔ, hD, hM]
      simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
    have sΔ : 0 < s * Δ0 := by
      rw [d1] at h1
      exact pos_of_mul_pos_left (b := i + δ * (i * ε + 1 + d - f)) (by linarith) eA.le
    change s * PentagonOutline.vol (x 1) (x 2) (x 4) (x 6) < 0
    rw [d2]
    have h2 := mul_pos (div_pos (add_pos D0 (mul_pos i0 M0')) a0) sΔ
    linarith
  have mem : view x 0 1 0 ∈ closure O := mem_closure_of_tendsto lim inO
  rw [hO] at mem
  have h := (P (x 1 - x 6) (.inr (.inr (.inl ⟨k0, rfl⟩)))).2 _ (hO ▸ hO.symm ▸ mem)
  exact h

end OneLabel

end MinimalityExtra
