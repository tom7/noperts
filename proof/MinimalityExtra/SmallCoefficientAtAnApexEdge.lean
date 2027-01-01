module

public import MinimalityExtra.StoppedWall
public import MinimalityExtra.PairOfOutlines
public import MinimalityExtra.PentagonalBipyramid.Statements2

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace SmallApexCoefficient

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring outline_of)

/-- A turn against a functional that vanishes on its two edges. -/
theorem cramer {n e1 e2 u z : ℝ³} (h1 : ⟪n, e1⟫ = 0) (h2 : ⟪n, e2⟫ = 0) : det3 e1 e2 z * ⟪n, u⟫ = det3 e1 e2 u * ⟪n, z⟫ := by
  have key : ⟪n, e1⟫ * det3 e2 u z - ⟪n, e2⟫ * det3 e1 u z + ⟪n, u⟫ * det3 e1 e2 z - ⟪n, z⟫ * det3 e1 e2 u = 0 := by
    simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
  rw [h1, h2] at key
  linear_combination key

theorem det3_comb (p e g : ℝ³) (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) :
    det3 (a1 • p + a2 • e + a3 • g) (b1 • p + b2 • e + b3 • g) (c1 • p + c2 • e + c3 • g) =
      (a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)) * det3 p e g := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- The turn `t` has the sign of the reference turn `κ D`, `κ < 0`. -/
theorem turn_sign {s D t κ κ' : ℝ} (ht : 0 < s * t) (hr : 0 < s * (κ * D)) (κ0 : κ < 0) (κ1 : κ' ≤ 0) : 0 ≤ t * (κ' * D) := by
  have s2 : 0 < s * s := by
    refine mul_self_pos.2 fun h => ?_
    rw [h, zero_mul] at ht; exact lt_irrefl _ ht
  have h1 : 0 < (s * s) * (t * (κ * D)) := by
    have e : (s * s) * (t * (κ * D)) = (s * t) * (s * (κ * D)) := by ring
    rw [e]; exact mul_pos ht hr
  have h2 : 0 < t * (κ * D) := pos_of_mul_pos_right h1 s2.le
  have h3 : t * D < 0 := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg κ0.le (not_lt.1 h)
    have e : κ * (t * D) = t * (κ * D) := by ring
    linarith
  have e : t * (κ' * D) = κ' * (t * D) := by ring
  rw [e]; exact mul_nonneg_of_nonpos_of_nonpos κ1 h3.le

theorem turn_sign' {t t' N M : ℝ} (N0 : 0 < N) (M0 : 0 < M) (e : t' * N = t * M) : 0 ≤ t * t' := by
  have h : 0 ≤ (t * t') * N := by
    have e' : (t * t') * N = (t * t) * M := by linear_combination t * e
    rw [e']; exact mul_nonneg (mul_self_nonneg t) M0.le
  exact nonneg_of_mul_nonneg_left h N0

/-- The second view: the number `h`. -/
theorem choice {b J c s0 H l f im : ℝ} (b0 : 0 < b) (J0 : 0 < J) (s00 : 0 < s0) (e : J * H + c * s0 + J * l = 1) (cut : (b * J + c) * s0 ≤ 1) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ b * s0 ≤ h * (H + l) ∧ (f ≤ im ∧ h * (H + l) = b * s0 ∨ im < f ∧ h = 1) := by
  have bs : 0 < b * s0 := mul_pos b0 s00
  have le : b * s0 ≤ H + l := by
    refine le_of_mul_le_mul_left ?_ J0
    linear_combination cut - e
  have Hl : 0 < H + l := bs.trans_le le
  rcases le_or_gt f im with h | h
  · refine ⟨b * s0 / (H + l), div_pos bs Hl, (div_le_one Hl).2 le, ?_, .inl ⟨h, ?_⟩⟩
    · rw [div_mul_cancel₀ _ Hl.ne']
    · rw [div_mul_cancel₀ _ Hl.ne']
  · exact ⟨1, one_pos, le_rfl, by rwa [one_mul], .inr ⟨h, rfl⟩⟩

/-- The face `015` is below the second view. -/
theorem z0_pos {h l r b s0 s1 H : ℝ} (b0 : 0 < b) (h0 : 0 < h) (r0 : 0 < r) (r1 : r < 1) (H1 : H < 1) (s : s1 < s0) (hs : b * s0 ≤ h * (H + l)) :
    0 < h * (1 + l * r) - b * (s1 * r) := by
  have h1 : b * s1 < h * (1 + l) := by
    have := mul_lt_mul_of_pos_left H1 h0
    linear_combination hs + this + mul_lt_mul_of_pos_left s b0
  have h2 := mul_lt_mul_of_pos_right h1 r0
  have h3 := mul_pos h0 (sub_pos.2 r1)
  linear_combination h2 + h3

theorem wsign {h b J c : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (b0 : 0 < b) (J0 : 0 < J) (W : 1 < b * J + c) : h * (1 - c) - b * J < 0 := by
  rcases le_or_gt c 1 with hc | hc
  · have := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hc)
    linarith
  · have := mul_neg_of_pos_of_neg h0 (sub_neg.2 hc)
    linarith [mul_pos b0 J0]

/-- The row of the turn at `0`. -/
theorem rowA {h l r b s0 s1 H J c : ℝ} (b0 : 0 < b) (h0 : 0 < h) (h1 : h ≤ 1) (J0 : 0 < J) (W : 1 < b * J + c) (r1 : r < 1) (s10 : 0 ≤ s1) (s : s1 < s0)
    (e : J * H + c * s0 + J * l = 1) (ey : J + c * (s1 * r) + J * l * r = 1) :
    (1 - s1 * r) * (h * (H + l) - b * s0) - (1 - s0) * (h * (1 + l * r) - b * (s1 * r)) < 0 := by
  have y : s1 * r < s0 := (mul_le_of_le_one_right s10 r1.le).trans_lt s
  have key : J * ((1 - s1 * r) * (h * (H + l) - b * s0) - (1 - s0) * (h * (1 + l * r) - b * (s1 * r))) = (s0 - s1 * r) * (h * (1 - c) - b * J) := by
    linear_combination (h * (1 - s1 * r)) * e - (h * (1 - s0)) * ey
  have := mul_neg_of_pos_of_neg (sub_pos.2 y) (wsign h0 h1 b0 J0 W)
  exact neg_of_mul_neg_right (key ▸ this) J0.le

/-- The row of the turn at `1`, at full height. -/
theorem rowB_full {l r b s0 s1 H J c a m i d f : ℝ} (b0 : 0 < b) (J0 : 0 < J) (c0 : 0 < c) (i0 : 0 < i) (di : d < i * b)
    (r0 : 0 < r) (r1 : r < 1) (s10 : 0 ≤ s1) (s : s1 < s0) (im : i * m < f)
    (e : J * H + c * s0 + J * l = 1) (e2 : i * H - d * s0 + f = 1) (ey : J + c * (s1 * r) + J * l * r = 1) (ex : i - d * (s1 * r) + f * r = 1)
    (β : 0 < a - 1 - (m - b * s1) * r) (z0 : 0 < 1 + l * r - b * (s1 * r)) :
    (a - 1 - (m - b * s1) * r) * (H + l - b * s0) - (a - (H - b * s0 + m)) * (1 + l * r - b * (s1 * r)) < 0 := by
  have y : s1 * r < s0 := (mul_le_of_le_one_right s10 r1.le).trans_lt s
  have y0 : 0 ≤ s1 * r := mul_nonneg s10 r0.le
  -- `Z0 - Z1`
  have dz : 0 < (1 + l * r - b * (s1 * r)) - (H + l - b * s0) := by
    have key : J * r * ((1 + l * r - b * (s1 * r)) - (H + l - b * s0)) = r * ((c + J * b) * (s0 - s1 * r)) := by
      linear_combination (-r) * e + r * ey
    have h1 := mul_pos r0 (mul_pos (add_pos c0 (mul_pos J0 b0)) (sub_pos.2 y))
    exact pos_of_mul_pos_right (a := J * r) (key ▸ h1) (mul_pos J0 r0).le
  -- `D0`
  have D0 : 0 < (a - (H - b * s0 + m)) - (a - 1 - (m - b * s1) * r) := by
    have inn : i * (m - b * s1) * r < 1 - i := by
      have h1 := mul_lt_mul_of_pos_right im r0
      have h2 := mul_nonneg (sub_pos.2 di).le y0
      linear_combination h1 + h2 + ex
    have key : i * r * ((a - (H - b * s0 + m)) - (a - 1 - (m - b * s1) * r)) = (i * b - d) * (s0 - s1) * r + (1 - r) * (1 - i - i * (m - b * s1) * r) := by
      linear_combination (-r) * e2 + ex
    have h1 := mul_pos (mul_pos (sub_pos.2 di) (sub_pos.2 s)) r0
    have h2 := mul_pos (sub_pos.2 r1) (sub_pos.2 inn)
    exact pos_of_mul_pos_right (a := i * r) (by linarith) (mul_pos i0 r0).le
  have h1 := mul_pos β dz
  have h2 := mul_pos D0 z0
  linear_combination h1 + h2

/-- The face `125` is above `0` in the ring view. -/
theorem face125 {J c k b d f m a i r s1 u G : ℝ} (b0 : 0 < b) (L : 0 < b * f - d * m) (cj : c * (1 - i) < J * d) (β : 0 < a - 1 - (m - b * s1) * r)
    (ey : J + c * (s1 * r) + k * r = 1) (ex : i - d * (s1 * r) + f * r = 1) (hu : b * u = m * G - (a - 1)) (hG : i - d * u + f * G = 1) :
    G < (J + c * u + k * G) * r := by
  have eGL : G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := by linear_combination b * hG + d * hu
  have key : b * (((J + c * u + k * G) * r - G) * (b * f - d * m)) = b * ((J * d - c * (1 - i)) * (a - 1 - (m - b * s1) * r)) := by
    linear_combination (c * r * (b * f - d * m)) * hu + (b * G * (b * f - d * m)) * ey + (c * (m - b * s1) * r - b * J) * eGL + ((b * J - c * (a - 1)) * b) * ex
  have h := mul_pos (sub_pos.2 cj) β
  have := pos_of_mul_pos_left (mul_left_cancel₀ b0.ne' key ▸ h) L.le
  linarith

/-- The face `235` is below `0` in the ring view. -/
theorem face235 {J c k b d f m i r s1 : ℝ} (b0 : 0 < b) (J0 : 0 < J) (c0 : 0 < c) (i1 : i < 1) (r0 : 0 < r) (L : 0 < b * f - d * m) (cj : c * (1 - i) < J * d)
    (ey : J + c * (s1 * r) + k * r = 1) (ex : i - d * (s1 * r) + f * r = 1) : c * m * r + k * r * b < b := by
  have dn : d * (m - b * s1) * r < b * (1 - i) := by
    have h1 := mul_pos L r0
    linear_combination h1 + b * ex
  have key : c * ((m - b * s1) * r) < J * b := by
    rcases le_or_gt ((m - b * s1) * r) 0 with h | h
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos c0.le h) (mul_pos J0 b0)
    · refine lt_of_mul_lt_mul_left (a := 1 - i) ?_ (sub_pos.2 i1).le
      have h1 := mul_lt_mul_of_pos_right cj h
      have h2 := mul_lt_mul_of_pos_left dn J0
      linear_combination h1 + h2
  linear_combination key + b * ey

theorem ev_pos {n Y v : ℝ³} (h : 0 < ⟪n, Y⟫ ∨ ⟪n, Y⟫ = 0 ∧ 0 < ⟪n, v⟫) : ∀ᶠ o in 𝓝[>] (0 : ℝ), 0 < ⟪n, Y + o • v⟫ := by
  rcases h with h | ⟨h, h'⟩
  · have c : Continuous fun o : ℝ => ⟪n, Y + o • v⟫ := by fun_prop
    exact nhdsWithin_le_nhds ((c.tendsto 0).eventually (lt_mem_nhds (by simpa using h)))
  · filter_upwards [self_mem_nhdsWithin] with o ho
    rw [inner_add_right, real_inner_smul_right, h, zero_add]; exact mul_pos ho h'

set_option maxHeartbeats 2000000 in
theorem core {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k s1 : ℝ} (W : Ring x U V a b m i d f J c k)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (s10 : 0 ≤ s1) (ss : s1 * (J * d + i * c) < i * (1 - k) - J * (1 - f))
    (km : k < J * m) (cj : c * (1 - i) < J * d) (bJ : 1 < b * J + c) (cut : (b * J + c) * (i * (1 - k) - J * (1 - f)) ≤ J * d + i * c)
    (hL : ¬ IsLocallyRupert (univ.image x)) : False := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have iJ := W.iJ
  have i1 : i < 1 := iJ.trans J1
  have J0 : 0 < J := i0.trans iJ
  have ev := W.ev
  -- the numbers of the face `015`
  obtain ⟨p0, hp0⟩ : ∃ y, y = ⟪U 0, x 5 - x 3⟫ := ⟨_, rfl⟩
  have P0 : 0 < p0 := hp0 ▸ off' W.a0 5 3
  obtain ⟨u0, hu0⟩ : ∃ n : ℝ³, n = p0⁻¹ • U 0 := ⟨_, rfl⟩
  have U0e : ∀ v, ⟪U 0, v⟫ = p0 * ⟪u0, v⟫ := fun v => by rw [hu0, real_inner_smul_left, mul_inv_cancel_left₀ P0.ne']
  have u0p : ⟪u0, x 5 - x 3⟫ = 1 := by rw [hu0, real_inner_smul_left, ← hp0, inv_mul_cancel₀ P0.ne']
  obtain ⟨t, ht⟩ : ∃ t, ⟪u0, x 4 - x 3⟫ = t := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ t, ⟪u0, x 6 - x 3⟫ = t := ⟨_, rfl⟩
  have lv : ∀ j : Fin 7, j ∈ ({0, 1, 5} : Finset (Fin 7)) → ⟪u0, x j - x 3⟫ = 1 := fun j hj => by
    have h := on W.a0 j 5 hj
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hp0, U0e] at h
    exact mul_left_cancel₀ P0.ne' (by linear_combination h)
  have A1 : J + c * t + k * r = 1 := by
    have e := (ev u0).2.1
    rw [lv 0 (by decide), u0p, ht, hr] at e
    linear_combination -e
  have B1 : i - d * t + f * r = 1 := by
    have e := (ev u0).2.2
    rw [lv 1 (by decide), u0p, ht, hr] at e
    linear_combination -e
  have f0 : 0 < f := pos_of_mul_pos_right (lt_trans (mul_pos d0 m0) (sub_pos.1 L0)) b0.le
  have N0 : 0 < c * f + d * k := add_pos (mul_pos c0 f0) (mul_pos d0 k0)
  have eg : r * (c * f + d * k) = c * (1 - i) + d * (1 - J) := by linear_combination d * A1 + c * B1
  have et : t * (c * f + d * k) = (1 - J) * f - (1 - i) * k := by linear_combination f * A1 - k * B1
  have D0 : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 (sub_pos.2 i1)) (mul_pos d0 (sub_pos.2 J1))
  have r0 : 0 < r := pos_of_mul_pos_left (b := c * f + d * k) (eg ▸ D0) N0.le
  have ts : t = s1 * r := by
    refine mul_right_cancel₀ N0.ne' ?_
    linear_combination et - es - s1 * eg
  rw [ts] at A1 B1 ht
  have r1 : r < 1 := by
    have h1 : ⟪U 0, x 6 - x 5⟫ < 0 := off W.a0 6 5
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), U0e, U0e, hr, u0p] at h1
    exact lt_of_mul_lt_mul_left (a := p0) (by linarith) P0.le
  -- the face `016`
  obtain ⟨q0, hq0⟩ : ∃ y, y = ⟪V 0, x 6 - x 3⟫ := ⟨_, rfl⟩
  have Q0 : 0 < q0 := hq0 ▸ off' W.b0 6 3
  obtain ⟨v0, hv0⟩ : ∃ n : ℝ³, n = q0⁻¹ • V 0 := ⟨_, rfl⟩
  have V0e : ∀ v, ⟪V 0, v⟫ = q0 * ⟪v0, v⟫ := fun v => by rw [hv0, real_inner_smul_left, mul_inv_cancel_left₀ Q0.ne']
  have v0g : ⟪v0, x 6 - x 3⟫ = 1 := by rw [hv0, real_inner_smul_left, ← hq0, inv_mul_cancel₀ Q0.ne']
  obtain ⟨H, hH⟩ : ∃ t, ⟪v0, x 5 - x 3⟫ = t := ⟨_, rfl⟩
  obtain ⟨s0, hs0⟩ : ∃ t, ⟪v0, x 4 - x 3⟫ = t := ⟨_, rfl⟩
  have lw : ∀ j : Fin 7, j ∈ ({0, 1, 6} : Finset (Fin 7)) → ⟪v0, x j - x 3⟫ = 1 := fun j hj => by
    have h := on W.b0 j 6 hj
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hq0, V0e] at h
    exact mul_left_cancel₀ Q0.ne' (by linear_combination h)
  have A2 : J * H + c * s0 + k = 1 := by
    have e := (ev v0).2.1
    rw [lw 0 (by decide), v0g, hs0, hH] at e
    linear_combination -e
  have B2 : i * H - d * s0 + f = 1 := by
    have e := (ev v0).2.2
    rw [lw 1 (by decide), v0g, hs0, hH] at e
    linear_combination -e
  have es0 : s0 * (J * d + i * c) = i * (1 - k) - J * (1 - f) := by linear_combination i * A2 - J * B2
  have den : 0 < J * d + i * c := add_pos (mul_pos J0 d0) (mul_pos i0 c0)
  have s01 : s1 < s0 := lt_of_mul_lt_mul_right (es0 ▸ ss) den.le
  have s00 : 0 < s0 := s10.trans_lt s01
  have cut' : (b * J + c) * s0 ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ den
    rw [mul_assoc, es0, one_mul]; exact cut
  have H1 : H < 1 := by
    have h1 : ⟪V 0, x 5 - x 6⟫ < 0 := off W.b0 5 6
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), V0e, V0e, hH, v0g] at h1
    exact lt_of_mul_lt_mul_left (a := q0) (by linarith) Q0.le
  have s0lt : s0 < 1 := by
    have h1 : ⟪V 0, x 4 - x 6⟫ < 0 := off W.b0 4 6
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), V0e, V0e, hs0, v0g] at h1
    exact lt_of_mul_lt_mul_left (a := q0) (by linarith) Q0.le
  obtain ⟨l, hl⟩ : ∃ l, J * l = k := ⟨k / J, mul_div_cancel₀ _ J0.ne'⟩
  have l0 : 0 < l := pos_of_mul_pos_right (hl ▸ k0) J0.le
  have lm : l < m := lt_of_mul_lt_mul_left (hl ▸ km) J0.le
  have e1 : J * H + c * s0 + J * l = 1 := by rw [hl]; exact A2
  have ey : J + c * (s1 * r) + J * l * r = 1 := by rw [hl]; exact A1
  obtain ⟨h, h0, h1, hs, hc⟩ := choice (f := f) (im := i * m) b0 J0 s00 e1 cut'
  -- facets at `2`
  have C0 : ⟪u0, x 2 - x 3⟫ < 1 := by
    have h1 : ⟪U 0, x 2 - x 5⟫ < 0 := off W.a0 2 5
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), U0e, U0e, u0p] at h1
    exact lt_of_mul_lt_mul_left (a := p0) (by linarith) P0.le
  have C1 : ⟪v0, x 2 - x 3⟫ < 1 := by
    have h1 : ⟪V 0, x 2 - x 6⟫ < 0 := off W.b0 2 6
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), V0e, V0e, v0g] at h1
    exact lt_of_mul_lt_mul_left (a := q0) (by linarith) Q0.le
  have eC0 : a * ⟪u0, x 2 - x 3⟫ = 1 + (m - b * s1) * r := by
    have e := (ev u0).1
    rw [u0p, ht, hr] at e
    linear_combination -e
  have eC1 : a * ⟪v0, x 2 - x 3⟫ = H - b * s0 + m := by
    have e := (ev v0).1
    rw [hH, hs0, v0g] at e
    linear_combination -e
  have β : 0 < a - 1 - (m - b * s1) * r := by
    have := mul_lt_mul_of_pos_left C0 a0
    linarith
  have aS : 0 < a - (H - b * s0 + m) := by
    have := mul_lt_mul_of_pos_left C1 a0
    linarith
  have Z0 := z0_pos b0 h0 r0 r1 H1 s01 hs
  have RA := rowA b0 h0 h1 J0 bJ r1 s10 s01 e1 ey
  have RB : (a - 1 - (m - b * s1) * r) * (h * (H + l) - b * s0) - (a - (H - b * s0 + m)) * (h * (1 + l * r) - b * (s1 * r)) < 0 := by
    rcases hc with ⟨-, hz⟩ | ⟨im, rfl⟩
    · rw [hz, sub_self, mul_zero, zero_sub]
      exact neg_neg_of_pos (mul_pos aS Z0)
    · rw [one_mul] at Z0
      rw [one_mul, one_mul]
      exact rowB_full b0 J0 c0 i0 di r0 r1 s10 s01 im e1 B2 ey B1 β Z0
  -- the two views
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ³, Y = h • (x 5 - x 3) + (-b) • (x 4 - x 3) + (h * l) • (x 6 - x 3) := ⟨_, rfl⟩
  have iY : ∀ n : ℝ³, ⟪n, Y⟫ = h * ⟪n, x 5 - x 3⟫ - b * ⟪n, x 4 - x 3⟫ + h * l * ⟪n, x 6 - x 3⟫ := fun n => by
    rw [hY, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]; ring
  have u0Y : ⟪u0, Y⟫ = h * (1 + l * r) - b * (s1 * r) := by rw [iY, u0p, ht, hr]; ring
  have v0Y : ⟪v0, Y⟫ = h * (H + l) - b * s0 := by rw [iY, v0g, hs0, hH]; ring
  -- the faces `235`, `345`, `045`, `236`, `346`, `046`
  have U2p : ⟪U 2, x 5 - x 3⟫ = 0 := on W.a2 5 3
  have U2C : ⟪U 2, x 2 - x 3⟫ = 0 := on W.a2 2 3
  have U2g : ⟪U 2, x 6 - x 3⟫ < 0 := off W.a2 6 3
  have U2m : b * ⟪U 2, x 4 - x 3⟫ = m * ⟪U 2, x 6 - x 3⟫ := by
    have e := (ev (U 2)).1
    rw [U2p, U2C] at e; linarith
  have U3p : ⟪U 3, x 5 - x 3⟫ = 0 := on W.a3 5 3
  have U3e : ⟪U 3, x 4 - x 3⟫ = 0 := on W.a3 4 3
  have U3g : ⟪U 3, x 6 - x 3⟫ < 0 := off W.a3 6 3
  have V3p : ⟪V 3, x 5 - x 3⟫ < 0 := off W.b3 5 3
  have V3e : ⟪V 3, x 4 - x 3⟫ = 0 := on W.b3 4 3
  have V3g : ⟪V 3, x 6 - x 3⟫ = 0 := on W.b3 6 3
  have V2g : ⟪V 2, x 6 - x 3⟫ = 0 := on W.b2 6 3
  have V2e : ⟪V 2, x 4 - x 3⟫ < 0 := off W.b2 4 3
  have V2C : ⟪V 2, x 2 - x 3⟫ = 0 := on W.b2 2 3
  have V2p : ⟪V 2, x 5 - x 3⟫ = b * ⟪V 2, x 4 - x 3⟫ := by
    have e := (ev (V 2)).1
    rw [V2C, V2g] at e; linarith
  obtain ⟨w4, hw4⟩ : ∃ y, y = ⟪U 4, x 4 - x 3⟫ := ⟨_, rfl⟩
  have W4 : 0 < w4 := hw4 ▸ off' W.a4 4 3
  have U4p : ⟪U 4, x 5 - x 3⟫ = w4 := by
    have := on W.a4 5 4
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hw4] at this; linarith
  have U4A : ⟪U 4, x 0 - x 3⟫ = w4 := by
    have := on W.a4 0 4
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hw4] at this; linarith
  have U4g : k * ⟪U 4, x 6 - x 3⟫ = (1 - J - c) * w4 := by
    have e := (ev (U 4)).2.1
    rw [U4A, U4p, ← hw4] at e; linear_combination -e
  obtain ⟨w9, hw9⟩ : ∃ y, y = ⟪V 4, x 4 - x 3⟫ := ⟨_, rfl⟩
  have W9 : 0 < w9 := hw9 ▸ off' W.b4 4 3
  have V4g : ⟪V 4, x 6 - x 3⟫ = w9 := by
    have := on W.b4 6 4
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hw9] at this; linarith
  have V4A : ⟪V 4, x 0 - x 3⟫ = w9 := by
    have := on W.b4 0 4
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hw9] at this; linarith
  have V4p : J * ⟪V 4, x 5 - x 3⟫ = (1 - c - k) * w9 := by
    have e := (ev (V 4)).2.1
    rw [V4A, V4g, ← hw9] at e; linear_combination -e
  have Wh := wsign h0 h1 b0 J0 bJ
  have s2 : 0 < ⟪U 2, Y⟫ := by
    have e : ⟪U 2, Y⟫ = -⟪U 2, x 6 - x 3⟫ * (m - h * l) := by
      rw [iY, U2p]; linear_combination -U2m
    have : h * l < m := (mul_le_of_le_one_left l0.le h1).trans_lt lm
    rw [e]; exact mul_pos (neg_pos.2 U2g) (sub_pos.2 this)
  have s3 : ⟪U 3, Y⟫ < 0 := by
    rw [iY, U3p, U3e, mul_zero, mul_zero, sub_zero, zero_add]
    exact mul_neg_of_pos_of_neg (mul_pos h0 l0) U3g
  have s4 : ⟪U 4, Y⟫ < 0 := by
    have e : J * ⟪U 4, Y⟫ = w4 * (h * (1 - c) - b * J) := by
      rw [iY, U4p, ← hw4]; linear_combination h * U4g + h * ⟪U 4, x 6 - x 3⟫ * hl
    exact neg_of_mul_neg_right (e ▸ mul_neg_of_pos_of_neg W4 Wh) J0.le
  have s9 : ⟪V 4, Y⟫ < 0 := by
    have e : J * ⟪V 4, Y⟫ = w9 * (h * (1 - c) - b * J) := by
      rw [iY, V4g, ← hw9]; linear_combination h * V4p + h * w9 * hl
    exact neg_of_mul_neg_right (e ▸ mul_neg_of_pos_of_neg W9 Wh) J0.le
  have s8 : ⟪V 3, Y⟫ < 0 := by
    rw [iY, V3e, V3g, mul_zero, mul_zero, sub_zero, add_zero]
    exact mul_neg_of_pos_of_neg h0 V3p
  have s7 : 0 ≤ ⟪V 2, Y⟫ := by
    have e : ⟪V 2, Y⟫ = b * (1 - h) * -⟪V 2, x 4 - x 3⟫ := by rw [iY, V2p, V2g]; ring
    rw [e]; exact mul_nonneg (mul_nonneg b0.le (sub_nonneg.2 h1)) (neg_nonneg.2 V2e.le)
  have s5 : 0 ≤ ⟪V 0, Y⟫ := by
    rw [V0e, v0Y]; exact mul_nonneg Q0.le (sub_nonneg.2 hs)
  have s00' : 0 < ⟪U 0, Y⟫ := by rw [U0e, u0Y]; exact mul_pos P0 Z0
  obtain ⟨v, hv⟩ : ∃ v : ℝ³, v = (x 6 - x 3) - J • (x 5 - x 3) := ⟨_, rfl⟩
  have iv : ∀ n : ℝ³, ⟪n, v⟫ = ⟪n, x 6 - x 3⟫ - J * ⟪n, x 5 - x 3⟫ := fun n => by rw [hv, inner_sub_right, real_inner_smul_right]
  have t5 : 0 < ⟪V 0, v⟫ := by
    have : J * H < 1 := by linarith [mul_pos c0 s00]
    rw [V0e, iv, v0g, hH]; exact mul_pos Q0 (sub_pos.2 this)
  have t7 : 0 < ⟪V 2, v⟫ := by
    rw [iv, V2g, V2p, zero_sub]
    exact neg_pos.2 (mul_neg_of_pos_of_neg J0 (mul_neg_of_pos_of_neg b0 V2e))
  -- the quadrilateral
  have dA : det3 (x 0 - x 5) (x 6 - x 5) Y * det3 (x 6 - x 5) (x 0 - x 5) (x 3 - x 5) =
      (b * (J + k - 1) + c * h * (1 + l)) * c * (det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3)) ^ 2 := by
    have h05 : x 0 - x 5 = (J - 1) • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) := by
      rw [← sub_sub_sub_cancel_right (x 0) (x 5) (x 3), W.hA]; module
    have h65 : x 6 - x 5 = (-1 : ℝ) • (x 5 - x 3) + (0 : ℝ) • (x 4 - x 3) + (1 : ℝ) • (x 6 - x 3) := by module
    have h35 : x 3 - x 5 = (-1 : ℝ) • (x 5 - x 3) + (0 : ℝ) • (x 4 - x 3) + (0 : ℝ) • (x 6 - x 3) := by module
    rw [h05, h65, h35, hY, det3_comb, det3_comb, ← hl]; ring
  have dpos : 0 < det3 (x 0 - x 5) (x 6 - x 5) Y * det3 (x 6 - x 5) (x 0 - x 5) (x 3 - x 5) := by
    rw [dA]
    have P : 0 < b * (J + k - 1) + c * h * (1 + l) := by
      have y1 : s1 * r ≤ s1 := mul_le_of_le_one_right s10 r1.le
      have j1 : 0 < J + k - 1 + c * s1 := by
        have e : r * (J + k - 1 + c * s1) = (1 - r) * (1 - J) := by linear_combination A1
        exact pos_of_mul_pos_right (e ▸ mul_pos (sub_pos.2 r1) (sub_pos.2 J1)) r0.le
      have j2 : b * s1 < h * (1 + l) := by
        have := mul_lt_mul_of_pos_left H1 h0
        linear_combination hs + this + mul_lt_mul_of_pos_left s01 b0
      linear_combination mul_pos b0 j1 + mul_lt_mul_of_pos_left j2 c0
    exact mul_pos (mul_pos P c0) (sq_pos_of_ne_zero Δ)
  have cl : Y ∈ closure {u' | HasOutline x u' ![5, 0, 6, 3] ∧ 0 ≤ det3 (x 0 - x 5) (x 6 - x 5) u' * det3 (x 6 - x 5) (x 0 - x 5) (x 3 - x 5)} := by
    have T : Tendsto (fun o : ℝ => Y + o • v) (𝓝[>] 0) (𝓝 Y) := by
      have : Continuous fun o : ℝ => Y + o • v := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have dc : ∀ᶠ o in 𝓝[>] (0 : ℝ), 0 < det3 (x 0 - x 5) (x 6 - x 5) (Y + o • v) * det3 (x 6 - x 5) (x 0 - x 5) (x 3 - x 5) := by
      have c' : Continuous fun o : ℝ => det3 (x 0 - x 5) (x 6 - x 5) (Y + o • v) * det3 (x 6 - x 5) (x 0 - x 5) (x 3 - x 5) := by
        unfold det3; fun_prop
      exact nhdsWithin_le_nhds ((c'.tendsto 0).eventually (lt_mem_nhds (by simpa using dpos)))
    have neg : ∀ n : ℝ³, ⟪n, Y⟫ < 0 → ∀ᶠ o in 𝓝[>] (0 : ℝ), ⟪n, Y + o • v⟫ < 0 := fun n hn => by
      filter_upwards [ev_pos (n := -n) (Y := Y) (v := v) (.inl (by rw [inner_neg_left]; exact neg_pos.2 hn))] with o ho
      rw [inner_neg_left] at ho; exact neg_pos.1 ho
    refine mem_closure_of_tendsto T ?_
    filter_upwards [dc, ev_pos (v := v) (.inl s00'), ev_pos (v := v) (s5.lt_or_eq.imp id fun e => ⟨e.symm, t5⟩),
      ev_pos (v := v) (s7.lt_or_eq.imp id fun e => ⟨e.symm, t7⟩), ev_pos (v := v) (.inl s2), neg _ s4, neg _ s9, neg _ s8, neg _ s3, self_mem_nhdsWithin] with o d c0' c5 c7 c2 c4 c9 c8 c3 ho
    refine ⟨?_, d.le⟩
    have u0 : Y + o • v ≠ 0 := by
      intro e; rw [e, inner_zero_right] at c0'; exact lt_irrefl _ c0'
    refine outline_of W u0 ![5, 0, 6, 3] ![0, 5, 7, 2] ![4, 9, 8, 3] (fun j => ?_) (fun j => ?_) (by decide)
    · fin_cases j
      exacts [c0', c5, c7, c2]
    · fin_cases j
      exacts [c4, c9, c8, c3]
  have R := TwoWalls.rows (r := ![5, 0, 6, 3]) hL (by decide) cl
  have R1 : 0 ≤ ⟪Y, x 6 - x 0⟫ := R 2 (by decide) 1 (by decide) 6 0 rfl rfl
  have R2 : 0 ≤ ⟪Y, x 6 - x 3⟫ := R 2 (by decide) 3 (by decide) 6 3 rfl rfl
  -- the ring
  have p1 : 0 < ⟪U 1, x 5 - x 3⟫ := off' W.a1 5 3
  obtain ⟨p1', hp1⟩ : ∃ y, y = ⟪U 1, x 5 - x 3⟫ := ⟨_, rfl⟩
  have P1 : 0 < p1' := hp1 ▸ p1
  obtain ⟨u1, hu1⟩ : ∃ n : ℝ³, n = p1'⁻¹ • U 1 := ⟨_, rfl⟩
  have U1e : ∀ v, ⟪U 1, v⟫ = p1' * ⟪u1, v⟫ := fun v => by rw [hu1, real_inner_smul_left, mul_inv_cancel_left₀ P1.ne']
  have u1p : ⟪u1, x 5 - x 3⟫ = 1 := by rw [hu1, real_inner_smul_left, ← hp1, inv_mul_cancel₀ P1.ne']
  have u1C : ⟪u1, x 2 - x 3⟫ = 1 := by
    have h := on W.a1 2 5 (by decide) (by decide)
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hp1, U1e] at h
    exact mul_left_cancel₀ P1.ne' (by linear_combination h)
  have u1B : ⟪u1, x 1 - x 3⟫ = 1 := by
    have h := on W.a1 1 5 (by decide) (by decide)
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3), ← hp1, U1e] at h
    exact mul_left_cancel₀ P1.ne' (by linear_combination h)
  have hu : b * ⟪u1, x 4 - x 3⟫ = m * ⟪u1, x 6 - x 3⟫ - (a - 1) := by
    have e := (ev u1).1
    rw [u1p, u1C] at e; linear_combination -e
  have hG : i - d * ⟪u1, x 4 - x 3⟫ + f * ⟪u1, x 6 - x 3⟫ = 1 := by
    have e := (ev u1).2.2
    rw [u1p, u1B] at e; linear_combination -e
  have F1 := face125 b0 L0 cj β A1 B1 hu hG
  have eA1 := (ev u1).2.1
  rw [u1p] at eA1
  have F2 := face235 b0 J0 c0 i1 r0 L0 cj A1 B1
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R * r = 1 := ⟨r⁻¹, inv_mul_cancel₀ r0.ne'⟩
  have R1' : 1 < R := by
    refine lt_of_mul_lt_mul_right (a := r) ?_ r0.le
    rw [hR, one_mul]; exact r1
  have Rk : k < R := by
    refine lt_of_mul_lt_mul_right (a := r) ?_ r0.le
    rw [hR]; linarith [mul_nonneg c0.le (mul_nonneg s10 r0.le)]
  have G1 : R * ⟪u1, x 6 - x 3⟫ < ⟪u1, x 0 - x 3⟫ := by
    rw [eA1, mul_one]
    have := mul_lt_mul_of_pos_left F1 (one_pos.trans R1')
    linear_combination this + (J + c * ⟪u1, x 4 - x 3⟫ + k * ⟪u1, x 6 - x 3⟫) * hR
  have G2 : c * m / b + k < R := by
    have : c * m / b < R - k := by
      rw [div_lt_iff₀ b0]
      refine lt_of_mul_lt_mul_right (a := r) ?_ r0.le
      linear_combination F2 - b * hR
    linarith
  have G4 : R * ⟪U 4, x 6 - x 3⟫ < w4 := by
    have e : k * (w4 - R * ⟪U 4, x 6 - x 3⟫) = w4 * (c * (R - s1)) := by
      linear_combination (-R) * U4g + (w4 * R) * A1 - (w4 * (c * s1 + k)) * hR
    have h1 : 0 < c * (R - s1) := mul_pos c0 (sub_pos.2 ((s01.trans s0lt).trans R1'))
    exact sub_pos.1 (pos_of_mul_pos_right (e ▸ mul_pos W4 h1) k0.le)
  have near : ∀ {φ : ℝ → ℝ}, Continuous φ → 0 < φ 0 → ∀ᶠ o in 𝓝[>] (0 : ℝ), 0 < φ o := fun c' h' =>
    nhdsWithin_le_nhds ((c'.tendsto 0).eventually (lt_mem_nhds h'))
  have ee : ∀ᶠ o in 𝓝[>] (0 : ℝ), 0 < o ∧ 0 < R - 1 - o ∧ 0 < R - k - o ∧ 0 < R - (c * m / b + k) - o ∧ 0 < ⟪u1, x 0 - x 3⟫ - (R - o) * ⟪u1, x 6 - x 3⟫ ∧
      0 < w4 - (R - o) * ⟪U 4, x 6 - x 3⟫ := by
    filter_upwards [self_mem_nhdsWithin, near (φ := fun o => R - 1 - o) (by fun_prop) (by linarith), near (φ := fun o => R - k - o) (by fun_prop) (by linarith),
      near (φ := fun o => R - (c * m / b + k) - o) (by fun_prop) (by linarith),
      near (φ := fun o => ⟪u1, x 0 - x 3⟫ - (R - o) * ⟪u1, x 6 - x 3⟫) (by fun_prop) (by simpa using G1),
      near (φ := fun o => w4 - (R - o) * ⟪U 4, x 6 - x 3⟫) (by fun_prop) (by simpa using G4)] with o h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨o, o0, o1, o2, o3, o4, o5⟩ := ee.exists
  obtain ⟨w, hw⟩ : ∃ w : ℝ³, w = (R - o) • (x 6 - x 3) - (x 0 - x 3) := ⟨_, rfl⟩
  have iw : ∀ n : ℝ³, ⟪n, w⟫ = (R - o) * ⟪n, x 6 - x 3⟫ - ⟪n, x 0 - x 3⟫ := fun n => by rw [hw, inner_sub_right, real_inner_smul_right]
  have u0w : ⟪u0, w⟫ = -(o * r) := by
    rw [iw, hr, lv 0 (by decide)]; linear_combination hR
  have v0w : ⟪v0, w⟫ = R - 1 - o := by
    rw [iw, v0g, lw 0 (by decide)]; ring
  have U0w : ⟪U 0, w⟫ < 0 := by
    rw [U0e, u0w]; exact mul_neg_of_pos_of_neg P0 (neg_neg_of_pos (mul_pos o0 r0))
  have U1w : ⟪U 1, w⟫ < 0 := by
    rw [U1e, iw]; exact mul_neg_of_pos_of_neg P1 (by linarith)
  have U2w : ⟪U 2, w⟫ < 0 := by
    have U2A : ⟪U 2, x 0 - x 3⟫ = (c * m / b + k) * ⟪U 2, x 6 - x 3⟫ := by
      have e := (ev (U 2)).2.1
      rw [U2p] at e
      rw [e]; field_simp; linear_combination c * U2m
    have e : ⟪U 2, w⟫ = (R - (c * m / b + k) - o) * ⟪U 2, x 6 - x 3⟫ := by rw [iw, U2A]; ring
    rw [e]; exact mul_neg_of_pos_of_neg o3 U2g
  have U3w : ⟪U 3, w⟫ < 0 := by
    have U3A : ⟪U 3, x 0 - x 3⟫ = k * ⟪U 3, x 6 - x 3⟫ := by
      have e := (ev (U 3)).2.1
      rw [U3p, U3e] at e; linear_combination e
    have e : ⟪U 3, w⟫ = (R - k - o) * ⟪U 3, x 6 - x 3⟫ := by rw [iw, U3A]; ring
    rw [e]; exact mul_neg_of_pos_of_neg o2 U3g
  have U4w : ⟪U 4, w⟫ < 0 := by rw [iw, U4A]; linarith
  have Vg : ∀ {n : ℝ³}, 0 < ⟪n, x 6 - x 3⟫ → ⟪n, x 0 - x 3⟫ ≤ ⟪n, x 6 - x 3⟫ → 0 < ⟪n, w⟫ := fun {n} h1 h2 => by
    rw [iw]
    have := mul_lt_mul_of_pos_right (show 1 < R - o by linarith) h1
    linarith
  have Vz : ∀ {n : ℝ³}, ⟪n, x 6 - x 3⟫ = 0 → ⟪n, x 0 - x 3⟫ < 0 → 0 < ⟪n, w⟫ := fun {n} h1 h2 => by
    rw [iw, h1, mul_zero]; linarith
  have Vle : ∀ {t : Finset (Fin 7)} {n : ℝ³}, IsOuterNormal x t n → 6 ∈ t → ⟪n, x 0 - x 3⟫ ≤ ⟪n, x 6 - x 3⟫ := fun {t n} hn h6 => by
    have : ⟪n, x 0 - x 6⟫ ≤ 0 := by
      by_cases h : (0 : Fin 7) ∈ t
      · exact (on hn 0 6 h h6).le
      · exact (off hn 0 6 h h6).le
    rw [PentagonAlongAnApexEdge.shift _ _ _ (x 3)] at this; linarith
  have V0w : 0 < ⟪V 0, w⟫ := by rw [V0e, v0w]; exact mul_pos Q0 o1
  have V1w : 0 < ⟪V 1, w⟫ := Vg (off' W.b1 6 3) (Vle W.b1 (by decide))
  have V2w : 0 < ⟪V 2, w⟫ := by
    refine Vz V2g ?_
    have : ⟪V 2, x 0 - x 3⟫ < 0 := off W.b2 0 3
    exact this
  have V3w : 0 < ⟪V 3, w⟫ := by
    refine Vz V3g ?_
    have : ⟪V 3, x 0 - x 3⟫ < 0 := off W.b3 0 3
    exact this
  have V4w : 0 < ⟪V 4, w⟫ := Vg (off' W.b4 6 3) (Vle W.b4 (by decide))
  have w0 : w ≠ 0 := by
    intro e; rw [e, inner_zero_right] at V0w; exact lt_irrefl _ V0w
  have ring : HasOutline x w ![0, 1, 2, 3, 4] := by
    refine outline_of W w0 ![0, 1, 2, 3, 4] ![5, 6, 7, 8, 9] ![0, 1, 2, 3, 4] (fun j => ?_) (fun j => ?_) (by decide)
    · fin_cases j
      exacts [V0w, V1w, V2w, V3w, V4w]
    · fin_cases j
      exacts [U0w, U1w, U2w, U3w, U4w]
  -- the five turns
  have inj : Function.Injective (![0, 1, 2, 3, 4] : Fin 5 → Fin 7) := by decide
  obtain ⟨s, hs'⟩ := PentagonOutline.turns_of_outline (k := 4) (by omega) inj ring
  have pos := PairOfOutlines.turn_pos (k := 2) inj hs'
  have eP : x 5 - x 3 = (1 : ℝ) • (x 5 - x 3) + (0 : ℝ) • (x 4 - x 3) + (0 : ℝ) • (x 6 - x 3) := by module
  have a1 := a0.ne'
  have eC : x 2 - x 3 = (1 / a) • (x 5 - x 3) + (-b / a) • (x 4 - x 3) + (m / a) • (x 6 - x 3) := by
    conv_rhs => rw [W.hm]
    match_scalars <;> field_simp <;> ring
  have CD : x 3 - x 2 = (-1 / a) • (x 5 - x 3) + (b / a) • (x 4 - x 3) + (-m / a) • (x 6 - x 3) := by
    rw [← neg_sub, eC]; module
  have DE : x 4 - x 3 = (0 : ℝ) • (x 5 - x 3) + (1 : ℝ) • (x 4 - x 3) + (0 : ℝ) • (x 6 - x 3) := by module
  have EA : x 0 - x 4 = J • (x 5 - x 3) + (c - 1) • (x 4 - x 3) + k • (x 6 - x 3) := by
    rw [← sub_sub_sub_cancel_right (x 0) (x 4) (x 3), W.hA]; module
  have BC : x 2 - x 1 = (1 / a - i) • (x 5 - x 3) + (-b / a + d) • (x 4 - x 3) + (m / a - f) • (x 6 - x 3) := by
    rw [← sub_sub_sub_cancel_right (x 2) (x 1) (x 3), eC, W.hB]; module
  have ew : w = (-J) • (x 5 - x 3) + (-c) • (x 4 - x 3) + (R - o - k) • (x 6 - x 3) := by
    rw [hw, W.hA]; module
  have eY : -Y = (-h) • (x 5 - x 3) + b • (x 4 - x 3) + (-(h * l)) • (x 6 - x 3) := by rw [hY]; module
  obtain ⟨D, hD⟩ : ∃ D, D = det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := ⟨_, rfl⟩
  have tD : det3 (x 3 - x 2) (x 4 - x 3) w = (-(R - o - k + m * J) / a) * D := by
    rw [CD, ew, hD]
    conv_lhs => arg 2; rw [DE]
    rw [det3_comb]; ring
  have κ0 : -(R - o - k + m * J) / a < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (add_pos o2 (mul_pos m0 J0) |>.trans_eq (by ring))) a0
  have ref : 0 < s * ((-(R - o - k + m * J) / a) * D) := tD ▸ pos 2
  have tC : det3 (x 2 - x 1) (x 3 - x 2) (-Y) = (-(b * (1 - h) * (i * m - f) + h * (i * b - d) * (m - l)) / a) * D := by
    rw [BC, CD, eY, det3_comb, hD]; field_simp; ring
  have κC : -(b * (1 - h) * (i * m - f) + h * (i * b - d) * (m - l)) / a ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (add_nonneg ?_ ?_)) a0.le
    · rcases hc with ⟨fi, -⟩ | ⟨-, rfl⟩
      · exact mul_nonneg (mul_nonneg b0.le (sub_nonneg.2 h1)) (sub_nonneg.2 fi)
      · simp
    · exact mul_nonneg (mul_nonneg h0.le (sub_pos.2 di).le) (sub_pos.2 lm).le
  have tD' : det3 (x 3 - x 2) (x 4 - x 3) (-Y) = (-(h * (m - l)) / a) * D := by
    rw [CD, eY, hD]
    conv_lhs => arg 2; rw [DE]
    rw [det3_comb]; ring
  have κD : -(h * (m - l)) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg h0.le (sub_pos.2 lm).le)) a0.le
  have tE : det3 (x 4 - x 3) (x 0 - x 4) (-Y) = 0 * D := by
    rw [EA, eY]
    conv_lhs => arg 1; rw [DE]
    rw [det3_comb, ← hl]; ring
  have wY : ⟪u0, -Y⟫ = -(h * (1 + l * r) - b * (s1 * r)) := by rw [inner_neg_right, u0Y]
  have wY' : ⟪v0, -Y⟫ = -(h * (H + l) - b * s0) := by rw [inner_neg_right, v0Y]
  have df : ∀ (n : ℝ³) (j j' : Fin 7), ⟪n, x j - x j'⟫ = ⟪n, x j - x 3⟫ - ⟪n, x j' - x 3⟫ := fun n j j' => by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  -- the turn at `0`
  have tA : 0 ≤ det3 (x 0 - x 4) (x 1 - x 0) w * det3 (x 0 - x 4) (x 1 - x 0) (-Y) := by
    obtain ⟨n, hn⟩ : ∃ n : ℝ³, n = (1 - s1 * r) • v0 - (1 - s0) • u0 := ⟨_, rfl⟩
    have inn : ∀ z : ℝ³, ⟪n, z⟫ = (1 - s1 * r) * ⟪v0, z⟫ - (1 - s0) * ⟪u0, z⟫ := fun z => by
      rw [hn, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    have n1 : ⟪n, x 0 - x 4⟫ = 0 := by
      rw [inn, df v0 0 4, df u0 0 4, lv 0 (by decide), lw 0 (by decide), ht, hs0]; ring
    have n2 : ⟪n, x 1 - x 0⟫ = 0 := by
      rw [inn, df v0 1 0, df u0 1 0, lv 0 (by decide), lv 1 (by decide), lw 0 (by decide), lw 1 (by decide)]; ring
    have y1 : 0 < 1 - s1 * r := sub_pos.2 (((mul_le_of_le_one_right s10 r1.le).trans_lt s01).trans s0lt)
    refine turn_sign' (N := ⟪n, w⟫) (M := ⟪n, -Y⟫) ?_ ?_ (cramer n1 n2)
    · rw [inn, u0w, v0w]
      have h2 := mul_pos y1 o1
      have h3 := mul_pos (sub_pos.2 s0lt) (mul_pos o0 r0)
      linear_combination h2 + h3
    · rw [inn, wY, wY']; linear_combination RA
  -- the turn at `1`
  have tB : 0 ≤ det3 (x 1 - x 0) (x 2 - x 1) w * det3 (x 1 - x 0) (x 2 - x 1) (-Y) := by
    obtain ⟨n, hn⟩ : ∃ n : ℝ³, n = (a - 1 - (m - b * s1) * r) • v0 - (a - (H - b * s0 + m)) • u0 := ⟨_, rfl⟩
    have inn : ∀ z : ℝ³, ⟪n, z⟫ = (a - 1 - (m - b * s1) * r) * ⟪v0, z⟫ - (a - (H - b * s0 + m)) * ⟪u0, z⟫ := fun z => by
      rw [hn, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    have n1 : ⟪n, x 1 - x 0⟫ = 0 := by
      rw [inn, df v0 1 0, df u0 1 0, lv 0 (by decide), lv 1 (by decide), lw 0 (by decide), lw 1 (by decide)]; ring
    have n2 : ⟪n, x 2 - x 1⟫ = 0 := by
      have h2 : a * ⟪n, x 2 - x 1⟫ = 0 := by
        rw [inn, df v0 2 1, df u0 2 1, lv 1 (by decide), lw 1 (by decide)]
        linear_combination (a - 1 - (m - b * s1) * r) * eC1 - (a - (H - b * s0 + m)) * eC0
      exact (mul_eq_zero.1 h2).resolve_left a1
    refine turn_sign' (N := ⟪n, w⟫) (M := ⟪n, -Y⟫) ?_ ?_ (cramer n1 n2)
    · rw [inn, u0w, v0w]
      have h2 := mul_pos β o1
      have h3 := mul_pos aS (mul_pos o0 r0)
      linear_combination h2 + h3
    · rw [inn, wY, wY']; linear_combination RB
  have turns : ∀ j : Fin 5, 0 ≤ PairOfOutlines.turn x ![0, 1, 2, 3, 4] j w * PairOfOutlines.turn x ![0, 1, 2, 3, 4] j (-Y) := by
    intro j
    fin_cases j
    · exact tB
    · change 0 ≤ det3 (x 2 - x 1) (x 3 - x 2) w * det3 (x 2 - x 1) (x 3 - x 2) (-Y)
      rw [tC]; exact turn_sign (pos 1) ref κ0 κC
    · change 0 ≤ det3 (x 3 - x 2) (x 4 - x 3) w * det3 (x 3 - x 2) (x 4 - x 3) (-Y)
      rw [tD']; exact turn_sign (pos 2) ref κ0 κD
    · change 0 ≤ det3 (x 4 - x 3) (x 0 - x 4) w * det3 (x 4 - x 3) (x 0 - x 4) (-Y)
      rw [tE]; exact turn_sign (pos 3) ref κ0 le_rfl
    · exact tA
  have z0 : -Y ≠ 0 := by
    rw [neg_ne_zero]; intro e; rw [e, inner_zero_right] at s3; exact lt_irrefl _ s3
  have fin := (consecutiveCornersOfAnOutline 7 2 x ![0, 1, 2, 3, 4] inj hL (-Y)).1 w ring turns z0
  rw [inner_neg_right] at fin
  have wy : ⟪w, Y⟫ = ⟪Y, x 6 - x 0⟫ + (R - 1 - o) * ⟪Y, x 6 - x 3⟫ := by
    rw [real_inner_comm, iw, df Y 6 0]; ring
  have := mul_nonneg o1.le R2
  linarith

end SmallApexCoefficient

theorem bipyramidWithSmallCoeffAtApexEdgeLocally : BipyramidWithSmallCoeffAtApexEdgeLocally := by
  intro x U V a b m i d f J c k s1 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 es s10 ss km cj bJ cut A
  by_contra hL
  have W : StoppedWall.Ring x U V a b m i d f J c k :=
    { a0 := a0, a1 := a1, a2 := a2, a3 := a3, a4 := a4, b0 := b0, b1 := b1, b2 := b2, b3 := b3, b4 := b4, hm := hm, hA := hA, hB := hB, c0 := c0, d0 := d0, iJ := iJ, J1 := J1 }
  exact SmallApexCoefficient.core (W.map A) es s10 ss km cj bJ cut hL

end MinimalityExtra
