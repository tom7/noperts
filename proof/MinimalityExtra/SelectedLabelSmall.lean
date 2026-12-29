module

public import MinimalityExtra.EarlyWall
public import MinimalityExtra.StoppedWall
public import MinimalityExtra.CentersOfABipyramid

/-!
# The selected label of a bipyramid over a pentagon with `b J + c ≤ 1`

The solid and the nine numbers are those of `StoppedWall.Ring`. The main theorem is `selected_label_small_isLocallyRupert`: it is
`BipyramidWithAViewBehindAVertexIsLocallyRupert`, with the vertices renamed, so it needs one inequality more than
`b J + c ≤ 1`: the face `015` must be high enough, `d (a - 1) (c f + d k) ≤ (1 - i) b² ((1 - J) f - (1 - i) k)`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.SelectedLabelSmall

open Minimality.TricappedViews (on off off' side)
open CentersOfABipyramid (Cen)
open StoppedWall (Ring)

variable {y : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k s0 s1 H : ℝ}

/-- **If `b k < m (1 - c)` and `b J + c ≤ 1`, there is a view in which the outline is `3 5 0 6`.**

Why: tilt the direction from the vertex `0` to the vertex `4` a little towards the direction from `3` to `4`. -/
private theorem view_around_four (W : Ring y U V a b m i d f J c k) (Jc : b * J + c ≤ 1) (h : b * k < m * (1 - c)) :
    ∃ w, Cen y 3 0 5 6 w := by
  obtain ⟨-, b0, m0, k0, i0, -, -, -⟩ := W.pos
  have J0 : 0 < J := i0.trans W.iJ
  obtain ⟨p, hp⟩ : ∃ p, p = y 5 - y 3 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = y 4 - y 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = y 6 - y 3 := ⟨_, rfl⟩
  have hA : y 0 - y 3 = J • p + c • e + k • g := by rw [hp, he, hg]; exact W.hA
  have hC : p = a • (y 2 - y 3) + b • e - m • g := by rw [hp, he, hg]; exact W.hm
  obtain ⟨q, hq⟩ : ∃ q, q = y 2 - y 3 := ⟨_, rfl⟩
  rw [← hq] at hC
  have d40 : y 4 - y 0 = e - (y 0 - y 3) := by rw [he]; abel
  have n0 : ⟪U 0, y 4 - y 0⟫ < 0 := off W.a0 4 0 (by decide) (by decide)
  have m1 : ⟪V 0, y 4 - y 0⟫ < 0 := off W.b0 4 0 (by decide) (by decide)
  obtain ⟨ε, ε0, q0, q1⟩ : ∃ ε : ℝ, 0 < ε ∧ ⟪U 0, y 4 - y 0⟫ + ε * ⟪U 0, e⟫ < 0 ∧ ⟪V 0, y 4 - y 0⟫ + ε * ⟪V 0, e⟫ < 0 := by
    have ev : ∀ A B : ℝ, A < 0 → ∀ᶠ ε in nhds (0 : ℝ), A + ε * B < 0 := fun A B h =>
      (show Continuous fun ε : ℝ => A + ε * B by fun_prop).continuousAt.eventually_lt_const (by simpa using h)
    have := ((ev _ ⟪U 0, e⟫ n0).and (ev _ ⟪V 0, e⟫ m1)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    obtain ⟨ε, h, h0⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ε, h0, h⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (y 4 - y 0) + ε • e := ⟨_, rfl⟩
  have wc : w = (-J) • p + (1 + ε - c) • e + (-k) • g := by rw [hw, d40, hA]; module
  have ev : ∀ n : ℝ³, ⟪n, w⟫ = -J * ⟪n, p⟫ + (1 + ε - c) * ⟪n, e⟫ - k * ⟪n, g⟫ := fun n => by
    rw [wc]; simp only [inner_add_right, real_inner_smul_right]; ring
  have ev' : ∀ n : ℝ³, ⟪n, w⟫ = ⟪n, y 4 - y 0⟫ + ε * ⟪n, e⟫ := fun n => by rw [hw, inner_add_right, real_inner_smul_right]
  -- the signs of the eight faces
  have s1' : ⟪U 0, w⟫ < 0 := by rw [ev']; exact q0
  have s2 : ⟪V 0, w⟫ < 0 := by rw [ev']; exact q1
  have s3 : 0 < ⟪U 4, w⟫ := by
    have z : ⟪U 4, y 4 - y 0⟫ = 0 := on W.a4 4 0 (by decide) (by decide)
    have : 0 < ⟪U 4, e⟫ := by rw [he]; exact off' W.a4 4 3 (by decide) (by decide)
    rw [ev', z, zero_add]; exact mul_pos ε0 this
  have s4 : 0 < ⟪V 4, w⟫ := by
    have z : ⟪V 4, y 4 - y 0⟫ = 0 := on W.b4 4 0 (by decide) (by decide)
    have : 0 < ⟪V 4, e⟫ := by rw [he]; exact off' W.b4 4 3 (by decide) (by decide)
    rw [ev', z, zero_add]; exact mul_pos ε0 this
  have s5 : 0 < ⟪U 3, w⟫ := by
    have z1 : ⟪U 3, p⟫ = 0 := by rw [hp]; exact on W.a3 5 3 (by decide) (by decide)
    have z2 : ⟪U 3, e⟫ = 0 := by rw [he]; exact on W.a3 4 3 (by decide) (by decide)
    have : ⟪U 3, g⟫ < 0 := by rw [hg]; exact off W.a3 6 3 (by decide) (by decide)
    rw [ev, z1, z2]; linarith [mul_pos k0 (neg_pos.2 this)]
  have s6 : 0 < ⟪V 3, w⟫ := by
    have z1 : ⟪V 3, g⟫ = 0 := by rw [hg]; exact on W.b3 6 3 (by decide) (by decide)
    have z2 : ⟪V 3, e⟫ = 0 := by rw [he]; exact on W.b3 4 3 (by decide) (by decide)
    have : ⟪V 3, p⟫ < 0 := by rw [hp]; exact off W.b3 5 3 (by decide) (by decide)
    rw [ev, z1, z2]; linarith [mul_pos J0 (neg_pos.2 this)]
  have s7 : ⟪U 2, w⟫ < 0 := by
    have z1 : ⟪U 2, p⟫ = 0 := by rw [hp]; exact on W.a2 5 3 (by decide) (by decide)
    have z2 : ⟪U 2, q⟫ = 0 := by rw [hq]; exact on W.a2 2 3 (by decide) (by decide)
    have G : ⟪U 2, g⟫ < 0 := by rw [hg]; exact off W.a2 6 3 (by decide) (by decide)
    have r : b * ⟪U 2, e⟫ = m * ⟪U 2, g⟫ := by
      have := congrArg (⟪U 2, ·⟫) hC
      simp only [inner_add_right, inner_sub_right, real_inner_smul_right] at this
      rw [z1, z2] at this; linarith
    have k1 : b * ⟪U 2, w⟫ = ((1 + ε - c) * m - b * k) * ⟪U 2, g⟫ := by rw [ev, z1]; linear_combination (1 + ε - c) * r
    have k2 : 0 < (1 + ε - c) * m - b * k := by linarith [mul_pos ε0 m0]
    exact neg_of_mul_neg_right (k1 ▸ mul_neg_of_pos_of_neg k2 G) b0.le
  have s8 : ⟪V 2, w⟫ < 0 := by
    have z1 : ⟪V 2, g⟫ = 0 := by rw [hg]; exact on W.b2 6 3 (by decide) (by decide)
    have z2 : ⟪V 2, q⟫ = 0 := by rw [hq]; exact on W.b2 2 3 (by decide) (by decide)
    have E : ⟪V 2, e⟫ < 0 := by rw [he]; exact off W.b2 4 3 (by decide) (by decide)
    have r : ⟪V 2, p⟫ = b * ⟪V 2, e⟫ := by
      have := congrArg (⟪V 2, ·⟫) hC
      simp only [inner_add_right, inner_sub_right, real_inner_smul_right] at this
      rw [z1, z2] at this; linarith
    have k1 : ⟪V 2, w⟫ = (1 + ε - c - b * J) * ⟪V 2, e⟫ := by rw [ev, z1, r]; ring
    exact k1 ▸ mul_neg_of_pos_of_neg (by linarith) E
  have w0 : w ≠ 0 := fun h => by rw [h, inner_zero_right] at s5; exact lt_irrefl _ s5
  exact ⟨w, w0, side W.a3 W.a2 s5 s7 3 5, side W.a4 W.a0 s3 s1' 0 5, side W.b3 W.b2 s6 s8 3 6, side W.b4 W.b0 s4 s2 0 6⟩

/-- The view along the side: the second face is not hidden after the tilt `ρ = max 0 ((b - m - I) / a)`. -/
private theorem tilt {b m J c k F I : ℝ} (J0 : 0 < J) (k0 : 0 < k) (Jc : 1 ≤ J + c) (bc : b * J + c ≤ 1) (km : J * m ≤ k)
    (hF : k * F = 1 - J - c) (hI : J * I = 1 - c - k) : 0 ≤ 1 - b + F * max m (b - I) := by
  have b1 : 0 ≤ 1 - b := nonneg_of_mul_nonneg_right (a := J) (by linarith) J0
  have n : 0 ≤ J + c - 1 := by linarith
  rcases max_cases m (b - I) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · refine nonneg_of_mul_nonneg_right (a := k) ?_ k0
    have e : k * (1 - b + F * m) = k * (1 - b) - (J + c - 1) * m := by linear_combination m * hF
    rw [e]
    have m1 : 0 ≤ (J * (1 - b) - (J + c - 1)) := by linarith
    refine sub_nonneg.2 (le_of_mul_le_mul_left ?_ J0)
    calc J * ((J + c - 1) * m) = (J + c - 1) * (J * m) := by ring
      _ ≤ (J + c - 1) * k := mul_le_mul_of_nonneg_left km n
      _ ≤ (J * (1 - b)) * k := mul_le_mul_of_nonneg_right (by linarith) k0.le
      _ = J * (k * (1 - b)) := by ring
  · refine nonneg_of_mul_nonneg_right (a := J * k) ?_ (mul_pos J0 k0)
    have e : J * k * (1 - b + F * (b - I)) = J * k * (1 - b) - (J + c - 1) * (k - (1 - b * J - c)) := by
      linear_combination (J * b - J * I) * hF - (1 - J - c) * hI
    rw [e]
    refine sub_nonneg.2 ?_
    calc (J + c - 1) * (k - (1 - b * J - c)) ≤ (J + c - 1) * k := mul_le_mul_of_nonneg_left (by linarith) n
      _ ≤ (J * (1 - b)) * k := mul_le_mul_of_nonneg_right (by linarith) k0.le
      _ = J * k * (1 - b) := by ring

/-- `b s1 < f`. -/
private theorem bs_lt_f {b i d f J c k s1 : ℝ} (b0 : 0 < b) (s10 : 0 < s1) (d0 : 0 < d) (iJ : i < J) (J1 : J < 1) (J0 : 0 < J) (Jc : 1 ≤ J + c)
    (bc : b * J + c ≤ 1) (kk : b * J * s1 < k) (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) : b * s1 < f := by
  have b1 : 0 ≤ 1 - b := nonneg_of_mul_nonneg_right (a := J) (by linarith) J0
  have J1' : 0 < 1 - J := sub_pos.2 J1
  have i1 : 0 < 1 - i := by linarith
  have h1 : (1 - J) * b ≤ (1 - i) * (c + b * J) := by
    have h2 : b ≤ c + b * J := by linarith [mul_nonneg b1 J1'.le]
    exact mul_le_mul (by linarith) h2 b0.le i1.le
  refine lt_of_mul_lt_mul_left ?_ J1'.le
  have h3 := mul_le_mul_of_nonneg_left h1 s10.le
  have h4 := mul_lt_mul_of_pos_left kk i1
  have h5 := mul_pos (mul_pos s10 d0) J1'
  linarith

/-- The face `125` is not above the chosen view. -/
private theorem first_side {a b m i d f J c k E G t g s1 h : ℝ} (c0 : 0 < c) (d0 : 0 < d) (f0 : 0 < f) (k0 : 0 < k)
    (L0 : d * m < b * f) (i1 : i < 1) (s11 : s1 < 1) (mb : b * s1 < m) (wide : m - b * s1 < a - 1) (bal : d + 1 < i + f)
    (C : 1 = a + b * E - m * G) (B : i - d * E + f * G = 1) (B0 : i - d * t + f * g = 1) (A0 : J + c * t + k * g = 1)
    (A : J + c * E + k * G < 1) (g0 : 0 < g) (h0 : 0 ≤ h) : E - h - (s1 - h / g) * G ≤ 0 := by
  have Gg : G ≤ g := by
    have e : (G - g) * (c * f + d * k) = d * ((J + c * E + k * G) - 1) := by linear_combination c * B - c * B0 - d * A0
    have n : (G - g) * (c * f + d * k) < 0 := e ▸ mul_neg_of_pos_of_neg d0 (sub_neg.2 A)
    exact (sub_neg.1 (neg_of_mul_neg_left n (add_pos (mul_pos c0 f0) (mul_pos d0 k0)).le)).le
  have Es : E ≤ s1 * G := by
    have e : (E - s1 * G) * (b * f - d * m) = (1 - i) * (m - s1 * b) - (a - 1) * (f - s1 * d) := by
      linear_combination (-(f - s1 * d)) * C + (m - s1 * b) * B
    have h1 : 1 - i ≤ f - s1 * d := by linarith [mul_nonneg (sub_nonneg.2 s11.le) d0.le]
    have h2 : (1 - i) * (m - s1 * b) ≤ (a - 1) * (f - s1 * d) := by
      calc (1 - i) * (m - s1 * b) ≤ (f - s1 * d) * (m - s1 * b) := mul_le_mul_of_nonneg_right h1 (by linarith)
        _ ≤ (f - s1 * d) * (a - 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = (a - 1) * (f - s1 * d) := by ring
    have n : (E - s1 * G) * (b * f - d * m) ≤ 0 := e ▸ sub_nonpos.2 h2
    exact sub_nonpos.1 (nonpos_of_mul_nonpos_left n (sub_pos.2 L0))
  have e : E - h - (s1 - h / g) * G = (E - s1 * G) - h * ((g - G) / g) := by field_simp; ring
  rw [e]
  linarith [mul_nonneg h0 (div_nonneg (sub_nonneg.2 Gg) g0.le)]

/-- The face `126` is not above the chosen view. -/
private theorem second_side {a b m i d f v N t g s1 h : ℝ} (b0 : 0 < b) (b1 : b ≤ 1) (d0 : 0 < d) (di : d < i * b) (s10 : 0 < s1) (s11 : s1 < 1)
    (g0 : 0 < g) (g1 : g < 1) (bf : b * s1 < f) (wide : m - b * s1 < a - 1) (v1 : 1 - f - i * (a - m) < (i * b - d) * s1)
    (C : N = a + b * v - m) (B : i * N - d * v + f = 1) (B0 : i - d * t + f * g = 1) (ts : t = s1 * g) (h0 : 0 ≤ h) (ht : h ≤ t) :
    v - h * N - (s1 - h / g) ≤ 0 := by
  have i0 : 0 < i := pos_of_mul_pos_left (d0.trans di) b0.le
  have t0 : 0 < t := ts ▸ mul_pos s10 g0
  have t1 : t < 1 := by
    rw [ts]
    calc s1 * g ≤ s1 * 1 := mul_le_mul_of_nonneg_left g1.le s10.le
      _ < 1 := by linarith
  have ev : (i * b - d) * v = 1 - f - i * (a - m) := by rw [C] at B; linear_combination B
  have ib : 0 < i * b - d := sub_pos.2 di
  have vs : v < s1 := lt_of_mul_lt_mul_left (ev ▸ v1) ib.le
  have tN : v ≤ t * N := by
    have p : 0 < i - t * d := by
      have h1 : t * d ≤ 1 * d := mul_le_mul_of_nonneg_right t1.le d0.le
      have h2 : i * b ≤ i * 1 := mul_le_mul_of_nonneg_left b1 i0.le
      linarith
    have e : (i * b - d) * (v - t * N) = (1 - f) * (1 - b * t) - (a - m) * (i - t * d) := by rw [C]; linear_combination (1 - b * t) * ev
    have h1 : (1 - b * s1) * (i - t * d) ≤ (a - m) * (i - t * d) := mul_le_mul_of_nonneg_right (by linarith) p.le
    have h2 : (1 - f) * (1 - b * t) - (1 - b * s1) * (i - t * d) = -((1 - g) * (f - b * s1)) := by
      rw [ts] at B0 ⊢
      linear_combination (-(1 - b * s1)) * B0
    have h3 := mul_nonneg (sub_nonneg.2 g1.le) (sub_nonneg.2 bf.le)
    have n : (i * b - d) * (v - t * N) ≤ 0 := by linarith
    exact sub_nonpos.1 (nonpos_of_mul_nonpos_right n ib)
  obtain ⟨l, hl⟩ : ∃ l, l = h / t := ⟨_, rfl⟩
  have l0 : 0 ≤ l := hl ▸ div_nonneg h0 t0.le
  have l1 : l ≤ 1 := hl ▸ (div_le_one t0).2 ht
  have hh : h = l * t := by rw [hl, div_mul_cancel₀ _ t0.ne']
  have hg : h / g = l * s1 := by rw [hh, ts]; field_simp
  have e : v - h * N - (s1 - h / g) = (1 - l) * (v - s1) + l * (v - t * N) := by rw [hg, hh]; ring
  rw [e]
  have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 l1) (sub_neg.2 vs).le
  have h2 := mul_nonpos_of_nonneg_of_nonpos l0 (sub_nonpos.2 tN)
  linarith

/-- **The selected label with `b J + c ≤ 1` and a high face `015`.** Here `s1 g - e` is the direction in the face `015` and
`s0 g - e` the direction in the face `016`, for the vectors `e`, `g` from `3` to `4` and `6`.
Suppose that there is no view in which the outline is `3 5 0 6`. Then the solid is locally Rupert.

Why: by `view_around_four` the last assumption gives `J m ≤ k`. Then
`BipyramidWithAViewBehindAVertexIsLocallyRupert` applies, with the vertices `2 3 4 0 1 6 5` and the two apexes exchanged. Its view
along a side is tilted by `max 0 ((b - m - (1 - c - k) / J) / a)`, and its last view is in the face `015`. -/
theorem selected_label_small_isLocallyRupert (W : Ring y U V a b m i d f J c k)
    (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (s10 : 0 < s1) (s01 : s1 < s0) (s11 : s1 < 1)
    (mb : b * s1 < m) (v1 : 1 - f - i * (a - m) < (i * b - d) * s1) (K : 0 < b * (1 - i) - d * (a - 1))
    (wide : m - b * s1 < a - 1) (bal : d + 1 < i + f) (Jc : 1 ≤ J + c) (bc : b * J + c ≤ 1)
    (high : d * (a - 1) * (c * f + d * k) ≤ (1 - i) * b ^ 2 * ((1 - J) * f - (1 - i) * k))
    (h4 : ¬ ∃ w, Cen y 3 0 5 6 w) (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun j => A (y j)) := by
  obtain ⟨-, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have iJ := W.iJ
  have J0 : 0 < J := i0.trans iJ
  have i1 : i < 1 := iJ.trans J1
  have a1 : 1 < a := by linarith
  have b1 : b ≤ 1 := sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := J) (b := 1 - b) (by linarith) J0)
  have f0 : 0 < f := pos_of_mul_pos_right (lt_trans (mul_pos d0 m0) (sub_pos.1 L0)) b0.le
  -- `J m ≤ k`
  have bk : m * (1 - c) ≤ b * k := not_lt.1 fun h => h4 (view_around_four W bc h)
  have km : J * m ≤ k := by
    refine le_of_mul_le_mul_left ?_ b0
    have := mul_le_mul_of_nonneg_left (show b * J ≤ 1 - c by linarith) m0.le
    linarith
  have bf : b * s1 < f := by
    refine bs_lt_f b0 s10 d0 iJ J1 J0 Jc bc ?_ es
    have := mul_lt_mul_of_pos_left mb J0
    linarith
  obtain ⟨p, hp⟩ : ∃ p, p = y 5 - y 3 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = y 4 - y 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = y 6 - y 3 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = y 2 - y 3 := ⟨_, rfl⟩
  rw [← hp, ← he, ← hg] at Δ
  have hC : p = a • q + b • e - m • g := by rw [hp, he, hg, hq]; exact W.hm
  have hA : y 0 - y 3 = J • p + c • e + k • g := by rw [hp, he, hg]; exact W.hA
  have hB : y 1 - y 3 = i • p - d • e + f • g := by rw [hp, he, hg]; exact W.hB
  have evA : ∀ n : ℝ³, ⟪n, y 0 - y 3⟫ = J * ⟪n, p⟫ + c * ⟪n, e⟫ + k * ⟪n, g⟫ := fun n => by
    rw [hA]; simp only [inner_add_right, real_inner_smul_right]
  have evB : ∀ n : ℝ³, ⟪n, y 1 - y 3⟫ = i * ⟪n, p⟫ - d * ⟪n, e⟫ + f * ⟪n, g⟫ := fun n => by
    rw [hB]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
  have evC : ∀ n : ℝ³, ⟪n, p⟫ = a * ⟪n, q⟫ + b * ⟪n, e⟫ - m * ⟪n, g⟫ := fun n => by
    conv_lhs => rw [hC]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
  -- values of a face, from its vertex `j` with respect to `3`
  have val : ∀ {t : Finset (Fin 7)} {n : ℝ³}, IsOuterNormal y t n → ∀ j l, j ∈ t → l ∈ t → ⟪n, y j - y 3⟫ = ⟪n, y l - y 3⟫ :=
    fun h j l hj hl => by rw [← sub_eq_zero, ← inner_sub_right, sub_sub_sub_cancel_right]; exact on h j l hj hl
  have low : ∀ {t : Finset (Fin 7)} {n : ℝ³}, IsOuterNormal y t n → ∀ j l, j ∉ t → l ∈ t → ⟪n, y j - y 3⟫ < ⟪n, y l - y 3⟫ :=
    fun h j l hj hl => by
      have := off h j l hj hl
      rwa [← sub_neg, ← inner_sub_right, sub_sub_sub_cancel_right]
  -- the face `015`
  obtain ⟨p0, hp0⟩ : ∃ t, t = ⟪U 0, p⟫ := ⟨_, rfl⟩
  have P0 : 0 < p0 := by rw [hp0, hp]; exact off' W.a0 5 3 (by decide) (by decide)
  obtain ⟨t, ht⟩ : ∃ t, ⟪U 0, e⟫ = t * p0 := ⟨_, (div_mul_cancel₀ _ P0.ne').symm⟩
  obtain ⟨g0, hg0⟩ : ∃ t, ⟪U 0, g⟫ = t * p0 := ⟨_, (div_mul_cancel₀ _ P0.ne').symm⟩
  have A0 : J + c * t + k * g0 = 1 := by
    have h : ⟪U 0, y 0 - y 3⟫ = p0 := by rw [hp0, hp]; exact val W.a0 0 5 (by decide) (by decide)
    rw [evA, ← hp0, ht, hg0] at h
    exact mul_right_cancel₀ P0.ne' (by linear_combination h)
  have B0 : i - d * t + f * g0 = 1 := by
    have h : ⟪U 0, y 1 - y 3⟫ = p0 := by rw [hp0, hp]; exact val W.a0 1 5 (by decide) (by decide)
    rw [evB, ← hp0, ht, hg0] at h
    exact mul_right_cancel₀ P0.ne' (by linear_combination h)
  have M0 : 0 < c * f + d * k := add_pos (mul_pos c0 f0) (mul_pos d0 k0)
  have eg : g0 * (c * f + d * k) = c * (1 - i) + d * (1 - J) := by linear_combination d * A0 + c * B0
  have et : t * (c * f + d * k) = (1 - J) * f - (1 - i) * k := by linear_combination f * A0 - k * B0
  have D0 : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 (sub_pos.2 i1)) (mul_pos d0 (sub_pos.2 J1))
  have g00 : 0 < g0 := pos_of_mul_pos_left (b := c * f + d * k) (eg ▸ D0) M0.le
  have ts : t = s1 * g0 := by
    refine mul_right_cancel₀ M0.ne' ?_
    linear_combination et - es - s1 * eg
  have t0 : 0 < t := ts ▸ mul_pos s10 g00
  have g01 : g0 < 1 := by
    have h : ⟪U 0, y 6 - y 3⟫ < p0 := by rw [hp0, hp]; exact low W.a0 6 5 (by decide) (by decide)
    rw [← hg, hg0] at h
    exact lt_of_mul_lt_mul_right (h.trans_eq (one_mul _).symm) P0.le
  -- the face `016`
  obtain ⟨q0, hq0⟩ : ∃ t, t = ⟪V 0, g⟫ := ⟨_, rfl⟩
  have Q0 : 0 < q0 := by rw [hq0, hg]; exact off' W.b0 6 3 (by decide) (by decide)
  obtain ⟨H', hH⟩ : ∃ t, ⟪V 0, p⟫ = t * q0 := ⟨_, (div_mul_cancel₀ _ Q0.ne').symm⟩
  obtain ⟨s', hs'⟩ : ∃ t, ⟪V 0, e⟫ = t * q0 := ⟨_, (div_mul_cancel₀ _ Q0.ne').symm⟩
  have es0 : s' = s0 := by
    have A2 : J * H' + c * s' + k = 1 := by
      have h : ⟪V 0, y 0 - y 3⟫ = q0 := by rw [hq0, hg]; exact val W.b0 0 6 (by decide) (by decide)
      rw [evA, ← hq0, hs', hH] at h
      exact mul_right_cancel₀ Q0.ne' (by linear_combination h)
    have B2 : i * H' - d * s' + f = 1 := by
      have h : ⟪V 0, y 1 - y 3⟫ = q0 := by rw [hq0, hg]; exact val W.b0 1 6 (by decide) (by decide)
      rw [evB, ← hq0, hs', hH] at h
      exact mul_right_cancel₀ Q0.ne' (by linear_combination h)
    have h : (s' - s0) * (J * d + c * i) = 0 := by linear_combination i * A2 - i * e1 - J * B2 + J * e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (add_pos (mul_pos J0 d0) (mul_pos c0 i0)).ne')
  -- the face `125`
  obtain ⟨p1, hp1⟩ : ∃ t, t = ⟪U 1, p⟫ := ⟨_, rfl⟩
  have P1 : 0 < p1 := by rw [hp1, hp]; exact off' W.a1 5 3 (by decide) (by decide)
  obtain ⟨E, hE⟩ : ∃ t, ⟪U 1, e⟫ = t * p1 := ⟨_, (div_mul_cancel₀ _ P1.ne').symm⟩
  obtain ⟨G, hG⟩ : ∃ t, ⟪U 1, g⟫ = t * p1 := ⟨_, (div_mul_cancel₀ _ P1.ne').symm⟩
  have C1 : 1 = a + b * E - m * G := by
    have h : ⟪U 1, q⟫ = p1 := by rw [hp1, hp, hq]; exact val W.a1 2 5 (by decide) (by decide)
    have h' := evC (U 1)
    rw [h, ← hp1, hE, hG] at h'
    exact mul_right_cancel₀ P1.ne' (by linear_combination h')
  have B1 : i - d * E + f * G = 1 := by
    have h : ⟪U 1, y 1 - y 3⟫ = p1 := by rw [hp1, hp]; exact val W.a1 1 5 (by decide) (by decide)
    rw [evB, ← hp1, hE, hG] at h
    exact mul_right_cancel₀ P1.ne' (by linear_combination h)
  have A1 : J + c * E + k * G < 1 := by
    have h : ⟪U 1, y 0 - y 3⟫ < p1 := by rw [hp1, hp]; exact low W.a1 0 5 (by decide) (by decide)
    rw [evA, ← hp1, hE, hG] at h
    exact lt_of_mul_lt_mul_right (by linarith) P1.le
  -- the face `126`
  obtain ⟨q1, hq1⟩ : ∃ t, t = ⟪V 1, g⟫ := ⟨_, rfl⟩
  have Q1 : 0 < q1 := by rw [hq1, hg]; exact off' W.b1 6 3 (by decide) (by decide)
  obtain ⟨N, hN⟩ : ∃ t, ⟪V 1, p⟫ = t * q1 := ⟨_, (div_mul_cancel₀ _ Q1.ne').symm⟩
  obtain ⟨v, hv⟩ : ∃ t, ⟪V 1, e⟫ = t * q1 := ⟨_, (div_mul_cancel₀ _ Q1.ne').symm⟩
  have C3 : N = a + b * v - m := by
    have h : ⟪V 1, q⟫ = q1 := by rw [hq1, hg, hq]; exact val W.b1 2 6 (by decide) (by decide)
    have h' := evC (V 1)
    rw [h, ← hq1, hv, hN] at h'
    exact mul_right_cancel₀ Q1.ne' (by linear_combination h')
  have B3 : i * N - d * v + f = 1 := by
    have h : ⟪V 1, y 1 - y 3⟫ = q1 := by rw [hq1, hg]; exact val W.b1 1 6 (by decide) (by decide)
    rw [evB, ← hq1, hv, hN] at h
    exact mul_right_cancel₀ Q1.ne' (by linear_combination h)
  -- the last view
  have i1' : 0 < 1 - i := sub_pos.2 i1
  obtain ⟨h, hh⟩ : ∃ h, h = d * (a - 1) / ((1 - i) * b ^ 2) := ⟨_, rfl⟩
  have den : 0 < (1 - i) * b ^ 2 := mul_pos i1' (pow_pos b0 2)
  have h0 : 0 ≤ h := hh ▸ div_nonneg (mul_nonneg d0.le (by linarith)) den.le
  have hd : h * ((1 - i) * b ^ 2) = d * (a - 1) := by rw [hh, div_mul_cancel₀ _ den.ne']
  have hb : h * b < 1 := by
    refine lt_of_mul_lt_mul_right ?_ (mul_pos i1' b0).le
    have e : h * b * ((1 - i) * b) = h * ((1 - i) * b ^ 2) := by ring
    rw [e, hd]; linarith
  have ht' : h ≤ t := by
    refine le_of_mul_le_mul_right ?_ (mul_pos den M0)
    have e : t * ((1 - i) * b ^ 2 * (c * f + d * k)) = (1 - i) * b ^ 2 * ((1 - J) * f - (1 - i) * k) := by
      rw [← et]; ring
    have e' : h * ((1 - i) * b ^ 2 * (c * f + d * k)) = d * (a - 1) * (c * f + d * k) := by rw [← hd]; ring
    rw [e, e']; exact high
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = s1 - h / g0 := ⟨_, rfl⟩
  have κ0 : 0 ≤ κ := hκ ▸ sub_nonneg.2 ((div_le_iff₀ g00).2 (ts ▸ ht'))
  -- the tilt of the view along the side
  obtain ⟨F, hF⟩ : ∃ t, k * t = 1 - J - c := ⟨_, mul_div_cancel₀ _ k0.ne'⟩
  obtain ⟨I, hI⟩ : ∃ t, J * t = 1 - c - k := ⟨_, mul_div_cancel₀ _ J0.ne'⟩
  have F0 : F ≤ 0 := nonpos_of_mul_nonpos_right (a := k) (by linarith) k0
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = max 0 ((b - m - I) / a) := ⟨_, rfl⟩
  have a0 : 0 < a := by linarith
  have aρ : m + a * ρ = max m (b - I) := by
    rw [hρ, mul_max_of_nonneg _ _ a0.le, mul_zero, mul_div_cancel₀ _ a0.ne', ← max_add_add_left, add_zero]
    congr 1; ring
  -- the theorem about a view behind a vertex
  have perm : ∀ {s s' : Finset (Fin 7)} {n : ℝ³}, IsOuterNormal y s n → s'.image ![2, 3, 4, 0, 1, 6, 5] = s →
      IsOuterNormal (fun j => y (![2, 3, 4, 0, 1, 6, 5] j)) s' n := by
    intro s s' n hn he' j hj l
    have inj : Function.Injective (![2, 3, 4, 0, 1, 6, 5] : Fin 7 → Fin 7) := by decide
    have mem : ∀ l, (![2, 3, 4, 0, 1, 6, 5] : Fin 7 → Fin 7) l ∈ s ↔ l ∈ s' := fun l => by rw [← he']; exact inj.mem_finset_image
    have := hn _ ((mem j).2 hj) ((![2, 3, 4, 0, 1, 6, 5] : Fin 7 → Fin 7) l)
    simp only [mem] at this
    exact this
  have img : (univ.image fun j => A (y (![2, 3, 4, 0, 1, 6, 5] j))) = univ.image fun j => A (y j) := by
    have h : univ.image (![2, 3, 4, 0, 1, 6, 5] : Fin 7 → Fin 7) = univ := by decide
    conv_rhs => rw [← h, Finset.image_image]
    rfl
  rw [← img]
  refine bipyramidWithAViewBehindAVertexIsLocallyRupert (fun j => y (![2, 3, 4, 0, 1, 6, 5] j)) ![V 2, V 3, V 4, V 0, V 1]
    ![U 2, U 3, U 4, U 0, U 1] s1 a b m i d f h κ ρ
    (perm W.b2 (by decide)) (perm W.b3 (by decide)) (perm W.b4 (by decide)) (perm W.b0 (by decide)) (perm W.b1 (by decide))
    (perm W.a2 (by decide)) (perm W.a3 (by decide)) (perm W.a4 (by decide)) (perm W.a0 (by decide)) (perm W.a1 (by decide))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h0 κ0 ?_ ?_ ?_ ?_ ?_ A
  all_goals
    try simp only [Matrix.cons_val]
  · -- `2`, `3` on one side of the plane of `1`, `5`, `6`
    rw [← hg, ← hp]
    have e3 : det3 (y 0 - y 3) g p = c * det3 e g p := by rw [hA]; simp [det3]; ring
    have e2' : det3 (y 4 - y 3) g p = det3 e g p := by rw [he]
    have D : det3 e g p ≠ 0 := by
      have : det3 e g p = det3 p e g := by simp only [det3]; ring
      rwa [this]
    rw [e2', e3]
    have := mul_pos c0 (mul_self_pos.2 D)
    linarith
  · rw [← hg, ← hp]
    have e4 : det3 (y 1 - y 3) g p = -(d * det3 e g p) := by rw [hB]; simp [det3]; ring
    have e2' : det3 (y 4 - y 3) g p = det3 e g p := by rw [he]
    have D : det3 e g p ≠ 0 := by
      have : det3 e g p = det3 p e g := by simp only [det3]; ring
      rwa [this]
    rw [e2', e4]
    have := mul_pos d0 (mul_self_pos.2 D)
    linarith
  · -- the wall
    rw [← hg, ← he, inner_sub_right, real_inner_smul_right, ht, hg0, ts]; ring
  · rw [← hg, ← he, inner_sub_right, real_inner_smul_right, hs', ← hq0, es0]
    have := mul_pos (sub_pos.2 s01) Q0
    linarith
  · rw [← hg, ← he]
    have z1 : ⟪U 2, p⟫ = 0 := by rw [hp]; exact on W.a2 5 3 (by decide) (by decide)
    have z2 : ⟪U 2, q⟫ = 0 := by rw [hq]; exact on W.a2 2 3 (by decide) (by decide)
    have G2 : ⟪U 2, g⟫ < 0 := by rw [hg]; exact off W.a2 6 3 (by decide) (by decide)
    have r := evC (U 2)
    rw [z1, z2] at r
    have e : b * ⟪U 2, s1 • g - e⟫ = (b * s1 - m) * ⟪U 2, g⟫ := by
      rw [inner_sub_right, real_inner_smul_right]; linear_combination r
    exact pos_of_mul_pos_right (e ▸ mul_pos_of_neg_of_neg (sub_neg.2 mb) G2) b0.le
  · have e : y 3 - y 6 = -g := by rw [hg]; abel
    rw [e, inner_neg_right, hg0]
    exact neg_neg_of_pos (mul_pos g00 P0)
  · -- the coordinates
    rw [← hp, ← hq, ← he, ← hg]; exact hC
  · rw [← hp, ← he, ← hg]; exact hB
  · exact hρ ▸ le_max_left _ _
  · -- the view along the side
    rw [← hq, ← hg]
    right
    have V4e : 0 < ⟪V 4, e⟫ := by rw [he]; exact off' W.b4 4 3 (by decide) (by decide)
    have U4e : 0 < ⟪U 4, e⟫ := by rw [he]; exact off' W.a4 4 3 (by decide) (by decide)
    have V4g : ⟪V 4, g⟫ = ⟪V 4, e⟫ := by rw [hg, he]; exact val W.b4 6 4 (by decide) (by decide)
    have V40 : ⟪V 4, y 0 - y 3⟫ = ⟪V 4, e⟫ := by rw [he]; exact val W.b4 0 4 (by decide) (by decide)
    have U4p : ⟪U 4, p⟫ = ⟪U 4, e⟫ := by rw [hp, he]; exact val W.a4 5 4 (by decide) (by decide)
    have U40 : ⟪U 4, y 0 - y 3⟫ = ⟪U 4, e⟫ := by rw [he]; exact val W.a4 0 4 (by decide) (by decide)
    have V4p : ⟪V 4, p⟫ = I * ⟪V 4, e⟫ := by
      rw [evA, V4g] at V40
      exact mul_left_cancel₀ J0.ne' (by linear_combination V40 - ⟪V 4, e⟫ * hI)
    have U4g : ⟪U 4, g⟫ = F * ⟪U 4, e⟫ := by
      rw [evA, U4p] at U40
      exact mul_left_cancel₀ k0.ne' (by linear_combination U40 - ⟪U 4, e⟫ * hF)
    refine ⟨?_, ?_, ?_⟩
    · have r := evC (V 4)
      rw [V4p, V4g] at r
      have e' : a * ⟪V 4, q + ρ • g⟫ = (I - b + (m + a * ρ)) * ⟪V 4, e⟫ := by
        rw [inner_add_right, real_inner_smul_right, V4g]; linear_combination -r
      refine nonneg_of_mul_nonneg_right (a := a) (e' ▸ mul_nonneg ?_ V4e.le) a0
      rw [aρ]; linarith [le_max_right m (b - I)]
    · have r := evC (U 4)
      rw [U4p, U4g] at r
      have e' : a * ⟪U 4, q + ρ • g⟫ = (1 - b + F * (m + a * ρ)) * ⟪U 4, e⟫ := by
        rw [inner_add_right, real_inner_smul_right, U4g]; linear_combination -r
      refine nonneg_of_mul_nonneg_right (a := a) (e' ▸ mul_nonneg ?_ U4e.le) a0
      rw [aρ]; exact tilt J0 k0 Jc bc km hF hI
    · have q' : q = (1 / a) • p + (-(b / a)) • e + (m / a) • g := by
        refine smul_right_injective ℝ³ a0.ne' ?_
        change a • q = a • _
        rw [hC]; match_scalars <;> field_simp <;> ring
      have n3 : y 3 - y 2 = -q := by rw [hq]; abel
      have n4 : y 4 - y 2 = e - q := by rw [he, hq]; abel
      have n6 : y 6 - y 2 = g - q := by rw [hg, hq]; abel
      have n5 : y 5 - y 2 = p - q := by rw [hp, hq]; abel
      have d1 : det3 (y 3 - y 2) (y 6 - y 2) (y 5 - y 2) = (b / a) * det3 p e g := by
        rw [n3, n6, n5, q']; simp [det3]; ring
      have d2 : det3 (y 4 - y 2) (y 6 - y 2) (y 5 - y 2) = ((a + b - 1 - m) / a) * det3 p e g := by
        rw [n4, n6, n5, q']; simp [det3]; field_simp; ring
      rw [d1, d2]
      have m1 : 0 < a + b - 1 - m := by
        have := mul_le_mul_of_nonneg_left s11.le b0.le
        linarith
      have := mul_pos (mul_pos (div_pos b0 a0) (div_pos m1 a0)) (mul_self_pos.2 Δ)
      linarith
  · -- the face `236` in the last view
    rw [← he, ← hp, ← hg]
    have z1 : ⟪V 2, g⟫ = 0 := by rw [hg]; exact on W.b2 6 3 (by decide) (by decide)
    have z2 : ⟪V 2, q⟫ = 0 := by rw [hq]; exact on W.b2 2 3 (by decide) (by decide)
    have E2 : ⟪V 2, e⟫ < 0 := by rw [he]; exact off W.b2 4 3 (by decide) (by decide)
    have r := evC (V 2)
    rw [z1, z2] at r
    have e' : ⟪V 2, e - h • p - κ • g⟫ = (1 - h * b) * ⟪V 2, e⟫ := by
      simp only [inner_sub_right, real_inner_smul_right]; rw [z1, r]; ring
    exact e' ▸ mul_neg_of_pos_of_neg (sub_pos.2 hb) E2
  · -- `126`
    rw [← he, ← hp, ← hg]
    have e' : ⟪V 1, e - h • p - κ • g⟫ = (v - h * N - (s1 - h / g0)) * q1 := by
      simp only [inner_sub_right, real_inner_smul_right]; rw [hv, hN, ← hq1, hκ]; ring
    rw [e']
    exact mul_nonpos_of_nonpos_of_nonneg (second_side b0 b1 d0 di s10 s11 g00 g01 bf wide v1 C3 B3 B0 ts h0 ht') Q1.le
  · -- `125`
    rw [← he, ← hp, ← hg]
    have e' : ⟪U 1, e - h • p - κ • g⟫ = (E - h - (s1 - h / g0) * G) * p1 := by
      simp only [inner_sub_right, real_inner_smul_right]; rw [hE, ← hp1, hG, hκ]; ring
    rw [e']
    exact mul_nonpos_of_nonpos_of_nonneg
      (first_side c0 d0 f0 k0 (sub_pos.1 L0) i1 s11 mb wide bal C1 B1 B0 A0 A1 g00 h0) P1.le
  · -- `015`
    rw [← he, ← hp, ← hg]
    have e' : ⟪U 0, e - h • p - κ • g⟫ = 0 := by
      simp only [inner_sub_right, real_inner_smul_right]; rw [ht, ← hp0, hg0, hκ, ts]; field_simp; ring
    rw [e']
  · exact le_of_eq (by linear_combination -hd)

/-- The inequalities of `selected_label_small_isLocallyRupert` can hold together. -/
example : ∃ a b m i d f J c k s0 s1 H : ℝ, J * H + c * s0 + k = 1 ∧ i * H - d * s0 + f = 1 ∧
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k ∧ 0 < s1 ∧ s1 < s0 ∧ s1 < 1 ∧ b * s1 < m ∧
    1 - f - i * (a - m) < (i * b - d) * s1 ∧ 0 < b * (1 - i) - d * (a - 1) ∧ m - b * s1 < a - 1 ∧ d + 1 < i + f ∧ 1 ≤ J + c ∧
    b * J + c ≤ 1 ∧ d * (a - 1) * (c * f + d * k) ≤ (1 - i) * b ^ 2 * ((1 - J) * f - (1 - i) * k) := by
  refine ⟨5 / 4, 5 / 8, 1 / 4, 3 / 8, 1 / 8, 11 / 8, 1 / 2, 1 / 2, 7 / 8, 15 / 16, 3 / 8, -11 / 16, ?_⟩
  norm_num

/-- info: 'MinimalityExtra.SelectedLabelSmall.selected_label_small_isLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selected_label_small_isLocallyRupert

end MinimalityExtra.SelectedLabelSmall
