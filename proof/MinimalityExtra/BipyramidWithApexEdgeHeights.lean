module

public import MinimalityExtra
public import MinimalityExtra.ApexEdgeHeights
public import MinimalityExtra.HeightsInAFacePlane
public import MinimalityExtra.BipyramidWithAPentagonView
public import MinimalityExtra.BipyramidWithASecondPentagonView

/-!
# A bipyramid over a pentagon: the heights at the apex edges `35` and `36`

The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices `P`, `Q`. With `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`.

- `wall`, `ceiling`: the height of `E` along `DQ` is at most a number `U`, from the view `e - t p - (s₀ - H t) g` with the outline `0 5 3 6`.
- `ridge`: the row of the view `e - t p - (s₁ - R t) g` with the outline `1 5 3 6`.
- `apex`: the comparison of the heights in the view along `DP`.
- `tilted`, and its case `y = 0`, `u = s₀`, which is `ringEdge`.
- `bipyramidWithALowCeilingAtAnApexEdgeIsLocallyRupert`, `bipyramidWithTheHeightsOfBothApexEdgesIsLocallyRupert`,
  `bipyramidWithAHeightAtAnApexEdgeAndAViewTiltedFromARingEdgeIsLocallyRupert`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace ApexEdges

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring outline_of ringFaces)
open SweepThroughAFace (view small view_pos view_neg ne_zero_of_pos inner_view)
open SweepThroughAFace (ValuesAnyG)
open BipyramidOutlineRows (form row_lim back faces)
open PentagonView (rows_bpeq)
open SecondPentagonView (rows_bpdq)
open ApexEdgeHeights (Numbers heights)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 R G N : ℝ}

/-- The values of the normals. -/
theorem values (W : Ring x U V a b m i d f J c k) (Lb : Numbers a b m i d f J c k H s0 s1) (hR : (1 - i) * R = f - d * s1)
    (hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1)) (hN : N * (i * b - d) = b * (1 - f) + d * (m - a)) : 1 < R ∧ ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N ∧ H < 1 := by
  obtain ⟨R1, Vs, -⟩ := faces W Lb.es hR Lb.e2 Lb.e1 hG hN
  have J0 : 0 < J := W.pos.2.2.2.2.1.trans W.iJ
  refine ⟨R1, Vs, ?_⟩
  have h : J * (R - 1) < J * (R - H) := by
    rw [Vs.HR]
    linarith [mul_pos W.c0 (sub_pos.2 Vs.ss), mul_pos (sub_pos.2 W.J1) (sub_pos.2 R1)]
  linarith [lt_of_mul_lt_mul_left h J0.le]

theorem letters (W : Ring x U V a b m i d f J c k) : ∃ R G N : ℝ, (1 - i) * R = f - d * s1 ∧
    G * (b * f - d * m) = b * (1 - i) - d * (a - 1) ∧ N * (i * b - d) = b * (1 - f) + d * (m - a) := by
  obtain ⟨-, -, -, -, -, di, L0, -⟩ := W.pos
  have j0 : (1 - i) ≠ 0 := (sub_pos.2 (W.iJ.trans W.J1)).ne'
  exact ⟨(f - d * s1) / (1 - i), (b * (1 - i) - d * (a - 1)) / (b * f - d * m), (b * (1 - f) + d * (m - a)) / (i * b - d),
    mul_div_cancel₀ _ j0, div_mul_cancel₀ _ L0.ne', div_mul_cancel₀ _ (sub_pos.2 di).ne'⟩

/-- The view `e - t p - (s₀ - H t) g`, a limit of views with the outline `0 5 3 6`: the edge `30` is in front of `56`. -/
theorem wall (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (R1 : 1 < R) {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1) (bt : b * t ≤ 1) (Ht : H * t ≤ s0) (zr : b * (s0 - H * t) < m)
    (It : (1 - c - k) / J * t + (s0 - H * t) < 1) (Jc : 1 ≤ J + c) :
    0 ≤ ⟪view x (-t) 1 (-(s0 - H * t)), view x 0 0 (-1)⟫ := by
  obtain ⟨-, b0, -, k0, -, -, -, -⟩ := W.pos
  have ss := Vs.ss
  have F0 : (1 - J - c) / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) k0.le
  have zr' : s0 - H * t < m / b := by rw [lt_div_iff₀' b0]; exact zr
  have tb : t ≤ 1 / b := by rw [le_div_iff₀' b0]; exact bt
  obtain ⟨h, hh⟩ : ∃ h, h = |H| + |R| + 1 := ⟨_, rfl⟩
  have hH : 0 < H + h := by
    have := neg_abs_le H
    linarith [abs_nonneg R]
  have Rh : R < h := by
    have := le_abs_self R
    linarith [abs_nonneg H]
  have h0 : 0 < h := by rw [hh]; positivity
  have z00 : 0 ≤ s0 - H * t := sub_nonneg.2 Ht
  have key := row_lim (r := ![0, 5, 3, 6]) (by decide) hL ![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] (fun j => ?_)
    (u0 := fun ε => -(t - ε)) (u1 := fun _ => 1) (u2 := fun ε => -(s0 - H * t + h * ε)) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 1
    (by simp [form]) (z0 := 0) (z1 := 0) (z2 := -1) (fun j => ?_)
  · simpa using key
  · fin_cases j <;> simp [view, W.hA]
  · have p0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < t - ε := small (by fun_prop) (by simpa using t0)
    have p2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(-(m / b) * 1 - (-(s0 - H * t + h * ε))) := small (by fun_prop) (by simp; linarith)
    have p9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 - c - k) / J * -(t - ε) + 1 + (-(s0 - H * t + h * ε)) := small (by fun_prop) (by simp; linarith)
    filter_upwards [p0, p2, p9, self_mem_nhdsWithin] with ε q0 q2 q9 (ε0 : 0 < ε)
    have hε := mul_pos h0 ε0
    have vg : 0 < -(-(s0 - H * t + h * ε)) := by linarith
    have u4 : 0 < -(t - ε) + 1 + (1 - J - c) / k * (-(s0 - H * t + h * ε)) := by
      have := mul_nonneg_of_nonpos_of_nonpos F0 (show -(s0 - H * t + h * ε) ≤ 0 by linarith)
      linarith
    have u0 : R * -(t - ε) + s1 * 1 + (-(s0 - H * t + h * ε)) < 0 := by
      have H1 : H < R := by
        have J0 : 0 < J := W.pos.2.2.2.2.1.trans W.iJ
        have h : 0 < J * (R - H) := by
          rw [Vs.HR]
          linarith [mul_pos W.c0 (sub_pos.2 ss)]
        exact sub_pos.1 (pos_of_mul_pos_right h J0.le)
      have v : 0 < H * ε + h * ε := by
        have := mul_pos hH ε0
        linarith
      have := mul_pos (sub_pos.2 H1) q0
      have := mul_pos (sub_pos.2 (H1.trans Rh)) ε0
      have := ss
      linarith
    have v0 : H * -(t - ε) + s0 * 1 + (-(s0 - H * t + h * ε)) < 0 := by
      have H1 : H < R := by
        have J0 : 0 < J := W.pos.2.2.2.2.1.trans W.iJ
        have h : 0 < J * (R - H) := by
          rw [Vs.HR]
          linarith [mul_pos W.c0 (sub_pos.2 ss)]
        exact sub_pos.1 (pos_of_mul_pos_right h J0.le)
      have := mul_pos (sub_pos.2 (H1.trans Rh)) ε0
      linarith
    have v2 : -(-(t - ε)) - 1 / b < 0 := by linarith
    have P3 := view_pos Vs.u3 (vp := -(t - ε)) (ve := 1) (vg := -(s0 - H * t + h * ε)) vg
    refine outline_of W (ne_zero_of_pos P3) _ ![4, 3, 8, 9] ![0, 2, 7, 5] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [view_pos Vs.u4 u4, P3, view_pos Vs.v3 (by linarith), view_pos Vs.v4 q9]
    · fin_cases j
      exacts [view_neg Vs.u0 u0, view_neg Vs.u2 (by linarith), view_neg Vs.v2 v2, view_neg Vs.v0 v0]
  · have := W.c0
    have := W.J1
    fin_cases j <;> simp [form] <;> nlinarith

/-- A ceiling bounds the height `S` of `4`. -/
theorem ceiling (W : Ring x U V a b m i d f J c k) (Lb : Numbers a b m i d f J c k H s0 s1) (hL : ¬ IsLocallyRupert (univ.image x)) {u X Z S : ℝ}
    (C : CeilingAtAnApexEdge a b m J c k H s0 u)
    (hX : ⟪x 5 - x 3, x 6 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫) (hZ : ⟪x 2 - x 3, x 6 - x 3⟫ = Z * ⟪x 6 - x 3, x 6 - x 3⟫) (hS : ⟪x 4 - x 3, x 6 - x 3⟫ = S * ⟪x 6 - x 3, x 6 - x 3⟫) :
    S ≤ u := by
  obtain ⟨-, aX, -, -, -, Ss, -⟩ := heights W Lb hL hX hZ hS
  rcases C with h | ⟨t, t0, t1, bt, Ht, zr, It, Jc, a1, hu⟩
  · exact Ss.trans h
  have b0 := W.pos.2.1
  have G0 : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := by
    refine real_inner_self_pos.2 fun h => W.pos.2.2.2.2.2.2.2 ?_
    rw [h]; simp [det3]
  obtain ⟨R, G, N, hR, hG, hN⟩ := letters (s1 := s1) W
  obtain ⟨R1, Vs, -⟩ := values W Lb hR hG hN
  have row := wall W hL Vs R1 t0 t1 bt Ht zr It Jc
  have e : ⟪view x (-t) 1 (-(s0 - H * t)), view x 0 0 (-1)⟫ = (t * X + (s0 - H * t) - S) * ⟪x 6 - x 3, x 6 - x 3⟫ := by
    simp only [view, inner_add_left, real_inner_smul_left, real_inner_smul_right, zero_smul, zero_add]
    rw [hX, hS]; ring
  rw [e] at row
  have h1 := nonneg_of_mul_nonneg_left row G0
  have h2 := mul_le_mul_of_nonneg_left (show S - (s0 - H * t) ≤ t * X by linarith) (sub_nonneg.2 a1)
  have h3 := mul_le_mul_of_nonneg_left aX t0.le
  have pos : 0 < a - 1 + b * t := add_pos_of_nonneg_of_pos (sub_nonneg.2 a1) (mul_pos b0 t0)
  refine le_of_mul_le_mul_left ?_ pos
  linarith

/-- The view `e - t p - (s₁ - R t) g` of the face `015`, a limit of views with the outline `1 5 3 6`: `5` is not below `3`. -/
theorem ridge (W : Ring x U V a b m i d f J c k) (Lb : Numbers a b m i d f J c k H s0 s1) (hL : ¬ IsLocallyRupert (univ.image x))
    (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N) (R1 : 1 < R) (H1 : H < 1) {t : ℝ} (t0 : 0 < t) (bt : b * t ≤ 1) (Rt : R * t ≤ s1)
    (u0 : (m * G + 1 - a) / b < G * s1) (ut : (m * G + 1 - a) / b - t < G * (s1 - R * t))
    (v0 : (N + m - a) / b < s1) (vt : (N + m - a) / b - N * t ≤ s1 - R * t) :
    0 ≤ ⟪view x (-t) 1 (-(s1 - R * t)), view x 1 0 0⟫ := by
  have b0 := W.pos.2.1
  have mb := Lb.mb
  have c : Continuous fun y : ℝ => ⟪view x (-y) 1 (-(s1 - R * y)), view x 1 0 0⟫ := by unfold view; fun_prop
  refine ge_of_tendsto (x := 𝓝[<] t) (c.continuousWithinAt.tendsto) ?_
  filter_upwards [Ioo_mem_nhdsLT t0] with y ⟨y0, yt⟩
  have l : 0 < 1 - y / t := sub_pos.2 ((div_lt_one t0).2 yt)
  have l' : 0 ≤ y / t := div_nonneg y0.le t0.le
  have ey : y / t * t = y := div_mul_cancel₀ _ t0.ne'
  have yR : R * y < s1 := lt_of_lt_of_le (mul_lt_mul_of_pos_left yt (one_pos.trans R1)) Rt
  have yb : y < 1 / b := by
    rw [lt_div_iff₀' b0]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left yt b0) bt
  have zr : s1 - R * y < m / b := by
    rw [lt_div_iff₀' b0]
    have := mul_nonneg b0.le (mul_nonneg (one_pos.trans R1).le y0.le)
    linarith
  refine rows_bpdq W hL Vs R1 H1 y0.le yb zr (sub_pos.2 yR) ?_ ?_ (fun j => by
    have := W.d0
    fin_cases j <;> simp [form] <;> linarith)
  · have h1 := mul_lt_mul_of_pos_left u0 l
    have h2 := mul_le_mul_of_nonneg_left ut.le l'
    linear_combination h1 + h2 + (1 - G * R) * ey
  · have h1 := mul_lt_mul_of_pos_left v0 l
    have h2 := mul_le_mul_of_nonneg_left vt l'
    linear_combination h1 + h2 + (N - R) * ey

/-- The view along the edge `35`: `2` is not below `6`. -/
theorem apex (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (v3 : 0 < ⟪V 0, x 5 - x 3⟫) (v4 : 0 < ⟪V 1, x 5 - x 3⟫)
    (ep : 0 < ⟪x 4 - x 3, x 5 - x 3⟫) :
    b * ⟪x 4 - x 3, x 5 - x 3⟫ + (a - m) * ⟪x 5 - x 3, x 6 - x 3⟫ ≤ ⟪x 5 - x 3, x 5 - x 3⟫ := by
  have a0 := W.pos.1
  obtain ⟨y, hy⟩ : ∃ y : Fin 7 → ℝ³, y = x ∘ ![2, 3, 4, 0, 1, 5, 6] := ⟨_, rfl⟩
  have img : univ.image y = univ.image x := by
    have h : univ.image (![2, 3, 4, 0, 1, 5, 6] : Fin 7 → Fin 7) = univ := by decide
    rw [hy, ← Finset.image_image, h]
  have perm : ∀ {t t' : Finset (Fin 7)} {n}, IsOuterNormal x t n → t'.image (![2, 3, 4, 0, 1, 5, 6] : Fin 7 → Fin 7) = t → IsOuterNormal y t' n := by
    intro t t' n h e j hj l
    have inj : Function.Injective (![2, 3, 4, 0, 1, 5, 6] : Fin 7 → Fin 7) := by decide
    have mem : ∀ l, (![2, 3, 4, 0, 1, 5, 6] : Fin 7 → Fin 7) l ∈ t ↔ l ∈ t' := fun l => by rw [← e]; exact inj.mem_finset_image
    have := h _ ((mem j).2 hj) ((![2, 3, 4, 0, 1, 5, 6] : Fin 7 → Fin 7) l)
    simp only [mem] at this
    rw [hy]; exact this
  have y0 : y 0 = x 2 := by rw [hy]; rfl
  have y1 : y 1 = x 3 := by rw [hy]; rfl
  have y2 : y 2 = x 4 := by rw [hy]; rfl
  have y5 : y 5 = x 5 := by rw [hy]; rfl
  have y6 : y 6 = x 6 := by rw [hy]; rfl
  have neg : ∀ n : ℝ³, 0 < ⟪n, x 5 - x 3⟫ → ⟪n, y 1 - y 5⟫ < 0 := fun n h => by
    rw [y1, y5, ← neg_sub, inner_neg_right]; exact neg_neg_of_pos h
  have key := heightsInTheViewAlongAnApexEdge y ![U 2, U 3, U 4, U 0, U 1] ![V 2, V 3, V 4, V 0, V 1]
    (perm W.a2 (by decide)) (perm W.a3 (by decide)) (perm W.a4 (by decide)) (perm W.a0 (by decide)) (perm W.a1 (by decide))
    (perm W.b2 (by decide)) (perm W.b3 (by decide)) (perm W.b4 (by decide)) (perm W.b0 (by decide)) (perm W.b1 (by decide))
    (neg _ v3) (neg _ v4) (LinearEquiv.refl ℝ ℝ³) (by simpa only [LinearEquiv.refl_apply, img] using hL)
    (by simpa only [LinearEquiv.refl_apply, y1, y2, y5] using ep)
  simp only [LinearEquiv.refl_apply, y0, y1, y5, y6] at key
  have e : x 2 - x 6 = (x 2 - x 3) - (x 6 - x 3) := by abel
  have h := key.2
  rw [e, back W, inner_sub_left] at h
  simp only [view, inner_add_left, real_inner_smul_left] at h
  rw [real_inner_comm (x 5 - x 3) (x 6 - x 3)] at h
  have h' := mul_nonneg a0.le h
  field_simp at h'
  linarith

theorem lowCeiling (W : Ring x U V a b m i d f J c k) (Lb : Numbers a b m i d f J c k H s0 s1) {u : ℝ} (C : CeilingAtAnApexEdge a b m J c k H s0 u) (us : u < s1) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  have G0 : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := by
    refine real_inner_self_pos.2 fun h => W.pos.2.2.2.2.2.2.2 ?_
    rw [h]; simp [det3]
  have co : ∀ v : ℝ³, ∃ X : ℝ, ⟪v, x 6 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫ := fun v => ⟨_, (div_mul_cancel₀ _ G0.ne').symm⟩
  obtain ⟨X, hX⟩ := co (x 5 - x 3)
  obtain ⟨Z, hZ⟩ := co (x 2 - x 3)
  obtain ⟨S, hS⟩ := co (x 4 - x 3)
  have h1 := ceiling W Lb hL C hX hZ hS
  have h2 := (heights W Lb hL hX hZ hS).2.2.2.2.1
  linarith

theorem bothEdges (W : Ring x U V a b m i d f J c k) (Lb : Numbers a b m i d f J c k H s0 s1) {u : ℝ}
    (hN : N * (i * b - d) = b * (1 - f) + d * (m - a)) (N0 : 0 < N) (hR : (1 - i) * R = f - d * s1) (C : CeilingAtAnApexEdge a b m J c k H s0 u)
    (h : (b * s1 < R ∧ (R - b * s1) * u < (a - m) * s1) ∨ (R ≤ b * s1 ∧ R - b * s1 < a - m)) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have s10 := Lb.s10
  have mb := Lb.mb
  have G0 : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := by
    refine real_inner_self_pos.2 fun h => Δ ?_
    rw [h]; simp [det3]
  have co : ∀ v : ℝ³, ∃ X : ℝ, ⟪v, x 6 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫ := fun v => ⟨_, (div_mul_cancel₀ _ G0.ne').symm⟩
  obtain ⟨X, hX⟩ := co (x 5 - x 3)
  obtain ⟨Z, hZ⟩ := co (x 2 - x 3)
  obtain ⟨S, hS⟩ := co (x 4 - x 3)
  obtain ⟨X0, -, -, -, s1S, -, MS⟩ := heights W Lb hL hX hZ hS
  have Su := ceiling W Lb hL C hX hZ hS
  obtain ⟨G, hG⟩ : ∃ G, G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := ⟨_, div_mul_cancel₀ _ L0.ne'⟩
  obtain ⟨R1, Vs, H1⟩ := values W Lb hR hG hN
  have R0 : 0 < R := one_pos.trans R1
  have G1 := Vs.G1
  have Gp : 0 < G := pos_of_mul_pos_left (hG ▸ Lb.K) L0.le
  have am : R - b * s1 < a - m := by
    rcases h with ⟨hb, h⟩ | ⟨-, h⟩
    · have h1 := mul_le_mul_of_nonneg_left (s1S.trans Su) (sub_pos.2 hb).le
      exact lt_of_mul_lt_mul_right (h1.trans_lt h) s10.le
    · exact h
  have vs : (N + m - a) / b < s1 := by
    have e : (i * b - d) * ((N + m - a) / b) = 1 - f - i * (a - m) := by
      field_simp
      linear_combination hN
    exact lt_of_mul_lt_mul_left (e ▸ Lb.v1) (sub_pos.2 di).le
  have us : (m * G + 1 - a) / b < G * s1 := by
    rw [div_lt_iff₀ b0]
    have := mul_le_of_le_one_left (sub_pos.2 mb).le G1.le
    linarith
  have row : ∀ t : ℝ, 0 < t → b * t ≤ 1 → R * t ≤ s1 → (m * G + 1 - a) / b - t < G * (s1 - R * t) → (N + m - a) / b - N * t ≤ s1 - R * t →
      t * ⟪x 5 - x 3, x 5 - x 3⟫ + (s1 - R * t) * ⟪x 5 - x 3, x 6 - x 3⟫ ≤ ⟪x 4 - x 3, x 5 - x 3⟫ := by
    intro t t0 bt Rt ut vt
    have h := ridge W Lb hL Vs R1 H1 t0 bt Rt us ut vs vt
    simp only [view, inner_add_left, real_inner_smul_left, zero_smul, add_zero, one_smul] at h
    rw [real_inner_comm (x 5 - x 3) (x 6 - x 3)] at h
    linarith
  have P0 : 0 < ⟪x 5 - x 3, x 5 - x 3⟫ := by
    refine real_inner_self_pos.2 fun h => Δ ?_
    rw [h]; simp [det3]
  have Q0 : 0 ≤ ⟪x 5 - x 3, x 6 - x 3⟫ := hX ▸ mul_nonneg X0 G0.le
  have v3 : 0 < ⟪V 0, x 5 - x 3⟫ := by
    have H0 : 0 < H := by
      have e : (i * b - d) * H = (i * b - d) * ((N + m - a) / b) * (-d / i) + 0 + ((i * b - d) * H - (i * b - d) * ((N + m - a) / b) * (-d / i)) := by ring
      have h1 : i * (N - H) = d * ((N + m - a) / b - s0) := by
        field_simp
        linear_combination hN - b * Lb.e2
      have h2 : 0 < i * (H - N) := by
        have := mul_pos W.d0 (sub_pos.2 (vs.trans Vs.ss))
        linarith
      have := pos_of_mul_pos_right h2 i0.le
      linarith
    obtain ⟨t, t0, h⟩ := Vs.v0
    have e : x 5 - x 3 = view x 1 0 0 := by simp [view]
    rw [e, h]
    exact mul_pos t0 (by linarith)
  have v4 : 0 < ⟪V 1, x 5 - x 3⟫ := by
    obtain ⟨t, t0, h⟩ := Vs.v1
    have e : x 5 - x 3 = view x 1 0 0 := by simp [view]
    rw [e, h]
    exact mul_pos t0 (by linarith)
  have MX : ⟪x 4 - x 3, x 5 - x 3⟫ ≤ u * ⟪x 5 - x 3, x 6 - x 3⟫ := MS.trans (mul_le_mul_of_nonneg_right Su Q0)
  have finish : ∀ M : ℝ, M = ⟪x 4 - x 3, x 5 - x 3⟫ → 0 < M → 0 < ⟪x 5 - x 3, x 6 - x 3⟫ ∧ b * M + (a - m) * ⟪x 5 - x 3, x 6 - x 3⟫ ≤ ⟪x 5 - x 3, x 5 - x 3⟫ := by
    rintro M rfl M0
    refine ⟨Q0.lt_of_ne fun e => ?_, apex W hL v3 v4 M0⟩
    rw [← e, mul_zero] at MX
    linarith
  rcases h with ⟨hb, h⟩ | ⟨hb, -⟩
  · have t0 : 0 < s1 / R := div_pos s10 R0
    have Rt : R * (s1 / R) = s1 := mul_div_cancel₀ _ R0.ne'
    have bt : b * (s1 / R) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one R0]; exact hb.le
    have hu : (m * G + 1 - a) / b - s1 / R < G * (s1 - R * (s1 / R)) := by
      rw [Rt, sub_self, mul_zero, sub_neg, div_lt_div_iff₀ b0 R0]
      have h1 := mul_le_of_le_one_left (sub_pos.2 mb).le G1.le
      have h2 := mul_le_mul_of_nonneg_right h1 R0.le
      have h3 : (m - b * s1) * R ≤ (m - b * s1) * R := le_rfl
      nlinarith [mul_pos (sub_pos.2 mb) (sub_pos.2 R1)]
    have hv : (N + m - a) / b - N * (s1 / R) ≤ s1 - R * (s1 / R) := by
      obtain ⟨v, ev⟩ : ∃ v, v = (N + m - a) / b := ⟨_, rfl⟩
      rw [← ev] at vs ⊢
      have eN : N = b * v - m + a := by rw [ev, mul_div_cancel₀ _ b0.ne']; ring
      have key : v * R ≤ N * s1 := by
        have h1 := mul_le_mul_of_nonneg_left vs.le (sub_pos.2 hb).le
        have h2 := mul_le_mul_of_nonneg_right am.le s10.le
        linear_combination h1 + h2 - s1 * eN
      rw [Rt, sub_self, sub_nonpos, mul_div_assoc', le_div_iff₀ R0]
      exact key
    have r := row _ t0 bt Rt.le hu hv
    rw [Rt, sub_self, zero_mul, add_zero] at r
    obtain ⟨Qp, ap⟩ := finish _ rfl (lt_of_lt_of_le (mul_pos t0 P0) r)
    have r' : s1 * ⟪x 5 - x 3, x 5 - x 3⟫ ≤ R * ⟪x 4 - x 3, x 5 - x 3⟫ := by
      have := mul_le_mul_of_nonneg_left r R0.le
      rwa [← mul_assoc, Rt] at this
    have h1 := mul_le_mul_of_nonneg_left ap s10.le
    have h2 := mul_le_mul_of_nonneg_left MX (sub_pos.2 hb).le
    have h3 := mul_lt_mul_of_pos_right h Qp
    linarith
  · have t0 : 0 < 1 / b := div_pos one_pos b0
    have bt : b * (1 / b) = 1 := mul_div_cancel₀ _ b0.ne'
    have Rt : R * (1 / b) ≤ s1 := by
      rw [mul_one_div, div_le_iff₀' b0]; exact hb
    have hu : (m * G + 1 - a) / b - 1 / b < G * (s1 - R * (1 / b)) := by
      have e : G * (s1 - R * (1 / b)) - ((m * G + 1 - a) / b - 1 / b) = (a - G * (m - b * s1 + R)) / b := by field_simp; ring
      have h1 := mul_le_of_le_one_left (show 0 ≤ m - b * s1 + R by linarith) G1.le
      rw [← sub_pos, e]
      exact div_pos (by linarith) b0
    have hv : (N + m - a) / b - N * (1 / b) ≤ s1 - R * (1 / b) := by
      have e : (s1 - R * (1 / b)) - ((N + m - a) / b - N * (1 / b)) = (a - m - (R - b * s1)) / b := by field_simp; ring
      rw [← sub_nonneg, e]
      exact div_nonneg (by linarith) b0.le
    have r := row _ t0 bt.le Rt hu hv
    have M0 : 0 < ⟪x 4 - x 3, x 5 - x 3⟫ :=
      lt_of_lt_of_le (add_pos_of_pos_of_nonneg (mul_pos t0 P0) (mul_nonneg (sub_nonneg.2 Rt) Q0)) r
    obtain ⟨Qp, ap⟩ := finish _ rfl M0
    have r' := mul_le_mul_of_nonneg_left r b0.le
    have e : b * (1 / b * ⟪x 5 - x 3, x 5 - x 3⟫ + (s1 - R * (1 / b)) * ⟪x 5 - x 3, x 6 - x 3⟫) =
        ⟪x 5 - x 3, x 5 - x 3⟫ + (b * s1 - R) * ⟪x 5 - x 3, x 6 - x 3⟫ := by field_simp
    rw [e] at r'
    have := mul_pos (show 0 < a - m - (R - b * s1) by linarith) Qp
    linarith

theorem tilted (W : Ring x U V a b m i d f J c k) (Lb : Numbers a b m i d f J c k H s0 s1) {y u : ℝ}
    (hN : N * (i * b - d) = b * (1 - f) + d * (m - a)) (hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1))
    (fd : i + f ≤ 1 + d) (hu : m * (1 - i) < (a - 1) * f) (v0 : N + m < a) (y0 : 0 ≤ y) (uy : (m * G + 1 - a) / b + G * y < 0)
    (vy : (N + m - a) / b + y < 0) (Fy : 0 < 1 + (1 - J - c) / k * y) (C : CeilingAtAnApexEdge a b m J c k H s0 u)
    (main : ∀ s, s1 ≤ s → s ≤ u → ((1 - i + d) * s + (1 - i) * y) * (m - b * s) + (a - 1) * d * y * s < (a - 1) * f * (s + y)) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have s10 := Lb.s10
  have j0 : 0 < 1 - i := sub_pos.2 (W.iJ.trans W.J1)
  have d0 := W.d0
  have G0 : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := by
    refine real_inner_self_pos.2 fun h => Δ ?_
    rw [h]; simp [det3]
  have co : ∀ v w : ℝ³, ∃ X : ℝ, ⟪v, w⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫ := fun v w => ⟨_, (div_mul_cancel₀ _ G0.ne').symm⟩
  obtain ⟨X, hX⟩ := co (x 5 - x 3) (x 6 - x 3)
  obtain ⟨Z, hZ⟩ := co (x 2 - x 3) (x 6 - x 3)
  obtain ⟨S, hS⟩ := co (x 4 - x 3) (x 6 - x 3)
  obtain ⟨M, hM⟩ := co (x 4 - x 3) (x 5 - x 3)
  obtain ⟨Y, hY⟩ := co (x 4 - x 3) (x 4 - x 3)
  obtain ⟨X0, aX, -, -, s1S, -, MS⟩ := heights W Lb hL hX hZ hS
  have Su := ceiling W Lb hL C hX hZ hS
  have MSX : M ≤ S * X := by
    rw [hM, hX, ← mul_assoc] at MS
    exact le_of_mul_le_mul_right MS G0
  have f0 : 0 < f := pos_of_mul_pos_right (lt_trans (mul_pos d0 m0) (sub_pos.1 L0)) b0.le
  have a1 : 0 < a - 1 := pos_of_mul_pos_left ((mul_pos m0 j0).trans hu) f0.le
  obtain ⟨R, hR⟩ : ∃ R, (1 - i) * R = f - d * s1 := ⟨_, mul_div_cancel₀ _ j0.ne'⟩
  obtain ⟨R1, Vs, -⟩ := values W Lb hR hG hN
  have v0' : (N + m - a) / b < 0 := div_neg_of_neg_of_pos (by linarith) b0
  have side : ∀ z0 z1 z2 : ℝ, 0 ≤ z0 + z1 + z2 → 0 ≤ (1 - f + d) * z0 + i * z1 + i * z2 → 0 ≤ d * z0 + (f - 1 + i) * z1 + d * z2 →
      0 ≤ f * z0 + f * z1 + (1 - i + d) * z2 → ∀ j, 0 ≤ form ![![i, -d, f], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] j z0 z1 z2 := by
    intro z0 z1 z2 h0 h1 h2 h3 j
    fin_cases j
    · exact le_of_le_of_eq h3 (by simp [form]; ring)
    · exact le_of_le_of_eq h0 (by simp [form]; ring)
    · exact le_of_le_of_eq h1 (by simp [form]; ring)
    · exact le_of_le_of_eq h2 (by simp [form]; ring)
  have u0' : (m * G + 1 - a) / b < 0 := by
    have e : (b * f - d * m) * (m * G + 1 - a) = b * (m * (1 - i) - (a - 1) * f) := by linear_combination m * hG
    have h := neg_of_mul_neg_right (e ▸ mul_neg_of_pos_of_neg b0 (sub_neg.2 hu)) L0.le
    exact div_neg_of_neg_of_pos h b0
  -- the view `e`: `Y ≤ M`
  have h8 := rows_bpeq W hL Vs s10.le R1 (y := 0) (z0 := 1) (z1 := -1) (z2 := 0) (g := fun ε => ε) continuous_id rfl (fun ε h => h)
    (by linarith) (by linarith) (by simp) le_rfl (side _ _ _ (by linarith) (by linarith) (by linarith) (by linarith))
  -- the view `e + y g`
  have h9 := rows_bpeq W hL Vs s10.le R1 (y := y) (z0 := 1 - i) (z1 := d) (z2 := -f) (g := fun ε => y + ε) (by fun_prop) (add_zero y)
    (fun ε h => add_pos_of_nonneg_of_pos y0 h) uy vy Fy y0
    (side _ _ _ (by linarith) (le_of_le_of_eq (show 0 ≤ 1 + d - i - f by linarith) (by ring)) (le_of_eq (by ring)) (le_of_eq (by ring)))
  have r1 : Y ≤ M := by
    simp only [view, inner_add_right, real_inner_smul_right, zero_smul, add_zero, zero_add, one_smul] at h8
    rw [hM, hY] at h8
    exact le_of_mul_le_mul_right (by linarith) G0
  have r2 : 0 ≤ (1 - i) * (M + y * X) + d * (Y + y * S) - f * (S + y) := by
    simp only [view, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, zero_smul, zero_add, one_smul] at h9
    rw [real_inner_comm (x 4 - x 3) (x 6 - x 3), real_inner_comm (x 5 - x 3) (x 6 - x 3), hM, hY, hS, hX] at h9
    refine nonneg_of_mul_nonneg_left ?_ G0
    linear_combination h9
  have S0 : 0 < S := s10.trans_le s1S
  have co0 : 0 ≤ (1 - i + d) * S + (1 - i) * y :=
    add_nonneg (mul_nonneg (by linarith) S0.le) (mul_nonneg j0.le y0)
  have r3 : f * (S + y) ≤ ((1 - i + d) * S + (1 - i) * y) * X + d * y * S := by
    have h1 := mul_le_mul_of_nonneg_left MSX j0.le
    have h2 := mul_le_mul_of_nonneg_left (r1.trans MSX) d0.le
    linarith
  have aX' : (a - 1) * X ≤ m - b * S := aX
  have h1 := mul_le_mul_of_nonneg_left r3 a1.le
  have h2 := mul_le_mul_of_nonneg_left aX' co0
  have h3 := main S s1S Su
  linarith

theorem ringEdge (W : Ring x U V a b m i d f J c k) (Lb : Numbers a b m i d f J c k H s0 s1)
    (hN : N * (i * b - d) = b * (1 - f) + d * (m - a)) (fd : i + f ≤ 1 + d) (hu : m * (1 - i) < (a - 1) * f) (v0 : N + m < a)
    (main : (1 - i + d) * (m - b * s1) < (a - 1) * f) : IsLocallyRupert (univ.image x) := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have s10 := Lb.s10
  have j0 : 0 < 1 - i := sub_pos.2 (W.iJ.trans W.J1)
  have d0 := W.d0
  obtain ⟨G, hG⟩ : ∃ G, G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := ⟨_, div_mul_cancel₀ _ L0.ne'⟩
  have u0' : (m * G + 1 - a) / b < 0 := by
    have e : (b * f - d * m) * (m * G + 1 - a) = b * (m * (1 - i) - (a - 1) * f) := by linear_combination m * hG
    have h := neg_of_mul_neg_right (e ▸ mul_neg_of_pos_of_neg b0 (sub_neg.2 hu)) L0.le
    exact div_neg_of_neg_of_pos h b0
  have v0' : (N + m - a) / b < 0 := div_neg_of_neg_of_pos (by linarith) b0
  refine tilted W Lb (y := 0) (u := s0) hN hG fd hu v0 le_rfl (by simpa using u0') (by simpa using v0') (by simp) (.inl le_rfl) fun s h _ => ?_
  have s0' : 0 < s := s10.trans_le h
  have h1 : (1 - i + d) * (m - b * s) ≤ (1 - i + d) * (m - b * s1) :=
    mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left h b0.le]) (by linarith)
  have h2 := mul_lt_mul_of_pos_left (h1.trans_lt main) s0'
  simp only [mul_zero, add_zero, zero_mul]
  linarith

end ApexEdges

open StoppedWall (Ring)

theorem bipyramidWithALowCeilingAtAnApexEdgeIsLocallyRupert : BipyramidWithALowCeilingAtAnApexEdgeIsLocallyRupert := by
  intro x U V a b m i d f J c k H s0 s1 u a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 e1 e2 es s10 mb v1 K C us A
  have W : Ring x U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact ApexEdges.lowCeiling (W.map A) ⟨e1, e2, es, s10, mb, v1, K⟩ C us

theorem bipyramidWithTheHeightsOfBothApexEdgesIsLocallyRupert : BipyramidWithTheHeightsOfBothApexEdgesIsLocallyRupert := by
  intro x U V a b m i d f J c k H s0 s1 N R u a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 e1 e2 es s10 mb v1 K hN N0 hR C h A
  have W : Ring x U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact ApexEdges.bothEdges (W.map A) ⟨e1, e2, es, s10, mb, v1, K⟩ hN N0 hR C h

theorem bipyramidWithAHeightAtAnApexEdgeAndAViewTiltedFromARingEdgeIsLocallyRupert :
    BipyramidWithAHeightAtAnApexEdgeAndAViewTiltedFromARingEdgeIsLocallyRupert := by
  intro x U V a b m i d f J c k H s0 s1 N G y u a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 e1 e2 es s10 mb v1 K hN hG fd hu v0 y0 uy vy Fy C main A
  have W : Ring x U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact ApexEdges.tilted (W.map A) ⟨e1, e2, es, s10, mb, v1, K⟩ hN hG fd hu v0 y0 uy vy Fy C main

end MinimalityExtra
