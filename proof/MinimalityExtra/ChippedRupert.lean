module

public import MinimalityExtra.ChippedFamily
public import MinimalityExtra.PassRupert
public import MinimalityExtra.PassageSymmetry

/-!
# The solids with acute angles at the apex are Rupert

Let `g > 0`, so that the angles at the apex are smaller than right angles. Look at the solid along the normal of the face `p₀ p₁`. The shadow of
`p₂` is `t (p₀ + p₁)` with `t = g / (1 + g) > 0`, inside the shadow of this face. The inner copy is tilted by an angle of order `s = g / 20`, such
that the heights of `p₀` and `p₁` change by about `2 s` and `s`, and turned in the plane by an angle of order `s²`. The vertices with `H > 0` then move
inward in both coordinates, by an amount of order `s`. The others lie in the face; they move by an amount of order `s²`, and because `2 s ≠ s` there
is room for them (`face_pt`).
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix

namespace ChippedRupert

open Robust MinimalityExtra ThreefoldNear ArcCap HubEdge

/-! ### The outer shadow

`l` and `k` are the values of a linear form at the shadows of `p₀` and `p₁`. -/

/-- A point in the interior of the pentagon of a chipped face. -/
theorem pentagon {ν N a b : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (ha : 0 < a) (hb : 0 < b) (c0 : a + ν * b < N) (c1 : b + ν * a < N) (c2 : a + b < 1)
    {l k : ℝ} (hne : l ≠ 0 ∨ k ≠ 0) :
    l * a + k * b < 0 ∨ l * a + k * b < l * N ∨ l * a + k * b < k * N ∨ l * a + k * b < l * (1 - chipY ν N) + k * chipY ν N ∨
      l * a + k * b < l * chipY ν N + k * (1 - chipY ν N) := by
  have hy : chipY ν N * (1 - ν) = 1 - N := div_mul_cancel₀ _ (by linarith)
  generalize chipY ν N = y at *
  have hN : N = 1 - y + ν * y := by linarith
  subst hN
  have p1 := mul_pos h0 hb
  have p2 := mul_pos h0 ha
  rcases le_or_gt l 0 with hl | hl
  · rcases le_or_gt k 0 with hk | hk
    · left
      rcases hne with h | h
      · linarith only [mul_pos (neg_pos.2 (lt_of_le_of_ne hl h)) ha, mul_nonneg (neg_nonneg.2 hk) hb.le]
      · linarith only [mul_pos (neg_pos.2 (lt_of_le_of_ne hk h)) hb, mul_nonneg (neg_nonneg.2 hl) ha.le]
    · right; right; left
      linarith only [mul_nonneg (neg_nonneg.2 hl) ha.le, mul_pos hk (by linarith : 0 < 1 - y + ν * y - b)]
  · rcases le_or_gt k 0 with hk | hk
    · right; left
      linarith only [mul_nonneg (neg_nonneg.2 hk) hb.le, mul_pos hl (by linarith : 0 < 1 - y + ν * y - a)]
    · rcases le_or_gt k (ν * l) with h | h
      · right; left
        linarith only [mul_nonneg (sub_nonneg.2 h) hb.le, mul_pos hl (sub_pos.2 c0)]
      · rcases le_or_gt l (ν * k) with h' | h'
        · right; right; left
          linarith only [mul_nonneg (sub_nonneg.2 h') ha.le, mul_pos hk (sub_pos.2 c1)]
        · have h2 : 0 < 1 - ν := by linarith
          rcases le_total k l with h3 | h3
          · right; right; right; left
            by_contra hc
            have := mul_pos (sub_pos.2 h) (sub_pos.2 c2)
            have := mul_nonneg (sub_nonneg.2 h3) (sub_pos.2 c0).le
            nlinarith [mul_nonneg h2.le (sub_nonneg.2 (not_lt.1 hc))]
          · right; right; right; right
            by_contra hc
            have := mul_pos (sub_pos.2 h') (sub_pos.2 c2)
            have := mul_nonneg (sub_nonneg.2 h3) (sub_pos.2 c1).le
            nlinarith [mul_nonneg h2.le (sub_nonneg.2 (not_lt.1 hc))]

/-- A point `(a, b)` that has moved inward from `(a', b')` in both coordinates. -/
theorem inward {N a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (hN : a < N) (hN' : b < N) (h1 : a < a') (h2 : b < b') {l k : ℝ} (hne : l ≠ 0 ∨ k ≠ 0) :
    l * a + k * b < 0 ∨ l * a + k * b < l * N ∨ l * a + k * b < k * N ∨ l * a + k * b < l * a' + k * b' := by
  rcases lt_trichotomy l 0 with hl | rfl | hl
  · rcases le_or_gt k 0 with hk | hk
    · left; linarith only [mul_pos (neg_pos.2 hl) ha, mul_nonneg (neg_nonneg.2 hk) hb.le]
    · right; right; left; linarith only [mul_pos (neg_pos.2 hl) ha, mul_pos hk (sub_pos.2 hN')]
  · rcases lt_or_gt_of_ne (hne.resolve_left (by simp)) with hk | hk
    · left; linarith only [mul_pos (neg_pos.2 hk) hb]
    · right; right; left; linarith only [mul_pos hk (sub_pos.2 hN')]
  · rcases le_or_gt k 0 with hk | hk
    · right; left; linarith only [mul_pos hl (sub_pos.2 hN), mul_nonneg (neg_nonneg.2 hk) hb.le]
    · right; right; right; linarith only [mul_pos hl (sub_pos.2 h1), mul_pos hk (sub_pos.2 h2)]

/-! ### The motion -/

/-- The rotation with the quaternion `(1, a, b, d)`. -/
noncomputable def tilt (a b d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 + a ^ 2 + b ^ 2 + d ^ 2)⁻¹ • !![1 + a ^ 2 - b ^ 2 - d ^ 2, 2 * (a * b - d), 2 * (a * d + b);
    2 * (a * b + d), 1 - a ^ 2 + b ^ 2 - d ^ 2, 2 * (b * d - a); 2 * (a * d - b), 2 * (b * d + a), 1 - a ^ 2 - b ^ 2 + d ^ 2]

theorem tilt_mem (a b d : ℝ) : tilt a b d ∈ SO3 := by
  have h : 1 + a ^ 2 + b ^ 2 + d ^ 2 ≠ 0 := by positivity
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩
  · rw [MinimalityExtra.orth_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tilt, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring
  · simp [tilt, Matrix.det_fin_three]; field_simp; ring

/-- The edges in the frame of the face `p₀ p₁`. -/
def frame (c h t b : ℝ) : Fin 3 → ℝ³ := ![!₂[c, h, 0], !₂[c, -h, 0], !₂[2 * c * t, 0, b]]

theorem sym_frame {g c h t b : ℝ} (hc : c ^ 2 = (1 + g) / 2) (hh : h ^ 2 = (1 - g) / 2) (ht : (1 + g) * t = g) (hb : b ^ 2 = 1 - 2 * g * t) :
    Sym g (frame c h t b) := by
  intro i j
  rw [HubEdge.inner3]
  fin_cases i <;> fin_cases j <;> simp [frame] <;>
    first | linear_combination hc + hh | linear_combination hc - hh | linear_combination 2 * t * hc + ht | linear_combination 4 * t ^ 2 * hc + hb + 2 * t * ht

/-- The part of the motion of order `s²`, along the bisector of `p₀` and `p₁` and across, for `P = X + Y + 2 t H` and `M = X - Y`. -/
noncomputable def u1 (κ r s P M : ℝ) : ℝ := 2012 / 1000 - 9 * κ / 8 * P - 9 / 32 * s ^ 2 * P + 3 / 4 * (r - κ / 2) * M
noncomputable def u2 (η r s P M : ℝ) : ℝ := 1472 / 1000 - η / 8 * M - 9 / 32 * s ^ 2 * M - 3 / 4 * (η / 2 + r) * P
/-- The part of the motion of order `s`, for `H b = 1`. -/
noncomputable def d1 (κ η r s : ℝ) : ℝ := -(3 * κ / 2) - 3 * s ^ 2 * (r * η) / 16
noncomputable def d2 (η r s : ℝ) : ℝ := -(η / 2) + 9 * s ^ 2 * (r * η) / 16

noncomputable def sc (c h s : ℝ) : ℝ := 1 + (s / (4 * h)) ^ 2 + (-(3 * s / (4 * c))) ^ 2 + (-(3 * s ^ 2 / 8)) ^ 2

noncomputable def off (c h s : ℝ) : ℝ² := !₂[(sc c h s)⁻¹ * (s ^ 2 * c * (2012 / 1000)), (sc c h s)⁻¹ * (s ^ 2 * h * (1472 / 1000))]

/-- The shadow of the inner copy. -/
theorem inner_moved {c h t b s : ℝ} (hc : c ≠ 0) (hh : h ≠ 0) (m : ℝ²) (X Y H : ℝ) :
    ⟪m, off c h s + sh (tilt (s / (4 * h)) (-(3 * s / (4 * c))) (-(3 * s ^ 2 / 8))) (atEdges (frame c h t b) (X, Y, H))⟫ =
      (m 0 * c + m 1 * h) * (X + t * H + (sc c h s)⁻¹ * (s * ((H * b * (d1 (1 / c ^ 2) (1 / h ^ 2) (h / c) s + d2 (1 / h ^ 2) (h / c) s) +
          s * (u1 (1 / c ^ 2) (h / c) s (X + Y + 2 * t * H) (X - Y) + u2 (1 / h ^ 2) (c / h) s (X + Y + 2 * t * H) (X - Y))) / 2))) +
      (m 0 * c - m 1 * h) * (Y + t * H + (sc c h s)⁻¹ * (s * ((H * b * (d1 (1 / c ^ 2) (1 / h ^ 2) (h / c) s - d2 (1 / h ^ 2) (h / c) s) +
          s * (u1 (1 / c ^ 2) (h / c) s (X + Y + 2 * t * H) (X - Y) - u2 (1 / h ^ 2) (c / h) s (X + Y + 2 * t * H) (X - Y))) / 2))) := by
  have hs : sc c h s ≠ 0 := by unfold sc; positivity
  have e : sc c h s = 1 + (s / (4 * h)) ^ 2 + (-(3 * s / (4 * c))) ^ 2 + (-(3 * s ^ 2 / 8)) ^ 2 := rfl
  rw [ArcCap.inner2]
  simp only [sh_eq, tilt, ← e, off, atEdges, frame]
  simp
  apply mul_left_cancel₀ hs
  simp only [mul_add, ← mul_assoc]
  field_simp
  simp only [u1, u2, d1, d2, e]
  field_simp
  ring

theorem outer_shadow {c h t b : ℝ} (m : ℝ²) (X Y H : ℝ) : ⟪m, sh 1 (atEdges (frame c h t b) (X, Y, H))⟫ =
    (m 0 * c + m 1 * h) * (X + t * H) + (m 0 * c - m 1 * h) * (Y + t * H) := by
  rw [ArcCap.inner2]
  simp [sh_eq, atEdges, frame]
  ring

/-! ### Estimates -/

/-- The size of the constants for `0 < g ≤ 1/1000`. -/
structure Small (κ η r r' b s : ℝ) : Prop where
  k0 : 1998 / 1000 ≤ κ
  k1 : κ ≤ 2
  e0 : 2 ≤ η
  e1 : η ≤ 20021 / 10000
  r0 : 998 / 1000 ≤ r
  r1 : r ≤ 1
  q0 : 1 ≤ r'
  q1 : r' ≤ 10021 / 10000
  b0 : 99 / 100 ≤ b
  b1 : b ≤ 1
  s0 : 0 < s
  s1 : s ≤ 1 / 20000

theorem abs_mul_le {a b x y : ℝ} (h1 : |a| ≤ x) (h2 : |b| ≤ y) : |a * b| ≤ x * y := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

theorem Small.sq {κ η r r' b s : ℝ} (S : Small κ η r r' b s) : |s ^ 2| ≤ 1 / 10 ^ 8 := by
  rw [abs_of_nonneg (sq_nonneg s)]; nlinarith [S.s0, S.s1]

theorem u1_near {κ η r r' b s P M : ℝ} (S : Small κ η r r' b s) (hP : |P| ≤ 21 / 10) (hM : |M| ≤ 1) :
    |u1 κ r s P M - (2012 / 1000 - 9 / 4 * P)| ≤ 1 / 400 * |P| + 2 / 1000 := by
  have a1 : |(κ - 2) * P| ≤ 2 / 1000 * |P| := abs_mul_le (abs_le.2 ⟨by linarith [S.k0], by linarith [S.k1]⟩) le_rfl
  have a2 : |(r - κ / 2) * M| ≤ 2 / 1000 * 1 := abs_mul_le (abs_le.2 ⟨by linarith [S.k1, S.r0], by linarith [S.k0, S.r1]⟩) hM
  have a3 : |s ^ 2 * P| ≤ 1 / 10 ^ 8 * (21 / 10) := abs_mul_le S.sq hP
  have a4 := abs_nonneg P
  rw [abs_le] at a1 a2 a3 ⊢
  unfold u1
  constructor <;> linarith only [a1, a2, a3]

theorem u2_near {κ η r r' b s P M : ℝ} (S : Small κ η r r' b s) (hM : |M| ≤ 1) :
    |u2 η r' s P M - (1472 / 1000 - M / 4 - 3 / 2 * P)| ≤ 1 / 400 * |P| + 1 / 1000 := by
  have a1 : |(η / 2 - 1 + (r' - 1)) * P| ≤ 32 / 10000 * |P| := abs_mul_le (abs_le.2 ⟨by linarith [S.e0, S.q0], by linarith [S.e1, S.q1]⟩) le_rfl
  have a2 : |(η - 2) * M| ≤ 21 / 10000 * 1 := abs_mul_le (abs_le.2 ⟨by linarith [S.e0], by linarith [S.e1]⟩) hM
  have a3 : |s ^ 2 * M| ≤ 1 / 10 ^ 8 * 1 := abs_mul_le S.sq hM
  have a4 := abs_nonneg P
  rw [abs_le] at a1 a2 a3 ⊢
  unfold u2
  constructor <;> linarith only [a1, a2, a3]

theorem d_near {κ η r r' b s : ℝ} (S : Small κ η r r' b s) : |d1 κ η r s + 3| ≤ 1 / 100 ∧ |d2 η r s + 1| ≤ 1 / 100 := by
  have a1 : |r * η| ≤ 1 * (20021 / 10000) := abs_mul_le (abs_le.2 ⟨by linarith [S.r0], S.r1⟩) (abs_le.2 ⟨by linarith [S.e0], S.e1⟩)
  have a2 := abs_mul_le S.sq a1
  rw [abs_le] at a2
  unfold d1 d2
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [S.k0, S.k1, S.e0, S.e1]

/-- The motion of a vertex with `H > 0` lies between `- 3 s H` and `0`. -/
theorem motion_bounds {s e B H D z : ℝ} (s0 : 0 < s) (s1 : s ≤ 1 / 20000) (he : 0 < e) (he1 : e ≤ 1) (hH : 1 / 50 ≤ H) (hB : 99 / 100 * H ≤ B) (hB1 : B ≤ H)
    (h1 : -(41 / 10) ≤ D) (h2 : D ≤ -(19 / 10)) (h3 : |z| ≤ 10) :
    e * (s * ((B * D + s * z) / 2)) < 0 ∧ -(3 * s * H) ≤ e * (s * ((B * D + s * z) / 2)) := by
  have k1 : |s * z| ≤ 1 / 20000 * 10 := abs_mul_le (abs_le.2 ⟨by linarith only [s0, s1], s1⟩) h3
  rw [abs_le] at k1
  have B0 : 0 ≤ B := by linarith only [s0, s1, hH, hB]
  have k2 : B * D ≤ B * -(19 / 10) := mul_le_mul_of_nonneg_left h2 B0
  have k3 : B * -(41 / 10) ≤ B * D := mul_le_mul_of_nonneg_left h1 B0
  have k4 : (B * D + s * z) / 2 < 0 := by linarith only [s0, s1, hH, hB, k1, k2]
  have k5 : -(3 * H) ≤ (B * D + s * z) / 2 := by linarith only [s0, s1, hH, hB1, k1, k3]
  have k6 := mul_neg_of_pos_of_neg s0 k4
  have k7 : s * -(3 * H) ≤ s * ((B * D + s * z) / 2) := mul_le_mul_of_nonneg_left k5 s0.le
  have k8 : 0 ≤ (1 - e) * -(s * ((B * D + s * z) / 2)) := mul_nonneg (by linarith only [he1]) (by linarith only [k6])
  exact ⟨mul_neg_of_pos_of_neg he k6, by linarith only [k7, k8]⟩

/-- The vertices outside the face `p₀ p₁` move inward. `e` is the reciprocal of `sc`. -/
theorem high {κ η r r' b s t e X Y H N : ℝ} (S : Small κ η r r' b s) (he : 0 < e) (he1 : e ≤ 1) (ht : 19 * s ≤ t) (ht1 : t ≤ 1 / 1000)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hX1 : X ≤ 1) (hY1 : Y ≤ 1) (hH : 1 / 50 ≤ H) (hH1 : H ≤ 1) (hXN : X + H / 1000 < N) (hYN : Y + H / 1000 < N)
    {l k : ℝ} (hne : l ≠ 0 ∨ k ≠ 0) {a a' : ℝ}
    (ha : a = X + t * H + e * (s * ((H * b * (d1 κ η r s + d2 η r s) + s * (u1 κ r s (X + Y + 2 * t * H) (X - Y) + u2 η r' s (X + Y + 2 * t * H) (X - Y))) / 2)))
    (ha' : a' = Y + t * H + e * (s * ((H * b * (d1 κ η r s - d2 η r s) + s * (u1 κ r s (X + Y + 2 * t * H) (X - Y) - u2 η r' s (X + Y + 2 * t * H) (X - Y))) / 2))) :
    l * a + k * a' < 0 ∨ l * a + k * a' < l * N ∨ l * a + k * a' < k * N ∨ l * a + k * a' < l * (X + t * H) + k * (Y + t * H) := by
  have s0 := S.s0
  have s1 := S.s1
  have H0 : 0 ≤ H := le_trans (by norm_num) hH
  have tH : t * H ≤ H / 1000 := by linarith only [mul_le_mul_of_nonneg_right ht1 H0]
  have tH0 : 19 * s * H ≤ t * H := mul_le_mul_of_nonneg_right ht H0
  have sH : 0 < s * H := mul_pos s0 (by linarith only [hH])
  have hP0 : 0 ≤ X + Y + 2 * t * H := by linarith only [hX, hY, sH, tH0]
  have hP1 : X + Y + 2 * t * H ≤ 21 / 10 := by linarith only [hX1, hY1, tH, hH1]
  have hM : |X - Y| ≤ 1 := abs_le.2 ⟨by linarith only [hX, hY1], by linarith only [hY, hX1]⟩
  have v1 := abs_le.1 (u1_near S (abs_le.2 ⟨by linarith only [hP0], hP1⟩) hM)
  have v2 := abs_le.1 (u2_near S (P := X + Y + 2 * t * H) hM)
  rw [abs_of_nonneg hP0] at v1 v2
  obtain ⟨M0, M1⟩ := abs_le.1 hM
  obtain ⟨w1, w2⟩ := d_near S
  obtain ⟨w3, w4⟩ := abs_le.1 w1
  obtain ⟨w5, w6⟩ := abs_le.1 w2
  have Hb0 : 99 / 100 * H ≤ H * b := by linarith only [mul_le_mul_of_nonneg_left S.b0 H0]
  have Hb1 : H * b ≤ H := by linarith only [mul_le_mul_of_nonneg_left S.b1 H0]
  generalize u1 κ r s (X + Y + 2 * t * H) (X - Y) = p at *
  generalize u2 η r' s (X + Y + 2 * t * H) (X - Y) = q at *
  generalize d1 κ η r s = d at *
  generalize d2 η r s = f at *
  generalize H * b = B at *
  obtain ⟨v1, v3⟩ := v1
  obtain ⟨v2, v4⟩ := v2
  obtain ⟨x1, x2⟩ := motion_bounds (D := d + f) (z := p + q) s0 s1 he he1 hH Hb0 Hb1 (by linarith only [w3, w5]) (by linarith only [w4, w6])
    (abs_le.2 ⟨by linarith only [v1, v2, hP1, M1], by linarith only [v3, v4, hP0, M0]⟩)
  obtain ⟨y1, y2⟩ := motion_bounds (D := d - f) (z := p - q) s0 s1 he he1 hH Hb0 Hb1 (by linarith only [w3, w6]) (by linarith only [w4, w5])
    (abs_le.2 ⟨by linarith only [hP1, M0, v1, v4], by linarith only [v3, v2, hP1, hP0, M1]⟩)
  generalize e * (s * ((B * (d + f) + s * (p + q)) / 2)) = u at *
  generalize e * (s * ((B * (d - f) + s * (p - q)) / 2)) = v at *
  rw [ha, ha']
  exact inward (by linarith only [hX, x2, tH0, sH]) (by linarith only [hY, y2, tH0, sH]) (by linarith only [hXN, tH, x1]) (by linarith only [hYN, tH, y1])
    (by linarith only [x1]) (by linarith only [y1]) hne

/-- A linear form with the value `F` at the point and `m` at the motion stays below `b`, if it has some room or if `m < 0`. -/
theorem step {F m w b : ℝ} (w0 : 0 < w) (w1 : w ≤ 1 / 10 ^ 8) (hm : m ≤ 20) (h : F + 1 / 1000 ≤ b ∨ (F ≤ b ∧ m < 0)) : F + w * m < b := by
  rcases h with h | ⟨h, h'⟩
  · linarith only [h, w1, mul_le_mul_of_nonneg_left hm w0.le]
  · linarith only [h, mul_neg_of_pos_of_neg w0 h']

/-- A point of the pentagon whose motion `(A, B)` is known up to `1/200`, and is multiplied by a small `w > 0`. -/
theorem face_corner {ν N X Y A B w : ℝ} (hν : |ν - 1 / 7| < 1 / 10000) (hN : |N - 53 / 54| < 1 / 10000) (w0 : 0 < w) (w1 : w ≤ 1 / 10 ^ 8)
    (hA : |A - (1742 / 1000 - 2 * X - 7 / 4 * Y)| ≤ 5 / 1000) (hB : |B - (27 / 100 - X / 4 - Y / 2)| ≤ 5 / 1000)
    (h : (X = 0 ∧ Y = 0) ∨ (X = N ∧ Y = 0) ∨ (X = 0 ∧ Y = N) ∨ (X = 1 - chipY ν N ∧ Y = chipY ν N) ∨ (X = chipY ν N ∧ Y = 1 - chipY ν N)) :
    0 < X + w * A ∧ 0 < Y + w * B ∧ X + w * A + ν * (Y + w * B) < N ∧ Y + w * B + ν * (X + w * A) < N ∧ X + w * A + (Y + w * B) < 1 := by
  have hν' := hν.le
  obtain ⟨ν0, ν1⟩ := abs_lt.1 hν
  obtain ⟨N0, N1⟩ := abs_lt.1 hN
  obtain ⟨A0, A1⟩ := abs_le.1 hA
  obtain ⟨B0, B1⟩ := abs_le.1 hB
  have hy : chipY ν N * (1 - ν) = 1 - N := div_mul_cancel₀ _ (by linarith only [w0, w1, ν1])
  have y0 : 214 / 10000 < chipY ν N := by rw [chipY, lt_div_iff₀ (by linarith only [w0, w1, ν1])]; linarith only [w0, w1, ν0, N1]
  have y1 : chipY ν N < 218 / 10000 := by rw [chipY, div_lt_iff₀ (by linarith only [w0, w1, ν1])]; linarith only [w0, w1, ν1, N0]
  generalize chipY ν N = y at *
  clear hν hN hA hB
  have X0 : 0 ≤ X ∧ X ≤ 1 ∧ 0 ≤ Y ∧ Y ≤ 1 := by
    rcases h with h | h | h | h | h <;> rw [h.1, h.2] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [y0, y1, N0, N1]
  obtain ⟨X0, X1, Y0, Y1⟩ := X0
  -- the products with `ν`
  obtain ⟨a0, a1⟩ := abs_le.1 (abs_mul_le hν' (abs_le.2 ⟨by linarith only [A0, X1, Y1], by linarith only [A1, X0, Y0]⟩ : |A| ≤ 10))
  obtain ⟨b0, b1⟩ := abs_le.1 (abs_mul_le hν' (abs_le.2 ⟨by linarith only [B0, X1, Y1], by linarith only [B1, X0, Y0]⟩ : |B| ≤ 10))
  obtain ⟨-, x1⟩ := abs_le.1 (abs_mul_le hν' (abs_le.2 ⟨by linarith only [X0], X1⟩ : |X| ≤ 1))
  obtain ⟨-, z1⟩ := abs_le.1 (abs_mul_le hν' (abs_le.2 ⟨by linarith only [Y0], Y1⟩ : |Y| ≤ 1))
  suffices H : (-X + 1 / 1000 ≤ 0 ∨ (-X ≤ 0 ∧ -A < 0)) ∧ (-Y + 1 / 1000 ≤ 0 ∨ (-Y ≤ 0 ∧ -B < 0)) ∧
      (X + ν * Y + 1 / 1000 ≤ N ∨ (X + ν * Y ≤ N ∧ A + ν * B < 0)) ∧ (Y + ν * X + 1 / 1000 ≤ N ∨ (Y + ν * X ≤ N ∧ B + ν * A < 0)) ∧
      (X + Y + 1 / 1000 ≤ 1 ∨ (X + Y ≤ 1 ∧ A + B < 0)) by
    obtain ⟨h1, h2, h3, h4, h5⟩ := H
    have k1 := step w0 w1 (by linarith only [A0, X1, Y1]) h1
    have k2 := step w0 w1 (by linarith only [B0, X1, Y1]) h2
    have k3 := step w0 w1 (by linarith only [A1, X0, Y0, B1, b1]) h3
    have k4 := step w0 w1 (by linarith only [A1, X0, Y0, B1, a1]) h4
    have k5 := step w0 w1 (by linarith only [A1, X0, Y0, B1]) h5
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    exacts [by linarith only [k1], by linarith only [k2], by linarith only [k3], by linarith only [k4], by linarith only [k5]]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨.inr ⟨?_, ?_⟩, .inr ⟨?_, ?_⟩, .inl ?_, .inl ?_, .inl ?_⟩ <;> linarith only [A0, B0, N0]
  · refine ⟨.inl ?_, .inr ⟨?_, ?_⟩, .inr ⟨?_, ?_⟩, .inl ?_, .inl ?_⟩ <;> linarith only [A1, B0, B1, N0, N1, b1, x1]
  · refine ⟨.inr ⟨?_, ?_⟩, .inl ?_, .inl ?_, .inr ⟨?_, ?_⟩, .inl ?_⟩ <;> linarith only [A0, A1, B1, N0, N1, a1, z1]
  · refine ⟨.inl ?_, .inl ?_, .inr ⟨?_, ?_⟩, .inl ?_, .inr ⟨?_, ?_⟩⟩ <;> linarith only [A1, B1, N0, y0, y1, b1, x1, hy]
  · refine ⟨.inl ?_, .inl ?_, .inl ?_, .inr ⟨?_, ?_⟩, .inr ⟨?_, ?_⟩⟩ <;> linarith only [A1, B1, N0, y0, y1, a1, z1, hy]

/-- The vertices in the face `p₀ p₁`. -/
theorem face_pt {κ η r r' b s e ν N X Y : ℝ} (S : Small κ η r r' b s) (he : 0 < e) (he1 : e ≤ 1) (hν : |ν - 1 / 7| < 1 / 10000) (hN : |N - 53 / 54| < 1 / 10000)
    (h : (X = 0 ∧ Y = 0) ∨ (X = N ∧ Y = 0) ∨ (X = 0 ∧ Y = N) ∨ (X = 1 - chipY ν N ∧ Y = chipY ν N) ∨ (X = chipY ν N ∧ Y = 1 - chipY ν N))
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y ≤ 1) {l k : ℝ} (hne : l ≠ 0 ∨ k ≠ 0) {a a' : ℝ}
    (ha : a = X + e * (s * (s * (u1 κ r s (X + Y) (X - Y) + u2 η r' s (X + Y) (X - Y)) / 2)))
    (ha' : a' = Y + e * (s * (s * (u1 κ r s (X + Y) (X - Y) - u2 η r' s (X + Y) (X - Y)) / 2))) :
    l * a + k * a' < 0 ∨ l * a + k * a' < l * N ∨ l * a + k * a' < k * N ∨ l * a + k * a' < l * (1 - chipY ν N) + k * chipY ν N ∨
      l * a + k * a' < l * chipY ν N + k * (1 - chipY ν N) := by
  have hM : |X - Y| ≤ 1 := abs_le.2 ⟨by linarith only [hX, hXY], by linarith only [hY, hXY]⟩
  have v1 := abs_le.1 (u1_near S (abs_le.2 ⟨by linarith only [hX, hY], by linarith only [hXY]⟩ : |X + Y| ≤ 21 / 10) hM)
  have v2 := abs_le.1 (u2_near S (P := X + Y) hM)
  rw [abs_of_nonneg (add_nonneg hX hY)] at v1 v2
  generalize u1 κ r s (X + Y) (X - Y) = p at *
  generalize u2 η r' s (X + Y) (X - Y) = q at *
  have s0 := S.s0
  have w0 : 0 < e * s ^ 2 := by positivity
  have w1 : e * s ^ 2 ≤ 1 / 10 ^ 8 := by nlinarith only [he1, sq_nonneg s, (le_abs_self _).trans S.sq]
  obtain ⟨c1, c2, c3, c4, c5⟩ := face_corner (A := (p + q) / 2) (B := (p - q) / 2) hν hN w0 w1 (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) h
  rw [show a = X + e * s ^ 2 * ((p + q) / 2) by rw [ha]; ring, show a' = Y + e * s ^ 2 * ((p - q) / 2) by rw [ha']; ring]
  rw [abs_lt] at hν
  exact pentagon (by linarith only [hν, w0, w1]) (by linarith only [hν, w0, w1]) c1 c2 c3 c4 c5 hne

/-! ### The solids -/

/-- Bounds for the numbers in the coordinates of the vertices. -/
theorem chip_bounds {x z τ ν N : ℝ} (hx : |x - 64 / 81| < 1 / 10000) (hz : |z - 22 / 81| < 1 / 10000) (hτ : |τ| < 1 / 10000)
    (hν : |ν - 1 / 7| < 1 / 10000) (hN : |N - 53 / 54| < 1 / 10000) : chipY ν N * (1 - ν) = 1 - N ∧ 214 / 10000 < chipY ν N ∧ chipY ν N < 218 / 10000 ∧
      32 / 100 < chipS x z τ ν N ∧ chipS x z τ ν N < 36 / 100 ∧ 142 / 1000 * (32 / 100) < ν * chipS x z τ ν N ∧
      ν * chipS x z τ ν N < 143 / 1000 * (36 / 100) ∧ 7 / 100 < chipH x z τ ν N ∧ chipH x z τ ν N < 1 / 10 := by
  obtain ⟨x0, x1⟩ := abs_lt.1 hx
  obtain ⟨z0, z1⟩ := abs_lt.1 hz
  obtain ⟨τ0, τ1⟩ := abs_lt.1 hτ
  obtain ⟨ν0, ν1⟩ := abs_lt.1 hν
  obtain ⟨N0, N1⟩ := abs_lt.1 hN
  have νp : 0 < ν := by linarith only [ν0]
  have νl : 14275 / 100000 < ν := by linarith only [ν0]
  have νu : ν < 14296 / 100000 := by linarith only [ν1]
  have dy : 0 < 1 - ν := by linarith only [νu]
  have hy : chipY ν N * (1 - ν) = 1 - N := div_mul_cancel₀ _ dy.ne'
  have y0 : 214 / 10000 < chipY ν N := by rw [chipY, lt_div_iff₀ dy]; linarith only [N1, ν0]
  have y1 : chipY ν N < 218 / 10000 := by rw [chipY, div_lt_iff₀ dy]; linarith only [N0, ν1]
  have v0 : 106152 / 100000 < x + z := by linarith only [x0, z0]
  have v1 : x + z < 106193 / 100000 := by linarith only [x1, z1]
  have vp : 0 ≤ x + z := by linarith only [v0]
  have hxz : (x + z) * ν < 106193 / 100000 * (14296 / 100000) := mul_lt_mul'' v1 νu vp νp.le
  have hxz' : 106152 / 100000 * (14275 / 100000) < (x + z) * ν := mul_lt_mul'' v0 νl (by norm_num) (by norm_num)
  have m0 : 1831 / 100000 < 1 + τ - N := by linarith only [τ0, N1]
  have m1 : 1 + τ - N < 1872 / 100000 := by linarith only [τ1, N0]
  have n1 : (x + z) * (1 + τ - N) < 106193 / 100000 * (1872 / 100000) := mul_lt_mul'' v1 m1 vp (by linarith only [m0])
  have n0 : 106152 / 100000 * (1831 / 100000) < (x + z) * (1 + τ - N) := mul_lt_mul'' v0 m0 (by norm_num) (by norm_num)
  have ds : 0 < 1 + τ - x - (x + z) * ν := by linarith only [τ0, x1, hxz]
  have s0 : 32 / 100 < chipS x z τ ν N := by rw [chipS, lt_div_iff₀ ds]; linarith only [n0, τ1, x0, hxz']
  have s1 : chipS x z τ ν N < 36 / 100 := by rw [chipS, div_lt_iff₀ ds]; linarith only [n1, τ0, x1, hxz]
  have t1 : ν * chipS x z τ ν N < 143 / 1000 * (36 / 100) := mul_lt_mul'' (by linarith only [νu]) s1 νp.le (by linarith only [s0])
  have t0 : 142 / 1000 * (32 / 100) < ν * chipS x z τ ν N := mul_lt_mul'' (by linarith only [νl]) s0 (by norm_num) (by norm_num)
  have e0 : 24 / 100 < N - ν * chipS x z τ ν N + chipS x z τ ν N - 1 := by linarith only [N0, t1, s0]
  have e1 : N - ν * chipS x z τ ν N + chipS x z τ ν N - 1 < 30 / 100 := by linarith only [N1, t0, s1]
  have p1 : z * (N - ν * chipS x z τ ν N + chipS x z τ ν N - 1) < 28 / 100 * (30 / 100) :=
    mul_lt_mul'' (by linarith only [z1]) e1 (by linarith only [z0]) (by linarith only [e0])
  have p0 : 27 / 100 * (24 / 100) < z * (N - ν * chipS x z τ ν N + chipS x z τ ν N - 1) :=
    mul_lt_mul'' (by linarith only [z0]) e0 (by norm_num) (by norm_num)
  have dh : 0 < z - 1 + 2 * x := by linarith only [z0, x0]
  have h0 : 7 / 100 < chipH x z τ ν N := by rw [chipH, lt_div_iff₀ dh]; linarith only [p0, z1, x1]
  have h1 : chipH x z τ ν N < 1 / 10 := by rw [chipH, div_lt_iff₀ dh]; linarith only [p1, z0, x0]
  exact ⟨hy, y0, y1, s0, s1, t0, t1, h0, h1⟩

/-- The coordinates of the vertices: five are in the face `p₀ p₁`, and `H` has a positive lower bound for the others. -/
theorem coord_cases {x z τ ν N : ℝ} (hx : |x - 64 / 81| < 1 / 10000) (hz : |z - 22 / 81| < 1 / 10000) (hτ : |τ| < 1 / 10000)
    (hν : |ν - 1 / 7| < 1 / 10000) (hN : |N - 53 / 54| < 1 / 10000) (i : Fin 19) : ∃ X Y H, chippedCoord x z τ ν N i = (X, Y, H) ∧ 0 ≤ X ∧ 0 ≤ Y ∧
      ((H = 0 ∧ X + Y ≤ 1 ∧ ((X = 0 ∧ Y = 0) ∨ (X = N ∧ Y = 0) ∨ (X = 0 ∧ Y = N) ∨ (X = 1 - chipY ν N ∧ Y = chipY ν N) ∨ (X = chipY ν N ∧ Y = 1 - chipY ν N))) ∨
      (X ≤ 1 ∧ Y ≤ 1 ∧ 1 / 50 ≤ H ∧ H ≤ 1 ∧ X + H / 1000 < N ∧ Y + H / 1000 < N)) := by
  obtain ⟨-, y0, y1, s0, s1, t0, t1, h0, h1⟩ := chip_bounds hx hz hτ hν hN
  obtain ⟨x0, x1⟩ := abs_lt.1 hx
  obtain ⟨z0, z1⟩ := abs_lt.1 hz
  obtain ⟨N0, N1⟩ := abs_lt.1 hN
  clear hx hz hτ hν hN
  unfold chippedCoord
  generalize chipY ν N = y at *
  generalize chipH x z τ ν N = h at *
  generalize chipS x z τ ν N = s at *
  generalize ν * s = q at *
  have N2 : 0 ≤ N := by linarith only [N0]
  -- a vertex off the face
  have off : ∀ {X Y H : ℝ}, (X = 0 ∨ 1 / 50 ≤ X ∧ X ≤ 979 / 1000) → (Y = 0 ∨ 1 / 50 ≤ Y ∧ Y ≤ 979 / 1000) → 1 / 50 ≤ H ∧ H ≤ 1 →
      ∃ X' Y' H', (X, Y, H) = (X', Y', H') ∧ 0 ≤ X' ∧ 0 ≤ Y' ∧
      ((H' = 0 ∧ X' + Y' ≤ 1 ∧ ((X' = 0 ∧ Y' = 0) ∨ (X' = N ∧ Y' = 0) ∨ (X' = 0 ∧ Y' = N) ∨ (X' = 1 - y ∧ Y' = y) ∨ (X' = y ∧ Y' = 1 - y))) ∨
      (X' ≤ 1 ∧ Y' ≤ 1 ∧ 1 / 50 ≤ H' ∧ H' ≤ 1 ∧ X' + H' / 1000 < N ∧ Y' + H' / 1000 < N)) := by
    intro X Y H hX hY hH
    have b : ∀ {X : ℝ}, (X = 0 ∨ 1 / 50 ≤ X ∧ X ≤ 979 / 1000) → 0 ≤ X ∧ X ≤ 979 / 1000 := by
      rintro X (rfl | h)
      · norm_num
      · exact ⟨le_trans (by norm_num) h.1, h.2⟩
    have c : ∀ {X : ℝ}, X ≤ 979 / 1000 → X ≤ 1 ∧ X + H / 1000 < N := fun h => ⟨by linarith only [h], by linarith only [h, hH.2, N0]⟩
    exact ⟨_, _, _, rfl, (b hX).1, (b hY).1, .inr ⟨(c (b hX).2).1, (c (b hY).2).1, hH.1, hH.2, (c (b hX).2).2, (c (b hY).2).2⟩⟩
  have one : ∀ {H : ℝ}, 1 / 50 ≤ H ∧ H ≤ 979 / 1000 → 1 / 50 ≤ H ∧ H ≤ 1 := fun h => ⟨h.1, h.2.trans (by norm_num)⟩
  have Py : 1 / 50 ≤ y ∧ y ≤ 979 / 1000 := ⟨by linarith only [y0], by linarith only [y1]⟩
  have P1 : 1 / 50 ≤ 1 - y ∧ 1 - y ≤ 979 / 1000 := ⟨by linarith only [y1], by linarith only [y0]⟩
  have Pa : 1 / 50 ≤ N - q ∧ N - q ≤ 979 / 1000 := ⟨by linarith only [N0, t1], by linarith only [N1, t0]⟩
  have Pb : 1 / 50 ≤ s - h ∧ s - h ≤ 979 / 1000 := ⟨by linarith only [s0, h1], by linarith only [s1, h0]⟩
  have Ph : 1 / 50 ≤ h ∧ h ≤ 979 / 1000 := ⟨by linarith only [h0], by linarith only [h1]⟩
  have Px : 1 / 50 ≤ x ∧ x ≤ 979 / 1000 := ⟨by linarith only [x0], by linarith only [x1]⟩
  have Pz : 1 / 50 ≤ z ∧ z ≤ 979 / 1000 := ⟨by linarith only [z0], by linarith only [z1]⟩
  fin_cases i
  · exact ⟨_, _, _, rfl, N2, le_rfl, .inl ⟨rfl, by linarith only [N1], .inr (.inl ⟨rfl, rfl⟩)⟩⟩
  · exact ⟨_, _, _, rfl, by linarith only [P1.1], by linarith only [Py.1], .inl ⟨rfl, by linarith only [], .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩⟩
  · exact off (.inr P1) (.inl rfl) (one Py)
  · exact off (.inr Pa) (.inr Pb) (one Ph)
  · exact off (.inr Pa) (.inr Ph) (one Pb)
  · exact ⟨_, _, _, rfl, le_rfl, le_rfl, .inl ⟨rfl, by norm_num, .inl ⟨rfl, rfl⟩⟩⟩
  · exact off (.inr Px) (.inr Px) (one Pz)
  · exact off (.inr Px) (.inr Pz) (one Px)
  · exact off (.inr Pb) (.inr Pa) (one Ph)
  · exact off (.inr Pb) (.inr Ph) (one Pa)
  · exact ⟨_, _, _, rfl, by linarith only [Py.1], by linarith only [P1.1], .inl ⟨rfl, by linarith only [], .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))⟩⟩
  · exact off (.inr Py) (.inl rfl) (one P1)
  · exact ⟨_, _, _, rfl, le_rfl, N2, .inl ⟨rfl, by linarith only [N1], .inr (.inr (.inl ⟨rfl, rfl⟩))⟩⟩
  · exact off (.inl rfl) (.inl rfl) ⟨by linarith only [N0], by linarith only [N1]⟩
  · exact off (.inl rfl) (.inr P1) (one Py)
  · exact off (.inl rfl) (.inr Py) (one P1)
  · exact off (.inr Ph) (.inr Pa) (one Pb)
  · exact off (.inr Ph) (.inr Pb) (one Pa)
  · exact off (.inr Pz) (.inr Px) (one Px)

/-- The constants of the motion for `0 < g ≤ 1/1000`. -/
theorem small_of {g c h t b s r r' : ℝ} (hg : 0 < g) (hg1 : g ≤ 1 / 1000) (hc2 : c ^ 2 = (1 + g) / 2) (hh2 : h ^ 2 = (1 - g) / 2) (hr : 0 < r) (hr' : 0 < r')
    (r2 : r ^ 2 * (1 + g) = 1 - g) (q2 : r' ^ 2 * (1 - g) = 1 + g) (t0 : 99 / 100 * g ≤ t) (t1 : t ≤ 1 / 1000) (hb : 0 ≤ b) (hb2 : b ^ 2 = 1 - 2 * g * t)
    (hs : s = g / 20) : Small (1 / c ^ 2) (1 / h ^ 2) r r' b s := by
  have gt : 2 * g * t ≤ 2 / 1000 * (1 / 1000) := mul_le_mul (by linarith only [hg1]) t1 (by linarith only [hg, t0]) (by norm_num)
  have gt0 : 0 ≤ 2 * g * t := mul_nonneg (by linarith only [hg]) (by linarith only [hg, t0])
  have a1 : r ^ 2 ≤ 1 := by rw [← mul_le_mul_iff_left₀ (by linarith only [hg, hg1] : 0 < 1 + g), r2]; linarith only [hg]
  have a0 : 998 / 1000 ≤ r ^ 2 := by rw [← mul_le_mul_iff_left₀ (by linarith only [hg, hg1] : 0 < 1 + g), r2]; linarith only [hg, hg1]
  have b0 : 1 ≤ r' ^ 2 := by rw [← mul_le_mul_iff_left₀ (by linarith only [hg, hg1] : 0 < 1 - g), q2]; linarith only [hg]
  have b1 : r' ^ 2 ≤ (10021 / 10000) ^ 2 := by
    rw [← mul_le_mul_iff_left₀ (by linarith only [hg, hg1] : 0 < 1 - g), q2]; linarith only [hg, hg1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc2, le_div_iff₀ (by linarith only [hg, hg1])]; linarith only [hg, hg1]
  · rw [hc2, div_le_iff₀ (by linarith only [hg, hg1])]; linarith only [hg]
  · rw [hh2, le_div_iff₀ (by linarith only [hg, hg1])]; linarith only [hg]
  · rw [hh2, div_le_iff₀ (by linarith only [hg, hg1])]; linarith only [hg, hg1]
  · exact le_of_sq_le_sq (le_trans (by norm_num) a0) hr.le
  · exact le_of_sq_le_sq (a1.trans (by norm_num)) zero_le_one
  · exact le_of_sq_le_sq (le_trans (by norm_num) b0) hr'.le
  · exact le_of_sq_le_sq b1 (by norm_num)
  · exact le_of_sq_le_sq (by rw [hb2]; linarith only [hg, hg1, gt]) hb
  · exact le_of_sq_le_sq (by rw [hb2]; linarith only [gt0]) zero_le_one
  · linarith only [hg, hs]
  · linarith only [hg1, hs]

/-- **The solids of the family with acute angles at the apex are Rupert**, close to the Chipped M18. -/
theorem isRupert_chippedFamily {g x z τ ν N : ℝ} (hg : 0 < g) (hg1 : g ≤ 1 / 1000) (hx : |x - 64 / 81| < 1 / 10000) (hz : |z - 22 / 81| < 1 / 10000)
    (hτ : |τ| < 1 / 10000) (hν : |ν - 1 / 7| < 1 / 10000) (hN : |N - 53 / 54| < 1 / 10000) :
    IsRupert (Finset.univ.image (chippedFamily g x z τ ν N)) := by
  obtain ⟨c, hc, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = (1 + g) / 2 := ⟨√((1 + g) / 2), Real.sqrt_pos.2 (by linarith only [hg, hg1]),
    Real.sq_sqrt (by linarith only [hg, hg1])⟩
  obtain ⟨h, hh, hh2⟩ : ∃ h : ℝ, 0 < h ∧ h ^ 2 = (1 - g) / 2 := ⟨√((1 - g) / 2), Real.sqrt_pos.2 (by linarith only [hg, hg1]),
    Real.sq_sqrt (by linarith only [hg, hg1])⟩
  obtain ⟨t, ht⟩ : ∃ t, (1 + g) * t = g := ⟨g / (1 + g), mul_div_cancel₀ _ (by linarith only [hg, hg1])⟩
  have t0 : 99 / 100 * g ≤ t := by nlinarith only [hg, hg1, ht]
  have t1 : t ≤ 1 / 1000 := by nlinarith only [hg, hg1, ht, t0]
  obtain ⟨b, hb, hb2⟩ : ∃ b : ℝ, 0 ≤ b ∧ b ^ 2 = 1 - 2 * g * t := ⟨√(1 - 2 * g * t), Real.sqrt_nonneg _,
    Real.sq_sqrt (by linarith only [hg, hg1, ht, t0])⟩
  obtain ⟨s, hs⟩ : ∃ s, s = g / 20 := ⟨_, rfl⟩
  have r2 : (h / c) ^ 2 * (1 + g) = 1 - g := by rw [div_pow, hh2, hc2]; field_simp
  have q2 : (c / h) ^ 2 * (1 - g) = 1 + g := by
    have : (1 - g) ≠ 0 := by linarith only [hg, hg1]
    rw [div_pow, hh2, hc2]; field_simp
  have S : Small (1 / c ^ 2) (1 / h ^ 2) (h / c) (c / h) b s :=
    small_of hg hg1 hc2 hh2 (by positivity) (by positivity) r2 q2 t0 t1 hb hb2 hs
  have e0 : 1 ≤ sc c h s := by
    unfold sc; linarith only [sq_nonneg (s / (4 * h)), sq_nonneg (-(3 * s / (4 * c))), sq_nonneg (-(3 * s ^ 2 / 8))]
  have he : 0 < (sc c h s)⁻¹ := by positivity
  have he1 : (sc c h s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ e0
  obtain ⟨G, hG, hGp⟩ := exists_orth (abs_le.2 ⟨by linarith only [hg, hg1], by linarith only [hg, hg1]⟩) (sym_frame hc2 hh2 ht hb2)
    (sym_chippedEdge (g := g) (by linarith only [hg, hg1]) (by linarith only [hg, hg1]))
  have hw : ∀ i, chippedFamily g x z τ ν N i = G.toEuclideanLin (atEdges (frame c h t b) (chippedCoord x z τ ν N i)) := fun i => by
    simp only [chippedFamily, atEdges, map_add, map_smul, hGp]
  have key : ∀ (T : Matrix (Fin 3) (Fin 3) ℝ) (y : ℝ³), sh (Matrix.diagonal ![1, 1, G.det] * T * Gᵀ) (G.toEuclideanLin y) = sh T y := by
    intro T y
    rw [← MirrorCap.sh_mul, Matrix.mul_assoc, MinimalityExtra.orth_iff' hG, Matrix.mul_one]
    exact MinimalityExtra.proj_diag _ _ _
  refine Pass.isRupert (o := off c h s) (MinimalityExtra.new_rot hG (tilt_mem (s / (4 * h)) (-(3 * s / (4 * c))) (-(3 * s ^ 2 / 8))))
    (MinimalityExtra.new_rot hG (one_mem SO3)) fun m hm i => ?_
  simp only [hw, key]
  have hne : m 0 * c + m 1 * h ≠ 0 ∨ m 0 * c - m 1 * h ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have a0 : m 0 * c = 0 := by linarith only [h1, h2]
    have a1 : m 1 * h = 0 := by linarith only [h1, h2]
    refine hm ?_
    ext j; fin_cases j
    · simpa [hc.ne'] using a0
    · simpa [hh.ne'] using a1
  have v0 : ⟪m, sh 1 (atEdges (frame c h t b) (chippedCoord x z τ ν N 5))⟫ = 0 := by
    rw [show chippedCoord x z τ ν N 5 = (0, 0, 0) from rfl, outer_shadow]; ring
  have v1 : ⟪m, sh 1 (atEdges (frame c h t b) (chippedCoord x z τ ν N 0))⟫ = (m 0 * c + m 1 * h) * N := by
    rw [show chippedCoord x z τ ν N 0 = (N, 0, 0) from rfl, outer_shadow]; ring
  have v2 : ⟪m, sh 1 (atEdges (frame c h t b) (chippedCoord x z τ ν N 12))⟫ = (m 0 * c - m 1 * h) * N := by
    rw [show chippedCoord x z τ ν N 12 = (0, N, 0) from rfl, outer_shadow]; ring
  have v3 : ⟪m, sh 1 (atEdges (frame c h t b) (chippedCoord x z τ ν N 1))⟫ = (m 0 * c + m 1 * h) * (1 - chipY ν N) + (m 0 * c - m 1 * h) * chipY ν N := by
    rw [show chippedCoord x z τ ν N 1 = (1 - chipY ν N, chipY ν N, 0) from rfl, outer_shadow]; ring
  have v4 : ⟪m, sh 1 (atEdges (frame c h t b) (chippedCoord x z τ ν N 10))⟫ = (m 0 * c + m 1 * h) * chipY ν N + (m 0 * c - m 1 * h) * (1 - chipY ν N) := by
    rw [show chippedCoord x z τ ν N 10 = (chipY ν N, 1 - chipY ν N, 0) from rfl, outer_shadow]; ring
  obtain ⟨X, Y, H, hi, hX, hY, ⟨rfl, hXY, hF⟩ | ⟨hX1, hY1, hH, hH1, hXN, hYN⟩⟩ := coord_cases hx hz hτ hν hN i
  · rw [hi, inner_moved hc.ne' hh.ne']
    rcases face_pt S he he1 hν hN hF hX hY hXY hne rfl rfl with H | H | H | H | H
    · exact ⟨5, by rw [v0]; refine lt_of_eq_of_lt ?_ H; simp⟩
    · exact ⟨0, by rw [v1]; refine lt_of_eq_of_lt ?_ H; simp⟩
    · exact ⟨12, by rw [v2]; refine lt_of_eq_of_lt ?_ H; simp⟩
    · exact ⟨1, by rw [v3]; refine lt_of_eq_of_lt ?_ H; simp⟩
    · exact ⟨10, by rw [v4]; refine lt_of_eq_of_lt ?_ H; simp⟩
  · have hv := outer_shadow (c := c) (h := h) (t := t) (b := b) m X Y H
    rw [hi, inner_moved hc.ne' hh.ne']
    rcases high S he he1 (by linarith only [hg, t0, hs]) t1 hX hY hX1 hY1 hH hH1 hXN hYN hne rfl rfl with H | H | H | H
    · exact ⟨5, by rw [v0]; exact H⟩
    · exact ⟨0, by rw [v1]; exact H⟩
    · exact ⟨12, by rw [v2]; exact H⟩
    · exact ⟨i, by rw [hi, hv]; exact H⟩

end ChippedRupert
