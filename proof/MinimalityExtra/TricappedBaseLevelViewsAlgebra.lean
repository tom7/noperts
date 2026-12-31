module

public import Mathlib.Tactic

/-!
# The numbers in the views with two corners of the base at one height

Real numbers only. In the solid, `x = l·a`, `y = l·b`, `U = w·a`, `f = -w·b`, `B = b·b` and `T = l·l` for the edges `l, m, w` at the hub and
`a = l - w`, `b = m - w`.
-/

@[expose] public section

namespace MinimalityExtra.TricappedBaseLevel

/-- The signs that follow from the rows, and the comparison of the two ends of the family of views. -/
theorem key {s p r h d H j z x y U f B T : ℝ} (s0 : 0 < s) (sp : s < p) (p1 : p ≤ 1) (h0 : 0 < h) (hr : h < r) (r1 : r < 1)
    (d0 : 0 ≤ d) (d1 : d ≤ 1) (H0 : 0 < H) (j0 : 0 < j) (jh : j ≤ h) (z0 : 0 < z) (f0 : 0 < f) (B0 : 0 < B) (T0 : 0 < T)
    (gram : (y + f) ^ 2 ≤ B * (x - U))
    (rA : 0 ≤ U + s * f) (rE : 0 ≤ s * B - y - f)
    (rC : 0 ≤ H * (x - p * y) + (y + f) - p * B + (1 - h) * (U + p * f))
    (rB : (1 - h + (1 - d) * j) * x ≤ (1 - p * d * j) * y)
    (rF : (1 - s * (1 - r) + z) * ((H + (1 - h)) * T + y - (1 - h) * x) ≤
      (H + (1 - h) + j) * ((1 - s * (1 - r)) * T - s * (y - (1 - r) * x))) :
    0 < y ∧ y + f < B ∧
    (x - (y / (B - (1 - h) * (y + f))) * ((y + f) - (1 - h) * (x - U))
        - j / H * ((T - x) + (y / (B - (1 - h) * (y + f))) * (f + (1 - h) * U))) / (1 + (1 - h) / H + j / H) <
      (x - (y / B) * (y + f) - z * ((T - x) + (y / B) * f)) / (1 - s * (1 - r) + z) := by
  have s1 : s < 1 := sp.trans_le p1
  have p0 : 0 < p := s0.trans sp
  have h1 : h < 1 := hr.trans r1
  have eta : 0 < 1 - h := by linarith
  have sB : s * B < p * B := mul_lt_mul_of_pos_right sp B0
  have pK : 0 < p * B - (y + f) := by linarith
  have KB : y + f < B := by
    have := mul_lt_mul_of_pos_right s1 B0
    linarith
  have pj : p * d * j ≤ d * j := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p1 d0) j0.le
    linarith
  have c1 : 0 < 1 - h + (1 - d) * j := by
    have := mul_nonneg (sub_nonneg.2 d1) j0.le
    linarith
  have c12 : 1 - h + (1 - d) * j ≤ 1 - p * d * j := by linarith
  have y0 : 0 < y := by
    by_contra hy
    rw [not_lt] at hy
    have xy : x ≤ y := le_of_mul_le_mul_left (rB.trans (mul_le_mul_of_nonpos_right c12 hy)) c1
    have X : x - p * y ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 p1) hy
      linarith
    obtain ⟨k, hk⟩ : ∃ k, y + f = k * B := ⟨(y + f) / B, (div_mul_cancel₀ _ B0.ne').symm⟩
    have ks : k ≤ s := le_of_mul_le_mul_right (by linarith : k * B ≤ s * B) B0
    have Ux : U ≤ x - k * (y + f) := by
      have : k * (y + f) ≤ x - U := by
        refine le_of_mul_le_mul_left ?_ B0
        have e : B * (k * (y + f)) = (y + f) ^ 2 := by rw [hk]; ring
        linarith
      linarith
    have kp : 0 ≤ p - k := by linarith
    have W : U + p * f ≤ p * B - (y + f) := by
      have m : U + p * f ≤ (p - k) * f + (1 - k) * y := by linarith
      refine m.trans ?_
      rcases le_or_gt f B with c | c
      · have a1 := mul_le_mul_of_nonneg_left c kp
        have a2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - k by linarith) hy
        linear_combination a1 + a2 + hk
      · have a1 := mul_nonneg B0.le (sq_nonneg (1 - k))
        have a2 := mul_nonneg (sub_nonneg.2 p1) (sub_nonneg.2 c.le)
        have e : y = k * B - f := by linarith
        rw [e]
        linear_combination a1 + a2
    have a1 := mul_le_mul_of_nonneg_left W eta.le
    have a2 := mul_pos h0 pK
    have a3 := mul_nonpos_of_nonneg_of_nonpos H0.le X
    linarith
  have c2 : (1 - p * d * j) * y ≤ y := by
    have := mul_nonneg (mul_nonneg (mul_nonneg p0.le d0) j0.le) y0.le
    linarith
  have ex : (1 - h) * x ≤ y := by
    rcases le_or_gt x 0 with c | c
    · exact (mul_nonpos_of_nonneg_of_nonpos eta.le c).trans y0.le
    · have := mul_nonneg (mul_nonneg (sub_nonneg.2 d1) j0.le) c.le
      linarith
  have rx : 0 < y - (1 - r) * x := by
    rcases le_or_gt x 0 with c | c
    · have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - r by linarith) c
      linarith
    · have := mul_lt_mul_of_pos_right (show 1 - r < 1 - h by linarith) c
      linarith
  refine ⟨y0, KB, ?_⟩
  have K0 : 0 < y + f := by linarith
  set D := B - (1 - h) * (y + f) with hD
  have DK : h * (y + f) ≤ D := by rw [hD]; linarith
  have D0 : 0 < D := (mul_pos h0 K0).trans_le DK
  have DB : D ≤ B := by
    have := mul_nonneg eta.le K0.le
    rw [hD]; linarith
  set Y := y / D with hY
  have Y0 : 0 < Y := div_pos y0 D0
  have YD : Y * D = y := div_mul_cancel₀ _ D0.ne'
  set V := y / B with hV
  have V0 : 0 < V := div_pos y0 B0
  have VB : V * B = y := div_mul_cancel₀ _ B0.ne'
  have VY : V ≤ Y := by
    rw [hV, hY]
    exact div_le_div_of_nonneg_left y0.le D0 DB
  set α := 1 - s * (1 - r) with hα
  have α0 : 0 < α := by
    have := mul_le_mul_of_nonneg_left (show 1 - r ≤ 1 by linarith) s0.le
    rw [hα]; linarith
  set g := 1 / H with hg
  have g0 : 0 < g := div_pos one_pos H0
  have gH : g * H = 1 := by rw [hg]; field_simp
  set lam := j / H with hl
  have l0 : 0 < lam := div_pos j0 H0
  have elam : lam = g * j := by rw [hl, hg]; ring
  have eβ : (1 - h) / H = g * (1 - h) := by rw [hg]; ring
  rw [eβ]
  set β := 1 + g * (1 - h) with hβ
  have β0 : 0 < β := by
    have := mul_pos g0 eta
    rw [hβ]; linarith
  have A0 : 0 < α + z := by linarith
  have B1 : 0 < β + lam := by linarith
  -- the row along `l`
  have row : (α + z) * (β * T + g * (y - (1 - h) * x)) ≤ (β + lam) * (α * T - s * (y - (1 - r) * x)) := by
    have k := mul_le_mul_of_nonneg_left rF g0.le
    have e1 : g * ((α + z) * ((H + (1 - h)) * T + y - (1 - h) * x)) = (α + z) * (β * T + g * (y - (1 - h) * x)) := by
      rw [hβ]; linear_combination ((α + z) * T) * gH
    have e2 : g * ((H + (1 - h) + j) * (α * T - s * (y - (1 - r) * x))) = (β + lam) * (α * T - s * (y - (1 - r) * x)) := by
      rw [hβ, elam]; linear_combination (α * T - s * (y - (1 - r) * x)) * gH
    rwa [e1, e2] at k
  have cross : β * z < α * lam := by
    have a1 := mul_pos B1 (mul_pos s0 rx)
    have a2 := mul_nonneg A0.le (mul_nonneg g0.le (sub_nonneg.2 ex))
    refine lt_of_mul_lt_mul_right (?_ : β * z * T < α * lam * T) T0.le
    linear_combination a1 + a2 + row
  set Fl := x - s * y - z * (T - x) with hFl
  set Wl := x + g * y - lam * (T - x) with hWl
  have rl : Wl / (β + lam) ≤ Fl / (α + z) := by
    rw [div_le_div_iff₀ B1 A0]
    have e1 : Wl = (β + lam) * (x - T) + (β * T + g * (y - (1 - h) * x)) := by rw [hWl, hβ]; ring
    have e2 : Fl = (α + z) * (x - T) + (α * T - s * (y - (1 - r) * x)) := by rw [hFl, hα]; ring
    rw [e1, e2]
    linear_combination row
  set F0 := x - V * (y + f) - z * ((T - x) + V * f) with hF0
  set We := x - Y * ((y + f) - (1 - h) * (x - U)) - lam * ((T - x) + Y * (f + (1 - h) * U)) with hWe
  have Ml : Fl - V * f * z ≤ F0 := by
    have a1 := mul_nonneg V0.le rE
    have e : F0 - (Fl - V * f * z) = V * (s * B - y - f) := by
      rw [hF0, hFl]; linear_combination (-s) * VB
    linarith
  have Wm : We < Wl - V * f * lam := by
    have br : lam * f < g * D + (y + f) - (1 - h) * x + (1 - h) * U + lam * (f + (1 - h) * U) := by
      have a1 := mul_le_mul_of_nonneg_left DK g0.le
      have a2 : lam ≤ g * h := by rw [elam]; exact mul_le_mul_of_nonneg_left jh g0.le
      have a3 := mul_le_mul_of_nonneg_right a2 K0.le
      have a4 := mul_le_mul_of_nonneg_left (show f ≤ y + f by linarith) l0.le
      have a5 := mul_le_mul_of_nonneg_left (show -(s * f) ≤ U by linarith) (mul_nonneg eta.le (show 0 ≤ 1 + lam by linarith))
      have a6 : 0 < (1 - (1 - h) * s) * (f + lam * f) := by
        have := mul_le_of_le_one_left s0.le (show 1 - h ≤ 1 by linarith)
        exact mul_pos (by linarith) (add_pos f0 (mul_pos l0 f0))
      linear_combination a1 + a3 + a4 + a5 + a6 + ex
    have e : Wl - We = Y * (g * D + (y + f) - (1 - h) * x + (1 - h) * U + lam * (f + (1 - h) * U)) := by
      rw [hWl, hWe]; linear_combination (-g) * YD
    have b1 := mul_lt_mul_of_pos_left br Y0
    have b2 := mul_le_mul_of_nonneg_right VY (mul_pos l0 f0).le
    linarith
  have frac : V * f * z / (α + z) ≤ V * f * lam / (β + lam) := by
    rw [div_le_div_iff₀ A0 B1]
    have := mul_le_mul_of_nonneg_left cross.le (mul_pos V0 f0).le
    linear_combination this
  calc We / (β + lam) < (Wl - V * f * lam) / (β + lam) := div_lt_div_of_pos_right Wm B1
    _ = Wl / (β + lam) - V * f * lam / (β + lam) := sub_div _ _ _
    _ ≤ Fl / (α + z) - V * f * z / (α + z) := sub_le_sub rl frac
    _ = (Fl - V * f * z) / (α + z) := (sub_div _ _ _).symm
    _ ≤ F0 / (α + z) := div_le_div_of_nonneg_right Ml A0.le

/-- The signs of the coefficients of a view of the family in the basis `l, m, w`. -/
theorem coeffs {s y f B δ : ℝ} (s1 : s < 1) (f0 : 0 < f) (y0 : 0 < y) (rE : 0 ≤ s * B - y - f) (KB : y + f < B)
    (δ0 : 0 < δ) (δ1 : δ < 1) :
    0 < B - δ * (y + f) ∧ 0 < y / (B - δ * (y + f)) ∧ (1 - δ) * (y / (B - δ * (y + f))) < 1 ∧
      y / (B - δ * (y + f)) < s * (1 + δ * (y / (B - δ * (y + f)))) := by
  have K0 : 0 < y + f := by linarith
  have D0 : 0 < B - δ * (y + f) := by
    have := mul_le_of_le_one_left K0.le δ1.le
    linarith
  set Y := y / (B - δ * (y + f)) with hY
  have YD : Y * (B - δ * (y + f)) = y := div_mul_cancel₀ _ D0.ne'
  refine ⟨D0, div_pos y0 D0, ?_, ?_⟩
  · refine lt_of_mul_lt_mul_right (?_ : (1 - δ) * Y * (B - δ * (y + f)) < 1 * (B - δ * (y + f))) D0.le
    have a1 := mul_pos (sub_pos.2 δ1) f0
    have e : (1 - δ) * Y * (B - δ * (y + f)) = (1 - δ) * y := by rw [mul_assoc, YD]
    rw [e]; linarith
  · refine lt_of_mul_lt_mul_right (?_ : Y * (B - δ * (y + f)) < s * (1 + δ * Y) * (B - δ * (y + f))) D0.le
    have a1 := mul_pos (mul_pos δ0 f0) (sub_pos.2 s1)
    have a2 := mul_lt_of_lt_one_left f0 δ1
    have e : s * (1 + δ * Y) * (B - δ * (y + f)) = s * (B - δ * (y + f)) + s * δ * (Y * (B - δ * (y + f))) := by ring
    rw [e, YD]
    linarith

end MinimalityExtra.TricappedBaseLevel
