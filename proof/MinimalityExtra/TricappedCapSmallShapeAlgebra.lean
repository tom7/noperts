module

public import MinimalityExtra

/-!
# Shape tests of a tricapped tetrahedron whose first cap number is at most one

Linear inequalities in the scalar products of the edges at the hub have a solution only if the shape passes some tests. This is elementary
algebra; the solid enters in `TricappedCapSmallShapeClosed`. The letters `d, s, p, q, r, h, H, j, z` are `d₁`, `d₂ / b₂₁`, `b₁₂ / d₁`,
`b₁₃ / d₁`, `b₂₃ / d₂`, `d₃ / b₃₂`, `b₃₁ / b₃₂`, `h / d₃` and `s / d₂`.
-/

@[expose] public section

namespace Minimality.CapSmall

/-- **The upper bound of `d₂` without the view through the hub.** -/
def PlainBoundTest (s r h H j d₂ : ℝ) : Prop :=
  d₂ < s / (1 - s * (1 - r)) + (H * s + (1 - s * (1 - r)) * (H - h + j)) / (j * (1 - s))

/-- The inequalities between the numbers of the shape. -/
structure Numbers (d s p q r h H j : ℝ) : Prop where
  d0 : 0 < d
  d1 : d ≤ 1
  s0 : 0 < s
  sp : s < p
  p1 : p < 1
  q0 : 0 < q
  pq : 1 < p + q
  h0 : 0 < h
  hr : h < r
  r1 : r < 1
  hH : h ≤ H
  j0 : 0 < j
  jh : j ≤ h

/-- The inequalities in the scalar products that every test uses. Here `x = l·a`, `y = l·b`, `U = w·a`, `f = -w·b`, `B = b·b` for the
edges `l, m, w` at the hub and `a = l - w`, `b = m - w`. -/
structure Ineqs (d s p q r h H j x y U f B : ℝ) : Prop where
  f0 : 0 < f
  rA : 0 ≤ U + s * f
  rE : 0 ≤ s * B - y - f
  rC : 0 ≤ H * (x - p * y) + (y + f) - p * B + (1 - h) * (U + p * f)
  rD : 0 ≤ (1 - r) * (x - p * y - p * f - (p + q - 1) * U - U) - (y + (p + q - 1) * f + f - p * B)
  rCL : 0 ≤ y + (p + q) * f - p * B
  rK : x - s * y ≤ s * (f + (1 - r) * U)
  rB : (1 - h + (1 - d) * j) * x ≤ (1 - p * d * j) * y

/-- What follows from these inequalities; `X = x - p y` and `V = f + (1 - r) U`. -/
structure Facts (d s p q r h H j x y U f : ℝ) : Prop where
  X0 : 0 < x - p * y
  y0 : 0 ≤ y
  U0 : U < 0
  cV : (1 - s * (1 - r)) * f ≤ f + (1 - r) * U
  V1 : f + (1 - r) * U ≤ ratioV1 s p q r h H * (x - p * y)
  F : f ≤ ratioF s p q r h H * (x - p * y)
  Y : ratioY d p h j * (x - p * y) ≤ y

variable {d s p q r h H j x y U f B T z : ℝ}

theorem Numbers.c0 (N : Numbers d s p q r h H j) : 0 < 1 - s * (1 - r) := by
  have := mul_le_mul_of_nonneg_left (show 1 - r ≤ 1 by linarith [N.h0, N.hr]) N.s0.le
  linarith [N.sp, N.p1]

theorem Numbers.gam (N : Numbers d s p q r h H j) : 0 < 1 - p * (1 - h + j) := by
  have := mul_le_mul_of_nonneg_left (show 1 - h + j ≤ 1 by linarith [N.jh]) (N.s0.trans N.sp).le
  linarith [N.p1]

theorem facts (N : Numbers d s p q r h H j) (R : Ineqs d s p q r h H j x y U f B) : Facts d s p q r h H j x y U f := by
  have c0 := N.c0
  have γ0 := N.gam
  obtain ⟨-, d1, s0, sp, p1, q0, pq, h0, hr, r1, hH, j0, jh⟩ := N
  obtain ⟨f0, rA, -, rC, rD, rCL, rK, rB⟩ := R
  have p0 : 0 < p := s0.trans sp
  have k0 : 0 < 1 - r := by linarith
  have k1 : 1 - r ≤ 1 := by linarith
  have g0 : 0 < 1 - p * (1 - r) := by
    have := mul_le_mul_of_nonneg_left k1 p0.le
    linarith
  have δ0 : 0 < r - h := by linarith
  have E0 : 0 < p + q - 1 := by linarith
  have D0 : 0 < p + q - p * (1 - r) := by
    have := mul_le_mul_of_nonneg_left k1 p0.le
    linarith
  have W0 : 0 < q + p * h := add_pos q0 (mul_pos p0 h0)
  have EW : 0 < (p + q - 1) * (q + p * h) := mul_pos E0 W0
  have H0 : 0 ≤ H := h0.le.trans hH
  obtain ⟨X, hX⟩ : ∃ X, X = x - p * y := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = f + (1 - r) * U := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = X - p * f - (p + q) * U := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = y + (p + q) * f - p * B := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (1 - r) * ρ - σ := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := by rw [hσ]; exact rCL
  have τ0 : 0 ≤ τ := by
    rw [hτ, hρ, hσ, hX]; linear_combination rD
  have ρ0 : 0 ≤ ρ := nonneg_of_mul_nonneg_right (show 0 ≤ (1 - r) * ρ by linarith) k0
  have cV : (1 - s * (1 - r)) * f ≤ V := by
    have e : V - (1 - s * (1 - r)) * f = (1 - r) * (U + s * f) := by rw [hV]; ring
    have := mul_nonneg k0.le rA
    linarith
  have V00 : 0 < V := (mul_pos c0 f0).trans_le cV
  have W2 : 0 ≤ (H + (1 - r)) * X - (p + q - 1) * V + (r - h) * (U + p * f) - τ := by
    have e : H * (x - p * y) + (y + f) - p * B + (1 - h) * (U + p * f) =
        (H + (1 - r)) * X - (p + q - 1) * V + (r - h) * (U + p * f) - τ := by
      rw [hτ, hρ, hσ, hV, hX]; ring
    linarith
  have W5 : (p + q - 1) * (q + p * h) * V ≤ ((H + (1 - r)) * (p + q - p * (1 - r)) + (r - h) * (1 - p * (1 - r))) * X := by
    have e : (p + q - p * (1 - r)) * ((H + (1 - r)) * X - (p + q - 1) * V + (r - h) * (U + p * f) - τ) =
        ((H + (1 - r)) * (p + q - p * (1 - r)) + (r - h) * (1 - p * (1 - r))) * X - (p + q - 1) * (q + p * h) * V -
          (r - h) * (1 - p * (1 - r)) * ρ - (p + q - p * (1 - r)) * τ := by
      rw [hρ, hV]; ring
    have := mul_nonneg D0.le W2
    have := mul_nonneg (mul_pos δ0 g0).le ρ0
    have := mul_nonneg D0.le τ0
    linarith
  have N1 : 0 < (H + (1 - r)) * (p + q - p * (1 - r)) + (r - h) * (1 - p * (1 - r)) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) D0.le) (mul_pos δ0 g0)
  have XP : 0 < X := pos_of_mul_pos_right ((mul_pos EW V00).trans_le W5) N1.le
  have hV1 : V ≤ ratioV1 s p q r h H * X := by
    have hV1a : V ≤ ((H + (1 - r)) * (p + q - p * (1 - r)) + (r - h) * (1 - p * (1 - r))) / ((p + q - 1) * (q + p * h)) * X := by
      rw [div_mul_eq_mul_div, le_div_iff₀ EW, mul_comm]; exact W5
    unfold ratioV1
    dsimp only
    split
    · rename_i hs
      rw [min_mul_of_nonneg _ _ XP.le]
      refine le_min hV1a ?_
      have d0 : 0 < p - s * (p + q) := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ d0]
      have e : (1 - s * (1 - r)) * X - V * (p - s * (p + q)) = (1 - s * (1 - r)) * ρ + (p + q - p * (1 - r)) * (U + s * f) := by
        rw [hρ, hV]; ring
      have := mul_nonneg c0.le ρ0
      have := mul_nonneg D0.le rA
      linarith
    · exact hV1a
  have ex : x = X + p * y := by rw [hX]; ring
  have K : X + (p - s) * y ≤ s * V := by
    rw [hV, hX]; linear_combination rK
  have yY0 : (1 - h + (1 - d) * j) * X ≤ (1 - p * (1 - h + j)) * y := by
    have e : (1 - p * d * j) * y - (1 - h + (1 - d) * j) * x = (1 - p * (1 - h + j)) * y - (1 - h + (1 - d) * j) * X := by
      rw [ex]; ring
    linarith
  have yY : ratioY d p h j * X ≤ y := by
    unfold ratioY
    rw [div_mul_eq_mul_div, div_le_iff₀ γ0]; linarith
  have Y0 : 0 ≤ ratioY d p h j := by
    refine div_nonneg ?_ γ0.le
    have := mul_nonneg (show 0 ≤ 1 - d by linarith) j0.le
    linarith
  have y0 : 0 ≤ y := (mul_nonneg Y0 XP.le).trans yY
  have U0 : U < 0 := by
    have e : (p + q - p * (1 - r)) * U = X - p * V - ρ := by rw [hρ, hV]; ring
    have i1 := mul_pos (sub_pos.2 sp) V00
    have i2 := mul_nonneg (sub_nonneg.2 sp.le) y0
    have : (p + q - p * (1 - r)) * U < 0 := by linarith
    exact neg_of_mul_neg_right this D0.le
  have hF1 : f ≤ (if (1 - r) * (p + q - 1) ≤ r - h then ((p + q) * H + (1 - h)) / ((p + q - 1) * (q + p * h))
      else (H + (1 - r)) / ((1 - s * (1 - r)) * (p + q - 1) - (p - s) * (r - h))) * X := by
    have W3 : (p + q - 1 - p * (r - h)) * f + ((1 - r) * (p + q - 1) - (r - h)) * U ≤ (H + (1 - r)) * X := by
      have e : (H + (1 - r)) * X - (p + q - 1) * V + (r - h) * (U + p * f) =
          (H + (1 - r)) * X - (p + q - 1 - p * (r - h)) * f - ((1 - r) * (p + q - 1) - (r - h)) * U := by
        rw [hV]; ring
      linarith
    split
    · rename_i hb
      rw [div_mul_eq_mul_div, le_div_iff₀ EW]
      have i1 := mul_le_mul_of_nonneg_left W3 (show 0 ≤ p + q by linarith)
      have i2 := mul_le_mul_of_nonneg_left (show (p + q) * U ≤ X - p * f by linarith) (sub_nonneg.2 hb)
      have e : f * ((p + q - 1) * (q + p * h)) =
          (p + q) * ((p + q - 1 - p * (r - h)) * f) + (r - h - (1 - r) * (p + q - 1)) * (p * f) := by ring
      have e' : ((p + q) * H + (1 - h)) * X = (p + q) * ((H + (1 - r)) * X) + (r - h - (1 - r) * (p + q - 1)) * X := by ring
      linear_combination i1 + i2 + e - e'
    · rename_i hb
      have hb' : r - h < (1 - r) * (p + q - 1) := not_le.1 hb
      have d0 : 0 < (1 - s * (1 - r)) * (p + q - 1) - (p - s) * (r - h) := by
        have i1 := mul_le_mul_of_nonneg_left hb'.le (sub_nonneg.2 sp.le)
        have e : (1 - s * (1 - r)) * (p + q - 1) - (p - s) * ((1 - r) * (p + q - 1)) = (1 - p * (1 - r)) * (p + q - 1) := by ring
        have := mul_pos g0 E0
        linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ d0]
      have i1 := mul_le_mul_of_nonneg_left (show -(s * f) ≤ U by linarith) (sub_nonneg.2 hb'.le)
      have e : f * ((1 - s * (1 - r)) * (p + q - 1) - (p - s) * (r - h)) =
          (p + q - 1 - p * (r - h)) * f - ((1 - r) * (p + q - 1) - (r - h)) * (s * f) := by ring
      linarith
  have hF : f ≤ ratioF s p q r h H * X := by
    unfold ratioF
    rw [min_mul_of_nonneg _ _ XP.le]
    refine le_min hF1 ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ c0, mul_comm]
    exact cV.trans hV1
  subst hX hV
  exact ⟨XP, y0, U0, cV, hV1, hF, yY⟩

theorem ratioF_pos (N : Numbers d s p q r h H j) (R : Ineqs d s p q r h H j x y U f B) : 0 < ratioF s p q r h H := by
  have F := facts N R
  exact pos_of_mul_pos_left (R.f0.trans_le F.F) F.X0.le

/-- The view through the hub and the row of the cap `6` there bound `d₂`. -/
theorem hubViewTest_of {d₂ : ℝ} (N : Numbers d s p q r h H j) (R : Ineqs d s p q r h H j x y U f B) (d20 : 0 ≤ d₂)
    (h5 : d₂ * (s * B - y - f + (1 - s * (1 - r)) * f) ≤ (1 - s * (1 - r)) * (T - x) + s * (f + (1 - r) * U))
    (hJ : T - x ≤ coefA d p q r * f - d ^ 2 * (x - p * y) + (1 - d) ^ 2 * U) : HubViewTest d s p q r h H d₂ := by
  have F := facts N R
  have F0 := ratioF_pos N R
  have c0 := N.c0
  have f0 := R.f0
  unfold HubViewTest
  set c := 1 - s * (1 - r) with hc
  set A := coefA d p q r
  set G := ratioF s p q r h H with hG
  have k0 : 0 < 1 - r := by linarith [N.r1]
  have Vf : s * (f + (1 - r) * U) < s * f :=
    mul_lt_mul_of_pos_left (by linarith [mul_neg_of_pos_of_neg k0 F.U0]) N.s0
  have XG : f / G ≤ x - p * y := by
    rw [div_le_iff₀ F0, mul_comm]; exact F.F
  have J : T - x ≤ A * f - d ^ 2 * (f / G) := by
    have := mul_le_mul_of_nonneg_left XG (sq_nonneg d)
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1 - d)) F.U0.le
    linarith
  have i1 := mul_le_mul_of_nonneg_left J c0.le
  have i2 := mul_nonneg d20 R.rE
  have key : d₂ * (c * f) < (A + s / c - d ^ 2 / G) * (c * f) := by
    have e : (A + s / c - d ^ 2 / G) * (c * f) = c * (A * f - d ^ 2 * (f / G)) + s * f := by
      have := c0.ne'
      have := F0.ne'
      field_simp
      ring
    rw [e]; linear_combination h5 + i1 + i2 + Vf
  exact lt_of_mul_lt_mul_right key (mul_pos c0 f0).le

/-- The row of the cap `4` at the end of the range bounds `d₂` without the view through the hub. -/
theorem plainBoundTest_of {d₂ : ℝ} (N : Numbers d s p q r h H j) (R : Ineqs d s p q r h H j x y U f B)
    (h5 : d₂ * (s * B - y - f + (1 - s * (1 - r)) * f) ≤ (1 - s * (1 - r)) * (T - x) + s * (f + (1 - r) * U))
    (h7 : j * (1 - s) * (T - x) ≤ H * (x - s * y) + (H - h + j) * (s * B - y - f + (1 - s) * f) - (H + j) * s * (U + f)) :
    PlainBoundTest s r h H j d₂ := by
  have F := facts N R
  have c0 := N.c0
  have f0 := R.f0
  have s0 := N.s0
  have s1 : 0 < 1 - s := by linarith [N.sp, N.p1]
  have H0 : 0 ≤ H := N.h0.le.trans N.hH
  have M0 : 0 ≤ H - h + j := by linarith [N.hH, N.j0]
  have j1 : 0 < j * (1 - s) := mul_pos N.j0 s1
  unfold PlainBoundTest
  set c := 1 - s * (1 - r) with hc
  set e := s * B - y - f with he
  have e0 : 0 ≤ e := R.rE
  have k0 : 0 < 1 - r := by linarith [N.r1]
  have Vf : s * (f + (1 - r) * U) < s * f := mul_lt_mul_of_pos_left (by linarith [mul_neg_of_pos_of_neg k0 F.U0]) s0
  have Uf : 0 ≤ U + f := by
    have := mul_le_of_le_one_left f0.le (show s ≤ 1 by linarith)
    linarith [R.rA]
  have i7 : j * (1 - s) * (T - x) ≤ H * (s * f) + (H - h + j) * (e + (1 - s) * f) := by
    have i1 := mul_le_mul_of_nonneg_left (show x - s * y ≤ s * f by linarith [R.rK]) H0
    have i2 := mul_nonneg (mul_nonneg (add_nonneg H0 N.j0.le) s0.le) Uf
    linarith
  have ec : 0 < e + c * f := add_pos_of_nonneg_of_pos e0 (mul_pos c0 f0)
  have key : d₂ * (e + c * f) * (j * (1 - s)) < (s / c + (H * s + c * (H - h + j)) / (j * (1 - s))) * (e + c * f) * (j * (1 - s)) := by
    have E : (s / c + (H * s + c * (H - h + j)) / (j * (1 - s))) * (e + c * f) * (j * (1 - s)) =
        c * (H * (s * f) + (H - h + j) * (e + (1 - s) * f)) + s * f * (j * (1 - s)) +
          (s * e * (j * (1 - s)) / c + H * s * e + c * (H - h + j) * (s * r * f)) := by
      have := c0.ne'
      have := N.j0.ne'
      have := s1.ne'
      field_simp
      rw [hc]; ring
    rw [E]
    have i1 := mul_le_mul_of_nonneg_right h5 j1.le
    have i2 := mul_le_mul_of_nonneg_left i7 c0.le
    have i3 := mul_lt_mul_of_pos_right Vf j1
    have i4 : 0 ≤ s * e * (j * (1 - s)) / c := div_nonneg (mul_nonneg (mul_nonneg s0.le e0) j1.le) c0.le
    have i5 : 0 ≤ H * s * e := mul_nonneg (mul_nonneg H0 s0.le) e0
    have i6 : 0 ≤ c * (H - h + j) * (s * r * f) :=
      mul_nonneg (mul_nonneg c0.le M0) (mul_nonneg (mul_nonneg s0.le (N.h0.trans N.hr).le) f0.le)
    linear_combination i1 + i2 + i3 + i4 + i5 + i6
  exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right key j1.le) ec.le

/-- A bound `T - p y ≤ G X` of the third ratio gives the comparison of the caps. -/
theorem capsTest_of {G : ℝ} (N : Numbers d s p q r h H j) (R : Ineqs d s p q r h H j x y U f B) (z0 : 0 < z) (T0 : 0 ≤ T)
    (rFL : (1 - s * (1 - r) + z) * ((H + (1 - h)) * T + y - (1 - h) * x) ≤
      (H + (1 - h) + j) * ((1 - s * (1 - r)) * T - s * (y - (1 - r) * x)))
    (ZR : T - p * y ≤ G * (x - p * y)) : CapsTest d s p r h H j z G := by
  have F := facts N R
  have c0 := N.c0
  have γ0 := N.gam
  have s0 := N.s0
  have p0 : 0 < p := s0.trans N.sp
  have H0 : 0 ≤ H := N.h0.le.trans N.hH
  have j0 := N.j0
  have d0 := N.d0
  have ε0 : 0 ≤ 1 - d := by linarith [N.d1]
  have b00 : 0 < 1 - h := by linarith [N.hr, N.r1]
  have k0 : 0 < 1 - r := by linarith [N.r1]
  have g0 : 0 < 1 - p * (1 - r) := by
    have := mul_le_mul_of_nonneg_left (show 1 - r ≤ 1 by linarith [N.h0, N.hr]) p0.le
    linarith [N.p1]
  have N0 : 0 < H + (1 - h) + j := by linarith
  have cz : 0 < 1 - s * (1 - r) + z := by linarith
  have XP := F.X0
  have y0 := F.y0
  have x0 : 0 < x := by linarith [mul_nonneg p0.le y0]
  have B00 : 0 < (1 - p * (1 - r)) * ratioY d p h j - (1 - r) := by
    have e : (1 - p * (1 - r)) * ratioY d p h j - (1 - r) =
        (r - h + (1 - r) * p * j + (1 - p * (1 - r)) * ((1 - d) * j)) / (1 - p * (1 - h + j)) := by
      unfold ratioY
      rw [eq_div_iff γ0.ne']
      linear_combination (1 - p * (1 - r)) * div_mul_cancel₀ (1 - h + (1 - d) * j) γ0.ne'
    rw [e]
    refine div_pos (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by linarith [N.hr]) ?_) ?_) γ0
    · exact (mul_pos (mul_pos k0 p0) j0).le
    · exact mul_nonneg g0.le (mul_nonneg ε0 j0.le)
  have yB : ((1 - p * (1 - r)) * ratioY d p h j - (1 - r)) * (x - p * y) ≤ y - (1 - r) * x := by
    have := mul_le_mul_of_nonneg_left F.Y g0.le
    linear_combination this
  have FL : (H + (1 - h) + j) * (s * (y - (1 - r) * x)) + (1 - s * (1 - r) + z) * (y - (1 - h) * x) ≤
      ((1 - s * (1 - r)) * j - (H + (1 - h)) * z) * T := by
    linear_combination rFL
  have yb : 0 ≤ y - (1 - h) * x := by
    have i1 := mul_nonneg (mul_nonneg (mul_nonneg p0.le d0.le) j0.le) y0
    have i2 := mul_nonneg (mul_nonneg ε0 j0.le) x0.le
    linear_combination R.rB + i1 + i2
  have yk : 0 < y - (1 - r) * x := (mul_pos B00 XP).trans_le yB
  have simple : 0 < (1 - s * (1 - r)) * j - (H + (1 - h)) * z := by
    have i1 : 0 < (H + (1 - h) + j) * (s * (y - (1 - r) * x)) := mul_pos N0 (mul_pos s0 yk)
    have i2 := mul_nonneg cz.le yb
    exact pos_of_mul_pos_left (show 0 < ((1 - s * (1 - r)) * j - (H + (1 - h)) * z) * T by linarith) T0
  have γX : (1 - d) * j * (x - p * y) ≤ (1 - p * j) * y - (1 - h) * x := by
    have i1 : 0 ≤ (1 - p * d * j) * y - (1 - h + (1 - d) * j) * x := sub_nonneg.2 R.rB
    linear_combination i1
  unfold CapsTest
  refine le_of_mul_le_mul_right ?_ XP
  have i1 := mul_le_mul_of_nonneg_left ZR simple.le
  have i2 := mul_le_mul_of_nonneg_left γX cz.le
  have i3 := mul_le_mul_of_nonneg_left yB (mul_nonneg N0.le s0.le)
  have i4 := mul_le_mul_of_nonneg_left F.Y (mul_nonneg N0.le (mul_nonneg p0.le z0.le))
  linear_combination FL + i1 + i2 + i3 + i4

theorem ratioTest_of (N : Numbers d s p q r h H j) (R : Ineqs d s p q r h H j x y U f B) : RatioTest d s p q r h H j := by
  have F := facts N R
  have K : x - p * y + (p - s) * y ≤ s * (f + (1 - r) * U) := by linear_combination R.rK
  unfold RatioTest
  refine le_of_mul_le_mul_right (le_trans ?_ F.V1) F.X0
  rw [div_mul_eq_mul_div, div_le_iff₀ N.s0]
  have := mul_le_mul_of_nonneg_left F.Y (sub_nonneg.2 N.sp.le)
  linear_combination this + K

/-- The row of the cap `4` at the end of the range bounds the third ratio. -/
theorem le_boundW (N : Numbers d s p q r h H j) (R : Ineqs d s p q r h H j x y U f B) (z0 : 0 < z)
    (h7 : j * (1 - s) * (T - x) ≤ H * (x - s * y) + (H - h + j) * (s * B - y - f + (1 - s) * f) - (H + j) * s * (U + f))
    (h1 : z * (T - x) ≤ x - s * y) : T - p * y ≤ boundW s p q r h H j z * (x - p * y) := by
  have F := facts N R
  have f0 := R.f0
  have s0 := N.s0
  have p0 : 0 < p := s0.trans N.sp
  have s1 : 0 < 1 - s := by linarith [N.sp, N.p1]
  have H0 : 0 ≤ H := N.h0.le.trans N.hH
  have M0 : 0 ≤ H - h + j := by linarith [N.hH, N.j0]
  have j1 : 0 < j * (1 - s) := mul_pos N.j0 s1
  have XV : x - s * y ≤ s * (ratioV1 s p q r h H * (x - p * y)) := R.rK.trans (mul_le_mul_of_nonneg_left F.V1 s0.le)
  unfold boundW
  rw [min_mul_of_nonneg _ _ F.X0.le]
  refine le_min ?_ ?_
  · have Uf : 0 ≤ U + f := by
      have := mul_le_of_le_one_left f0.le (show s ≤ 1 by linarith)
      linarith [R.rA]
    have Bf : s * B - y - f + (1 - s) * f ≤ s * q / p * (ratioF s p q r h H * (x - p * y)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left F.F (div_pos (mul_pos s0 N.q0) p0).le)
      rw [div_mul_eq_mul_div, le_div_iff₀ p0]
      have i1 := mul_nonneg s0.le R.rCL
      have i2 := mul_nonneg (sub_nonneg.2 N.sp.le) F.y0
      linear_combination i1 + i2
    have key : j * (1 - s) * (T - x) ≤ (H * s * ratioV1 s p q r h H + (H - h + j) * s * q * ratioF s p q r h H / p) * (x - p * y) := by
      have i1 := mul_le_mul_of_nonneg_left XV H0
      have i2 := mul_le_mul_of_nonneg_left Bf M0
      have i3 := mul_nonneg (mul_nonneg (add_nonneg H0 N.j0.le) s0.le) Uf
      have e : (H - h + j) * (s * q / p * (ratioF s p q r h H * (x - p * y))) =
          (H - h + j) * s * q * ratioF s p q r h H / p * (x - p * y) := by ring
      linear_combination h7 + i1 + i2 + i3 + e
    have : T - x ≤ (H * s * ratioV1 s p q r h H + (H - h + j) * s * q * ratioF s p q r h H / p) / (j * (1 - s)) * (x - p * y) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ j1, mul_comm]; exact key
    linear_combination this
  · have : T - x ≤ s * ratioV1 s p q r h H / z * (x - p * y) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ z0, mul_comm]
      linear_combination h1 + XV
    linear_combination this

/-- **The tests without the view through the hub.** -/
theorem plainTests_of (N : Numbers d s p q r h H j) (R : Ineqs d s p q r h H j x y U f B) (z0 : 0 < z) (T0 : 0 ≤ T)
    (rFL : (1 - s * (1 - r) + z) * ((H + (1 - h)) * T + y - (1 - h) * x) ≤
      (H + (1 - h) + j) * ((1 - s * (1 - r)) * T - s * (y - (1 - r) * x)))
    (h7 : j * (1 - s) * (T - x) ≤ H * (x - s * y) + (H - h + j) * (s * B - y - f + (1 - s) * f) - (H + j) * s * (U + f))
    (h1 : z * (T - x) ≤ x - s * y) : PlainTests d s p q r h H j z :=
  ⟨ratioTest_of N R, capsTest_of N R z0 T0 rFL (le_boundW N R z0 h7 h1)⟩

/-- **The tests with the view through the hub.** -/
theorem hubTests_of (N : Numbers d s p q r h H j) (R : Ineqs d s p q r h H j x y U f B) (z0 : 0 < z) (T0 : 0 ≤ T)
    (rFL : (1 - s * (1 - r) + z) * ((H + (1 - h)) * T + y - (1 - h) * x) ≤
      (H + (1 - h) + j) * ((1 - s * (1 - r)) * T - s * (y - (1 - r) * x)))
    (h7 : j * (1 - s) * (T - x) ≤ H * (x - s * y) + (H - h + j) * (s * B - y - f + (1 - s) * f) - (H + j) * s * (U + f))
    (h1 : z * (T - x) ≤ x - s * y)
    (hJ : T - x ≤ coefA d p q r * f - d ^ 2 * (x - p * y) + (1 - d) ^ 2 * U)
    (rF : s * (1 - r) < z → 0 ≤ (y - s * B + s * (1 - r) * f) - (1 - r) * (x - s * y - s * (f + (1 - r) * U)) +
      z / s * ((1 - s * (1 - r)) * T - s * (y - (1 - r) * x))) : HubTests d s p q r h H j z := by
  have F := facts N R
  have c0 := N.c0
  have s0 := N.s0
  have p0 : 0 < p := s0.trans N.sp
  have XP := F.X0
  have A0 : 0 ≤ coefA d p q r := by
    unfold coefA
    dsimp only
    have w0 : 0 ≤ max q ((1 - d) / d * r / (1 - r)) := N.q0.le.trans (le_max_left _ _)
    have i1 := mul_nonneg (mul_nonneg (sq_nonneg d) w0) (show 0 ≤ p + q by linarith [N.pq])
    have i2 := mul_nonneg (mul_nonneg N.d0.le (sub_nonneg.2 N.d1)) (add_nonneg w0 N.q0.le)
    linarith [sq_nonneg (1 - d)]
  have Uf := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1 - d)) F.U0.le
  have ZJ : T - p * y ≤ boundJ d s p q r h H * (x - p * y) := by
    have := mul_le_mul_of_nonneg_left F.F A0
    unfold boundJ
    linear_combination hJ + this + Uf
  refine ⟨ratioTest_of N R, capsTest_of N R z0 T0 rFL ?_, fun hz => ?_⟩
  · rw [min_mul_of_nonneg _ _ XP.le]
    exact le_min ZJ (le_boundW N R z0 h7 h1)
  set A := coefA d p q r with hA
  have k0 : 0 < 1 - r := by linarith [N.r1]
  have g0 : 0 < 1 - p * (1 - r) := by
    have := mul_le_mul_of_nonneg_left (show 1 - r ≤ 1 by linarith [N.h0, N.hr]) p0.le
    linarith [N.p1]
  set c := 1 - s * (1 - r) with hc
  set X := x - p * y with hX
  set V := f + (1 - r) * U with hV
  set ρ := X - p * f - (p + q) * U with hρ
  set σ := y + (p + q) * f - p * B with hσ
  set τ := (1 - r) * ρ - σ with hτ
  have τ0 : 0 ≤ τ := by
    rw [hτ, hρ, hσ, hX]; linear_combination R.rD
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = s * V - X - (p - s) * y := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ, hX]; linear_combination R.rK
  have id : (y - s * B + s * (1 - r) * f) - (1 - r) * (x - s * y - s * V) + z / s * (c * T - s * (y - (1 - r) * x)) =
      -(c / p + z * c / s) * X + (z - s * (p + q - 1) / p) * V + z * c / s * (T - p * y) - s / p * τ -
        ((1 - p * (1 - r)) / p + z / s) * Q := by
    have := p0.ne'
    have := s0.ne'
    rw [hQ, hτ, hρ, hσ, hV, hX, hc]
    field_simp
    ring
  have Fr := rF hz
  have z1 : 0 < z := z0
  have Zc : T - p * y ≤ (1 - d ^ 2) * X + A * (V / c) := by
    have i1 : f ≤ V / c := by rw [le_div_iff₀ c0, mul_comm]; exact F.cV
    have := mul_le_mul_of_nonneg_left i1 A0
    rw [hX] at *
    linear_combination hJ + this + Uf
  have zc : 0 < z * c / s := div_pos (mul_pos z1 c0) s0
  have i1 := mul_le_mul_of_nonneg_left Zc zc.le
  have e1 : z * c / s * ((1 - d ^ 2) * X + A * (V / c)) = z * c / s * X - z * c * d ^ 2 / s * X + z * (A / s) * V := by
    have := c0.ne'
    have := s0.ne'
    field_simp
  have i2 := mul_nonneg (div_pos s0 p0).le τ0
  have i3 := mul_nonneg (add_pos (div_pos g0 p0) (div_pos z1 s0)).le Q0
  have main : (c / p + z * c * d ^ 2 / s) * X ≤ (z * (1 + A / s) - s * (p + q - 1) / p) * V := by
    linear_combination Fr + id + i1 + e1 + i2 + i3
  have lhs : 0 < c / p + z * c * d ^ 2 / s :=
    add_pos (div_pos c0 p0) (div_pos (mul_pos (mul_pos z1 c0) (pow_pos N.d0 2)) s0)
  have V00 : 0 < V := (mul_pos c0 R.f0).trans_le F.cV
  have K0 : 0 ≤ z * (1 + A / s) - s * (p + q - 1) / p := by
    by_contra hc'
    have := mul_nonpos_of_nonpos_of_nonneg (not_le.1 hc').le V00.le
    have := mul_pos lhs XP
    linarith
  refine le_of_mul_le_mul_right ?_ XP
  rw [mul_assoc (z * (1 + A / s) - s * (p + q - 1) / p)]
  exact main.trans (mul_le_mul_of_nonneg_left F.V1 K0)

/-! The inequalities between the numbers and in the scalar products can hold together:
`d, s, p, q, r, t, h = 1/2, 7/10, 3/4, 4/5, 3/5, 3/5, 2/5` and `d₃ = 2`. -/
example : Numbers (1 / 2) (7 / 10) (3 / 4) (4 / 5) (3 / 5) (2 / 5) (2 / 3) (1 / 5) := by
  constructor <;> norm_num

example : Ineqs (1 / 2) (7 / 10) (3 / 4) (4 / 5) (3 / 5) (2 / 5) (2 / 3) (1 / 5) (19 / 10) 2 (-3 / 10) 1 (47 / 10) := by
  constructor <;> norm_num

end Minimality.CapSmall
