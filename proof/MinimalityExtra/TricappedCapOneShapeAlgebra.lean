module

public import MinimalityExtra

/-!
# The shape tests of a tricapped tetrahedron whose first cap number is one

Ten inequalities in the scalar products of the edges at the hub have a solution only if the shape satisfies `Tests`. This is elementary
algebra; the solid enters in `TricappedCapOneShapeClosed`.
-/

@[expose] public section

namespace Minimality.CapOne

/-- **The inequalities imply the tests.** Here `x = l·a`, `y = l·b`, `U = w·a`, `f = -w·b`, `B = b·b`, `T = l·l` for the edges `l, m, w`
at the hub and `a = l - w`, `b = m - w`. The second conclusion is the simplest of the tests. -/
theorem tests_of_inequalities {s p q r h H j z x y f U B T : ℝ} (s0 : 0 < s) (sp : s < p) (p1 : p < 1) (q0 : 0 < q) (pq : 1 < p + q)
    (h0 : 0 ≤ h) (hr : h < r) (r1 : r < 1) (H0 : 0 ≤ H) (j0 : 0 ≤ j) (jh : j ≤ h) (z0 : 0 ≤ z)
    (f0 : 0 ≤ f) (T0 : 0 ≤ T) (aa : 0 < x - U)
    (rA : 0 ≤ U + s * f)
    (rB : (1 - h) * x ≤ (1 - p * j) * y)
    (rC : 0 ≤ H * (x - p * y) + (y + f) - p * B + (1 - h) * (U + p * f))
    (rD : 0 ≤ (1 - r) * (x - p * y - p * f - (p + q - 1) * U - U) - (y + (p + q - 1) * f + f - p * B))
    (rCL : 0 ≤ y + (p + q) * f - p * B)
    (rJ : T - p * y ≤ q * (p * B - y))
    (rK : x - s * y ≤ s * (f + (1 - r) * U))
    (rFL : (1 - s * (1 - r) + z) * ((H + (1 - h)) * T + y - (1 - h) * x) ≤
      (H + (1 - h) + j) * ((1 - s * (1 - r)) * T - s * (y - (1 - r) * x)))
    (rF : s * (1 - r) < z → 0 ≤ (y - s * B + s * (1 - r) * f) - (1 - r) * (x - s * y - s * (f + (1 - r) * U)) +
      z / s * ((1 - s * (1 - r)) * T - s * (y - (1 - r) * x))) :
    Tests s p q r h H j z ∧ (H + (1 - h)) * z < (1 - s * (1 - r)) * j := by
  let k := 1 - r
  let b0 := 1 - h
  let δ := r - h
  let P := p + q
  let E := P - 1
  let c := 1 - s * k
  let g := 1 - p * k
  let D := P - p * k
  let n := H + b0
  let N := n + j
  let γ := 1 - p * (b0 + j)
  let Y0 := b0 / γ
  let B0 := (δ + k * p * j) / γ
  let V0 := (1 + (p - s) * Y0) / s
  let V1a := ((H + k) * D + δ * g) / (E * (q + p * h))
  let V1 := if s * P < p then min V1a (c / (p - s * P)) else V1a
  let F1 := if k * E ≤ δ then (P * H + b0) / (E * (q + p * h)) else (H + k) / (c * E - (p - s) * δ)
  let R := q * P * min (V1 / c) F1
  have hk : k = 1 - r := rfl
  have hb0 : b0 = 1 - h := rfl
  have hδ : δ = r - h := rfl
  have hP : P = p + q := rfl
  have hE : E = P - 1 := rfl
  have hc : c = 1 - s * k := rfl
  have hg : g = 1 - p * k := rfl
  have hD : D = P - p * k := rfl
  have hn : n = H + b0 := rfl
  have hN : N = n + j := rfl
  have hγ : γ = 1 - p * (b0 + j) := rfl
  -- the signs of the constants
  have p0 : 0 < p := s0.trans sp
  have k0 : 0 < k := by rw [hk]; linarith
  have k1 : k ≤ 1 := by rw [hk]; linarith
  have c0 : 0 < c := by
    have := mul_le_mul_of_nonneg_left k1 s0.le
    rw [hc]; linarith
  have g0 : 0 < g := by
    have := mul_le_mul_of_nonneg_left k1 p0.le
    rw [hg]; linarith
  have δ0 : 0 < δ := by rw [hδ]; linarith
  have E0 : 0 < E := by rw [hE, hP]; linarith
  have P0 : 0 < P := by rw [hP]; linarith
  have D0 : 0 < D := by
    have := mul_le_mul_of_nonneg_left k1 p0.le
    rw [hD, hP]; linarith
  have b00 : 0 < b0 := by rw [hb0]; linarith
  have W0 : 0 < q + p * h := by have := mul_nonneg p0.le h0; linarith
  have EW : 0 < E * (q + p * h) := mul_pos E0 W0
  have γ0 : 0 < γ := by
    have := mul_le_mul_of_nonneg_left (show b0 + j ≤ 1 by rw [hb0]; linarith) p0.le
    rw [hγ]; linarith
  have N0 : 0 < N := by rw [hN, hn]; linarith
  -- the unknowns
  obtain ⟨X, hX⟩ : ∃ X, X = x - p * y := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = f + k * U := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = X - p * f - P * U := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = y + P * f - p * B := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = k * ρ - σ := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := by rw [hσ, hP]; exact rCL
  have τ0 : 0 ≤ τ := by
    rw [hτ, hρ, hσ, hX, hk, hP]; linear_combination rD
  have ρ0 : 0 ≤ ρ := nonneg_of_mul_nonneg_right (show 0 ≤ k * ρ by linarith) k0
  have cV : c * f ≤ V := by
    have e : V - c * f = k * (U + s * f) := by rw [hV, hc]; ring
    have := mul_nonneg k0.le rA
    linarith
  have V00 : 0 ≤ V := (mul_nonneg c0.le f0).trans cV
  -- the inequality of the cap `4`, in two forms
  have W2 : 0 ≤ (H + k) * X - E * V + δ * (U + p * f) - τ := by
    have e : H * (x - p * y) + (y + f) - p * B + (1 - h) * (U + p * f) = (H + k) * X - E * V + δ * (U + p * f) - τ := by
      rw [hτ, hρ, hσ, hV, hX, hE, hδ, hk]; ring
    linarith
  have W4 : E * (q + p * h) * V + δ * g * ρ + D * τ ≤ ((H + k) * D + δ * g) * X := by
    have e : D * ((H + k) * X - E * V + δ * (U + p * f) - τ) =
        ((H + k) * D + δ * g) * X - E * (q + p * h) * V - δ * g * ρ - D * τ := by
      rw [hρ, hV, hD, hg, hδ, hE, hP, hk]; ring
    have := mul_nonneg D0.le W2
    linarith
  have N1 : 0 < (H + k) * D + δ * g := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) D0.le) (mul_pos δ0 g0)
  have W5 : E * (q + p * h) * V ≤ ((H + k) * D + δ * g) * X := by
    have := mul_nonneg (mul_pos δ0 g0).le ρ0
    have := mul_nonneg D0.le τ0
    linarith
  have X0 : 0 ≤ X := nonneg_of_mul_nonneg_right ((mul_nonneg EW.le V00).trans W5) N1
  have hV1a : V ≤ V1a * X := by
    change V ≤ ((H + k) * D + δ * g) / (E * (q + p * h)) * X
    rw [div_mul_eq_mul_div, le_div_iff₀ EW, mul_comm]; exact W5
  have hV1 : V ≤ V1 * X := by
    change V ≤ (if s * P < p then min V1a (c / (p - s * P)) else V1a) * X
    split
    · rename_i hs
      rw [min_mul_of_nonneg _ _ X0]
      refine le_min hV1a ?_
      have d0 : 0 < p - s * P := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ d0]
      have e : c * X - V * (p - s * P) = c * ρ + D * (U + s * f) := by
        rw [hρ, hV, hc, hD]; ring
      have := mul_nonneg c0.le ρ0
      have := mul_nonneg D0.le rA
      linarith
    · exact hV1a
  -- the two ratios
  have ex : x = X + p * y := by rw [hX]; ring
  have K : X + (p - s) * y ≤ s * V := by
    rw [hV, hk, hX]; linear_combination rK
  have rB' : b0 * X ≤ γ * y - p * j * 0 := by
    have e : (1 - p * j) * y - (1 - h) * x = γ * y - b0 * X := by rw [hγ, hb0, hX]; ring
    linarith
  have y0 : 0 ≤ y := nonneg_of_mul_nonneg_right (show 0 ≤ γ * y by have := mul_nonneg b00.le X0; linarith) γ0
  have XP : 0 < X := by
    refine X0.lt_of_ne fun e => ?_
    have V1' : V = 0 := le_antisymm (by rw [← e, mul_zero] at hV1; exact hV1) V00
    rw [← e, V1', mul_zero, zero_add] at K
    have y1 : y = 0 := le_antisymm (nonpos_of_mul_nonpos_right K (sub_pos.2 sp)) y0
    have f1 : f = 0 := le_antisymm (nonpos_of_mul_nonpos_right (V1' ▸ cV) c0) f0
    have U1 : U = 0 := by
      rw [hV, f1, zero_add] at V1'
      exact (mul_eq_zero.1 V1').resolve_left k0.ne'
    rw [ex, ← e, y1, U1] at aa
    simp at aa
  have yY : Y0 * X ≤ y := by
    change b0 / γ * X ≤ y
    rw [div_mul_eq_mul_div, div_le_iff₀ γ0]; linarith
  have Y00 : 0 < Y0 := div_pos b00 γ0
  have B00 : 0 < B0 := div_pos (add_pos_of_pos_of_nonneg δ0 (mul_nonneg (mul_pos k0 p0).le j0)) γ0
  have eB : B0 = g * Y0 - k := by
    change (δ + k * p * j) / γ = g * (b0 / γ) - k
    field_simp
    rw [hγ, hg, hδ, hb0, hk]; ring
  have yB : B0 * X ≤ y - k * x := by
    have e : y - k * x = g * y - k * X := by rw [ex, hg]; ring
    have := mul_le_mul_of_nonneg_left yY g0.le
    rw [e, eB]; linarith
  have hV0 : V0 * X ≤ V := by
    change (1 + (p - s) * Y0) / s * X ≤ V
    rw [div_mul_eq_mul_div, div_le_iff₀ s0]
    have := mul_le_mul_of_nonneg_left yY (sub_nonneg.2 sp.le)
    linarith
  have I : V0 ≤ V1 := le_of_mul_le_mul_right (hV0.trans hV1) XP
  -- the bound of `f`
  have hF1 : f ≤ F1 * X := by
    change f ≤ (if k * E ≤ δ then (P * H + b0) / (E * (q + p * h)) else (H + k) / (c * E - (p - s) * δ)) * X
    have W3 : (E - p * δ) * f + (k * E - δ) * U ≤ (H + k) * X := by
      have e : (H + k) * X - E * V + δ * (U + p * f) = (H + k) * X - (E - p * δ) * f - (k * E - δ) * U := by
        rw [hV]; ring
      linarith
    split
    · rename_i hb
      rw [div_mul_eq_mul_div, le_div_iff₀ EW]
      have i1 := mul_le_mul_of_nonneg_left W3 P0.le
      have i2 := mul_le_mul_of_nonneg_left (show P * U ≤ X - p * f by linarith) (sub_nonneg.2 hb)
      have e : f * (E * (q + p * h)) = P * ((E - p * δ) * f) + (δ - k * E) * (p * f) := by
        rw [hE, hδ, hk, hP]; ring
      have e' : (P * H + b0) * X = P * ((H + k) * X) + (δ - k * E) * X := by
        rw [hE, hδ, hk, hb0]; ring
      linear_combination i1 + i2 + e - e'
    · rename_i hb
      have hb' : δ < k * E := not_le.1 hb
      have d0 : 0 < c * E - (p - s) * δ := by
        have i1 := mul_le_mul_of_nonneg_left hb'.le (sub_nonneg.2 sp.le)
        have e : c * E - (p - s) * (k * E) = g * E := by rw [hc, hg]; ring
        have := mul_pos g0 E0
        linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ d0]
      have i1 := mul_le_mul_of_nonneg_left (show -(s * f) ≤ U by linarith) (sub_nonneg.2 hb'.le)
      have e : f * (c * E - (p - s) * δ) = (E - p * δ) * f - (k * E - δ) * (s * f) := by
        rw [hc]; ring
      linarith
  -- the transfer to the product in the inequality of the caps `5` and `4`
  have ZR : T - p * y ≤ R * X := by
    have i1 : T - p * y ≤ q * P * f := by
      have e : q * (p * B - y) = q * P * f - q * σ := by rw [hσ]; ring
      have := mul_nonneg q0.le σ0
      linarith
    have i2 : f ≤ min (V1 / c) F1 * X := by
      rw [min_mul_of_nonneg _ _ X0]
      refine le_min ?_ hF1
      rw [div_mul_eq_mul_div, le_div_iff₀ c0, mul_comm]
      exact cV.trans hV1
    have i3 := mul_le_mul_of_nonneg_left i2 (mul_pos q0 P0).le
    change T - p * y ≤ q * P * min (V1 / c) F1 * X
    linarith
  have FL : N * (s * (y - k * x)) + (c + z) * (y - b0 * x) ≤ (c * j - n * z) * T := by
    have e : N * (c * T - s * (y - k * x)) - (c + z) * (n * T + y - b0 * x) =
        (c * j - n * z) * T - (N * (s * (y - k * x)) + (c + z) * (y - b0 * x)) := by
      rw [hN]; ring
    have i : (c + z) * (n * T + y - b0 * x) ≤ N * (c * T - s * (y - k * x)) := by
      rw [hc, hN, hn, hb0, hk]; exact rFL
    linarith
  have yb : 0 ≤ y - b0 * x := by
    have := mul_nonneg (mul_nonneg p0.le j0) y0
    rw [hb0]; linear_combination rB + this
  have yk : 0 < y - k * x := (mul_pos B00 XP).trans_le yB
  have cz : 0 < c + z := by linarith
  have simple : 0 < c * j - n * z := by
    have i1 : 0 < N * (s * (y - k * x)) := mul_pos N0 (mul_pos s0 yk)
    have i2 := mul_nonneg cz.le yb
    exact pos_of_mul_pos_left (show 0 < (c * j - n * z) * T by linarith) T0
  have II : N * (s * B0 + p * z * Y0) ≤ (c * j - n * z) * R := by
    refine le_of_mul_le_mul_right ?_ XP
    have e : (c * j - n * z) * T - (N * (s * (y - k * x)) + (c + z) * (y - b0 * x)) =
        (c * j - n * z) * (T - p * y) - (N * (s * (y - k * x) + p * z * y) + (c + z) * ((1 - p * j) * y - b0 * x)) := by
      rw [hN]; ring
    have i1 := mul_le_mul_of_nonneg_left ZR simple.le
    have i2 : 0 ≤ (c + z) * ((1 - p * j) * y - b0 * x) := mul_nonneg cz.le (sub_nonneg.2 (by rw [hb0]; exact rB))
    have i3 := mul_le_mul_of_nonneg_left yB (mul_nonneg N0.le s0.le)
    have i4 := mul_le_mul_of_nonneg_left yY (mul_nonneg N0.le (mul_nonneg p0.le z0))
    linear_combination FL + i1 + i2 + i3 + i4 - e
  refine ⟨⟨I, ?_, fun hz => ?_⟩, ?_⟩
  · change z * (n * R + p * N * Y0) ≤ c * j * R - s * N * B0
    linear_combination II
  · have z1 : 0 < z := (mul_pos s0 k0).trans hz
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = s * V - X - (p - s) * y := ⟨_, rfl⟩
    have Q0 : 0 ≤ Q := by rw [hQ]; linarith
    have id : (y - s * B + s * k * f) - k * (x - s * y - s * (f + k * U)) + z / s * (c * T - s * (y - k * x)) =
        -(c / p + z * c / s) * X + (z - s * E / p) * V + z * c / s * (T - p * y) - s / p * τ - (g / p + z / s) * Q := by
      have := p0.ne'
      have := s0.ne'
      rw [hQ, hτ, hρ, hσ, hV, hX, hc, hg, hE]
      field_simp
      ring
    have F : 0 ≤ (y - s * B + s * k * f) - k * (x - s * y - s * (f + k * U)) + z / s * (c * T - s * (y - k * x)) := by
      rw [hc, hk]; exact rF (by rw [← hk]; exact hz)
    have Zc : T - p * y ≤ q * P * (V / c) := by
      have i1 : T - p * y ≤ q * P * f := by
        have e : q * (p * B - y) = q * P * f - q * σ := by rw [hσ]; ring
        have := mul_nonneg q0.le σ0
        linarith
      have i2 : f ≤ V / c := by rw [le_div_iff₀ c0, mul_comm]; exact cV
      exact i1.trans (mul_le_mul_of_nonneg_left i2 (mul_pos q0 P0).le)
    have zc : 0 < z * c / s := div_pos (mul_pos z1 c0) s0
    have i1 := mul_le_mul_of_nonneg_left Zc zc.le
    have e1 : z * c / s * (q * P * (V / c)) = z * (q * P / s) * V := by
      have := c0.ne'
      have := s0.ne'
      field_simp
    have i2 := mul_nonneg (div_pos s0 p0).le τ0
    have i3 := mul_nonneg (add_pos (div_pos g0 p0) (div_pos z1 s0)).le Q0
    have main : (c / p + z * c / s) * X ≤ (z * (1 + q * P / s) - s * E / p) * V := by
      linear_combination F + id + i1 + e1 + i2 + i3
    have lhs : 0 < c / p + z * c / s := add_pos (div_pos c0 p0) zc
    have K0 : 0 ≤ z * (1 + q * P / s) - s * E / p := by
      by_contra hc'
      have := mul_nonpos_of_nonpos_of_nonneg (not_le.1 hc').le V00
      have := mul_pos lhs XP
      linarith
    refine le_of_mul_le_mul_right ?_ XP
    rw [mul_assoc (z * (1 + q * P / s) - s * E / p)]
    exact main.trans (mul_le_mul_of_nonneg_left hV1 K0)
  · change 0 < (1 - s * (1 - r)) * j - (H + (1 - h)) * z at simple
    linarith

/-! The hypotheses can hold together: `s, p, q, r, t, h = 1/2, 3/4, 61/100, 3/5, 3/5, 2/5`, `d₂ = 100` and `d₃ = 2`. -/
example : Tests (1 / 2) (3 / 4) (61 / 100) (3 / 5) (2 / 5) (2 / 3) (1 / 5) (1 / 200) ∧
    ((2 : ℝ) / 3 + (1 - 2 / 5)) * (1 / 200) < (1 - 1 / 2 * (1 - 3 / 5)) * (1 / 5) :=
  tests_of_inequalities (x := 19 / 4) (y := 27 / 8) (U := -17 / 4) (f := 19 / 2) (B := 64 / 3) (T := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun h => absurd h (by norm_num))

end Minimality.CapOne
