module

public import MinimalityExtra.NearSide.ThreeAngles
public import MinimalityExtra.NearSide.AngleYAlgebra
public import MinimalityExtra.NearSide.AngleYValues
public import MinimalityExtra.NearSide.AngleYCheck0
public import MinimalityExtra.NearSide.AngleYCheck1
public import MinimalityExtra.NearSide.AngleYCheck2
public import MinimalityExtra.NearSide.AngleYCheck4
public import MinimalityExtra.NearSide.AngleYCheck5

/-!
# One wrong sign on the near side: the angle to `x (3 + j)`

* `exists_point`: the numbers of the shape are values of the letters at a point of the unit cube.
* `first_nonneg`: the first linear function, from the four covers for the vertices of a polytope.
* `angleY`: the inequality `AngleY`.
-/

@[expose] public section

namespace MinimalityExtra.NearSideY

open KroneckerSixBox
open KroneckerFiveBox (Pol)
open KroneckerFiveBox.Pol (val val_add val_sub val_mul val_num val_var)

/-- The numbers of the shape that are used in the covers. `c = 1 + P`, and `C = 1 - α - β`. -/
structure Nums (p u c g Q o τ μ R α β γ C : ℝ) : Prop where
  p0 : 0 < p
  p1 : p ≤ 1
  u0 : 0 < u
  c1 : 1 ≤ c
  cp : c = p + u
  g0 : 0 < g
  g1 : g < 1
  gβ : g ≤ β
  Q0 : 0 ≤ Q
  Qo : Q ≤ p * o
  δ0 : 0 < p - u * Q
  o0 : 0 < o
  uo : u * o < 1
  o1 : o < 1 + g * o
  β0 : 0 < β
  γ0 : 0 < γ
  C0 : 0 < C
  γC : γ ≤ C
  hα : α * c = u
  hC : C = 1 - α - β
  hμ : μ * C = β
  hR : R * (C * c) = 1
  hτ : γ * (1 + τ) = 1
  ho : o = γ * (1 + Q)
  base : γ * (1 + p) * c < p

variable {p u c g Q o τ μ R α β γ C : ℝ}

theorem exists_point (N : Nums p u c g Q o τ μ R α β γ C) : ∃ f h y r s : ℝ, Cube p f h y r s ∧ 0 < 1 - r * p * (p * f * h * y) ∧
    lv p f h y r s .c = c ∧ lv p f h y r s .u = u ∧ lv p f h y r s .P = c - 1 ∧ lv p f h y r s .Q = Q ∧ lv p f h y r s .g = g ∧
    lv p f h y r s .o = o ∧ lv p f h y r s .tau = τ ∧ lv p f h y r s .mu = μ ∧ lv p f h y r s .rr = u * R ∧ lv p f h y r s .rp = R ∧
    lv p f h y r s .ga = γ ∧ lv p f h y r s .be = β ∧ 0 ≤ lv p f h y r s .al ∧ 0 ≤ h := by
  have c0 : 0 < c := by linarith [N.c1]
  have p0 := N.p0
  have C0 := N.C0
  have o0 := N.o0
  have β0 := N.β0
  have γ0 := N.γ0
  have Q1 : 0 < 1 + Q := by linarith [N.Q0]
  have Cc : C * c = p - β * c := by rw [N.hC]; linear_combination N.cp - N.hα
  have e1 : p * (1 / c) * (C * c / p) = C := by field_simp
  have e2 : p * (1 / c) * (C * c / p) * (γ / C) = γ := by rw [e1]; field_simp
  have e3 : Q / (p * o) * p * γ = Q / (1 + Q) := by
    rw [N.ho]; field_simp
  have e4 : 1 - Q / (1 + Q) = 1 / (1 + Q) := by field_simp; ring
  have e5 : p * (1 / c) * (1 - C * c / p) = β := by
    have : p * (1 / c) * (1 - C * c / p) = p / c - C := by field_simp
    rw [this, sub_eq_iff_eq_add, div_eq_iff c0.ne']; linear_combination -Cc
  have R1 : R = 1 / (C * c) := eq_one_div_of_mul_eq_one_left N.hR
  have e6 : p * (C * c / p) = C * c := by field_simp
  refine ⟨1 / c, C * c / p, γ / C, Q / (p * o), g / β, ⟨p0, N.p1, by positivity, ?_, by positivity, ?_, by positivity, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, e2, e5, ?_, by positivity⟩
  · rw [div_le_one c0]; exact N.c1
  · rw [div_le_one p0]; linarith [mul_pos β0 c0]
  · rw [div_le_one C0]; exact N.γC
  · have := N.Q0; positivity
  · rw [div_le_one (by positivity)]; exact N.Qo
  · have := N.g0; positivity
  · rw [div_le_one β0]; exact N.gβ
  · rw [e2, e3, e4]; positivity
  · simp only [lv, one_div, inv_inv]
  · simp only [lv, one_div, inv_inv]; linarith [N.cp]
  · simp only [lv, one_div, inv_inv]
  · simp only [lv]; rw [e2, e3, e4]; field_simp
  · simp only [lv]; rw [e5]; field_simp
  · simp only [lv]; rw [e2, e3, e4, N.ho]; field_simp
  · simp only [lv]; rw [e2]; field_simp; linear_combination -N.hτ
  · simp only [lv]; rw [← N.hμ] at Cc; field_simp; linear_combination -Cc
  · simp only [lv]; rw [e6, R1, one_div_one_div, N.cp]; ring
  · simp only [lv]; rw [e6, R1]
  · simp only [lv]
    have : p * (1 / c) ≤ 1 := by rw [mul_one_div, div_le_one c0]; linarith [N.cp, N.u0]
    linarith

/-- The first linear function is not negative, if its second coefficient `L` is positive. -/
theorem first_nonneg (N : Nums p u c g Q o τ μ R α β γ C) {D a b d Z e L W v t : ℝ} (hv : v = 1 - p) (ht : t = τ + g) (hZ : Z = 1 + g * o)
    (he : e = Z - o) (hL : L = μ - (1 + u * R) * Q) (hW : W = c * e * Z - L * o) (L0 : 0 ≤ L) (D0 : 0 < D) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (d0 : 0 ≤ d)
    (dP : d ≤ (c - 1) * D) (cut : τ * a + b ≤ Q * (τ * D - d)) (Qτ : Q * τ ≤ p)
    (row₁ : u * (R - g) ≤ v * (t * D + g * a - d) + u * (t * a + b) - g * b + t * d + μ * a + (1 - u * R) * b - μ * d)
    (row₂ : μ * D - u * R * a + u * R * b + (μ - 1) * d - (v * (t * D + g * a - d) + u * (t * a + b) - g * b + t * d) ≤ u * g) :
    0 ≤ (p * W + L * Q) * (t * D + g * a - d) - (u * W + L) * (g + t * a + b) := by
  obtain ⟨f, h, y, r, s, Cu, n0, ec, eu, eP, eQ, eg, eo, eτ, eμ, err, erp, eγ, -, al0, h0⟩ := exists_point N
  have c0 : 0 < c := by linarith [N.c1]
  have p0 := N.p0
  have g0 := N.g0
  have u0 := N.u0
  have C0 := N.C0
  have Q0 := N.Q0
  have μ0 : 0 < μ := pos_of_mul_pos_left (N.hμ ▸ N.β0) C0.le
  have Cc0 : 0 < C * c := mul_pos C0 c0
  have R0 : 0 < R := pos_of_mul_pos_left (by rw [N.hR]; exact one_pos) Cc0.le
  have hpR : p * R = 1 + μ := by
    refine mul_right_cancel₀ Cc0.ne' ?_
    linear_combination p * N.hR - c * N.hμ - c * N.hC + N.hα - N.cp
  have R1 : 1 ≤ R := by nlinarith [N.p1]
  have Rg : 0 < R - g := by linarith [N.g1]
  have Z0 : 0 < Z := by rw [hZ]; have := mul_pos g0 N.o0; linarith
  have e0 : 0 < e := by rw [he, hZ]; linarith [N.o1]
  have xd0 : 0 ≤ u * W + L := by
    have h1 := mul_pos u0 (mul_pos (mul_pos c0 e0) Z0)
    have h2 := mul_nonneg L0 (sub_nonneg.2 N.uo.le)
    rw [hW]; linear_combination h1 + h2
  have ep : lv p f h y r s .p = p := rfl
  have ev : lv p f h y r s .v = v := hv.symm
  have eh : lv p f h y r s .h = h := rfl
  have eL : lv p f h y r s .L = L := by
    rw [show lv p f h y r s .L = lv p f h y r s .mu - (1 + lv p f h y r s .rr) * lv p f h y r s .Q from rfl, eμ, err, eQ, hL]
  have eZ : lv p f h y r s .Z0 = Z := by
    rw [show lv p f h y r s .Z0 = 1 + lv p f h y r s .g * lv p f h y r s .o from rfl, eg, eo, hZ]
  have ee : lv p f h y r s .e = e := by
    rw [show lv p f h y r s .e = lv p f h y r s .Z0 - lv p f h y r s .o from rfl, eZ, eo, he]
  have eW : lv p f h y r s .W = W := by
    rw [show lv p f h y r s .W = lv p f h y r s .c * lv p f h y r s .e * lv p f h y r s .Z0 - lv p f h y r s .L * lv p f h y r s .o from rfl,
      ec, ee, eZ, eL, eo, hW]
  have exn : lv p f h y r s .xn = p * W + L * Q := by
    rw [show lv p f h y r s .xn = p * lv p f h y r s .W + lv p f h y r s .L * lv p f h y r s .Q from rfl, eW, eL, eQ]
  have exd : lv p f h y r s .xd = u * W + L := by
    rw [show lv p f h y r s .xd = lv p f h y r s .u * lv p f h y r s .W + lv p f h y r s .L from rfl, eu, eW, eL]
  have ede : lv p f h y r s .de = p - u * Q := by
    rw [show lv p f h y r s .de = p - lv p f h y r s .u * lv p f h y r s .Q from rfl, eu, eQ]
  have τ1 : u * R + μ ≤ τ := by
    have h1 : C * (1 + u * R + μ) = 1 := by
      refine mul_right_cancel₀ c0.ne' ?_
      linear_combination u * N.hR + c * N.hμ + c * N.hC - N.hα
    have h2 : 0 ≤ C * (1 + τ) - 1 := by
      have := mul_le_mul_of_nonneg_right N.γC (show 0 ≤ 1 + τ from (pos_of_mul_pos_right (by rw [N.hτ]; exact one_pos) N.γ0.le).le)
      linarith [N.hτ]
    have := nonneg_of_mul_nonneg_right (b := τ - (u * R + μ)) (by linear_combination h2 + h1) C0
    linarith
  have τ2 : 1 ≤ τ := by
    have h1 : 1 ≤ p * τ := by
      have T0 : 0 < 1 + τ := pos_of_mul_pos_right (by rw [N.hτ]; exact one_pos) N.γ0.le
      have h2 := mul_le_mul_of_nonneg_left N.c1 (mul_pos N.γ0 (show 0 < 1 + p by linarith)).le
      have h3 := mul_le_mul_of_nonneg_right (show γ * (1 + p) ≤ p by linarith [N.base]) T0.le
      linear_combination h3 - (1 + p) * N.hτ
    nlinarith [N.p1]
  have τ0 : 0 < τ := by linarith
  have v0 : 0 ≤ v := by linarith [N.p1]
  have t0 : 0 < t := by linarith
  have γc : 0 ≤ 1 - γ * c := by
    have := N.base
    have h2 : γ * c * (1 + p) < 1 * (1 + p) := by linarith
    linarith [lt_of_mul_lt_mul_right h2 (by linarith)]
  have m0 : ∀ k, 0 ≤ (mult k).val (lv p f h y r s) := fun k => by
    have a1 := N.δ0
    have a2 : 0 < 1 - g := by linarith [N.g1]
    unfold mult
    split <;> simp only [V, N1, val_add, val_sub, val_mul, val_num, val_var, ede, eg, eQ, eτ, eh, eγ, ec, eu, erp, Nat.cast_one] <;> positivity
  have sL : 0 ≤ lv p f h y r s .L := by rw [eL]; exact L0
  have sb : lv p f h y r s .ga * (1 + p) * lv p f h y r s .c < p := by rw [eγ, ec]; exact N.base
  have mτ : 0 ≤ (V .tau).val (lv p f h y r s) := by rw [show (V .tau).val (lv p f h y r s) = τ from eτ]; exact τ0.le
  have m1 : 0 ≤ (N1).val (lv p f h y r s) := by simp [N1, val_num]
  have mT : ∀ F : Pol Lt, 0 ≤ (V .tau * F).val (lv p f h y r s) → 0 ≤ F.val (lv p f h y r s) := fun F hF => by
    rw [val_mul, show (V .tau).val (lv p f h y r s) = τ from eτ] at hF
    exact nonneg_of_mul_nonneg_right hF τ0
  -- the second function is not positive at the vertex
  have s4 : F24.val (lv p f h y r s) ≤ 0 := by
    have key := polytope_nonpos (τ := τ) (Q := Q) (P := c - 1) (B₀ := (R - g) * (μ - v * t) - g * (v * t))
      (B₁ := (R - g) * (-(u * R) - v * g - u * t) - g * (v * g + u * t + μ)) (B₂ := (R - g) * (u * R - u + g) - g * (u - g + 1 - u * R))
      (B₃ := (R - g) * (μ - 1 + v - t) - g * (-v + t - μ)) τ0 D0 b0 d0 dP cut
      (by
        have h1 := mul_nonneg Rg.le (show 0 ≤ u * R + v * g + u * t by positivity)
        have h2 := mul_nonneg g0.le (show 0 ≤ v * g + u * t + μ by positivity)
        linear_combination h1 + h2)
      (by
        have h1 := mul_nonneg (mul_nonneg R0.le u0.le) (sub_nonneg.2 R1)
        have h2 := mul_nonneg g0.le (sub_nonneg.2 R1)
        linear_combination h1 + h2)
      (by
        have := vertex_le (P := c - 1) hv N.p1 v0 u0.le g0.le μ0.le (by linarith [N.c1]) R1 hpR τ1 τ2 Qτ
        rw [ht]; linear_combination this)
      (by
        have h1 := mul_le_mul_of_nonneg_left row₂ Rg.le
        have h2 := mul_le_mul_of_nonneg_left row₁ g0.le
        linear_combination h1 + h2)
    simp only [F24, F2, E0, NN, A, S, _root_.MinimalityExtra.NearSideY.t, V, N1, O, val_add, val_sub, val_mul, val_num, val_var, ev, eu, eP, eQ, eg, eτ, eμ, err, erp]
    push_cast
    rw [ht] at key
    linear_combination key
  have c1 := check_sound Cu n0 check1 (mT _) m1 m0 s4 sL sb
  have c2 := check_sound Cu n0 check2 (mT _) m1 m0 s4 sL sb
  have c4 := check_sound Cu n0 check4 id mτ m0 s4 sL sb
  have c5 := check_sound Cu n0 check5 (mT _) m1 m0 s4 sL sb
  simp only [F11, F12, F14, F15, F1, E0, NN, A, S, _root_.MinimalityExtra.NearSideY.t, V, N1, O, val_add, val_sub, val_mul, val_num, val_var, ev, eu, eP, eQ, eg, eτ, eμ, err,
    erp, exn, exd, ← ht] at c1 c2 c4 c5
  push_cast at c1 c2 c4 c5
  have κ0 : 0 < u * (R - g) := mul_pos u0 Rg
  generalize u * W + L = xd at *
  generalize p * W + L * Q = xn at *
  have F := polytope (τ := τ) (Q := Q) (P := c - 1) (A₀ := u * (R - g) * (xn * t) - g * xd * (v * t))
    (A₁ := u * (R - g) * (xn * g - xd * t) - g * xd * (v * g + u * t + μ)) (A₂ := -(u * (R - g) * xd) - g * xd * (u - g + 1 - u * R))
    (A₃ := -(u * (R - g) * xn) - g * xd * (-v + t - μ)) τ0 D0.le a0 b0 d0 dP cut
    (by
      have h1 := mul_nonneg (mul_nonneg xd0 (show 0 ≤ 1 - g by linarith [N.g1])) (show 0 ≤ u * R + g by positivity)
      linear_combination h1)
    (by linear_combination c1) (by linear_combination c2) (by linear_combination c4) (by linear_combination c5)
  refine nonneg_of_mul_nonneg_right (a := u * (R - g)) ?_ κ0
  have := mul_le_mul_of_nonneg_left row₁ (mul_nonneg g0.le xd0)
  linear_combination F + this

/-- The value of the second linear function at `i₀ = 0`. -/
theorem second_nonneg (N : Nums p u c g Q o τ μ R α β γ C) {Z e v z k₀ ke b : ℝ} (hv : v = 1 - p) (hZ : Z = 1 + g * o)
    (he : e = Z - o) (z0 : 0 < z) (hz : β * (1 + z) = z) (zQ : Q < z)
    (hk : (p - u * Q) * k₀ = (p - u * Q) * Z + (z - Q) * (1 - u * Z))
    (hb : z * ((p - u * Q) * b) = z * (p - (c - 1) + Q - g * o * c) + Q * u) (hke : ke * (1 - g) = 1) (b1 : 1 < b) (kk : ke < k₀) (Zk : Z ≤ ke) :
    0 ≤ b * (ke * (e * p + Q) - Z * z) + (k₀ - ke) * (e * p + Q + Z * v) := by
  obtain ⟨f, h, y, r, s, Cu, n0, ec, eu, eP, eQ, eg, eo, -, -, -, -, -, eβ, -, -⟩ := exists_point N
  have ep : lv p f h y r s .p = p := rfl
  have ev : lv p f h y r s .v = v := hv.symm
  have eZ : lv p f h y r s .Z0 = Z := by
    rw [show lv p f h y r s .Z0 = 1 + lv p f h y r s .g * lv p f h y r s .o from rfl, eg, eo, hZ]
  have ee : lv p f h y r s .e = e := by
    rw [show lv p f h y r s .e = lv p f h y r s .Z0 - lv p f h y r s .o from rfl, eZ, eo, he]
  have ede : lv p f h y r s .de = p - u * Q := by
    rw [show lv p f h y r s .de = p - lv p f h y r s .u * lv p f h y r s .Q from rfl, eu, eQ]
  have δ0 := N.δ0
  have β0 := N.β0
  have g1 : 0 < 1 - g := by linarith [N.g1]
  have β1 : 0 < 1 - β := by
    have : (1 - β) * (1 + z) = 1 := by linear_combination -hz
    exact pos_of_mul_pos_left (by rw [this]; exact one_pos) (by linarith)
  have zβ : z * (1 - β) = β := by linear_combination -hz
  generalize hδ : p - u * Q = δ at *
  have uZ : u * Z < 1 := by
    have h1 := mul_pos δ0 (show 0 < k₀ - Z by linarith)
    have := pos_of_mul_pos_right (a := z - Q) (b := 1 - u * Z) (by linear_combination h1 + hk) (by linarith)
    linarith
  -- `β δ b`
  have hB : β * (p - (c - 1) + Q - g * o * c) + Q * u * (1 - β) = β * δ * b := by linear_combination (-(1 - β)) * hb + (δ * b - (p - (c - 1) + Q - g * o * c)) * zβ
  have hK : (1 - g) * (β - Q * (1 - β)) * (1 - u * Z) - g * e * δ * (1 - β) = (1 - β) * (1 - g) * δ * (k₀ - ke) := by
    have h1 : (1 - g) * Z - 1 = -(g * e) := by rw [he, hZ]; ring
    linear_combination (-(1 - β) * (1 - g)) * hk - (1 - g) * (1 - u * Z) * zβ + (1 - β) * δ * hke - (1 - β) * δ * h1
  have q := checkZero_sound Cu n0 check0
    (by
      simp only [mb, beB, V, N1, val_add, val_sub, val_mul, val_num, val_var, ede, eβ, ep, eP, eQ, eg, eo, ec, eu]
      push_cast
      have := mul_pos (mul_pos β0 δ0) (sub_pos.2 b1)
      linear_combination this - hB)
    (by
      simp only [KD, V, N1, val_sub, val_mul, val_num, val_var, ede, eβ, eQ, eg, eu, eZ, ee]
      push_cast
      rw [hK]
      have := sub_pos.2 kk
      positivity)
    (by rw [eu, eZ]; exact uZ)
  simp only [S0, J, KD, beB, V, N1, val_add, val_sub, val_mul, val_num, val_var, ede, eβ, ep, ev, eP, eQ, eg, eo, ec, eu, eZ, ee] at q
  push_cast at q
  rw [hB, hK] at q
  refine nonneg_of_mul_nonneg_right (a := β * δ * (1 - g) * (1 - β)) ?_ (by positivity)
  linear_combination q + β * δ * b * (1 - g) * Z * zβ - β * δ * b * (e * p + Q) * (1 - β) * hke

/-- **The inequality for the angle to `x (3 + j)`.** -/
theorem angleY : MinimalityExtra.OneWrongSignNearSide.AngleY := by
  open MinimalityExtra.OneWrongSignNearSide in
  intro u v y l c H g t o ε e' n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ D E a b d s S R Hl hF
  have p0 : 0 < 1 - v := sub_pos.2 S.v1
  have u0 := S.u0
  have l0 := S.l0
  have g0 := S.g0
  have o0 := S.o0
  have g1 := g_lt_one S
  have r0 : 0 < c - H := sub_pos.2 S.Hc
  have c0 : 0 < 1 + u - v := by linarith
  have C0 : 0 < 1 - α - β := by linarith [S.sum, S.γ0]
  have near := near_row S
  have Qo := cut_lt S
  have ho := piercing_o S
  have δ0 := delta_pos S
  have Q0 := S.Q0
  have cut₂ := R.cut₂
  obtain ⟨Q, hQ⟩ : ∃ Q, t * o + o - 1 - g * o = Q := ⟨_, rfl⟩
  have jQ : t * o = (1 + g * o - o) + Q := by linear_combination hQ
  unfold lowestK at hF
  rw [hQ] at near Qo ho δ0 Q0 cut₂ hF
  obtain ⟨μ, hμ⟩ : ∃ μ, μ * (1 - α - β) = β := ⟨β / (1 - α - β), div_mul_cancel₀ _ C0.ne'⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ * ((1 - α - β) * (1 + u - v)) = 1 := ⟨1 / ((1 - α - β) * (1 + u - v)), div_mul_cancel₀ _ (by positivity)⟩
  have hρα : u * ρ * (1 - α - β) = α := by
    refine mul_right_cancel₀ c0.ne' ?_
    linear_combination u * hρ - S.hα
  have N : Nums (1 - v) u (1 + u - v) g Q o (t - g) μ ρ α β γ (1 - α - β) :=
    ⟨p0, by linarith [S.v0], u0, by linarith [S.vu], by ring, g0, g1, (g_le_piercing S Hl).le, Q0, Qo.le, δ0, o0, S.ik, o_lt S, S.β0, S.γ0, C0,
      by linarith [S.sum], S.hα, rfl, hμ, hρ, by linear_combination S.hγ, ho, by linarith [piercing_bound S]⟩
  have row₁ := row_ijk S R hμ hρα
  have row₂ := row_jik S R hμ hρα
  have row₀ := row_product R
  -- the lengths in units of `c - H`
  obtain ⟨K, hK⟩ : ∃ K, K * (c - H) = c := ⟨c / (c - H), div_mul_cancel₀ _ r0.ne'⟩
  obtain ⟨z, hz⟩ : ∃ z, z * (c - H) = l := ⟨l / (c - H), div_mul_cancel₀ _ r0.ne'⟩
  obtain ⟨w, hw⟩ : ∃ w, w * (c - H) = 1 + H - c := ⟨(1 + H - c) / (c - H), div_mul_cancel₀ _ r0.ne'⟩
  have z0 : 0 < z := pos_of_mul_pos_left (hz ▸ l0) r0.le
  have w0 : 0 < w := pos_of_mul_pos_left (hw ▸ sub_pos.2 S.cH) r0.le
  have w1 : (1 + w) * (c - H) = 1 := by linear_combination hw
  have hβz : β * (1 + z) = z := by
    refine mul_right_cancel₀ r0.ne' ?_
    linear_combination S.hβ + (β - 1) * hz
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 + g * o := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = Z - o := ⟨_, rfl⟩
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have e0 : 0 < e := by rw [he, hZ]; linarith [o_lt S]
  obtain ⟨A, hA⟩ : ∃ A, A = t * D + g * a - d := ⟨_, rfl⟩
  obtain ⟨i₀, hi⟩ : ∃ i₀, i₀ = g + t * a + b := ⟨_, rfl⟩
  have a0 := R.a0
  have b0 := R.b0
  have d0 := R.d0
  have D0 := R.D0
  have i0 : 0 < i₀ := by rw [hi]; have := S.t0; positivity
  have A0 : 0 < A := by
    rw [← hA, ← hi, ← hZ, ← he] at hF
    have f1 : 0 < e * (1 - v) + Q := by positivity
    have f2 : 0 < 1 + e * u := by positivity
    exact pos_of_mul_pos_right (a := e * (1 - v) + Q) (by linarith [mul_pos f2 i0]) f1.le
  obtain ⟨k₀, hk⟩ : ∃ k₀, (1 - v - u * Q) * k₀ = (1 - v - u * Q) * Z + (z - Q) * (1 - u * Z) :=
    ⟨((1 - v - u * Q) * Z + (z - Q) * (1 - u * Z)) / (1 - v - u * Q), mul_div_cancel₀ _ δ0.ne'⟩
  obtain ⟨b', hb⟩ : ∃ b', z * ((1 - v - u * Q) * b') = if Q ≤ z then z * (1 - v - (1 - v + u - 1) + Q - g * o * (1 - v + u)) + Q * u else
      z * (Q - (1 - v + u - 1) - g * o * (1 - v + u)) + Q * (1 - v + u) :=
    ⟨(if Q ≤ z then z * (1 - v - (1 - v + u - 1) + Q - g * o * (1 - v + u)) + Q * u else
      z * (Q - (1 - v + u - 1) - g * o * (1 - v + u)) + Q * (1 - v + u)) / (z * (1 - v - u * Q)), by
      rw [← mul_assoc, mul_div_cancel₀ _ (mul_pos z0 δ0).ne']⟩
  obtain ⟨ke, hke⟩ : ∃ ke, ke * (1 - g) = 1 := ⟨1 / (1 - g), div_mul_cancel₀ _ (sub_pos.2 g1).ne'⟩
  have Zk : Z ≤ ke := by
    refine le_of_mul_le_mul_right (a := 1 - g) ?_ (sub_pos.2 g1)
    have := mul_pos g0 e0
    rw [he] at this
    linear_combination this - hke + hZ
  have hh : k₀ - b' * w ≤ K := by
    refine height (δ := 1 - v - u * Q) (p := 1 - v) (y := y) rfl δ0 u0 Q0 z0 w0 S.y0 p0 S.yu ?_ ?_ ?_ (hZ ▸ hk) hb
    · refine le_of_mul_le_mul_right (a := c - H) ?_ r0
      linarith [S.wl]
    · refine le_of_mul_le_mul_right (a := c - H) ?_ r0
      have := (ly_lt S).le
      linear_combination this + y * hz - (1 - v + y) * hw
    · refine le_of_mul_le_mul_right (a := c - H) ?_ r0
      linear_combination near + (1 + y - u * (1 + g * o)) * (hz - hw - Q * w1) - (1 - v - u * Q) * (hK + hw - (1 + g * o) * w1)
  have hk' : ke ≤ K := by
    refine le_of_mul_le_mul_right (a := (1 - g) * (c - H)) ?_ (mul_pos (sub_pos.2 g1) r0)
    linear_combination gc_lt S + (c - H) * hke - (1 - g) * hK
  have hF' : 0 < e * ((1 - v) * A - u * i₀) - (i₀ - Q * A) := by
    rw [← hA, ← hi, ← hZ, ← he] at hF
    linarith
  have BI : 0 < Z * ((v * A + u * i₀) + i₀) := by have := S.v0; positivity
  have uo := S.ik
  have pz : 0 < 1 - v - u * z := by
    refine pos_of_mul_pos_left (b := 1 - β) ?_ (by linarith [S.α0, C0])
    have := mul_pos C0 c0
    linear_combination this - S.hα - u * hβz
  -- the two linear functions
  have key : 0 ≤ k₀ * (e * ((1 - v) * A - u * i₀) - (i₀ - Q * A)) - Z * (z * A - i₀) ∧ (1 < b' → ke < k₀ →
      0 < b' * (k₀ * (e * ((1 - v) * A - u * i₀) - (i₀ - Q * A)) - Z * (z * A - i₀)) +
        (k₀ - ke) * ((1 - b') * (e * ((1 - v) * A - u * i₀) - (i₀ - Q * A)) + Z * ((v * A + u * i₀) + i₀))) := by
    have eq := first_eq (A := A) (i₀ := i₀) (z := z) he rfl rfl hk rfl
    rcases le_or_gt z Q with zQ | zQ
    · have := first_pos_of_le i0 Z0 e0 o0 u0 p0 z0 rfl δ0 rfl hF' zQ Qo.le rfl
      exact ⟨(pos_of_mul_pos_right (by rw [eq]; exact this) δ0.le).le,
        fun b1 kk => second_pos_of_le i0 Z0 e0 u0 p0 S.v0 z0 pz rfl hF' zQ rfl Zk b1 kk⟩
    · rw [ite_eq_left zQ.le] at hb
      -- `M = 1 + α / C`
      have hM : (1 + u * ρ) * (1 - α - β) = 1 - β := by linear_combination hρα
      have M0 : 0 < 1 + u * ρ := pos_of_mul_pos_left (by rw [hM]; linarith [S.α0]) C0.le
      have M1 : 1 ≤ 1 + u * ρ := by
        have : 0 < u * ρ := pos_of_mul_pos_left (by rw [hρα]; exact S.α0) C0.le
        linarith
      have hMz : (1 + u * ρ) * z = μ := by
        refine mul_right_cancel₀ C0.ne' ?_
        linear_combination z * hM - hμ - hβz
      have hMp : (1 + u * ρ) * (1 - v - u * z) = 1 + u - v := by
        refine mul_right_cancel₀ C0.ne' ?_
        linear_combination (1 - v - u * z) * hM + u * hβz + S.hα
      have L0 : 0 ≤ μ - (1 + u * ρ) * Q := by
        have := mul_nonneg M0.le (sub_nonneg.2 zQ.le)
        linear_combination this + hMz
      have Qτ : Q * (t - g) ≤ 1 - v := by
        have h1 := mul_nonneg Q0 (show 0 ≤ v by linarith [S.v0])
        have h2 := mul_le_mul_of_nonneg_right Qo.le (show 0 ≤ 1 + t - g by linarith [S.gt])
        linear_combination h2 + h1 + (1 - v) * hQ
      have f0 := first_nonneg N (D := D) (a := a) (b := b) (d := d) (t := t) (v := v) (by ring) (by ring) hZ he rfl rfl L0 D0 a0 b0 d0
        (by linear_combination R.cut₁) cut₂ Qτ (by linear_combination row₀ + row₁) (by linear_combination row₀ + row₂)
      rw [← hA, ← hi] at f0
      have f1 : 0 ≤ ((1 - v) * (Z * e * (1 - v - u * z) - (z - Q) * o) + (z - Q) * Q) * A -
          (u * (Z * e * (1 - v - u * z) - (z - Q) * o) + (z - Q)) * i₀ := by
        refine nonneg_of_mul_nonneg_right (a := 1 + u * ρ) ?_ M0
        linear_combination f0 + (((1 - v) * o - Q) * A - (u * o - 1) * i₀) * hMz + (e * Z * ((1 - v) * A - u * i₀)) * (-hMp)
      refine ⟨nonneg_of_mul_nonneg_right (by rw [eq]; exact f1) δ0, fun b1 kk => ?_⟩
      have μ0 : 0 < μ := pos_of_mul_pos_left (by rw [hμ]; exact S.β0) C0.le
      have S1 : 0 < (1 - v - u * z) * e * (z * (1 + Q * (1 + u)) + Q * u) + (z - Q) * (z * (u - (1 - v + u) * o * (1 - g)) - Q * u) := by
        have gm : 0 ≤ 1 - γ - μ * γ := by
          have h1 := mul_le_mul_of_nonneg_right (show γ ≤ 1 - α - β by linarith [S.sum])
            (show 0 ≤ 1 + μ by linarith)
          linarith [hμ, S.α0]
        have h1 := mul_nonneg (show 0 ≤ 1 + Q by linarith) gm
        have h2 := mul_nonneg (mul_nonneg Q0 (sub_nonneg.2 M1)) o0.le
        have h3 := mul_pos (mul_pos g0 o0) (show 0 < 1 + Q by linarith)
        have h4 := mul_nonneg (mul_nonneg L0 g0.le) o0.le
        have h5 : 0 < e * (1 + Q) - (μ - (1 + u * ρ) * Q) * o * (1 - g) := by
          rw [he, hZ]; linear_combination h1 + h2 + h3 + h4 + (1 + μ) * ho
        have h6 := mul_pos (mul_pos c0 z0) h5
        have h7 := mul_nonneg (mul_nonneg (mul_nonneg c0.le e0.le) (mul_nonneg Q0 u0.le)) (show 0 ≤ z + 1 by linarith)
        have h8 := mul_nonneg (mul_nonneg L0 u0.le) (sub_nonneg.2 zQ.le)
        refine pos_of_mul_pos_right (a := 1 + u * ρ) ?_ M0.le
        linear_combination h6 + h7 + h8 - (e * (z * (1 + Q * (1 + u)) + Q * u)) * hMp - (z * (u - (1 - v + u) * o * (1 - g)) - Q * u) * hMz
      exact second_pos_of_lt A0 i0 Z0 e0 u0 z0 (by ring) hZ he rfl δ0 pz uo rfl zQ rfl hk rfl hb f1 S1
        (second_nonneg N (by ring) hZ he z0 hβz zQ hk (by linear_combination hb) hke b1 kk Zk) kk
  have fin := core hF' w0 BI hh hk' key.1 key.2
  -- the height of `x k` is below its bound
  have B := mul_le_mul_of_nonneg_left row₀ (sub_pos.2 (third_lt S)).le
  rw [← hA, ← hi, ← hZ] at B ⊢
  have fin' := mul_pos fin r0
  rw [jQ, ← hZ, ← he]
  linear_combination fin' + B + (e * ((1 - v) * A - u * i₀) - (i₀ - Q * A)) * hK - Z * A * hz +
    (e * ((1 - v) * A - u * i₀) - (i₀ - Q * A) + Z * ((v * A + u * i₀) + i₀)) * hw - (1 + H) * (v * A + u * i₀) * he

end MinimalityExtra.NearSideY
