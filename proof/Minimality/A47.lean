module

public import Minimality.A41f

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality

namespace Minimality.A47

/-! # Astra A47 sec. 1-3 (the `[proved]` parts), abstract form

Everything is stated for a general real inner product space `V` or for plain reals, except the last
theorems that mention `Copl2456`, `LexAny`, `FacetCellF` (these live on `x : Fin 7 → ℝ³`). -/

/-! ## (1) wall coordinates: `chi, psi > 0`, shape constraints (6), (7) -/

/-- Core of `chi, psi > 0` (A47 sec. 1b): from `h012(3) > 1` (that is `r mu < p + q - 1`), `q <= 1`,
`w p = q + r - 1`, the diagonal cap row `g + i <= w (X + i)`, one gets `j < X + i`. -/
theorem j_lt_Xi {g X i j k p q r w μ : ℝ} (hg : 0 < g) (hd : i ^ 2 < g * X) (hX : 0 < X)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hp : 0 < p) (hw : 0 < w)
    (hμ : μ * (g * X - i ^ 2) = (X + i) * j + (g + i) * k)
    (hwp : w * p = q + r - 1) (hq : q ≤ 1) (h3 : r * μ < p + q - 1)
    (hdiag : g + i ≤ w * (X + i)) : j < X + i := by
  have hd' : 0 < g * X - i ^ 2 := by linarith
  have hjμ : j ≤ g * μ := by
    have : j * (g * X - i ^ 2) ≤ (g * μ) * (g * X - i ^ 2) := by
      have e : (g * μ) * (g * X - i ^ 2) = g * ((X + i) * j + (g + i) * k) := by rw [mul_assoc, hμ]
      rw [e]
      nlinarith [mul_nonneg hg.le (mul_nonneg hi hj), mul_nonneg (sq_nonneg i) hj,
        mul_nonneg hg.le (mul_nonneg (add_nonneg hg.le hi) hk)]
    exact le_of_mul_le_mul_right this hd'
  have hμ0 : 0 ≤ μ := by
    by_contra h; push Not at h
    nlinarith [mul_neg_of_neg_of_pos h hd', mul_nonneg (add_nonneg hX.le hi) hj,
      mul_nonneg (add_nonneg hg.le hi) hk]
  have hr : p * w ≤ r := by nlinarith
  have h4 : p * (w * μ) < p := by nlinarith [mul_le_mul_of_nonneg_right hr hμ0]
  have h5 : w * μ < 1 := by
    by_contra h; push Not at h; nlinarith
  have h6 : w * j < g := by nlinarith [mul_le_mul_of_nonneg_left hjμ hw.le]
  by_contra hcon; push Not at hcon
  nlinarith [mul_le_mul_of_nonneg_left hcon hw.le]

/-- **chi, psi > 0 on the N2 wall** (A47 sec. 1b), in the Gram coordinates `g, X, Y, i, j, k`:
`chi = X + k + i - j > 0` and `psi = Y + k + j - i > 0`, from both A8 packages (`h012(3) > 1` and its
mirror) and the two diagonal cap rows.  Pure real arithmetic; the abstract hypotheses are exactly the
A8.pkg2 row `h012(3) > 1`, `q, r <= 1`, `w = (q+r-1)/p > 0`. -/
theorem chi_psi_pos {g X Y i j k p q r w μ μ' : ℝ} (hg : 0 < g) (hX : 0 < X) (hY : 0 < Y)
    (hdX : i ^ 2 < g * X) (hdY : j ^ 2 < g * Y)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hp : 0 < p) (hw : 0 < w)
    (hμ : μ * (g * X - i ^ 2) = (X + i) * j + (g + i) * k)
    (hμ' : μ' * (g * Y - j ^ 2) = (Y + j) * i + (g + j) * k)
    (hwp : w * p = q + r - 1) (hq : q ≤ 1) (hr : r ≤ 1)
    (h3 : r * μ < p + q - 1) (h3' : q * μ' < p + r - 1)
    (hd1 : g + i ≤ w * (X + i)) (hd2 : g + j ≤ w * (Y + j)) :
    0 < X + k + i - j ∧ 0 < Y + k + j - i := by
  have a := j_lt_Xi hg hdX hX hi hj hk hp hw hμ hwp hq h3 hd1
  have b := j_lt_Xi (g := g) (X := Y) (i := j) (j := i) (k := k) (p := p) (q := r) (r := q) (w := w) (μ := μ') hg hdY hY hj hi hk hp hw hμ' (by linarith) hr h3' hd2
  constructor <;> linarith

/-- Shape constraint (6), first half: `M/F4 = W - v4 A2 + R E` has nonneg depth at the 012 view
(depths `1, 1, -μ` on `A, B, C`), whence `R (1 + μ) <= p + m - h μ`. -/
theorem R_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A B C W M τ : V} {p m h μ F4 v4 R : ℝ}
    (hW : W = p • A + m • B + h • C) (hM : M = F4 • (W - v4 • (A - B) + R • (C - B)))
    (hF : 0 < F4) (hA : ⟪τ, A⟫ = 1) (hB : ⟪τ, B⟫ = 1) (hC : ⟪τ, C⟫ = -μ) (hdep : 0 ≤ ⟪τ, M⟫) :
    R * (1 + μ) ≤ p + m - h * μ := by
  have : ⟪τ, M⟫ = F4 * (p + m - h * μ - R * (1 + μ)) := by
    rw [hM, hW]
    simp only [inner_smul_right, inner_add_right, inner_sub_right, hA, hB, hC]
    ring
  rw [this] at hdep
  have := nonneg_of_mul_nonneg_right hdep hF
  linarith

/-- Shape constraint (6), second half (reflected): `N/F5 = W - u A2` has depths `1, -μ', 1`. -/
theorem u_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A B C W N τ : V} {p m h μ' F5 u : ℝ}
    (hW : W = p • A + m • B + h • C) (hN : N = F5 • (W - u • (A - B)))
    (hF : 0 < F5) (hA : ⟪τ, A⟫ = 1) (hB : ⟪τ, B⟫ = -μ') (hC : ⟪τ, C⟫ = 1) (hdep : 0 ≤ ⟪τ, N⟫) :
    u * (1 + μ') ≤ p + h - m * μ' := by
  have : ⟪τ, N⟫ = F5 * (p + h - m * μ' - u * (1 + μ')) := by
    rw [hN, hW]
    simp only [inner_smul_right, inner_add_right, inner_sub_right, hA, hB, hC]
    ring
  rw [this] at hdep
  have := nonneg_of_mul_nonneg_right hdep hF
  linarith

/-- `W, E, A2` independent (A47 sec. 1b: `n7` vanishes on `W, E`, `n7(A2) != 0`, `W ⟂ E`). -/
theorem indep3 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W E A2 n : V} (hW : W ≠ 0) (hE : E ≠ 0) (hWE : ⟪W, E⟫ = 0)
    (nW : ⟪n, W⟫ = 0) (nE : ⟪n, E⟫ = 0) (nA : ⟪n, A2⟫ ≠ 0)
    {a b c : ℝ} (h : a • W + b • E + c • A2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hc : c = 0 := by
    have := congrArg (fun v => ⟪n, v⟫) h
    simp only [inner_add_right, inner_smul_right, nW, nE, inner_zero_right] at this
    have : c * ⟪n, A2⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right nA
  subst hc
  have hEW : ⟪E, W⟫ = 0 := by rw [real_inner_comm]; exact hWE
  have ha : a = 0 := by
    have := congrArg (fun v => ⟪W, v⟫) h
    simp only [inner_add_right, inner_smul_right, hWE, inner_zero_right, zero_smul, add_zero,
      mul_zero, zero_add] at this
    have hp : ⟪W, W⟫ ≠ 0 := by simpa using hW
    exact (mul_eq_zero.1 this).resolve_right hp
  subst ha
  have hb : b = 0 := by
    have := congrArg (fun v => ⟪E, v⟫) h
    simp only [inner_add_right, inner_smul_right, hEW, inner_zero_right, zero_smul, add_zero,
      mul_zero, zero_add] at this
    have hp : ⟪E, E⟫ ≠ 0 := by simpa using hE
    exact (mul_eq_zero.1 this).resolve_right hp
  exact ⟨rfl, hb, rfl⟩

/-- Coefficient comparison in the quad equation (A47 sec. 1b):
`x3 - x0 = W + λ E - A2 = s (x4-x0) + t (x5-x0)` with `x4-x0 = F4 (W - v4 A2 + R E)`,
`x5 - x0 = F5 (W - u A2)` gives `s F4 + t F5 = 1`, `s F4 R = λ`, `s F4 v4 + t F5 u = 1`. -/
theorem quad_coeffs {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W E A2 n : V} (hW : W ≠ 0) (hE : E ≠ 0) (hWE : ⟪W, E⟫ = 0)
    (nW : ⟪n, W⟫ = 0) (nE : ⟪n, E⟫ = 0) (nA : ⟪n, A2⟫ ≠ 0)
    {lam s t F4 F5 v4 R u : ℝ}
    (h : W + lam • E - A2 = s • (F4 • (W - v4 • A2 + R • E)) + t • (F5 • (W - u • A2))) :
    s * F4 + t * F5 = 1 ∧ s * F4 * R = lam ∧ s * F4 * v4 + t * F5 * u = 1 := by
  have h' : (1 - s * F4 - t * F5) • W + (lam - s * F4 * R) • E +
      (-1 + s * F4 * v4 + t * F5 * u) • A2 = 0 := by
    have : (W + lam • E - A2) - (s • (F4 • (W - v4 • A2 + R • E)) + t • (F5 • (W - u • A2))) = 0 := by
      rw [h]; simp
    rw [← this]; module
  obtain ⟨a, b, c⟩ := indep3 hW hE hWE nW nE nA h'
  refine ⟨by linarith, by linarith, by linarith⟩

/-- (7): `λ v4 + (R - λ) u = R`, and `R > λ`, from the three coefficient identities
(`s, t, F4, F5 > 0`, `R > 0`). -/
theorem eq7 {lam s t F4 F5 v4 R u : ℝ} (hs : 0 < s) (ht : 0 < t) (h4 : 0 < F4) (h5 : 0 < F5)
    (hR : 0 < R) (c1 : s * F4 + t * F5 = 1) (c2 : s * F4 * R = lam)
    (c3 : s * F4 * v4 + t * F5 * u = 1) :
    lam * v4 + (R - lam) * u = R ∧ lam < R := by
  have ha : 0 < s * F4 := mul_pos hs h4
  have hb : 0 < t * F5 := mul_pos ht h5
  refine ⟨?_, ?_⟩
  · have e : t * F5 = 1 - s * F4 := by linarith
    rw [← c2]
    linear_combination R * c3 - R * u * e
  · rw [← c2]; nlinarith

/-! ## (2) the equal-depth sweep -/

section Sweep
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Gram data of the wall: `W·W = Q`, `E·E = D`, `W ⟂ E`, `A2·W = -δ`, `A2·E = χ`, `θ D = χ`. -/
structure Gram (W E A2 : V) (Q D δ χ θ : ℝ) : Prop where
  hW : ⟪W, W⟫ = Q
  hE : ⟪E, E⟫ = D
  hWE : ⟪W, E⟫ = 0
  hAW : ⟪A2, W⟫ = -δ
  hAE : ⟪A2, E⟫ = χ
  hθ : θ * D = χ

variable {W E A2 : V} {Q D δ χ θ : ℝ}

/-- `sJ = A2 - θ E` -/
def sJ (A2 E : V) (θ : ℝ) : V := A2 - θ • E
/-- `T(y) = W - y sJ` -/
def sT (W A2 E : V) (θ y : ℝ) : V := W - y • sJ A2 E θ

theorem Gram.hEW (G : Gram W E A2 Q D δ χ θ) : ⟪E, W⟫ = 0 := by rw [real_inner_comm]; exact G.hWE
theorem Gram.hWA (G : Gram W E A2 Q D δ χ θ) : ⟪W, A2⟫ = -δ := by rw [real_inner_comm]; exact G.hAW
theorem Gram.hEA (G : Gram W E A2 Q D δ χ θ) : ⟪E, A2⟫ = χ := by rw [real_inner_comm]; exact G.hAE

theorem Gram.J_E (G : Gram W E A2 Q D δ χ θ) : ⟪sJ A2 E θ, E⟫ = 0 := by
  simp only [sJ, inner_sub_left, real_inner_smul_left, G.hAE, G.hE]; linarith [G.hθ]

theorem Gram.E_J (G : Gram W E A2 Q D δ χ θ) : ⟪E, sJ A2 E θ⟫ = 0 := by
  rw [real_inner_comm]; exact G.J_E

theorem Gram.J_W (G : Gram W E A2 Q D δ χ θ) : ⟪sJ A2 E θ, W⟫ = -δ := by
  simp only [sJ, inner_sub_left, real_inner_smul_left, G.hAW, G.hEW]; ring

theorem Gram.W_J (G : Gram W E A2 Q D δ χ θ) : ⟪W, sJ A2 E θ⟫ = -δ := by
  rw [real_inner_comm]; exact G.J_W

theorem Gram.A_J (G : Gram W E A2 Q D δ χ θ) : ⟪A2, sJ A2 E θ⟫ = ⟪sJ A2 E θ, sJ A2 E θ⟫ := by
  have h : ⟪sJ A2 E θ + θ • E, sJ A2 E θ⟫ = ⟪A2, sJ A2 E θ⟫ := by
    congr 1; simp [sJ]
  rw [← h, inner_add_left, real_inner_smul_left, G.E_J]; ring

theorem Gram.T_E (G : Gram W E A2 Q D δ χ θ) (y : ℝ) : ⟪sT W A2 E θ y, E⟫ = 0 := by
  simp only [sT, inner_sub_left, real_inner_smul_left, G.J_E, G.hWE]; ring

/-- `z2 = z6` at every `T(y)`: `E = x6 - x2` is orthogonal to `T(y)`. -/
theorem Gram.A_T (G : Gram W E A2 Q D δ χ θ) (y : ℝ) :
    ⟪A2, sT W A2 E θ y⟫ = -(δ + y * ⟪sJ A2 E θ, sJ A2 E θ⟫) := by
  simp only [sT, inner_sub_right, real_inner_smul_right, G.hAW, G.A_J]; ring

theorem Gram.W_T (G : Gram W E A2 Q D δ χ θ) (y : ℝ) :
    ⟪W, sT W A2 E θ y⟫ = Q + y * δ := by
  simp only [sT, inner_sub_right, real_inner_smul_right, G.hW, G.W_J]; ring

/-- `Q P > δ²` when `W, J0` are independent. -/
theorem Gram.QP_gt (G : Gram W E A2 Q D δ χ θ) (hQ : 0 < Q)
    (hind : ∀ a b : ℝ, a • sJ A2 E θ + b • W = 0 → a = 0) :
    δ ^ 2 < Q * ⟪sJ A2 E θ, sJ A2 E θ⟫ := by
  have hZ : Q • sJ A2 E θ + δ • W ≠ 0 := by
    intro h
    have := hind Q δ h
    linarith
  have hpos : 0 < ⟪Q • sJ A2 E θ + δ • W, Q • sJ A2 E θ + δ • W⟫ := real_inner_self_pos.2 hZ
  have e : ⟪Q • sJ A2 E θ + δ • W, Q • sJ A2 E θ + δ • W⟫ =
      Q * (Q * ⟪sJ A2 E θ, sJ A2 E θ⟫ - δ ^ 2) := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, G.hW,
      G.J_W, G.W_J]
    ring
  rw [e] at hpos
  have := pos_of_mul_pos_right hpos hQ.le
  linarith

/-- (9) `z5 - z2 = F5 G5(y)`, `G5 = H - D5 B0` with `D5 = L5/F5`. -/
theorem Gram.z5 (G : Gram W E A2 Q D δ χ θ) {F L : ℝ} (hF : F ≠ 0) (y : ℝ) :
    ⟪F • W + L • A2, sT W A2 E θ y⟫ =
      F * ((Q + y * δ) - (L / F) * (δ + y * ⟪sJ A2 E θ, sJ A2 E θ⟫)) := by
  simp only [inner_add_left, real_inner_smul_left, G.W_T, G.A_T]
  field_simp
  ring

/-- (9) `z4 - z6 = F4 G4(y)`, `G4 = H - D4 B0` with `D4 = L4/F4` (`E ⟂ T`). -/
theorem Gram.z4 (G : Gram W E A2 Q D δ χ θ) {F K L : ℝ} (hF : F ≠ 0) (y : ℝ) :
    ⟪F • W + K • E + L • (A2 - E), sT W A2 E θ y⟫ =
      F * ((Q + y * δ) - (L / F) * (δ + y * ⟪sJ A2 E θ, sJ A2 E θ⟫)) := by
  have hET : ⟪E, sT W A2 E θ y⟫ = 0 := by rw [real_inner_comm]; exact G.T_E y
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, G.W_T, G.A_T, hET]
  field_simp
  ring

/-- facet `n7`: `n7(T y) = y (1 + w) > 0`. -/
theorem n7_T {n : V} {w : ℝ} (nW : ⟪n, W⟫ = 0) (nE : ⟪n, E⟫ = 0)
    (nA : ⟪n, A2⟫ = -(1 + w)) (y : ℝ) : ⟪n, sT W A2 E θ y⟫ = y * (1 + w) := by
  simp only [sT, sJ, inner_sub_right, real_inner_smul_right, nW, nE, nA]; ring

/-- affine form of a facet functional along the sweep. -/
theorem sT_inner (n : V) (y : ℝ) :
    ⟪n, sT W A2 E θ y⟫ = ⟪n, W⟫ - y * (⟪n, A2⟫ - θ * ⟪n, E⟫) := by
  simp only [sT, sJ, inner_sub_right, real_inner_smul_right]

/-- (8) the strictly negative facets `n0, n1, n2, n4` along the open ray. -/
theorem nT_neg (n : V) (hW : ⟪n, W⟫ ≤ 0) (hJ : 0 < ⟪n, A2⟫ - θ * ⟪n, E⟫) {y : ℝ} (hy : 0 < y) :
    ⟪n, sT W A2 E θ y⟫ < 0 := by
  rw [sT_inner]; nlinarith [mul_pos hy hJ]

/-- facet 6: `n6(T y) = (1-K) C5(y)`, `C5 = λ + (λ/D5 - θ) y`, `D5 = L5/F5`. -/
theorem n6_T (n : V) {K lam F L : ℝ} (hL : L ≠ 0)
    (h5 : ⟪n, F • W + L • A2⟫ = 0) (hW : ⟪n, W⟫ = lam * (1 - K)) (hE : ⟪n, E⟫ = -(1 - K)) (y : ℝ) :
    ⟪n, sT W A2 E θ y⟫ = (1 - K) * (lam + (lam / (L / F) - θ) * y) := by
  simp only [inner_add_right, real_inner_smul_right, hW] at h5
  have hA : ⟪n, A2⟫ = -(F * (lam * (1 - K))) / L := by
    field_simp; linarith
  rw [sT_inner, hA, hE, hW]
  field_simp
  ring

/-- facet 8: `n8(T y) = (1-J) C4(y)`, `C4 = η + ((η+κ)/D4 - (1-θ)) y`. -/
theorem n8_T (n : V) {J η F K L : ℝ} (hF : F ≠ 0) (hL : L ≠ 0)
    (h4 : ⟪n, F • W + K • E + L • (A2 - E)⟫ = 0) (hW : ⟪n, W⟫ = η * (1 - J))
    (hE : ⟪n, E⟫ = 1 - J) (y : ℝ) :
    ⟪n, sT W A2 E θ y⟫ = (1 - J) * (η + ((η + K / F) / (L / F) - (1 - θ)) * y) := by
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right, hW, hE] at h4
  have hA : ⟪n, A2⟫ = (1 - J) - (F * (η * (1 - J)) + K * (1 - J)) / L := by
    field_simp; linarith
  rw [sT_inner, hA, hE, hW]
  field_simp
  ring

/-- facet 3: `n3(T y) = n3(W) - y ((1-θ) α + θ β)`, so `sign n3(T y) = sign (y* - y)`. -/
theorem n3_T (n : V) {α β : ℝ} (hA : ⟪n, A2⟫ = α) (hE : ⟪n, E⟫ = α - β) (y : ℝ) :
    ⟪n, sT W A2 E θ y⟫ = ⟪n, W⟫ - y * ((1 - θ) * α + θ * β) := by
  rw [sT_inner, hA, hE]; ring

end Sweep

/-- coordinates of the sweep: `T(y) = (p - y) A + (m + (1-θ) y) B + (h + θ y) C`. -/
theorem Tv_coords {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A B C W : V} {p m h θ : ℝ} (hW : W = p • A + m • B + h • C) (y : ℝ) :
    sT W (A - B) (C - B) θ y = (p - y) • A + (m + (1 - θ) * y) • B + (h + θ * y) • C := by
  simp only [sT, sJ, hW]; module

/-- `T(p)` is a positive multiple of the 126 foot `V126 = (Y+k) B + (X+k) C` (Gram `X, Y, -k`). -/
theorem Tp_prop {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A B C W : V} {p m h θ Q D δ χ X Y k : ℝ}
    (G : Gram W (C - B) (A - B) Q D δ χ θ) (hW : W = p • A + m • B + h • C)
    (hBB : ⟪B, B⟫ = X) (hCC : ⟪C, C⟫ = Y) (hBC : ⟪B, C⟫ = -k)
    (hβ : 0 < m + (1 - θ) * p) (hY : 0 < Y + k) :
    ∃ c : ℝ, 0 < c ∧ sT W (A - B) (C - B) θ p = c • ((Y + k) • B + (X + k) • C) := by
  have hCB : ⟪C, B⟫ = -k := by rw [real_inner_comm]; exact hBC
  have hT := Tv_coords (θ := θ) hW p
  have hE := G.T_E p
  rw [hT] at hE
  simp only [inner_sub_right, inner_add_left, real_inner_smul_left, inner_sub_right, hBB, hCC, hBC,
    hCB] at hE
  have key : (m + (1 - θ) * p) * (X + k) = (h + θ * p) * (Y + k) := by linarith
  refine ⟨(m + (1 - θ) * p) / (Y + k), div_pos hβ hY, ?_⟩
  rw [hT]
  have e1 : (m + (1 - θ) * p) / (Y + k) * (Y + k) = m + (1 - θ) * p := by field_simp
  have e2 : (m + (1 - θ) * p) / (Y + k) * (X + k) = h + θ * p := by
    field_simp; linarith
  rw [sub_self, zero_smul, zero_add, smul_add, smul_smul, smul_smul, e1, e2]

/-- sign of `n3` at `V126` iff `y* < p` (`y* = n3(W)/s`, `s > 0`, `V126 ∝ T(p)`). -/
theorem n3_V126_neg_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W A2 E v n : V} {θ s ys p c : ℝ} (hs : 0 < s) (hc : 0 < c) (hy : ys * s = ⟪n, W⟫)
    (hn : ∀ y, ⟪n, sT W A2 E θ y⟫ = ⟪n, W⟫ - y * s) (hv : sT W A2 E θ p = c • v) :
    ⟪n, v⟫ < 0 ↔ ys < p := by
  have h1 : ⟪n, sT W A2 E θ p⟫ = c * ⟪n, v⟫ := by rw [hv, real_inner_smul_right]
  rw [hn] at h1
  constructor
  · intro h; nlinarith [mul_neg_of_pos_of_neg hc h]
  · intro h
    have : c * ⟪n, v⟫ < 0 := by rw [← h1]; nlinarith
    by_contra hh; push Not at hh; nlinarith [mul_nonneg hc.le hh]

/-! ## (2a) the bad intervals -/

/-- side `i` is bad at `y`: `C_i(y) = c - y e > 0` and `G_i(y) = Q' - y S < 0`
(`i = 5`: `c = λ`, `e = θ - λ/D5`; `i = 4`: `c = η`, `e = (1-θ) - (η+κ)/D4`; `Q' = Q - D δ`,
`S = D P - δ`). -/
def Bad (c e Q' S y : ℝ) : Prop := 0 < c - y * e ∧ Q' - y * S < 0

/-- `I_i` is an interval: `(Q'/S, c/e)` (open, possibly empty or unbounded). -/
theorem bad_iff_interval {c e Q' S y : ℝ} (hQ : 0 < Q') (hc : 0 < c) (hy : 0 < y) :
    Bad c e Q' S y ↔ (0 < S ∧ Q' / S < y) ∧ (e ≤ 0 ∨ y < c / e) := by
  unfold Bad
  constructor
  · rintro ⟨h1, h2⟩
    have hS : 0 < S := by
      by_contra h; push Not at h; nlinarith
    refine ⟨⟨hS, (div_lt_iff₀ hS).2 (by linarith)⟩, ?_⟩
    rcases le_or_gt e 0 with he | he
    · exact Or.inl he
    · exact Or.inr ((lt_div_iff₀ he).2 (by linarith))
  · rintro ⟨⟨hS, h2⟩, h3⟩
    refine ⟨?_, by have := (div_lt_iff₀ hS).1 h2; linarith⟩
    rcases h3 with he | h3
    · nlinarith [mul_nonneg hy.le (neg_nonneg.2 he)]
    · rcases le_or_gt e 0 with he | he
      · nlinarith [mul_nonneg hy.le (neg_nonneg.2 he)]
      · have := (lt_div_iff₀ he).1 h3; linarith

/-- `R0(y) = (Q + yδ)/(δ + yP)` is strictly decreasing for `QP > δ²`, `P > 0`, `Q > 0`, `δ >= 0`. -/
theorem R0_strictAnti {Q δ P y1 y2 : ℝ} (hP : 0 < P) (hδ : 0 ≤ δ) (hQP : δ ^ 2 < Q * P)
    (h1 : 0 < y1) (h12 : y1 < y2) :
    (Q + y2 * δ) / (δ + y2 * P) < (Q + y1 * δ) / (δ + y1 * P) := by
  have d1 : 0 < δ + y1 * P := by nlinarith [mul_nonneg h1.le hP.le]
  have d2 : 0 < δ + y2 * P := by nlinarith [mul_nonneg h1.le hP.le]
  rw [div_lt_div_iff₀ d2 d1]
  nlinarith [mul_pos (sub_pos.2 h12) (sub_pos.2 hQP)]

/-- `G(y) = H - D B0 <= 0` iff `D >= R0(y)`. -/
theorem G_nonpos_iff {Q δ P D y : ℝ} (hd : 0 < δ + y * P) :
    (Q + y * δ) - D * (δ + y * P) ≤ 0 ↔ (Q + y * δ) / (δ + y * P) ≤ D := by
  rw [div_le_iff₀ hd]; constructor <;> intro h <;> linarith

/-! ## (2b) the covering requirements (11) and their consequences (2c) -/

/-- The three requirements (11) on the wall leaf (Astra A47 2b): both sides are good below
`min(p, y*)`; both are bad on `(y*, p)` if `y* < p`; the union is dense on `(max(p, y*), ∞)`. -/
structure Cover11 (B5 B4 : ℝ → Prop) (p ys : ℝ) : Prop where
  avoid : ∀ y, 0 < y → y < p → y < ys → ¬ B5 y ∧ ¬ B4 y
  mid : ys < p → ∀ y, ys < y → y < p → B5 y ∧ B4 y
  dense : ∀ y0, max p ys ≤ y0 → ∀ ε : ℝ, 0 < ε → ∃ y, y0 < y ∧ y < y0 + ε ∧ (B5 y ∨ B4 y)

/-- Consequence of the middle requirement for ONE side: `a = y*` (`G(y*) = 0`) and `b >= p`. -/
theorem star_lt {c e Q' S ys p : ℝ} (hQ : 0 < Q') (hc : 0 < c) (hys : 0 < ys) (hlt : ys < p)
    (hav : ∀ y, 0 < y → y < ys → ¬ Bad c e Q' S y) (hmid : ∀ y, ys < y → y < p → Bad c e Q' S y) :
    Q' = ys * S ∧ (e ≤ 0 ∨ p ≤ c / e) := by
  have hb1 := hmid ((ys + p) / 2) (by linarith) (by linarith)
  have hS : 0 < S := by
    by_contra h; push Not at h
    have := hb1.2
    nlinarith [mul_nonneg (show (0:ℝ) ≤ (ys + p) / 2 by linarith) (neg_nonneg.2 h)]
  have hle : Q' ≤ ys * S := by
    by_contra h; push Not at h
    have ha : ys < Q' / S := (lt_div_iff₀ hS).2 h
    have hy2 : ys < (ys + min p (Q' / S)) / 2 := by
      have := lt_min hlt ha; linarith
    have hy2' : (ys + min p (Q' / S)) / 2 < p := by
      have := min_le_left p (Q' / S); linarith
    have hy2'' : (ys + min p (Q' / S)) / 2 < Q' / S := by
      have := min_le_right p (Q' / S); have := lt_min hlt ha; linarith
    have := (hmid _ hy2 hy2').2
    have := (lt_div_iff₀ hS).1 hy2''
    nlinarith
  have hge : ys * S ≤ Q' := by
    by_contra h; push Not at h
    have ha : Q' / S < ys := (div_lt_iff₀ hS).2 h
    have hapos : 0 < Q' / S := div_pos hQ hS
    have y3 : (Q' / S + ys) / 2 < ys := by linarith
    have y3p : 0 < (Q' / S + ys) / 2 := by linarith
    apply hav _ y3p y3
    refine ⟨?_, ?_⟩
    · have hy : (Q' / S + ys) / 2 < (ys + p) / 2 := by linarith
      rcases le_or_gt e 0 with he | he
      · nlinarith [mul_nonneg y3p.le (neg_nonneg.2 he)]
      · nlinarith [mul_lt_mul_of_pos_right hy he, hb1.1]
    · have : Q' / S < (Q' / S + ys) / 2 := by linarith
      have := (div_lt_iff₀ hS).1 this
      linarith
  refine ⟨le_antisymm hle hge, ?_⟩
  by_contra hcon; push Not at hcon
  obtain ⟨he, hp⟩ := hcon
  have hb1' := hb1.1
  have hcy : (ys + p) / 2 < c / e := (lt_div_iff₀ he).2 (by linarith)
  have y4 : max ys (c / e) < (max ys (c / e) + p) / 2 := by linarith [max_lt hlt hp]
  have y4' : (max ys (c / e) + p) / 2 < p := by linarith [max_lt hlt hp]
  have := (hmid _ (lt_of_le_of_lt (le_max_left _ _) y4) y4').1
  have h5 : (max ys (c / e) + p) / 2 < c / e := (lt_div_iff₀ he).2 (by linarith)
  have := le_max_right ys (c / e)
  linarith

/-- local dichotomy at a point `ys` for one side. -/
theorem bad_local {c e Q' S ys : ℝ} (hQ : 0 < Q') (hc : 0 < c) (hys : 0 < ys) :
    (Q' ≤ ys * S ∧ ys * e < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ y, ys < y → y < ys + ε → Bad c e Q' S y) ∨
    (∃ ε : ℝ, 0 < ε ∧ ∀ y, ys < y → y < ys + ε → ¬ Bad c e Q' S y) := by
  by_cases hg : Q' ≤ ys * S ∧ ys * e < c
  · left
    obtain ⟨h1, h2⟩ := hg
    have hS : 0 < S := by
      by_contra h; push Not at h; nlinarith [mul_nonneg hys.le (neg_nonneg.2 h)]
    have hεpos : 0 < (c - ys * e) / (|e| + 1) := div_pos (by linarith) (by positivity)
    refine ⟨h1, h2, (c - ys * e) / (|e| + 1), hεpos, ?_⟩
    intro y hy hy'
    set ε := (c - ys * e) / (|e| + 1) with hε
    have hε' : ε * (|e| + 1) = c - ys * e := by rw [hε]; field_simp
    refine ⟨?_, by nlinarith⟩
    have a1 : (y - ys) * e ≤ (y - ys) * |e| := mul_le_mul_of_nonneg_left (le_abs_self e) (by linarith)
    have a2 : (y - ys) * |e| ≤ ε * |e| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg e)
    nlinarith
  · right
    by_cases h : Q' ≤ ys * S
    · have h2 : c ≤ ys * e := by
        by_contra h2; exact hg ⟨h, by linarith⟩
      refine ⟨1, one_pos, fun y hy _ => fun hb => ?_⟩
      have he : 0 < e := by
        by_contra he; push Not at he; nlinarith [mul_nonneg hys.le (neg_nonneg.2 he)]
      have := hb.1
      nlinarith [mul_lt_mul_of_pos_right hy he]
    · push Not at h
      by_cases hS : S ≤ 0
      · refine ⟨1, one_pos, fun y hy _ => fun hb => ?_⟩
        have := hb.2
        nlinarith [mul_nonneg (show (0:ℝ) ≤ y by linarith) (neg_nonneg.2 hS)]
      · push Not at hS
        have ha : ys < Q' / S := (lt_div_iff₀ hS).2 h
        refine ⟨Q' / S - ys, by linarith, fun y hy hy' => fun hb => ?_⟩
        have := (lt_div_iff₀ hS).1 (show y < Q' / S by linarith)
        have := hb.2
        nlinarith

/-- A side that is not eventually bounded: `¬ (0 < S ∧ e <= 0)` gives an upper bound on the bad set. -/
theorem bad_bounded {c e Q' S : ℝ} (hQ : 0 < Q') (h : ¬ (0 < S ∧ e ≤ 0)) :
    ∃ M : ℝ, ∀ y, 0 < y → Bad c e Q' S y → y < M := by
  by_cases hS : 0 < S
  · have he : 0 < e := by
      by_contra he; exact h ⟨hS, not_lt.1 he⟩
    exact ⟨c / e, fun y _ hb => (lt_div_iff₀ he).2 (by linarith [hb.1])⟩
  · push Not at hS
    exact ⟨1, fun y hy hb => by
      have := hb.2
      nlinarith [mul_nonneg hy.le (neg_nonneg.2 hS)]⟩

/-- **The N3.V126 >= 0 residue (12)**: `p <= y*`; for at least one side `i` the interval condition
`R0(y*) <= Di <= R0(p)` (here in the equivalent form `G_i(y*) <= 0 <= G_i(p)`, `C_i(y*) > 0`), and for
at least one (possibly different) side `S_j > 0` and `e_j <= 0` (upper endpoint `+∞`). -/
def Residue12 (Q δ P p ys : ℝ) (D5 c5 e5 D4 c4 e4 : ℝ) : Prop :=
  p ≤ ys ∧
  ((((Q + ys * δ) - D5 * (δ + ys * P) ≤ 0 ∧ 0 ≤ (Q + p * δ) - D5 * (δ + p * P)) ∧ ys * e5 < c5) ∨
   (((Q + ys * δ) - D4 * (δ + ys * P) ≤ 0 ∧ 0 ≤ (Q + p * δ) - D4 * (δ + p * P)) ∧ ys * e4 < c4)) ∧
  ((0 < D5 * P - δ ∧ e5 ≤ 0) ∨ (0 < D4 * P - δ ∧ e4 ≤ 0))

/-- the left end of a good side is at least `p`: `G_i(p) >= 0`. -/
theorem good_side {c e Q' S ys p : ℝ} (hQ : 0 < Q') (hc : 0 < c) (hp0 : 0 < p) (hpys : p ≤ ys)
    (hloc : ys * e < c)
    (hav : ∀ y, 0 < y → y < p → ¬ Bad c e Q' S y) : p * S ≤ Q' := by
  by_contra h; push Not at h
  have hS : 0 < S := by
    by_contra hs; push Not at hs; nlinarith [mul_nonneg hp0.le (neg_nonneg.2 hs)]
  have ha : Q' / S < p := (div_lt_iff₀ hS).2 h
  have hapos : 0 < Q' / S := div_pos hQ hS
  have hy1 : Q' / S < (Q' / S + p) / 2 := by linarith
  apply hav ((Q' / S + p) / 2) (by linarith) (by linarith)
  refine ⟨?_, by have := (div_lt_iff₀ hS).1 hy1; linarith⟩
  rcases le_or_gt e 0 with he | he
  · nlinarith [mul_nonneg (show (0:ℝ) ≤ (Q' / S + p) / 2 by linarith) (neg_nonneg.2 he)]
  · nlinarith [mul_lt_mul_of_pos_right (show (Q' / S + p) / 2 < ys by linarith) he]

/-- The residue (12) from the covering requirements, when `y* >= p`. -/
theorem residue12_of_cover {Q δ P p ys D5 c5 e5 D4 c4 e4 : ℝ}
    (hQ5 : 0 < Q - D5 * δ) (hQ4 : 0 < Q - D4 * δ) (h5 : 0 < c5) (h4 : 0 < c4) (hp0 : 0 < p)
    (hp : p ≤ ys)
    (hC : Cover11 (Bad c5 e5 (Q - D5 * δ) (D5 * P - δ)) (Bad c4 e4 (Q - D4 * δ) (D4 * P - δ)) p ys) :
    Residue12 Q δ P p ys D5 c5 e5 D4 c4 e4 := by
  have hys : 0 < ys := lt_of_lt_of_le hp0 hp
  refine ⟨hp, ?_, ?_⟩
  · rcases bad_local (S := D5 * P - δ) (ys := ys) hQ5 h5 hys with ⟨g1, g2, -⟩ | ⟨ε5, hε5, hn5⟩
    · left
      have := good_side hQ5 h5 hp0 hp g2
        (fun y hy hyp => (hC.avoid y hy hyp (lt_of_lt_of_le hyp hp)).1)
      exact ⟨⟨by linarith, by linarith⟩, g2⟩
    · rcases bad_local (S := D4 * P - δ) (ys := ys) hQ4 h4 hys with ⟨g1, g2, -⟩ | ⟨ε4, hε4, hn4⟩
      · right
        have := good_side hQ4 h4 hp0 hp g2
          (fun y hy hyp => (hC.avoid y hy hyp (lt_of_lt_of_le hyp hp)).2)
        exact ⟨⟨by linarith, by linarith⟩, g2⟩
      · exfalso
        obtain ⟨y, hy1, hy2, hy3⟩ := hC.dense ys (max_le hp le_rfl) (min ε5 ε4) (lt_min hε5 hε4)
        rcases hy3 with hb | hb
        · exact hn5 y hy1 (by have := min_le_left ε5 ε4; linarith) hb
        · exact hn4 y hy1 (by have := min_le_right ε5 ε4; linarith) hb
  · by_contra hcon
    push Not at hcon
    obtain ⟨M5, hM5⟩ := bad_bounded hQ5 (fun h => absurd h.2 (not_le.2 (hcon.1 h.1)))
    obtain ⟨M4, hM4⟩ := bad_bounded hQ4 (fun h => absurd h.2 (not_le.2 (hcon.2 h.1)))
    have hm : ys ≤ max (max ys M5) M4 := le_trans (le_max_left _ _) (le_max_left _ _)
    obtain ⟨y, hy1, hy2, hy3⟩ := hC.dense (max (max ys M5) M4) (le_trans (max_le hp le_rfl) hm) 1 one_pos
    have hypos : 0 < y := by linarith
    rcases hy3 with hb | hb
    · have := hM5 y hypos hb
      have := le_trans (le_max_right ys M5) (le_trans (le_max_left _ _) hy1.le)
      linarith
    · have := hM4 y hypos hb
      have := le_trans (le_max_right _ M4) hy1.le
      linarith

/-! ## (3) the N3.V126 < 0 branch -/

open Minimality.H21 Minimality.T24.SAT Minimality.T24 in
/-- **(3), reduction** (A47 2c): on the wall, with `y* < p` (i.e. `N3.V126 < 0`), the covering
requirements (11) force `D4 = D5 = R0(y*)`, `N3.T(y*) = 0`, equal depths `z2 = z4 = z5 = z6` at
`T = T(y*) != 0`, hence `Copl2456`.  (The requirements (11) themselves come from the sweep rim
closers, unformalized: see the wrapper `wall_V126_neg`.) -/
theorem copl_of_cover {x : Fin 7 → ℝ³} {W A2 N3 : ℝ³} {Q D δ χ θ lam F5 L5 F4 K4 L4 p ys : ℝ}
    (G : Gram W (x 6 - x 2) A2 Q D δ χ θ)
    (h5 : x 5 - x 2 = F5 • W + L5 • A2)
    (h4 : x 4 - x 6 = F4 • W + K4 • (x 6 - x 2) + L4 • (A2 - (x 6 - x 2)))
    (hF5 : 0 < F5) (hF4 : 0 < F4) (hQ : 0 < Q) (hδ : 0 ≤ δ)
    (g5 : 0 < ⟪x 5 - x 2, W⟫) (g4 : 0 < ⟪x 4 - x 6, W⟫) (hlam : 0 < lam) (hlam1 : lam < 1)
    (hys : 0 < ys) (hlt : ys < p) (hn3 : ⟪N3, sT W A2 (x 6 - x 2) θ ys⟫ = 0)
    (hC : Cover11
      (Bad lam (θ - lam / (L5 / F5)) (Q - L5 / F5 * δ) (L5 / F5 * ⟪sJ A2 (x 6 - x 2) θ, sJ A2 (x 6 - x 2) θ⟫ - δ))
      (Bad (1 - lam) ((1 - θ) - ((1 - lam) + K4 / F4) / (L4 / F4)) (Q - L4 / F4 * δ)
        (L4 / F4 * ⟪sJ A2 (x 6 - x 2) θ, sJ A2 (x 6 - x 2) θ⟫ - δ)) p ys) :
    Minimality.A41f.Copl2456 x ∧ ⟪N3, sT W A2 (x 6 - x 2) θ ys⟫ = 0 ∧
      ⟪sT W A2 (x 6 - x 2) θ ys, x 2⟫ = ⟪sT W A2 (x 6 - x 2) θ ys, x 6⟫ ∧
      ⟪sT W A2 (x 6 - x 2) θ ys, x 2⟫ = ⟪sT W A2 (x 6 - x 2) θ ys, x 5⟫ ∧
      ⟪sT W A2 (x 6 - x 2) θ ys, x 2⟫ = ⟪sT W A2 (x 6 - x 2) θ ys, x 4⟫ := by
  set E := x 6 - x 2 with hE
  set P := ⟪sJ A2 E θ, sJ A2 E θ⟫ with hP
  set T := sT W A2 E θ ys with hT
  have hF5' := hF5.ne'
  have hF4' := hF4.ne'
  have hQ5 : 0 < Q - L5 / F5 * δ := by
    have e : ⟪x 5 - x 2, W⟫ = F5 * (Q - L5 / F5 * δ) := by
      rw [h5]; simp only [inner_add_left, real_inner_smul_left, G.hW, G.hAW]; field_simp; ring
    rw [e] at g5; exact pos_of_mul_pos_right g5 hF5.le
  have hQ4 : 0 < Q - L4 / F4 * δ := by
    have e : ⟪x 4 - x 6, W⟫ = F4 * (Q - L4 / F4 * δ) := by
      rw [h4]
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left, G.hW, G.hAW, G.hEW]
      field_simp; ring
    rw [e] at g4; exact pos_of_mul_pos_right g4 hF4.le
  obtain ⟨s5, -⟩ := star_lt hQ5 hlam hys hlt
    (fun y hy hyl => (hC.avoid y hy (hyl.trans hlt) hyl).1) (fun y a b => (hC.mid hlt y a b).1)
  obtain ⟨s4, -⟩ := star_lt hQ4 (by linarith : 0 < 1 - lam) hys hlt
    (fun y hy hyl => (hC.avoid y hy (hyl.trans hlt) hyl).2) (fun y a b => (hC.mid hlt y a b).2)
  have z5 : ⟪x 5 - x 2, T⟫ = 0 := by
    rw [h5, hT, G.z5 hF5']
    have : (Q + ys * δ) - L5 / F5 * (δ + ys * P) = 0 := by linarith
    rw [this]; ring
  have z4 : ⟪x 4 - x 6, T⟫ = 0 := by
    rw [h4, hT, G.z4 hF4']
    have : (Q + ys * δ) - L4 / F4 * (δ + ys * P) = 0 := by linarith
    rw [this]; ring
  have z6 : ⟪x 6 - x 2, T⟫ = 0 := by rw [real_inner_comm]; exact G.T_E ys
  have hT0 : T ≠ 0 := by
    intro h0
    have := G.W_T ys
    rw [← hT, h0, inner_zero_right] at this
    nlinarith [mul_nonneg hys.le hδ]
  have c6 : ⟪T, x 6⟫ = ⟪T, x 2⟫ := by
    rw [real_inner_comm (x 6) T, real_inner_comm (x 2) T]; simp only [inner_sub_left] at z6; linarith
  have c5 : ⟪T, x 5⟫ = ⟪T, x 2⟫ := by
    rw [real_inner_comm (x 5) T, real_inner_comm (x 2) T]; simp only [inner_sub_left] at z5; linarith
  have c4 : ⟪T, x 4⟫ = ⟪T, x 2⟫ := by
    rw [real_inner_comm (x 4) T, real_inner_comm (x 2) T]
    simp only [inner_sub_left] at z4 z6; linarith
  exact ⟨⟨T, ⟪T, x 2⟫, hT0, rfl, c4, c5, c6⟩, hn3, c6.symm, c5.symm, c4.symm⟩

open Minimality.H21 Minimality.T24.SAT Minimality.T24 in
/-- **(3) wrapper**: given the rim dichotomy of the sweep (each failure of (11) is a `LexAny` or
`FacetCellF` leaf: sec. 2b, NOT formalized), the `N3.V126 < 0` branch ends in
`LexAny ∨ FacetCellF ∨ (Copl2456 ∧ N3.T = 0 ∧ z2 = z4 = z5 = z6)`. -/
theorem wall_V126_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {W A2 N3 : ℝ³}
    {Q D δ χ θ lam F5 L5 F4 K4 L4 p ys : ℝ}
    (G : Gram W (x 6 - x 2) A2 Q D δ χ θ)
    (h5 : x 5 - x 2 = F5 • W + L5 • A2)
    (h4 : x 4 - x 6 = F4 • W + K4 • (x 6 - x 2) + L4 • (A2 - (x 6 - x 2)))
    (hF5 : 0 < F5) (hF4 : 0 < F4) (hQ : 0 < Q) (hδ : 0 ≤ δ)
    (g5 : 0 < ⟪x 5 - x 2, W⟫) (g4 : 0 < ⟪x 4 - x 6, W⟫) (hlam : 0 < lam) (hlam1 : lam < 1)
    (hys : 0 < ys) (hlt : ys < p) (hn3 : ⟪N3, sT W A2 (x 6 - x 2) θ ys⟫ = 0)
    (hrim : Minimality.Gen.LexAny F ∨ Minimality.T24.Z0.FacetCellF F ∨
      Cover11
      (Bad lam (θ - lam / (L5 / F5)) (Q - L5 / F5 * δ) (L5 / F5 * ⟪sJ A2 (x 6 - x 2) θ, sJ A2 (x 6 - x 2) θ⟫ - δ))
      (Bad (1 - lam) ((1 - θ) - ((1 - lam) + K4 / F4) / (L4 / F4)) (Q - L4 / F4 * δ)
        (L4 / F4 * ⟪sJ A2 (x 6 - x 2) θ, sJ A2 (x 6 - x 2) θ⟫ - δ)) p ys) :
    Minimality.Gen.LexAny F ∨ Minimality.T24.Z0.FacetCellF F ∨
      (Minimality.A41f.Copl2456 x ∧ ⟪N3, sT W A2 (x 6 - x 2) θ ys⟫ = 0) := by
  rcases hrim with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨c, hn, -⟩ := copl_of_cover G h5 h4 hF5 hF4 hQ hδ g5 g4 hlam hlam1 hys hlt hn3 h
    exact Or.inr (Or.inr ⟨c, hn⟩)

end Minimality.A47
