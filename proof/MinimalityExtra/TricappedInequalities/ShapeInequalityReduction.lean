module

public import MinimalityExtra.TricappedInequalities.ShapeInequality

/-!
# `ShapeInequality`: the reduction to seven letters

Suppose the seven rows hold at `X, E`, but `F₁ ≤ 0`. Put `z = s X - E`. Then `0 ≤ z < 1`, and in the coordinates `Y = (X - (1 - r) z) / (1 - z)`,
`Z = z / (1 - z)` every row is linear in `Y` and in `Z`. We divide by `u = 1 - s`:

  `p = 1 - d u`, `Y = q - u η`, `e = q - u κ`, `t = u τ`, `j = u w`.

Then `τ`, `w` and `Z` are eliminated by hand, since each of them occurs linearly and with a known sign. What is left are inequalities for the seven
letters `s, d, q, r, η, κ, l` with `l = 1 - D - p (1 - r)`, in a closed box (`Seven.Box`, `Seven.Rows`). `SevenLetters` says that they have no
solution.

For `F₂` a shorter reduction gives the five letters `s, r, q, e, c` with `E = e c` (`FiveLetters`).
-/

@[expose] public section

namespace MinimalityExtra.TricappedShapeInequality

/-- The seven letters. -/
structure Seven where
  (s d q r η κ l : ℝ)

namespace Seven

variable (m : Seven)

def u : ℝ := 1 - m.s
def y : ℝ := 1 - m.r
def p : ℝ := 1 - m.d * m.u
def Y : ℝ := m.q - m.u * m.η
def e : ℝ := m.q - m.u * m.κ
def b : ℝ := 1 - m.s * m.y
def B : ℝ := m.b + m.e
def J : ℝ := m.r * m.s + m.q
def G : ℝ := m.r + m.q - m.r * m.q
def R : ℝ := m.q + m.p * m.r
def W : ℝ := m.b * (m.η - m.κ) - m.e * m.Y
def Q : ℝ := m.b * (m.q * m.Y - m.u * m.G) + m.s * m.G * m.e
def K : ℝ := m.B * m.J * m.s * m.d + (1 - m.d) * m.Q
def c : ℝ := m.r * (m.b + m.s * m.Y)
/-- From the row `HA`. -/
def f : ℝ := m.K * m.W - (1 - m.d) * m.Q * m.c
/-- An upper bound of `t / r`. -/
def h : ℝ := m.q - m.p * m.y - m.l
def T : ℝ := m.r * m.h - m.u
def V : ℝ := m.B * m.J * m.Y - m.b * m.q * m.Y - m.e * m.G
def V' : ℝ := m.V + m.y * (1 - m.Y) * (m.B * m.J)
/-- From the row `ten`. -/
def g : ℝ := m.p - m.q * m.d * m.s - m.η * m.p * m.s
def A₀ : ℝ := m.G * (m.q - m.d * m.u - m.s * (m.R - m.l))
def A₁ : ℝ := m.s * m.J * (m.R - m.l) - m.u * (1 - m.d) * m.G - m.r * m.b * m.s
def L : ℝ := m.s * m.b * m.G + m.e * m.J
def N : ℝ := m.L * m.y - m.b * (m.e * m.G + m.b * m.r)
def M : ℝ := m.e * (m.J - m.u * m.G) - m.u * m.b * m.G

/-- The closed box of the seven letters. -/
structure Box : Prop where
  s : 0 ≤ m.s ∧ m.s ≤ 1
  d : 0 ≤ m.d ∧ m.d ≤ 1
  q : 0 ≤ m.q ∧ m.q ≤ 1
  r : 0 ≤ m.r ∧ m.r ≤ 1
  η : 0 ≤ m.η ∧ m.η ≤ 2
  κ : 0 ≤ m.κ ∧ m.κ ≤ 2
  l : 0 ≤ m.l ∧ m.l ≤ 1

/-- The inequalities for the seven letters. -/
structure Rows : Prop where
  ten : 0 ≤ m.g
  HA : 0 ≤ m.K ∨ 0 ≤ m.Q ∨ m.W ≤ m.c → 0 ≤ m.f
  WO : 0 ≤ m.b * m.V + m.T * m.V'
  WOHA : 0 ≤ m.Q → 0 ≤ m.b * m.V * ((1 - m.d) * m.Q * m.c) + m.f * m.u * m.V'
  KJ : 0 ≤ m.u * (1 - m.d) * m.B * (m.r * m.l + m.y * m.R) -
    (m.G - m.q * m.Y) * (m.u * (1 - m.d) * m.y + m.l) * (m.p * m.B - m.s * m.l)
  EL : 0 ≤ m.s * m.R * (m.A₀ + m.A₁ * m.Y) + m.g * m.u * max (m.A₀ + m.A₁ * m.y + m.r * m.b) 0
  T : 0 ≤ m.T
  ek : 0 ≤ m.κ - m.d
  es : 0 ≤ m.s - m.e
  WA : 0 ≤ m.b * m.M + m.s * max m.N 0
  WA' : m.N ≤ 0 → 0 ≤ m.M
  W : 0 ≤ m.W
  WA'' : 0 ≤ m.s * m.R * (m.L * m.Y - m.b * m.e * m.G) + m.g * m.u * max m.N 0
  h : 0 ≤ m.h - m.u

/-- The eight numbers from the seven letters and `τ = t / u`, `w = j / u`. -/
def num (τ w : ℝ) : Num := ⟨m.p, m.q, m.r, m.s, m.e, m.u * w, 1 - m.p * m.y - m.l, m.u * τ⟩

end Seven

/-- **The statement about seven letters**: the inequalities have no solution in the closed box. -/
def SevenLetters : Prop := ∀ m : Seven, m.Box → ¬ m.Rows

/-! ### The numbers in the letters -/

namespace Seven

variable {m : Seven} {τ w X E Z : ℝ}

theorem num_b : (m.num τ w).b = m.b := by simp only [num, Num.b, b, y]; ring
theorem num_B : (m.num τ w).B = m.B := by rw [Num.B, num_b]; rfl
theorem num_J : (m.num τ w).J = m.J := rfl
theorem num_G : (m.num τ w).G = m.G := rfl
theorem num_a : (m.num τ w).a = m.u * (1 - m.d) := by simp only [num, Num.a, p, u]; ring
theorem num_k : (m.num τ w).k = m.q - m.d * m.u := by simp only [num, Num.k, p, u]; ring
theorem num_P : (m.num τ w).P = m.R - m.l := by rw [Num.P, num_k]; simp only [num, R, p, u, y]; ring
theorem num_H : (m.num τ w).H = m.p * m.B - m.s * m.l := by rw [Num.H, num_a]; simp only [num, B, b, p, u, y]; ring
theorem num_bD : (m.num τ w).b - (m.num τ w).D = m.u * (1 - m.d) * m.y + m.l := by rw [num_b]; simp only [num, b, p, u, y]; ring

/-- The signs of the numbers, and the two coordinates. -/
structure Point (m : Seven) (τ w X E Z : ℝ) : Prop where
  s0 : 0 < m.s
  u0 : 0 < m.u
  r0 : 0 < m.r
  y0 : 0 < m.y
  q0 : 0 < m.q
  q1 : m.q < 1
  e0 : 0 < m.e
  es : m.e < m.s
  d0 : 0 < m.d
  d1 : 0 < 1 - m.d
  p0 : 0 < m.p
  l0 : 0 < m.l
  w0 : 0 < w
  wτ : w < τ
  τ1 : 1 ≤ τ
  Tτ : m.u * τ ≤ m.r * m.h
  Y0 : 0 ≤ m.Y
  Z0 : 0 ≤ Z
  ZY : m.b * Z ≤ m.s * m.Y
  hX : X * (1 + Z) = m.Y + m.y * Z
  hE : E * (1 + Z) = m.s * m.Y - m.b * Z

namespace Point

variable (P : Point m τ w X E Z)
include P

theorem Z1 : 0 < 1 + Z := by linarith [P.Z0]
theorem s1 : m.s < 1 := by have := P.u0; unfold Seven.u at this; linarith
theorem r1 : m.r < 1 := by have := P.y0; unfold Seven.y at this; linarith
theorem b0 : 0 < m.b := by
  have := mul_pos P.r0 P.s0
  have := P.s1
  unfold Seven.b Seven.y; linarith
theorem B0 : 0 < m.B := add_pos P.b0 P.e0
theorem J0 : 0 < m.J := add_pos (mul_pos P.r0 P.s0) P.q0
theorem qG : m.q ≤ m.G := by
  have := mul_nonneg P.r0.le (sub_nonneg.2 P.q1.le)
  unfold Seven.G; linarith
theorem G0 : 0 < m.G := P.q0.trans_le P.qG
theorem R0 : 0 < m.R := add_pos P.q0 (mul_pos P.p0 P.r0)
theorem L0 : 0 < m.L := add_pos (mul_pos (mul_pos P.s0 P.b0) P.G0) (mul_pos P.e0 P.J0)
theorem c0 : 0 < m.c := mul_pos P.r0 (add_pos_of_pos_of_nonneg P.b0 (mul_nonneg P.s0.le P.Y0))
theorem bD0 : 0 < m.u * (1 - m.d) * m.y + m.l := add_pos (mul_pos (mul_pos P.u0 P.d1) P.y0) P.l0
theorem h_pos : 0 < m.h := pos_of_mul_pos_right ((mul_pos P.u0 (P.w0.trans P.wτ)).trans_le P.Tτ) P.r0.le

theorem T0 : m.u * (τ - 1) ≤ m.T := by have := P.Tτ; unfold Seven.T; linarith
theorem T_nonneg : 0 ≤ m.T := (mul_nonneg P.u0.le (sub_nonneg.2 P.τ1)).trans P.T0
theorem h_ge : 0 ≤ m.h - m.u := by
  have h1 := P.T_nonneg
  have h2 := mul_nonneg P.y0.le P.h_pos.le
  unfold Seven.T at h1
  unfold Seven.y at h2
  linarith

/-- `H > 0`. -/
theorem H0 : 0 < m.p * m.B - m.s * m.l := by
  have h1 := P.h_pos
  have h2 := mul_pos P.s0 h1
  have h3 := mul_pos P.p0 P.e0
  have h4 := mul_pos P.s0 (sub_pos.2 P.q1)
  have h5 := mul_pos P.u0 P.d1
  have e : m.p * m.B - m.s * m.l = m.u * (1 - m.d) + m.s * m.h + m.s * (1 - m.q) + m.p * m.e := by
    unfold Seven.h Seven.B Seven.b Seven.p Seven.u; ring
  rw [e]; linarith

/-! ### One lemma for each row -/

/-- From `F₁ ≤ 0`. -/
theorem W_ge (F : (m.num τ w).F1 X E ≤ 0) : w * m.c ≤ m.W := by
  have r0 := P.r0.ne'
  have e1 : m.r * (m.num τ w).F1 X E = (m.b + m.r * (m.u * w) - m.r * m.B) * E + m.B * m.b * X - m.b * (m.e - m.r * (m.u * w)) := by
    unfold Num.F1; rw [num_b, num_B]; simp only [num]; field_simp
  have e2 : (1 + Z) * (m.r * (m.num τ w).F1 X E) = -(m.u * (m.W - w * m.c)) := by
    rw [e1]
    have h1 : m.u * m.η = m.q - m.Y := by unfold Seven.Y; ring
    have h2 : m.u * m.κ = m.q - m.e := by unfold Seven.e; ring
    have h3 : m.u * m.W = m.b * (m.e - m.Y) - m.u * m.e * m.Y := by unfold Seven.W; linear_combination m.b * (h1 - h2)
    have h4 : -(m.u * (m.W - w * m.c)) = -(m.b * (m.e - m.Y) - m.u * m.e * m.Y) + m.u * w * m.c := by linear_combination -h3
    rw [h4]
    have hX := P.hX
    have hE := P.hE
    unfold Seven.c Seven.B
    unfold Seven.b Seven.u Seven.y at *
    linear_combination (1 - m.s * (1 - m.r) + m.r * ((1 - m.s) * w) - m.r * (1 - m.s * (1 - m.r) + m.e)) * hE +
      (1 - m.s * (1 - m.r) + m.e) * (1 - m.s * (1 - m.r)) * hX
  have h1 : (1 + Z) * (m.r * (m.num τ w).F1 X E) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos P.Z1.le (mul_nonpos_of_nonneg_of_nonpos P.r0.le F)
  have h2 : 0 ≤ m.u * (m.W - w * m.c) := by linarith
  linarith [nonneg_of_mul_nonneg_right h2 P.u0]

theorem W0 (F : (m.num τ w).F1 X E ≤ 0) : 0 < m.W := (mul_pos P.w0 P.c0).trans_le (P.W_ge F)

/-- `Y < e`, in a strong form. -/
theorem Y_lt (F : (m.num τ w).F1 X E ≤ 0) : m.Y * (m.b + m.u * m.e) < m.b * m.e := by
  have h := mul_pos P.u0 (P.W0 F)
  have e : m.u * m.W = m.b * m.e - m.Y * (m.b + m.u * m.e) := by
    have h1 : m.u * m.η = m.q - m.Y := by unfold Seven.Y; ring
    have h2 : m.u * m.κ = m.q - m.e := by unfold Seven.e; ring
    unfold Seven.W; linear_combination m.b * (h1 - h2)
  rw [e] at h; linarith

theorem Y_le_e (F : (m.num τ w).F1 X E ≤ 0) : m.Y < m.e := by
  have h := P.Y_lt F
  have h1 := mul_nonneg P.Y0 (mul_pos P.u0 P.e0).le
  exact lt_of_mul_lt_mul_left (by linarith) P.b0.le

theorem Y1 (F : (m.num τ w).F1 X E ≤ 0) : 0 < 1 - m.Y := by linarith [P.Y_le_e F, P.es, P.s1]

theorem rho_le : (m.num τ w).rho = m.u * (1 - m.d) / m.s ∨ m.e < m.q - m.d * m.u - (m.num τ w).rho := by
  unfold Num.rho
  rw [num_a, num_P, num_H]
  change max (_ / m.s) _ = _ ∨ _ < _ - max (_ / m.s) _
  rcases le_or_gt (m.u * (1 - m.d) * (m.R - m.l) / (m.p * m.B - m.s * m.l)) (m.u * (1 - m.d) / m.s) with h | h
  · exact Or.inl (max_eq_left h)
  · right
    rw [max_eq_right h.le]
    have a0 := mul_pos P.u0 P.d1
    have H0 := P.H0
    obtain ⟨a, ha⟩ : ∃ a, a = m.u * (1 - m.d) := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, k = m.q - m.d * m.u := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D, D = 1 - m.p * m.y - m.l := ⟨_, rfl⟩
    have ap : a = m.p - m.s := by rw [ha]; unfold Seven.p Seven.u; ring
    have eP : m.R - m.l = k + D := by rw [hk, hD]; unfold Seven.R Seven.p Seven.u Seven.y; ring
    have eH : m.p * m.B - m.s * m.l = a + m.s * D + m.p * m.e := by
      rw [ap, hD]; unfold Seven.B Seven.b; ring
    have D0 : 0 < D := by
      have h1 := P.h_pos
      have := P.q1
      rw [hD]; unfold Seven.h at h1; linarith
    rw [← ha, eP, eH] at h ⊢
    rw [← ha] at a0
    rw [eH] at H0
    rw [← hk]
    rw [div_lt_div_iff₀ P.s0 H0] at h
    have h1 : a + m.p * m.e < m.s * k := by
      have : a * (a + m.p * m.e) < a * (m.s * k) := by linarith
      exact lt_of_mul_lt_mul_left this a0.le
    have ps : m.s < m.p := by linarith
    have h2 : 0 < m.s * (k - m.e) - a := by
      have := mul_pos (sub_pos.2 ps) P.e0
      linarith
    have h3 : 0 < k - m.e := pos_of_mul_pos_right (show 0 < m.s * (k - m.e) by linarith) P.s0.le
    have h4 : 0 < m.p * (k - m.e) - a := by
      have := mul_pos (sub_pos.2 ps) h3
      linarith
    have h5 : a * (k + D) / (a + m.s * D + m.p * m.e) < k - m.e := by
      rw [div_lt_iff₀ H0]
      have := mul_pos D0 h2
      have := mul_pos P.e0 h4
      linarith
    linarith

/-- The row `ten`. -/
theorem ten (F : (m.num τ w).F1 X E ≤ 0) (O : (m.num τ w).Rows X E) : m.s * m.R * Z ≤ m.g * m.u := by
  have h := O.ten
  have hr := P.rho_le
  rw [num_a, num_k] at h
  generalize (m.num τ w).rho = ρ at h hr
  simp only [num] at h
  have h1 := mul_nonneg h P.Z1.le
  have hy : m.y = 1 - m.r := rfl
  have hb : m.b = 1 - m.s * m.y := rfl
  have hp : m.p = 1 - m.d * m.u := rfl
  have hu : m.u = 1 - m.s := rfl
  have e1 : ((m.u * (1 - m.d) - ρ * m.s) * X + (1 + ρ) * E - (m.q - m.d * m.u - ρ)) * (1 + Z) =
      m.p * m.Y - (m.q - m.d * m.u - ρ) - m.R * Z := by
    unfold Seven.R
    linear_combination (m.u * (1 - m.d) - ρ * m.s) * P.hX + (1 + ρ) * P.hE - (1 + ρ) * Z * hb + (m.Y + m.y * Z) * (hu - hp) + m.p * Z * hy + Z * hp
  rw [e1] at h1
  have h2 := mul_nonneg P.R0.le P.Z0
  rcases hr with hr | hr
  · have h3 : m.s * ρ = m.u * (1 - m.d) := by rw [hr]; field_simp [P.s0.ne']
    have h4 := mul_nonneg P.s0.le h1
    have hη : m.u * m.η = m.q - m.Y := by unfold Seven.Y; ring
    have e2 : m.g * m.u = m.s * (m.p * m.Y - (m.q - m.d * m.u - ρ) - m.R * Z) + m.s * m.R * Z := by
      unfold Seven.g
      linear_combination -m.p * m.s * hη - h3 + (m.p - 1) * hu + (1 - m.q * m.s - m.s) * hp
    linarith
  · exfalso
    have h3 := P.Y_le_e F
    have h4 : m.p * m.Y ≤ m.Y := by
      have := mul_nonneg (mul_pos P.d0 P.u0).le P.Y0
      rw [hp]; linarith
    linarith

theorem g0 (F : (m.num τ w).F1 X E ≤ 0) (O : (m.num τ w).Rows X E) : 0 ≤ m.g :=
  nonneg_of_mul_nonneg_left ((mul_nonneg (mul_pos P.s0 P.R0).le P.Z0).trans (P.ten F O)) P.u0

/-- A row `0 ≤ A + S Z`, with the bound of `Z` from the row `ten`. -/
theorem with_ten (F : (m.num τ w).F1 X E ≤ 0) (O : (m.num τ w).Rows X E) {A S : ℝ} (h : 0 ≤ A + Z * S) :
    0 ≤ m.s * m.R * A + m.g * m.u * max S 0 := by
  have h1 := mul_nonneg (mul_pos P.s0 P.R0).le h
  have h2 := mul_le_mul_of_nonneg_right (P.ten F O) (le_max_right S 0)
  have h3 := mul_le_mul_of_nonneg_left (le_max_left S 0) (mul_nonneg (mul_pos P.s0 P.R0).le P.Z0)
  linarith

/-- The row `HA`. -/
theorem HA (F : (m.num τ w).F1 X E ≤ 0) (O : (m.num τ w).Rows X E) : (1 - m.d) * τ * m.Q ≤ m.K * w := by
  have h := O.HA
  rw [num_a, num_b, num_B, num_J, num_G] at h
  have tj : 0 < τ - w := sub_pos.2 P.wτ
  have hz : m.s * (1 - m.p) * (m.u * w) / (m.u * τ - m.u * w) * (τ - w) = m.s * (m.d * m.u) * w := by
    have := P.u0.ne'
    have := tj.ne'
    have hp : 1 - m.p = m.d * m.u := by unfold Seven.p; ring
    rw [hp, show m.u * τ - m.u * w = m.u * (τ - w) by ring]
    field_simp
  simp only [num] at h
  generalize m.s * (1 - m.p) * (m.u * w) / (m.u * τ - m.u * w) = ζ at h hz
  have hJ : m.J * m.y + m.r * m.b = m.G := by unfold Seven.J Seven.y Seven.b Seven.G Seven.y; ring
  have hJ' : m.J * m.Y - m.r * (m.s * m.Y) = m.q * m.Y := by unfold Seven.J; ring
  have a0 := mul_pos P.u0 P.d1
  have h1 := mul_nonneg h P.Z1.le
  have h2 : 0 ≤ m.u * (1 - m.d) * m.G * (m.b - m.s * m.B) + m.B * m.J * ζ - m.u * (1 - m.d) * m.b * (m.q * m.Y) := by
    by_contra hc
    have h3 : m.q * m.Y ≤ m.G := (mul_le_of_le_one_right P.q0.le (by linarith [P.Y1 F])).trans P.qG
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos a0 P.b0).le
    have h5 := mul_nonneg P.Z0 (sub_nonneg.2 h4)
    have h6 := mul_nonneg P.Z0 (neg_nonneg.2 (not_le.1 hc).le)
    have e : (m.u * (1 - m.d) * m.G * (m.b - m.s * m.B) + m.B * m.J * ζ - m.u * (1 - m.d) * m.b * m.J * X + m.u * (1 - m.d) * m.b * m.r * E) * (1 + Z)
        =
        (1 + Z) * (m.u * (1 - m.d) * m.G * (m.b - m.s * m.B) + m.B * m.J * ζ) - m.u * (1 - m.d) * m.b * (m.q * m.Y) -
          Z * (m.u * (1 - m.d) * m.b * m.G) := by
      linear_combination -(m.u * (1 - m.d) * m.b * m.J) * P.hX + (m.u * (1 - m.d) * m.b * m.r) * P.hE -
        (m.u * (1 - m.d) * m.b) * (Z * hJ + hJ')
    rw [e] at h1
    linarith
  have h3 := mul_nonneg h2 tj.le
  have hu : m.u * (m.K * w - (1 - m.d) * τ * m.Q) =
      (m.u * (1 - m.d) * m.G * (m.b - m.s * m.B) + m.B * m.J * ζ - m.u * (1 - m.d) * m.b * (m.q * m.Y)) * (τ - w) := by
    unfold Seven.K Seven.Q
    have hB : m.b - m.s * m.B = m.u * m.b - m.s * m.e := by unfold Seven.B Seven.u; ring
    rw [hB]
    linear_combination -(m.B * m.J) * hz
  rw [← hu] at h3
  linarith [nonneg_of_mul_nonneg_right h3 P.u0]

theorem f_ge (F : (m.num τ w).F1 X E ≤ 0) (O : (m.num τ w).Rows X E) (hQ : 0 ≤ m.Q) : (τ - 1) * ((1 - m.d) * m.Q * m.c) ≤ m.f := by
  have h1 := P.HA F O
  have h2 : 0 ≤ m.K := add_nonneg (mul_pos (mul_pos (mul_pos P.B0 P.J0) P.s0) P.d0).le (mul_nonneg P.d1.le hQ)
  have h3 := mul_le_mul_of_nonneg_left (P.W_ge F) h2
  have h4 := mul_le_mul_of_nonneg_right h1 P.c0.le
  unfold Seven.f; linarith

theorem f0 (F : (m.num τ w).F1 X E ≤ 0) (O : (m.num τ w).Rows X E) (hg : 0 ≤ m.K ∨ 0 ≤ m.Q ∨ m.W ≤ m.c) : 0 ≤ m.f := by
  have h0 := mul_pos (mul_pos (mul_pos P.B0 P.J0) P.s0) P.d0
  rcases le_or_gt 0 m.Q with hQ | hQ
  · exact (mul_nonneg (sub_nonneg.2 P.τ1) (mul_nonneg (mul_nonneg P.d1.le hQ) P.c0.le)).trans (P.f_ge F O hQ)
  · have h1 := mul_pos (mul_pos P.d1 (neg_pos.2 hQ)) P.c0
    rcases le_or_gt 0 m.K with hK | hK
    · have := mul_nonneg hK (P.W0 F).le
      unfold Seven.f; linarith
    · have hW : m.W ≤ m.c := by
        rcases hg with hg | hg | hg
        · exact absurd hg hK.not_ge
        · exact absurd hg hQ.not_ge
        · exact hg
      have h2 := mul_nonneg (neg_pos.2 hK).le (sub_nonneg.2 hW)
      have h3 := mul_pos h0 P.c0
      have h4 : m.K * m.c = m.B * m.J * m.s * m.d * m.c + (1 - m.d) * m.Q * m.c := by unfold Seven.K; ring
      unfold Seven.f; linarith

/-- The coefficient of `Z` in the row `WO`. -/
theorem WO_coeff : 0 < m.b * (m.r * m.s + m.u * τ) - m.y * m.J * (m.u * (τ - 1)) := by
  have hs := P.s1
  have hr := P.r1
  have hq := P.q1
  have σ0 : 0 < m.r * m.s + m.u * τ := add_pos (mul_pos P.r0 P.s0) (mul_pos P.u0 (P.w0.trans P.wτ))
  have σ1 : m.r * m.s + m.u * τ ≤ m.r * m.J := by
    have h1 := P.Tτ
    have h2 := mul_pos (mul_pos P.r0 P.y0) (mul_pos P.u0 P.d1)
    have h3 := mul_pos P.r0 P.l0
    have e : m.r * m.h = m.r * m.J - m.r * m.s - m.r * m.y * (m.u * (1 - m.d)) - m.r * m.l := by
      unfold Seven.h Seven.J Seven.p Seven.u Seven.y; ring
    rw [e] at h1; linarith
  have h1 : 0 < m.b - m.y * m.r * m.J := by
    have k1 := mul_pos (mul_pos P.y0 P.r0) (sub_pos.2 hq)
    have k2 := mul_pos (mul_pos P.y0 P.u0) (show 0 < 1 + m.r ^ 2 by positivity)
    have k3 := pow_pos P.r0 3
    have e : m.b - m.y * m.r * m.J = m.r ^ 3 + m.y * m.u * (1 + m.r ^ 2) + m.y * m.r * (1 - m.q) := by
      unfold Seven.b Seven.J Seven.u Seven.y; ring
    rw [e]; linarith
  have h2 := mul_nonneg (sub_nonneg.2 σ1) (mul_pos (mul_pos P.y0 P.J0) P.b0).le
  have h3 := mul_pos (mul_pos σ0 P.J0) h1
  have e : m.r * m.J * (m.b * (m.r * m.s + m.u * τ) - m.y * m.J * (m.u * (τ - 1))) =
      (m.r * m.J - (m.r * m.s + m.u * τ)) * (m.y * m.J * m.b) + (m.r * m.s + m.u * τ) * m.J * (m.b - m.y * m.r * m.J) := by
    have hb : m.b = m.r * m.s + m.u := by unfold Seven.b Seven.u Seven.y; ring
    rw [show m.u * (τ - 1) = m.r * m.s + m.u * τ - m.b by rw [hb]; ring]
    have hy : m.y = 1 - m.r := rfl
    linear_combination (m.r * m.s + m.u * τ) * m.J * m.b * hy
  exact pos_of_mul_pos_right (by rw [e]; linarith) (mul_pos P.r0 P.J0).le

/-- The row `WO`. -/
theorem WO (O : (m.num τ w).Rows X E) : 0 ≤ m.b * m.V + m.u * (τ - 1) * m.V' := by
  have h := O.WO
  rw [num_b, num_B, num_J] at h
  simp only [num] at h
  have σ0 : 0 < m.r * m.s + m.u * τ := add_pos (mul_pos P.r0 P.s0) (mul_pos P.u0 (P.w0.trans P.wτ))
  have h1 := mul_nonneg (mul_nonneg h P.Z1.le) (mul_pos (mul_pos (mul_pos P.r0 P.J0) P.B0) σ0).le
  have h2 := mul_nonneg (mul_pos (mul_pos P.r0 P.B0) P.WO_coeff).le P.Z0
  have e1 : (m.s - m.b / m.r + m.b / (m.r * m.J) * (m.q - m.s * m.r * m.q / m.B) + m.s * m.b / (m.J * m.B) * (1 - m.s * X + E) -
      (m.s + m.b * (1 - m.r) * m.s / (m.r * (m.r * m.s + m.u * τ)) - m.s * m.q * m.b / (m.r * m.J * m.B)) * (1 - X)) *
        (m.r * m.J * m.B * (m.r * m.s + m.u * τ)) =
      (m.s * m.r - m.b) * m.J * m.B * (m.r * m.s + m.u * τ) + m.b * (m.r * m.s + m.u * τ) * (m.q * m.B - m.s * m.r * m.q) +
      m.s * m.b * m.r * (m.r * m.s + m.u * τ) * (1 - m.s * X + E) -
      (m.s * m.r * m.J * m.B * (m.r * m.s + m.u * τ) + m.b * (1 - m.r) * m.s * m.J * m.B - m.s * m.q * m.b * (m.r * m.s + m.u * τ)) * (1 - X) := by
    have := P.r0.ne'
    have := P.J0.ne'
    have := P.B0.ne'
    have := σ0.ne'
    generalize m.J = J at *
    generalize m.B = B at *
    generalize m.b = b at *
    generalize m.r * m.s + m.u * τ = σ at *
    field_simp
  have hX := P.hX
  have hE := P.hE
  have e2 : ((m.s * m.r - m.b) * m.J * m.B * (m.r * m.s + m.u * τ) + m.b * (m.r * m.s + m.u * τ) * (m.q * m.B - m.s * m.r * m.q) +
      m.s * m.b * m.r * (m.r * m.s + m.u * τ) * (1 - m.s * X + E) -
      (m.s * m.r * m.J * m.B * (m.r * m.s + m.u * τ) + m.b * (1 - m.r) * m.s * m.J * m.B - m.s * m.q * m.b * (m.r * m.s + m.u * τ)) * (1 - X)) *
        (1 + Z) =
      m.s * (m.b * m.V + m.u * (τ - 1) * m.V' - m.r * m.B * (m.b * (m.r * m.s + m.u * τ) - m.y * m.J * (m.u * (τ - 1))) * Z) := by
    have x1 : (1 - m.s * X + E) * (1 + Z) = 1 := by
      have hb : m.b = 1 - m.s * m.y := rfl
      linear_combination hE - m.s * hX - Z * hb
    have x2 : (1 - X) * (1 + Z) = 1 - m.Y + m.r * Z := by unfold Seven.y at hX; linear_combination -hX
    have x3 : ∀ a b' c' : ℝ, (a + b' * (1 - m.s * X + E) - c' * (1 - X)) * (1 + Z) = a * (1 + Z) + b' - c' * (1 - m.Y + m.r * Z) := fun a b' c' => by
      linear_combination b' * x1 - c' * x2
    rw [x3]
    unfold Seven.V' Seven.V Seven.G Seven.J Seven.B Seven.b Seven.u Seven.y
    ring
  have h3 : 0 ≤ m.s * (m.b * m.V + m.u * (τ - 1) * m.V' - m.r * m.B * (m.b * (m.r * m.s + m.u * τ) - m.y * m.J * (m.u * (τ - 1))) * Z) := by
    rw [← e2, ← e1]; linarith
  linarith [nonneg_of_mul_nonneg_right h3 P.s0]

theorem V'0 (F : (m.num τ w).F1 X E ≤ 0) (O : (m.num τ w).Rows X E) : 0 ≤ m.V' := by
  by_contra hc
  have h1 := P.WO O
  have h2 := mul_nonneg (mul_nonneg P.u0.le (sub_nonneg.2 P.τ1)) (neg_pos.2 (not_le.1 hc)).le
  have h3 := mul_pos (mul_pos P.y0 (P.Y1 F)) (mul_pos P.B0 P.J0)
  have h4 : m.V < 0 := by have := not_le.1 hc; unfold Seven.V' at this; linarith
  have := mul_pos P.b0 (neg_pos.2 h4)
  linarith

theorem row_WO (F : (m.num τ w).F1 X E ≤ 0) (O : (m.num τ w).Rows X E) : 0 ≤ m.b * m.V + m.T * m.V' := by
  have := mul_le_mul_of_nonneg_right P.T0 (P.V'0 F O)
  linarith [P.WO O]

theorem row_WOHA (F : (m.num τ w).F1 X E ≤ 0) (O : (m.num τ w).Rows X E) (hQ : 0 ≤ m.Q) :
    0 ≤ m.b * m.V * ((1 - m.d) * m.Q * m.c) + m.f * m.u * m.V' := by
  have h1 := mul_le_mul_of_nonneg_right (P.f_ge F O hQ) (mul_nonneg P.u0.le (P.V'0 F O))
  have h2 := mul_nonneg (mul_nonneg (mul_nonneg P.d1.le hQ) P.c0.le) (P.WO O)
  linarith

/-- The row `KJ`. -/
theorem row_KJ (O : (m.num τ w).Rows X E) : 0 ≤ m.u * (1 - m.d) * m.B * (m.r * m.l + m.y * m.R) -
    (m.G - m.q * m.Y) * (m.u * (1 - m.d) * m.y + m.l) * (m.p * m.B - m.s * m.l) := by
  have h := O.KJ
  have D0 := P.bD0
  have H0 := P.H0
  have hk : (m.num τ w).kap * ((m.u * (1 - m.d) * m.y + m.l) * (m.p * m.B - m.s * m.l)) = m.u * (1 - m.d) * m.B * (m.r * m.l + m.y * m.R) := by
    unfold Num.kap
    rw [num_bD, num_H, num_a, num_B]
    have e : (m.num τ w).r * (1 - (m.num τ w).D) + (m.num τ w).q * (1 - (m.num τ w).r) = m.r * m.l + m.y * m.R := by
      simp only [num]; unfold Seven.R Seven.y; ring
    rw [e]
    have := D0.ne'
    have := H0.ne'
    generalize m.p * m.B - m.s * m.l = H at *
    field_simp
  rw [num_J, num_G] at h
  generalize (m.num τ w).kap = κ' at h hk
  simp only [num] at h
  have h1 := mul_nonneg (mul_nonneg h P.Z1.le) (mul_pos D0 H0).le
  have hb : m.b = 1 - m.s * m.y := rfl
  have hJ : m.J * m.y + m.r * m.b = m.G := by unfold Seven.J Seven.y Seven.b Seven.G Seven.y; ring
  have hJ' : m.J * m.Y - m.r * (m.s * m.Y) = m.q * m.Y := by unfold Seven.J; ring
  have e : (κ' * (1 - m.s * X + E) - (m.G - m.J * X + m.r * E)) * (1 + Z) = κ' - (m.G - m.q * m.Y) := by
    linear_combination (-κ' * m.s + m.J) * P.hX + (κ' - m.r) * P.hE - κ' * Z * hb + Z * hJ + hJ'
  rw [e] at h1
  linarith

/-- The row `EL1`. -/
theorem EL (O : (m.num τ w).Rows X E) : 0 ≤ m.A₀ + m.A₁ * m.Y + Z * (m.A₀ + m.A₁ * m.y + m.r * m.b) := by
  have h := O.EL1
  rw [num_J, num_G, num_b, num_k, num_a, num_P] at h
  simp only [num] at h
  have h1 := mul_nonneg h P.Z1.le
  refine h1.trans_eq ?_
  have hb : m.b = 1 - m.s * m.y := rfl
  unfold Seven.A₀ Seven.A₁
  linear_combination (m.s * m.J * (m.R - m.l) - m.u * (1 - m.d) * m.G) * P.hX - m.r * m.b * P.hE + m.r * m.b * Z * hb

/-- The row `WA`. -/
theorem WA (O : (m.num τ w).Rows X E) : 0 ≤ m.L * m.Y - m.b * m.e * m.G + Z * m.N := by
  have h := O.WA
  rw [num_J, num_G, num_b, num_B] at h
  simp only [num] at h
  have h1 := mul_nonneg h P.Z1.le
  refine h1.trans_eq ?_
  have hX := P.hX
  have hE := P.hE
  have e : (m.J * (m.s * m.B * (1 - m.r) + m.b * m.e) * X + m.b ^ 2 * m.r * E - m.b * m.e * m.G) * (1 + Z) =
      m.J * (m.s * m.B * (1 - m.r) + m.b * m.e) * (m.Y + m.y * Z) + m.b ^ 2 * m.r * (m.s * m.Y - m.b * Z) - m.b * m.e * m.G * (1 + Z) := by
    linear_combination m.J * (m.s * m.B * (1 - m.r) + m.b * m.e) * hX + m.b ^ 2 * m.r * hE
  rw [e]
  unfold Seven.N Seven.L Seven.G Seven.J Seven.B Seven.b Seven.y
  ring

omit P in
theorem M_eq : m.M = m.L - m.G * (m.b + m.u * m.e) := by unfold Seven.M Seven.L Seven.u; ring

theorem row_WA' (F : (m.num τ w).F1 X E ≤ 0) (O : (m.num τ w).Rows X E) (hN : m.N ≤ 0) : 0 ≤ m.M := by
  have h1 := P.WA O
  have h2 := mul_nonneg P.Z0 (neg_nonneg.2 hN)
  have h3 := mul_nonneg (show 0 ≤ m.L * m.Y - m.b * m.e * m.G by linarith) (add_pos P.b0 (mul_pos P.u0 P.e0)).le
  have h4 := mul_le_mul_of_nonneg_left (P.Y_lt F).le P.L0.le
  rw [M_eq]
  refine nonneg_of_mul_nonneg_right (a := m.b * m.e) ?_ (mul_pos P.b0 P.e0)
  linarith

theorem row_WA (F : (m.num τ w).F1 X E ≤ 0) (O : (m.num τ w).Rows X E) : 0 ≤ m.b * m.M + m.s * max m.N 0 := by
  rcases le_or_gt m.N 0 with hN | hN
  · rw [max_eq_right hN]
    linarith [mul_nonneg P.b0.le (P.row_WA' F O hN)]
  · rw [max_eq_left hN.le, M_eq]
    have h1 := mul_nonneg P.b0.le (P.WA O)
    have h2 := mul_le_mul_of_nonneg_right P.ZY hN.le
    have v0 := add_pos P.b0 (mul_pos P.u0 P.e0)
    have h3 : 0 ≤ (m.Y * (m.b * m.L + m.s * m.N) - m.b * (m.b * m.e * m.G)) * (m.b + m.u * m.e) := mul_nonneg (by linarith) v0.le
    have h4 := mul_le_mul_of_nonneg_right (P.Y_lt F).le (add_pos (mul_pos P.b0 P.L0) (mul_pos P.s0 hN)).le
    refine nonneg_of_mul_nonneg_right (a := m.b * m.e) ?_ (mul_pos P.b0 P.e0)
    linarith

theorem rows (F : (m.num τ w).F1 X E ≤ 0) (O : (m.num τ w).Rows X E) (ek : m.e ≤ m.q - m.d * m.u) : m.Rows where
  ten := P.g0 F O
  HA := P.f0 F O
  WO := P.row_WO F O
  WOHA := P.row_WOHA F O
  KJ := P.row_KJ O
  EL := P.with_ten F O (P.EL O)
  T := P.T_nonneg
  ek := by
    refine nonneg_of_mul_nonneg_right (a := m.u) ?_ P.u0
    unfold Seven.e at ek; linarith
  es := (sub_pos.2 P.es).le
  WA := P.row_WA F O
  WA' := P.row_WA' F O
  W := (P.W0 F).le
  WA'' := P.with_ten F O (P.WA O)
  h := P.h_ge

theorem box (F : (m.num τ w).F1 X E ≤ 0) (O : (m.num τ w).Rows X E) (ek : m.e ≤ m.q - m.d * m.u) : m.Box := by
  have hη : m.u * m.η = m.q - m.Y := by unfold Seven.Y; ring
  have hκ : m.u * m.κ = m.q - m.e := by unfold Seven.e; ring
  have h1 := P.Y_le_e F
  have h2 := mul_pos P.d0 P.u0
  have κ0 : 0 ≤ m.κ := nonneg_of_mul_nonneg_right (show 0 ≤ m.u * m.κ by rw [hκ]; linarith) P.u0
  have κη : m.κ ≤ m.η := le_of_mul_le_mul_left (show m.u * m.κ ≤ m.u * m.η by rw [hκ, hη]; linarith) P.u0
  have η2 : m.η ≤ 2 := by
    by_contra hc
    have hc := not_le.1 hc
    rcases le_or_gt m.s (1 / 2) with hs | hs
    · have k1 := mul_lt_mul_of_pos_left hc P.u0
      have k2 : m.u = 1 - m.s := rfl
      linarith [P.q1, P.Y0]
    · have k1 := P.g0 F O
      have k2 := mul_lt_mul_of_pos_left hc (mul_pos P.p0 P.s0)
      have k3 := mul_lt_mul_of_pos_left hs P.p0
      have k4 := mul_pos (mul_pos P.q0 P.d0) P.s0
      unfold Seven.g at k1; linarith
  have l1 := P.h_pos
  have l2 := mul_pos P.p0 P.y0
  unfold Seven.h at l1
  exact ⟨⟨P.s0.le, P.s1.le⟩, ⟨P.d0.le, by linarith [P.d1]⟩, ⟨P.q0.le, P.q1.le⟩, ⟨P.r0.le, P.r1.le⟩, ⟨κ0.trans κη, η2⟩, ⟨κ0, κη.trans η2⟩,
    ⟨P.l0.le, by linarith [P.q1]⟩⟩

end Point
end Seven

/-! ### From the eight numbers to the letters -/

theorem rj_lt {n : Num} (R : n.Region) : n.r * n.j < n.e := by
  have h1 := mul_pos (mul_pos R.j0 R.r0) R.s0
  have h2 := mul_pos R.j0 (sub_pos.2 R.r1)
  have h3 := mul_pos (R.j0.trans R.jt) R.e0
  linarith [R.je]

theorem z_lt_one {n : Num} (R : n.Region) {X E : ℝ} (E0 : 0 ≤ E) (F : n.F1 X E ≤ 0) : n.s * X - E < 1 := by
  by_contra hc
  have hz := not_lt.1 hc
  have s0 := R.s0
  have u0 : 0 < 1 - n.s := by linarith [R.sp, R.p1]
  have rs := mul_pos R.r0 s0
  have b0 : 0 < n.b := by unfold Num.b; linarith
  have r0 := R.r0.ne'
  have e1 : n.r * n.F1 X E = (n.b + n.r * n.j - n.r * n.B) * E + n.B * n.b * X - n.b * (n.e - n.r * n.j) := by
    unfold Num.F1; field_simp
  have D0 : 0 < n.b + (1 - n.s) * n.e + n.s * n.r * n.j :=
    add_pos (add_pos b0 (mul_pos u0 R.e0)) (mul_pos (mul_pos s0 R.r0) R.j0)
  have e2 : n.s * (n.r * n.F1 X E) = (n.b + (1 - n.s) * n.e + n.s * n.r * n.j) * ((n.s * X - E) * n.b + E) +
      n.s * n.b * (n.e - n.r * n.j) * (n.s * X - E - 1) := by
    rw [e1]; unfold Num.B Num.b; ring
  have h1 := mul_pos D0 (add_pos_of_pos_of_nonneg (mul_pos (zero_lt_one.trans_le hz) b0) E0)
  have h2 := mul_nonneg (mul_pos (mul_pos s0 b0) (sub_pos.2 (rj_lt R))).le (sub_nonneg.2 hz)
  have h3 := mul_nonneg s0.le (mul_nonneg R.r0.le (neg_nonneg.2 F))
  linarith

/-- The letters of the eight numbers at the point `Y`. -/
noncomputable def toSeven (n : Num) (Y : ℝ) : Seven :=
  ⟨n.s, (1 - n.p) / (1 - n.s), n.q, n.r, (n.q - Y) / (1 - n.s), (n.q - n.e) / (1 - n.s), 1 - n.D - n.p * (1 - n.r)⟩

theorem exists_point {n : Num} (R : n.Region) {X E : ℝ} (E0 : 0 ≤ E) (c1 : 0 ≤ n.s * X - E) (F : n.F1 X E ≤ 0) :
    ∃ m τ w Z, n = Seven.num m τ w ∧ Seven.Point m τ w X E Z := by
  have z1 := z_lt_one R E0 F
  obtain ⟨z, hz⟩ : ∃ z, z = n.s * X - E := ⟨_, rfl⟩
  rw [← hz] at z1 c1
  have v0 : 0 < 1 - z := by linarith
  have v1 := v0.ne'
  have s0 := R.s0
  have u0 : 0 < 1 - n.s := by linarith [R.sp, R.p1]
  have u1 := u0.ne'
  have rs := mul_pos R.r0 s0
  have bp : 0 < 1 - n.s * (1 - n.r) := by linarith
  have q0 : 0 < n.q := by have := R.ek; unfold Num.k at this; linarith [R.e0, R.p1]
  have t0 := R.j0.trans R.jt
  have sY : 0 ≤ X - (1 - n.r) * z := by
    refine nonneg_of_mul_nonneg_right (a := n.s) ?_ s0
    have := mul_nonneg c1 bp.le
    linarith
  have hY : (toSeven n ((X - (1 - n.r) * z) / (1 - z))).Y = (X - (1 - n.r) * z) / (1 - z) := by
    unfold Seven.Y Seven.u toSeven; field_simp; ring
  have hp : (toSeven n ((X - (1 - n.r) * z) / (1 - z))).p = n.p := by unfold Seven.p Seven.u toSeven; field_simp; ring
  have he : (toSeven n ((X - (1 - n.r) * z) / (1 - z))).e = n.e := by unfold Seven.e Seven.u toSeven; field_simp; ring
  have hh : n.t ≤ n.r * (n.q - n.p * (1 - n.r) - (1 - n.D - n.p * (1 - n.r))) := by
    have h1 := R.lev
    have h2 : n.t / n.r ≤ n.q - n.p * (1 - n.r) - (1 - n.D - n.p * (1 - n.r)) := by linarith
    rw [div_le_iff₀ R.r0] at h2; linarith
  refine ⟨toSeven n ((X - (1 - n.r) * z) / (1 - z)), n.t / (1 - n.s), n.j / (1 - n.s), z / (1 - z), ?_, ?_⟩
  · unfold Seven.num
    rw [hp, he]
    obtain ⟨p, q, r, s, e, j, D, t⟩ := n
    simp only [toSeven, Seven.u, Seven.y, Num.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_⟩
    · exact (mul_div_cancel₀ _ u1).symm
    · ring
    · exact (mul_div_cancel₀ _ u1).symm
  · refine ⟨s0, u0, R.r0, sub_pos.2 R.r1, q0, R.q1, he ▸ R.e0, he ▸ R.es, div_pos (sub_pos.2 R.p1) u0, ?_, ?_, ?_, div_pos R.j0 u0,
      div_lt_div_of_pos_right R.jt u0, (one_le_div u0).2 R.st, ?_, ?_, div_nonneg c1 v0.le, ?_, ?_, ?_⟩
    · exact sub_pos.2 ((div_lt_one u0).2 (by linarith [R.sp]))
    · rw [hp]; exact s0.trans R.sp
    · have := R.Dp
      change 0 < 1 - n.D - n.p * (1 - n.r)
      linarith
    · have : (toSeven n ((X - (1 - n.r) * z) / (1 - z))).u * (n.t / (1 - n.s)) = n.t := mul_div_cancel₀ _ u1
      rw [this]; unfold Seven.h; rw [hp]; exact hh
    · rw [hY]; exact div_nonneg sY v0.le
    · rw [hY]
      change (1 - n.s * (1 - n.r)) * (z / (1 - z)) ≤ n.s * _
      rw [← mul_div_assoc, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ v0.le
      linarith
    · rw [hY]
      change X * (1 + z / (1 - z)) = _ + (1 - n.r) * (z / (1 - z))
      field_simp; ring
    · rw [hY]
      change E * (1 + z / (1 - z)) = n.s * _ - (1 - n.s * (1 - n.r)) * (z / (1 - z))
      have : E = n.s * X - z := by linarith
      rw [this]
      field_simp; ring

/-- **`F₁ > 0`** in the whole region, if `SevenLetters` is true. -/
theorem F1_pos (h7 : SevenLetters) {n : Num} (R : n.Region) {X E : ℝ} (E0 : 0 ≤ E) (O : n.Rows X E) : 0 < n.F1 X E := by
  by_contra hc
  have F := not_lt.1 hc
  have hk := R.ek
  obtain ⟨m, τ, w, Z, rfl, P⟩ := exists_point R E0 O.c1 F
  rw [Seven.num_k] at hk
  exact h7 m (P.box F O hk) (P.rows F O hk)

/-! ### The second inequality -/

/-- **The statement about five letters**: these seven inequalities have no solution in the closed box. Here `c = E / e`. -/
def FiveLetters : Prop := ∀ s r q e c : ℝ, 0 ≤ s ∧ s ≤ 1 → 0 ≤ r ∧ r ≤ 1 → 0 ≤ q ∧ q ≤ 1 → 0 ≤ e ∧ e ≤ 1 → 0 ≤ c ∧ c ≤ 1 →
  0 ≤ e * c - s * q + (1 - s) →
  0 ≤ s * (1 - c) - (1 - s * (1 - r) + e) * c →
  0 ≤ (r * s + q) * (s * (1 - s * (1 - r) + e) * (1 - r) + (1 - s * (1 - r)) * e) * (1 - c) +
    (1 - s * (1 - r) + e) * (1 - s * (1 - r)) * ((1 - s * (1 - r)) * r * c - (r + q * (1 - r))) →
  0 ≤ r * (q - s * (1 - r)) - (1 - s) → 0 ≤ s - e → 0 ≤ q - e → 0 ≤ q - s * (1 - r) - (1 - s) → False

/-- **`F₂ > 0`** in the whole region, if `FiveLetters` is true. -/
theorem F2_pos (h5 : FiveLetters) {n : Num} (R : n.Region) {X E : ℝ} (E0 : 0 ≤ E) (O : n.Rows X E) : 0 < n.F2 X E := by
  by_contra hc
  have F := not_lt.1 hc
  have s0 := R.s0
  have e0 := R.e0
  have u0 : 0 < 1 - n.s := by linarith [R.sp, R.p1]
  have rs := mul_pos R.r0 s0
  have y0 := sub_pos.2 R.r1
  have b0 : 0 < n.b := by unfold Num.b; linarith
  have B0 : 0 < n.B := add_pos b0 e0
  have a0 : 0 < n.a := sub_pos.2 R.sp
  have p0 := s0.trans R.sp
  have ek := R.ek
  have q0 : 0 < n.q := by unfold Num.k at ek; linarith [R.p1]
  have J0 : 0 < n.J := add_pos rs q0
  have c1 := O.c1
  have X0 : 0 ≤ X := nonneg_of_mul_nonneg_right (show 0 ≤ n.s * X by linarith) s0
  have BX := mul_nonneg B0.le X0
  have t0 := R.j0.trans R.jt
  have hh : n.t ≤ n.r * (n.q - 1 + n.D) := by
    have h1 : n.t / n.r ≤ n.q - 1 + n.D := by linarith [R.lev]
    rw [div_le_iff₀ R.r0] at h1; linarith
  have D0 : 0 < n.D := by
    have := pos_of_mul_pos_right (t0.trans_le hh) R.r0.le
    linarith [R.q1]
  have H0 : 0 < n.H := add_pos (add_pos a0 (mul_pos s0 D0)) (mul_pos p0 e0)
  unfold Num.F2 at F
  have rho : n.rho = n.a / n.s ∨ n.e < n.k - n.rho := by
    unfold Num.rho
    rcases le_or_gt (n.a * n.P / n.H) (n.a / n.s) with h | h
    · exact Or.inl (max_eq_left h)
    · right
      rw [max_eq_right h.le]
      rw [div_lt_div_iff₀ s0 H0] at h
      have h1 : n.a + n.p * n.e < n.s * n.k := by
        have : n.a * (n.a + n.p * n.e) < n.a * (n.s * n.k) := by unfold Num.H Num.P at h; linarith
        exact lt_of_mul_lt_mul_left this a0.le
      have ha : n.a = n.p - n.s := rfl
      have h2 : 0 < n.s * (n.k - n.e) - n.a := by
        have := mul_pos a0 e0
        rw [ha] at this; linarith
      have h3 : 0 < n.k - n.e := pos_of_mul_pos_right (show 0 < n.s * (n.k - n.e) by linarith) s0.le
      have h4 : 0 < n.p * (n.k - n.e) - n.a := by
        have := mul_pos a0 h3
        rw [ha] at this ⊢; rw [ha] at h2; linarith
      have h5 : n.a * n.P / n.H < n.k - n.e := by
        rw [div_lt_iff₀ H0]
        have := mul_pos D0 h2
        have := mul_pos e0 h4
        unfold Num.H Num.P; linarith
      linarith
  have T := O.ten
  have hE1 : n.s * n.q - (1 - n.s) ≤ E := by
    rcases rho with h | h
    · rw [h] at T
      have e1 : ((n.a - n.a / n.s * n.s) * X + (1 + n.a / n.s) * E - (n.k - n.a / n.s)) * n.s = n.p * E - (n.s * n.q - n.p * (1 - n.s)) := by
        have := s0.ne'
        unfold Num.a Num.k; field_simp; ring
      have h1 := mul_nonneg T s0.le
      rw [e1] at h1
      have h2 := mul_nonneg (sub_nonneg.2 R.p1.le) E0
      have h3 := mul_nonneg (sub_nonneg.2 R.p1.le) u0.le
      linarith
    · exfalso
      have hr : 0 ≤ n.rho := (div_pos a0 s0).le.trans (le_max_left _ _)
      have h1 := mul_nonneg hr c1
      have h2 : 0 ≤ (n.s + n.B - n.p) * X := by
        refine mul_nonneg ?_ X0
        unfold Num.B Num.b; linarith [R.p1]
      have e1 : (n.a - n.rho * n.s) * X + (1 + n.rho) * E - (n.k - n.rho) = n.p * X - (n.s * X - E) - n.rho * (n.s * X - E) - (n.k - n.rho) := by
        unfold Num.a; ring
      rw [e1] at T
      linarith
  obtain ⟨c, hcE⟩ : ∃ c, c = E / n.e := ⟨_, rfl⟩
  have hE : E = n.e * c := by rw [hcE, mul_div_cancel₀ _ e0.ne']
  subst hE
  have c0 : 0 ≤ c := nonneg_of_mul_nonneg_right E0 e0
  have c1' : c ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ e0
    linarith
  have hb : 1 - n.s * (1 - n.r) = n.b := by unfold Num.b; ring
  have hB : n.b + n.e = n.B := rfl
  have hJ : n.r * n.s + n.q = n.J := rfl
  have hG : n.r + n.q * (1 - n.r) = n.G := by unfold Num.G; ring
  have hq : n.t ≤ n.r * (n.q - n.s * (1 - n.r)) := by
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ R.r0.le)
    have := mul_pos a0 y0
    have := R.Dp
    unfold Num.a at *
    linarith
  have f3 : 0 ≤ n.r * (n.q - n.s * (1 - n.r)) - (1 - n.s) := by linarith [R.st]
  have es := R.es
  refine h5 n.s n.r n.q n.e c ⟨s0.le, by linarith⟩ ⟨R.r0.le, R.r1.le⟩ ⟨q0.le, R.q1.le⟩ ⟨e0.le, by linarith⟩ ⟨c0, c1'⟩ (by linarith) ?_ ?_ f3
    (by linarith) (by unfold Num.k at ek; linarith [R.p1]) ?_
  · rw [hb, hB]
    refine nonneg_of_mul_nonneg_right (a := n.e) ?_ e0
    have h1 := mul_le_mul_of_nonneg_left F s0.le
    have h2 := mul_nonneg B0.le c1
    linarith
  · rw [hb, hB, hJ, hG]
    refine nonneg_of_mul_nonneg_right (a := n.e) ?_ e0
    have h1 := mul_nonneg O.WA B0.le
    have h2 := mul_le_mul_of_nonneg_left F (mul_pos J0 (add_pos (mul_pos (mul_pos s0 B0) y0) (mul_pos b0 e0))).le
    linarith
  · have h1 : 0 < n.q - n.s * (1 - n.r) := pos_of_mul_pos_right (show 0 < n.r * (n.q - n.s * (1 - n.r)) by linarith) R.r0.le
    have := mul_pos y0 h1
    linarith

/-- **The reduction.** -/
theorem shapeInequality_of_letters (h7 : SevenLetters) (h5 : FiveLetters) : ShapeInequality :=
  fun _ R _ _ _ E0 O => ⟨F1_pos h7 R E0 O, F2_pos h5 R E0 O⟩

end MinimalityExtra.TricappedShapeInequality
