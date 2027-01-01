module

public import MinimalityExtra.NearSide.ThreeAngles
public import MinimalityExtra.NearSide.TwoAnglesBoxes

/-!
# One wrong sign on the near side: the angles to `x k` and to the tip

`angleK` and `angleT` prove the inequalities `AngleK` and `AngleT` between real numbers. Let `A`, `B`, `-C` be the heights of `x j`, `x k`, `x i`.

* The row `N0` is an upper bound for `B`. The rows `ijk` and `base₁` are lower bounds, and we give the second one the weight `κ`. The sum is a bound for `I · I`,
  `bound`. With it, the inequalities are linear in `D`, `a`, `b`, `d`: these are the forms `formK` and `formT`.
* `corners`: for given `D`, the numbers `a`, `b`, `d` are in a set with eight corners, because of the rows `cut₁`, `cut₂`, `base₂`. So it is enough to have the
  inequalities there.
* `valueK`, `valueT`: at a corner, the numerators are the polynomials in `OneWrongSignAngleTerms`. They are not negative by `OneWrongSignAngleBoxes`.

The row `base₁` is strict, since `y > 0`, and this makes the results strict.
-/

@[expose] public section

namespace MinimalityExtra.OneWrongSignAngles

open BoxCertificate OneWrongSignLetters OneWrongSignNearSide

/-! ## The corners -/

/-- An affine function that is nonnegative at both ends of an interval. -/
theorem ends {c s x m : ℝ} (h0 : 0 ≤ c) (h1 : 0 ≤ c + s * m) (x0 : 0 ≤ x) (xm : x ≤ m) : 0 ≤ c + s * x := by
  rcases le_total 0 s with h | h
  · exact add_nonneg h0 (mul_nonneg h x0)
  · linarith only [h1, mul_le_mul_of_nonpos_left xm h]

/-- A linear form is nonnegative on the set, if it is nonnegative at the eight corners. -/
theorem corners {c₀ c₁ c₂ c₃ D a b d P Q t τ : ℝ} (D0 : 0 < D) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (d0 : 0 ≤ d) (t0 : 0 < 1 + t) (cut₁ : d ≤ P * D)
    (base : (1 + t) * a ≤ Q * (t * D - d)) (cut₂ : τ * a + b ≤ Q * (τ * D - d))
    (h : ∀ e, e = 0 ∨ e = P → ∀ a, a = 0 ∨ a = Q * (t - e) / (1 + t) → ∀ b, b = 0 ∨ b = Q * (τ - e) - τ * a → 0 ≤ c₀ + c₁ * a + c₂ * b + c₃ * e) :
    0 ≤ c₀ * D + c₁ * a + c₂ * b + c₃ * d := by
  -- for every `d` and `a`, at both ends for `b`
  have key : ∀ b' : ℝ → ℝ → ℝ, (b' = (fun _ _ => 0) ∨ b' = fun e a => Q * (τ * D - e) - τ * a) → 0 ≤ c₀ * D + c₁ * a + c₃ * d + c₂ * b' d a := by
    intro b' hb
    have inner : ∀ e, e = 0 ∨ e = P → ∀ r, r = 0 ∨ r = 1 →
        0 ≤ c₀ * D + c₁ * (r * (Q * (t * D - e * D) / (1 + t))) + c₃ * (e * D) + c₂ * b' (e * D) (r * (Q * (t * D - e * D) / (1 + t))) := by
      intro e he r hr
      have ha : r * (Q * (t - e) / (1 + t)) = 0 ∨ r * (Q * (t - e) / (1 + t)) = Q * (t - e) / (1 + t) :=
        hr.imp (fun h => by rw [h, zero_mul]) fun h => by rw [h, one_mul]
      have E : r * (Q * (t * D - e * D) / (1 + t)) = r * (Q * (t - e) / (1 + t)) * D := by ring
      rw [E]
      rcases hb with rfl | rfl
      · have := mul_nonneg (h e he _ ha 0 (.inl rfl)) D0.le
        linear_combination this
      · have := mul_nonneg (h e he _ ha _ (.inr rfl)) D0.le
        linear_combination this
    have mid : ∀ r, r = 0 ∨ r = 1 → 0 ≤ c₀ * D + c₁ * (r * (Q * (t * D - d) / (1 + t))) + c₃ * d + c₂ * b' d (r * (Q * (t * D - d) / (1 + t))) := by
      intro r hr
      have i0 := inner 0 (.inl rfl) r hr
      have i1 := inner P (.inr rfl) r hr
      rcases hb with rfl | rfl
      · have := ends (c := c₀ * D + c₁ * (r * (Q * (t * D) / (1 + t)))) (s := c₃ - c₁ * r * Q / (1 + t)) (by linear_combination i0) (by linear_combination i1) d0 cut₁
        linear_combination this
      · have := ends (c := c₀ * D + c₁ * (r * (Q * (t * D) / (1 + t))) + c₂ * (Q * (τ * D) - τ * (r * (Q * (t * D) / (1 + t)))))
          (s := c₃ - c₁ * r * Q / (1 + t) - c₂ * Q + c₂ * τ * r * Q / (1 + t)) (by linear_combination i0) (by linear_combination i1) d0 cut₁
        linear_combination this
    have m0 := mid 0 (.inl rfl)
    have m1 := mid 1 (.inr rfl)
    have am : a ≤ Q * (t * D - d) / (1 + t) := (le_div_iff₀' t0).2 base
    rcases hb with rfl | rfl
    · have := ends (c := c₀ * D + c₃ * d) (s := c₁) (by linear_combination m0) (by linear_combination m1) a0 am
      linear_combination this
    · have := ends (c := c₀ * D + c₃ * d + c₂ * (Q * (τ * D - d))) (s := c₁ - c₂ * τ) (by linear_combination m0) (by linear_combination m1) a0 am
      linear_combination this
  have k0 := key _ (.inl rfl)
  have k1 := key _ (.inr rfl)
  have := ends (c := c₀ * D + c₁ * a + c₃ * d) (s := c₂) (m := Q * (τ * D - d) - τ * a) (by linear_combination k0) (by linear_combination k1) b0
    (by linarith only [cut₂])
  linear_combination this

/-! ## The linear forms -/

/-- The bound for `I · I`, times `r - (1 + κ) u g`. -/
def rowSum (p u g t μ r κ D a b d : ℝ) : ℝ :=
  (1 + κ) * ((1 - p) * (t * D + g * a - d) + u * (t * a + b)) + μ * a + (1 - r - g) * b - (μ - t) * d -
    κ * (p * D - u * a + (u + g) * b - (1 - p + t) * d)

/-- The form for the angle to `x k`. -/
def formK (p u g t o Q μ r κ D a b d : ℝ) : ℝ :=
  (r - (1 + κ) * u * g) * (((1 + g * o - o) * p + Q) * (t * D + g * a - d) - (1 + (1 + g * o - o) * u) * (t * a + b)) -
    g * (1 + (1 + g * o - o) * u) * rowSum p u g t μ r κ D a b d

/-- The form for the angle to the tip. -/
def formT (p u g t o Q μ r κ D a b d : ℝ) : ℝ :=
  (r - (1 + κ) * u * g) * ((1 + g * o - o + Q) * (t * D + g * a - d) - (t * a + b) + o * (p * D - u * a + (u + g) * b - (1 - p + t) * d)) -
    g * rowSum p u g t μ r κ D a b d

/-- **The bound for `I · I`.** -/
theorem bound {p u g t μ r κ D E a b d : ℝ} (κ0 : 0 < κ) (N0 : E + g * b - t * d ≤ (1 - p) * (t * D + g * a - d) + u * (g + t * a + b))
    (ijk : r - μ * a - (1 - r) * b + μ * d ≤ E) (base : p * D - u * a + u * b - (1 - p) * d < E) :
    r - (1 + κ) * u * g < rowSum p u g t μ r κ D a b d := by
  rw [rowSum]
  have h := mul_lt_mul_of_pos_left base κ0
  have h' := mul_le_mul_of_nonneg_left N0 (by linarith only [κ0] : 0 ≤ 1 + κ)
  linear_combination h + h' + ijk

/-! ## The values at the corners -/

section Values

variable {p f q K L U G R T η η' θ a b W δ s : ℝ}

theorem valueK (f0 : f ≠ 0) (p0 : p ≠ 0) (q0 : q ≠ 0) (L0 : L ≠ 0) (R0 : R ≠ 0) (η0 : η ≠ 0) (W0 : W ≠ 0) (hK : K = f * L)
    (hs : s = T - δ * ((1 - f) * q * L)) (k : ℝ) :
    formK p (U / f) (G / q) (T / (q * K)) (K / R) (θ * p * K / R) (η' / η) (U * q / (f * p * η)) (f * f * k / q) 1 (θ * p * K * a / (R * W))
      (θ * p * b / (R * W)) (δ * ((1 - f) / f)) =
    (f * U * (q * q * q - (q + f * f * k) * G * p * η) * (((q * R - (q - G) * K) + q * θ * K) * (s * R * W + G * θ * p * K * K * a) -
        (f * q * R + (q * R - (q - G) * K) * U) * θ * L * (T * a + q * b)) -
      G * (f * q * R + (q * R - (q - G) * K) * U) *
        (((q + f * f * k) * (1 - p) * T - f * f * k * p * q * K) * f * η * R * W +
          K * θ * (p * a * (((q + f * f * k) * ((1 - p) * G * f * K + U * T) + f * f * k * U * K * q) * η + η' * K * f * q * q) +
            b * ((f + U) * p * η * q * q - U * q * q * q - G * (q + f * f * k) * f * p * η)) +
          δ * (1 - f) * (T * (q + f * f * k) * η - (1 - p) * q * q * K * η - η' * q * q * K) * R * W)) /
      (f ^ 2 * η * q ^ 4 * K * R ^ 2 * W) := by
  subst hs hK
  unfold formK rowSum
  field_simp
  ring

theorem valueT (f0 : f ≠ 0) (p0 : p ≠ 0) (q0 : q ≠ 0) (L0 : L ≠ 0) (R0 : R ≠ 0) (η0 : η ≠ 0) (W0 : W ≠ 0) (hK : K = f * L)
    (hs : s = T - δ * ((1 - f) * q * L)) (k : ℝ) :
    formT p (U / f) (G / q) (T / (q * K)) (K / R) (θ * p * K / R) (η' / η) (U * q / (f * p * η)) (f * f * k / q) 1 (θ * p * K * a / (R * W))
      (θ * p * b / (R * W)) (δ * ((1 - f) / f)) =
    (U * (q * q * q - (q + f * f * k) * G * p * η) * (((q * R - (q - G) * K) + q * θ * p * K) * (s * R * W + G * θ * p * K * K * a) -
        θ * p * (T * a + q * b) * q * K * R + q * L * (p * f * q * K * R * W - U * q * K * θ * p * K * a + (U * q + f * G) * K * θ * p * b -
          δ * (1 - f) * ((1 - p) * q * K + T) * R * W)) -
      p * q * G * R *
        (((q + f * f * k) * (1 - p) * T - f * f * k * p * q * K) * f * η * R * W +
          K * θ * (p * a * (((q + f * f * k) * ((1 - p) * G * f * K + U * T) + f * f * k * U * K * q) * η + η' * K * f * q * q) +
            b * ((f + U) * p * η * q * q - U * q * q * q - G * (q + f * f * k) * f * p * η)) +
          δ * (1 - f) * (T * (q + f * f * k) * η - (1 - p) * q * q * K * η - η' * q * q * K) * R * W)) /
      (f * p * η * q ^ 4 * K * R ^ 2 * W) := by
  subst hs hK
  unfold formT rowSum
  field_simp
  ring

end Values

/-! ## The polynomials in a chart -/

section Charts

variable {c : Chart} {z : ℕ → ℝ} {P Q t o g u r μ κ τ D a b d : ℝ}

/-- The letters are given by the numbers of a chart. -/
structure Letters (c : Chart) (z : ℕ → ℝ) (P Q t o g u r μ κ τ : ℝ) : Prop where
  p0 : 0 < p.val z
  f0 : 0 < f.val z
  q0 : 0 < q.val z
  η0 : 0 < c.η.val z
  K0 : 0 < c.K.val z
  R0 : 0 < c.R.val z
  V0 : 0 < c.V.val z
  L : c.K.val z = f.val z * c.L.val z
  P : P = (1 - f.val z) / f.val z
  Q : Q = θ.val z * p.val z * c.K.val z / c.R.val z
  t : t = c.t.val z / (q.val z * c.K.val z)
  o : o = c.K.val z / c.R.val z
  g : g = c.G.val z / q.val z
  u : u = U.val z / f.val z
  r : r = U.val z * q.val z / (f.val z * p.val z * c.η.val z)
  μ : μ = c.η'.val z / c.η.val z
  κ : κ = f.val z * f.val z * c.κ'.val z / q.val z
  τ : τ = (q.val z - c.K.val z) / c.K.val z

/-- The forms at a corner. -/
theorem corner_nonneg (S : Letters c z P Q t o g u r μ κ τ) {v : Corner} (W0 : 0 < v.W.val z)
    (hs : v.s.val z = c.t.val z - v.δ.val z * ((1 - f.val z) * q.val z * c.L.val z)) (hK : 0 ≤ (c.angleK v).val z) (hT : 0 ≤ (c.angleT v).val z)
    (ha : a = θ.val z * p.val z * c.K.val z * v.a.val z / (c.R.val z * v.W.val z)) (hb : b = θ.val z * p.val z * v.b.val z / (c.R.val z * v.W.val z))
    (hd : d = v.δ.val z * ((1 - f.val z) / f.val z)) :
    0 ≤ formK (p.val z) u g t o Q μ r κ 1 a b d ∧ 0 ≤ formT (p.val z) u g t o Q μ r κ 1 a b d := by
  have L0 : c.L.val z ≠ 0 := fun h => S.K0.ne' (by rw [S.L, h, mul_zero])
  have := S.p0
  have := S.f0
  have := S.q0
  have := S.η0
  have := S.K0
  have := S.R0
  rw [S.u, S.g, S.t, S.o, S.Q, S.μ, S.r, S.κ, ha, hb, hd]
  constructor
  · rw [valueK S.f0.ne' S.p0.ne' S.q0.ne' L0 S.R0.ne' S.η0.ne' W0.ne' S.L hs]
    refine div_nonneg (hK.trans_eq ?_) (by positivity)
    simp only [Chart.angleK, Chart.N, Chart.A, Chart.Y, Chart.e, Chart.w, Chart.κ, Chart.S, Chart.nD, Chart.na, Chart.nb, Chart.nd, one, Term.val_add,
      Term.val_sub, Term.val_mul, Term.val_num, Nat.cast_one]
  · rw [valueT S.f0.ne' S.p0.ne' S.q0.ne' L0 S.R0.ne' S.η0.ne' W0.ne' S.L hs]
    refine div_nonneg (hT.trans_eq ?_) (by positivity)
    simp only [Chart.angleT, Chart.X, Chart.N, Chart.A, Chart.Y, Chart.e, Chart.κ, Chart.S, Chart.nD, Chart.na, Chart.nb, Chart.nd, one, Term.val_add,
      Term.val_sub, Term.val_mul, Term.val_num, Nat.cast_one]

/-- The forms at all corners. -/
theorem all_corners (S : Letters c z P Q t o g u r μ κ τ) (hK : ∀ i, 0 ≤ (c.angleK (c.corner i)).val z) (hT : ∀ i, 0 ≤ (c.angleT (c.corner i)).val z)
    (e : ℝ) (he : e = 0 ∨ e = P) (a : ℝ) (ha : a = 0 ∨ a = Q * (t - e) / (1 + t)) (b : ℝ) (hb : b = 0 ∨ b = Q * (τ - e) - τ * a) :
    0 ≤ formK (p.val z) u g t o Q μ r κ 1 a b e ∧ 0 ≤ formT (p.val z) u g t o Q μ r κ 1 a b e := by
  have f0 := S.f0.ne'
  have q0 := S.q0.ne'
  have K0 := S.K0.ne'
  have R0 := S.R0.ne'
  have V0 := S.V0.ne'
  have W1 : 0 < one.val z := by rw [one, Term.val_num]; norm_num
  have n0 : (Term.num 0).val z = 0 := by rw [Term.val_num, Nat.cast_zero]
  have n1 : one.val z = 1 := by rw [one, Term.val_num, Nat.cast_one]
  have hL : c.L.val z = c.K.val z / f.val z := by rw [S.L, mul_div_cancel_left₀ _ f0]
  have hV : c.V.val z = q.val z * q.val z + c.G.val z * c.K.val z := rfl
  have ht : c.t.val z = q.val z * (q.val z - c.K.val z) + c.G.val z * c.K.val z := rfl
  have t1 : 1 + t = c.V.val z / (q.val z * c.K.val z) := by rw [S.t, ht, hV]; field_simp; ring
  rcases he with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact corner_nonneg S (v := c.corner 0) W1 (by simp only [Chart.corner, n0]; ring) (hK 0) (hT 0) (by simp only [Chart.corner, n0]; ring)
      (by simp only [Chart.corner, n0]; ring) (by simp only [Chart.corner, n0]; ring)
  · exact corner_nonneg S (v := c.corner 2) W1 (by simp only [Chart.corner, n0]; ring) (hK 2) (hT 2) (by simp only [Chart.corner, n0]; ring)
      (by simp only [Chart.corner, n1, Term.val_sub, S.Q, S.τ]; field_simp; ring) (by simp only [Chart.corner, n0]; ring)
  · exact corner_nonneg S (v := c.corner 1) S.V0 (by simp only [Chart.corner, n0]; ring) (hK 1) (hT 1)
      (by simp only [Chart.corner]; rw [t1, S.Q, S.t]; field_simp; ring) (by simp only [Chart.corner, n0]; ring) (by simp only [Chart.corner, n0]; ring)
  · exact corner_nonneg S (v := c.corner 3) S.V0 (by simp only [Chart.corner, n0]; ring) (hK 3) (hT 3)
      (by simp only [Chart.corner]; rw [t1, S.Q, S.t]; field_simp; ring)
      (by simp only [Chart.corner, Term.val_sub, Term.val_mul]; rw [t1, S.Q, S.t, S.τ]; field_simp; rw [ht, hV]; ring) (by simp only [Chart.corner, n0]; ring)
  · exact corner_nonneg S (v := c.corner 4) W1 (by simp only [Chart.corner, n1, Term.val_sub, Term.val_mul]; ring) (hK 4) (hT 4)
      (by simp only [Chart.corner, n0]; ring) (by simp only [Chart.corner, n0]; ring) (by simp only [Chart.corner, n1, S.P]; ring)
  · exact corner_nonneg S (v := c.corner 6) W1 (by simp only [Chart.corner, n1, Term.val_sub, Term.val_mul]; ring) (hK 6) (hT 6)
      (by simp only [Chart.corner, n0]; ring)
      (by simp only [Chart.corner, n1, Term.val_sub, Term.val_mul]; rw [S.P, S.Q, S.τ, hL]; field_simp; ring) (by simp only [Chart.corner, n1, S.P]; ring)
  · exact corner_nonneg S (v := c.corner 5) S.V0 (by simp only [Chart.corner, n1, Term.val_sub, Term.val_mul]; ring) (hK 5) (hT 5)
      (by simp only [Chart.corner, n1, Term.val_sub, Term.val_mul]; rw [t1, S.P, S.Q, S.t, hL]; field_simp) (by simp only [Chart.corner, n0]; ring)
      (by simp only [Chart.corner, n1, S.P]; ring)
  · exact corner_nonneg S (v := c.corner 7) S.V0 (by simp only [Chart.corner, n1, Term.val_sub, Term.val_mul]; ring) (hK 7) (hT 7)
      (by simp only [Chart.corner, n1, Term.val_sub, Term.val_mul]; rw [t1, S.P, S.Q, S.t, hL]; field_simp)
      (by simp only [Chart.corner, n1, Term.val_sub, Term.val_mul, Term.val_add]; rw [t1, S.P, S.Q, S.t, S.τ, hL]; field_simp; rw [ht, hV]; ring)
      (by simp only [Chart.corner, n1, S.P]; ring)

/-- **Both forms are nonnegative.** -/
theorem forms_nonneg (S : Letters c z P Q t o g u r μ κ τ) (hK : ∀ i, 0 ≤ (c.angleK (c.corner i)).val z) (hT : ∀ i, 0 ≤ (c.angleT (c.corner i)).val z)
    (D0 : 0 < D) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (d0 : 0 ≤ d) (t0 : 0 < t) (cut₁ : d ≤ P * D)
    (base : (1 + t) * a ≤ Q * (t * D - d)) (cut₂ : τ * a + b ≤ Q * (τ * D - d)) :
    0 ≤ formK (p.val z) u g t o Q μ r κ D a b d ∧ 0 ≤ formT (p.val z) u g t o Q μ r κ D a b d := by
  have A := all_corners S hK hT
  have t1 : 0 < 1 + t := by linarith only [t0]
  generalize p.val z = p at A ⊢
  constructor
  · have := corners (c₀ := formK p u g t o Q μ r κ 1 0 0 0) (c₁ := formK p u g t o Q μ r κ 0 1 0 0) (c₂ := formK p u g t o Q μ r κ 0 0 1 0)
      (c₃ := formK p u g t o Q μ r κ 0 0 0 1) D0 a0 b0 d0 t1 cut₁ base cut₂ fun e he a ha b hb =>
        (A e he a ha b hb).1.trans_eq (by unfold formK rowSum; ring)
    exact this.trans_eq (by unfold formK rowSum; ring)
  · have := corners (c₀ := formT p u g t o Q μ r κ 1 0 0 0) (c₁ := formT p u g t o Q μ r κ 0 1 0 0) (c₂ := formT p u g t o Q μ r κ 0 0 1 0)
      (c₃ := formT p u g t o Q μ r κ 0 0 0 1) D0 a0 b0 d0 t1 cut₁ base cut₂ fun e he a ha b hb =>
        (A e he a ha b hb).2.trans_eq (by unfold formT rowSum; ring)
    exact this.trans_eq (by unfold formT rowSum; ring)

end Charts

/-! ## The signs in both charts -/

/-- The point with the given coordinates. -/
def point (x₀ x₁ x₂ x₃ x₄ x₅ : ℝ) (i : ℕ) : ℝ := [x₀, x₁, x₂, x₃, x₄, x₅].getD i 0

section Signs

variable {x₀ x₁ x₂ x₃ x₄ x₅ : ℝ} (h₀ : 0 ≤ x₀ ∧ x₀ ≤ 1) (h₁ : 0 ≤ x₁ ∧ x₁ ≤ 1) (h₂ : 0 ≤ x₂ ∧ x₂ ≤ 1) (h₃ : 0 ≤ x₃ ∧ x₃ ≤ 1) (h₄ : 0 ≤ x₄ ∧ x₄ ≤ 1)
  (h₅ : 0 ≤ x₅ ∧ x₅ ≤ 1)

include h₀ h₁ h₂ h₃ h₄ h₅

theorem signs₁ (i : Fin 8) : 0 ≤ (chart₁.angleK (chart₁.corner i)).val (point x₀ x₁ x₂ x₃ x₄ x₅) ∧
    0 ≤ (chart₁.angleT (chart₁.corner i)).val (point x₀ x₁ x₂ x₃ x₄ x₅) := by
  fin_cases i
  · exact ⟨nonneg_of_test one_pos testK₁_0 h₀ h₁ h₂ h₃ h₄ h₅, nonneg_of_test one_pos testT₁_0 h₀ h₁ h₂ h₃ h₄ h₅⟩
  · exact ⟨nonneg_of_test one_pos testK₁_1 h₀ h₁ h₂ h₃ h₄ h₅, nonneg_of_test one_pos testT₁_1 h₀ h₁ h₂ h₃ h₄ h₅⟩
  · exact ⟨nonneg_of_test one_pos testK₁_2 h₀ h₁ h₂ h₃ h₄ h₅, nonneg_of_test one_pos testT₁_2 h₀ h₁ h₂ h₃ h₄ h₅⟩
  · exact ⟨nonneg_of_test one_pos testK₁_3 h₀ h₁ h₂ h₃ h₄ h₅, nonneg_of_test one_pos testT₁_3 h₀ h₁ h₂ h₃ h₄ h₅⟩
  · exact ⟨nonneg_of_test one_pos testK₁_4 h₀ h₁ h₂ h₃ h₄ h₅, nonneg_of_test one_pos testT₁_4 h₀ h₁ h₂ h₃ h₄ h₅⟩
  · exact ⟨nonneg_of_test one_pos testK₁_5 h₀ h₁ h₂ h₃ h₄ h₅, nonneg_of_test one_pos testT₁_5 h₀ h₁ h₂ h₃ h₄ h₅⟩
  · exact ⟨nonneg_of_test one_pos testK₁_6 h₀ h₁ h₂ h₃ h₄ h₅, nonneg_of_test one_pos testT₁_6 h₀ h₁ h₂ h₃ h₄ h₅⟩
  · exact ⟨nonneg_of_test one_pos testK₁_7 h₀ h₁ h₂ h₃ h₄ h₅, nonneg_of_test one_pos testT₁_7 h₀ h₁ h₂ h₃ h₄ h₅⟩

theorem signs₂ (i : Fin 8) : 0 ≤ (chart₂.angleK (chart₂.corner i)).val (point x₀ x₁ x₂ x₃ x₄ x₅) ∧
    0 ≤ (chart₂.angleT (chart₂.corner i)).val (point x₀ x₁ x₂ x₃ x₄ x₅) := by
  fin_cases i
  · exact ⟨nonneg_of_test one_pos testK₂_0 h₀ h₁ h₂ h₃ h₄ h₅, nonneg_of_test one_pos testT₂_0 h₀ h₁ h₂ h₃ h₄ h₅⟩
  · exact ⟨nonneg_of_test one_pos testK₂_1 h₀ h₁ h₂ h₃ h₄ h₅, nonneg_of_test one_pos testT₂_1 h₀ h₁ h₂ h₃ h₄ h₅⟩
  · exact ⟨nonneg_of_test one_pos testK₂_2 h₀ h₁ h₂ h₃ h₄ h₅, nonneg_of_test one_pos testT₂_2 h₀ h₁ h₂ h₃ h₄ h₅⟩
  · exact ⟨nonneg_of_test two_pos testK₂_3 h₀ h₁ h₂ h₃ h₄ h₅, nonneg_of_test one_pos testT₂_3 h₀ h₁ h₂ h₃ h₄ h₅⟩
  · exact ⟨nonneg_of_test one_pos testK₂_4 h₀ h₁ h₂ h₃ h₄ h₅, nonneg_of_test one_pos testT₂_4 h₀ h₁ h₂ h₃ h₄ h₅⟩
  · exact ⟨nonneg_of_test one_pos testK₂_5 h₀ h₁ h₂ h₃ h₄ h₅, nonneg_of_test one_pos testT₂_5 h₀ h₁ h₂ h₃ h₄ h₅⟩
  · exact ⟨nonneg_of_test two_pos testK₂_6 h₀ h₁ h₂ h₃ h₄ h₅, nonneg_of_test one_pos testT₂_6 h₀ h₁ h₂ h₃ h₄ h₅⟩
  · exact ⟨nonneg_of_test two_pos testK₂_7 h₀ h₁ h₂ h₃ h₄ h₅, nonneg_of_test one_pos testT₂_7 h₀ h₁ h₂ h₃ h₄ h₅⟩

end Signs

/-! ## The letters of a solid -/

theorem mul_le_one_of_le {a b : ℝ} (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) : a * b ≤ 1 := (mul_le_of_le_one_left b0 a1).trans b1

section Solid

variable {u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ D E a b d s : ℝ}

/-- What a chart needs. Here `F = 1 / (1 + u - v)`, and `η = (1 - α - β) / ((1 - v) F)`. -/
theorem letters_of {C : Chart} {z : ℕ → ℝ} {F η : ℝ} (S : Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ) (F0 : 0 < F) (hF : F * (1 + u - v) = 1)
    (η0 : 0 < η) (hη : η * ((1 - v) * F) = 1 - α - β) (zp : p.val z = 1 - v) (zf : f.val z = F) (zθ : θ.val z * ((1 - v) * o) = t * o + o - 1 - g * o)
    (zφ : φ.val z * β = g) (cη : C.η.val z = η * (2 - v)) (cη' : C.η'.val z = (1 - η) * (2 - v)) (cK : C.K.val z = γ * (2 - v))
    (cL : C.K.val z = F * C.L.val z) :
    Letters C z (u - v) (t * o + o - 1 - g * o) t o g u (α / (1 - α - β)) (β / (1 - α - β)) (F * F * C.κ'.val z / (2 - v)) (t - g) := by
  have p0 : 0 < 1 - v := sub_pos.2 S.v1
  have q0 : 0 < 2 - v := by linarith only [S.v1]
  have zq : q.val z = 2 - v := by
    have : q.val z = 1 + p.val z := by simp only [q, one, Term.val_add, Term.val_num, Nat.cast_one]
    rw [this, zp]; ring
  have hα : α = 1 - (1 - v) * F := by linear_combination F * S.hα - α * hF + hF
  have hβ : β = (1 - v) * F * (1 - η) := by linear_combination hη - hα
  have C0 : 0 < 1 - α - β := by linarith only [S.sum, S.γ0]
  have o0 := S.o0
  have γ0 := S.γ0
  have zU : U.val z = α := by simp only [U, one, Term.val_sub, Term.val_mul, Term.val_num, Nat.cast_one, zp, zf, hα]
  have zu : u = α / F := by rw [eq_div_iff F0.ne', hα]; linear_combination hF
  have zG : C.G.val z = g * (2 - v) := by
    simp only [Chart.G, Term.val_mul, zp, zf, cη', ← zφ, hβ]; ring
  have zR : C.R.val z * o = γ * (2 - v) := by
    simp only [Chart.R, Term.val_sub, Term.val_mul, zq, zp, cK]
    linear_combination (2 - v) * piercing_o S - γ * (2 - v) * zθ
  have R0 : 0 < C.R.val z := pos_of_mul_pos_left (zR ▸ mul_pos γ0 q0) o0.le
  have zt : C.t.val z = t * γ * (2 - v) ^ 2 := by
    simp only [Chart.t, Term.val_add, Term.val_sub, Term.val_mul, zq, zG, cK]
    linear_combination -(2 - v) ^ 2 * S.hγ
  have zo : o = C.K.val z / C.R.val z := by rw [eq_div_iff R0.ne', cK]; linear_combination zR
  have g0 := S.g0
  refine ⟨by rwa [zp], by rwa [zf], by rwa [zq], by rw [cη]; positivity, by rw [cK]; positivity, R0, ?_, by rw [zf]; exact cL, ?_, ?_, ?_, zo, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Chart.V, Term.val_add, Term.val_mul, zq, zG, cK]; positivity
  · rw [zf, eq_div_iff F0.ne']; linear_combination hF
  · rw [mul_div_assoc, ← zo, zp, ← zθ]; ring
  · rw [zt, zq, cK]; field_simp
  · rw [zG, zq]; field_simp
  · rw [zU, zf]; exact zu
  · rw [zU, zq, zf, zp, cη, ← hη]; field_simp
  · rw [cη, cη', ← hη]
    nth_rw 1 [hβ]
    field_simp
  · rw [zf, zq]
  · rw [cK, zq, eq_div_iff (by positivity)]; linear_combination (2 - v) * S.hγ

/-- The letters of the solid are in one of the charts, and both forms are nonnegative. -/
theorem exists_weight (S : Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ) (R : Rows u v y l c H g t o α β γ D E a b d s) (Hl : H ≤ l) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 2 ∧ 0 ≤ formK (1 - v) u g t o (t * o + o - 1 - g * o) (β / (1 - α - β)) (α / (1 - α - β)) κ D a b d ∧
      0 ≤ formT (1 - v) u g t o (t * o + o - 1 - g * o) (β / (1 - α - β)) (α / (1 - α - β)) κ D a b d := by
  have p0 : 0 < 1 - v := sub_pos.2 S.v1
  have p1 : 1 - v ≤ 1 := by linarith only [S.v0]
  have q0 : 0 < 2 - v := by linarith only [S.v1]
  have n0 : 0 < 1 + u - v := by linarith only [S.v1, S.u0]
  have o0 := S.o0
  have γ0 := S.γ0
  have β0 := S.β0
  have gβ := g_le_piercing S Hl
  obtain ⟨F, hF⟩ : ∃ F, F * (1 + u - v) = 1 := ⟨(1 + u - v)⁻¹, inv_mul_cancel₀ n0.ne'⟩
  have F0 : 0 < F := pos_of_mul_pos_left (by rw [hF]; exact one_pos) n0.le
  have F1 : F ≤ 1 := by
    have := mul_nonneg F0.le (sub_nonneg.2 S.vu)
    linarith only [this, hF]
  have hα : α = 1 - (1 - v) * F := by linear_combination F * S.hα - α * hF + hF
  have pF := mul_pos p0 F0
  obtain ⟨η, hη⟩ : ∃ η, η * ((1 - v) * F) = 1 - α - β := ⟨_, div_mul_cancel₀ _ pF.ne'⟩
  have C0 : 0 < 1 - α - β := by linarith only [S.sum, S.γ0]
  have η0 : 0 < η := pos_of_mul_pos_left (hη ▸ C0) pF.le
  have η1 : η < 1 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right h pF.le
    linarith only [this, hη, hα, β0]
  have po := mul_pos p0 o0
  obtain ⟨x₄, e₄⟩ : ∃ x, x * ((1 - v) * o) = t * o + o - 1 - g * o := ⟨_, div_mul_cancel₀ _ po.ne'⟩
  have i₄ : 0 ≤ x₄ ∧ x₄ ≤ 1 :=
    ⟨nonneg_of_mul_nonneg_left (e₄ ▸ S.Q0) po, le_of_mul_le_mul_right (by rw [e₄, one_mul]; exact (cut_lt S).le) po⟩
  obtain ⟨x₅, e₅⟩ : ∃ x, x * β = g := ⟨_, div_mul_cancel₀ _ β0.ne'⟩
  have i₅ : 0 ≤ x₅ ∧ x₅ ≤ 1 := ⟨nonneg_of_mul_nonneg_left (e₅ ▸ S.g0.le) β0, le_of_mul_le_mul_right (by rw [e₅, one_mul]; exact gβ.le) β0⟩
  have γη : γ ≤ η * ((1 - v) * F) := by rw [hη]; linarith only [S.sum]
  have γp : γ * (2 - v) ≤ (1 - v) * F := by
    have := mul_le_mul_of_nonneg_left (piercing_bound S).le F0.le
    linear_combination this - γ * (2 - v) * hF
  have γ1 : γ * (2 - v) ≤ 2 - v := by
    have := mul_le_one_of_le p1 F0.le F1
    linarith only [this, γp, S.v1]
  have cut₂ : (t - g) * a + b ≤ (t * o + o - 1 - g * o) * ((t - g) * D - d) := R.cut₂
  have fin : ∀ {C : Chart} {z : ℕ → ℝ}, Letters C z (u - v) (t * o + o - 1 - g * o) t o g u (α / (1 - α - β)) (β / (1 - α - β)) (F * F * C.κ'.val z / (2 - v)) (t - g) →
      (∀ i, 0 ≤ (C.angleK (C.corner i)).val z ∧ 0 ≤ (C.angleT (C.corner i)).val z) → p.val z = 1 - v → 0 < C.κ'.val z → C.κ'.val z ≤ 2 * (2 - v) →
      ∃ κ : ℝ, 0 < κ ∧ κ ≤ 2 ∧ 0 ≤ formK (1 - v) u g t o (t * o + o - 1 - g * o) (β / (1 - α - β)) (α / (1 - α - β)) κ D a b d ∧
        0 ≤ formT (1 - v) u g t o (t * o + o - 1 - g * o) (β / (1 - α - β)) (α / (1 - α - β)) κ D a b d := by
    intro C z L hs zp k0 k1
    have := forms_nonneg L (fun i => (hs i).1) (fun i => (hs i).2) R.D0 R.a0 R.b0 R.d0 S.t0 R.cut₁ R.base₂ cut₂
    rw [zp] at this
    refine ⟨_, by positivity, ?_, this⟩
    rw [div_le_iff₀ q0]
    exact (mul_le_of_le_one_left k0.le (mul_le_one_of_le F1 F0.le F1)).trans k1
  have ip : 0 ≤ 1 - v ∧ 1 - v ≤ 1 := ⟨p0.le, p1⟩
  rcases le_total (η * (2 - v)) 1 with h | h
  · obtain ⟨x₃, e₃⟩ : ∃ x, x * (η * ((1 - v) * F)) = γ := ⟨_, div_mul_cancel₀ _ (by positivity)⟩
    have w : 0 < η * ((1 - v) * F) := mul_pos η0 pF
    have i₃ : 0 ≤ x₃ ∧ x₃ ≤ 1 := ⟨nonneg_of_mul_nonneg_left (e₃ ▸ γ0.le) w, le_of_mul_le_mul_right (by rw [e₃, one_mul]; exact γη) w⟩
    have zq : q.val (point (1 - v) F (η * (2 - v)) x₃ x₄ x₅) = 2 - v := by
      change ((1 : ℕ) : ℝ) + (1 - v) = _; push_cast; ring
    refine fin (C := chart₁) (z := point (1 - v) F (η * (2 - v)) x₃ x₄ x₅) (letters_of S F0 hF η0 hη rfl rfl e₄ e₅ rfl ?_ ?_ ?_)
      (signs₁ ip ⟨F0.le, F1⟩ ⟨by positivity, h⟩ i₃ i₄ i₅) rfl ?_ ?_
    · change ((1 : ℕ) : ℝ) + (1 - v) - η * (2 - v) = _; push_cast; ring
    · change (1 - v) * F * (η * (2 - v)) * x₃ = _; linear_combination (2 - v) * e₃
    · change (1 - v) * F * (η * (2 - v)) * x₃ = F * ((1 - v) * (η * (2 - v)) * x₃); ring
    · exact zq.symm ▸ q0
    · exact zq.le.trans (by linarith only [q0])
  · obtain ⟨x₂, e₂⟩ : ∃ x, x * (1 - v) = η * (2 - v) - 1 := ⟨_, div_mul_cancel₀ _ p0.ne'⟩
    have i₂ : 0 ≤ x₂ ∧ x₂ ≤ 1 := ⟨nonneg_of_mul_nonneg_left (e₂ ▸ sub_nonneg.2 h) p0, le_of_mul_le_mul_right (by
      have := mul_le_mul_of_nonneg_right η1.le q0.le
      linarith only [this, e₂]) p0⟩
    obtain ⟨x₃, e₃⟩ : ∃ x, x * ((1 - v) * F) = γ * (2 - v) := ⟨_, div_mul_cancel₀ _ pF.ne'⟩
    have i₃ : 0 ≤ x₃ ∧ x₃ ≤ 1 := ⟨nonneg_of_mul_nonneg_left (e₃ ▸ by positivity) pF, le_of_mul_le_mul_right (by rw [e₃, one_mul]; exact γp) pF⟩
    have zκ : chart₂.κ'.val (point (1 - v) F x₂ x₃ x₄ x₅) = 2 - v + F * (γ * (2 - v)) := by
      change ((1 : ℕ) : ℝ) + (1 - v) + F * ((1 - v) * F * x₃) = _; push_cast; linear_combination F * e₃
    refine fin (C := chart₂) (z := point (1 - v) F x₂ x₃ x₄ x₅) (letters_of S F0 hF η0 hη rfl rfl e₄ e₅ ?_ ?_ ?_ ?_)
      (signs₂ ip ⟨F0.le, F1⟩ i₂ i₃ i₄ i₅) rfl ?_ ?_
    · change ((1 : ℕ) : ℝ) + (1 - v) * x₂ = _; push_cast; linear_combination e₂
    · change (1 - v) * (((1 : ℕ) : ℝ) - x₂) = _; push_cast; linear_combination -e₂
    · change (1 - v) * F * x₃ = _; linear_combination e₃
    · change (1 - v) * F * x₃ = F * ((1 - v) * x₃); ring
    · rw [zκ]; positivity
    · rw [zκ]
      have := mul_le_mul F1 γ1 (by positivity) zero_le_one
      linarith only [this]

/-- The factor of `I · I` is positive. -/
theorem factor_pos (S : Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ) (Hl : H ≤ l) {κ : ℝ} (κ2 : κ ≤ 2) :
    0 < α / (1 - α - β) - (1 + κ) * u * g := by
  have C0 : 0 < 1 - α - β := by linarith only [S.sum, S.γ0]
  have gβ := g_le_piercing S Hl
  have u0 := S.u0
  have g0 := S.g0
  have n0 : 0 < 1 + u - v := by linarith only [S.v1, S.u0]
  rw [sub_pos, lt_div_iff₀ C0]
  refine lt_of_mul_lt_mul_right (a := 1 + u - v) ?_ n0.le
  rw [S.hα]
  have m : (1 - α) * (1 + u - v) = 1 - v := by linear_combination -S.hα
  have k1 : g * (1 - α - β) ≤ (1 - α) ^ 2 / 4 := by
    have := mul_le_mul_of_nonneg_right gβ.le C0.le
    linarith only [this, sq_nonneg (1 - α - 2 * β)]
  have α1 : 0 < 1 - α := by linarith only [C0, S.β0]
  have k2 : (1 - α) ^ 2 / 4 * (1 + u - v) ≤ 1 / 4 := by
    have h1 : (1 - α) * (1 - v) ≤ 1 := mul_le_one_of_le (by linarith only [S.α0]) (sub_pos.2 S.v1).le (by linarith only [S.v0])
    linear_combination h1 / 4 + (1 - α) / 4 * m
  have k3 := (mul_le_mul_of_nonneg_right k1 n0.le).trans k2
  have k4 : (1 + κ) * u * (g * (1 - α - β) * (1 + u - v)) ≤ 3 * u * (1 / 4) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [κ2]) u0.le) k3 (by positivity) (by positivity)
  linarith only [k4, u0]

end Solid

/-- **The inequality for the angle to `x k`.** -/
theorem angleK : AngleK := by
  intro u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ D E a b d s S R Hl
  obtain ⟨κ, κ0, κ2, hK, -⟩ := exists_weight S R Hl
  have F0 := factor_pos S Hl κ2
  have C0 : 1 - α - β ≠ 0 := by linarith only [S.sum, S.γ0]
  have yD := mul_pos S.y0 (add_pos_of_pos_of_nonneg R.D0 R.d0)
  have B := bound (p := 1 - v) κ0 (by rw [sub_sub_cancel]; exact row_product R) (row_ijk S R (div_mul_cancel₀ _ C0) (div_mul_cancel₀ _ C0))
    (by linarith only [yD, R.base₁])
  have w0 : 0 < g * (1 + (1 + g * o - o) * u) :=
    mul_pos S.g0 (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by linarith only [o_lt S]) S.u0.le))
  have h := mul_lt_mul_of_pos_left B w0
  rw [formK] at hK
  refine pos_of_mul_pos_right (a := α / (1 - α - β) - (1 + κ) * u * g) ?_ F0.le
  unfold lowestK
  linear_combination hK + h

/-- **The inequality for the angle to the tip.** -/
theorem angleT : AngleT := by
  intro u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ D E a b d s S R Hl
  obtain ⟨κ, κ0, κ2, -, hT⟩ := exists_weight S R Hl
  have F0 := factor_pos S Hl κ2
  have C0 : 1 - α - β ≠ 0 := by linarith only [S.sum, S.γ0]
  have yD := mul_pos S.y0 (add_pos_of_pos_of_nonneg R.D0 R.d0)
  have base : (1 - v) * D - u * a + u * b - (1 - (1 - v)) * d < E := by linarith only [yD, R.base₁]
  have B := bound (p := 1 - v) κ0 (by rw [sub_sub_cancel]; exact row_product R) (row_ijk S R (div_mul_cancel₀ _ C0) (div_mul_cancel₀ _ C0)) base
  have h := mul_lt_mul_of_pos_left B S.g0
  have h' := mul_pos F0 (mul_pos S.o0 (sub_pos.2 base))
  rw [formT] at hT
  refine pos_of_mul_pos_right (a := α / (1 - α - β) - (1 + κ) * u * g) ?_ F0.le
  linear_combination hT + h + h'

end MinimalityExtra.OneWrongSignAngles
