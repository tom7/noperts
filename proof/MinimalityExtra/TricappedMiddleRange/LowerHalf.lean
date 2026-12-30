module

public import MinimalityExtra.TricappedMiddleRange.Numbers

/-!
# The half `vbar < c` of the middle range

The system `Sys` of `TricappedMiddleRangeNumbers` has no solution when `vbar < c`, provided three polynomial
statements (`S1Stmt`, `S2Stmt`, `S3Stmt`) hold. Nothing here uses geometry. The six numbers and the three unknowns are
first divided by suitable powers of `b - h` and of `Tm`; in these letters the system gives the rows of `letters`, and
the three statements together with two elementary arguments exclude every case.
-/

@[expose] public section

namespace MinimalityExtra.TricappedMiddleRange

/-- **First statement**: the case `r > 1`. -/
def S1Stmt : Prop := ∀ {Y p H β c Z w V d E B i U k x t A I L D l N N₀ R q e δ M₀ F f j₀ σ H₀ m₀ J : ℝ},
    0 < Y →
    Y < 1 →
    0 ≤ p →
    0 < H →
    0 < β →
    0 < c →
    c < 1 →
    0 < Z →
    0 < w →
    V = Z + w →
    d = 1 - c →
    E = 1 - Y →
    B = 1 + H →
    i = B + β →
    U = c * (1 + β) →
    k = H + U →
    x = Y + p →
    t = x + V →
    A = x + t * H →
    I = p + t * H →
    L = 1 + V →
    D = x + (t + 1) * k →
    l = c * i - w →
    N = Y + k →
    N₀ = d * Y + k →
    R = (k * V + d * (x * E + H * p)) / N₀ →
    q = N * R - t * H * Y →
    e = t * Y - p →
    δ = Z * D / L - I →
    M₀ = Y - δ →
    F = q + A * (Y + H + c * R) + H * c * R →
    f = A * E + L * c * R - q →
    j₀ = B + c * β →
    σ = j₀ / c - V →
    H₀ = t * B * (1 + β - Y) + t * U * (β - V) + B * p - q →
    m₀ = A * B / (A + Z) →
    J = Y * q - A * U * e →
    0 < l →
    0 < δ →
    0 < M₀ →
    M₀ + t * U ≤ 1 + β →
    i * (A + Z) < A * (B + w) →
    0 ≤ A * f - Z * F →
    M₀ * (q + H₀ - σ * δ) ≤ A * U * e →
    l * (i * M₀ - H * A) ≤ H * d * (i * w + (w + m₀) * A) →
    0 < J - q * δ

/-- **Second statement**: the case `r ≤ 1`, `l ≤ H`. -/
def S2Stmt : Prop := ∀ {Y p H β c Z w V d E B i U k x t A I L D l N N₀ R q e δ M₀ F f j₀ σ H₀ Ea : ℝ},
    0 < Y →
    Y < 1 →
    0 ≤ p →
    0 < H →
    0 ≤ β →
    0 < c →
    c < 1 →
    0 < Z →
    0 ≤ w →
    V = Z + w →
    d = 1 - c →
    E = 1 - Y →
    B = 1 + H →
    i = B + β →
    U = c * (1 + β) →
    k = H + U →
    x = Y + p →
    t = x + V →
    A = x + t * H →
    I = p + t * H →
    L = 1 + V →
    D = x + (t + 1) * k →
    l = c * i - w →
    N = Y + k →
    N₀ = d * Y + k →
    R = (k * V + d * (x * E + H * p)) / N₀ →
    q = N * R - t * H * Y →
    e = t * Y - p →
    δ = Z * D / L - I →
    M₀ = Y - δ →
    F = q + A * (Y + H + c * R) + H * c * R →
    f = A * E + L * c * R - q →
    j₀ = B + c * β →
    σ = j₀ / c - V →
    H₀ = t * B * (1 + β - Y) + t * U * (β - V) + B * p - q →
    Ea = (A + Z) * (N + c * H) - c * A * (B + w) →
    0 ≤ l →
    l ≤ H →
    0 ≤ δ →
    0 < M₀ →
    M₀ + t * U ≤ 1 + β →
    A * (B + w) ≤ i * (A + Z) →
    0 ≤ A * f - Z * F →
    M₀ * (q + H₀ - σ * δ) ≤ A * U * e →
    0 < Ea ∧ N * (A * f - Z * F) ≤ Ea * (H₀ - σ * δ)

/-- **Third statement**: the case `r ≤ 1`, `H ≤ l`. -/
def S3Stmt : Prop := ∀ {Y p H β c Z w V d E B i U k x t A I L D l N N₀ R q e δ M₀ F f j₀ σ H₀ Ea K₀ Fb Cb Qb : ℝ},
    0 < Y →
    Y < 1 →
    0 ≤ p →
    0 < H →
    0 ≤ β →
    0 < c →
    c < 1 →
    0 < Z →
    0 ≤ w →
    V = Z + w →
    d = 1 - c →
    E = 1 - Y →
    B = 1 + H →
    i = B + β →
    U = c * (1 + β) →
    k = H + U →
    x = Y + p →
    t = x + V →
    A = x + t * H →
    I = p + t * H →
    L = 1 + V →
    D = x + (t + 1) * k →
    l = c * i - w →
    N = Y + k →
    N₀ = d * Y + k →
    R = (k * V + d * (x * E + H * p)) / N₀ →
    q = N * R - t * H * Y →
    e = t * Y - p →
    δ = Z * D / L - I →
    M₀ = Y - δ →
    F = q + A * (Y + H + c * R) + H * c * R →
    f = A * E + L * c * R - q →
    j₀ = B + c * β →
    σ = j₀ / c - V →
    H₀ = t * B * (1 + β - Y) + t * U * (β - V) + B * p - q →
    Ea = (A + Z) * (N + c * H) - c * A * (B + w) →
    K₀ = A + Z →
    Fb = (c * i * V - d * H * Y) * K₀ + d * B * A * Z →
    Cb = c * i * K₀ + d * A * (B + w) →
    Qb = (H * d * (i + A) * w - l * (i * Y - H * A)) * Cb - (l * (1 + β) + H * d * i) * Fb
      + H * d * A * (B * A * (c * i) + (B + w) * (c * i * V - d * H * Y + d * B * A)) →
    H ≤ l →
    0 ≤ Qb →
    0 ≤ δ →
    0 < M₀ →
    M₀ + t * U ≤ 1 + β →
    A * (B + w) ≤ i * (A + Z) →
    0 ≤ A * f - Z * F →
    M₀ * (q + H₀ - σ * δ) ≤ A * U * e →
    0 < Ea ∧ N * (A * f - Z * F) ≤ Ea * (H₀ - σ * δ)

/-- The three statements exclude every case. `ρ` is the second coordinate of the point where the rows (5) and (b) are
both tight, divided by `c`. Boundary cases: `r = 1` goes to the statements for `r ≤ 1`, `l = H` to the second one,
equality in the row (b) at the intersection (`A f = Z F`) to the three statements. -/
theorem letters (P1 : S1Stmt) (P2 : S2Stmt) (P3 : S3Stmt) {Y p H β c Z w V s A M Rh Lh : ℝ}
    (Y0 : 0 < Y) (Y1 : Y < 1) (p0 : 0 ≤ p) (H0 : 0 < H) (β0 : 0 < β) (c0 : 0 < c) (c1 : c < 1) (Z0 : 0 < Z)
    (w0 : 0 < w) (eV : V = Z + w) (es : s = Y + p + V) (eA : A = Y + p + s * H) (M0 : 0 < M) (MY : M < Y)
    (e1 : Z * (M + s * (c * (1 + β)) + (H + c * (1 + β))) = (1 + w) * (A - M))
    (e3 : M + s * (c * (1 + β)) ≤ 1 + β) (wc : w < c * (1 + H + β))
    (rK : (A + Z) * H < A * (1 + H + w)) (L0 : 0 ≤ Lh)
    (r5 : (Y + (H + c * (1 + β))) * Lh < c * (Rh - (Y + p) * Y))
    (rb : (1 - c) * (A - H * Y) + c * (1 + H + β) * V ≤ (1 - c) * Rh + (H + c * (1 + β)) * Lh)
    (rc : (A + Z) * (Rh + H * A) - A * (1 + H) * A ≤ (A * (1 + H + w) - H * (A + Z)) * Lh)
    (rd : (H + c * (1 + β) - w) * ((1 + β) * (Y + Lh) - H * (A - Y))
      ≤ H * (1 - c) * (w * (1 + H + β + A) + Y * (1 + H + β) + Rh))
    (rA : M * Rh ≤ A * (Y * (M + s * (c * (1 + β))) - c * (1 + β) * p))
    (rH : c * (-V * (M + s * (c * (1 + β))) + (1 + H + c * β) * (1 + β) * s + (1 + H) * p)
      - (1 + H + c * β) * (Y - M) ≤ c * Rh) : False := by
  obtain ⟨d, ed⟩ : ∃ z, z = 1 - c := ⟨_, rfl⟩
  obtain ⟨E, eE⟩ : ∃ z, z = 1 - Y := ⟨_, rfl⟩
  obtain ⟨B, eB⟩ : ∃ z, z = 1 + H := ⟨_, rfl⟩
  obtain ⟨i, ei⟩ : ∃ z, z = B + β := ⟨_, rfl⟩
  obtain ⟨U, eU⟩ : ∃ z, z = c * (1 + β) := ⟨_, rfl⟩
  obtain ⟨k, ek⟩ : ∃ z, z = H + U := ⟨_, rfl⟩
  obtain ⟨x, ex⟩ : ∃ z, z = Y + p := ⟨_, rfl⟩
  obtain ⟨I, eI⟩ : ∃ z, z = p + s * H := ⟨_, rfl⟩
  obtain ⟨L, eL⟩ : ∃ z, z = 1 + V := ⟨_, rfl⟩
  obtain ⟨D, eD⟩ : ∃ z, z = x + (s + 1) * k := ⟨_, rfl⟩
  obtain ⟨l, el⟩ : ∃ z, z = c * i - w := ⟨_, rfl⟩
  obtain ⟨N, eN⟩ : ∃ z, z = Y + k := ⟨_, rfl⟩
  obtain ⟨N0, eN0⟩ : ∃ z, z = d * Y + k := ⟨_, rfl⟩
  obtain ⟨ρ, eρ⟩ : ∃ z, z = (k * V + d * (x * E + H * p)) / N0 := ⟨_, rfl⟩
  obtain ⟨q, eq⟩ : ∃ z, z = N * ρ - s * H * Y := ⟨_, rfl⟩
  obtain ⟨e, ee⟩ : ∃ z, z = s * Y - p := ⟨_, rfl⟩
  obtain ⟨δ, eδ⟩ : ∃ z, z = Z * D / L - I := ⟨_, rfl⟩
  obtain ⟨F, eF⟩ : ∃ z, z = q + A * (Y + H + c * ρ) + H * c * ρ := ⟨_, rfl⟩
  obtain ⟨f, ef⟩ : ∃ z, z = A * E + L * c * ρ - q := ⟨_, rfl⟩
  obtain ⟨j, ej⟩ : ∃ z, z = B + c * β := ⟨_, rfl⟩
  obtain ⟨σ, eσ⟩ : ∃ z, z = j / c - V := ⟨_, rfl⟩
  obtain ⟨H1, eH1⟩ : ∃ z, z = s * B * (1 + β - Y) + s * U * (β - V) + B * p - q := ⟨_, rfl⟩
  have eA' : A = x + s * H := by rw [eA, ex]
  have es' : s = x + V := by rw [es, ex]
  have d0 : 0 < d := by rw [ed]; linarith
  have E0 : 0 < E := by rw [eE]; linarith
  have B0 : 0 < B := by rw [eB]; positivity
  have i0 : 0 < i := by rw [ei]; positivity
  have U0 : 0 < U := by rw [eU]; positivity
  have k0 : 0 < k := by rw [ek]; positivity
  have x0 : 0 < x := by rw [ex]; positivity
  have V0 : 0 < V := by rw [eV]; positivity
  have s0 : 0 < s := by rw [es']; positivity
  have A0 : 0 < A := by rw [eA']; positivity
  have L1 : 0 < L := by rw [eL]; positivity
  have D0 : 0 < D := by rw [eD]; positivity
  have N00 : 0 < N0 := by rw [eN0]; positivity
  have N1 : 0 < N := by rw [eN]; positivity
  have K0 : 0 < A + Z := by positivity
  have ρ0 : 0 ≤ ρ := by
    rw [eρ]
    have : 0 ≤ d * (x * E + H * p) := mul_nonneg d0.le (add_nonneg (mul_nonneg x0.le E0.le) (mul_nonneg H0.le p0))
    have : 0 ≤ k * V := (mul_pos k0 V0).le
    exact div_nonneg (by linarith) N00.le
  have l0 : 0 < l := by rw [el, ei, eB]; linarith
  have Mδ : M = Y - δ := by
    have e : Z * D = (A - M) * L := by
      have h1 : D = A + s * U + k := by rw [eD, eA', ek]; ring
      have h2 : L = 1 + w + Z := by rw [eL, eV]; ring
      rw [← eU, ← ek] at e1
      rw [h1, h2]; linear_combination e1
    have : δ = A - M - I := by rw [eδ, e]; field_simp
    rw [this, eI, eA', ex]; ring
  have δ0 : 0 < δ := by linarith
  have h3 : M + s * U ≤ 1 + β := by rw [eU]; exact e3
  have r5' : N * Lh < c * (Rh - x * Y) := by rw [eN, ek, eU, ex]; exact r5
  have rb' : d * (A - H * Y) + c * i * V ≤ d * Rh + k * Lh := by rw [ed, ei, eB, ek, eU]; exact rb
  have eρ' : ρ * N0 = k * V + d * (x * E + H * p) := by rw [eρ]; field_simp
  -- the intersection of the rows (5) and (b)
  have eI1 : d * (A * Y + q) + k * (c * ρ) = d * (A - H * Y) + c * i * V := by
    rw [eq, eN]
    have h1 : d * (A * Y + ((Y + k) * ρ - s * H * Y)) + k * (c * ρ) = d * x * Y + ρ * N0 := by
      rw [eA', eN0, ed]; ring
    rw [h1, eρ', eA', es', eE, ek, ei, eB, ed, eU, ex]; ring
  have eR : A * Y + q = x * Y + N * ρ := by rw [eq, eA']; ring
  obtain ⟨m, em⟩ : ∃ z, z = A * B / (A + Z) := ⟨_, rfl⟩
  obtain ⟨r, er⟩ : ∃ z, z = A * (B + w) / (A + Z) := ⟨_, rfl⟩
  have emK : m * (A + Z) = A * B := by rw [em]; field_simp
  have erK : r * (A + Z) = A * (B + w) := by rw [er]; field_simp
  have rH0 : H < r := by
    refine lt_of_mul_lt_mul_right (a := A + Z) ?_ K0.le
    rw [erK, eB]; linarith
  have rc' : Rh ≤ A * (m - H) + (r - H) * Lh := by
    refine le_of_mul_le_mul_left ?_ K0
    have h1 : (A + Z) * (A * (m - H) + (r - H) * Lh)
        = A * (m * (A + Z)) - A * H * (A + Z) + (r * (A + Z) - H * (A + Z)) * Lh := by ring
    rw [h1, emK, erK, eB]; linarith
  have eBc : A * f - Z * F = (A + Z) * (A * (m - H) + c * (r - H) * ρ - (A * Y + q)) := by
    have h1 : (A + Z) * (A * (m - H) + c * (r - H) * ρ - (A * Y + q))
        = A * (m * (A + Z)) - A * H * (A + Z) + c * ρ * (r * (A + Z) - H * (A + Z)) - (A + Z) * (A * Y + q) := by ring
    rw [h1, emK, erK, ef, eF, eE, eL, eB, eV]; ring
  -- the rows (5), (b), (c) together
  have hb : 0 ≤ A * f - Z * F := by
    by_contra hc
    have hc := not_le.1 hc
    have s1 : A * (m - H) + c * (r - H) * ρ - (A * Y + q) < 0 := by
      rw [eBc] at hc
      by_contra h
      exact absurd (mul_nonneg K0.le (not_lt.1 h)) (not_le.2 hc)
    obtain ⟨g, eg⟩ : ∃ z, z = N - c * (r - H) := ⟨_, rfl⟩
    by_cases g0 : g ≤ 0
    · have h1 : Y ≤ c * (r - i) - H := by
        have : c * (r - i) - H = c * (r - H) - k := by rw [ei, eB, ek, eU]; ring
        rw [this]; rw [eg, eN] at g0; linarith
      have h2 : 0 < m - H - Y := by
        have h3 : r = m + A * w / (A + Z) := by rw [er, em]; ring
        have h4 : A * w / (A + Z) ≤ w := by
          rw [div_le_iff₀ K0]
          have := mul_nonneg Z0.le w0.le
          linarith
        have h5 : w < c * i := by rw [el] at l0; linarith
        have ci : c * i ≤ 1 * i := mul_le_mul_of_nonneg_right c1.le i0.le
        have h6 : c * (r - i) < c * m := mul_lt_mul_of_pos_left (by linarith) c0
        have m0 : 0 < m := by rw [em]; exact div_pos (mul_pos A0 B0) K0
        have := mul_le_mul_of_nonneg_right c1.le m0.le
        have := mul_le_mul_of_nonneg_right c1.le i0.le
        linarith
      have h7 : 0 < A * (m - H) - x * Y := by
        have h8 : x ≤ A := by rw [eA']; have := mul_nonneg s0.le H0.le; linarith
        have h9 := mul_le_mul_of_nonneg_right h8 Y0.le
        have h10 := mul_pos A0 h2
        linarith
      have h11 : g * ρ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg g0 ρ0
      have : A * (m - H) + c * (r - H) * ρ - (A * Y + q) = A * (m - H) - x * Y - g * ρ := by
        rw [eR, eg]; ring
      linarith
    · have g0 := not_le.1 g0
      obtain ⟨C, eC⟩ : ∃ z, z = c * i + d * r := ⟨_, rfl⟩
      have r0 : 0 < r := H0.trans rH0
      have C0 : 0 < C := by rw [eC]; exact add_pos (mul_pos c0 i0) (mul_pos d0 r0)
      obtain ⟨F0, eF0⟩ : ∃ z, z = d * (A - H * Y) + c * i * V - d * (A * (m - H)) := ⟨_, rfl⟩
      have eC' : C = k + d * (r - H) := by rw [eC, ek, ei, eB, eU, ed]; ring
      have h1 : F0 ≤ C * Lh := by
        have := mul_le_mul_of_nonneg_left rc' d0.le
        rw [eC', eF0]; linarith
      have h2 : g * Lh < c * (A * (m - H) - x * Y) := by
        have h3 := mul_le_mul_of_nonneg_left rc' c0.le
        rw [eg]; linarith
      have h5 : g * F0 < C * (c * (A * (m - H) - x * Y)) := by
        have h6 := mul_le_mul_of_nonneg_left h1 g0.le
        have h7 := mul_lt_mul_of_pos_left h2 C0
        linarith
      have idn : C * (c * (A * (m - H) - x * Y)) - g * F0
          = N0 * (A * (m - H) + c * (r - H) * ρ - (A * Y + q)) := by
        have h8 : F0 = d * (A * Y + q - A * (m - H)) + k * (c * ρ) := by rw [eF0, ← eI1]; ring
        have h9 : x * Y = A * Y + q - N * ρ := by rw [eR]; ring
        rw [h8, h9, eC', eg, eN, eN0, ed]; ring
      have := mul_neg_of_pos_of_neg N00 s1
      linarith
  -- the two bounds for `R`
  have rA' : M * Rh ≤ M * (A * Y) + A * U * e := by
    have : A * (Y * (M + s * (c * (1 + β))) - c * (1 + β) * p) = M * (A * Y) + A * U * e := by rw [eU, ee]; ring
    linarith
  have rH' : A * Y + q + H1 - σ * δ ≤ Rh := by
    refine le_of_mul_le_mul_left ?_ c0
    have h1 : c * (A * Y + q + H1 - σ * δ)
        = c * (-V * (M + s * (c * (1 + β))) + (1 + H + c * β) * (1 + β) * s + (1 + H) * p)
          - (1 + H + c * β) * (Y - M) := by
      have h2 : c * σ = j - c * V := by rw [eσ]; field_simp
      have h3 : c * (A * Y + q + H1 - σ * δ) = c * (A * Y + q + H1) - (c * σ) * δ := by ring
      rw [h3, h2, eH1, ej, eB, eU, Mδ, eA', es']; ring
    rw [h1]; exact rH
  have h7 : M * (q + H1 - σ * δ) ≤ A * U * e := by
    have := mul_le_mul_of_nonneg_left rH' M0.le
    linarith
  -- the row (5,A,b)
  have sAb : M * q < A * U * e := by
    have h1 : 0 < N0 * (Rh - (A * Y + q)) := by
      have h2 := mul_lt_mul_of_pos_left r5' k0
      have h3 := mul_le_mul_of_nonneg_left rb' N1.le
      have h4 : N * (d * (A * Y + q) + k * (c * ρ)) = N * (d * (A - H * Y) + c * i * V) := by rw [eI1]
      have h5 : c * k * (x * Y) = c * k * (A * Y + q - N * ρ) := by rw [eR]; ring
      have h6 : N0 = c * k + d * N := by rw [eN0, eN, ed]; ring
      rw [h6]; linarith
    have h2 : A * Y + q < Rh := sub_pos.1 (pos_of_mul_pos_right h1 N00.le)
    have := mul_lt_mul_of_pos_left h2 M0
    linarith
  -- the row (5,H,c)
  have s5Hc : ∀ Ea, Ea = (A + Z) * (N + c * H) - c * A * (B + w) → 0 < Ea →
      N * (A * f - Z * F) ≤ Ea * (H1 - σ * δ) → False := by
    intro Ea eEa Ea0 h
    obtain ⟨g, eg⟩ : ∃ z, z = N - c * (r - H) := ⟨_, rfl⟩
    have eEa' : Ea = (A + Z) * g := by
      have : (A + Z) * g = (A + Z) * N - c * (r * (A + Z) - H * (A + Z)) := by rw [eg]; ring
      rw [this, erK, eEa]; ring
    have g0 : 0 < g := by
      rw [eEa'] at Ea0; exact pos_of_mul_pos_right Ea0 K0.le
    have h1 : 0 ≤ g * (H1 - σ * δ) - N * (A * (m - H) + c * (r - H) * ρ - (A * Y + q)) := by
      refine nonneg_of_mul_nonneg_right (a := A + Z) ?_ K0
      rw [eBc, eEa'] at h
      linarith
    have h2 := mul_le_mul_of_nonneg_left (show A * Y + q + (H1 - σ * δ) ≤ Rh by linarith) g0.le
    have h3 := mul_le_mul_of_nonneg_left rc' N1.le
    have h4 := mul_lt_mul_of_pos_left r5' (sub_pos.2 rH0)
    have h5 : c * (r - H) * (x * Y) = c * (r - H) * (A * Y + q - N * ρ) := by rw [eR]; ring
    have h6 : g * Rh = N * Rh - c * (r - H) * Rh := by rw [eg]; ring
    have h7 : g * (A * Y + q + (H1 - σ * δ)) = g * (H1 - σ * δ) + N * (A * Y + q) - c * (r - H) * (A * Y + q) := by
      rw [eg]; ring
    linarith
  -- the row (d), when its coefficient of `Lh` is not negative
  have sd : (l + H * d) * ((1 + β) * (Y + Lh) - H * (A - Y)) ≤ H * d * (w * (i + A) + Y * i + Rh) := by
    have : l + H * d = H + c * (1 + β) - w := by rw [el, ed, ei, eB]; ring
    rw [this, ei, eB, ed]; exact rd
  have sd' : (l * (1 + β) - H * d * (r - i)) * Lh ≤ H * d * (i * w + (w + m) * A) - l * (i * Y - H * A) := by
    have h1 := mul_le_mul_of_nonneg_left rc' (mul_nonneg H0.le d0.le)
    have h2 : (l + H * d) * ((1 + β) * (Y + Lh) - H * (A - Y))
        = l * (i * Y - H * A) + H * d * (i * Y - H * A) + (l + H * d) * (1 + β) * Lh := by
      rw [ei, eB]; ring
    have h3 : (l + H * d) * (1 + β) - H * d * (r - H) = l * (1 + β) - H * d * (r - i) := by rw [ei, eB]; ring
    rw [← h3]; linarith
  by_cases hr : i * (A + Z) < A * (B + w)
  · by_cases hD : H * d * (i * w + (w + m) * A) ≤ l * (i * M - H * A)
    · -- the region settled by the row (d) alone
      have J0 : 0 ≤ l * (1 + β) - H * d * (r - i) := by
        have rB : r - i ≤ w := by
          have : r ≤ B + w := by
            refine le_of_mul_le_mul_right ?_ K0
            rw [erK]
            have := mul_nonneg (add_nonneg B0.le w0.le) Z0.le
            linarith
          rw [ei]; linarith
        have m0 : 0 < m := by rw [em]; exact div_pos (mul_pos A0 B0) K0
        have S0 : 0 < H * d * (i * w + (w + m) * A) :=
          mul_pos (mul_pos H0 d0) (add_pos (mul_pos i0 w0) (mul_pos (add_pos w0 m0) A0))
        have G0 : 0 < i * M - H * A := pos_of_mul_pos_right (lt_of_lt_of_le S0 hD) l0.le
        have h1 : w * (i * M - H * A) ≤ (1 + β) * (i * w + (w + m) * A) := by
          have h2 : M ≤ 1 + β := by have := mul_nonneg s0.le U0.le; linarith
          have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos w0 i0).le
          have h4 := mul_nonneg (mul_nonneg w0.le H0.le) A0.le
          have h5 : 0 ≤ (1 + β) * ((w + m) * A) := mul_nonneg (by linarith) (mul_nonneg (add_nonneg w0.le m0.le) A0.le)
          linarith
        have h6 : H * d * w ≤ l * (1 + β) := by
          refine le_of_mul_le_mul_right ?_ G0
          have h7 := mul_le_mul_of_nonneg_left h1 (mul_nonneg H0.le d0.le)
          have h8 := mul_le_mul_of_nonneg_left hD (show 0 ≤ 1 + β by linarith)
          linarith
        have := mul_le_mul_of_nonneg_left rB (mul_nonneg H0.le d0.le)
        linarith
      have h1 := mul_nonneg J0 L0
      have h2 : l * (i * M - H * A) < l * (i * Y - H * A) := by
        refine mul_lt_mul_of_pos_left ?_ l0
        have := mul_lt_mul_of_pos_left MY i0
        linarith
      linarith
    · have hD := (not_le.1 hD).le
      have h1 := P1 Y0 Y1 p0 H0 β0 c0 c1 Z0 w0 eV ed eE eB ei eU ek ex es' eA' eI eL eD el eN eN0 eρ eq ee eδ Mδ eF ef
        ej eσ eH1 em rfl l0 δ0 M0 h3 hr hb h7 hD
      have : Y * q - A * U * e - q * δ = M * q - A * U * e := by rw [Mδ]; ring
      linarith
  · have hr := not_lt.1 hr
    have ri : r ≤ i := by
      refine le_of_mul_le_mul_right ?_ K0
      rw [erK]; exact hr
    by_cases lH : l ≤ H
    · obtain ⟨Ea0, h⟩ := P2 Y0 Y1 p0 H0 β0.le c0 c1 Z0 w0.le eV ed eE eB ei eU ek ex es' eA' eI eL eD el eN eN0 eρ eq ee
        eδ Mδ eF ef ej eσ eH1 rfl l0.le lH δ0.le M0 h3 hr hb h7
      exact s5Hc _ rfl Ea0 h
    have lH := (not_le.1 lH).le
    obtain ⟨Qb, eQb⟩ : ∃ z, z = (H * d * (i + A) * w - l * (i * Y - H * A)) * (c * i * (A + Z) + d * A * (B + w))
        - (l * (1 + β) + H * d * i) * ((c * i * V - d * H * Y) * (A + Z) + d * B * A * Z)
        + H * d * A * (B * A * (c * i) + (B + w) * (c * i * V - d * H * Y + d * B * A)) := ⟨_, rfl⟩
    by_cases Q0 : 0 ≤ Qb
    · obtain ⟨Ea0, h⟩ := P3 Y0 Y1 p0 H0 β0.le c0 c1 Z0 w0.le eV ed eE eB ei eU ek ex es' eA' eI eL eD el eN eN0 eρ eq ee
        eδ Mδ eF ef ej eσ eH1 rfl rfl rfl rfl eQb lH Q0 δ0.le M0 h3 hr hb h7
      exact s5Hc _ rfl Ea0 h
    -- the rows (b), (c), (d) together
    apply Q0
    obtain ⟨C, eC⟩ : ∃ z, z = c * i + d * r := ⟨_, rfl⟩
    have r0 : 0 < r := H0.trans rH0
    have C0 : 0 < C := by rw [eC]; exact add_pos (mul_pos c0 i0) (mul_pos d0 r0)
    obtain ⟨F0, eF0⟩ : ∃ z, z = c * i * V - d * H * Y + d * (m * Z) := ⟨_, rfl⟩
    have h1 : F0 ≤ C * Lh := by
      have h2 := mul_le_mul_of_nonneg_left rc' d0.le
      have h3 : m * Z = A * B - m * A := by linear_combination emK
      have eC' : C = k + d * (r - H) := by rw [eC, ek, ei, eB, eU, ed]; ring
      have h4 : d * (m * Z) = d * (A - H * Y) - d * (A * (m - H)) + d * H * Y := by rw [h3, eB]; ring
      rw [eC', eF0, h4]; linarith
    have J0 : 0 ≤ l * (1 + β) - H * d * (r - i) := by
      have h2 := mul_nonneg (mul_nonneg H0.le d0.le) (sub_nonneg.2 ri)
      have h3 := mul_nonneg l0.le (show 0 ≤ 1 + β by linarith)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 J0
    have h3 := mul_le_mul_of_nonneg_left sd' C0.le
    have h4 : 0 ≤ (H * d * (i * w + (w + m) * A) - l * (i * Y - H * A)) * C - (l * (1 + β) - H * d * (r - i)) * F0 := by
      linarith
    have h5 : Qb = (A + Z) * ((H * d * (i * w + (w + m) * A) - l * (i * Y - H * A)) * C
        - (l * (1 + β) - H * d * (r - i)) * F0) := by
      rw [eQb, eC, eF0, er, em]; field_simp; ring
    rw [h5]; exact mul_nonneg K0.le h4

/-- **The half `vbar < c`**, given the three statements. -/
theorem no_solution_lower_half (P1 : S1Stmt) (P2 : S2Stmt) (P3 : S3Stmt) {b c h t alpha M W R L : ℝ}
    (B : Box b c h t alpha M) (vc : vbar b c h t alpha M < c) : ¬ Sys b c h t alpha M W R L := by
  intro S
  have h0 := B.h0
  have hb := B.hb
  have b1 := B.b1
  have c0 := B.c0
  have c1 := B.c1
  have M0 := B.M0
  have MW := S.MW
  have WX := S.WX
  have L0 := S.L0
  have u0 : 0 < 1 - h := by linarith
  have t0 : 0 < t := (mul_pos h0 u0).trans B.t0
  have a0 : 0 < alpha := by linarith
  obtain ⟨T, hT⟩ : ∃ x, x = Tm c h t M := ⟨_, rfl⟩
  have etT : t * T = M + c * (1 - h) := by rw [hT, Tm]; field_simp
  have T0 : 0 < T := by
    refine pos_of_mul_pos_right (a := t) ?_ t0.le
    have := mul_pos c0 u0; linarith
  obtain ⟨v, hv⟩ : ∃ x, x = vbar b c h t alpha M := ⟨_, rfl⟩
  have v0 : 0 < v := hv ▸ B.v0
  have vc' : v < c := hv ▸ vc
  have tau0 : 0 < h + c * (1 - h) := by have := mul_pos c0 u0; linarith
  have den : 0 < (t + (h + c * (1 - h))) * T + (alpha - M) :=
    add_pos (mul_pos (by linarith) T0) (by linarith [B.MX])
  -- the minimum in `vbar` is not `1`
  have ev : v * ((t + (h + c * (1 - h))) * T + (alpha - M))
      = (t + (h + c * (1 - h))) * (b - alpha) - (b - h) * (alpha - M) := by
    have hv' := hv
    rw [vbar, ← hT] at hv'
    have : v = ((t + (h + c * (1 - h))) * (b - alpha) - (b - h) * (alpha - M))
        / ((t + (h + c * (1 - h))) * T + (alpha - M)) := by
      rcases min_choice (1 : ℝ) (((t + (h + c * (1 - h))) * (b - alpha) - (b - h) * (alpha - M))
          / ((t + (h + c * (1 - h))) * T + (alpha - M))) with e | e
      · rw [e] at hv'; linarith
      · rw [e] at hv'; exact hv'
    rw [this]; field_simp
  have eK : Kbar b c h t alpha M * alpha = b - v * T := by rw [Kbar, ← hv, ← hT]; field_simp
  -- the letters
  obtain ⟨g, eg⟩ : ∃ x, x = b - h := ⟨_, rfl⟩
  have g0 : 0 < g := by linarith
  obtain ⟨s, es⟩ : ∃ x, x = 1 / T := ⟨_, rfl⟩
  have s0 : 0 < s := es ▸ div_pos one_pos T0
  have sT : s * T = 1 := by rw [es]; field_simp
  have n0 : 0 < T * g := mul_pos T0 g0
  obtain ⟨H, eH⟩ : ∃ x, h = x * g := ⟨h / g, by field_simp⟩
  obtain ⟨β, eβ⟩ : ∃ x, 1 - b = x * g := ⟨(1 - b) / g, by field_simp⟩
  obtain ⟨w, ew⟩ : ∃ x, v = x * g := ⟨v / g, by field_simp⟩
  obtain ⟨Y, eY⟩ : ∃ x, W = x * (T * g) := ⟨W / (T * g), by field_simp⟩
  obtain ⟨p, ep⟩ : ∃ x, alpha - h - W = x * (T * g) := ⟨(alpha - h - W) / (T * g), by field_simp⟩
  obtain ⟨Z, eZ⟩ : ∃ x, b - alpha - v * T = x * (T * g) := ⟨(b - alpha - v * T) / (T * g), by field_simp⟩
  obtain ⟨A, eA⟩ : ∃ x, alpha = x * (T * g) := ⟨alpha / (T * g), by field_simp⟩
  obtain ⟨m, em⟩ : ∃ x, M = x * (T * g) := ⟨M / (T * g), by field_simp⟩
  obtain ⟨Rh, eR⟩ : ∃ x, R = x * (T * g ^ 2) := ⟨R / (T * g ^ 2), by field_simp⟩
  obtain ⟨Lh, eL⟩ : ∃ x, L = x * (T * g) := ⟨L / (T * g), by field_simp⟩
  have eb : b = g * (1 + H) := by linear_combination -eg + eH
  have e1 : g * (1 + H + β) = 1 := by linear_combination -eb - eβ
  have eu : 1 - h = g * (1 + β) := by linear_combination -e1 - eH
  have et : t = g * (m + s * (c * (1 + β))) := by
    refine mul_right_cancel₀ T0.ne' ?_
    linear_combination etT + em + c * eu - (g * c * (1 + β)) * sT
  have eAA : A = Y + p + s * H := by
    refine mul_right_cancel₀ n0.ne' ?_
    linear_combination -eA + ep + eY + eH - (H * g) * sT
  obtain ⟨V, eV⟩ : ∃ x, x = Z + w := ⟨_, rfl⟩
  have ebV : b - alpha = V * (T * g) := by rw [eV]; linear_combination eZ + T * ew
  have es' : s = Y + p + V := by
    refine mul_right_cancel₀ n0.ne' ?_
    have : s * (T * g) = g := by linear_combination g * sT
    rw [this]
    linear_combination eg + ebV + ep + eY
  have pos : ∀ {x y : ℝ}, 0 < y → 0 < x * y → 0 < x := fun hy hxy => pos_of_mul_pos_left hxy hy.le
  have H0 : 0 < H := pos g0 (eH ▸ h0)
  have β0 : 0 < β := pos g0 (eβ ▸ sub_pos.2 b1)
  have w0 : 0 < w := pos g0 (ew ▸ v0)
  have m0 : 0 < m := pos n0 (em ▸ M0)
  have Y0 : 0 < Y := pos n0 (eY ▸ M0.trans MW)
  have p0 : 0 ≤ p := nonneg_of_mul_nonneg_left (ep ▸ sub_nonneg.2 WX) n0
  have L0' : 0 ≤ Lh := nonneg_of_mul_nonneg_left (eL ▸ L0) n0
  have mY : m < Y := by
    rw [em, eY] at MW; exact lt_of_mul_lt_mul_right MW n0.le
  have Y1 : Y < 1 := by
    have := S.Wb
    rw [← hT, ← eg, eY] at this
    exact lt_of_mul_lt_mul_right (a := T * g) (by linarith) n0.le
  have eτ : h + c * (1 - h) = g * (H + c * (1 + β)) := by rw [eu]; linear_combination eH
  have Z0 : 0 < Z := by
    have h1 : 0 < (g + v) * (alpha - M) := mul_pos (by linarith) (by linarith [B.MX])
    have h2 : (t + (h + c * (1 - h))) * (b - alpha - v * T) = (g + v) * (alpha - M) := by
      rw [eg]; linear_combination -ev
    have h3 : 0 < b - alpha - v * T := pos_of_mul_pos_right (h2 ▸ h1) (by linarith)
    exact pos n0 (eZ ▸ h3)
  have f1 : Z * (m + s * (c * (1 + β)) + (H + c * (1 + β))) = (1 + w) * (A - m) := by
    have h2 : (t + (h + c * (1 - h))) * (b - alpha - v * T) = (g + v) * (alpha - M) := by
      rw [eg]; linear_combination -ev
    rw [eZ, eτ, et, ew, eA, em] at h2
    refine mul_right_cancel₀ (show g * (T * g) ≠ 0 from (mul_pos g0 n0).ne') ?_
    linear_combination h2
  have f3 : m + s * (c * (1 + β)) ≤ 1 + β := by
    have := B.t1
    rw [et, eu] at this
    exact le_of_mul_le_mul_left this g0
  have f4 : w < c * (1 + H + β) := by
    refine lt_of_mul_lt_mul_right (a := g) ?_ g0.le
    have : c * (1 + H + β) * g = c := by linear_combination c * e1
    rw [this, ← ew]; exact vc'
  have eK0 : Kbar b c h t alpha M * A = A + Z := by
    refine mul_right_cancel₀ n0.ne' ?_
    linear_combination eK + eZ + (1 - Kbar b c h t alpha M) * eA
  have A0 : 0 < A := pos n0 (eA ▸ a0)
  have f5 : (A + Z) * H < A * (1 + H + w) := by
    have h1 := mul_lt_mul_of_pos_right B.VK A0
    rw [← hv] at h1
    have h2 : Kbar b c h t alpha M * h * A = (A + Z) * H * g := by rw [← eK0]; linear_combination (Kbar b c h t alpha M * A) * eH
    have h3 : (b + v) * A = A * (1 + H + w) * g := by rw [eb, ew]; ring
    rw [h2, h3] at h1
    exact lt_of_mul_lt_mul_right h1 g0.le
  have r5 : (Y + (H + c * (1 + β))) * Lh < c * (Rh - (Y + p) * Y) := by
    have q := S.q
    rw [← hT, eτ, ep] at q
    have hm : max 0 (W - T * (p * (T * g))) ≤ W := by
      refine max_le (eY ▸ (mul_pos Y0 n0).le) ?_
      have := mul_nonneg T0.le (mul_nonneg p0 n0.le)
      linarith
    have q' := q.trans_le (show _ ≤ c * T * R - c * alpha * W + c * h * W by
      have := mul_le_mul_of_nonneg_left hm (mul_pos c0 h0).le
      linarith)
    have hl : (W + g * (H + c * (1 + β)) * T) * L = (T * g) ^ 2 * ((Y + (H + c * (1 + β))) * Lh) := by
      rw [eY, eL]; ring
    have hr : c * T * R - c * alpha * W + c * h * W = (T * g) ^ 2 * (c * (Rh - (Y + p) * Y)) := by
      rw [eR, eY, eA, eH, eAA]
      linear_combination (-(c * H * g ^ 2 * Y * T)) * sT
    rw [hl, hr] at q'
    exact lt_of_mul_lt_mul_left q' (sq_nonneg _)
  have rb : (1 - c) * (A - H * Y) + c * (1 + H + β) * V ≤ (1 - c) * Rh + (H + c * (1 + β)) * Lh := by
    have l := S.l16
    have hk : c + (1 - c) * h = g * (H + c * (1 + β)) := by rw [← eτ]; ring
    rw [hk, ebV, ← eg] at l
    have hl : (1 - c) * (g * alpha - R - h * W) + c * (V * (T * g))
        = T * g ^ 2 * ((1 - c) * (A - H * Y) + c * (1 + H + β) * V - (1 - c) * Rh) := by
      rw [eA, eR, eH, eY]; linear_combination (-(c * V * T * g)) * e1
    have hr : g * (H + c * (1 + β)) * L = T * g ^ 2 * ((H + c * (1 + β)) * Lh) := by rw [eL]; ring
    rw [hl, hr] at l
    have := le_of_mul_le_mul_left l (mul_pos T0 (pow_pos g0 2))
    linarith
  have rc : (A + Z) * (Rh + H * A) - A * (1 + H) * A ≤ (A * (1 + H + w) - H * (A + Z)) * Lh := by
    have l := mul_le_mul_of_nonneg_left S.lB A0.le
    rw [← hv] at l
    have hl : A * (Kbar b c h t alpha M * (R + h * alpha) - b * alpha)
        = T * g ^ 2 * ((A + Z) * (Rh + H * A) - A * (1 + H) * A) := by
      have : A * (Kbar b c h t alpha M * (R + h * alpha) - b * alpha)
          = (Kbar b c h t alpha M * A) * (R + h * alpha) - A * b * alpha := by ring
      rw [this, eK0, eR, eH, eb, eA]; ring
    have hr : A * ((b + v - Kbar b c h t alpha M * h) * L)
        = T * g ^ 2 * ((A * (1 + H + w) - H * (A + Z)) * Lh) := by
      have : A * ((b + v - Kbar b c h t alpha M * h) * L)
          = (A * (b + v) - (Kbar b c h t alpha M * A) * h) * L := by ring
      rw [this, eK0, eb, ew, eH, eL]; ring
    rw [hl, hr] at l
    exact le_of_mul_le_mul_left l (mul_pos T0 (pow_pos g0 2))
  have rd : (H + c * (1 + β) - w) * ((1 + β) * (Y + Lh) - H * (A - Y))
      ≤ H * (1 - c) * (w * (1 + H + β + A) + Y * (1 + H + β) + Rh) := by
    have l := S.e19 vc
    rw [← hv, ← hT] at l
    have hl : (h + c * (1 - h) - v) * ((1 - h) * (W + L) - h * (alpha - W))
        = T * g ^ 3 * ((H + c * (1 + β) - w) * ((1 + β) * (Y + Lh) - H * (A - Y))) := by
      rw [eτ, ew, eu, eY, eL, eH, eA]; ring
    have hr : h * (1 - c) * (v * (T + alpha) + W + R)
        = T * g ^ 3 * (H * (1 - c) * (w * (1 + H + β + A) + Y * (1 + H + β) + Rh)) := by
      rw [eH, ew, eA, eY, eR]
      linear_combination (-(H * g ^ 2 * (1 - c) * T * (w + Y))) * e1
    rw [hl, hr] at l
    exact le_of_mul_le_mul_left l (mul_pos T0 (pow_pos g0 3))
  -- the two bounds for `R`
  have lowA : c * (-V * (m + s * (c * (1 + β))) + (1 + H + c * β) * (1 + β) * s + (1 + H) * p)
      - (1 + H + c * β) * (Y - m) ≤ c * Rh := by
    have l := S.low
    have hmul : c * lower b c h t alpha M W
        = c * (t * alpha) + ((b + c - b * c) * (t * T - W) - c * t * b + b * c * (alpha - h - W)) := by
      rw [lower, ← hT]; field_simp
    have l' := mul_le_mul_of_nonneg_left l c0.le
    rw [hmul] at l'
    have hj : b + c - b * c = g * (1 + H + c * β) := by rw [eb]; linear_combination (-c) * e1
    have htW : t * T - W = g * (c * (1 + β)) - (Y - m) * (T * g) := by
      rw [etT, eu, em, eY]; ring
    have e : c * (t * alpha) + ((b + c - b * c) * (t * T - W) - c * t * b + b * c * (alpha - h - W))
        = T * g ^ 2 * (c * (-V * (m + s * (c * (1 + β))) + (1 + H + c * β) * (1 + β) * s + (1 + H) * p)
          - (1 + H + c * β) * (Y - m)) := by
      have hV : V = s - Y - p := by linear_combination -es'
      rw [hj, htW, ep, et, eA, eb, eAA, hV]
      linear_combination (g ^ 2 * (c * (m + s * (c * (1 + β))) * (1 + H) - (1 + H + c * β) * c * (1 + β))) * sT
    rw [e, eR] at l'
    exact le_of_mul_le_mul_left (l'.trans_eq (by ring)) (mul_pos T0 (pow_pos g0 2))
  have upA : m * Rh ≤ A * (Y * (m + s * (c * (1 + β))) - c * (1 + β) * p) := by
    have hu : M * upper c h t alpha M W = alpha * (t * W - c * (1 - h) * (alpha - h - W)) := by
      rw [upper]; field_simp; ring
    have e2 : alpha * (t * W - c * (1 - h) * (alpha - h - W))
        = T ^ 2 * g ^ 3 * (A * (Y * (m + s * (c * (1 + β))) - c * (1 + β) * p)) := by
      rw [ep, et, eu, eY, eA]; ring
    have e3 : M * R = T ^ 2 * g ^ 3 * (m * Rh) := by rw [em, eR]; ring
    have e4 : M * (t * alpha) = T ^ 2 * g ^ 3 * (m * ((m + s * (c * (1 + β))) * A)) := by rw [em, et, eA]; ring
    have pos3 : 0 < T ^ 2 * g ^ 3 := mul_pos (pow_pos T0 2) (pow_pos g0 3)
    by_cases hR : R ≤ upper c h t alpha M W
    · have := mul_le_mul_of_nonneg_left hR M0.le
      rw [hu, e2, e3] at this
      exact le_of_mul_le_mul_left this pos3
    -- otherwise `R` is bounded by `t * alpha`, which is then not above the other bound
    exfalso
    have hR := not_le.1 hR
    have Rt : R ≤ t * alpha := by
      rcases le_max_iff.1 S.up with h | h
      · exact h
      · exact absurd h (not_le.2 hR)
    -- the lower bound is at most `t * alpha`
    have low1 : c * Rh ≤ c * ((m + s * (c * (1 + β))) * A) := by
      refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ (mul_pos T0 (pow_pos g0 2))) c0.le
      have h1 : t * alpha = T * g ^ 2 * ((m + s * (c * (1 + β))) * A) := by rw [et, eA]; ring
      rw [eR, h1] at Rt
      linarith
    have low2 := lowA.trans low1
    obtain ⟨n, en⟩ : ∃ x, x = m + s * (c * (1 + β)) := ⟨_, rfl⟩
    have n1 : 0 < n := by
      have := mul_pos s0 (mul_pos c0 (show 0 < 1 + β by linarith))
      linarith
    have eAV : A + V = s * (1 + H) := by rw [eAA]; linear_combination -es'
    have j0 : 0 < 1 + H + c * β := by have := mul_pos c0 β0; linarith
    have k1 : c * ((1 + H + c * β) * (1 + β) * s + (1 + H) * p - n * (s * (1 + H))) ≤ (1 + H + c * β) * (Y - m) := by
      rw [← en] at low2
      rw [← eAV]; linarith
    -- first `p < s * n`
    have ps : p < s * n := by
      by_contra hc
      have hc := not_lt.1 hc
      have h1 : A - m < s * (n + (H + c * (1 + β))) := by
        have h2 : Z ≤ s := by have := w0; have := Y0; linarith
        have h3 : 0 < n + (H + c * (1 + β)) := by
          have := mul_pos c0 (show 0 < 1 + β by linarith); linarith
        have h4 := mul_le_mul_of_nonneg_right h2 h3.le
        have h5 : (1 + w) * (A - m) ≤ s * (n + (H + c * (1 + β))) := by rw [← f1, ← en]; exact h4
        have h6 : 0 < A - m := by
          have h7 : 0 < (1 + w) * (A - m) := by rw [← f1, ← en]; exact mul_pos Z0 h3
          exact pos_of_mul_pos_right h7 (by linarith)
        have := mul_pos w0 h6
        linarith
      have h8 : Y - m < s * (c * (1 + β)) := by
        have h9 : s * n = s * m + s * s * (c * (1 + β)) := by rw [en]; ring
        have h10 : A - m = (Y - m) + p + s * H := by rw [eAA]; ring
        have h11 : s * (n + (H + c * (1 + β))) = s * n + s * H + s * (c * (1 + β)) := by ring
        linarith
      have h12 := mul_lt_mul_of_pos_left h8 j0
      have h13 : 0 ≤ c * ((1 + H) * (p - s * n)) :=
        mul_nonneg c0.le (mul_nonneg (by linarith) (by linarith))
      linarith
    have n2 : n ≤ 1 + β := by rw [en]; exact f3
    have k2 : (1 + β) * ((1 + H + c * β) * p) ≤ n * ((1 + H + c * β) * (1 + β) * s + (1 + H) * p - n * (s * (1 + H))) := by
      have e : n * ((1 + H + c * β) * (1 + β) * s + (1 + H) * p - n * (s * (1 + H))) - (1 + β) * ((1 + H + c * β) * p)
          = ((1 + H) * (1 + β - n) + c * β * (1 + β)) * (s * n - p) := by ring
      have h1 : 0 ≤ (1 + H) * (1 + β - n) + c * β * (1 + β) :=
        add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (mul_pos c0 β0).le (by linarith))
      have := mul_nonneg h1 (show 0 ≤ s * n - p by linarith)
      linarith
    have k3 : c * (1 + β) * p ≤ n * (Y - m) := by
      refine le_of_mul_le_mul_left ?_ j0
      have h1 := mul_le_mul_of_nonneg_left k2 c0.le
      have h2 := mul_le_mul_of_nonneg_left k1 n1.le
      linarith
    have k4 : m * ((n) * A) ≤ A * (Y * n - c * (1 + β) * p) := by
      have := mul_le_mul_of_nonneg_left k3 A0.le
      linarith
    rw [en] at k4
    have k5 := mul_le_mul_of_nonneg_left k4 pos3.le
    rw [← e4, ← e2, ← hu] at k5
    have k6 := le_of_mul_le_mul_left k5 M0
    exact absurd (Rt.trans k6) (not_le.2 hR)
  exact letters P1 P2 P3 Y0 Y1 p0 H0 β0 c0 c1 Z0 w0 eV es' eAA m0 mY f1 f3 f4 f5 L0' r5 rb rc rd upA lowA

/-- The six numbers of the example in `Box` lie in this half. -/
example : vbar (9 / 10) (1 / 2) (1 / 10) (1 / 2) (3 / 10) (1 / 20) < 1 / 2 := by
  rw [vbar, Tm]
  exact (min_le_right _ _).trans_lt (by norm_num)


end MinimalityExtra.TricappedMiddleRange
