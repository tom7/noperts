module

public import MinimalityExtra.SweepInThePentagon
public import MinimalityExtra.DirectedCorners

/-!
# A test of the shape from two extreme metrics, for the type of the Septopert with one wrong sign

The solid and the letters are as in `MinimalityExtra.SweepInThePentagon.oneWrong`. The condition on the height of `x (3 + j)` in the view `V`, and the
one on the height at the directed corner, are replaced by inequalities between numbers that depend only on the coordinates `q`.

- `tip_quotient_lt`, `share_pos`: the bound `m` for the two quotients is small compared with the piercing numbers.
- `interpolate`: the sum of the rows that do not contain the product of the two sliding edges.
- `two_extremes`: the certificate, in shifted letters.
- `two_extremes_gram`: the same in the products of the edges at the tip.
- `face_at`: the signs of the face with one vertex next to the tip.
- `twoExtremeMetrics`: the theorem.
- an example.

Why: a height in the view `V` is linear in the products of the edges at the tip. The altitudes and the views through two piercing points bound these
products, and it is enough to check the height at two extreme values.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.TwoExtremeMetrics

open TipPiercing Below AcuteBase OneWrongSign ShearInThePentagon SweepInThePentagon

/-- If `m` is at most the quotient `(r + d - 1) / e`, then it is smaller than `d / (r + e - 1)`. -/
theorem tip_quotient_lt {r d e m : ℝ} (e0 : 0 < e) (r1 : r < 1) (re : 1 < r + e) (R : 0 < r + d + e - 1) (le : m * e ≤ r + d - 1) :
    m * (r + e - 1) < d := by
  refine lt_of_mul_lt_mul_right (a := e) ?_ e0.le
  have h1 := mul_le_mul_of_nonneg_right le (show 0 ≤ r + e - 1 by linarith only [re])
  have h2 := mul_pos (sub_pos.2 r1) R
  linarith only [h1, h2]

example : (1 / 4 : ℝ) * (3 / 4 + 3 / 4 - 1) < 1 / 2 :=
  tip_quotient_lt (e := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- With the piercing numbers `i`, `j`, `k`, the number `j - k * m` is positive. -/
theorem share_pos {i j k m : ℝ} (i0 : 0 < i) (sum : i + j + k ≤ 1) (m0 : 0 ≤ m) (hj : m * (1 - j) < j) : 0 < j - k * m := by
  have := mul_le_mul_of_nonneg_right (show k ≤ 1 - j by linarith only [sum, i0]) m0
  linarith only [this, hj]

example : (0 : ℝ) < 1 / 3 - 1 / 3 * (1 / 4) :=
  share_pos (i := 1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Three nonnegative values `b`, `f`, `g` of the rows give a nonnegative sum, if the pair `(v, w)` is in the triangle `n * v + s * w ≤ n * m * L`. -/
theorem interpolate {m n s L v w b f g φ ψ : ℝ} (m0 : 0 ≤ m) (n0 : 0 < n) (s0 : 0 < s) (L0 : 0 ≤ L) (v0 : 0 ≤ v) (w0 : 0 ≤ w)
    (tri : n * v + s * w ≤ n * m * L) (b0 : 0 ≤ b) (f0 : 0 ≤ f) (g0 : 0 ≤ g) (hφ : m * φ = f - b) (hψ : m * ψ = s / n * (g - b)) :
    0 ≤ L * b + v * φ + w * ψ := by
  rcases m0.lt_or_eq with m1 | m1
  · have t : v + s / n * w ≤ m * L := by
      refine le_of_mul_le_mul_left ?_ n0
      have e : n * (v + s / n * w) = n * v + s * w := by field_simp
      linarith only [e, tri]
    refine nonneg_of_mul_nonneg_right (a := m) ?_ m1
    have e : m * (L * b + v * φ + w * ψ) = (m * L - (v + s / n * w)) * b + v * f + s / n * w * g := by
      linear_combination v * hφ + w * hψ
    rw [e]
    have k0 : 0 ≤ s / n := (div_pos s0 n0).le
    exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 t) b0) (mul_nonneg v0 f0)) (mul_nonneg (mul_nonneg k0 w0) g0)
  · subst m1
    have z : n * v + s * w ≤ 0 := by linarith only [tri]
    have v1 : v = 0 := by
      refine le_antisymm (nonpos_of_mul_nonpos_right (a := n) ?_ n0) v0
      linarith only [z, mul_nonneg s0.le w0]
    have w1 : w = 0 := by
      refine le_antisymm (nonpos_of_mul_nonpos_right (a := s) ?_ s0) w0
      linarith only [z, mul_nonneg n0.le v0]
    rw [v1, w1, zero_mul, zero_mul, add_zero, add_zero]
    exact mul_nonneg L0 b0

example : (0 : ℝ) ≤ 1 * 1 + 0 * 0 + 0 * 0 :=
  interpolate (m := 0) (n := 1) (s := 1) (f := 1) (g := 1) le_rfl one_pos one_pos zero_le_one le_rfl le_rfl (by norm_num) zero_le_one zero_le_one
    zero_le_one (by norm_num) (by norm_num)

/-- **The certificate.** In `two_extremes_gram` the letters `L`, `v`, `w` of this lemma stand for `L + u`, `v + m * u`, `w + m * u`, and `del`, `eps` are
the slacks of the two views through piercing points. -/
theorem two_extremes {r d g j k m x y z u L v w del eps : ℝ} (r0 : 0 < r) (d0 : 0 ≤ d) (g0 : 0 ≤ g) (j0 : 0 < j) (k0 : 0 < k)
    (n0 : 0 < 1 - j - k) (m0 : 0 ≤ m) (jk : 0 < j - k * m) (small : 0 < r * (j - k * m) - (d + g * m) * (1 - j - k))
    (y0 : 0 ≤ y) (z0 : 0 ≤ z) (u0 : 0 ≤ u) (L0 : 0 ≤ L) (v0 : 0 ≤ v) (w0 : 0 ≤ w)
    (tri : (1 - j - k) * v + (j - k * m) * w ≤ (1 - j - k) * m * L) (del0 : 0 ≤ del) (eps0 : 0 ≤ eps)
    (P0 : 0 < r * L + g * v - (r + d + g * m) * u)
    (T1 : 0 < x * (r + g * m) - y * (d * (1 - j - k - k * m) / j) - z * (m * (r + g * m) + g * (1 + m) * (1 - j - k - k * m) / k))
    (T2 : 0 < x * r - y * ((d + g * m) * (1 - j - k) / (j - k * m))
      - z * (m * ((d + g * m) * (1 - j - k) / (j - k * m)) + g * (1 + m) * (1 - j - k) / k)) :
    0 < x * (r * L + g * v - (r + d + g * m) * u)
      - y * (d * (1 - j - k) / j * L - d * k / j * v + (g + d * k / j) * w - (r + d + g * m) * u - d / j * del)
      - z * (g * (1 - j - k) / k * L + (r + g * (1 - j - k - k) / k) * v + (d + g * j / k) * w
        - ((r + d) * m + g * (1 - k + (1 - 2 * k) * m) / k) * u - g / k * eps) := by
  obtain ⟨n, hn⟩ : ∃ n, n = 1 - j - k := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = r + d + g * m := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (r + d) * m + g * (1 - k + (1 - 2 * k) * m) / k := ⟨_, rfl⟩
  have n0' : 0 < n := hn ▸ n0
  have H0 : 0 < H := by rw [hH]; linarith only [r0, d0, mul_nonneg g0 m0]
  -- the two extreme points
  obtain ⟨P1, hP1⟩ : ∃ P1, P1 = r + g * m := ⟨_, rfl⟩
  obtain ⟨Q1, hQ1⟩ : ∃ Q1, Q1 = d * (n - k * m) / j := ⟨_, rfl⟩
  obtain ⟨H1, hH1⟩ : ∃ H1, H1 = m * P1 + g * (1 + m) * (n - k * m) / k := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ Q2, Q2 = (d + g * m) * n / (j - k * m) := ⟨_, rfl⟩
  obtain ⟨H2, hH2⟩ : ∃ H2, H2 = m * Q2 + g * (1 + m) * n / k := ⟨_, rfl⟩
  rw [← hn, ← hP1, ← hQ1, ← hH1] at T1
  rw [← hn, ← hQ2, ← hH2] at T2
  have P10 : 0 < P1 := by rw [hP1]; linarith only [r0, mul_nonneg g0 m0]
  have Q2r : Q2 < r := by
    rw [hQ2, div_lt_iff₀ jk, hn]; linarith only [small]
  have Q2b : d * n / j ≤ Q2 := by
    rw [hQ2, div_le_div_iff₀ j0 jk]
    have a := mul_nonneg (mul_nonneg n0'.le m0) (add_nonneg (mul_nonneg g0 j0.le) (mul_nonneg d0 k0.le))
    linarith only [a]
  have Q1b : Q1 ≤ d * n / j := by
    rw [hQ1]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ d0) j0.le
    linarith only [mul_nonneg k0.le m0]
  have Q1P : Q1 ≤ P1 := by
    have : r ≤ P1 := by rw [hP1]; linarith only [mul_nonneg g0 m0]
    linarith only [Q1b, Q2b, Q2r, this]
  have Q2P : Q2 ≤ r := Q2r.le
  -- the third quotient of both points
  obtain ⟨M, hM⟩ : ∃ M, M = m + g * (1 + m) * n / (k * r) := ⟨_, rfl⟩
  have gm : 0 ≤ g * (1 + m) := mul_nonneg g0 (by linarith only [m0])
  have eM : M * r = m * r + g * (1 + m) * n / k := by rw [hM]; field_simp
  have H1M : H1 ≤ M * P1 := by
    have e : M * P1 - H1 = g * (1 + m) / (k * r) * (n * (P1 - r) + k * m * r) := by
      rw [hM, hH1]; field_simp; ring
    have a : 0 ≤ M * P1 - H1 := by
      rw [e]
      refine mul_nonneg (div_nonneg gm (mul_pos k0 r0).le) (add_nonneg (mul_nonneg n0'.le ?_) (mul_nonneg (mul_nonneg k0.le m0) r0.le))
      rw [hP1]; linarith only [mul_nonneg g0 m0]
    linarith only [a]
  have H2M : H2 ≤ M * r := by
    rw [eM, hH2]; linarith only [mul_le_mul_of_nonneg_left Q2P m0]
  have MC : M * H ≤ C := by
    have e : C - M * H = g * (1 + m) / (k * r) * (r * (j - k * m) - (d + g * m) * n) := by
      have j' : j = 1 - n - k := by rw [hn]; ring
      rw [hC, hM, hH, j']; field_simp; ring
    have a : 0 ≤ C - M * H := by
      rw [e]
      refine mul_nonneg (div_nonneg gm (mul_pos k0 r0).le) ?_
      rw [hn]; exact small.le
    linarith only [a]
  -- the least multiplier
  obtain ⟨X, hX⟩ : ∃ X, X = max ((y * Q1 + z * H1) / P1) ((y * Q2 + z * H2) / r) := ⟨_, rfl⟩
  have Xx : X < x := by
    rw [hX]
    refine max_lt ?_ ?_
    · rw [div_lt_iff₀ P10]; linarith only [T1]
    · rw [div_lt_iff₀ r0]; linarith only [T2]
  have F1 : 0 ≤ X * P1 - y * Q1 - z * H1 := by
    have a : (y * Q1 + z * H1) / P1 ≤ X := hX ▸ le_max_left _ _
    rw [div_le_iff₀ P10] at a; linarith only [a]
  have F2 : 0 ≤ X * r - y * Q2 - z * H2 := by
    have a : (y * Q2 + z * H2) / r ≤ X := hX ▸ le_max_right _ _
    rw [div_le_iff₀ r0] at a; linarith only [a]
  have Xle : X ≤ y + z * M := by
    rw [hX]
    refine max_le ?_ ?_
    · rw [div_le_iff₀ P10]
      linarith only [mul_le_mul_of_nonneg_left Q1P y0, mul_le_mul_of_nonneg_left H1M z0]
    · rw [div_le_iff₀ r0]
      linarith only [mul_le_mul_of_nonneg_left Q2P y0, mul_le_mul_of_nonneg_left H2M z0]
  have cu : 0 ≤ (y - X) * H + z * C := by
    linarith only [mul_le_mul_of_nonneg_right Xle H0.le, mul_le_mul_of_nonneg_left MC z0]
  -- the base point
  have Fb : 0 ≤ X * r - y * (d * n / j) - z * (g * n / k) := by
    have h1 := mul_le_mul_of_nonneg_left Q2b y0
    have h2 : g * n / k ≤ H2 := by
      rw [hH2]
      have Q20 : 0 ≤ Q2 := le_trans (div_nonneg (mul_nonneg d0 n0'.le) j0.le) Q2b
      have a : g * n / k ≤ g * (1 + m) * n / k := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ n0'.le) k0.le
        linarith only [mul_nonneg g0 m0]
      linarith only [a, mul_nonneg m0 Q20]
    linarith only [F2, h1, mul_le_mul_of_nonneg_left h2 z0]
  have S : 0 ≤ L * (X * r - y * (d * n / j) - z * (g * n / k)) + v * (X * g + y * (d * k / j) - z * (r - g + g * n / k))
      + w * (-(y * (g + d * k / j)) - z * (d + g * j / k)) := by
    refine interpolate (m := m) (n := n) (s := j - k * m) m0 n0' jk L0 v0 w0 (hn ▸ tri) Fb F1 F2 ?_ ?_
    · rw [hH1, hP1, hQ1]; field_simp; ring
    · have sQ : (j - k * m) / n * Q2 = d + g * m := by rw [hQ2]; field_simp [jk.ne']
      have e1 : (j - k * m) / n * (d * n / j) = d - d * k * m / j := by field_simp
      have e2 : (j - k * m) / n * (g * n / k) = g * j / k - g * m := by field_simp
      have e3 : (j - k * m) / n * (g * (1 + m) * n / k) = (1 + m) * (g * j / k - g * m) := by field_simp
      have e : (j - k * m) / n * ((X * r - y * Q2 - z * H2) - (X * r - y * (d * n / j) - z * (g * n / k)))
          = -y * ((j - k * m) / n * Q2 - (j - k * m) / n * (d * n / j))
            - z * (m * ((j - k * m) / n * Q2) + (j - k * m) / n * (g * (1 + m) * n / k) - (j - k * m) / n * (g * n / k)) := by rw [hH2]; ring
      rw [e, sQ, e1, e2, e3]; field_simp; ring
  have key : X * (r * L + g * v - H * u)
      - y * (d * n / j * L - d * k / j * v + (g + d * k / j) * w - H * u - d / j * del)
      - z * (g * n / k * L + (r + g * (n - k) / k) * v + (d + g * j / k) * w - C * u - g / k * eps)
      = (L * (X * r - y * (d * n / j) - z * (g * n / k)) + v * (X * g + y * (d * k / j) - z * (r - g + g * n / k))
        + w * (-(y * (g + d * k / j)) - z * (d + g * j / k))) + u * ((y - X) * H + z * C) + y * (d / j * del) + z * (g / k * eps) := by
    field_simp; ring
  have pos : 0 ≤ u * ((y - X) * H + z * C) + y * (d / j * del) + z * (g / k * eps) :=
    add_nonneg (add_nonneg (mul_nonneg u0 cu) (mul_nonneg y0 (mul_nonneg (div_nonneg d0 j0.le) del0)))
      (mul_nonneg z0 (mul_nonneg (div_nonneg g0 k0.le) eps0))
  rw [← hn, ← hH, ← hC]
  rw [← hH] at P0
  have last := mul_pos (sub_pos.2 Xx) P0
  linarith only [key, S, pos, last]

/-- **The certificate in the products of the edges at the tip.** `L`, `M`, `K` are the squared lengths of `p i`, `p j`, `p k`, and `u`, `v`, `w` are
`-⟪p i, p j⟫`, `-⟪p i, p k⟫`, `-⟪p j, p k⟫`. -/
theorem two_extremes_gram {r d g j k m x y z L M K u v w : ℝ} (r0 : 0 < r) (d0 : 0 ≤ d) (g0 : 0 ≤ g) (j0 : 0 < j) (k0 : 0 < k)
    (n0 : 0 < 1 - j - k) (m0 : 0 ≤ m) (jk : 0 < j - k * m) (small : 0 < r * (j - k * m) - (d + g * m) * (1 - j - k))
    (y0 : 0 ≤ y) (z0 : 0 ≤ z) (L0 : 0 < L) (M0 : 0 < M) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (w0 : 0 ≤ w)
    (alt : (M + u) * v + (L + u) * w ≤ m * (L * M - u ^ 2))
    (del0 : 0 ≤ (1 - j - k) * (L + u) - j * (M + u) - k * (v - w))
    (eps0 : 0 ≤ (1 - j - k) * (L + v) - j * (u - w) - k * (v + K))
    (P0 : 0 < r * L - d * u + g * v)
    (T1 : 0 < x * (r + g * m) - y * (d * (1 - j - k - k * m) / j) - z * (m * (r + g * m) + g * (1 + m) * (1 - j - k - k * m) / k))
    (T2 : 0 < x * r - y * ((d + g * m) * (1 - j - k) / (j - k * m))
      - z * (m * ((d + g * m) * (1 - j - k) / (j - k * m)) + g * (1 + m) * (1 - j - k) / k)) :
    0 < x * (r * L - d * u + g * v) - y * (-(r * u) + d * M + g * w) - z * (r * v + d * w + g * K) := by
  have L' : 0 < L + u := by linarith only [L0, u0]
  have M' : 0 < M + u := by linarith only [M0, u0]
  have v' : 0 ≤ v + m * u := add_nonneg v0 (mul_nonneg m0 u0)
  have w' : 0 ≤ w + m * u := add_nonneg w0 (mul_nonneg m0 u0)
  have row : (v + m * u) * (M + u) + (w + m * u) * (L + u) ≤ m * (L + u) * (M + u) := by linarith only [alt]
  have wM : w + m * u ≤ m * (M + u) := by
    refine le_of_mul_le_mul_right (a := L + u) ?_ L'
    linarith only [row, mul_nonneg v' M'.le]
  have kM : (j - k * m) * (M + u) ≤ (1 - j - k) * (L + u) := by
    linarith only [del0, mul_le_mul_of_nonneg_left wM k0.le, mul_nonneg k0.le v']
  have tri : (1 - j - k) * (v + m * u) + (j - k * m) * (w + m * u) ≤ (1 - j - k) * m * (L + u) := by
    refine le_of_mul_le_mul_right (a := M + u) ?_ M'
    linarith only [mul_le_mul_of_nonneg_left row n0.le, mul_le_mul_of_nonneg_right kM w']
  have e0 : r * (L + u) + g * (v + m * u) - (r + d + g * m) * u = r * L - d * u + g * v := by ring
  have key := two_extremes (x := x) (u := u) r0 d0 g0 j0 k0 n0 m0 jk small y0 z0 u0 L'.le v' w' tri del0 eps0 (e0 ▸ P0) T1 T2
  have eQ : d * (1 - j - k) / j * (L + u) - d * k / j * (v + m * u) + (g + d * k / j) * (w + m * u) - (r + d + g * m) * u
      - d / j * ((1 - j - k) * (L + u) - j * (M + u) - k * (v - w)) = -(r * u) + d * M + g * w := by
    field_simp; ring
  have eH : g * (1 - j - k) / k * (L + u) + (r + g * (1 - j - k - k) / k) * (v + m * u) + (d + g * j / k) * (w + m * u)
      - ((r + d) * m + g * (1 - k + (1 - 2 * k) * m) / k) * u - g / k * ((1 - j - k) * (L + v) - j * (u - w) - k * (v + K))
      = r * v + d * w + g * K := by
    field_simp; ring
  rwa [e0, eQ, eH] at key

/-- The face with only `x l` next to the tip: `x (3 + o)` is on it for `o ≠ l`, and `x (3 + l)` and `x o` are behind it. -/
theorem face_at {x : Fin 7 → ℝ³} {G : ℝ³} (l : Fin 3) (hG : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) G) :
    (∀ o, o ≠ l → ⟪G, ![x 3, x 4, x 5] o - x 6⟫ = ⟪G, ![x 0, x 1, x 2] l - x 6⟫) ∧
      ⟪G, ![x 3, x 4, x 5] l - x 6⟫ < ⟪G, ![x 0, x 1, x 2] l - x 6⟫ ∧
      ∀ o, o ≠ l → ⟪G, ![x 0, x 1, x 2] o - x 6⟫ < ⟪G, ![x 0, x 1, x 2] l - x 6⟫ := by
  fin_cases l
  · have h : IsOuterNormal x {0, 4, 5} G := hG
    refine ⟨fun o ho => ?_, less h (i := 0) (j := 3) (by decide) (by decide), fun o ho => ?_⟩ <;> fin_cases o
    exacts [absurd rfl ho, same h (i := 0) (j := 4) (by decide) (by decide), same h (i := 0) (j := 5) (by decide) (by decide),
      absurd rfl ho, less h (i := 0) (j := 1) (by decide) (by decide), less h (i := 0) (j := 2) (by decide) (by decide)]
  · have h : IsOuterNormal x {1, 3, 5} G := hG
    refine ⟨fun o ho => ?_, less h (i := 1) (j := 4) (by decide) (by decide), fun o ho => ?_⟩ <;> fin_cases o
    exacts [same h (i := 1) (j := 3) (by decide) (by decide), absurd rfl ho, same h (i := 1) (j := 5) (by decide) (by decide),
      less h (i := 1) (j := 0) (by decide) (by decide), absurd rfl ho, less h (i := 1) (j := 2) (by decide) (by decide)]
  · have h : IsOuterNormal x {2, 3, 4} G := hG
    refine ⟨fun o ho => ?_, less h (i := 2) (j := 5) (by decide) (by decide), fun o ho => ?_⟩ <;> fin_cases o
    exacts [same h (i := 2) (j := 3) (by decide) (by decide), same h (i := 2) (j := 4) (by decide) (by decide), absurd rfl ho,
      less h (i := 2) (j := 0) (by decide) (by decide), less h (i := 2) (j := 1) (by decide) (by decide), absurd rfl ho]

/-- **The test from two extreme metrics.** The signs are those of `SweepInThePentagon.oneWrong`. The pairs `P`, `Q`, `H` are the values of the heights
at the two extreme metrics. -/
theorem twoExtremeMetrics (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ)
    (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (B : ∀ i l, i ≠ l → q i l < 1)
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (F G K h : ℝ³)
    (hF : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) F) (hG : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) G)
    (hK : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) K) (hh : IsOuterNormal x {3, 4, 5} h)
    (Fj : 0 < ⟪F, ![x 0, x 1, x 2] j - x 6⟫) (Fk : 0 ≤ ⟪F, ![x 0, x 1, x 2] k - x 6⟫) (Gi : 0 ≤ ⟪G, ![x 0, x 1, x 2] i - x 6⟫)
    (Gk : 0 ≤ ⟪G, ![x 0, x 1, x 2] k - x 6⟫) (Kj : 0 < ⟪K, ![x 0, x 1, x 2] j - x 6⟫) (Ki : ⟪K, ![x 0, x 1, x 2] i - x 6⟫ < 0)
    (Hi : 0 ≤ ⟪h, ![x 0, x 1, x 2] i - x 6⟫)
    (a b c r d e s t n g m : ℝ) (ha : a = q i i) (hb : b = q i j) (hc : c = q i k) (hr : r = q j i) (hd : d = q j j) (he : e = q j k)
    (hs : s = q j j / (∑ l, q j l - 1)) (ht : t = q k k / (∑ l, q k l - 1)) (hn : n = 1 - s - t) (hg : g = 1 - e)
    (hm : m = min ((a + b - 1) / c) ((r + d - 1) / e))
    (P Q H : Fin 2 → ℝ) (hP : P = ![r + g * m, r]) (hQ : Q = ![d * (n - t * m) / s, (d + g * m) * n / (s - t * m)])
    (hH : H = ![m * P 0 + g * (1 + m) * (n - t * m) / t, m * Q 1 + g * (1 + m) * n / t])
    (T : ∀ v, 0 < r * P v - (1 - d) * Q v - e * H v)
    (two : (a + b - 1) / c ≤ (r + d - 1) / e ∨ ∀ v, 0 < (r - a) * P v - (b - d) * Q v - (e - c) * H v) :
    IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  have nine := nine_of_ten faces
  obtain ⟨tt, f, g0, H0⟩ := exists_solid nine hq
  obtain ⟨p, hp⟩ : ∃ p : Fin 3 → ℝ³, p = fun l => ![x 0, x 1, x 2] l - x 6 := ⟨_, rfl⟩
  have hp' : ∀ l, p l = ![x 0, x 1, x 2] l - x 6 := fun l => by rw [hp]
  -- the altitudes
  have alt1 := row_altitude x q faces hq B hN i j k hij hjk hik p hp' G hG (hp' i ▸ Gi) _ _ _ _ _ rfl rfl rfl rfl rfl
  have alt2 := row_altitude x q faces hq B hN j i k hij.symm hik hjk p hp' F hF (hp' j ▸ Fj.le) _ _ _ _ _ rfl rfl rfl rfl rfl
  have alt3 := row_altitude x q faces hq B hN j k i hjk hik.symm hij.symm p hp' K hK (hp' j ▸ Kj.le) _ _ _ _ _ rfl rfl rfl rfl rfl
  have P0 := heightAtADirectedCornerOfSolidThatIsNotLocallyRupert x q faces hq B hN k i j hik.symm hij hjk.symm
  -- the two views through piercing points
  have del := viewThroughTwoPiercingPointsForCoordinatesBelowOne x q (fun l => ∑ m, q l m - 1) (fun l => q l l / (∑ m, q l m - 1)) nine hq
    (fun _ => rfl) (fun _ => rfl) B hN j k i hjk hik.symm hij.symm _ rfl
  have eps := viewThroughTwoPiercingPointsForCoordinatesBelowOne x q (fun l => ∑ m, q l m - 1) (fun l => q l l / (∑ m, q l m - 1)) nine hq
    (fun _ => rfl) (fun _ => rfl) B hN k j i hjk.symm hij.symm hik.symm _ rfl
  -- the numbers
  have re : 1 < q j i + q j k := by
    have : 1 < q j k + q j i := Cap.one (H0.perm hjk hik.symm hij.symm).toCap (not_perm hjk hik.symm hij.symm hN)
    linarith only [this]
  have S := MinimalityExtra.Below.sum_le H0.toCap (not_opens hN)
  rw [RightAngledTipBounds.sum_three (fun l => q l l / (∑ m, q l m - 1)) hij hjk hik] at S
  have N := H0.nums
  have ci : 0 < q i i / (∑ l, q i l - 1) := div_pos (N.pos i i) (N.height i)
  have s0 : 0 < s := hs ▸ div_pos (N.pos j j) (N.height j)
  have t0 : 0 < t := ht ▸ div_pos (N.pos k k) (N.height k)
  have sum : q i i / (∑ l, q i l - 1) + s + t ≤ 1 := by rw [hs, ht]; exact S
  have n0 : 0 < 1 - s - t := by linarith only [sum, ci]
  have Rj : ∑ l, q j l - 1 = r + d + e - 1 := by rw [sum_three' _ hij hjk hik, hr, hd, he]
  have R0 : 0 < r + d + e - 1 := Rj ▸ N.height j
  have hsd : s = d / (r + d + e - 1) := by rw [hs, Rj, hd]
  have a0 : 0 < a := ha ▸ N.pos i i
  have b0 : 0 < b := hb ▸ N.pos i j
  have c0 : 0 < c := hc ▸ N.pos i k
  have r0 : 0 < r := hr ▸ N.pos j i
  have d0 : 0 < d := hd ▸ N.pos j j
  have e0 : 0 < e := he ▸ N.pos j k
  have b1 : b < 1 := hb ▸ B i j hij
  have c1 : c < 1 := hc ▸ B i k hik
  have r1 : r < 1 := hr ▸ B j i hij.symm
  have e1 : e < 1 := he ▸ B j k hjk
  have g00 : 0 ≤ g := by rw [hg]; linarith only [e1]
  -- the Gram entries
  obtain ⟨L, hL⟩ : ∃ L, L = ⟪p i, p i⟫ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ⟪p j, p j⟫ := ⟨_, rfl⟩
  obtain ⟨KK, hKK⟩ : ∃ KK, KK = ⟪p k, p k⟫ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = -⟪p i, p j⟫ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = -⟪p i, p k⟫ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = -⟪p j, p k⟫ := ⟨_, rfl⟩
  have cji : ⟪p j, p i⟫ = -u := by rw [real_inner_comm, hu, neg_neg]
  have cki : ⟪p k, p i⟫ = -v := by rw [real_inner_comm, hv, neg_neg]
  have ckj : ⟪p k, p j⟫ = -w := by rw [real_inner_comm, hw, neg_neg]
  have cij : ⟪p i, p j⟫ = -u := by rw [hu, neg_neg]
  have cik : ⟪p i, p k⟫ = -v := by rw [hv, neg_neg]
  have cjk : ⟪p j, p k⟫ = -w := by rw [hw, neg_neg]
  simp only [← hL, ← hM, cij, cik, cjk, cji, neg_neg] at alt1 alt2 alt3
  obtain ⟨alt1, D, L0, M0, u0, v0, w0⟩ := alt1
  have alt2 := alt2.1
  have m00 : 0 ≤ m := by
    have h1 : 0 ≤ a + b - 1 := by
      refine nonneg_of_mul_nonneg_left (b := L * M - u ^ 2) ?_ D
      rw [ha, hb]
      have := mul_nonneg (N.pos i k).le (add_nonneg (mul_nonneg (add_nonneg M0.le u0) v0) (mul_nonneg (add_nonneg L0.le u0) w0))
      linarith only [alt1, this]
    have h2 : 0 ≤ r + d - 1 := by
      refine nonneg_of_mul_nonneg_left (b := L * M - u ^ 2) ?_ D
      rw [hr, hd]
      have := mul_nonneg (N.pos j k).le (add_nonneg (mul_nonneg (add_nonneg L0.le u0) w0) (mul_nonneg (add_nonneg M0.le u0) v0))
      linarith only [alt2.trans_eq (show _ = (q j j + q j i - 1) * (L * M - u ^ 2) - q j k * ((L + u) * w + (M + u) * v) by ring), this]
    rw [hm]; exact le_min (div_nonneg h1 c0.le) (div_nonneg h2 e0.le)
  have mc : m * c ≤ a + b - 1 := (le_div_iff₀ c0).1 (hm ▸ min_le_left _ _)
  have me : m * e ≤ r + d - 1 := (le_div_iff₀ e0).1 (hm ▸ min_le_right _ _)
  have alt : (M + u) * v + (L + u) * w ≤ m * (L * M - u ^ 2) := by
    rcases min_choice ((a + b - 1) / c) ((r + d - 1) / e) with k1 | k1
    · rw [hm, k1, div_mul_eq_mul_div, le_div_iff₀ c0, ha, hb, hc]; linarith only [alt1]
    · rw [hm, k1, div_mul_eq_mul_div, le_div_iff₀ e0, hr, hd, he]; linarith only [alt2]
  have jk : 0 < s - t * m := by
    refine share_pos ci sum m00 ?_
    have k1 := tip_quotient_lt e0 r1 (hr ▸ he ▸ re) R0 me
    have e2 : 1 - s = (r + e - 1) / (r + d + e - 1) := by rw [hsd]; field_simp; ring
    rw [e2, hsd, ← mul_div_assoc]
    exact div_lt_div_of_pos_right k1 R0
  have small : 0 < r * (s - t * m) - (d + g * m) * (1 - s - t) := by
    have e2 : r * (s - t * m) - (d + g * m) * (1 - s - t) = (g + t * (r + d + e - 1)) * (s - (1 - s) * m) := by
      have e3 : s * (r + d + e - 1) = d := by rw [hsd, div_mul_cancel₀ _ R0.ne']
      rw [hg]; linear_combination (1 - t - t * m) * e3
    rw [e2]
    refine mul_pos (add_pos_of_nonneg_of_pos g00 (mul_pos t0 R0)) (sub_pos.2 ?_)
    have k1 := tip_quotient_lt e0 r1 (hr ▸ he ▸ re) R0 me
    have e3 : 1 - s = (r + e - 1) / (r + d + e - 1) := by rw [hsd]; field_simp; ring
    rw [e3, hsd, div_mul_eq_mul_div, mul_comm]
    exact div_lt_div_of_pos_right k1 R0
  have del0 : 0 ≤ (1 - s - t) * (L + u) - s * (M + u) - t * (v - w) := by
    simp only [← hp', ← hs, ← ht] at del
    simp only [inner_add_right, real_inner_smul_right, ← hM, cji, cjk, cik, cij, ← hL] at del
    linear_combination del
  have eps0 : 0 ≤ (1 - s - t) * (L + v) - s * (u - w) - t * (v + KK) := by
    simp only [← hp', ← hs, ← ht] at eps
    simp only [inner_add_right, real_inner_smul_right, ← hKK, cki, ckj, cik, cij, ← hL] at eps
    linear_combination eps
  -- the heights in the view `V`
  obtain ⟨V, hV⟩ : ∃ V, V = ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k := ⟨_, rfl⟩
  have hX : ![x 3, x 4, x 5] i - x 6 = a • p i + b • p j + c • p k := by rw [hq i, sum_three' _ hij hjk hik, ha, hb, hc]; simp only [hp']
  have hY : ![x 3, x 4, x 5] j - x 6 = r • p i + d • p j + e • p k := by rw [hq j, sum_three' _ hij hjk hik, hr, hd, he]; simp only [hp']
  have VY : V = r • p i + d • p j + (e - 1) • p k := by
    rw [hV, ← sub_sub_sub_cancel_right (![x 3, x 4, x 5] j) (![x 0, x 1, x 2] k) (x 6), hY, ← hp']; module
  have PV : ⟪p i, V⟫ = r * L - d * u + g * v := by
    rw [VY, hg]; simp only [inner_add_right, real_inner_smul_right, ← hL, cij, cik]; ring
  have QV : ⟪p j, V⟫ = -(r * u) + d * M + g * w := by
    rw [VY, hg]; simp only [inner_add_right, real_inner_smul_right, ← hM, cji, cjk]; ring
  have RV : ⟪p k, V⟫ = -(r * v + d * w + g * KK) := by
    rw [VY, hg]; simp only [inner_add_right, real_inner_smul_right, ← hKK, cki, ckj]; ring
  have P0' : 0 < r * L - d * u + g * v := by rw [← PV, hV, hp']; exact P0
  have cert : ∀ X y z : ℝ, 0 ≤ y → 0 ≤ z → (∀ v, 0 < X * P v - y * Q v - z * H v) →
      0 < X * ⟪p i, V⟫ - y * ⟪p j, V⟫ + z * ⟪p k, V⟫ := by
    intro X y z y0 z0 hT
    have T1 := hT 0
    have T2 := hT 1
    simp only [hH, hP, hQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hn] at T1 T2
    have key := two_extremes_gram (x := X) (K := KK) r0 d0.le g00 s0 t0 n0 m00 jk small y0 z0 L0 M0 u0 v0 w0 alt del0 eps0 P0' T1 T2
    rw [PV, QV, RV]; linarith only [key]
  -- the faces next to `x 3` and `x 4`
  have Gj : 0 < ⟪G, p j⟫ := by
    rw [hp']; exact (MinimalityExtra.Below.exists_solid_with nine hq j hG).1
  have d1 : d < 1 := by
    have h3 := (face_at j hG).2.1
    rw [hY, ← hp'] at h3
    simp only [inner_add_right, real_inner_smul_right] at h3
    refine lt_of_mul_lt_mul_right (a := ⟪G, p j⟫) ?_ Gj.le
    linarith only [h3, mul_nonneg r0.le (hp' i ▸ Gi : 0 ≤ ⟪G, p i⟫), mul_nonneg e0.le (hp' k ▸ Gk : 0 ≤ ⟪G, p k⟫)]
  have de : 1 ≤ q j j + q j k := by
    obtain ⟨alt3, D3, M3, K3, w3, -, -⟩ := alt3
    rw [cki, neg_neg] at alt3
    refine sub_nonneg.1 (nonneg_of_mul_nonneg_left (le_trans ?_ (sub_nonneg.1 alt3)) D3)
    exact mul_nonneg (N.pos j i).le (add_nonneg (mul_nonneg (add_nonneg K3.le w3) u0) (mul_nonneg (add_nonneg M3.le w3) v0))
  have T1 : 0 < ⟪![x 3, x 4, x 5] j - ![x 0, x 1, x 2] j, V⟫ := by
    have k1 := cert r (1 - d) e (by linarith only [d1]) e0.le T
    have e2 : ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] j = r • p i - (1 - d) • p j + e • p k := by
      rw [← sub_sub_sub_cancel_right (![x 3, x 4, x 5] j) (![x 0, x 1, x 2] j) (x 6), hY, ← hp']; module
    rw [e2]; simpa only [inner_add_left, inner_sub_left, real_inner_smul_left] using k1
  by_cases easy : ⟪![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j, V⟫ ≤ 0 ∨ (q i i + q i j - 1) / q i k ≤ (q j i + q j j - 1) / q j k
  · exact hN (oneWrong x q faces hq B i j k hij hjk hik de F G K h hF hG hK hh Fj Fk Gi Gk Kj Ki Hi V hV easy T1)
  rw [not_or] at easy
  obtain ⟨S1, S2⟩ := easy
  have A := two.resolve_left (by rwa [ha, hb, hc, hr, hd, he])
  -- the signs of `b - d` and `e - c`
  obtain ⟨br, -, -⟩ := excess_signs (H0.perm hij hjk hik).toCap
  change q i i * q j j < q i j * q j i at br
  rw [← ha, ← hb, ← hr, ← hd] at br
  have D0 : 0 < b * r - a * d := sub_pos.2 br
  have Kk : 0 < ⟪K, p k⟫ := by
    rw [hp']; exact (MinimalityExtra.Below.exists_solid_with nine hq k hK).1
  have Xj := (face_at j hG).1 i hij
  have Yj := (face_at j hG).2.1
  have Rj' := (face_at j hG).2.2 k hjk.symm
  have Xk := (face_at k hK).1 i hik
  have Yk := (face_at k hK).1 j hjk
  have Qk := (face_at k hK).2.2 j hjk
  rw [hX, ← hp'] at Xj Xk
  rw [hY, ← hp'] at Yj Yk
  rw [← hp', ← hp'] at Rj' Qk
  simp only [inner_add_right, real_inner_smul_right] at Xj Yj Xk Yk
  -- the products of the two normals, divided by the one at the own edge
  obtain ⟨gi, hgi⟩ : ∃ z, z = ⟪G, p i⟫ / ⟪G, p j⟫ := ⟨_, rfl⟩
  obtain ⟨gk, hgk⟩ : ∃ z, z = ⟪G, p k⟫ / ⟪G, p j⟫ := ⟨_, rfl⟩
  obtain ⟨ki, hki⟩ : ∃ z, z = ⟪K, p i⟫ / ⟪K, p k⟫ := ⟨_, rfl⟩
  obtain ⟨kj, hkj⟩ : ∃ z, z = ⟪K, p j⟫ / ⟪K, p k⟫ := ⟨_, rfl⟩
  have gi0 : 0 ≤ gi := hgi ▸ div_nonneg (hp' i ▸ Gi) Gj.le
  have gk0 : 0 ≤ gk := hgk ▸ div_nonneg (hp' k ▸ Gk) Gj.le
  have gk1 : gk < 1 := by rw [hgk, div_lt_one Gj]; exact Rj'
  have ki0 : ki < 0 := hki ▸ div_neg_of_neg_of_pos (hp' i ▸ Ki) Kk
  have kj1 : kj < 1 := by rw [hkj, div_lt_one Kk]; exact Qk
  have Gi' : ⟪G, p i⟫ = gi * ⟪G, p j⟫ := by rw [hgi, div_mul_cancel₀ _ Gj.ne']
  have Gk' : ⟪G, p k⟫ = gk * ⟪G, p j⟫ := by rw [hgk, div_mul_cancel₀ _ Gj.ne']
  have Ki' : ⟪K, p i⟫ = ki * ⟪K, p k⟫ := by rw [hki, div_mul_cancel₀ _ Kk.ne']
  have Kj' : ⟪K, p j⟫ = kj * ⟪K, p k⟫ := by rw [hkj, div_mul_cancel₀ _ Kk.ne']
  have eXj : a * gi + b + c * gk = 1 := by
    refine mul_right_cancel₀ Gj.ne' ?_
    rw [Gi', Gk'] at Xj; linear_combination Xj
  have eYj : r * gi + d + e * gk < 1 := by
    refine lt_of_mul_lt_mul_right (a := ⟪G, p j⟫) ?_ Gj.le
    rw [Gi', Gk'] at Yj; linarith only [Yj]
  have eXk : a * ki + b * kj + c = 1 := by
    refine mul_right_cancel₀ Kk.ne' ?_
    rw [Ki', Kj'] at Xk; linear_combination Xk
  have eYk : r * ki + d * kj + e = 1 := by
    refine mul_right_cancel₀ Kk.ne' ?_
    rw [Ki', Kj'] at Yk; linear_combination Yk
  have S2' : b * (1 - e) < d * (1 - c) := by
    have z : ki * (b * r - a * d) = b * (1 - e) - d * (1 - c) := by linear_combination b * eYk - d * eXk
    linarith only [z, mul_neg_of_neg_of_pos ki0 D0]
  have db : d < b := by
    by_contra k0
    have k0 := not_lt.1 k0
    have h5 : b * (r * gi + d + e * gk) < b := by simpa using mul_lt_mul_of_pos_left eYj b0
    have h2 : d * (a * gi + b + c * gk) = d := by rw [eXj, mul_one]
    have h6 : 0 < gk * (d * c - b * e) - (d - b) := by linarith only [h5, h2, mul_nonneg gi0 D0.le]
    have h7 : 0 < d * c - b * e := by
      refine pos_of_mul_pos_right (a := gk) ?_ gk0
      linarith only [h6, k0]
    linarith only [mul_le_mul_of_nonneg_right gk1.le h7.le, h6, S2']
  have ce : c < e := by
    have := mul_lt_mul_of_pos_right db (sub_pos.2 e1)
    refine sub_pos.1 (pos_of_mul_pos_right (a := d) ?_ d0.le)
    linarith only [this, S2']
  have XY : 0 < ⟪![x 3, x 4, x 5] j - ![x 3, x 4, x 5] i, V⟫ := by
    have k1 := cert (r - a) (b - d) (e - c) (sub_nonneg.2 db.le) (sub_nonneg.2 ce.le) A
    have e2 : ![x 3, x 4, x 5] j - ![x 3, x 4, x 5] i = (r - a) • p i - (b - d) • p j + (e - c) • p k := by
      rw [← sub_sub_sub_cancel_right (![x 3, x 4, x 5] j) (![x 3, x 4, x 5] i) (x 6), hY, hX]; module
    rw [e2]; simpa only [inner_add_left, inner_sub_left, real_inner_smul_left] using k1
  have guard : 0 < ⟪G, V⟫ := by
    rw [hV, ← sub_sub_sub_cancel_right (![x 3, x 4, x 5] j) (![x 0, x 1, x 2] k) (x 6), hY, ← hp']
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, Gi', Gk']
    have z : 0 < r * gi + d + (e - 1) * gk := by
      have h1 := mul_nonneg r0.le gi0
      have h2 := mul_pos (sub_pos.2 e1) (sub_pos.2 gk1)
      have h3 : 1 - e ≤ d := by rw [hd, he]; linarith only [de]
      linarith only [h1, h2, h3]
    have := mul_pos z Gj
    linarith only [this]
  refine hN (locallyRupertForAViewAtADirectedCorner x q faces hq B j k i hjk hij.symm hik.symm G hG V hV guard ?_ ?_)
  · rw [inner_sub_left] at S1
    have S1 := not_le.1 S1
    linarith only [S1, inner_sub_left (𝕜 := ℝ) (![x 3, x 4, x 5] i) (x 6) V, inner_sub_left (𝕜 := ℝ) (![x 0, x 1, x 2] j) (x 6) V]
  · rw [inner_sub_left] at XY ⊢
    rw [inner_sub_left]; linarith only [XY]

/-! ## An example -/

/-- The hypotheses of `twoExtremeMetrics` are satisfied by `SweepInThePentagon.sweepExample`, with `i = 2`, `j = 1`, `k = 0`. -/
example : IsLocallyRupert (Finset.univ.image sweepExample) := by
  have faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal sweepExample s m := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨_, sweepExample_face0⟩, ⟨_, sweepExample_face1⟩, ⟨_, sweepExample_face2⟩, ⟨_, sweepExample_face3⟩, ⟨_, sweepExample_face4⟩,
      ⟨_, sweepExample_face5⟩, ⟨_, sweepExample_face6⟩, ⟨_, sweepExample_face7⟩, ⟨_, sweepExample_face8⟩, ⟨_, sweepExample_face9⟩]
  have hq : ∀ i, ![sweepExample 3, sweepExample 4, sweepExample 5] i - sweepExample 6 =
      ∑ j, sweepExampleQ i j • (![sweepExample 0, sweepExample 1, sweepExample 2] j - sweepExample 6) := fun i => by
    ext k
    fin_cases i <;> fin_cases k <;> simp [sweepExample, sweepExampleQ, Fin.sum_univ_three] <;> norm_num
  have B : ∀ i l : Fin 3, i ≠ l → sweepExampleQ i l < 1 := fun i l h => by
    fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | (simp [sweepExampleQ]; norm_num)
  refine twoExtremeMetrics sweepExample sweepExampleQ faces hq B 2 1 0 (by decide) (by decide) (by decide)
    !₂[1823/346864, 20239/9885624, 2845091/31069104] !₂[139/27380, 27519/260110, 68737/5722420]
    !₂[1/14, 261831/7601083, -19301/2171738] !₂[41490/4520999, 8529180/85898981, 2301210/134984113]
    sweepExample_face8 sweepExample_face7 sweepExample_face6 sweepExample_face9 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl _ _ _ rfl rfl rfl ?_ (Or.inl ?_)
  iterate 7
    simp [sweepExample, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  · rw [Fin.forall_fin_two]
    norm_num [sweepExampleQ, Fin.sum_univ_three, min_def]
  · norm_num [sweepExampleQ]

end MinimalityExtra.TwoExtremeMetrics
