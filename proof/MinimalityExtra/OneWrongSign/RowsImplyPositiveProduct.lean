module

public import MinimalityExtra.OneWrongSign.TipAlternative
public import MinimalityExtra.OneWrongSign.AltitudeGuardFails

/-!
# From the rows of the solid to the rows of `MinimalityExtra.WrongSign.target_pos`

The rows of `x, b, c`, `d, y, f`, `g, l, z` are the coordinates of the vertices `X, Y, Z` in the basis `P, Q, R` of the edges at the tip.
`A, B, C` are the squared lengths of `P, Q, R`, and `-s, -u, -w` the products `P Q`, `P R`, `Q R`. The normals of the faces with only `Q` and only `R`
of the three have the products `σ, 1, ν` and `e, -v, 1` with `P, Q, R`. So `-v` is the number with the wrong sign.

- `Rows`: what a solid that is not locally Rupert satisfies.
- `Rows.pos_of_guard_fails`: if `B + w ≤ v (C + w)`, then `X - R` and `Z - Q` have a positive product.
- `Rows.pos_of_guard`: if `v (C + w) < B + w` and the products of `X - R`, `Y - P` and of `Y - P`, `Z - Q` are not positive, then
  `X - R` and `Z - Q` have a positive product.
-/

@[expose] public section

namespace MinimalityExtra.WrongSign.LinkR

/-- The rows. `RP`, `RQ`, `QP`, `PQ` come from views through two piercing points, `yPQ`, `xPQ`, `zQR`, `xPR`, `yQR` from altitudes. -/
structure Rows (x b c d y f g l z σ ν e v A B C s u w : ℝ) : Prop where
  x0 : 0 < x
  b0 : 0 < b
  c0 : 0 < c
  d0 : 0 < d
  y0 : 0 < y
  f0 : 0 < f
  g0 : 0 < g
  z0 : 0 < z
  c1 : c < 1
  d1 : d < 1
  l1 : l < 1
  I0 : 0 < x + b + c - 1
  J0 : 0 < d + y + f - 1
  K0 : 0 < g + l + z - 1
  sum : x / (x + b + c - 1) + y / (d + y + f - 1) + z / (g + l + z - 1) ≤ 1
  cross : x * y < b * d
  njX : x * σ + b + c * ν = 1
  njZ : g * σ + l + z * ν = 1
  nkX : x * e - b * v + c = 1
  nkY : d * e - y * v + f = 1
  σ0 : 0 ≤ σ
  ν0 : 0 ≤ ν
  ν1 : ν < 1
  v0 : 0 ≤ v
  e1 : e < 1
  A0 : 0 < A
  B0 : 0 < B
  C0 : 0 < C
  s0 : 0 ≤ s
  u0 : 0 ≤ u
  uw : u ≤ w
  RP : 0 ≤ (1 - y / (d + y + f - 1) - z / (g + l + z - 1)) * A - y / (d + y + f - 1) * s
    + (1 - y / (d + y + f - 1) - z / (g + l + z - 1) - z / (g + l + z - 1)) * u + y / (d + y + f - 1) * w - z / (g + l + z - 1) * C
  RQ : 0 ≤ (1 - x / (x + b + c - 1) - z / (g + l + z - 1)) * B - x / (x + b + c - 1) * s
    + (1 - x / (x + b + c - 1) - z / (g + l + z - 1) - z / (g + l + z - 1)) * w + x / (x + b + c - 1) * u - z / (g + l + z - 1) * C
  QP : 0 ≤ (1 - z / (g + l + z - 1) - y / (d + y + f - 1)) * A - z / (g + l + z - 1) * u
    + (1 - z / (g + l + z - 1) - y / (d + y + f - 1) - y / (d + y + f - 1)) * s + z / (g + l + z - 1) * w - y / (d + y + f - 1) * B
  PQ : 0 ≤ (1 - z / (g + l + z - 1) - x / (x + b + c - 1)) * B - z / (g + l + z - 1) * w
    + (1 - z / (g + l + z - 1) - x / (x + b + c - 1) - x / (x + b + c - 1)) * s + z / (g + l + z - 1) * u - x / (x + b + c - 1) * A
  detPQ : 0 < A * B - s ^ 2
  detPR : 0 < A * C - u ^ 2
  detQR : 0 < B * C - w ^ 2
  yPQ : f * ((B + s) * u + (A + s) * w) ≤ (d + y - 1) * (A * B - s ^ 2)
  xPQ : c * ((B + s) * u + (A + s) * w) ≤ (x + b - 1) * (A * B - s ^ 2)
  zQR : g * ((C + w) * s + (B + w) * u) ≤ (z + l - 1) * (B * C - w ^ 2)
  xPR : b * ((C + u) * s + (A + u) * w) ≤ (x + c - 1) * (A * C - u ^ 2)
  yQR : v * (C + w) < B + w → d * ((C + w) * s + (B + w) * u) ≤ (y + f - 1) * (B * C - w ^ 2)
  ang : σ * w ≤ u
  tip : (1 - c) * ν ≤ x * σ → 0 ≤ x * (x * A + (1 - b) * s - c * u) - (1 - c) * (-(x * u) + (1 - b) * w + c * C)

variable {x b c d y f g l z σ ν e v A B C s u w : ℝ}

/-- The rows for a multiple of the metric. -/
theorem Rows.scale (R : Rows x b c d y f g l z σ ν e v A B C s u w) {k : ℝ} (hk : 0 < k) :
    Rows x b c d y f g l z σ ν e v (k * A) (k * B) (k * C) (k * s) (k * u) (k * w) := by
  have k2 : 0 < k ^ 2 := by positivity
  have h1 : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ k * t := fun h => mul_nonneg hk.le h
  refine { R with
    A0 := mul_pos hk R.A0
    B0 := mul_pos hk R.B0
    C0 := mul_pos hk R.C0
    s0 := h1 R.s0
    u0 := h1 R.u0
    uw := mul_le_mul_of_nonneg_left R.uw hk.le
    RP := (h1 R.RP).trans_eq (by ring)
    RQ := (h1 R.RQ).trans_eq (by ring)
    QP := (h1 R.QP).trans_eq (by ring)
    PQ := (h1 R.PQ).trans_eq (by ring)
    detPQ := (mul_pos k2 R.detPQ).trans_eq (by ring)
    detPR := (mul_pos k2 R.detPR).trans_eq (by ring)
    detQR := (mul_pos k2 R.detQR).trans_eq (by ring)
    yPQ := ?_
    xPQ := ?_
    zQR := ?_
    xPR := ?_
    yQR := fun h => ?_
    ang := ?_
    tip := fun h => (h1 (R.tip h)).trans_eq (by ring) }
  · have := mul_le_mul_of_nonneg_left R.yPQ k2.le; linarith
  · have := mul_le_mul_of_nonneg_left R.xPQ k2.le; linarith
  · have := mul_le_mul_of_nonneg_left R.zQR k2.le; linarith
  · have := mul_le_mul_of_nonneg_left R.xPR k2.le; linarith
  · have h' : v * (C + w) < B + w := lt_of_mul_lt_mul_left (a := k) (by linarith) hk.le
    have := mul_le_mul_of_nonneg_left (R.yQR h') k2.le; linarith
  · have := mul_le_mul_of_nonneg_left R.ang hk.le; linarith

/-- The reduced letters. -/
structure Letters (x b c d y f g l z p q r D H α : ℝ) : Prop where
  p0 : 0 < p
  q0 : 0 < q
  r0 : 0 < r
  hp : p * (x + b + c - 1) = x
  hq : q * (d + y + f - 1) = y
  hr : r * (g + l + z - 1) = z
  hD : D * (g + l + z - 1) = z + l - 1
  hH : H * (g + l + z - 1) = 1 - l
  hα : α * x = 1 - c
  DH : D + H = r
  α0 : 0 < α
  Z : p + q + r ≤ 1
  D0 : 0 ≤ D
  H0 : 0 ≤ H
  /-- `b = β x` with `p β = 1 - p + p α`. -/
  hβ : p * b = (1 - p + p * α) * x

theorem Rows.w0 (R : Rows x b c d y f g l z σ ν e v A B C s u w) : 0 ≤ w := R.u0.trans R.uw

theorem Rows.letters (R : Rows x b c d y f g l z σ ν e v A B C s u w) :
    ∃ D H α, Letters x b c d y f g l z (x / (x + b + c - 1)) (y / (d + y + f - 1)) (z / (g + l + z - 1)) D H α := by
  have zl : 0 ≤ z + l - 1 := by
    refine nonneg_of_mul_nonneg_left (b := B * C - w ^ 2) (le_trans ?_ R.zQR) R.detQR
    have := R.g0; have := R.C0; have := R.B0; have := R.s0; have := R.u0; have := R.w0
    positivity
  have I := R.I0.ne'
  have K := R.K0.ne'
  have x0 := R.x0.ne'
  refine ⟨(z + l - 1) / (g + l + z - 1), (1 - l) / (g + l + z - 1), (1 - c) / x, div_pos R.x0 R.I0, div_pos R.y0 R.J0, div_pos R.z0 R.K0,
    div_mul_cancel₀ _ I, div_mul_cancel₀ _ R.J0.ne', div_mul_cancel₀ _ K, div_mul_cancel₀ _ K, div_mul_cancel₀ _ K, div_mul_cancel₀ _ x0, ?_,
    div_pos (sub_pos.2 R.c1) R.x0, R.sum, div_nonneg zl R.K0.le, div_nonneg (sub_pos.2 R.l1).le R.K0.le, ?_⟩
  · rw [← add_div]; congr 1; ring
  · field_simp; ring

/-- `α < 1`, and the inequality `G` if the guard fails. -/
theorem shape_G {p α : ℝ} (hp : 0 < p) (hx : 0 < x) (hb : 0 < b) (hα : α * x = 1 - c) (hβ : p * b = (1 - p + p * α) * x)
    (nkX : x * e - b * v + c = 1) (v0 : 0 ≤ v) (e1 : e < 1) : α < 1 ∧ (1 - p + p * α) * v < p * (1 - α) := by
  have h1 : b * v < (1 - α) * x := by
    have := mul_lt_mul_of_pos_left e1 hx
    linarith
  constructor
  · have : 0 < (1 - α) * x := (mul_nonneg hb.le v0).trans_lt h1
    linarith [(pos_iff_pos_of_mul_pos this).2 hx]
  · have h2 := mul_lt_mul_of_pos_left h1 hp
    refine lt_of_mul_lt_mul_right (a := x) ?_ hx.le
    calc (1 - p + p * α) * v * x = p * (b * v) := by linear_combination (-v) * hβ
      _ < _ := h2
      _ = _ := by ring

/-- `(1 - q) NN ≤ q S`. -/
theorem wq_row {q N S : ℝ} (hJ : 0 < d + y + f - 1) (hq : q * (d + y + f - 1) = y) (d1 : d < 1) (N0 : 0 ≤ N) (S0 : 0 < S)
    (h : f * N ≤ (d + y - 1) * S) : (1 - q) * N ≤ q * S := by
  refine le_of_mul_le_mul_left ?_ hJ
  have h1 := mul_nonneg (sub_nonneg.2 d1.le) N0
  have h2 := mul_nonneg (sub_nonneg.2 d1.le) S0.le
  have e1 : (d + y + f - 1) * ((1 - q) * N) = (d + f - 1) * N := by linear_combination (-N) * hq
  have e2 : (d + y + f - 1) * (q * S) = y * S := by linear_combination S * hq
  rw [e1, e2]; linarith

/-- `s ≤ D M`. -/
theorem sDM {D K M : ℝ} (hK : 0 < K) (hD : D * K = z + l - 1) (hg : g = (1 - D) * K) (Cw : 0 < C + w) (hB : B = M - s) (B0 : 0 < B) (w0 : 0 ≤ w) (g0 : 0 < g) (u0 : 0 ≤ u)
    (dn : 0 ≤ D) (h : g * ((C + w) * s + (B + w) * u) ≤ (z + l - 1) * (B * C - w ^ 2)) : s ≤ D * M := by
  have h1 : g * s * (C + w) ≤ (z + l - 1) * B * (C + w) := by
    have a1 := mul_nonneg g0.le (mul_nonneg (add_nonneg B0.le w0) u0)
    have a2 := mul_nonneg (mul_nonneg dn hK.le) (mul_nonneg w0 (add_nonneg B0.le w0))
    rw [hD] at a2
    linarith
  have h2 := le_of_mul_le_mul_right h1 Cw
  refine le_of_mul_le_mul_right ?_ hK
  rw [← hD, hg, hB] at h2
  linarith

/-- The product of `X - R` and `Z - Q` in the reduced letters. -/
theorem product_eq {p r D H α K L M : ℝ} (hp : p ≠ 0) (hLM : L + M = 1) (hr : r * K = z) (hg : g = (1 - D) * K) (hH : H * K = 1 - l) (DH : D + H = r)
    (hα : α * x = 1 - c) (hβ : p * b = (1 - p + p * α) * x) :
    x * g * (L - s) - b * (1 - l) * (M - s) - (1 - c) * z * C - (b * g - x * (1 - l)) * s - (x * z - (1 - c) * g) * u - (b * z + (1 - c) * (1 - l)) * w
      = x * K * ((1 - r) * L + r * (w - u) + H - ((1 - r) * s + r * w + H * M) / p
        - α * ((1 - r) * s + r * w + H * M - (1 - D) * u + H * w + r * C)) := by
  have hb : b = (1 / p - 1 + α) * x := by field_simp; linear_combination hβ
  rw [← hα, ← hH, ← hr, hg, hb]
  obtain rfl : L = 1 - M := by linarith
  subst DH
  field_simp
  ring

/-- **The product is positive if the guard fails.** The metric is normalized. -/
theorem Rows.guard_fails_normalized (R : Rows x b c d y f g l z σ ν e v A B C s u w) (n : A + B + 2 * s = 1) (hg : B + w ≤ v * (C + w)) :
    0 < x * g * A - b * (1 - l) * B - (1 - c) * z * C - (b * g - x * (1 - l)) * s - (x * z - (1 - c) * g) * u - (b * z + (1 - c) * (1 - l)) * w := by
  obtain ⟨D, H, α, T⟩ := R.letters
  have RP := R.RP
  have QP := R.QP
  revert T RP QP
  generalize x / (x + b + c - 1) = p
  generalize y / (d + y + f - 1) = q
  generalize z / (g + l + z - 1) = r
  intro T RP QP
  have Cw : 0 < C + w := by linarith [R.C0, R.w0]
  have eg : g = (1 - D) * (g + l + z - 1) := by linear_combination T.hD
  obtain ⟨L, hL⟩ : ∃ L, L = A + s := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = B + s := ⟨_, rfl⟩
  have eA : A = L - s := by linarith
  have eB : B = M - s := by linarith
  have L0 : 0 < L := by linarith [R.A0, R.s0]
  have M0 : 0 < M := by linarith [R.B0, R.s0]
  have LM : L + M = 1 := by linarith
  obtain ⟨α1, G⟩ := shape_G T.p0 R.x0 R.b0 T.hα T.hβ R.nkX R.v0 R.e1
  have S : A * B - s ^ 2 = L * M - s := by rw [eA, eB]; linear_combination (-s) * LM
  have wq := wq_row R.J0 T.hq R.d1 (N := M * u + L * w) (S := L * M - s) (add_nonneg (mul_nonneg M0.le R.u0) (mul_nonneg L0.le R.w0)) (S ▸ R.detPQ)
    (by have := R.yPQ; rwa [S, ← hL, ← hM] at this)
  have sD := sDM R.K0 T.hD eg Cw eB R.B0 R.w0 R.g0 R.u0 T.D0 R.zQR
  have G' : (1 - p + p * α) * (M - s + w) < p * (1 - α) * (C + w) := by
    have k : 0 < 1 - p + p * α := by
      have := T.Z; have := T.q0; have := T.r0; have := mul_pos T.p0 T.α0; linarith
    calc _ = (1 - p + p * α) * (B + w) := by rw [eB]
      _ ≤ (1 - p + p * α) * (v * (C + w)) := mul_le_mul_of_nonneg_left hg k.le
      _ = (1 - p + p * α) * v * (C + w) := by ring
      _ < _ := mul_lt_mul_of_pos_right G Cw
  have F := GuardFails.target_pos T.p0 T.q0 T.r0 T.Z T.D0 T.H0 T.DH T.α0.le α1.le L0 M0 LM R.s0 sD R.u0 R.uw
    (by rw [eA, eB] at QP; have : q = q * (L + M) := by rw [LM, mul_one]
        linarith)
    (by rw [eA] at RP; linarith) wq G'
  rw [eA, eB, product_eq T.p0.ne' LM T.hr eg T.hH T.DH T.hα T.hβ]
  exact mul_pos (mul_pos R.x0 R.K0) F

/-- **The row `sD`** if the guard holds. -/
theorem sD_row {q α J M : ℝ} (hJ : 0 < J) (eJ : J = d + y + f - 1) (hq : q * J = y) (hx : 0 < x) (hα : α * x = 1 - c) (α1 : α < 1)
    (nkX : x * e - b * v + c = 1) (nkY : d * e - y * v + f = 1) (v0 : 0 ≤ v) (cross : x * y < b * d) (d0 : 0 < d)
    (Cw : 0 < C + w) (hB : B = M - s) (B0 : 0 < B) (w0 : 0 ≤ w) (u0 : 0 ≤ u) (s0 : 0 ≤ s) (det : 0 < B * C - w ^ 2)
    (h : d * ((C + w) * s + (B + w) * u) ≤ (y + f - 1) * (B * C - w ^ 2)) : (1 - α) * s ≤ (q - α) * M := by
  have M0 : 0 < M := by linarith
  have yf : 0 ≤ y + f - 1 := by
    refine nonneg_of_mul_nonneg_left (b := B * C - w ^ 2) (le_trans ?_ h) det
    exact mul_nonneg d0.le (add_nonneg (mul_nonneg Cw.le s0) (mul_nonneg (add_nonneg B0.le w0) u0))
  have h1 : d * s * (C + w) ≤ (y + f - 1) * B * (C + w) := by
    have a1 := mul_nonneg d0.le (mul_nonneg (add_nonneg B0.le w0) u0)
    have a2 := mul_nonneg yf (mul_nonneg w0 (add_nonneg B0.le w0))
    linarith
  have h2 := le_of_mul_le_mul_right h1 Cw
  have h3 : s * J ≤ (y + f - 1) * M := by rw [eJ]; rw [hB] at h2; linarith
  -- `1 - f - α d = v (b d - x y) / x`
  have h4 : 0 ≤ 1 - f - α * d := by
    refine nonneg_of_mul_nonneg_left (b := x) ?_ hx
    have := mul_nonneg v0 (sub_nonneg.2 cross.le)
    have e1 : (1 - f - α * d) * x = v * (b * d - x * y) := by linear_combination (-x) * nkY + d * nkX - d * hα
    rwa [e1]
  refine le_of_mul_le_mul_right ?_ hJ
  have h5 := mul_le_mul_of_nonneg_left h3 (sub_pos.2 α1).le
  have h6 := mul_nonneg h4 M0.le
  have e2 : (q - α) * M * J = (1 - α) * ((y + f - 1) * M) + (1 - f - α * d) * M := by
    rw [eJ] at hq ⊢; linear_combination M * hq
  rw [e2]; linarith

/-- **The row `X`.** -/
theorem X_row {p I N S : ℝ} (hI : 0 < I) (eI : I = x + b + c - 1) (hp : p * I = x) (njX : x * σ + b + c * ν = 1) (ν1 : ν < 1)
    (h : c * N ≤ (x + b - 1) * S) : (1 - p * (1 - σ)) * N ≤ (p * (1 - σ) - ν) * S := by
  refine le_of_mul_le_mul_left ?_ hI
  have h1 := mul_le_mul_of_nonneg_left h (sub_pos.2 ν1).le
  have e1 : I * ((1 - p * (1 - σ)) * N) = (1 - ν) * (c * N) := by
    linear_combination N * eI - (1 - σ) * N * hp + N * njX
  have e2 : I * ((p * (1 - σ) - ν) * S) = (1 - ν) * ((x + b - 1) * S) := by
    linear_combination (-ν * S) * eI + (1 - σ) * S * hp - S * njX
  rw [e1, e2]; exact h1

/-- **The row `tip`.** -/
theorem tip_row {p α I L : ℝ} (hI : 0 < I) (eI : I = x + b + c - 1) (hp : p * I = x) (hx : 0 < x) (hα : α * x = 1 - c) (njX : x * σ + b + c * ν = 1)
    (ν1 : ν < 1) (hA : A = L - s)
    (h : 0 ≤ x * (x * A + (1 - b) * s - c * u) - (1 - c) * (-(x * u) + (1 - b) * w + c * C)) :
    (1 - p * (1 - σ)) * (α * (C + w) + u - s) ≤ (1 - ν) * (p * L - s + p * α * u + α * (1 - p) * w) := by
  have h1 : 0 ≤ x * A + (1 - b) * s - c * u - α * (-(x * u) + (1 - b) * w + c * C) := by
    refine nonneg_of_mul_nonneg_right (a := x) ?_ hx
    rw [← hα] at h; linarith
  have h2 := mul_nonneg (sub_pos.2 ν1).le h1
  refine le_of_mul_le_mul_left ?_ hI
  have e1 : I * (1 - p * (1 - σ)) = (1 - ν) * c := by
    linear_combination eI - (1 - σ) * hp + njX
  have e2 : I * (p * L - s + p * α * u + α * (1 - p) * w) = x * L - (x + b + c - 1) * s + x * α * u + α * (b + c - 1) * w := by
    linear_combination (L + α * u - α * w) * hp + (α * w - s) * eI
  have e3 : I * ((1 - p * (1 - σ)) * (α * (C + w) + u - s)) = (1 - ν) * (c * (α * (C + w) + u - s)) := by
    rw [← mul_assoc, e1]; ring
  have e4 : I * ((1 - ν) * (p * L - s + p * α * u + α * (1 - p) * w)) = (1 - ν) * (x * L - (x + b + c - 1) * s + x * α * u + α * (b + c - 1) * w) := by
    rw [← e2]; ring
  rw [e3, e4]
  rw [hA] at h2
  linarith

/-- **The row `B0`**, from two products that are not positive and the altitude of `Y`. -/
theorem B0_row {p r D H α K L M : ℝ} (hr0 : 0 < r) (α0 : 0 < α) (p0 : 0 < p) (hK : 0 < K) (hr : r * K = z) (hg : g = (1 - D) * K) (hH : H * K = 1 - l) (DH : D + H = r)
    (D1 : D < 1) (hx : 0 < x) (hα : α * x = 1 - c) (hβ : p * b = (1 - p + p * α) * x) (d1 : d < 1) (y0 : 0 < y) (f0 : 0 < f) (LM : L + M = 1) (L0 : 0 < L) (M0 : 0 < M)
    (hA : A = L - s) (hB : B = M - s) (A0 : 0 < A) (s0 : 0 ≤ s) (u0 : 0 ≤ u)
    (yPQ : f * (M * u + L * w) ≤ (d + y - 1) * (L * M - s))
    (FG : -(x * ((1 - d) * A + y * s + f * u)) + b * ((1 - d) * s + y * B - f * w) - (1 - c) * ((1 - d) * u - y * w + f * C) ≤ 0)
    (GV : -(g * ((1 - d) * A + y * s + f * u)) - (1 - l) * ((1 - d) * s + y * B - f * w) + z * ((1 - d) * u - y * w + f * C) ≤ 0) :
    r * (M - p) ≤ p * α * (L - D) := by
  have U0 : 0 < (1 - d) * A + y * s + f * u := by
    have := mul_pos (sub_pos.2 d1) A0; have := mul_nonneg y0.le s0; have := mul_nonneg f0.le u0; linarith
  have b1 : M * ((1 - d) * A + y * s + f * u) ≤ L * ((1 - d) * s + y * B - f * w) := by
    have : L * ((1 - d) * s + y * B - f * w) - M * ((1 - d) * A + y * s + f * u) = (d + y - 1) * (L * M - s) - f * (M * u + L * w) := by
      rw [hA, hB]; linear_combination ((1 - d) * s - y * s) * LM
    linarith
  revert FG GV U0 b1
  generalize (1 - d) * A + y * s + f * u = U
  generalize (1 - d) * s + y * B - f * w = W
  generalize (1 - d) * u - y * w + f * C = Z
  intro FG GV U0 b1
  have W0 : 0 < W := (pos_iff_pos_of_mul_pos ((mul_pos M0 U0).trans_le b1)).1 L0
  have b2 : 0 ≤ (1 - D) * U + H * W - r * Z := by
    refine nonneg_of_mul_nonneg_left (b := K) ?_ hK
    rw [hg, ← hH, ← hr] at GV; linarith
  have b3 : 0 ≤ p * U + p * α * Z - (1 - p + p * α) * W := by
    refine nonneg_of_mul_nonneg_left (b := x) ?_ hx
    have := mul_le_mul_of_nonneg_left FG p0.le
    have e : p * (-(x * U) + b * W - (1 - c) * Z) = -((p * U + p * α * Z - (1 - p + p * α) * W) * x) := by
      rw [← hα]; linear_combination W * hβ
    rw [e] at this; linarith
  refine le_of_mul_le_mul_right ?_ W0
  have c1 := mul_nonneg (mul_nonneg p0.le (show 0 ≤ r + α * (1 - D) by have := mul_pos α0 (sub_pos.2 D1); linarith)) (sub_nonneg.2 b1)
  have c2 := mul_nonneg (mul_nonneg p0.le (mul_nonneg α0.le M0.le)) b2
  have c3 := mul_nonneg (mul_nonneg hr0.le M0.le) b3
  have e : p * α * (L - D) * W - r * (M - p) * W = p * (r + α * (1 - D)) * (L * W - M * U) + p * (α * M) * ((1 - D) * U + H * W - r * Z)
      + r * M * (p * U + p * α * Z - (1 - p + p * α) * W) := by
    obtain rfl : L = 1 - M := by linarith
    subst DH; ring
  linarith

/-- **The row `corner`**: the first of these two products is the sum of three terms without a loss. -/
theorem corner_row {p q α J L M : ℝ} (p0 : 0 < p) (hJ : 0 < J) (eJ : J = d + y + f - 1) (hq : q * J = y) (hx : 0 < x) (hb : 0 < b) (α0 : 0 < α) (α1 : α < 1) (hα : α * x = 1 - c)
    (hβ : p * b = (1 - p + p * α) * x) (LM : L + M = 1) (L0 : 0 < L) (M0 : 0 < M) (hA : A = L - s) (hB : B = M - s) (A0 : 0 < A) (C0 : 0 < C)
    (s0 : 0 ≤ s) (u0 : 0 ≤ u) (uw : u ≤ w) (S0 : 0 < L * M - s) (pM : p ≤ M)
    (yPQ : f * (M * u + L * w) ≤ (d + y - 1) * (L * M - s))
    (xPR : b * ((C + u) * s + (A + u) * w) ≤ (x + c - 1) * (A * C - u ^ 2))
    (FG : -(x * ((1 - d) * A + y * s + f * u)) + b * ((1 - d) * s + y * B - f * w) - (1 - c) * ((1 - d) * u - y * w + f * C) ≤ 0) :
    (q * (L * M - s + (M * u + L * w)) - (M * u + L * w)) * (M - p) ≤ p * α * C * (L * M - s + (M * u + L * w)) := by
  have w0 : 0 ≤ w := u0.trans uw
  have N0 : 0 ≤ M * u + L * w := add_nonneg (mul_nonneg M0.le u0) (mul_nonneg L0.le w0)
  have E0 : 0 < L * M - s + (M * u + L * w) := by linarith
  obtain ⟨n, hn⟩ : ∃ n, n = (M * u + L * w) / (L * M - s + (M * u + L * w)) := ⟨_, rfl⟩
  have nE : n * (L * M - s + (M * u + L * w)) = M * u + L * w := by rw [hn, div_mul_cancel₀ _ E0.ne']
  have n0 : 0 ≤ n := by rw [hn]; exact div_nonneg N0 E0.le
  have n1 : n ≤ 1 := by rw [hn, div_le_one E0]; linarith
  -- it is enough to bound `(q - n) (M - p)`
  suffices key : (q - n) * (M - p) ≤ p * α * C by
    have := mul_le_mul_of_nonneg_right key E0.le
    have e : (q - n) * (M - p) * (L * M - s + (M * u + L * w)) = (q * (L * M - s + (M * u + L * w)) - (M * u + L * w)) * (M - p) := by
      linear_combination (-(M - p)) * nE
    rwa [e] at this
  rcases le_total q n with qn | qn
  · have h1 := mul_nonneg (sub_nonneg.2 qn) (sub_nonneg.2 pM)
    have h2 : 0 ≤ p * α * C := by positivity
    linarith
  obtain ⟨β, eβ⟩ : ∃ β, β = b / x := ⟨_, rfl⟩
  have bx : b = β * x := by rw [eβ, div_mul_cancel₀ _ hx.ne']
  have pβ : p * β = 1 - p + p * α := by
    refine mul_right_cancel₀ hx.ne' ?_
    rw [← hβ, bx]; ring
  have βp : 0 < β := by rw [eβ]; exact div_pos hb hx
  obtain ⟨g2, hg2⟩ : ∃ g2, g2 = (d + y - 1) / J := ⟨_, rfl⟩
  have g2J : g2 * J = d + y - 1 := by rw [hg2, div_mul_cancel₀ _ hJ.ne']
  have fJ : f = (1 - g2) * J := by linear_combination g2J - eJ
  have dJ : 1 - d = (q - g2) * J := by linear_combination g2J - hq
  -- `n ≤ g2`
  have ng : n ≤ g2 := by
    refine le_of_mul_le_mul_right ?_ (mul_pos E0 hJ)
    have e1 : n * ((L * M - s + (M * u + L * w)) * J) = (M * u + L * w) * J := by rw [← mul_assoc, nE]
    have e2 : g2 * ((L * M - s + (M * u + L * w)) * J) = (d + y - 1) * (L * M - s + (M * u + L * w)) := by rw [← g2J]; ring
    rw [e1, e2, eJ]; linarith
  -- the products of `F` with `P` and with `-R`
  have PF : 0 ≤ A - β * s + α * u := by
    have xc : 0 ≤ (x + c - 1) := by
      have := mul_pos (sub_pos.2 α1) hx; linarith
    have h1 : b * s * (C + u) ≤ (x + c - 1) * A * (C + u) := by
      have a1 := mul_nonneg hb.le (mul_nonneg (add_nonneg A0.le u0) w0)
      have a2 := mul_nonneg xc (mul_nonneg u0 (add_nonneg A0.le u0))
      linarith
    have h2 := le_of_mul_le_mul_right h1 (by linarith)
    have h3 : β * s ≤ (1 - α) * A := by
      refine le_of_mul_le_mul_right ?_ hx
      have e1 : β * s * x = b * s := by rw [bx]; ring
      have e2 : (1 - α) * A * x = (x + c - 1) * A := by linear_combination (-A) * hα
      rw [e1, e2]; exact h2
    have := mul_nonneg α0.le A0.le
    have := mul_nonneg α0.le u0
    linarith
  have RF : 0 ≤ u + β * w + α * C := by
    have := mul_nonneg βp.le w0; have := mul_pos α0 C0; linarith
  obtain ⟨k, hk⟩ : ∃ k, k = ((1 - n) * w + n * s) / M := ⟨_, rfl⟩
  have kM : k * M = (1 - n) * w + n * s := by rw [hk, div_mul_cancel₀ _ M0.ne']
  have k0 : 0 ≤ k := by
    rw [hk]; exact div_nonneg (add_nonneg (mul_nonneg (by linarith) w0) (mul_nonneg n0 s0)) M0.le
  have kL : k * L = n * A - (1 - n) * u := by
    refine mul_right_cancel₀ M0.ne' ?_
    rw [hA]; linear_combination L * kM - nE + n * s * LM
  have kn : k ≤ n := by
    refine le_of_mul_le_mul_right ?_ L0
    rw [kL, hA]
    have := mul_nonneg (sub_nonneg.2 n1) u0
    have := mul_nonneg n0 s0
    linarith
  -- the product of `F` and `G`
  have FG' : (q - k) * (β * M - L + α * (w - u)) - α * ((1 - n) * C - n * u - k * (w - u)) + (g2 - n) * ((A - β * s + α * u) + (u + β * w + α * C)) ≤ 0 := by
    refine nonpos_of_mul_nonpos_left (b := J * x) ?_ (mul_pos hJ hx)
    refine le_trans (le_of_eq ?_) FG
    rw [bx, ← hα, ← hq, fJ, dJ, hA, hB]
    rw [hA] at kL
    linear_combination (J * x) * (-β * kM + kL)
  have h1 : (q - k) * (β * M - L + α * (w - u)) ≤ α * C := by
    have a1 := mul_nonneg (sub_nonneg.2 ng) (add_nonneg PF RF)
    have a2 : 0 ≤ α * (n * C + n * u + k * (w - u)) :=
      mul_nonneg α0.le (add_nonneg (add_nonneg (mul_nonneg n0 C0.le) (mul_nonneg n0 u0)) (mul_nonneg k0 (sub_nonneg.2 uw)))
    linarith
  have h2 : p * (β * M - L + α * (w - u)) = (M - p) + p * α * (M + (w - u)) := by
    linear_combination M * pβ - p * LM
  have h3 := mul_le_mul_of_nonneg_left h1 p0.le
  have h4 : 0 ≤ (q - k) * (p * α * (M + (w - u))) :=
    mul_nonneg (by linarith) (mul_nonneg (mul_pos p0 α0).le (by linarith))
  have h5 := mul_nonneg (sub_nonneg.2 kn) (sub_nonneg.2 pM)
  have h6 : p * ((q - k) * (β * M - L + α * (w - u))) = (q - k) * ((M - p) + p * α * (M + (w - u))) := by rw [← h2]; ring
  linarith

/-- **The product is positive if the guard holds and two other products are not positive.** The metric is normalized. -/
theorem Rows.guard_normalized (R : Rows x b c d y f g l z σ ν e v A B C s u w) (n : A + B + 2 * s = 1) (hg : v * (C + w) < B + w)
    (FG : -(x * ((1 - d) * A + y * s + f * u)) + b * ((1 - d) * s + y * B - f * w) - (1 - c) * ((1 - d) * u - y * w + f * C) ≤ 0)
    (GV : -(g * ((1 - d) * A + y * s + f * u)) - (1 - l) * ((1 - d) * s + y * B - f * w) + z * ((1 - d) * u - y * w + f * C) ≤ 0) :
    0 < x * g * A - b * (1 - l) * B - (1 - c) * z * C - (b * g - x * (1 - l)) * s - (x * z - (1 - c) * g) * u - (b * z + (1 - c) * (1 - l)) * w := by
  obtain ⟨D, H, α, T⟩ := R.letters
  have RP := R.RP
  have QP := R.QP
  have RQ := R.RQ
  have PQ := R.PQ
  revert T RP QP RQ PQ
  generalize x / (x + b + c - 1) = p
  generalize y / (d + y + f - 1) = q
  generalize z / (g + l + z - 1) = r
  intro T RP QP RQ PQ
  have Cw : 0 < C + w := by linarith [R.C0, R.w0]
  have eg : g = (1 - D) * (g + l + z - 1) := by linear_combination T.hD
  obtain ⟨L, hL⟩ : ∃ L, L = A + s := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = B + s := ⟨_, rfl⟩
  have eA : A = L - s := by linarith
  have eB : B = M - s := by linarith
  have L0 : 0 < L := by linarith [R.A0, R.s0]
  have M0 : 0 < M := by linarith [R.B0, R.s0]
  have LM : L + M = 1 := by linarith
  obtain ⟨α1, -⟩ := shape_G T.p0 R.x0 R.b0 T.hα T.hβ R.nkX R.v0 R.e1
  have S : A * B - s ^ 2 = L * M - s := by rw [eA, eB]; linear_combination (-s) * LM
  have S0 : 0 < L * M - s := S ▸ R.detPQ
  have yPQ : f * (M * u + L * w) ≤ (d + y - 1) * (L * M - s) := by have := R.yPQ; rwa [S, ← hL, ← hM] at this
  have xPQ : c * (M * u + L * w) ≤ (x + b - 1) * (L * M - s) := by have := R.xPQ; rwa [S, ← hL, ← hM] at this
  have N0 : 0 ≤ M * u + L * w := add_nonneg (mul_nonneg M0.le R.u0) (mul_nonneg L0.le R.w0)
  have wq := wq_row R.J0 T.hq R.d1 N0 S0 yPQ
  have D1 : D < 1 := by have := T.Z; have := T.p0; have := T.q0; have := T.DH; have := T.H0; linarith
  have QP' : q ≤ (1 - r) * L + r * (w - u) := by
    rw [eA, eB] at QP; have : q = q * (L + M) := by rw [LM, mul_one]
    linarith
  have PQ' : (1 - r) * L + r * (w - u) ≤ 1 - p - r := by
    rw [eA, eB] at PQ; have : 1 - p - r = (1 - r) * (L + M) - p * (L + M) := by rw [LM]; ring
    linarith
  have pM : p ≤ M := by
    have := mul_pos T.r0 M0; have := mul_nonneg T.r0.le (sub_nonneg.2 R.uw)
    have : L = 1 - M := by linarith
    subst this; linarith
  have eH : H = (1 - D) * σ + r * ν := by
    refine mul_right_cancel₀ R.K0.ne' ?_
    linear_combination T.hH - R.njZ + σ * T.hD - ν * T.hr
  have F := _root_.MinimalityExtra.WrongSign.target_pos (C := C) T.p0 T.q0 T.r0 T.Z T.D0 T.H0 T.DH T.α0.le R.ν0 R.σ0 eH L0 M0 LM R.C0 R.s0 (by linarith [R.B0]) R.u0 R.w0
    QP' PQ' (by rw [eA] at RP; linarith) (by rw [eB] at RQ; linarith)
    (B0_row T.r0 T.α0 T.p0 R.K0 T.hr eg T.hH T.DH D1 R.x0 T.hα T.hβ R.d1 R.y0 R.f0 LM L0 M0 eA eB R.A0 R.s0 R.u0 yPQ FG GV)
    (by
      refine le_of_mul_le_mul_right ?_ R.K0
      have h := R.zQR
      rw [← T.hD] at h
      rw [← eB]
      calc _ = (1 - D) * (g + l + z - 1) * ((C + w) * s + (B + w) * u) := by ring
        _ = g * ((C + w) * s + (B + w) * u) := by rw [← eg]
        _ ≤ _ := h
        _ = _ := by ring)
    (sD_row R.J0 rfl T.hq R.x0 T.hα α1 R.nkX R.nkY R.v0 R.cross R.d0 Cw eB R.B0 R.w0 R.u0 R.s0 R.detQR (R.yQR hg))
    (X_row R.I0 rfl T.hp R.njX R.ν1 xPQ)
    (by
      rcases le_total (α * ν) σ with h | h
      · refine .inr ⟨h, R.ang, ?_, ?_⟩
        · refine tip_row R.I0 rfl T.hp R.x0 T.hα R.njX R.ν1 eA (R.tip ?_)
          have := mul_le_mul_of_nonneg_left h R.x0.le
          rw [← T.hα]; linarith
        · exact corner_row T.p0 R.J0 rfl T.hq R.x0 R.b0 T.α0 α1 T.hα T.hβ LM L0 M0 eA eB R.A0 R.C0 R.s0 R.u0 R.uw S0 pM yPQ R.xPR FG
      · exact .inl ⟨h, wq⟩)
  rw [eA, eB, product_eq T.p0.ne' LM T.hr eg T.hH T.DH T.hα T.hβ]
  exact mul_pos (mul_pos R.x0 R.K0) F

theorem Rows.pos_of_guard_fails (R : Rows x b c d y f g l z σ ν e v A B C s u w) (hg : B + w ≤ v * (C + w)) :
    0 < x * g * A - b * (1 - l) * B - (1 - c) * z * C - (b * g - x * (1 - l)) * s - (x * z - (1 - c) * g) * u - (b * z + (1 - c) * (1 - l)) * w := by
  have T : 0 < A + B + 2 * s := by linarith [R.A0, R.B0, R.s0]
  have k := inv_pos.2 T
  have h := (R.scale k).guard_fails_normalized (by have := inv_mul_cancel₀ T.ne'; linarith) (by have := mul_le_mul_of_nonneg_left hg k.le; linarith)
  refine (pos_iff_pos_of_mul_pos (a := (A + B + 2 * s)⁻¹) (h.trans_eq (by ring))).1 k

theorem Rows.pos_of_guard (R : Rows x b c d y f g l z σ ν e v A B C s u w) (hg : v * (C + w) < B + w)
    (FG : -(x * ((1 - d) * A + y * s + f * u)) + b * ((1 - d) * s + y * B - f * w) - (1 - c) * ((1 - d) * u - y * w + f * C) ≤ 0)
    (GV : -(g * ((1 - d) * A + y * s + f * u)) - (1 - l) * ((1 - d) * s + y * B - f * w) + z * ((1 - d) * u - y * w + f * C) ≤ 0) :
    0 < x * g * A - b * (1 - l) * B - (1 - c) * z * C - (b * g - x * (1 - l)) * s - (x * z - (1 - c) * g) * u - (b * z + (1 - c) * (1 - l)) * w := by
  have T : 0 < A + B + 2 * s := by linarith [R.A0, R.B0, R.s0]
  have k := inv_pos.2 T
  have h := (R.scale k).guard_normalized (by have := inv_mul_cancel₀ T.ne'; linarith) (by have := mul_lt_mul_of_pos_left hg k; linarith)
    (by have := mul_nonpos_of_nonneg_of_nonpos k.le FG; linarith) (by have := mul_nonpos_of_nonneg_of_nonpos k.le GV; linarith)
  refine (pos_iff_pos_of_mul_pos (a := (A + B + 2 * s)⁻¹) (h.trans_eq (by ring))).1 k

end MinimalityExtra.WrongSign.LinkR
