module

public import MathlibSubset
public import Minimality.Type24OffOB1SpineA5i
public import Minimality.Type24OffOB1SpineA5j
public import Minimality.Type24OffOB1SpineA5m

/-!
# Type 24 off-`OB1`: the S3 sliver of the J0a locus, part n (job SPINEA5R-A)

nopert229 notes/SPINEA5-SPEC.md, section SPINEA5R.  The letters of the two-view cover of SpineA5m, with
`MD = spa5r_MD = det3(e4, e5, e6) • ((x2 - x6) × N3)`:
* identities `spa5r_par1`, `spa5r_facet_id` (facet signs along `MD` as 2 × 2 determinants in `span(w, N3)`);
* facet signs `spa5r_N0_pos`, `spa5r_N2_pos`, `spa5r_N7_neg`, `spa5r_N8_neg`, `spa5r_N5_iff`, selectors `spa5r_N1_eq`,
  `spa5r_N4_eq`, `spa5r_N6_eq`, depth `spa5r_depth`, `spa5r_Tq_geom`;
* `spa5r_cell`: the whole A5 / S3 cell (any sign of `T`, ties included), every letter derived, via `spa5r_cover`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45 Minimality.T24.A19 Minimality.T24.M4

open Minimality.T24.ViewGen Minimality.LexCell
namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-! ### SPINEA5R-A: the level-1 view `MD = det3 e4 e5 e6 • (w × N3)`; facet signs, selectors, depth identity -/

/-- The level-1 view `MD := det3 e4 e5 e6 • ((x2 - x6) × N3)` (e4 = x4 - x0, e5 = x5 - x0, e6 = x6 - x0). -/
noncomputable def spa5r_MD (x : Fin 7 → ℝ³) (N3 : ℝ³) : ℝ³ :=
  det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) • cross (x 2 - x 6) N3

/-- Parallelism: `N ⊥ P, R` gives `det3 P R Y • N = ⟪N, Y⟫ • (P × R)`. -/
private theorem spa5r_V {P R Y N : ℝ³} (h1 : ⟪N, P⟫ = 0) (h2 : ⟪N, R⟫ = 0) :
    det3 P R Y • N = ⟪N, Y⟫ • cross P R := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h1 h2
  ext i
  fin_cases i <;>
  · simp only [det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross,
      PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    simp
    first
    | linear_combination ((Y 1 * P 2 - Y 2 * P 1)) * h2 - ((Y 1 * R 2 - Y 2 * R 1)) * h1
    | linear_combination ((Y 2 * P 0 - Y 0 * P 2)) * h2 - ((Y 2 * R 0 - Y 0 * R 2)) * h1
    | linear_combination ((Y 0 * P 1 - Y 1 * P 0)) * h2 - ((Y 0 * R 1 - Y 1 * R 0)) * h1

/-- The general identity (i) of the spec, parallel form: `N ⊥ P, R` gives
`⟪N, Z⟫ det3 P R Y = ⟪N, Y⟫ det3 P R Z`. -/
theorem spa5r_par1 {N P R Y Z : ℝ³} (h1 : ⟪N, P⟫ = 0) (h2 : ⟪N, R⟫ = 0) :
    ⟪N, Z⟫ * det3 P R Y = ⟪N, Y⟫ * det3 P R Z := by
  have e := congrArg (fun p => ⟪p, Z⟫) (spa5r_V (Y := Y) h1 h2)
  simp only [real_inner_smul_left] at e
  unfold det3 at e ⊢
  linear_combination e

/-- Coefficient determinant in the frame `e4 e5 e6`. -/
private theorem spa5r_det3_coef (e4 e5 e6 : ℝ³) (pa pb pk ra rb rk ya yb yk : ℝ) :
    det3 (pa • e4 + pb • e5 + pk • e6) (ra • e4 + rb • e5 + rk • e6) (ya • e4 + yb • e5 + yk • e6) =
      (pa * (rb * yk - rk * yb) - pb * (ra * yk - rk * ya) + pk * (ra * yb - rb * ya)) * det3 e4 e5 e6 := by
  simp only [det3_expand]
  simp
  ring

/-- `BC`: the `2 x 2` determinant of the projection to `span(w, N3)` (Binet). -/
private theorem spa5r_BC (e4 e5 e6 N3 w : ℝ³) (pa pb pk ra rb rk : ℝ) (h4 : ⟪N3, e4⟫ = 0) (h5 : ⟪N3, e5⟫ = 0) :
    det3 (pa • e4 + pb • e5 + pk • e6) (ra • e4 + rb • e5 + rk • e6) (cross w N3) =
      ⟪N3, e6⟫ * ((rk * pa - pk * ra) * ⟪e4, w⟫ + (rk * pb - pk * rb) * ⟪e5, w⟫) := by
  have b := spa5n_binet (pa • e4 + pb • e5 + pk • e6) (ra • e4 + rb • e5 + rk • e6) w N3
  have c4 : ⟪e4, N3⟫ = 0 := by rw [real_inner_comm]; exact h4
  have c5 : ⟪e5, N3⟫ = 0 := by rw [real_inner_comm]; exact h5
  unfold det3
  rw [b]
  simp only [inner_add_left, real_inner_smul_left, c4, c5, real_inner_comm N3 e6, real_inner_comm w e4,
    real_inner_comm w e5]
  ring

/-- The general identity (i): for a facet normal `N ⊥ P, R` (`P R Y` in the frame `e4 e5 e6`),
`⟪N, MD⟫ * rho = ⟪N, Y⟫ * BC`, with `rho` the coefficient determinant and `BC` the `2 x 2` determinant. -/
theorem spa5r_facet_id {e4 e5 e6 N N3 w P R Y : ℝ³} {pa pb pk ra rb rk ya yb yk : ℝ}
    (hPe : P = pa • e4 + pb • e5 + pk • e6) (hRe : R = ra • e4 + rb • e5 + rk • e6)
    (hYe : Y = ya • e4 + yb • e5 + yk • e6) (h4 : ⟪N3, e4⟫ = 0) (h5 : ⟪N3, e5⟫ = 0)
    (h1 : ⟪N, P⟫ = 0) (h2 : ⟪N, R⟫ = 0) :
    ⟪N, det3 e4 e5 e6 • cross w N3⟫ *
        (pa * (rb * yk - rk * yb) - pb * (ra * yk - rk * ya) + pk * (ra * yb - rb * ya)) =
      ⟪N, Y⟫ * (⟪N3, e6⟫ * ((rk * pa - pk * ra) * ⟪e4, w⟫ + (rk * pb - pk * rb) * ⟪e5, w⟫)) := by
  subst hPe hRe hYe
  have key := spa5r_par1 (Z := cross w N3) (Y := ya • e4 + yb • e5 + yk • e6) h1 h2
  rw [spa5r_det3_coef, spa5r_BC e4 e5 e6 N3 w pa pb pk ra rb rk h4 h5] at key
  rw [real_inner_smul_right]
  linear_combination key

private theorem spa5r_inner_cross (y w N : ℝ³) : ⟪y, cross w N⟫ = ⟪cross y w, N⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross]
  simp
  ring

/-- Depth identity, vector form: `⟪y, MD⟫ = ⟪N3, e6⟫ Gm (pa be - pb al + pk (u be - v al))`
for `y = pa e4 + pb e5 + pk e6`, `w = al e4 + be e5`. -/
private theorem spa5r_depth_vec {e4 e5 e6 N3 : ℝ³} {pa pb pk α β u v : ℝ} (h4 : ⟪N3, e4⟫ = 0) (h5 : ⟪N3, e5⟫ = 0)
    (ha : ⟪e4, e6⟫ = u * ⟪e4, e4⟫ + v * ⟪e4, e5⟫) (hb : ⟪e5, e6⟫ = u * ⟪e4, e5⟫ + v * ⟪e5, e5⟫) :
    ⟪pa • e4 + pb • e5 + pk • e6, det3 e4 e5 e6 • cross (α • e4 + β • e5) N3⟫ =
      ⟪N3, e6⟫ * ((⟪e4, e4⟫ * ⟪e5, e5⟫ - ⟪e4, e5⟫ ^ 2) * (pa * β - pb * α + pk * (u * β - v * α))) := by
  have V := spa5r_V (P := e4) (R := e5) (Y := e6) (N := N3) h4 h5
  rw [real_inner_smul_right, spa5r_inner_cross]
  have e := congrArg (fun p => ⟪cross (pa • e4 + pb • e5 + pk • e6) (α • e4 + β • e5), p⟫) V
  simp only [real_inner_smul_right] at e
  rw [real_inner_comm, real_inner_comm] at e
  have b := spa5n_binet (pa • e4 + pb • e5 + pk • e6) (α • e4 + β • e5) e4 e5
  have c1 := real_inner_comm e4 e5
  have c2 := real_inner_comm e4 e6
  have c3 := real_inner_comm e5 e6
  simp only [inner_add_left, real_inner_smul_left, c1, c2, c3, ha, hb] at b
  rw [e, b]
  ring

/-! ### Pure real forms -/

/-- (ii) facet 012: `Q012 < 0` (`A = -al`, `be = β`; `c1 <= 1` and the sign of `T` are not used). -/
theorem spa5r_Q012 {a b c1 A be g c q : ℝ} (hq : 0 < q) (hbe : 0 < be) (hA : 0 < A) (hG : 0 < g * q - c ^ 2)
    (hP : 0 < a + c1 * A) (hQb : b < be * c1) (hc : 0 ≤ c) (hd : 0 < -b * A - a * be)
    (hB : 0 < be * q - A * c) :
    (a + c1 * A) * (be * c - A * g) + (b - c1 * be) * (be * q - A * c) < 0 := by
  have key : q * be * ((a + c1 * A) * (be * c - A * g) + (b - c1 * be) * (be * q - A * c)) =
      -(A * be * (a + c1 * A) * (g * q - c ^ 2)) -
        (be * q - A * c) * ((be * c1 - b) * (be * q - A * c) + c * (-b * A - a * be)) := by ring
  have h1 : 0 < A * be * (a + c1 * A) * (g * q - c ^ 2) := by positivity
  have h2 : 0 < (be * q - A * c) * ((be * c1 - b) * (be * q - A * c) + c * (-b * A - a * be)) :=
    mul_pos hB (by linarith only [mul_pos (sub_pos.2 hQb) hB, mul_nonneg hc hd.le])
  have : q * be * ((a + c1 * A) * (be * c - A * g) + (b - c1 * be) * (be * q - A * c)) < 0 := by
    rw [key]; linarith
  by_contra hcon
  push Not at hcon
  linarith [mul_nonneg (mul_pos hq hbe).le hcon]

/-- (iii) selector exclusion: `046 +` (`w4 <= 0`) forces `016 +`. -/
theorem spa5r_sel {a b w4 wB : ℝ} (ha : a < 0) (hb : 0 < b) (hw : w4 ≤ 0) (hB : 0 < wB) :
    0 < a * w4 + b * wB := by
  linarith only [mul_nonneg (neg_nonneg.2 ha.le) (neg_nonneg.2 hw), mul_pos hb hB]

/-- (126) the common factor: `c1 <= 1` and `|w|^2 > 0`. -/
theorem spa5r_N5_sign {X d K c1 : ℝ} (hd : 0 < d) (hK : 0 < K) (hc1 : c1 ≤ 1) (h : X * d = K * (1 - c1)) :
    (0 < X ↔ c1 < 1) ∧ (X = 0 ↔ c1 = 1) := by
  constructor
  · constructor
    · intro hX
      by_contra hcon
      have : c1 = 1 := le_antisymm hc1 (not_lt.1 hcon)
      rw [this] at h
      linarith [mul_pos hX hd]
    · intro hlt
      have : 0 < X * d := by rw [h]; exact mul_pos hK (by linarith)
      exact pos_of_mul_pos_left this hd.le |>.trans_le le_rfl
  · constructor
    · intro hX
      rw [hX, zero_mul] at h
      have := mul_eq_zero.1 h.symm
      rcases this with h0 | h0
      · exact absurd h0 hK.ne'
      · linarith
    · intro h1
      rw [h1] at h
      have : X * d = 0 := by rw [h]; ring
      exact (mul_eq_zero.1 this).resolve_right hd.ne'

theorem spa5r_neg_of_pos_neg {X r R : ℝ} (hr : 0 < r) (hR : R < 0) (h : X * r = R) : X < 0 := by
  by_contra hX; push Not at hX; linarith [mul_nonneg hX hr.le]
/-- Selector form: `X * r = K * Z`, `0 < K * r` gives `X = k * Z` with `k > 0`. -/
theorem spa5r_scale {X r K Z : ℝ} (hKr : 0 < K * r) (h : X * r = K * Z) : ∃ k : ℝ, 0 < k ∧ X = k * Z := by
  have hr : r ≠ 0 := by rintro rfl; simp at hKr
  refine ⟨K * r / (r * r), div_pos hKr (mul_self_pos.2 hr), ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (mul_self_pos.2 hr).ne']
  linear_combination r * h

/-! ### Geometric forms -/

theorem spa5r_N3facts (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 3, x 4 - x 0⟫ = 0 ∧ ⟪F.N 3, x 5 - x 0⟫ = 0 ∧ ⟪F.N 3, x 6 - x 0⟫ < 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  · rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  · rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 6 (by decide)]

theorem spa5r_ort (F : S0xFac 9 s0x_S24 x) (i : Fin 9) (j k : Fin 7) (hj : j ∈ s0x_S24 i)
    (hk : k ∈ s0x_S24 i) : ⟪F.N i, x j - x k⟫ = 0 := by
  rw [F.inner_sub, F.zero i j hj, F.zero i k hk]; ring

theorem spa5r_negg (F : S0xFac 9 s0x_S24 x) (i : Fin 9) (j k : Fin 7) (hj : j ∉ s0x_S24 i)
    (hk : k ∈ s0x_S24 i) : ⟪F.N i, x j - x k⟫ < 0 := by
  rw [F.inner_sub, F.zero i k hk]; linarith [F.neg i j hj]

/-- `a < 0` and `0 < b` (facets 016 and 046 rows of `x1 - x0 = a e4 + b e5 + c1 e6`). -/
theorem spa5r_ab {F : S0xFac 9 s0x_S24 x} {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) : a < 0 ∧ 0 < b := by
  have r4 := congrArg (fun w => ⟪F.N 4, w⟫) hx1
  simp only [inner_add_right, real_inner_smul_right] at r4
  rw [spa5r_ort F 4 4 0 (by decide) (by decide), spa5r_ort F 4 6 0 (by decide) (by decide)] at r4
  have n1 := spa5r_negg F 4 1 0 (by decide) (by decide)
  have n5 := spa5r_negg F 4 5 0 (by decide) (by decide)
  have hb : 0 < b := by nlinarith only [r4, n1, n5]
  have r1 := congrArg (fun w => ⟪F.N 1, w⟫) hx1
  simp only [inner_add_right, real_inner_smul_right] at r1
  rw [spa5r_ort F 1 1 0 (by decide) (by decide), spa5r_ort F 1 6 0 (by decide) (by decide)] at r1
  have m4 := spa5r_negg F 1 4 0 (by decide) (by decide)
  have m5 := spa5r_negg F 1 5 0 (by decide) (by decide)
  refine ⟨?_, hb⟩
  by_contra ha; push Not at ha
  linarith [mul_nonneg ha (neg_nonneg.2 m4.le), mul_pos hb (neg_pos.2 m5)]

/-- `⟪N046, w⟫ < 0` (at `w4 = 0` the level `-w` gives 046 `+`). -/
theorem spa5r_N4w_neg {F : S0xFac 9 s0x_S24 x} {α β : ℝ} (hβ : 0 < β)
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) : ⟪F.N 4, x 2 - x 6⟫ < 0 := by
  rw [hd, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    spa5r_ort F 4 4 0 (by decide) (by decide)]
  have := spa5r_negg F 4 5 0 (by decide) (by decide)
  nlinarith only [hβ, this]

/-- Depth identity (iv), general vertex: `y = pa e4 + pb e5 + pk e6` gives
`⟪y, MD⟫ = hN * Gm * (pa be - pb al + pk Tq)`, `Tq = u be + v (-al)`. -/
theorem spa5r_depth {F : S0xFac 9 s0x_S24 x} {α β u v pa pb pk : ℝ} {y : ℝ³}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (ha : ⟪x 4 - x 0, x 6 - x 0⟫ = u * ⟪x 4 - x 0, x 4 - x 0⟫ + v * ⟪x 4 - x 0, x 5 - x 0⟫)
    (hb : ⟪x 5 - x 0, x 6 - x 0⟫ = u * ⟪x 4 - x 0, x 5 - x 0⟫ + v * ⟪x 5 - x 0, x 5 - x 0⟫)
    (hy : y = pa • (x 4 - x 0) + pb • (x 5 - x 0) + pk • (x 6 - x 0)) :
    ⟪y, spa5r_MD x (F.N 3)⟫ = ⟪F.N 3, x 6 - x 0⟫ *
      ((⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2) *
        (pa * β - pb * α + pk * (u * β + v * (-α)))) := by
  obtain ⟨h4, h5, -⟩ := spa5r_N3facts F
  unfold spa5r_MD
  rw [hy, hd, spa5r_depth_vec h4 h5 ha hb]
  ring

/-- `N ⊥ w, N3, w × N3`, `w ⊥ N3`, `w ≠ 0`, `N3 ≠ 0` give `N = 0`. -/
private theorem spa5r_perp3 {N w N3 : ℝ³} (h1 : ⟪N, w⟫ = 0) (h2 : ⟪N, N3⟫ = 0) (h3 : ⟪N, cross w N3⟫ = 0)
    (hw : ⟪w, N3⟫ = 0) (hw0 : 0 < ⟪w, w⟫) (hN0 : 0 < ⟪N3, N3⟫) : N = 0 := by
  have V := spa5r_V (Y := cross w N3) h1 h2
  have b := spa5n_binet w N3 w N3
  rw [h3, zero_smul] at V
  have hp : 0 < det3 w N3 (cross w N3) := by
    unfold det3
    have hw' : ⟪N3, w⟫ = 0 := by rw [real_inner_comm]; exact hw
    rw [b, hw, hw']
    linarith only [mul_pos hw0 hN0]
  exact (smul_eq_zero.1 V).resolve_left hp.ne'

theorem spa5r_N3MD (x : Fin 7 → ℝ³) (N3 : ℝ³) : ⟪N3, spa5r_MD x N3⟫ = 0 := by
  unfold spa5r_MD
  rw [real_inner_smul_right, spa5r_inner_cross]
  have : ⟪cross N3 (x 2 - x 6), N3⟫ = 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross]
    simp
    ring
  rw [this, mul_zero]

theorem spa5r_wMD (x : Fin 7 → ℝ³) (N3 : ℝ³) : ⟪x 2 - x 6, spa5r_MD x N3⟫ = 0 := by
  unfold spa5r_MD
  rw [real_inner_smul_right, spa5r_inner_cross]
  have : ⟪cross (x 2 - x 6) (x 2 - x 6), N3⟫ = 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross]
    simp
    ring
  rw [this, mul_zero]

theorem spa5r_lex_tri {a b c : ℝ} (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    LexPos3 a b c ∨ LexPos3 (-a) (-b) (-c) := by
  unfold LexPos3
  rcases lt_trichotomy a 0 with ha | ha | ha
  · right; left; linarith
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · right; right; refine ⟨by linarith, Or.inl (by linarith)⟩
    · rcases lt_trichotomy c 0 with hc | hc | hc
      · right; right; refine ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
      · exact absurd ⟨ha, hb, hc⟩ h
      · left; exact Or.inr ⟨ha, Or.inr ⟨hb, hc⟩⟩
    · left; exact Or.inr ⟨ha, Or.inl hb⟩
  · left; left; exact ha

theorem spa5r_cmp {K p q : ℝ} (hK : K < 0) (h : p < q) : K * q < K * p := by nlinarith
theorem spa5r_cmp_le {K p q : ℝ} (hK : K < 0) (h : p ≤ q) : K * q ≤ K * p := by nlinarith

theorem spa5r_N_ne {F : S0xFac 9 s0x_S24 x} (i : Fin 9) (j k : Fin 7) (hj : j ∉ s0x_S24 i)
    (hk : k ∈ s0x_S24 i) : F.N i ≠ 0 := by
  intro h
  have := spa5r_negg F i j k hj hk
  rw [h] at this; simp at this

/-- Lex trichotomy for a facet `N` against the three levels `MD`, `N3`, `w` (any signs). -/
theorem spa5r_notall0 {N w N3 : ℝ³} {Dt : ℝ} (hN : N ≠ 0) (hDt : Dt ≠ 0) (hw : ⟪w, N3⟫ = 0)
    (hw0 : 0 < ⟪w, w⟫) (hN0 : 0 < ⟪N3, N3⟫)
    (h1 : ⟪N, Dt • cross w N3⟫ = 0) (h2 : ⟪N, N3⟫ = 0) (h3 : ⟪N, w⟫ = 0) : False := by
  rw [real_inner_smul_right] at h1
  exact hN (spa5r_perp3 h3 h2 ((mul_eq_zero.1 h1).resolve_left hDt) hw hw0 hN0)

/-! Satisfiable instances of the pure lemmas. -/
example : True := by
  have := spa5r_Q012 (a := -1) (b := 1 / 4) (c1 := 1) (A := 2) (be := 1) (g := 1) (c := 0) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have := spa5r_sel (a := -1) (b := 1) (w4 := 0) (wB := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have := spa5r_N5_sign (X := 1) (d := 1) (K := 1) (c1 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have := spa5r_scale (X := 1) (r := 1) (K := 1) (Z := 1) (by norm_num) (by norm_num)
  trivial

end Minimality.T24.OSpec
