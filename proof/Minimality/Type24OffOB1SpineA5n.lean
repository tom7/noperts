module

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
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4

open Minimality.T24.ViewGen Minimality.LexCell
namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-! ### SPINEA5R-A: the level-1 view `MD = det3 e4 e5 e6 • (w × N3)`; facet signs, selectors, depth identity -/

/-- The level-1 view `MD := det3 e4 e5 e6 • ((x2 - x6) × N3)` (e4 = x4 - x0, e5 = x5 - x0, e6 = x6 - x0). -/
noncomputable def spa5r_MD (x : Fin 7 → ℝ³) (N3 : ℝ³) : ℝ³ :=
  det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) • cross (x 2 - x 6) N3

/-- Parallelism: `N ⊥ P, R` gives `det3 P R Y • N = ⟪N, Y⟫ • (P × R)`. -/
theorem spa5r_V {P R Y N : ℝ³} (h1 : ⟪N, P⟫ = 0) (h2 : ⟪N, R⟫ = 0) :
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
theorem spa5r_det3_coef (e4 e5 e6 : ℝ³) (pa pb pk ra rb rk ya yb yk : ℝ) :
    det3 (pa • e4 + pb • e5 + pk • e6) (ra • e4 + rb • e5 + rk • e6) (ya • e4 + yb • e5 + yk • e6) =
      (pa * (rb * yk - rk * yb) - pb * (ra * yk - rk * ya) + pk * (ra * yb - rb * ya)) * det3 e4 e5 e6 := by
  simp only [det3_expand]
  simp
  ring

/-- `BC`: the `2 x 2` determinant of the projection to `span(w, N3)` (Binet). -/
theorem spa5r_BC (e4 e5 e6 N3 w : ℝ³) (pa pb pk ra rb rk : ℝ) (h4 : ⟪N3, e4⟫ = 0) (h5 : ⟪N3, e5⟫ = 0) :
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

theorem spa5r_inner_cross (y w N : ℝ³) : ⟪y, cross w N⟫ = ⟪cross y w, N⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross]
  simp
  ring

/-- Depth identity, vector form: `⟪y, MD⟫ = ⟪N3, e6⟫ Gm (pa be - pb al + pk (u be - v al))`
for `y = pa e4 + pb e5 + pk e6`, `w = al e4 + be e5`. -/
theorem spa5r_depth_vec {e4 e5 e6 N3 : ℝ³} {pa pb pk α β u v : ℝ} (h4 : ⟪N3, e4⟫ = 0) (h5 : ⟪N3, e5⟫ = 0)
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
    mul_pos hB (by nlinarith [mul_pos (sub_pos.2 hQb) hB, mul_nonneg hc hd.le])
  have : q * be * ((a + c1 * A) * (be * c - A * g) + (b - c1 * be) * (be * q - A * c)) < 0 := by
    rw [key]; linarith
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonneg (mul_pos hq hbe).le hcon]

/-- (iii) selector exclusion: `046 +` (`w4 <= 0`) forces `016 +`. -/
theorem spa5r_sel {a b w4 wB : ℝ} (ha : a < 0) (hb : 0 < b) (hw : w4 ≤ 0) (hB : 0 < wB) :
    0 < a * w4 + b * wB := by
  nlinarith [mul_nonneg (neg_nonneg.2 ha.le) (neg_nonneg.2 hw), mul_pos hb hB]

/-- The `Tq = be` identity (pure form): `A <x4 - x6, w> = (u-1) |w|^2 - wB (Tq - be)`;
`w4 = be c - A g`, `wB = be q - A c`, `<x6, w>`-part `u w4 + v wB`, `Tq = u be + v A`. -/
theorem spa5r_Tq_id {g c q u v A be : ℝ} :
    A * ((be * c - A * g) - (u * (be * c - A * g) + v * (be * q - A * c))) =
      (u - 1) * (-A * (be * c - A * g) + be * (be * q - A * c)) -
        (be * q - A * c) * ((u * be + v * A) - be) := by ring

/-- (126) the common factor: `c1 <= 1` and `|w|^2 > 0`. -/
theorem spa5r_N5_sign {X d K c1 : ℝ} (hd : 0 < d) (hK : 0 < K) (hc1 : c1 ≤ 1) (h : X * d = K * (1 - c1)) :
    (0 < X ↔ c1 < 1) ∧ (X = 0 ↔ c1 = 1) := by
  constructor
  · constructor
    · intro hX
      by_contra hcon
      have : c1 = 1 := le_antisymm hc1 (not_lt.1 hcon)
      rw [this] at h
      nlinarith [mul_pos hX hd]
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

theorem spa5r_pos_of_neg_neg {X r R : ℝ} (hr : r < 0) (hR : R < 0) (h : X * r = R) : 0 < X := by
  by_contra hX; push Not at hX; nlinarith [mul_nonneg_of_nonpos_of_nonpos hX hr.le]
theorem spa5r_pos_of_pos_pos {X r R : ℝ} (hr : 0 < r) (hR : 0 < R) (h : X * r = R) : 0 < X := by
  by_contra hX; push Not at hX; nlinarith [mul_nonneg (neg_nonneg.2 hX) hr.le]
theorem spa5r_neg_of_pos_neg {X r R : ℝ} (hr : 0 < r) (hR : R < 0) (h : X * r = R) : X < 0 := by
  by_contra hX; push Not at hX; nlinarith [mul_nonneg hX hr.le]
theorem spa5r_neg_of_neg_pos {X r R : ℝ} (hr : r < 0) (hR : 0 < R) (h : X * r = R) : X < 0 := by
  by_contra hX; push Not at hX; nlinarith [mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hX) hr.le]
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

/-- `c = ⟪e4, e5⟫ >= 0` (the argument of `spa5o_z21_geom`). -/
theorem spa5r_c_nonneg {F : S0xFac 9 s0x_S24 x} {s : ℝ} (hT : ResJ0aW F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) : 0 ≤ ⟪x 4 - x 0, x 5 - x 0⟫ := by
  obtain ⟨u, v, hu, ha, hb, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  have h6 := hT.1.2.2.1
  obtain ⟨-, -, h45, h25, -⟩ := spa5_mid_fwd hT hn
  by_contra hc
  push Not at hc
  have h46 : 0 ≤ ⟪x 4 - x 6, x 5 - x 0⟫ := by
    obtain ⟨-, hL64, -, -, -⟩ := spa5_mid_fwd hT hn
    rcases hL64 with h | ⟨h, -⟩
    · exact h.le
    · exact h.ge
  simp only [inner_sub_left] at h46 h45 h25
  refine hNT (Or.inl (spa5_rob0 (by linarith) (by linarith) ?_ ?_))
  · simp only [inner_sub_left] at hc ⊢; linarith
  · simp only [inner_sub_left] at hq ⊢; linarith


/-- Facet 012 is `+` at level 1: `0 < ⟪N012, MD⟫`. -/
theorem spa5r_N0_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aW F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0))  :
    0 < ⟪F.N 0, spa5r_MD x (F.N 3)⟫ := by
  obtain ⟨u, v, hu, ha, hb, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  obtain ⟨hc1p, hs0, hP, hb1, hAB⟩ := spa5n_frame1 hT hn hNT hd hdec ht hx1
  have hwB := spa5o_wB_geom hT hn hNT hd
  obtain ⟨h4, h5, hN⟩ := spa5r_N3facts F
  have e2 : x 2 - x 0 = α • (x 4 - x 0) + β • (x 5 - x 0) + (1 : ℝ) • (x 6 - x 0) := by
    rw [one_smul, ← hd]; abel
  have e3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) + (0 : ℝ) • (x 6 - x 0) := by rw [hdec]; simp
  have w4 : ⟪x 4 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w]
  have wB : ⟪x 5 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w, real_inner_comm (x 4 - x 0)]
  unfold spa5r_MD
  have hc := spa5r_c_nonneg hT hn hNT hd
  have Q := spa5r_Q012 (a := a) (b := b) (c1 := c1) (A := -α) (be := β) (g := ⟪x 4 - x 0, x 4 - x 0⟫)
    (c := ⟪x 4 - x 0, x 5 - x 0⟫) (q := ⟪x 5 - x 0, x 5 - x 0⟫) hq (by linarith) (by linarith)
    (by nlinarith) (by linarith) hb1 hc (by linarith) (by rw [wB] at hwB; linarith)
  have id := spa5r_facet_id (e4 := x 4 - x 0) (e5 := x 5 - x 0) (e6 := x 6 - x 0) (N := F.N 0)
    (N3 := F.N 3) (w := x 2 - x 6) (P := x 1 - x 0) (R := x 2 - x 0) (Y := x 4 - x 0)
    (pa := a) (pb := b) (pk := c1) (ra := α) (rb := β) (rk := 1) (ya := 1) (yb := 0) (yk := 0)
    hx1 e2 (by simp) h4 h5 (spa5r_ort F 0 1 0 (by decide) (by decide))
    (spa5r_ort F 0 2 0 (by decide) (by decide))
  have hY := spa5r_negg F 0 4 0 (by decide) (by decide)
  rw [w4, wB] at id
  generalize ⟪F.N 0, det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) • cross (x 2 - x 6) (F.N 3)⟫ = X at id ⊢
  have key : X * (b - c1 * β) = ⟪F.N 0, x 4 - x 0⟫ * (⟪F.N 3, x 6 - x 0⟫ *
      ((a + c1 * -α) * (β * ⟪x 4 - x 0, x 5 - x 0⟫ - -α * ⟪x 4 - x 0, x 4 - x 0⟫) +
        (b - c1 * β) * (β * ⟪x 5 - x 0, x 5 - x 0⟫ - -α * ⟪x 4 - x 0, x 5 - x 0⟫))) := by
    linear_combination id
  exact spa5r_pos_of_neg_neg (by linarith) (mul_neg_of_neg_of_pos hY (mul_pos_of_neg_of_neg hN Q)) key



theorem spa5r_N2_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aW F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) :
    0 < ⟪F.N 2, spa5r_MD x (F.N 3)⟫ := by
  obtain ⟨u, v, hu, ha, hb, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  obtain ⟨hc1p, hs0, hP, hb1, hAB⟩ := spa5n_frame1 hT hn hNT hd hdec ht hx1
  have hwB := spa5o_wB_geom hT hn hNT hd
  obtain ⟨h4, h5, hN⟩ := spa5r_N3facts F
  have e2 : x 2 - x 0 = α • (x 4 - x 0) + β • (x 5 - x 0) + (1 : ℝ) • (x 6 - x 0) := by
    rw [one_smul, ← hd]; abel
  have e3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) + (0 : ℝ) • (x 6 - x 0) := by rw [hdec]; simp
  have w4 : ⟪x 4 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w]
  have wB : ⟪x 5 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w, real_inner_comm (x 4 - x 0)]
  have hww : 0 < α * ⟪x 4 - x 0, x 2 - x 6⟫ + β * ⟪x 5 - x 0, x 2 - x 6⟫ := by
    rw [w4, wB]
    have : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ * (α * (α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫) +
        β * (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)) := by
      nlinarith [mul_pos (show 0 < α ^ 2 by nlinarith) (sub_pos.2 hG), sq_nonneg (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)]
    exact pos_of_mul_pos_right this hq.le
  unfold spa5r_MD
  have id := spa5r_facet_id (e4 := x 4 - x 0) (e5 := x 5 - x 0) (e6 := x 6 - x 0) (N := F.N 2)
    (N3 := F.N 3) (w := x 2 - x 6) (P := x 2 - x 0) (R := x 5 - x 0) (Y := x 4 - x 0)
    (pa := α) (pb := β) (pk := 1) (ra := 0) (rb := 1) (rk := 0) (ya := 1) (yb := 0) (yk := 0)
    e2 (by simp) (by simp) h4 h5 (spa5r_ort F 2 2 0 (by decide) (by decide))
    (spa5r_ort F 2 5 0 (by decide) (by decide))
  have hY := spa5r_negg F 2 4 0 (by decide) (by decide)
  generalize ⟪F.N 2, det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) • cross (x 2 - x 6) (F.N 3)⟫ = X at id ⊢
  have key : X * (-1) = ⟪F.N 2, x 4 - x 0⟫ * (⟪F.N 3, x 6 - x 0⟫ * (-⟪x 5 - x 0, x 2 - x 6⟫)) := by
    linear_combination id
  exact spa5r_pos_of_neg_neg (by norm_num) (mul_neg_of_neg_of_pos hY (mul_pos_of_neg_of_neg hN (by linarith))) key

theorem spa5r_N1_eq {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aW F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) :
    ∃ k : ℝ, 0 < k ∧ ⟪F.N 1, spa5r_MD x (F.N 3)⟫ = k * (a * ⟪x 4 - x 0, x 2 - x 6⟫ + b * ⟪x 5 - x 0, x 2 - x 6⟫) := by
  obtain ⟨u, v, hu, ha, hb, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  obtain ⟨hc1p, hs0, hP, hb1, hAB⟩ := spa5n_frame1 hT hn hNT hd hdec ht hx1
  have hwB := spa5o_wB_geom hT hn hNT hd
  obtain ⟨h4, h5, hN⟩ := spa5r_N3facts F
  have e2 : x 2 - x 0 = α • (x 4 - x 0) + β • (x 5 - x 0) + (1 : ℝ) • (x 6 - x 0) := by
    rw [one_smul, ← hd]; abel
  have e3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) + (0 : ℝ) • (x 6 - x 0) := by rw [hdec]; simp
  have w4 : ⟪x 4 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w]
  have wB : ⟪x 5 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w, real_inner_comm (x 4 - x 0)]
  have hww : 0 < α * ⟪x 4 - x 0, x 2 - x 6⟫ + β * ⟪x 5 - x 0, x 2 - x 6⟫ := by
    rw [w4, wB]
    have : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ * (α * (α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫) +
        β * (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)) := by
      nlinarith [mul_pos (show 0 < α ^ 2 by nlinarith) (sub_pos.2 hG), sq_nonneg (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)]
    exact pos_of_mul_pos_right this hq.le
  unfold spa5r_MD
  have id := spa5r_facet_id (e4 := x 4 - x 0) (e5 := x 5 - x 0) (e6 := x 6 - x 0) (N := F.N 1)
    (N3 := F.N 3) (w := x 2 - x 6) (P := x 1 - x 0) (R := x 6 - x 0) (Y := x 2 - x 0)
    (pa := a) (pb := b) (pk := c1) (ra := 0) (rb := 0) (rk := 1) (ya := α) (yb := β) (yk := 1)
    hx1 (by simp) e2 h4 h5 (spa5r_ort F 1 1 0 (by decide) (by decide))
    (spa5r_ort F 1 6 0 (by decide) (by decide))
  have hY := spa5r_negg F 1 2 0 (by decide) (by decide)
  generalize ⟪F.N 1, det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) • cross (x 2 - x 6) (F.N 3)⟫ = X at id ⊢
  have key : X * (b * α - a * β) = (⟪F.N 1, x 2 - x 0⟫ * ⟪F.N 3, x 6 - x 0⟫) *
      (a * ⟪x 4 - x 0, x 2 - x 6⟫ + b * ⟪x 5 - x 0, x 2 - x 6⟫) := by
    linear_combination id
  exact spa5r_scale (by nlinarith [mul_pos_of_neg_of_neg hY hN]) key

theorem spa5r_N4_eq {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aW F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) :
    ∃ k : ℝ, 0 < k ∧ ⟪F.N 4, spa5r_MD x (F.N 3)⟫ = k * (-⟪x 4 - x 0, x 2 - x 6⟫) := by
  obtain ⟨u, v, hu, ha, hb, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  obtain ⟨hc1p, hs0, hP, hb1, hAB⟩ := spa5n_frame1 hT hn hNT hd hdec ht hx1
  have hwB := spa5o_wB_geom hT hn hNT hd
  obtain ⟨h4, h5, hN⟩ := spa5r_N3facts F
  have e2 : x 2 - x 0 = α • (x 4 - x 0) + β • (x 5 - x 0) + (1 : ℝ) • (x 6 - x 0) := by
    rw [one_smul, ← hd]; abel
  have e3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) + (0 : ℝ) • (x 6 - x 0) := by rw [hdec]; simp
  have w4 : ⟪x 4 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w]
  have wB : ⟪x 5 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w, real_inner_comm (x 4 - x 0)]
  have hww : 0 < α * ⟪x 4 - x 0, x 2 - x 6⟫ + β * ⟪x 5 - x 0, x 2 - x 6⟫ := by
    rw [w4, wB]
    have : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ * (α * (α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫) +
        β * (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)) := by
      nlinarith [mul_pos (show 0 < α ^ 2 by nlinarith) (sub_pos.2 hG), sq_nonneg (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)]
    exact pos_of_mul_pos_right this hq.le
  unfold spa5r_MD
  have id := spa5r_facet_id (e4 := x 4 - x 0) (e5 := x 5 - x 0) (e6 := x 6 - x 0) (N := F.N 4)
    (N3 := F.N 3) (w := x 2 - x 6) (P := x 4 - x 0) (R := x 6 - x 0) (Y := x 5 - x 0)
    (pa := 1) (pb := 0) (pk := 0) (ra := 0) (rb := 0) (rk := 1) (ya := 0) (yb := 1) (yk := 0)
    (by simp) (by simp) (by simp) h4 h5 (spa5r_ort F 4 4 0 (by decide) (by decide))
    (spa5r_ort F 4 6 0 (by decide) (by decide))
  have hY := spa5r_negg F 4 5 0 (by decide) (by decide)
  generalize ⟪F.N 4, det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) • cross (x 2 - x 6) (F.N 3)⟫ = X at id ⊢
  have key : X * 1 = (⟪F.N 4, x 5 - x 0⟫ * ⟪F.N 3, x 6 - x 0⟫) * (-⟪x 4 - x 0, x 2 - x 6⟫) := by
    linear_combination (-1 : ℝ) * id
  exact spa5r_scale (by nlinarith [mul_pos_of_neg_of_neg hY hN]) key

theorem spa5r_N6_eq {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aW F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) :
    ∃ k : ℝ, 0 < k ∧ ⟪F.N 6, spa5r_MD x (F.N 3)⟫ = k * ⟪x 3 - x 5, x 2 - x 6⟫ := by
  obtain ⟨u, v, hu, ha, hb, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  obtain ⟨hc1p, hs0, hP, hb1, hAB⟩ := spa5n_frame1 hT hn hNT hd hdec ht hx1
  have hwB := spa5o_wB_geom hT hn hNT hd
  obtain ⟨h4, h5, hN⟩ := spa5r_N3facts F
  have e2 : x 2 - x 0 = α • (x 4 - x 0) + β • (x 5 - x 0) + (1 : ℝ) • (x 6 - x 0) := by
    rw [one_smul, ← hd]; abel
  have e3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) + (0 : ℝ) • (x 6 - x 0) := by rw [hdec]; simp
  have w4 : ⟪x 4 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w]
  have wB : ⟪x 5 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w, real_inner_comm (x 4 - x 0)]
  have hww : 0 < α * ⟪x 4 - x 0, x 2 - x 6⟫ + β * ⟪x 5 - x 0, x 2 - x 6⟫ := by
    rw [w4, wB]
    have : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ * (α * (α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫) +
        β * (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)) := by
      nlinarith [mul_pos (show 0 < α ^ 2 by nlinarith) (sub_pos.2 hG), sq_nonneg (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)]
    exact pos_of_mul_pos_right this hq.le
  unfold spa5r_MD
  have hz : ⟪x 3 - x 5, x 2 - x 6⟫ = s * ⟪x 4 - x 0, x 2 - x 6⟫ + (t - 1) * ⟪x 5 - x 0, x 2 - x 6⟫ := by
    have : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
      have h : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
      rw [h, hdec]; module
    rw [this, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have id := spa5r_facet_id (e4 := x 4 - x 0) (e5 := x 5 - x 0) (e6 := x 6 - x 0) (N := F.N 6)
    (N3 := F.N 3) (w := x 2 - x 6) (P := x 3 - x 2) (R := x 5 - x 2) (Y := x 0 - x 2)
    (pa := s - α) (pb := t - β) (pk := -1) (ra := -α) (rb := 1 - β) (rk := -1) (ya := -α) (yb := -β) (yk := -1)
    (by have h : x 3 - x 2 = (x 3 - x 0) - (x 2 - x 0) := by abel
        rw [h, e3, e2]; module)
    (by have h : x 5 - x 2 = (x 5 - x 0) - (x 2 - x 0) := by abel
        rw [h, e2]; module)
    (by have h : x 0 - x 2 = -(x 2 - x 0) := by abel
        rw [h, e2]; module)
    h4 h5 (spa5r_ort F 6 3 2 (by decide) (by decide)) (spa5r_ort F 6 5 2 (by decide) (by decide))
  have hY := spa5r_negg F 6 0 2 (by decide) (by decide)
  generalize ⟪F.N 6, det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) • cross (x 2 - x 6) (F.N 3)⟫ = X at id ⊢
  rw [hz]
  have key : X * s = (⟪F.N 6, x 0 - x 2⟫ * ⟪F.N 3, x 6 - x 0⟫) *
      (s * ⟪x 4 - x 0, x 2 - x 6⟫ + (t - 1) * ⟪x 5 - x 0, x 2 - x 6⟫) := by
    linear_combination (-1 : ℝ) * id
  exact spa5r_scale (by nlinarith [mul_pos_of_neg_of_neg hY hN]) key

theorem spa5r_N7_neg {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aW F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) :
    ⟪F.N 7, spa5r_MD x (F.N 3)⟫ < 0 := by
  obtain ⟨u, v, hu, ha, hb, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  obtain ⟨hc1p, hs0, hP, hb1, hAB⟩ := spa5n_frame1 hT hn hNT hd hdec ht hx1
  have hwB := spa5o_wB_geom hT hn hNT hd
  obtain ⟨h4, h5, hN⟩ := spa5r_N3facts F
  have e2 : x 2 - x 0 = α • (x 4 - x 0) + β • (x 5 - x 0) + (1 : ℝ) • (x 6 - x 0) := by
    rw [one_smul, ← hd]; abel
  have e3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) + (0 : ℝ) • (x 6 - x 0) := by rw [hdec]; simp
  have w4 : ⟪x 4 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w]
  have wB : ⟪x 5 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w, real_inner_comm (x 4 - x 0)]
  have hww : 0 < α * ⟪x 4 - x 0, x 2 - x 6⟫ + β * ⟪x 5 - x 0, x 2 - x 6⟫ := by
    rw [w4, wB]
    have : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ * (α * (α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫) +
        β * (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)) := by
      nlinarith [mul_pos (show 0 < α ^ 2 by nlinarith) (sub_pos.2 hG), sq_nonneg (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)]
    exact pos_of_mul_pos_right this hq.le
  unfold spa5r_MD
  have id := spa5r_facet_id (e4 := x 4 - x 0) (e5 := x 5 - x 0) (e6 := x 6 - x 0) (N := F.N 7)
    (N3 := F.N 3) (w := x 2 - x 6) (P := x 3 - x 2) (R := x 6 - x 2) (Y := x 0 - x 2)
    (pa := s - α) (pb := t - β) (pk := -1) (ra := -α) (rb := -β) (rk := 0) (ya := -α) (yb := -β) (yk := -1)
    (by have h : x 3 - x 2 = (x 3 - x 0) - (x 2 - x 0) := by abel
        rw [h, e3, e2]; module)
    (by have h : x 6 - x 2 = -(x 2 - x 6) := by abel
        rw [h, hd]; module)
    (by have h : x 0 - x 2 = -(x 2 - x 0) := by abel
        rw [h, e2]; module)
    h4 h5 (spa5r_ort F 7 3 2 (by decide) (by decide)) (spa5r_ort F 7 6 2 (by decide) (by decide))
  have hY := spa5r_negg F 7 0 2 (by decide) (by decide)
  generalize ⟪F.N 7, det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) • cross (x 2 - x 6) (F.N 3)⟫ = X at id ⊢
  have key : X * (s * β - t * α) = ⟪F.N 7, x 0 - x 2⟫ * (⟪F.N 3, x 6 - x 0⟫ *
      (-(α * ⟪x 4 - x 0, x 2 - x 6⟫ + β * ⟪x 5 - x 0, x 2 - x 6⟫))) := by
    linear_combination id
  exact spa5r_neg_of_pos_neg (by nlinarith) (mul_neg_of_neg_of_pos hY (mul_pos_of_neg_of_neg hN (by linarith))) key


theorem spa5r_N8_neg {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aW F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) (hst : 1 < s + t) :
    ⟪F.N 8, spa5r_MD x (F.N 3)⟫ < 0 := by
  obtain ⟨u, v, hu, ha, hb, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  obtain ⟨hc1p, hs0, hP, hb1, hAB⟩ := spa5n_frame1 hT hn hNT hd hdec ht hx1
  have hwB := spa5o_wB_geom hT hn hNT hd
  obtain ⟨h4, h5, hN⟩ := spa5r_N3facts F
  have e2 : x 2 - x 0 = α • (x 4 - x 0) + β • (x 5 - x 0) + (1 : ℝ) • (x 6 - x 0) := by
    rw [one_smul, ← hd]; abel
  have e3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) + (0 : ℝ) • (x 6 - x 0) := by rw [hdec]; simp
  have w4 : ⟪x 4 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w]
  have wB : ⟪x 5 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w, real_inner_comm (x 4 - x 0)]
  have hww : 0 < α * ⟪x 4 - x 0, x 2 - x 6⟫ + β * ⟪x 5 - x 0, x 2 - x 6⟫ := by
    rw [w4, wB]
    have : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ * (α * (α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫) +
        β * (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)) := by
      nlinarith [mul_pos (show 0 < α ^ 2 by nlinarith) (sub_pos.2 hG), sq_nonneg (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)]
    exact pos_of_mul_pos_right this hq.le
  unfold spa5r_MD
  have hz : ⟪x 4, x 2 - x 6⟫ < ⟪x 3, x 2 - x 6⟫ := spa5n_w34_geom hT hn hNT hd hdec hst hwB
  have hz' : ⟪x 4 - x 3, x 2 - x 6⟫ < 0 := by rw [inner_sub_left]; linarith
  have hz2 : ⟪x 4 - x 3, x 2 - x 6⟫ = (1 - s) * ⟪x 4 - x 0, x 2 - x 6⟫ - t * ⟪x 5 - x 0, x 2 - x 6⟫ := by
    have : x 4 - x 3 = (1 - s) • (x 4 - x 0) + (-t) • (x 5 - x 0) := by
      have h : x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) := by abel
      rw [h, hdec]; module
    rw [this, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  have id := spa5r_facet_id (e4 := x 4 - x 0) (e5 := x 5 - x 0) (e6 := x 6 - x 0) (N := F.N 8)
    (N3 := F.N 3) (w := x 2 - x 6) (P := x 4 - x 3) (R := x 6 - x 3) (Y := x 0 - x 3)
    (pa := 1 - s) (pb := -t) (pk := 0) (ra := -s) (rb := -t) (rk := 1) (ya := -s) (yb := -t) (yk := 0)
    (by have h : x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) := by abel
        rw [h, e3]; module)
    (by have h : x 6 - x 3 = (x 6 - x 0) - (x 3 - x 0) := by abel
        rw [h, e3]; module)
    (by have h : x 0 - x 3 = -(x 3 - x 0) := by abel
        rw [h, e3]; module)
    h4 h5 (spa5r_ort F 8 4 3 (by decide) (by decide)) (spa5r_ort F 8 6 3 (by decide) (by decide))
  have hY := spa5r_negg F 8 0 3 (by decide) (by decide)
  generalize ⟪F.N 8, det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) • cross (x 2 - x 6) (F.N 3)⟫ = X at id ⊢
  have key : X * t = ⟪F.N 8, x 0 - x 3⟫ * (⟪F.N 3, x 6 - x 0⟫ * ((1 - s) * ⟪x 4 - x 0, x 2 - x 6⟫ - t * ⟪x 5 - x 0, x 2 - x 6⟫)) := by
    linear_combination id
  rw [← hz2] at key
  exact spa5r_neg_of_pos_neg ht (mul_neg_of_neg_of_pos hY (mul_pos_of_neg_of_neg hN hz')) key

theorem spa5r_N5_iff {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aW F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) (hc1 : c1 ≤ 1) :
    (0 < ⟪F.N 5, spa5r_MD x (F.N 3)⟫ ↔ c1 < 1) ∧ (⟪F.N 5, spa5r_MD x (F.N 3)⟫ = 0 ↔ c1 = 1) := by
  obtain ⟨u, v, hu, ha, hb, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  obtain ⟨hc1p, hs0, hP, hb1, hAB⟩ := spa5n_frame1 hT hn hNT hd hdec ht hx1
  have hwB := spa5o_wB_geom hT hn hNT hd
  obtain ⟨h4, h5, hN⟩ := spa5r_N3facts F
  have e2 : x 2 - x 0 = α • (x 4 - x 0) + β • (x 5 - x 0) + (1 : ℝ) • (x 6 - x 0) := by
    rw [one_smul, ← hd]; abel
  have e3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) + (0 : ℝ) • (x 6 - x 0) := by rw [hdec]; simp
  have w4 : ⟪x 4 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w]
  have wB : ⟪x 5 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w, real_inner_comm (x 4 - x 0)]
  have hww : 0 < α * ⟪x 4 - x 0, x 2 - x 6⟫ + β * ⟪x 5 - x 0, x 2 - x 6⟫ := by
    rw [w4, wB]
    have : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ * (α * (α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫) +
        β * (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)) := by
      nlinarith [mul_pos (show 0 < α ^ 2 by nlinarith) (sub_pos.2 hG), sq_nonneg (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)]
    exact pos_of_mul_pos_right this hq.le
  unfold spa5r_MD
  have id := spa5r_facet_id (e4 := x 4 - x 0) (e5 := x 5 - x 0) (e6 := x 6 - x 0) (N := F.N 5)
    (N3 := F.N 3) (w := x 2 - x 6) (P := x 2 - x 1) (R := x 6 - x 1) (Y := x 0 - x 1)
    (pa := α - a) (pb := β - b) (pk := 1 - c1) (ra := -a) (rb := -b) (rk := 1 - c1) (ya := -a) (yb := -b) (yk := -c1)
    (by have h : x 2 - x 1 = (x 2 - x 0) - (x 1 - x 0) := by abel
        rw [h, e2, hx1]; module)
    (by have h : x 6 - x 1 = (x 6 - x 0) - (x 1 - x 0) := by abel
        rw [h, hx1]; module)
    (by have h : x 0 - x 1 = -(x 1 - x 0) := by abel
        rw [h, hx1]; module)
    h4 h5 (spa5r_ort F 5 2 1 (by decide) (by decide)) (spa5r_ort F 5 6 1 (by decide) (by decide))
  have hY := spa5r_negg F 5 0 1 (by decide) (by decide)
  generalize ⟪F.N 5, det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) • cross (x 2 - x 6) (F.N 3)⟫ = X at id ⊢
  have key : X * (b * α - a * β) = (⟪F.N 5, x 0 - x 1⟫ * ⟪F.N 3, x 6 - x 0⟫ *
      (α * ⟪x 4 - x 0, x 2 - x 6⟫ + β * ⟪x 5 - x 0, x 2 - x 6⟫)) * (1 - c1) := by
    linear_combination id
  exact spa5r_N5_sign (by nlinarith) (mul_pos (mul_pos_of_neg_of_neg hY hN) hww) hc1 key


/-- `a < 0` and `0 < b` (facets 016 and 046 rows of `x1 - x0 = a e4 + b e5 + c1 e6`). -/
theorem spa5r_ab {F : S0xFac 9 s0x_S24 x} {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) : a < 0 ∧ 0 < b := by
  have r4 := congrArg (fun w => ⟪F.N 4, w⟫) hx1
  simp only [inner_add_right, real_inner_smul_right] at r4
  rw [spa5r_ort F 4 4 0 (by decide) (by decide), spa5r_ort F 4 6 0 (by decide) (by decide)] at r4
  have n1 := spa5r_negg F 4 1 0 (by decide) (by decide)
  have n5 := spa5r_negg F 4 5 0 (by decide) (by decide)
  have hb : 0 < b := by nlinarith
  have r1 := congrArg (fun w => ⟪F.N 1, w⟫) hx1
  simp only [inner_add_right, real_inner_smul_right] at r1
  rw [spa5r_ort F 1 1 0 (by decide) (by decide), spa5r_ort F 1 6 0 (by decide) (by decide)] at r1
  have m4 := spa5r_negg F 1 4 0 (by decide) (by decide)
  have m5 := spa5r_negg F 1 5 0 (by decide) (by decide)
  refine ⟨?_, hb⟩
  by_contra ha; push Not at ha
  nlinarith [mul_nonneg ha (neg_nonneg.2 m4.le), mul_pos hb (neg_pos.2 m5)]

/-- `⟪N046, w⟫ < 0` (at `w4 = 0` the level `-w` gives 046 `+`). -/
theorem spa5r_N4w_neg {F : S0xFac 9 s0x_S24 x} {α β : ℝ} (hβ : 0 < β)
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) : ⟪F.N 4, x 2 - x 6⟫ < 0 := by
  rw [hd, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    spa5r_ort F 4 4 0 (by decide) (by decide)]
  have := spa5r_negg F 4 5 0 (by decide) (by decide)
  nlinarith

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

/-- The `Tq = be` identity, geometric: `-al ⟪x4 - x6, w⟫ = (u-1) ⟪w, w⟫ - wB (Tq - be)`. -/
theorem spa5r_Tq_geom {α β u v : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (ha : ⟪x 4 - x 0, x 6 - x 0⟫ = u * ⟪x 4 - x 0, x 4 - x 0⟫ + v * ⟪x 4 - x 0, x 5 - x 0⟫)
    (hb : ⟪x 5 - x 0, x 6 - x 0⟫ = u * ⟪x 4 - x 0, x 5 - x 0⟫ + v * ⟪x 5 - x 0, x 5 - x 0⟫) :
    -α * ⟪x 4 - x 6, x 2 - x 6⟫ = (u - 1) * ⟪x 2 - x 6, x 2 - x 6⟫ -
      ⟪x 5 - x 0, x 2 - x 6⟫ * (u * β + v * (-α) - β) := by
  have e46 : x 4 - x 6 = (x 4 - x 0) - (x 6 - x 0) := by abel
  have hww : ⟪x 2 - x 6, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 2 - x 6⟫ + β * ⟪x 5 - x 0, x 2 - x 6⟫ := by
    nth_rewrite 1 [hd]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have w4 : ⟪x 4 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w]
  have wB : ⟪x 5 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, spa5n_inner_w, real_inner_comm (x 4 - x 0)]
  have w6 : ⟪x 6 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 6 - x 0⟫ + β * ⟪x 5 - x 0, x 6 - x 0⟫ := by
    rw [hd, spa5n_inner_w, real_inner_comm (x 6 - x 0) (x 4 - x 0), real_inner_comm (x 6 - x 0) (x 5 - x 0)]
  rw [e46, inner_sub_left, hww, w6, ha, hb]
  rw [w4, wB]
  ring

/-- `N ⊥ w, N3, w × N3`, `w ⊥ N3`, `w ≠ 0`, `N3 ≠ 0` give `N = 0`. -/
theorem spa5r_perp3 {N w N3 : ℝ³} (h1 : ⟪N, w⟫ = 0) (h2 : ⟪N, N3⟫ = 0) (h3 : ⟪N, cross w N3⟫ = 0)
    (hw : ⟪w, N3⟫ = 0) (hw0 : 0 < ⟪w, w⟫) (hN0 : 0 < ⟪N3, N3⟫) : N = 0 := by
  have V := spa5r_V (Y := cross w N3) h1 h2
  have b := spa5n_binet w N3 w N3
  rw [h3, zero_smul] at V
  have hp : 0 < det3 w N3 (cross w N3) := by
    unfold det3
    have hw' : ⟪N3, w⟫ = 0 := by rw [real_inner_comm]; exact hw
    rw [b, hw, hw']
    nlinarith [mul_pos hw0 hN0]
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

set_option maxHeartbeats 4000000 in
/-- The full cell: view `D'` (gate false) / `D` (gate true) closed through `spa5r_cover`. -/
theorem spa5r_cell {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aW F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hst : 1 < s + t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0))
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x)
    {lam mu h : ℝ} (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (hX : x 6 - x 0 + lam • (x 2 - x 6) = (1 - mu) • (x 4 - x 0) + mu • (x 5 - x 0) + h • F.N 3) :
    Gen.LexAny F := by
  obtain ⟨u, v, hu, ha, hb, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  obtain ⟨hT1, hT2⟩ := spa5n_Tq_geom hT hn hNT hd ha hb hm hm1 hX
  obtain ⟨hc1p, hs0, hP, hb1, hAB⟩ := spa5n_frame1 hT hn hNT hd hdec ht hx1
  have hc1 := spa5p_c1_le (F := F) hd hdec hs0 ht h4 h5 hω hx1
  have hwB := spa5o_wB_geom hT hn hNT hd
  have hule := spa5n_ule_geom hT hn hNT hd ha hb hm hm1 hX hwB
  have hsum := spa5_sum_neg F hd hT.1.1
  have hF := spa5m_F235_geom F hs0 hd hdec
  have hlt := spa5n_Tq_lt (Tq := u * β + v * (-α)) (A := -α) (be := β) (s := s) (t := t) hT2
    (by linarith)
  obtain ⟨hab_a, hab_b⟩ := spa5r_ab (F := F) hx1
  obtain ⟨hN3a, hN3b, hN⟩ := spa5r_N3facts F
  have hpos := spa5_Om_D_pos F
  have hDt : det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos
  obtain ⟨T, hTd⟩ : ∃ T, T = u * β + v * (-α) := ⟨_, rfl⟩
  rw [← hTd] at hT1 hT2 hlt
  have hTpos : 0 < T := by linarith
  have hGm : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2 := by linarith
  obtain ⟨K, hKd⟩ : ∃ K, K = ⟪F.N 3, x 6 - x 0⟫ *
      (⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2) := ⟨_, rfl⟩
  have hK : K < 0 := by rw [hKd]; exact mul_neg_of_neg_of_pos hN hGm
  have dep : ∀ (pa pb pk : ℝ) (y : ℝ³), y = pa • (x 4 - x 0) + pb • (x 5 - x 0) + pk • (x 6 - x 0) →
      ⟪y, spa5r_MD x (F.N 3)⟫ = K * (pa * β - pb * α + pk * T) := by
    intro pa pb pk y hy
    rw [spa5r_depth (F := F) hd ha hb hy, hKd, hTd]; ring
  have dv : ∀ (i : Fin 7) (pa pb pk : ℝ), x i - x 6 = pa • (x 4 - x 0) + pb • (x 5 - x 0) + pk • (x 6 - x 0) →
      ⟪x i, spa5r_MD x (F.N 3)⟫ = ⟪x 6, spa5r_MD x (F.N 3)⟫ + K * (pa * β - pb * α + pk * T) := by
    intro i pa pb pk hy
    have := dep pa pb pk _ hy
    rw [inner_sub_left] at this; linarith
  have v0 := dv 0 0 0 (-1) (by module)
  have v1 := dv 1 a b (c1 - 1) (by
    have : x 1 - x 6 = (x 1 - x 0) - (x 6 - x 0) := by abel
    rw [this, hx1]; module)
  have v3 := dv 3 s t (-1) (by
    have : x 3 - x 6 = (x 3 - x 0) - (x 6 - x 0) := by abel
    rw [this, hdec]; module)
  have v4 := dv 4 1 0 (-1) (by module)
  have v5 := dv 5 0 1 (-1) (by module)
  have v2 : ⟪x 2, spa5r_MD x (F.N 3)⟫ = ⟪x 6, spa5r_MD x (F.N 3)⟫ := by
    have := spa5r_wMD x (F.N 3); rw [inner_sub_left] at this; linarith
  have hN3w : ⟪F.N 3, x 2 - x 6⟫ = 0 := by
    rw [hd, inner_add_right, real_inner_smul_right, real_inner_smul_right, hN3a, hN3b]; ring
  have hN3w' : ⟪F.N 3, x 6 - x 2⟫ = 0 := by
    rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_right, hN3w, neg_zero]
  have hww0 : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := by
    have w4 : ⟪x 4 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫ := by
      rw [hd, spa5n_inner_w]
    have wB : ⟪x 5 - x 0, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ := by
      rw [hd, spa5n_inner_w, real_inner_comm (x 4 - x 0)]
    have hww : ⟪x 2 - x 6, x 2 - x 6⟫ = α * ⟪x 4 - x 0, x 2 - x 6⟫ + β * ⟪x 5 - x 0, x 2 - x 6⟫ := by
      nth_rewrite 1 [hd]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [hww, w4, wB]
    have key : ⟪x 5 - x 0, x 5 - x 0⟫ * (α * (α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫) +
        β * (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)) =
        (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫) ^ 2 +
          α ^ 2 * (⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2) := by ring
    have : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ * (α * (α * ⟪x 4 - x 0, x 4 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫) +
        β * (α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫)) := by
      rw [key]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_neg (by linarith)) hGm)
    exact pos_of_mul_pos_right this hq.le
  have hN30 : 0 < ⟪F.N 3, F.N 3⟫ := by
    refine real_inner_self_pos.2 ?_
    intro h0; rw [h0] at hN; simp at hN
  have hwN : ⟪x 2 - x 6, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact hN3w
  -- facet signs
  have f0 := spa5r_N0_pos hT hn hNT hd hdec ht hx1
  have f2 := spa5r_N2_pos hT hn hNT hd hdec ht hx1
  have f7 := spa5r_N7_neg hT hn hNT hd hdec ht hx1
  have f8 := spa5r_N8_neg hT hn hNT hd hdec ht hx1 hst
  have f3 := spa5r_N3MD x (F.N 3)
  obtain ⟨k1, hk1, e1⟩ := spa5r_N1_eq hT hn hNT hd hdec ht hx1
  obtain ⟨k4, hk4, e4⟩ := spa5r_N4_eq hT hn hNT hd hdec ht hx1
  have f5 := spa5r_N5_iff hT hn hNT hd hdec ht hx1 hc1
  have n4w := spa5r_N4w_neg (F := F) (by linarith) hd
  have hN5g : ⟪F.N 5, F.N 3⟫ < 0 := spa5n_N126_geom hT hn hNT hd hdec ht hx1 hc1 hm hm1 hX
  have hW : 0 < ⟪x 5 - x 0, x 2 - x 6⟫ := hwB
  -- lex trichotomy of facets
  have nz : ∀ i : Fin 9, F.N i ≠ 0 → ∀ (w' : ℝ³) (hw' : w' = x 2 - x 6 ∨ w' = x 6 - x 2),
      ¬ (⟪F.N i, spa5r_MD x (F.N 3)⟫ = 0 ∧ ⟪F.N i, F.N 3⟫ = 0 ∧ ⟪F.N i, w'⟫ = 0) := by
    intro i hi w' hw' ⟨c1', c2', c3'⟩
    have c3'' : ⟪F.N i, x 2 - x 6⟫ = 0 := by
      rcases hw' with rfl | rfl
      · exact c3'
      · rw [show x 2 - x 6 = -(x 6 - x 2) by abel, inner_neg_right, c3', neg_zero]
    exact spa5r_notall0 hi hDt hwN hww0 hN30 c1' c2' c3''
  have n1 : F.N 1 ≠ 0 := spa5r_N_ne 1 4 0 (by decide) (by decide)
  have n4 : F.N 4 ≠ 0 := spa5r_N_ne 4 1 0 (by decide) (by decide)
  have n6 : F.N 6 ≠ 0 := spa5r_N_ne 6 0 2 (by decide) (by decide)
  have n5 : F.N 5 ≠ 0 := spa5r_N_ne 5 0 1 (by decide) (by decide)
  set MD := spa5r_MD x (F.N 3) with hMDd
  have hneg : ∀ y : ℝ³, ⟪y, x 6 - x 2⟫ = -⟪y, x 2 - x 6⟫ := by
    intro y; rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_right]
  have triDp : ∀ i : Fin 9, F.N i ≠ 0 →
      FacLex F levDp ![MD, 0, 0] i true ∨ FacLex F levDp ![MD, 0, 0] i false := by
    intro i hi
    rcases spa5r_lex_tri (a := ⟪F.N i, MD⟫) (b := ⟪F.N i, -F.N 3⟫) (c := ⟪F.N i, x 6 - x 2⟫) (by
      rintro ⟨c1', c2', c3'⟩
      refine nz i hi (x 6 - x 2) (Or.inr rfl) ⟨c1', ?_, c3'⟩
      rw [inner_neg_right] at c2'; linarith) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have triD : ∀ i : Fin 9, F.N i ≠ 0 →
      FacLex F levD ![MD, 0, 0] i true ∨ FacLex F levD ![MD, 0, 0] i false := by
    intro i hi
    rcases spa5r_lex_tri (a := ⟪F.N i, MD⟫) (b := ⟪F.N i, x 6 - x 2⟫) (c := ⟪F.N i, F.N 3⟫) (by
      rintro ⟨c1', c2', c3'⟩
      exact nz i hi (x 6 - x 2) (Or.inr rfl) ⟨c1', c3', c2'⟩) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hw4Dp : FacLex F levDp ![MD, 0, 0] 4 true → ⟪x 4 - x 0, x 2 - x 6⟫ ≤ 0 := by
    intro hh
    have hh' : LexPos3 ⟪F.N 4, MD⟫ ⟪F.N 4, -F.N 3⟫ ⟪F.N 4, x 6 - x 2⟫ := hh
    rw [e4] at hh'
    rcases hh' with p | ⟨p, -⟩
    · by_contra hc; push Not at hc; nlinarith [mul_pos hk4 hc]
    · have := (mul_eq_zero.1 p).resolve_left hk4.ne'; linarith
  have hsel : ⟪x 4 - x 0, x 2 - x 6⟫ ≤ 0 → 0 < a * ⟪x 4 - x 0, x 2 - x 6⟫ + b * ⟪x 5 - x 0, x 2 - x 6⟫ :=
    fun hw => spa5r_sel hab_a hab_b hw hW
  have d35 : ⟪x 3, MD⟫ < ⟪x 5, MD⟫ := by
    rw [v3, v5]
    have := spa5r_cmp hK (show (0 * β - 1 * α + -1 * T) < (s * β - t * α + -1 * T) by linarith)
    linarith
  have d40 : ⟪x 4, MD⟫ < ⟪x 0, MD⟫ := by
    rw [v4, v0]
    have := spa5r_cmp hK (show (0 * β - 0 * α + -1 * T) < (1 * β - 0 * α + -1 * T) by linarith)
    linarith
  have d60 : ⟪x 6, MD⟫ < ⟪x 0, MD⟫ := by
    rw [v0]; nlinarith [mul_neg_of_neg_of_pos hK hTpos]
  have d61 : ⟪x 6, MD⟫ < ⟪x 1, MD⟫ := by
    rw [v1]
    have : a * β - b * α + (c1 - 1) * T < 0 := by linarith [mul_nonneg (sub_nonneg.2 hc1) hTpos.le]
    have := mul_pos_of_neg_of_neg hK this
    linarith
  have d26 : ⟪x 2, MD⟫ = ⟪x 6, MD⟫ := v2
  have d26N : ⟪x 2, F.N 3⟫ = ⟪x 6, F.N 3⟫ := by
    rw [inner_sub_right] at hN3w
    have c2 := real_inner_comm (x 2) (F.N 3)
    have c6 := real_inner_comm (x 6) (F.N 3)
    linarith
  refine spa5r_cover (MD := MD) (T = β ∧ ⟪x 4 - x 0, x 2 - x 6⟫ ≤ 0) (fun hB => ?_) (fun hB => ?_)
  · -- view D'
    refine ⟨f0, f2, f3, f7, f8, ?_, triDp 1 n1, triDp 4 n4, triDp 6 n6, ?_, d35, ?_, d26, d26N, d40, d60, d61, ?_⟩
    · show LexPos3 ⟪F.N 5, MD⟫ ⟪F.N 5, -F.N 3⟫ ⟪F.N 5, x 6 - x 2⟫
      rcases hc1.lt_or_eq with hlt1 | heq
      · exact Or.inl (f5.1.2 hlt1)
      · refine Or.inr ⟨f5.2.2 heq, Or.inl ?_⟩
        rw [inner_neg_right]; linarith
    · rintro ⟨h4t, h1f⟩
      have hZ := hsel (hw4Dp h4t)
      have h1f' : LexPos3 (-⟪F.N 1, MD⟫) (-⟪F.N 1, -F.N 3⟫) (-⟪F.N 1, x 6 - x 2⟫) := h1f
      rw [e1] at h1f'
      rcases h1f' with p | ⟨p, -⟩
      · nlinarith [mul_pos hk1 hZ]
      · nlinarith [mul_pos hk1 hZ]
    · rw [v5, v2]
      have := spa5r_cmp_le hK (show (0 : ℝ) ≤ 0 * β - 1 * α + -1 * T by linarith)
      linarith
    · intro h4t
      have hw := hw4Dp h4t
      have hbT : β < T := lt_of_le_of_ne hT1 (fun h => hB ⟨h.symm, hw⟩)
      rw [v4]
      have := mul_pos_of_neg_of_neg hK (show 1 * β - 0 * α + -1 * T < 0 by linarith)
      linarith
  · -- view D
    obtain ⟨hTb, hw4⟩ := hB
    have hZ := hsel hw4
    have hww' := spa5r_Tq_geom hd ha hb
    rw [← hTd] at hww'
    have hY : 0 < ⟪x 4 - x 6, x 2 - x 6⟫ := by
      have : 0 < -α * ⟪x 4 - x 6, x 2 - x 6⟫ := by
        rw [hww', hTb, sub_self, mul_zero, sub_zero]; exact mul_pos (sub_pos.2 hu) hww0
      exact pos_of_mul_pos_right this (by linarith)
    have hY2 : 0 < -α * (⟪x 2 - x 6, x 2 - x 6⟫ - ⟪x 4 - x 6, x 2 - x 6⟫) := by
      have e : -α * (⟪x 2 - x 6, x 2 - x 6⟫ - ⟪x 4 - x 6, x 2 - x 6⟫) = (-α - u + 1) * ⟪x 2 - x 6, x 2 - x 6⟫ := by
        rw [mul_sub, hww', hTb]; ring
      rw [e]; exact mul_pos (by linarith) hww0
    have hY3 := pos_of_mul_pos_right hY2 (by linarith)
    refine ⟨f0, ?_, f2, f3, hN3w', f7, f8, ?_, triD 5 n5, triD 6 n6, d35, ?_, ?_, ?_, d40, d60, d61, v2, ?_, ?_, ?_⟩
    · rw [e1]; exact mul_pos hk1 hZ
    · show LexPos3 ⟪F.N 4, MD⟫ ⟪F.N 4, x 6 - x 2⟫ ⟪F.N 4, F.N 3⟫
      rw [e4]
      rcases hw4.lt_or_eq with hlt1 | heq
      · exact Or.inl (mul_pos hk4 (by linarith))
      · refine Or.inr ⟨by rw [heq]; ring, Or.inl ?_⟩
        rw [hneg]; linarith
    · rw [v5, v2]
      have := mul_neg_of_neg_of_pos hK (show 0 < 0 * β - 1 * α + -1 * T by linarith)
      linarith
    · rw [v3, v4]
      have := spa5r_cmp hK (show (1 * β - 0 * α + -1 * T) < (s * β - t * α + -1 * T) by linarith)
      linarith
    · rw [v5, v4]
      have := spa5r_cmp hK (show (1 * β - 0 * α + -1 * T) < (0 * β - 1 * α + -1 * T) by linarith)
      linarith
    · have h0 : (1 : ℝ) * β - 0 * α + -1 * T = 0 := by linarith
      rw [v4, h0]; ring
    · rw [hneg, hneg]
      rw [inner_sub_left] at hY
      linarith
    · rw [hneg, hneg]
      rw [inner_sub_left, inner_sub_left] at hY3
      linarith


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
