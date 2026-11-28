module

public import Minimality.Type24OffOB1DW8

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the mirror stratum `DwRA45M` is Edge-Plane (job OSPEC39)

nopert229 notes/OPENSPECIAL-STRATEGY.md section 2za (numerics: tools/genleaves/runs/ospec39, spec from OSPEC38,
section 2z).  `dw9_ra45G` (OSPEC37) left `DwRA45M`, the double-wall corner `DwRA45` on the mirror stratum
`⟪x 3 - x 0, x 2 - x 6⟫ = 0`.  There one explicit Edge-Plane certificate exists:

- **The frame** (`dwm_frame`): `q = x 2 - x 6`, `p = (x 2 - x 1) + (x 6 - x 1)`, `n = x 4 - x 6` are pairwise
  orthogonal (`|x 2 - x 1| = |x 6 - x 1|` from the two right top angles and the mirror), and
  `x 0 - x 1 = n - c p`, `x 3 - x 1 = n + d p` (`c = oblX2 x 4 > 0`), with `|q|² = (2c + 1)(2d - 1)|p|²` (the right
  angle at `4`); off `OB1` (with `σ < 0`) `|q|² < |p|²`.  In the chart of section 2z: `q = (2a, 0, 0)`,
  `p = (0, 2(k - m), 0)`, `n = (0, 0, h)`.
- **The view** `w = -(2P) q + (P + Q) p - ε n` (`P = |p|²`, `Q = |q|²`, small `ε > 0`): horizontal at `ε = 0`, inside
  the window `a/(k - m) < X/Y < (k - m)/a` of section 2z; cell `cellEPM` (rim `0 4 3 5 2 1`, up
  `016 046 126 235 236 346`), vertex `6` hidden in the triangle `1 2 5`, base edge `2 → 1`.
- **The rows** (`epm_rows`, Lemma EPM): with `ζ = P (P - Q) / 2`, `L0 = P Q ((4c + 1) P - Q) / 4`, `Δ = det3 q p n`:
  `α = Δ ζ L0 / 2`, `μ = Δ L0`, `s = ε Δ² ((c + 1)/2) (ζ + 2 P Q) ⟪x 1 - x 2, w⟫ / |w|²`.  The six rows on the top
  edges `0 4`, `4 3`, `3 5` vanish at `ε = 0` (the top vertices are collinear on the screen); their first order is
  `Δ²` times a sum of positive products (e.g. `(c + 1)/2 · L0 · (c + 1/2) · ζ` for the row `(0 4, 0)`); the four
  rows on the edges `5 2`, `1 0` are positive at `ε = 0`.
- No letter: the certificate needs only the double wall with right top angles (`DwRA45`), `τ = 0`, `σ < 0`, the
  mirror, off `OB1`; not `DwRA45G` (sampled: it certifies on all 3000 sampled `a = b` points, lex or not).

Residue: the double-wall piece is empty (`dw_piece_empty`); `Q45ResWQZ` / **`OpenSpecialQZ`**
(`openSpecialQZ_iff_QY`), `Q45ResWR2Z` / **`OpenSpecialR2Z`** (`openSpecialR2Z_iff_R2Y`); chains `..._QZ`, `..._R2Z`.
-/

namespace Minimality.T24.OSpec

open Minimality.T24.Cell

variable {x : Fin 7 → ℝ³}

/-! ### Frame algebra -/

/-- A vector in the frame `(q, p, n)`. -/
noncomputable def frv (q p n : ℝ³) (A B C : ℝ) : ℝ³ := A • q + B • p + C • n

theorem frv_sub (q p n : ℝ³) (A B C A' B' C' : ℝ) :
    frv q p n A B C - frv q p n A' B' C' = frv q p n (A - A') (B - B') (C - C') := by
  unfold frv; module

theorem inner_frv {q p n : ℝ³} (hpq : ⟪p, q⟫ = 0) (hpn : ⟪p, n⟫ = 0) (hqn : ⟪q, n⟫ = 0) (A B C A' B' C' : ℝ) :
    ⟪frv q p n A B C, frv q p n A' B' C'⟫ = A * A' * ⟪q, q⟫ + B * B' * ⟪p, p⟫ + C * C' * ⟪n, n⟫ := by
  have hqp : ⟪q, p⟫ = 0 := by rw [real_inner_comm]; exact hpq
  have hnp : ⟪n, p⟫ = 0 := by rw [real_inner_comm]; exact hpn
  have hnq : ⟪n, q⟫ = 0 := by rw [real_inner_comm]; exact hqn
  simp only [frv, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hpq, hpn, hqn,
    hqp, hnp, hnq]
  ring

theorem det3_frv (q p n : ℝ³) (a0 a2 a6 b0 b2 b6 c0 c2 c6 : ℝ) :
    Split.det3 (frv q p n a0 a2 a6) (frv q p n b0 b2 b6) (frv q p n c0 c2 c6) =
      (a0 * (b2 * c6 - b6 * c2) - a2 * (b0 * c6 - b6 * c0) + a6 * (b0 * c2 - b2 * c0)) * Split.det3 q p n :=
  det3_obl q p n a0 a2 a6 b0 b2 b6 c0 c2 c6

/-! ### One Edge-Plane row along `w0 - ε n` -/

/-- An Edge-Plane row with `s = ε K ⟪D, w⟫ / |w|²`: the spin part is `ε K (⟪E, d⟫ ⟪D, w⟫ - ⟪E, D⟫ ⟪d, w⟫)`. -/
theorem epm_row_eq (E d D w : ℝ³) (α μ K ε : ℝ) (hD : ⟪D, w⟫ ≠ 0) :
    (α + μ * ⟪d, w⟫) * Split.det3 E D w + (ε * K * ⟪D, w⟫ / ⟪w, w⟫) *
      (Split.det3 E (cross w d) w + (⟪d, w⟫ / ⟪D, w⟫) * Split.det3 E (cross D w) w) =
    (α + μ * ⟪d, w⟫) * Split.det3 E D w + ε * K * (⟪E, d⟫ * ⟪D, w⟫ - ⟪E, D⟫ * ⟪d, w⟫) := by
  have hw : ⟪w, w⟫ ≠ 0 := by
    intro h; apply hD; rw [inner_self_eq_zero.1 h, inner_zero_right]
  have e1 : Split.det3 E (cross w d) w = ⟪w, w⟫ * ⟪d, E⟫ - ⟪d, w⟫ * ⟪E, w⟫ := by
    simp only [Split.det3, Split.inner3, Split.cross_0, Split.cross_1, Split.cross_2]; ring
  have e2 : Split.det3 E (cross D w) w = ⟪D, w⟫ * ⟪E, w⟫ - ⟪w, w⟫ * ⟪E, D⟫ := by
    simp only [Split.det3, Split.inner3, Split.cross_0, Split.cross_1, Split.cross_2]; ring
  rw [e1, e2, real_inner_comm d E]
  field_simp
  ring

theorem epm_ev_side {α μ K z0 zn T0 Tn Ed ED zD : ℝ} (h : 0 < (α + μ * z0) * T0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < (α + μ * (z0 - ε * zn)) * (T0 - ε * Tn) + ε * K * (Ed * zD - ED * (z0 - ε * zn)) := by
  have hc : Continuous fun ε : ℝ =>
      (α + μ * (z0 - ε * zn)) * (T0 - ε * Tn) + ε * K * (Ed * zD - ED * (z0 - ε * zn)) := by fun_prop
  have ht : Tendsto (fun ε : ℝ => (α + μ * (z0 - ε * zn)) * (T0 - ε * Tn) + ε * K * (Ed * zD - ED * (z0 - ε * zn)))
      (𝓝 0) (𝓝 ((α + μ * z0) * T0)) := by
    convert hc.tendsto 0 using 2; ring
  exact nhdsWithin_le_nhds (ht.eventually (lt_mem_nhds h))

theorem epm_ev_top {α μ K z0 zn Tn Ed ED zD : ℝ} (h : 0 < -(α + μ * z0) * Tn + K * (Ed * zD - ED * z0)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < (α + μ * (z0 - ε * zn)) * (0 - ε * Tn) + ε * K * (Ed * zD - ED * (z0 - ε * zn)) := by
  have hc : Continuous fun ε : ℝ => -(α + μ * (z0 - ε * zn)) * Tn + K * (Ed * zD - ED * (z0 - ε * zn)) := by
    fun_prop
  have ht : Tendsto (fun ε : ℝ => -(α + μ * (z0 - ε * zn)) * Tn + K * (Ed * zD - ED * (z0 - ε * zn))) (𝓝 0)
      (𝓝 (-(α + μ * z0) * Tn + K * (Ed * zD - ED * z0))) := by
    convert hc.tendsto 0 using 2; ring
  filter_upwards [nhdsWithin_le_nhds (ht.eventually (lt_mem_nhds h)), self_mem_nhdsWithin] with ε h1 h2
  have h2' : (0 : ℝ) < ε := h2
  have e : (α + μ * (z0 - ε * zn)) * (0 - ε * Tn) + ε * K * (Ed * zD - ED * (z0 - ε * zn)) =
      ε * (-(α + μ * (z0 - ε * zn)) * Tn + K * (Ed * zD - ED * (z0 - ε * zn))) := by ring
  rw [e]; exact mul_pos h2' h1

/-- **One row along `w0 - ε n`** (`⟪D, n⟫ = 0`): a row that vanishes at `ε = 0` with positive first order, or a row
positive at `ε = 0`, is positive for all small `ε > 0` (with `s = ε K ⟪D, w⟫ / |w|²`). -/
theorem epm_row_ev (E d D w0 n : ℝ³) (α μ K : ℝ) (hDn : ⟪D, n⟫ = 0) (hD0 : ⟪D, w0⟫ ≠ 0)
    (h : (Split.det3 E D w0 = 0 ∧
        0 < -(α + μ * ⟪d, w0⟫) * Split.det3 E D n + K * (⟪E, d⟫ * ⟪D, w0⟫ - ⟪E, D⟫ * ⟪d, w0⟫)) ∨
      0 < (α + μ * ⟪d, w0⟫) * Split.det3 E D w0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (α + μ * ⟪d, w0 - ε • n⟫) * Split.det3 E D (w0 - ε • n) +
      (ε * K * ⟪D, w0 - ε • n⟫ / ⟪w0 - ε • n, w0 - ε • n⟫) *
      (Split.det3 E (cross (w0 - ε • n) d) (w0 - ε • n) +
        (⟪d, w0 - ε • n⟫ / ⟪D, w0 - ε • n⟫) * Split.det3 E (cross D (w0 - ε • n)) (w0 - ε • n)) := by
  have lin : ∀ ε : ℝ, Split.det3 E D (w0 - ε • n) = Split.det3 E D w0 - ε * Split.det3 E D n := by
    intro ε; simp only [Split.det3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hDw : ∀ ε : ℝ, ⟪D, w0 - ε • n⟫ = ⟪D, w0⟫ := by
    intro ε; rw [inner_sub_right, real_inner_smul_right, hDn]; ring
  have hdw : ∀ ε : ℝ, ⟪d, w0 - ε • n⟫ = ⟪d, w0⟫ - ε * ⟪d, n⟫ := by
    intro ε; rw [inner_sub_right, real_inner_smul_right]
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (α + μ * (⟪d, w0⟫ - ε * ⟪d, n⟫)) *
      (Split.det3 E D w0 - ε * Split.det3 E D n) +
      ε * K * (⟪E, d⟫ * ⟪D, w0⟫ - ⟪E, D⟫ * (⟪d, w0⟫ - ε * ⟪d, n⟫)) := by
    rcases h with ⟨h0, h⟩ | h
    · rw [h0]; exact epm_ev_top h
    · exact epm_ev_side h
  refine key.mono fun ε hε => ?_
  rw [epm_row_eq E d D _ α μ K ε (by rw [hDw]; exact hD0), lin, hDw, hdw]
  exact hε

/-! ### The model: seven points in the frame, the view, the rows -/

/-- Frame coordinates of the vertices relative to `x 1`, coefficient of `q`. -/
noncomputable def epq : Fin 7 → ℝ := ![0, 0, 1/2, 0, -1/2, 1/2, -1/2]
/-- Coefficient of `p` (`x 0 - x 1 = n - c p`, `x 3 - x 1 = n + d p`). -/
noncomputable def epp (c d : ℝ) : Fin 7 → ℝ := ![-c, 0, 1/2, d, 1/2, 1/2, 1/2]
/-- Coefficient of `n`. -/
def epn : Fin 7 → ℝ := ![1, 0, 0, 1, 1, 1, 0]

/-- The view `w = -(2P) q + (P + Q) p - ε n`. -/
noncomputable def epW (q p n : ℝ³) (P Q ε : ℝ) : ℝ³ := frv q p n (-(2 * P)) (P + Q) 0 - ε • frv q p n 0 0 1

theorem epW_eq (q p n : ℝ³) (P Q ε : ℝ) : epW q p n P Q ε = frv q p n (-(2 * P)) (P + Q) (-ε) := by
  unfold epW frv; module

/-- `α = Δ ζ L0 / 2` (`ζ = P (P - Q) / 2`, `L0 = P Q ((4c + 1) P - Q) / 4`). -/
noncomputable def epAl (P Q c Δ : ℝ) : ℝ := Δ * (P * (P - Q) / 2 * (P * Q * ((4 * c + 1) * P - Q) / 4) / 2)
/-- `μ = Δ L0`. -/
noncomputable def epMu (P Q c Δ : ℝ) : ℝ := Δ * (P * Q * ((4 * c + 1) * P - Q) / 4)
/-- `K = Δ² ((c + 1) / 2) (ζ + 2 P Q)` (`s = ε K ⟪x 1 - x 2, w⟫ / |w|²`). -/
noncomputable def epK (P Q c Δ : ℝ) : ℝ := Δ ^ 2 * ((c + 1) / 2 * (P * (P - Q) / 2 + 2 * P * Q))

/-- The rim `0 4 3 5 2 1` of the mirror stratum. -/
def rimEPM : ZMod 6 → Fin 7 := ![0, 4, 3, 5, 2, 1]

/-- Cell of the Edge-Plane view of `DwRA45M`: rim `0 4 3 5 2 1`, up `016 046 126 235 236 346`. -/
def cellEPM : Cell24 where
  k := 6
  hk := by norm_num
  r := rimEPM
  U := {1, 4, 5, 6, 7, 8}
  inj := by unfold rimEPM; cell24_rim_inj
  cyc := by decide

/-- Positivity of a sum of products of positive factors (backtracking over the local hypotheses). -/
macro "epos" : tactic => `(tactic| first
  | solve_by_elim (maxDepth := 40) [mul_pos, add_pos, div_pos, two_pos, four_pos, three_pos, one_half_pos, zero_lt_one]
  | (refine add_pos ?_ ?_ <;>
      solve_by_elim (maxDepth := 40) [mul_pos, add_pos, div_pos, two_pos, four_pos, three_pos, one_half_pos,
        zero_lt_one]))

set_option maxHeartbeats 4000000 in
/-- **Lemma EPM (model form)**: seven points with frame coordinates `epq`, `epp c d`, `epn` relative to `y 1` in an
orthogonal frame `(q, p, n)`, `c > 0`, `0 < Q < P`, `Q = (2c + 1)(2d - 1) P`, `Δ ≠ 0`: for all small `ε > 0`, at
`epW` the vertex `6` is hidden in the triangle `1 2 5` and the rim `0 4 3 5 2 1` carries Edge-Plane rows (base edge
`2 → 1`, `α = epAl`, `μ = epMu`, `s = ε epK ⟪y 1 - y 2, w⟫ / |w|²`). -/
theorem epm_rows (q p n : ℝ³) (y : Fin 7 → ℝ³) {c d P Q N Δ : ℝ} (hpq : ⟪p, q⟫ = 0) (hpn : ⟪p, n⟫ = 0)
    (hqn : ⟪q, n⟫ = 0) (hPd : ⟪p, p⟫ = P) (hQd : ⟪q, q⟫ = Q) (hNd : ⟪n, n⟫ = N) (hΔd : Split.det3 q p n = Δ)
    (hfr : ∀ j, y j - y 1 = frv q p n (epq j) (epp c d j) (epn j)) (hc : 0 < c) (hQ0 : 0 < Q) (hPQ : Q < P)
    (hrel : Q = (2 * c + 1) * (2 * d - 1) * P) (hΔ : Δ ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Split.HiddenInTriangles y (epW q p n P Q ε) rimEPM ∧
      EPCert (fun i => y (rimEPM i)) (epW q p n P Q ε) := by
  have hdf : ∀ i j, y i - y j = frv q p n (epq i - epq j) (epp c d i - epp c d j) (epn i - epn j) := by
    intro i j
    rw [show y i - y j = (y i - y 1) - (y j - y 1) by abel, hfr, hfr, frv_sub]
  have hP0 : 0 < P := by linarith
  have hPQ' : 0 < P - Q := by linarith
  have hL : 0 < (4 * c + 1) * P - Q := by nlinarith
  have hdh : 0 < d - 1 / 2 := by
    by_contra h; push Not at h
    have : (2 * c + 1) * (2 * d - 1) * P ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) hP0.le
    linarith
  have hd0 : 0 < d := by linarith
  have h4d : 0 < 4 * d - 1 := by linarith
  have h1d : 0 < 1 - d := by
    by_contra h; push Not at h
    have : P ≤ (2 * c + 1) * (2 * d - 1) * P := by nlinarith
    linarith
  have h34 : 0 < (3 - 4 * d) * P + Q := by nlinarith
  have hΔ2 : 0 < Δ ^ 2 := by positivity
  set w0 := frv q p n (-(2 * P)) (P + Q) 0 with hw0
  set n0 := frv q p n 0 0 1 with hn0
  set α := epAl P Q c Δ with hα
  set μ := epMu P Q c Δ with hμ
  set K := epK P Q c Δ with hK
  have hDn : ⟪y 1 - y 2, n0⟫ = 0 := by
    rw [hdf, hn0, inner_frv hpq hpn hqn]; simp [epq, epp, epn]
  have hDw : ⟪y 1 - y 2, w0⟫ = -(P * (P - Q) / 2) := by
    rw [hdf, hw0, inner_frv hpq hpn hqn, hPd, hQd]; simp [epq, epp, epn]; ring
  have hD0 : ⟪y 1 - y 2, w0⟫ ≠ 0 := by rw [hDw]; nlinarith
  -- the ten rows
  have r00 := epm_row_ev (y 4 - y 0) (y 0 - y 2) (y 1 - y 2) w0 n0 α μ K hDn hD0 (Or.inl ⟨by
      simp only [hdf, hw0, det3_frv, hΔd, epq, epp, epn, Matrix.cons_val]
      ring, by
      simp only [hdf, hw0, hn0, det3_frv, inner_frv hpq hpn hqn, hPd, hQd, hNd, hΔd, hα, hμ, hK, epq, epp, epn, epAl,
        epMu, epK, Matrix.cons_val]
      exact (show 0 < Δ ^ 2 * ((c + 1) / 2 * (P * Q * ((4 * c + 1) * P - Q) / 4) * (c + 1 / 2) * (P * (P - Q) / 2)) from mul_pos hΔ2 (by epos)).trans_eq (by ring)⟩)
  have r04 := epm_row_ev (y 4 - y 0) (y 4 - y 2) (y 1 - y 2) w0 n0 α μ K hDn hD0 (Or.inl ⟨by
      simp only [hdf, hw0, det3_frv, hΔd, epq, epp, epn, Matrix.cons_val]
      ring, by
      simp only [hdf, hw0, hn0, det3_frv, inner_frv hpq hpn hqn, hPd, hQd, hNd, hΔd, hα, hμ, hK, epq, epp, epn, epAl,
        epMu, epK, Matrix.cons_val]
      exact (show 0 < Δ ^ 2 * ((c + 1) / 2 * (P * Q * ((4 * c + 1) * P - Q) / 4) * (P * (P - Q) / 2) / 2) from mul_pos hΔ2 (by epos)).trans_eq (by ring)⟩)
  have r14 := epm_row_ev (y 3 - y 4) (y 4 - y 2) (y 1 - y 2) w0 n0 α μ K hDn hD0 (Or.inl ⟨by
      simp only [hdf, hw0, det3_frv, hΔd, epq, epp, epn, Matrix.cons_val]
      ring, by
      simp only [hdf, hw0, hn0, det3_frv, inner_frv hpq hpn hqn, hPd, hQd, hNd, hΔd, hα, hμ, hK, epq, epp, epn, epAl,
        epMu, epK, Matrix.cons_val]
      exact (show 0 < Δ ^ 2 * ((P * Q * ((4 * c + 1) * P - Q) / 4) * (P * (P - Q) / 2 / 2 + 2 * P * Q) * (1 - d) / 2 + (c + 1) / 2 * (P * (P - Q) / 2 + 2 * P * Q) *
        (P * Q * ((4 * d - 1) * P + Q) / 4)) from mul_pos hΔ2 (by epos)).trans_eq (by ring)⟩)
  have r13 := epm_row_ev (y 3 - y 4) (y 3 - y 2) (y 1 - y 2) w0 n0 α μ K hDn hD0 (Or.inl ⟨by
      simp only [hdf, hw0, det3_frv, hΔd, epq, epp, epn, Matrix.cons_val]
      ring, by
      simp only [hdf, hw0, hn0, det3_frv, inner_frv hpq hpn hqn, hPd, hQd, hNd, hΔd, hα, hμ, hK, epq, epp, epn, epAl,
        epMu, epK, Matrix.cons_val]
      exact (show 0 < Δ ^ 2 * ((P * Q * ((4 * c + 1) * P - Q) / 4) * (P * (P - Q) / 2 / 2 + P * Q + (d - 1 / 2) * (P + Q) * P) * (1 - d) / 2 + (c + 1) / 2 * (P * (P - Q) / 2 + 2 * P * Q) *
        (d * (P * Q * ((4 * d - 1) * P + Q) / 4))) from mul_pos hΔ2 (by epos)).trans_eq (by ring)⟩)
  have r23 := epm_row_ev (y 5 - y 3) (y 3 - y 2) (y 1 - y 2) w0 n0 α μ K hDn hD0 (Or.inl ⟨by
      simp only [hdf, hw0, det3_frv, hΔd, epq, epp, epn, Matrix.cons_val]
      ring, by
      simp only [hdf, hw0, hn0, det3_frv, inner_frv hpq hpn hqn, hPd, hQd, hNd, hΔd, hα, hμ, hK, epq, epp, epn, epAl,
        epMu, epK, Matrix.cons_val]
      exact (show 0 < Δ ^ 2 * ((P * Q * ((4 * c + 1) * P - Q) / 4) * (P * (P - Q) / 2 / 2 + P * Q + (d - 1 / 2) * (P + Q) * P) * d / 2 + (c + 1) / 2 * (P * (P - Q) / 2 + 2 * P * Q) *
        (d * (P * Q * ((3 - 4 * d) * P + Q) / 4))) from mul_pos hΔ2 (by epos)).trans_eq (by ring)⟩)
  have r25 := epm_row_ev (y 5 - y 3) (y 5 - y 2) (y 1 - y 2) w0 n0 α μ K hDn hD0 (Or.inl ⟨by
      simp only [hdf, hw0, det3_frv, hΔd, epq, epp, epn, Matrix.cons_val]
      ring, by
      simp only [hdf, hw0, hn0, det3_frv, inner_frv hpq hpn hqn, hPd, hQd, hNd, hΔd, hα, hμ, hK, epq, epp, epn, epAl,
        epMu, epK, Matrix.cons_val]
      exact (show 0 < Δ ^ 2 * ((P * (P - Q) / 2) * (P * Q * ((4 * c + 1) * P - Q) / 4) * d / 4) from mul_pos hΔ2 (by epos)).trans_eq (by ring)⟩)
  have r35 := epm_row_ev (y 2 - y 5) (y 5 - y 2) (y 1 - y 2) w0 n0 α μ K hDn hD0 (Or.inr (by
      simp only [hdf, hw0, det3_frv, inner_frv hpq hpn hqn, hPd, hQd, hNd, hΔd, hα, hμ, epq, epp, epn, epAl, epMu,
        Matrix.cons_val]
      exact (show 0 < Δ ^ 2 * ((P * (P - Q) / 2) * (P * Q * ((4 * c + 1) * P - Q) / 4) / 2 * ((3 * P + Q) / 2)) from mul_pos hΔ2 (by epos)).trans_eq (by ring)))
  have r32 := epm_row_ev (y 2 - y 5) (y 2 - y 2) (y 1 - y 2) w0 n0 α μ K hDn hD0 (Or.inr (by
      simp only [hdf, hw0, det3_frv, inner_frv hpq hpn hqn, hPd, hQd, hNd, hΔd, hα, hμ, epq, epp, epn, epAl, epMu,
        Matrix.cons_val]
      exact (show 0 < Δ ^ 2 * ((P * (P - Q) / 2) * (P * Q * ((4 * c + 1) * P - Q) / 4) / 2 * ((3 * P + Q) / 2)) from mul_pos hΔ2 (by epos)).trans_eq (by ring)))
  have r51 := epm_row_ev (y 0 - y 1) (y 1 - y 2) (y 1 - y 2) w0 n0 α μ K hDn hD0 (Or.inr (by
      simp only [hdf, hw0, det3_frv, inner_frv hpq hpn hqn, hPd, hQd, hNd, hΔd, hα, hμ, epq, epp, epn, epAl, epMu,
        Matrix.cons_val]
      exact (show 0 < Δ ^ 2 * ((P * Q * ((4 * c + 1) * P - Q) / 4) * (P * (P - Q) / 2) * (3 * P + Q) / 4) from mul_pos hΔ2 (by epos)).trans_eq (by ring)))
  have r50 := epm_row_ev (y 0 - y 1) (y 0 - y 2) (y 1 - y 2) w0 n0 α μ K hDn hD0 (Or.inr (by
      simp only [hdf, hw0, det3_frv, inner_frv hpq hpn hqn, hPd, hQd, hNd, hΔd, hα, hμ, epq, epp, epn, epAl, epMu,
        Matrix.cons_val]
      exact (show 0 < Δ ^ 2 * ((P * Q * ((4 * c + 1) * P - Q) / 4) * (P * (P - Q) / 2 / 2 + c * (P + Q) * P) * (3 * P + Q) / 2) from mul_pos hΔ2 (by epos)).trans_eq (by ring)))
  have hid : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Split.HiddenInTriangles y (epW q p n P Q ε) rimEPM := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hPQ')] with ε h1 h2
    have h1' : (0 : ℝ) < ε := h1
    intro m hm
    rcases (by decide : ∀ m : Fin 7, m = 6 ∨ ∃ i : ZMod 6, m = rimEPM i) m with h6 | ⟨i, hi⟩
    · subst h6
      rcases lt_or_gt_of_ne hΔ with hn | hp
      · refine ⟨y 1, mem_image_of_mem _ (mem_univ _), y 2, mem_image_of_mem _ (mem_univ _), y 5,
          mem_image_of_mem _ (mem_univ _), ?_, ?_, ?_, ?_⟩ <;>
        simp only [hdf, epW_eq, det3_frv, hΔd, epq, epp, epn, Matrix.cons_val] <;> nlinarith
      · refine ⟨y 2, mem_image_of_mem _ (mem_univ _), y 1, mem_image_of_mem _ (mem_univ _), y 5,
          mem_image_of_mem _ (mem_univ _), ?_, ?_, ?_, ?_⟩ <;>
        simp only [hdf, epW_eq, det3_frv, hΔd, epq, epp, epn, Matrix.cons_val] <;> nlinarith
    · exact absurd hi (hm i)
  filter_upwards [hid, r00, r04, r14, r13, r23, r25, r35, r32, r51, r50] with ε hH h00 h04 h14 h13 h23 h25 h35 h32
    h51 h50
  refine ⟨hH, 4, ε * K * ⟪y 1 - y 2, epW q p n P Q ε⟫ / ⟪epW q p n P Q ε, epW q p n P Q ε⟫, α, μ, ?_, ?_⟩
  · show ⟪y 1 - y 2, w0 - ε • n0⟫ ≠ 0
    rw [inner_sub_right, real_inner_smul_right, hDn, mul_zero, sub_zero]; exact hD0
  · intro i j hi hj
    fin_cases i
    · rcases hj with rfl | rfl
      · exact h00
      · exact h04
    · rcases hj with rfl | rfl
      · exact h14
      · exact h13
    · rcases hj with rfl | rfl
      · exact h23
      · exact h25
    · rcases hj with rfl | rfl
      · exact h35
      · exact h32
    · exact absurd rfl hi
    · rcases hj with rfl | rfl
      · exact h51
      · exact h50

/-! ### The frame on the mirror stratum -/

set_option maxHeartbeats 1000000 in
/-- **The frame of `DwRA45` on the mirror stratum**: with `q = x 2 - x 6`, `p = (x 2 - x 1) + (x 6 - x 1)`,
`n = x 4 - x 6`, `c = oblX2 x 4`, `d = s b4 + t b5 - c`: `p ⊥ q`, `p ⊥ n`, `q ⊥ n` (`|x 2 - x 1| = |x 6 - x 1|` from the
right angles at `4`, `5` and the mirror), `x 0 - x 1 = n - c p`, `x 3 - x 1 = n + d p`, `x 5 - x 1 = n + (x 2 - x 1)`,
and `|q|² = (2c + 1)(2d - 1)|p|²` (the right angle at `4`). -/
theorem dwm_frame (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hR : DwRA45 x) (hτ : ⟪x 0 - x 1, x 2 - x 6⟫ = 0)
    (hM : ⟪x 3 - x 0, x 2 - x 6⟫ = 0) :
    ⟪(x 2 - x 1) + (x 6 - x 1), x 2 - x 6⟫ = 0 ∧ ⟪(x 2 - x 1) + (x 6 - x 1), x 4 - x 6⟫ = 0 ∧
      ⟪x 2 - x 6, x 4 - x 6⟫ = 0 ∧
      (x 0 - x 1) + oblX2 x 4 • ((x 2 - x 1) + (x 6 - x 1)) = x 4 - x 6 ∧
      x 3 - x 1 = (x 4 - x 6) + (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) • ((x 2 - x 1) + (x 6 - x 1)) ∧
      x 5 - x 1 = (x 4 - x 6) + (x 2 - x 1) ∧
      ⟪x 2 - x 6, x 2 - x 6⟫ = (2 * oblX2 x 4 + 1) * (2 * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) - 1) *
        ⟪(x 2 - x 1) + (x 6 - x 1), (x 2 - x 1) + (x 6 - x 1)⟫ := by
  obtain ⟨h46, h52, hr5, hr4⟩ := hR
  have e4 := dw3_e F hw4
  have e5 := dw3_e F hw5
  have rect := dw6_rect F hw4 hw5 h46 h52
  have hq : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
  have hnu : ⟪x 4 - x 6, x 2 - x 1⟫ = 0 := by
    rw [show x 4 - x 6 = -(x 6 - x 4) by abel, inner_neg_left, h46.1, neg_zero]
  have hnv : ⟪x 4 - x 6, x 6 - x 1⟫ = 0 := by
    rw [show x 4 - x 6 = -(x 6 - x 4) by abel, inner_neg_left, h46.2, neg_zero]
  have hnq : ⟪x 2 - x 6, x 4 - x 6⟫ = 0 := by
    rw [real_inner_comm, hq, inner_sub_right (x 4 - x 6) (x 2 - x 1) (x 6 - x 1), hnu, hnv, sub_zero]
  have hnp : ⟪(x 2 - x 1) + (x 6 - x 1), x 4 - x 6⟫ = 0 := by
    rw [real_inner_comm, inner_add_right, hnu, hnv, add_zero]
  -- `|e4| = |e5|`
  have a4 : ⟪x 4 - x 0, x 4 - x 0⟫ = ⟪x 4 - x 0, x 3 - x 0⟫ := by
    have h := hr4
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, inner_neg_left,
      inner_sub_right (x 4 - x 0) (x 3 - x 0) (x 4 - x 0)] at h
    linarith
  have a5 : ⟪x 5 - x 0, x 5 - x 0⟫ = ⟪x 5 - x 0, x 3 - x 0⟫ := by
    have h := hr5
    rw [show x 0 - x 5 = -(x 5 - x 0) by abel, show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, inner_neg_left,
      inner_sub_right (x 5 - x 0) (x 3 - x 0) (x 5 - x 0)] at h
    linarith
  have h54 : x 5 - x 0 = (x 4 - x 0) + (x 2 - x 6) := by
    rw [show x 5 - x 0 = (x 5 - x 2) + (x 2 - x 6) + (x 6 - x 0) by abel, rect]; abel
  have e45 : ⟪x 5 - x 0, x 5 - x 0⟫ = ⟪x 4 - x 0, x 4 - x 0⟫ := by
    rw [a5, a4, h54, inner_add_left, real_inner_comm (x 3 - x 0) (x 2 - x 6), hM, add_zero]
  -- `|x 2 - x 1| = |x 6 - x 1|`
  have e4' : x 4 - x 0 = ((x 4 - x 6) - (x 0 - x 1)) + (x 6 - x 1) := by abel
  have e5' : x 5 - x 0 = ((x 4 - x 6) - (x 0 - x 1)) + (x 2 - x 1) := by
    rw [show x 5 - x 0 = (x 5 - x 2) + (x 2 - x 1) - (x 0 - x 1) by abel, rect]; abel
  have hA : ⟪(x 4 - x 6) - (x 0 - x 1), x 2 - x 1⟫ = ⟪(x 4 - x 6) - (x 0 - x 1), x 6 - x 1⟫ := by
    have h : ⟪(x 4 - x 6) - (x 0 - x 1), x 2 - x 6⟫ = 0 := by
      rw [inner_sub_left (x 4 - x 6) (x 0 - x 1), real_inner_comm (x 2 - x 6) (x 4 - x 6), hnq, hτ, sub_zero]
    rw [hq, inner_sub_right ((x 4 - x 6) - (x 0 - x 1)) (x 2 - x 1) (x 6 - x 1)] at h; linarith
  have huv : ⟪x 2 - x 1, x 2 - x 1⟫ = ⟪x 6 - x 1, x 6 - x 1⟫ := by
    rw [e4', e5', real_inner_add_add_self, real_inner_add_add_self] at e45
    linarith
  have hpq : ⟪(x 2 - x 1) + (x 6 - x 1), x 2 - x 6⟫ = 0 := by
    rw [hq, inner_add_left (x 2 - x 1) (x 6 - x 1), inner_sub_right (x 2 - x 1) (x 2 - x 1) (x 6 - x 1),
      inner_sub_right (x 6 - x 1) (x 2 - x 1) (x 6 - x 1), huv, real_inner_comm (x 2 - x 1) (x 6 - x 1)]; ring
  have hvq : ⟪x 6 - x 1, x 2 - x 6⟫ = -(⟪x 2 - x 6, x 2 - x 6⟫ / 2) := by
    rw [hq, inner_sub_left (x 2 - x 1) (x 6 - x 1) ((x 2 - x 1) - (x 6 - x 1)),
      inner_sub_right (x 6 - x 1) (x 2 - x 1) (x 6 - x 1), inner_sub_right (x 2 - x 1) (x 2 - x 1) (x 6 - x 1), huv,
      real_inner_comm (x 2 - x 1) (x 6 - x 1)]; ring
  have hQ : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := real_inner_self_pos.2 (ViewGen.sub_ne_zero_of_ne F (by decide))
  -- `x 0 - x 1 = n - c p`
  have k0 : (x 0 - x 1) - (x 4 - x 6) + oblX2 x 4 • ((x 2 - x 1) + (x 6 - x 1)) =
      (1 - oblX6 x 4 + oblX2 x 4) • (x 6 - x 1) := by
    rw [show (x 0 - x 1) - (x 4 - x 6) = (x 6 - x 1) - (x 4 - x 0) by abel, e4]; module
  have c0 : 1 - oblX6 x 4 + oblX2 x 4 = 0 := by
    have h : ⟪(x 0 - x 1) - (x 4 - x 6) + oblX2 x 4 • ((x 2 - x 1) + (x 6 - x 1)), x 2 - x 6⟫ = 0 := by
      rw [inner_add_left ((x 0 - x 1) - (x 4 - x 6)), inner_sub_left (x 0 - x 1) (x 4 - x 6), real_inner_smul_left,
        hτ, real_inner_comm (x 2 - x 6) (x 4 - x 6), hnq, hpq]; ring
    rw [k0, real_inner_smul_left, hvq] at h
    nlinarith
  have h0 : (x 0 - x 1) + oblX2 x 4 • ((x 2 - x 1) + (x 6 - x 1)) = x 4 - x 6 := by
    have h : (x 0 - x 1) - (x 4 - x 6) + oblX2 x 4 • ((x 2 - x 1) + (x 6 - x 1)) = 0 := by
      rw [k0, c0, zero_smul]
    rw [← sub_eq_zero, ← h]; abel
  -- `x 3 - x 0 = (d + c) p`
  have k3 : (x 3 - x 0) - (s * oblX2 x 4 + t * oblX2 x 5) • ((x 2 - x 1) + (x 6 - x 1)) =
      ((s * oblX6 x 4 + t * oblX6 x 5) - (s * oblX2 x 4 + t * oblX2 x 5)) • (x 6 - x 1) := by
    rw [hd, e4, e5]; module
  have c3 : (s * oblX6 x 4 + t * oblX6 x 5) - (s * oblX2 x 4 + t * oblX2 x 5) = 0 := by
    have h : ⟪(x 3 - x 0) - (s * oblX2 x 4 + t * oblX2 x 5) • ((x 2 - x 1) + (x 6 - x 1)), x 2 - x 6⟫ = 0 := by
      rw [inner_sub_left (x 3 - x 0), real_inner_smul_left, hM, hpq]; ring
    rw [k3, real_inner_smul_left, hvq] at h
    nlinarith
  have h3f : x 3 - x 0 = (s * oblX2 x 4 + t * oblX2 x 5) • ((x 2 - x 1) + (x 6 - x 1)) := by
    rw [← sub_eq_zero, k3, c3, zero_smul]
  have h3 : x 3 - x 1 = (x 4 - x 6) +
      (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) • ((x 2 - x 1) + (x 6 - x 1)) := by
    rw [show x 3 - x 1 = (x 3 - x 0) + (x 0 - x 1) by abel, h3f, ← h0]; module
  have h5 : x 5 - x 1 = (x 4 - x 6) + (x 2 - x 1) := by
    rw [← rect]; abel
  refine ⟨hpq, hnp, hnq, h0, h3, h5, ?_⟩
  -- the right angle at `4`
  have e4f : x 4 - x 0 = frv (x 2 - x 6) ((x 2 - x 1) + (x 6 - x 1)) (x 4 - x 6) (-1 / 2) (1 / 2 + oblX2 x 4) 0 := by
    have h : x 4 - x 0 - frv (x 2 - x 6) ((x 2 - x 1) + (x 6 - x 1)) (x 4 - x 6) (-1 / 2) (1 / 2 + oblX2 x 4) 0 =
        (x 4 - x 6) - ((x 0 - x 1) + oblX2 x 4 • ((x 2 - x 1) + (x 6 - x 1))) := by
      unfold frv; module
    rw [h0, sub_self, sub_eq_zero] at h; exact h
  have ff : x 3 - x 0 = frv (x 2 - x 6) ((x 2 - x 1) + (x 6 - x 1)) (x 4 - x 6) 0
      (s * oblX2 x 4 + t * oblX2 x 5) 0 := by
    rw [h3f]; unfold frv; module
  rw [e4f, ff, inner_frv hpq hnp hnq, inner_frv hpq hnp hnq] at a4
  linear_combination 4 * a4

/-! ### The cell -/

theorem epm_ev_aff {A B : ℝ} (h : 0 < A ∨ (A = 0 ∧ 0 < B)) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < A + ε * B := by
  rcases h with h | ⟨rfl, hB⟩
  · have hc : Continuous fun ε : ℝ => A + ε * B := by fun_prop
    have ht : Tendsto (fun ε : ℝ => A + ε * B) (𝓝 0) (𝓝 A) := by convert hc.tendsto 0 using 2; ring
    exact nhdsWithin_le_nhds (ht.eventually (lt_mem_nhds h))
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : (0 : ℝ) < ε := hε
    rw [zero_add]; exact mul_pos hε' hB

/-- The facet form `⟪N t, w⟫` of the view at `ε = 0`. -/
noncomputable def epV0 (F : S0xFac 9 s0x_S24 x) (P Q : ℝ) (t : Fin 9) : ℝ :=
  -(2 * P) * (F.f t (x 2) - F.f t (x 6)) + (P + Q) * ((F.f t (x 2) - F.f t (x 1)) + (F.f t (x 6) - F.f t (x 1)))

set_option maxHeartbeats 2000000 in
/-- **The open cell `cellEPM`** at `epW` for all small `ε > 0`: up `016 046 126 235 236 346`, down `012 025 0345`;
`0345` and `126` are edge-on at `ε = 0` (the top and bottom faces of the double wall), decided by `-ε n`. -/
theorem epm_cell (F : S0xFac 9 s0x_S24 x) {c d P Q : ℝ}
    (h0 : (x 0 - x 1) + c • ((x 2 - x 1) + (x 6 - x 1)) = x 4 - x 6)
    (h3 : x 3 - x 1 = (x 4 - x 6) + d • ((x 2 - x 1) + (x 6 - x 1)))
    (h5 : x 5 - x 1 = (x 4 - x 6) + (x 2 - x 1)) (hc : 0 < c) (hQ0 : 0 < Q) (hPQ : Q < P)
    (hrel : Q = (2 * c + 1) * (2 * d - 1) * P) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F cellEPM.U (univ \ cellEPM.U)
      (epW (x 2 - x 6) ((x 2 - x 1) + (x 6 - x 1)) (x 4 - x 6) P Q ε) := by
  have hP0 : 0 < P := by linarith
  have hdh : 0 < 2 * d - 1 := by
    by_contra h; push Not at h
    have : (2 * c + 1) * (2 * d - 1) * P ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) h) hP0.le
    linarith
  have h34 : 0 < (3 - 4 * d) * P + Q := by nlinarith
  have hL : 0 < (4 * c + 1) * P - Q := by nlinarith
  have hV : ∀ (t : Fin 9) (ε : ℝ), ⟪F.N t, epW (x 2 - x 6) ((x 2 - x 1) + (x 6 - x 1)) (x 4 - x 6) P Q ε⟫ =
      epV0 F P Q t + ε * (F.f t (x 6) - F.f t (x 4)) := by
    intro t ε
    rw [epW_eq]; simp only [epV0, frv, inner_add_right, real_inner_smul_right, F.inner_sub]; ring
  have R0 : ∀ t : Fin 9, (F.f t (x 0) - F.f t (x 1)) +
      c * ((F.f t (x 2) - F.f t (x 1)) + (F.f t (x 6) - F.f t (x 1))) = F.f t (x 4) - F.f t (x 6) := by
    intro t; have h := congrArg (fun z => ⟪F.N t, z⟫) h0
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h; exact h
  have R3 : ∀ t : Fin 9, F.f t (x 3) - F.f t (x 1) =
      (F.f t (x 4) - F.f t (x 6)) + d * ((F.f t (x 2) - F.f t (x 1)) + (F.f t (x 6) - F.f t (x 1))) := by
    intro t; have h := congrArg (fun z => ⟪F.N t, z⟫) h3
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h; exact h
  have R5 : ∀ t : Fin 9, F.f t (x 5) - F.f t (x 1) = (F.f t (x 4) - F.f t (x 6)) + (F.f t (x 2) - F.f t (x 1)) := by
    intro t; have h := congrArg (fun z => ⟪F.N t, z⟫) h5
    simp only [inner_add_right, F.inner_sub] at h; exact h
  have up : ∀ t : Fin 9, (0 < epV0 F P Q t ∨ (epV0 F P Q t = 0 ∧ 0 < F.f t (x 6) - F.f t (x 4))) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪F.N t, epW (x 2 - x 6) ((x 2 - x 1) + (x 6 - x 1)) (x 4 - x 6) P Q ε⟫ :=
    fun t h => (epm_ev_aff h).mono fun ε hε => by rw [hV]; exact hε
  have dn : ∀ t : Fin 9, (0 < -epV0 F P Q t ∨ (-epV0 F P Q t = 0 ∧ 0 < F.f t (x 4) - F.f t (x 6))) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪F.N t, epW (x 2 - x 6) ((x 2 - x 1) + (x 6 - x 1)) (x 4 - x 6) P Q ε⟫ < 0 :=
    fun t h => (epm_ev_aff h).mono fun ε hε => by rw [hV]; linarith
  refine ((eventually_all_finset _).2 fun t ht => ?_).and ((eventually_all_finset _).2 fun t ht => ?_)
  · rcases (by decide : ∀ t : Fin 9, t ∈ cellEPM.U → t = 1 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8) t ht with
      rfl | rfl | rfl | rfl | rfl | rfl
    · -- 016
      refine up 1 (Or.inl ?_)
      simp only [epV0]; rw [F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
      nlinarith [mul_pos (sub_pos.2 hPQ) (neg_pos.2 (F.neg 1 2 (by decide)))]
    · -- 046
      refine up 4 (Or.inl ?_)
      have hR0 := R0 4
      rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide)] at hR0
      simp only [epV0]; rw [F.zero 4 6 (by decide)]
      have k : (1 + 2 * c) * (-(2 * P) * (F.f 4 (x 2) - 0) + (P + Q) * ((F.f 4 (x 2) - F.f 4 (x 1)) +
          (0 - F.f 4 (x 1)))) = (-F.f 4 (x 2)) * ((4 * c + 1) * P - Q) := by
        linear_combination (2 * (P + Q)) * hR0
      nlinarith [mul_pos (neg_pos.2 (F.neg 4 2 (by decide))) hL]
    · -- 126
      refine up 5 (Or.inr ⟨?_, ?_⟩)
      · simp only [epV0]; rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]; ring
      · rw [F.zero 5 6 (by decide)]; linarith [F.neg 5 4 (by decide)]
    · -- 235
      refine up 6 (Or.inl ?_)
      have hR3 := R3 6
      have hR5 := R5 6
      rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at hR3
      rw [F.zero 6 2 (by decide), F.zero 6 5 (by decide)] at hR5
      simp only [epV0]; rw [F.zero 6 2 (by decide)]
      have k : (2 * d - 1) * (-(2 * P) * (0 - F.f 6 (x 6)) + (P + Q) * ((0 - F.f 6 (x 1)) +
          (F.f 6 (x 6) - F.f 6 (x 1)))) = (-F.f 6 (x 6)) * ((3 - 4 * d) * P + Q) := by
        linear_combination (-2 * (P + Q)) * hR3 + (2 * (P + Q)) * hR5
      nlinarith [mul_pos (neg_pos.2 (F.neg 6 6 (by decide))) h34]
    · -- 236
      refine up 7 (Or.inl ?_)
      simp only [epV0]; rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
      nlinarith [mul_pos (add_pos hP0 hQ0) (neg_pos.2 (F.neg 7 1 (by decide)))]
    · -- 346
      refine up 8 (Or.inl ?_)
      have hR3 := R3 8
      rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at hR3
      simp only [epV0]; rw [F.zero 8 6 (by decide)]
      have k : (2 * d - 1) * (-(2 * P) * (F.f 8 (x 2) - 0) + (P + Q) * ((F.f 8 (x 2) - F.f 8 (x 1)) +
          (0 - F.f 8 (x 1)))) = (-F.f 8 (x 2)) * ((4 * d - 1) * P + Q) := by
        linear_combination (-2 * (P + Q)) * hR3
      nlinarith [mul_pos (neg_pos.2 (F.neg 8 2 (by decide))) (show 0 < (4 * d - 1) * P + Q by nlinarith)]
  · rcases (by decide : ∀ t : Fin 9, t ∈ univ \ cellEPM.U → t = 0 ∨ t = 2 ∨ t = 3) t ht with rfl | rfl | rfl
    · -- 012
      refine dn 0 (Or.inl ?_)
      simp only [epV0]; rw [F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
      nlinarith [mul_pos (show 0 < 3 * P + Q by linarith) (neg_pos.2 (F.neg 0 6 (by decide)))]
    · -- 025
      refine dn 2 (Or.inl ?_)
      have hR0 := R0 2
      have hR5 := R5 2
      rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at hR0
      rw [F.zero 2 5 (by decide), F.zero 2 2 (by decide)] at hR5
      simp only [epV0]; rw [F.zero 2 2 (by decide)]
      have k : (1 + 2 * c) * -(-(2 * P) * (0 - F.f 2 (x 6)) + (P + Q) * ((0 - F.f 2 (x 1)) +
          (F.f 2 (x 6) - F.f 2 (x 1)))) = (-F.f 2 (x 6)) * (3 * P + Q + 4 * c * P) := by
        linear_combination (-2 * (P + Q)) * hR0 + (2 * (P + Q)) * hR5
      nlinarith [mul_pos (neg_pos.2 (F.neg 2 6 (by decide))) (show 0 < 3 * P + Q + 4 * c * P by positivity)]
    · -- 0345
      refine dn 3 (Or.inr ⟨?_, ?_⟩)
      · have hR0 := R0 3
        have hR5 := R5 3
        rw [F.zero 3 0 (by decide), F.zero 3 4 (by decide)] at hR0
        rw [F.zero 3 5 (by decide), F.zero 3 4 (by decide)] at hR5
        have e2 : F.f 3 (x 2) = F.f 3 (x 6) := by linarith
        have k : (1 + 2 * c) * (F.f 3 (x 6) - F.f 3 (x 1)) = 0 := by linear_combination hR0 + c * hR5
        have e1 : F.f 3 (x 1) = F.f 3 (x 6) := by
          rcases mul_eq_zero.1 k with h | h
          · linarith
          · linarith
        simp only [epV0]; rw [e1, e2]; ring
      · rw [F.zero 3 4 (by decide)]; linarith [F.neg 3 6 (by decide)]

/-! ### The Edge-Plane leaf -/

set_option maxHeartbeats 1000000 in
/-- **Lemma EPM**: on the double-wall corner `DwRA45` with `τ = 0`, `σ ≤ 0`, off `OB1`, on the mirror stratum
`⟪x 3 - x 0, x 2 - x 6⟫ = 0`, an Edge-Plane view exists (`epW` for small `ε > 0`, cell `cellEPM`, rows `epm_rows`). -/
theorem edgePlaneAny_of_dwRA45 (F : S0xFac 9 s0x_S24 x) (hO : ¬ H24K.SAT.OB1 x) (hw4 : oblX0 x 4 = 1)
    (hw5 : oblX0 x 5 = 1) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hR : DwRA45 x)
    (hτ : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (hσ : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0) (hM : ⟪x 3 - x 0, x 2 - x 6⟫ = 0) :
    Gen.EdgePlaneAny x := by
  obtain ⟨hpq, hpn, hqn, h0, h3, h5, hrel⟩ := dwm_frame F hw4 hw5 hd hR hτ hM
  have T := M4.type24OfFac F
  have hc : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hQ : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := real_inner_self_pos.2 (ViewGen.sub_ne_zero_of_ne F (by decide))
  have hPQ : ⟪x 2 - x 6, x 2 - x 6⟫ < ⟪(x 2 - x 1) + (x 6 - x 1), (x 2 - x 1) + (x 6 - x 1)⟫ := by
    have huv : 0 < ⟪x 2 - x 1, x 6 - x 1⟫ := by
      by_contra hn; push Not at hn
      apply hO
      refine ⟨?_, hσ, hn⟩
      have : ⟪x 0 - x 1, x 2 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := by
        rw [show x 2 - x 1 = (x 2 - x 6) + (x 6 - x 1) by abel, inner_add_right, hτ, zero_add]
      linarith
    have e : ⟪(x 2 - x 1) + (x 6 - x 1), (x 2 - x 1) + (x 6 - x 1)⟫ - ⟪x 2 - x 6, x 2 - x 6⟫ =
        4 * ⟪x 2 - x 1, x 6 - x 1⟫ := by
      rw [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, real_inner_add_add_self (x 2 - x 1) (x 6 - x 1),
        real_inner_sub_sub_self (x 2 - x 1) (x 6 - x 1)]; ring
    linarith
  have hΔ : Split.det3 (x 2 - x 6) ((x 2 - x 1) + (x 6 - x 1)) (x 4 - x 6) ≠ 0 := by
    have ha : x 2 - x 6 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (-1 : ℝ) • (x 6 - x 1) := by module
    have hb : (x 2 - x 1) + (x 6 - x 1) = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) := by
      module
    have hn : x 4 - x 6 = (1 : ℝ) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + (oblX6 x 4 - 1) • (x 6 - x 1) := by
      rw [show x 4 - x 6 = (x 4 - x 0) + (x 0 - x 1) - (x 6 - x 1) by abel, dw3_e F hw4]; module
    have e : Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = det24 x := by
      simp only [Split.det3, det24, vol3]; ring
    rw [ha, hb, hn, det3_obl, e]
    have := T.det_ne
    intro h; apply this; linarith
  have hfr : ∀ j, x j - x 1 = frv (x 2 - x 6) ((x 2 - x 1) + (x 6 - x 1)) (x 4 - x 6) (epq j)
      (epp (oblX2 x 4) (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) j) (epn j) := by
    intro j
    rcases (by decide : ∀ j : Fin 7, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) j with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [frv, epq, epp, epn, Matrix.cons_val]
    · rw [← h0]; module
    · module
    · module
    · rw [h3]; module
    · module
    · rw [h5]; module
    · module
  have hev := epm_rows _ _ _ x hpq hpn hqn rfl rfl rfl rfl hfr hc hQ hPQ hrel hΔ
  have hcell := epm_cell F h0 h3 h5 hc hQ hPQ hrel
  obtain ⟨ε, ⟨hH, hE⟩, hC⟩ := (hev.and hcell).exists
  exact edgePlaneAny_of_cellEP F cellEPM hC hH hE

/-- **`DwRA45M` is Edge-Plane** (the hypotheses of `dw9_ra45G` that are used, off `OB1`): the letter `DwRA45G`
is not needed, only `DwRA45` and the mirror. -/
theorem edgePlaneAny_of_dwRA45M (F : S0xFac 9 s0x_S24 x) (hO : ¬ H24K.SAT.OB1 x) (hw4 : oblX0 x 4 = 1)
    (hw5 : oblX0 x 5 = 1) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hτ : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (hσ : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0) (hR : DwRA45M F) :
    Gen.EdgePlaneAny x :=
  edgePlaneAny_of_dwRA45 F hO hw4 hw5 hd hR.1.1.1 hτ hσ hR.2


/-! ### The residue: the double-wall piece is empty -/

/-- **The double-wall piece of `Q45ResWQY` is empty on the hole** (`edgePlaneAny_of_dwRA45M`; the hole has no
Edge-Plane leaf). -/
theorem dw_piece_empty {F : S0xFac 9 s0x_S24 x} (hO : ¬ H24K.SAT.OB1 x) (hr : Q45ResWQY F) (hF : HoleFull x F)
    (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1) : False := by
  obtain ⟨⟨⟨⟨⟨⟨⟨hP, -⟩, hT⟩, hU⟩, -⟩, -⟩, -⟩, hM⟩ := hr
  obtain ⟨s, t, -, -, -, hd, -⟩ := hP
  exact hF.1.2.2.2.2.2.2 (edgePlaneAny_of_dwRA45M F hO hw4 hw5 hd (hT hw4 hw5) (hU hw4 hw5).1 (hM hw4 hw5))

/-- `Q45ResWQY` without its double-wall piece. -/
def Q45ResWQZ (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWQY F ∧ (oblX0 x 4 = 1 → oblX0 x 5 = 1 → False)

/-- [OPEN] **The special piece without the double wall, Rupert form**: `OpenSpecialQY` with `Q45ResWQZ` in place of
`Q45ResWQY` (equivalent: `openSpecialQZ_iff_QY`). -/
def OpenSpecialQZ : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWQZ F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialQZ ↔ OpenSpecialQY` (`dw_piece_empty`). -/
theorem openSpecialQZ_iff_QY : OpenSpecialQZ ↔ OpenSpecialQY :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 ⟨hr, fun hw4 hw5 => dw_piece_empty hO hr hF hw4 hw5⟩ hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialQZ ↔ OpenSpecialQV`. -/
theorem openSpecialQZ_iff_QV : OpenSpecialQZ ↔ OpenSpecialQV :=
  openSpecialQZ_iff_QY.trans openSpecialQY_iff_QV

/-- [PROVED] Generic + special (no double-wall piece) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_QZ (h1 : OpenOB1) (h2 : OpenSpecialQZ) : Open24Rupert :=
  open24Rupert_of_split_QY h1 (openSpecialQZ_iff_QY.1 h2)

/-- `Q45ResWR2Y` without its double-wall piece. -/
def Q45ResWR2Z (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR2Y F ∧ (oblX0 x 4 = 1 → oblX0 x 5 = 1 → False)

/-- [OPEN] **The off-`OB1` Prop after OSPEC24, 25, 26, 32, 36, 37 and 39**: `OpenSpecialR2Y` with `Q45ResWR2Z` in
place of `Q45ResWR2Y` (equivalent: `openSpecialR2Z_iff_R2Y`). -/
def OpenSpecialR2Z : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR2Z F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR2Z ↔ OpenSpecialR2Y` (`dw_piece_empty` on the `Q45ResWQY` part). -/
theorem openSpecialR2Z_iff_R2Y : OpenSpecialR2Z ↔ OpenSpecialR2Y :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4
        ⟨hr, fun hw4 hw5 => dw_piece_empty hO
          ⟨⟨⟨⟨⟨hr.1.1.1.1.1.1, hr.1.1.1.1.2⟩, hr.1.1.1.2⟩, hr.1.1.2⟩, hr.1.2⟩, hr.2⟩ hF hw4 hw5⟩ hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR2Z → OpenSpecialQZ`. -/
theorem openSpecialQZ_of_R2Z (h : OpenSpecialR2Z) : OpenSpecialQZ :=
  openSpecialQZ_iff_QY.2 (openSpecialQY_of_R2Y (openSpecialR2Z_iff_R2Y.1 h))

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] `CellCoverEmpty L` and `OSpec.OpenSpecialQZ` give `Stmt.Open24Rupert` (OSPEC39). -/
theorem open24Rupert_of_cellCoverEmpty_QZ {L : List Cell24} (hN : CellCoverEmpty L) (hS : OSpec.OpenSpecialQZ) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty_QY hN (OSpec.openSpecialQZ_iff_QY.1 hS)

/-- [PROVED] Headline chain with `cells28` after OSPEC39. -/
theorem open24Rupert_of_cellCoverEmpty28_QZ (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialQZ) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty_QZ hN hS

/-- [PROVED] The `E` cell chain with `OSpec.OpenSpecialQZ`. -/
theorem open24Rupert_of_cellCoverEmptyE28_QZ (hN : CellCoverEmptyE cells28) (hS : OSpec.OpenSpecialQZ) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE28_QY hN (OSpec.openSpecialQZ_iff_QY.1 hS)

/-- [PROVED] The `EP` cell chain with `OSpec.OpenSpecialQZ`. -/
theorem open24Rupert_of_cellCoverEmptyEP28_QZ (hN : CellCoverEmptyEP cells28) (hS : OSpec.OpenSpecialQZ) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyEP28_QY hN (OSpec.openSpecialQZ_iff_QY.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialQZ`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_QZ (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialQZ) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_QY hN (OSpec.openSpecialQZ_iff_QY.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialQZ`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_QZ (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialQZ) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_QY hN (OSpec.openSpecialQZ_iff_QY.1 hS)

/-- [PROVED] Headline chain with the combined off-`OB1` Prop (OSPEC24 + 25 + 26 + 32 + 36 + 37 + 39). -/
theorem open24Rupert_of_cellCoverEmpty28_R2Z (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR2Z) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R2Y hN (OSpec.openSpecialR2Z_iff_R2Y.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR2Z`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R2Z (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR2Z) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R2Y hN (OSpec.openSpecialR2Z_iff_R2Y.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR2Z`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R2Z (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR2Z) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R2Y hN (OSpec.openSpecialR2Z_iff_R2Y.1 hS)

end Minimality.T24.Cell
