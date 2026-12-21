module

public import Minimality.Type24OffOB1IK0L
public import Minimality.Type24OffOB1DW9

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the right-angle tie `C2 = C4` of the K0 tie is Edge-Plane (job K0EP)

nopert229 notes/RESMAP-OFFOB1.md section K0EP (numerics: tools/genleaves/runs/k0ep, Carbon A97 Theorem 1.5).
Setting of IK0K / IK0L: on `kJ = 0 ∩ S3` with `d = x 6 - x 2`, `zK v = ⟪x v - x 0, d⟫`,
`W = wK = zK 4 • (x 5 - x 0) - zK 5 • (x 4 - x 0)`, the frame `(W, d, N 3)` is orthogonal.  `IK0L` left the tie
`C2 = C4` (`⟪x 2, W⟫ = ⟪x 4, W⟫`, so `2, 4, 5, 6` are level along `W`) with `zK 5 ≤ zK 3 ≤ zK 4`.  There:

- **The view** `w(ε) = W + ε d' - ε² N 3` (`d' = d` if `zK 5 < zK 3`, `d' = -d` if `zK 3 = zK 5`), cell `U = 235 236
  346` (rim `3 5 2 6 4`, resp. listed `3 4 6 2 5`), vertices `0`, `1` hidden (`k0m_cell`, `cellK0M_hid`).
- **The rows** (`k0m_ep`, Lemma EPK0M; base edge `P2 → P3 = d'`): in frame coordinates relative to `P2` (`P0 - P2 =
  (h3, b3, -g)`, `P1 - P2 = (0, b5, -g)`, `P3 - P2 = (0, 1, 0)`, `P4 - P2 = (0, b4, -g)`),
  `α = Ω ε L θ`, `μ = -Ω`, `s = Ω² κ ε³ L / |w|²` (`Ω = det3 W d' n`, `θ` between `max b5 0` and `min b4 1`,
  `κ = 2 h3 / (L (b3 - b5))`): every row is `Ω²` times a polynomial in `ε` (`k0m_row`) with leading order
  `ε` (rows on the side edges `P1 P2`, `P3 P4`), `ε²` (rows at the end `P0`) or `ε³` (rows `(P0 P1, P1)`,
  `(P4 P0, P4)`), each leading coefficient a product of positive factors.
- Carbon's own certificate (`α = σ0 (Z4/2 - Z2) ε`, `s = M ε³`) is EXACT on case A; its case-B mirror fails row
  `(P3 P4, P3)` on 64 sampled points (the separator `Z5/2` can pass `Z2`); `θ` above repairs it.
-/

namespace Minimality.T24.OSpec

open Minimality.T24.Cell

variable {x : Fin 7 → ℝ³}

section IK0M

/-! ### Polynomials in `ε` with a positive leading coefficient -/

theorem k0m_evc {q : ℝ → ℝ} (hq : Continuous q) (h : 0 < q 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < q ε :=
  nhdsWithin_le_nhds ((hq.tendsto 0).eventually (lt_mem_nhds h))

theorem k0m_evs {q : ℝ → ℝ} (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < q ε) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε * q ε := by
  filter_upwards [h, self_mem_nhdsWithin] with ε h1 h2
  exact mul_pos h2 h1

/-- A quartic in `ε` whose first non-zero coefficient (among the first four) is positive is positive for all small
`ε > 0`. -/
theorem k0m_ev (p0 p1 p2 p3 p4 : ℝ)
    (h : 0 < p0 ∨ (p0 = 0 ∧ 0 < p1) ∨ (p0 = 0 ∧ p1 = 0 ∧ 0 < p2) ∨ (p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧ 0 < p3)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < p0 + ε * (p1 + ε * (p2 + ε * (p3 + ε * p4))) := by
  rcases h with h | ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, h⟩
  · exact k0m_evc (by fun_prop) (by simpa using h)
  · simp only [zero_add]
    exact k0m_evs (k0m_evc (q := fun ε => p1 + ε * (p2 + ε * (p3 + ε * p4))) (by fun_prop) (by simpa using h))
  · simp only [zero_add]
    have h1 := k0m_evc (q := fun ε => p2 + ε * (p3 + ε * p4)) (by fun_prop) (by simpa using h)
    exact k0m_evs (q := fun ε => ε * (p2 + ε * (p3 + ε * p4))) (k0m_evs h1)
  · simp only [zero_add]
    have h1 := k0m_evc (q := fun ε => p3 + ε * p4) (by fun_prop) (by simpa using h)
    have h2 := k0m_evs (q := fun ε => ε * (p3 + ε * p4)) (k0m_evs h1)
    exact k0m_evs (q := fun ε => ε * (ε * (p3 + ε * p4))) h2

/-! ### An orthogonal frame -/

theorem frv_congr (q p n : ℝ³) {A B C A' B' C' : ℝ} (h1 : A = A') (h2 : B = B') (h3 : C = C') :
    frv q p n A B C = frv q p n A' B' C' := by subst h1 h2 h3; rfl

theorem k0m_cramer (a b c v : ℝ³) :
    Split.det3 a b c • v = Split.det3 v b c • a + Split.det3 a v c • b + Split.det3 a b v • c := by
  ext i; fin_cases i <;> simp [Split.det3] <;> ring

/-- `det3² = |q|² |p|² |n|²` for a pairwise orthogonal triple. -/
theorem k0m_det_sq {q p n : ℝ³} (hpq : ⟪p, q⟫ = 0) (hpn : ⟪p, n⟫ = 0) (hqn : ⟪q, n⟫ = 0) :
    Split.det3 q p n ^ 2 = ⟪q, q⟫ * ⟪p, p⟫ * ⟪n, n⟫ := by
  have e : Split.det3 q p n ^ 2 = ⟪q, q⟫ * ⟪p, p⟫ * ⟪n, n⟫ + 2 * ⟪q, p⟫ * ⟪p, n⟫ * ⟪n, q⟫ -
      ⟪q, q⟫ * ⟪p, n⟫ ^ 2 - ⟪p, p⟫ * ⟪n, q⟫ ^ 2 - ⟪n, n⟫ * ⟪q, p⟫ ^ 2 := by
    simp only [Split.det3, Split.inner3]; ring
  rw [e, real_inner_comm p q, real_inner_comm q n, hpq, hpn, hqn]; ring

/-- **Coordinates in an orthogonal frame**: `u = Σ ⟪u, e⟫ / |e|² e`. -/
theorem k0m_frame {q p n : ℝ³} (hpq : ⟪p, q⟫ = 0) (hpn : ⟪p, n⟫ = 0) (hqn : ⟪q, n⟫ = 0) (hq : 0 < ⟪q, q⟫)
    (hp : 0 < ⟪p, p⟫) (hn : 0 < ⟪n, n⟫) (u : ℝ³) :
    u = frv q p n (⟪u, q⟫ / ⟪q, q⟫) (⟪u, p⟫ / ⟪p, p⟫) (⟪u, n⟫ / ⟪n, n⟫) := by
  have hD : Split.det3 q p n ≠ 0 := by
    intro h
    have := k0m_det_sq hpq hpn hqn
    rw [h] at this
    have : 0 < ⟪q, q⟫ * ⟪p, p⟫ * ⟪n, n⟫ := by positivity
    linarith
  set r := u - frv q p n (⟪u, q⟫ / ⟪q, q⟫) (⟪u, p⟫ / ⟪p, p⟫) (⟪u, n⟫ / ⟪n, n⟫) with hr
  have hqp : ⟪q, p⟫ = 0 := by rw [real_inner_comm]; exact hpq
  have hnp : ⟪n, p⟫ = 0 := by rw [real_inner_comm]; exact hpn
  have hnq : ⟪n, q⟫ = 0 := by rw [real_inner_comm]; exact hqn
  have i1 : ⟪q, r⟫ = 0 := by
    rw [hr, inner_sub_right]; simp only [frv, inner_add_right, real_inner_smul_right, hqp, hqn, real_inner_comm u q]
    field_simp; ring
  have i2 : ⟪p, r⟫ = 0 := by
    rw [hr, inner_sub_right]; simp only [frv, inner_add_right, real_inner_smul_right, hpq, hpn, real_inner_comm u p]
    field_simp; ring
  have i3 : ⟪n, r⟫ = 0 := by
    rw [hr, inner_sub_right]; simp only [frv, inner_add_right, real_inner_smul_right, hnq, hnp, real_inner_comm u n]
    field_simp; ring
  have hc := congrArg (fun v => ⟪v, r⟫) (k0m_cramer q p n r)
  simp only [real_inner_smul_left, inner_add_left, i1, i2, i3, mul_zero, add_zero] at hc
  have hr0 : r = 0 := inner_self_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hD)
  rw [hr, sub_eq_zero] at hr0
  exact hr0

/-! ### One Edge-Plane row along `w(ε) = W + ε d - ε² n` -/

/-- The quadratic view curve in the frame. -/
noncomputable def k0mW (q p n : ℝ³) (ε : ℝ) : ℝ³ := frv q p n 1 ε (-ε ^ 2)

set_option maxHeartbeats 1000000 in
/-- **One row** (base edge `D = p`, `⟪D, w⟫ = ε L`): with `α = Ω ε L θ`, `μ = -Ω`, `s = ε (Ω² κ ε) ⟪D, w⟫ / |w|²`,
the row of the edge `E = (EA, EB, EC)` at the end `u = (uA, uB, uC)` (frame coordinates relative to the base point) is
`Ω²` times the quartic `p0 + ε (p1 + ε (p2 + ε (p3 + ε p4)))` below; positive for small `ε > 0` when its first
non-zero coefficient is. -/
theorem k0m_row (q p n : ℝ³) {Q L N Ω : ℝ} (hpq : ⟪p, q⟫ = 0) (hpn : ⟪p, n⟫ = 0) (hqn : ⟪q, n⟫ = 0)
    (hQ : ⟪q, q⟫ = Q) (hL : ⟪p, p⟫ = L) (hN : ⟪n, n⟫ = N) (hΩ : Split.det3 q p n = Ω) (hΩ0 : Ω ≠ 0) (hL0 : 0 < L)
    (uA uB uC EA EB EC θ κ : ℝ)
    (h : let z0 := uA * Q; let z1 := uB * L; let z2 := -(uC * N)
      0 < z0 * EC ∨ (z0 * EC = 0 ∧ 0 < -(L * θ - z1) * EC) ∨
        (z0 * EC = 0 ∧ -(L * θ - z1) * EC = 0 ∧ 0 < z2 * EC + z0 * EA - κ * L * z0 * EB) ∨
        (z0 * EC = 0 ∧ -(L * θ - z1) * EC = 0 ∧ z2 * EC + z0 * EA - κ * L * z0 * EB = 0 ∧
          0 < (z1 - L * θ) * EA + κ * L * (EA * uA * Q + EC * uC * N))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < (Ω * (ε * (L * θ)) + -Ω * ⟪frv q p n uA uB uC, k0mW q p n ε⟫) *
          Split.det3 (frv q p n EA EB EC) (frv q p n 0 1 0) (k0mW q p n ε) +
        (ε * (Ω ^ 2 * κ * ε) * ⟪frv q p n 0 1 0, k0mW q p n ε⟫ / ⟪k0mW q p n ε, k0mW q p n ε⟫) *
          (Split.det3 (frv q p n EA EB EC) (cross (k0mW q p n ε) (frv q p n uA uB uC)) (k0mW q p n ε) +
            (⟪frv q p n uA uB uC, k0mW q p n ε⟫ / ⟪frv q p n 0 1 0, k0mW q p n ε⟫) *
              Split.det3 (frv q p n EA EB EC) (cross (frv q p n 0 1 0) (k0mW q p n ε)) (k0mW q p n ε)) := by
  simp only at h
  have hΩ2 : 0 < Ω ^ 2 := by positivity
  have hev := k0m_ev _ _ _ _ (-(uC * N) * EA - κ * L * (-(uC * N)) * EB) h
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hε0
  have hε0' : (0 : ℝ) < ε := hε0
  have hD : ⟪frv q p n 0 1 0, k0mW q p n ε⟫ = ε * L := by
    rw [k0mW, inner_frv hpq hpn hqn, hQ, hL, hN]; ring
  rw [epm_row_eq _ _ _ _ _ _ _ _ (by rw [hD]; positivity)]
  simp only [k0mW, inner_frv hpq hpn hqn, det3_frv, hQ, hL, hN, hΩ]
  convert mul_pos hΩ2 hε using 1
  ring

set_option maxHeartbeats 4000000 in
/-- **Lemma EPK0M (frame form)**: five points `X 0 .. X 4` (the rim) with, in an orthogonal frame `(q, p, n)`,
`X 1, X 4` level with `X 2` along `q` and `X 0` above, `X 3 - X 2 = p` (the base edge), `X 0, X 1, X 4` at one height
`c > 0` along `n` (`X 2, X 3` at `0`), and along `p`: `b5 < b3 ≤ b4`, `b5 < |p|²`, `0 < b4` (`b v = ⟪X v - X 2, p⟫`).
Then for all small `ε > 0` the view `q + ε p - ε² n` carries Edge-Plane rows on base edge `2 → 3`. -/
theorem k0m_ep (q p n : ℝ³) (X : ZMod 5 → ℝ³) (hpq : ⟪p, q⟫ = 0) (hpn : ⟪p, n⟫ = 0) (hqn : ⟪q, n⟫ = 0)
    (hq : 0 < ⟪q, q⟫) (hp : 0 < ⟪p, p⟫) (hn : 0 < ⟪n, n⟫)
    (hA1 : ⟪X 1 - X 2, q⟫ = 0) (hA4 : ⟪X 4 - X 2, q⟫ = 0) (hA0 : 0 < ⟪X 0 - X 2, q⟫) (hB3 : X 3 - X 2 = p)
    (hC0 : ⟪X 0 - X 2, n⟫ = ⟪X 1 - X 2, n⟫) (hC4 : ⟪X 4 - X 2, n⟫ = ⟪X 1 - X 2, n⟫) (hC1 : 0 < ⟪X 1 - X 2, n⟫)
    (hb1 : ⟪X 1 - X 2, p⟫ < ⟪X 0 - X 2, p⟫) (hb0 : ⟪X 0 - X 2, p⟫ ≤ ⟪X 4 - X 2, p⟫)
    (hb14 : ⟪X 1 - X 2, p⟫ < ⟪p, p⟫) (hb24 : 0 < ⟪X 4 - X 2, p⟫) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), EPCert X (k0mW q p n ε) := by
  set Q := ⟪q, q⟫ with hQd
  set L := ⟪p, p⟫ with hLd
  set N := ⟪n, n⟫ with hNd
  set Ω := Split.det3 q p n with hΩd
  have hΩ0 : Ω ≠ 0 := by
    intro h
    have := k0m_det_sq hpq hpn hqn
    rw [← hΩd, h] at this
    have : 0 < Q * L * N := by positivity
    linarith
  set h3 := ⟪X 0 - X 2, q⟫ / Q with hh3
  set b3 := ⟪X 0 - X 2, p⟫ / L with hb3
  set b5 := ⟪X 1 - X 2, p⟫ / L with hb5
  set b4 := ⟪X 4 - X 2, p⟫ / L with hb4
  set c := ⟪X 1 - X 2, n⟫ / N with hc
  have fr := k0m_frame hpq hpn hqn hq hp hn
  have hf0 : X 0 - X 2 = frv q p n h3 b3 c := by
    rw [fr (X 0 - X 2)]; exact frv_congr _ _ _ rfl rfl (by rw [hC0])
  have hf1 : X 1 - X 2 = frv q p n 0 b5 c := by
    rw [fr (X 1 - X 2)]; exact frv_congr _ _ _ (by rw [hA1, zero_div]) rfl rfl
  have hf4 : X 4 - X 2 = frv q p n 0 b4 c := by
    rw [fr (X 4 - X 2)]; exact frv_congr _ _ _ (by rw [hA4, zero_div]) rfl (by rw [hC4])
  have hf3 : X 3 - X 2 = frv q p n 0 1 0 := by rw [hB3]; simp [frv]
  have hf2 : X 2 - X 2 = frv q p n 0 0 0 := by simp [frv]
  have hdf : ∀ i j : ZMod 5, X i - X j = (X i - X 2) - (X j - X 2) := fun i j => by abel
  have hh3p : 0 < h3 := div_pos hA0 hq
  have hcp : 0 < c := div_pos hC1 hn
  have h53 : b5 < b3 := div_lt_div_of_pos_right hb1 hp
  have h34 : b3 ≤ b4 := div_le_div_of_nonneg_right hb0 hp.le
  have h51 : b5 < 1 := by rw [hb5, div_lt_one hp]; exact hb14
  have h40 : 0 < b4 := div_pos hb24 hp
  set θ := (max b5 0 + min b4 1) / 2 with hθ
  have hmm : max b5 0 < min b4 1 := max_lt (lt_min (by linarith) h51) (lt_min h40 one_pos)
  have hθ5 : b5 < θ := by have := le_max_left b5 0; linarith
  have hθ0 : 0 < θ := by have := le_max_right b5 0; linarith
  have hθ4 : θ < b4 := by have := min_le_left b4 1; linarith
  have hθ1 : θ < 1 := by have := min_le_right b4 1; linarith
  set κ := 2 * h3 / (L * (b3 - b5)) with hκ
  have hκL : κ * L * (b3 - b5) = 2 * h3 := by
    rw [hκ]; field_simp
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact div_nonneg (by linarith) (mul_nonneg hp.le (by linarith))
  -- one row for each (i, j)
  have R : ∀ (i j : ZMod 5) (EA EB EC uA uB uC : ℝ), X (i + 1) - X i = frv q p n EA EB EC →
      X j - X 2 = frv q p n uA uB uC →
      (let z0 := uA * Q; let z1 := uB * L; let z2 := -(uC * N)
        0 < z0 * EC ∨ (z0 * EC = 0 ∧ 0 < -(L * θ - z1) * EC) ∨
          (z0 * EC = 0 ∧ -(L * θ - z1) * EC = 0 ∧ 0 < z2 * EC + z0 * EA - κ * L * z0 * EB) ∨
          (z0 * EC = 0 ∧ -(L * θ - z1) * EC = 0 ∧ z2 * EC + z0 * EA - κ * L * z0 * EB = 0 ∧
            0 < (z1 - L * θ) * EA + κ * L * (EA * uA * Q + EC * uC * N))) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (Ω * (ε * (L * θ)) + -Ω * ⟪X j - X 2, k0mW q p n ε⟫) *
          Split.det3 (X (i + 1) - X i) (X (2 + 1) - X 2) (k0mW q p n ε) +
        (ε * (Ω ^ 2 * κ * ε) * ⟪X 3 - X 2, k0mW q p n ε⟫ / ⟪k0mW q p n ε, k0mW q p n ε⟫) *
          Split.edgePlaneSpin X (k0mW q p n ε) 2 i j := by
    intro i j EA EB EC uA uB uC hE hu hP
    have h23 : X (2 + 1) - X 2 = frv q p n 0 1 0 := hf3
    unfold Split.edgePlaneSpin
    rw [hE, hu, h23, hf3]
    exact k0m_row q p n hpq hpn hqn rfl rfl rfl rfl hΩ0 hp uA uB uC EA EB EC θ κ hP
  have r00 := R 0 0 (0 - h3) (b5 - b3) (c - c) h3 b3 c
    (by show X 1 - X 0 = _; rw [hdf 1 0, hf1, hf0, frv_sub]) hf0
    (by dsimp only; right; right; left
        refine ⟨by ring, by ring, ?_⟩
        have e : -(c * N) * (c - c) + h3 * Q * (0 - h3) - κ * L * (h3 * Q) * (b5 - b3) =
            h3 * Q * (κ * L * (b3 - b5) - h3) := by ring
        rw [e, hκL]; nlinarith [mul_pos (mul_pos hh3p hq) hh3p])
  have r01 := R 0 1 (0 - h3) (b5 - b3) (c - c) 0 b5 c
    (by show X 1 - X 0 = _; rw [hdf 1 0, hf1, hf0, frv_sub]) hf1
    (by dsimp only; right; right; right
        refine ⟨by ring, by ring, by ring, ?_⟩
        nlinarith [mul_pos (mul_pos hp hh3p) (sub_pos.2 hθ5)])
  have r11 := R 1 1 (0 - 0) (0 - b5) (0 - c) 0 b5 c
    (by show X 2 - X 1 = _; rw [hdf 2 1, hf2, hf1, frv_sub]) hf1
    (by dsimp only; right; left
        refine ⟨by ring, ?_⟩
        nlinarith [mul_pos (mul_pos hp (sub_pos.2 hθ5)) hcp])
  have r12 := R 1 2 (0 - 0) (0 - b5) (0 - c) 0 0 0
    (by show X 2 - X 1 = _; rw [hdf 2 1, hf2, hf1, frv_sub]) hf2
    (by dsimp only; right; left
        refine ⟨by ring, ?_⟩
        nlinarith [mul_pos (mul_pos hp hθ0) hcp])
  have r33 := R 3 3 (0 - 0) (b4 - 1) (c - 0) 0 1 0
    (by show X 4 - X 3 = _; rw [hdf 4 3, hf4, hf3, frv_sub]) hf3
    (by dsimp only; right; left
        refine ⟨by ring, ?_⟩
        nlinarith [mul_pos (mul_pos hp (sub_pos.2 hθ1)) hcp])
  have r34 := R 3 4 (0 - 0) (b4 - 1) (c - 0) 0 b4 c
    (by show X 4 - X 3 = _; rw [hdf 4 3, hf4, hf3, frv_sub]) hf4
    (by dsimp only; right; left
        refine ⟨by ring, ?_⟩
        nlinarith [mul_pos (mul_pos hp (sub_pos.2 hθ4)) hcp])
  have r44 := R 4 4 (h3 - 0) (b3 - b4) (c - c) 0 b4 c
    (by show X 0 - X 4 = _; rw [hdf 0 4, hf0, hf4, frv_sub]) hf4
    (by dsimp only; right; right; right
        refine ⟨by ring, by ring, by ring, ?_⟩
        nlinarith [mul_pos (mul_pos hp hh3p) (sub_pos.2 hθ4)])
  have r40 := R 4 0 (h3 - 0) (b3 - b4) (c - c) h3 b3 c
    (by show X 0 - X 4 = _; rw [hdf 0 4, hf0, hf4, frv_sub]) hf0
    (by dsimp only; right; right; left
        refine ⟨by ring, by ring, ?_⟩
        have e : -(c * N) * (c - c) + h3 * Q * (h3 - 0) - κ * L * (h3 * Q) * (b3 - b4) =
            h3 * Q * (h3 + κ * L * (b4 - b3)) := by ring
        rw [e]
        have : 0 ≤ κ * L * (b4 - b3) := mul_nonneg (mul_nonneg hκ0 hp.le) (by linarith)
        nlinarith [mul_pos (mul_pos hh3p hq) hh3p, mul_nonneg (mul_pos hh3p hq).le this])
  filter_upwards [r00, r01, r11, r12, r33, r34, r44, r40, self_mem_nhdsWithin] with ε h00 h01 h11 h12 h33 h34' h44
    h40' hε
  have hε' : (0 : ℝ) < ε := hε
  refine ⟨2, ε * (Ω ^ 2 * κ * ε) * ⟪X 3 - X 2, k0mW q p n ε⟫ / ⟪k0mW q p n ε, k0mW q p n ε⟫,
    Ω * (ε * (L * θ)), -Ω, ?_, ?_⟩
  · show ⟪X 3 - X 2, k0mW q p n ε⟫ ≠ 0
    rw [hf3, k0mW, inner_frv hpq hpn hqn]
    have : (0 : ℝ) < 0 * 1 * Q + 1 * ε * L + 0 * -ε ^ 2 * N := by nlinarith
    exact this.ne'
  · intro i j hi hj
    fin_cases i
    · rcases hj with rfl | rfl
      · exact h00
      · exact h01
    · rcases hj with rfl | rfl
      · exact h11
      · exact h12
    · exact absurd rfl hi
    · rcases hj with rfl | rfl
      · exact h33
      · exact h34'
    · rcases hj with rfl | rfl
      · exact h44
      · exact h40'

/-! ### The cell `235 236 346` and its hidden vertices -/

/-- Rim `3 5 2 6 4` (case `zK 5 < zK 3`, base edge `2 → 6`). -/
def rimK0MA : ZMod 5 → Fin 7 := ![3, 5, 2, 6, 4]
/-- The same rim listed `3 4 6 2 5` (case `zK 3 = zK 5`, base edge `6 → 2`). -/
def rimK0MB : ZMod 5 → Fin 7 := ![3, 4, 6, 2, 5]

/-- Cell `U = 235 236 346`, rim `3 5 2 6 4`, vertices `0`, `1` hidden. -/
def cellK0MA : Cell24 where
  k := 5
  hk := by norm_num
  r := rimK0MA
  U := {6, 7, 8}
  inj := by unfold rimK0MA; cell24_rim_inj
  cyc := by decide

/-- Cell `U = 235 236 346`, rim listed `3 4 6 2 5`. -/
def cellK0MB : Cell24 where
  k := 5
  hk := by norm_num
  r := rimK0MB
  U := {6, 7, 8}
  inj := by unfold rimK0MB; cell24_rim_inj
  cyc := by decide

theorem k0m_hid0 (F : S0xFac 9 s0x_S24 x) {w : ℝ³} (hcell : CellAt F {6, 7, 8} (univ \ {6, 7, 8}) w) :
    ∃ p ∈ univ.image x, ∃ q ∈ univ.image x, ∃ r ∈ univ.image x,
      0 < Split.det3 (q - p) (r - p) w ∧ 0 < Split.det3 (q - p) (x 0 - p) w ∧
      0 < Split.det3 (r - q) (x 0 - q) w ∧ 0 < Split.det3 (p - r) (x 0 - r) w := by
  obtain ⟨p, q, r, hp, hq, hr, d1, d2, d3, d4⟩ :=
    DeepC.hidden_zero_of_T0 F (fun t ht => hcell.2 t (by fin_cases t <;> simp_all))
  have hsub : ∀ y ∈ univ.image (x ∘ (0 : Fin 7).succAbove), y ∈ univ.image x := by
    intro y hy
    rcases mem_image.mp hy with ⟨i, _, rfl⟩
    exact mem_image_of_mem x (mem_univ _)
  exact ⟨p, hsub p hp, q, hsub q hq, r, hsub r hr, d1, d2, d3, d4⟩

theorem cellK0MA_hid : cellK0MA.Hid := by
  intro x F w hcell m hm
  fin_cases m
  · exact k0m_hid0 F hcell
  · exact hidden_one F (Or.inl ⟨hcell.2 0 (by decide), hcell.2 5 (by decide), hcell.2 1 (by decide)⟩)
  · exact absurd rfl (hm 2)
  · exact absurd rfl (hm 0)
  · exact absurd rfl (hm 4)
  · exact absurd rfl (hm 1)
  · exact absurd rfl (hm 3)

theorem cellK0MB_hid : cellK0MB.Hid := by
  intro x F w hcell m hm
  fin_cases m
  · exact k0m_hid0 F hcell
  · exact hidden_one F (Or.inl ⟨hcell.2 0 (by decide), hcell.2 5 (by decide), hcell.2 1 (by decide)⟩)
  · exact absurd rfl (hm 3)
  · exact absurd rfl (hm 0)
  · exact absurd rfl (hm 1)
  · exact absurd rfl (hm 4)
  · exact absurd rfl (hm 2)

/-- A facet functional along `w(ε)`: lexicographic sign at `(q, p, -n)`. -/
theorem k0m_fac (v q p n : ℝ³)
    (h : 0 < ⟪v, q⟫ ∨ (⟪v, q⟫ = 0 ∧ 0 < ⟪v, p⟫) ∨ (⟪v, q⟫ = 0 ∧ ⟪v, p⟫ = 0 ∧ 0 < -⟪v, n⟫)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪v, k0mW q p n ε⟫ := by
  have hev := k0m_ev ⟪v, q⟫ ⟪v, p⟫ (-⟪v, n⟫) 0 0 (by
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h)))
  refine hev.mono fun ε hε => ?_
  have e : ⟪v, k0mW q p n ε⟫ = ⟪v, q⟫ + ε * (⟪v, p⟫ + ε * (-⟪v, n⟫ + ε * (0 + ε * 0))) := by
    simp only [k0mW, frv, inner_add_right, real_inner_smul_right]; ring
  rw [e]; exact hε

/-- **The cell along `w(ε)`**: `235 236 346` up, the other six down, for small `ε > 0`, from the lexicographic signs
at `(W, d', -N 3)`. -/
theorem k0m_cell (F : S0xFac 9 s0x_S24 x) (q p : ℝ³)
    (f0 : ⟪F.N 0, q⟫ < 0) (f1 : ⟪F.N 1, q⟫ < 0) (f4 : ⟪F.N 4, q⟫ < 0) (f5 : ⟪F.N 5, q⟫ < 0) (f7 : 0 < ⟪F.N 7, q⟫)
    (f3 : ⟪F.N 3, q⟫ = 0) (f3p : ⟪F.N 3, p⟫ = 0) (hn : 0 < ⟪F.N 3, F.N 3⟫)
    (f2 : ⟪F.N 2, q⟫ < 0 ∨ (⟪F.N 2, q⟫ = 0 ∧ ⟪F.N 2, p⟫ < 0))
    (f6 : 0 < ⟪F.N 6, q⟫ ∨ (⟪F.N 6, q⟫ = 0 ∧ 0 < ⟪F.N 6, p⟫))
    (f8 : 0 < ⟪F.N 8, q⟫ ∨ (⟪F.N 8, q⟫ = 0 ∧ 0 < ⟪F.N 8, p⟫)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F {6, 7, 8} (univ \ {6, 7, 8}) (k0mW q p (F.N 3) ε) := by
  have up : ∀ t : Fin 9, (0 < ⟪F.N t, q⟫ ∨ (⟪F.N t, q⟫ = 0 ∧ 0 < ⟪F.N t, p⟫)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪F.N t, k0mW q p (F.N 3) ε⟫ := fun t h => k0m_fac _ _ _ _ (by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h))
  have dn : ∀ t : Fin 9, (⟪F.N t, q⟫ < 0 ∨ (⟪F.N t, q⟫ = 0 ∧ ⟪F.N t, p⟫ < 0) ∨
      (⟪F.N t, q⟫ = 0 ∧ ⟪F.N t, p⟫ = 0 ∧ 0 < ⟪F.N t, F.N 3⟫)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪F.N t, k0mW q p (F.N 3) ε⟫ < 0 := fun t h => by
    have := k0m_fac (-F.N t) q p (F.N 3) (by
      simp only [inner_neg_left]
      rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl ⟨by rw [h1, neg_zero], by linarith⟩)
      · exact Or.inr (Or.inr ⟨by rw [h1, neg_zero], by rw [h2, neg_zero], by linarith⟩))
    refine this.mono fun ε hε => ?_
    rw [inner_neg_left] at hε; linarith
  refine ((eventually_all_finset _).2 fun t ht => ?_).and ((eventually_all_finset _).2 fun t ht => ?_)
  · rcases (by decide : ∀ t : Fin 9, t ∈ ({6, 7, 8} : Finset (Fin 9)) → t = 6 ∨ t = 7 ∨ t = 8) t ht with
      rfl | rfl | rfl
    · exact up 6 f6
    · exact up 7 (Or.inl f7)
    · exact up 8 f8
  · rcases (by decide : ∀ t : Fin 9, t ∈ univ \ ({6, 7, 8} : Finset (Fin 9)) →
        t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) t ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact dn 0 (Or.inl f0)
    · exact dn 1 (Or.inl f1)
    · exact dn 2 (by rcases f2 with h | h <;> first | exact Or.inl h | exact Or.inr (Or.inl h))
    · exact dn 3 (Or.inr (Or.inr ⟨f3, f3p, hn⟩))
    · exact dn 4 (Or.inl f4)
    · exact dn 5 (Or.inl f5)

/-! ### The Edge-Plane leaf on the tie `C2 = C4` -/

/-- On the K0 tie (with `⟪x 0 - x 1, d⟫ = 0`): `zK 2 < 0 < zK 6` from `zK 4 > 0 ≥ zK 5` (`x 4`, `x 5` in the oblique
frame at `1`, `b, c > 0`). -/
theorem k0m_z26 (F : S0xFac 9 s0x_S24 x) (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (hz4 : 0 < zK x 4) (hz5 : zK x 5 ≤ 0) :
    zK x 2 < 0 ∧ 0 < zK x 6 := by
  have T := M4.type24OfFac F
  have hd : ⟪x 0 - x 1, x 6 - x 2⟫ = 0 := by
    rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_right, h01, neg_zero]
  have hv : ∀ v : Fin 7, zK x v = oblX2 x v * zK x 2 + oblX6 x v * zK x 6 := by
    intro v
    have hr := T.rep v
    have e : x v - x 0 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) -
        (x 0 - x 1) := by
      conv_lhs => rw [hr]
      abel
    have e2 : x 2 - x 1 = (x 2 - x 0) + (x 0 - x 1) := by abel
    have e6 : x 6 - x 1 = (x 6 - x 0) + (x 0 - x 1) := by abel
    simp only [zK]
    rw [e, e2, e6]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hd]
    ring
  have hL : zK x 6 - zK x 2 = ⟪x 6 - x 2, x 6 - x 2⟫ := by
    simp only [zK, ← inner_sub_left]; congr 1; abel
  have hD := k0k_D F
  have h4 := hv 4
  have h5 := hv 5
  have b4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have c4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have b5 : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have c5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  constructor
  · nlinarith [mul_pos c5 hD]
  · nlinarith [mul_pos b4 hD]

theorem k0m_zd (v : Fin 7) : ⟪x v - x 2, x 6 - x 2⟫ = zK x v - zK x 2 := by
  simp only [zK, ← inner_sub_left]; congr 1; abel

theorem k0m_zd' (v : Fin 7) : ⟪x v - x 6, x 2 - x 6⟫ = zK x 6 - zK x v := by
  rw [show x 2 - x 6 = -(x 6 - x 2) by abel, inner_neg_right]
  simp only [zK, ← inner_sub_left]; rw [← neg_sub, ← inner_neg_left]; congr 1; abel

set_option maxHeartbeats 1000000 in
/-- **Lemma EPK0M**: on the K0 tie with `a4 > 1`, `zK 5 ≤ 0 < zK 4`, on the right-angle tie `C2 = C4` with
`zK 5 ≤ zK 3 ≤ zK 4`, an Edge-Plane view exists: `wK + ε d - ε² N 3` (rim `3 5 2 6 4`, base edge `2 → 6`) for
`zK 5 < zK 3`, `wK - ε d - ε² N 3` (rim `3 4 6 2 5`, base edge `6 → 2`) for `zK 3 = zK 5`, small `ε > 0`
(`k0m_ep`, `k0m_cell`).  Carbon A97 Theorem 1.5, refereed (case B with a repaired separator). -/
theorem edgePlaneAny_of_k0C24 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (hA : 1 < oblX0 x 4) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hz4 : 0 < zK x 4) (hz5 : zK x 5 ≤ 0)
    (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (hC : ⟪x 2, wK x⟫ = ⟪x 4, wK x⟫) (h53 : zK x 5 ≤ zK x 3)
    (h34 : zK x 3 ≤ zK x 4) : Gen.EdgePlaneAny x := by
  have h4 := hA.le
  obtain ⟨f0, f1, f4, f5, f7, f3⟩ := k0l_fw F hkJ hS3 hA hst hdec hz4 hz5
  obtain ⟨sp6, sp8⟩ := k0l_sp F hdec
  have n6 : 0 < -F.f 6 (x 0) := by linarith [F.neg 6 0 (by decide)]
  have n8 : 0 < -F.f 8 (x 0) := by linarith [F.neg 8 0 (by decide)]
  have hz3 := k0l_z3 hdec
  have h43 := k0k_c43 F hkJ hS3 h4 hst hdec hbr
  have h04 := k0k_c04 F hkJ hS3 h4 hst hdec hbr
  have h45 := k0k_c45 F hkJ hS3 h4
  have h26 := k0k_c26 x
  obtain ⟨hz2, hz6⟩ := k0m_z26 F h01 hz4 hz5
  have hD := k0k_D F
  -- the frame (wK, d, N 3)
  have odW : ⟪x 6 - x 2, wK x⟫ = 0 := by
    rw [wK_inner, real_inner_comm, real_inner_comm (x 4 - x 0)]; simp only [zK]; ring
  have oWn : ⟪wK x, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact f3
  have odn : ⟪x 6 - x 2, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact k0k_f3d F hS3
  have hW : 0 < ⟪wK x, wK x⟫ := by
    refine real_inner_self_pos.2 fun h => ?_
    rw [h, inner_zero_right, inner_zero_right] at h04; exact lt_irrefl _ h04
  have hn : 0 < ⟪F.N 3, F.N 3⟫ := by
    refine real_inner_self_pos.2 fun h => ?_
    have e := F.inner_sub 3 2 3
    rw [h, inner_zero_left, F.zero 3 3 (by decide)] at e
    linarith [F.neg 3 2 (by decide)]
  have f32 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have i3 : ∀ v : Fin 7, v ∈ s0x_S24 3 → ∀ u : Fin 7, ⟪x v - x u, F.N 3⟫ = -F.f 3 (x u) := by
    intro v hv u; rw [real_inner_comm, F.inner_sub, F.zero 3 v hv, zero_sub]
  have hW2 : ∀ v : Fin 7, ⟪x v - x 2, wK x⟫ = ⟪x v, wK x⟫ - ⟪x 4, wK x⟫ := fun v => by
    rw [inner_sub_left, hC]
  have hW6 : ∀ v : Fin 7, ⟪x v - x 6, wK x⟫ = ⟪x v, wK x⟫ - ⟪x 4, wK x⟫ := fun v => by
    rw [inner_sub_left, ← h26, hC]
  rcases h53.lt_or_eq with hA' | hB'
  · -- case A: zK 5 < zK 3, rim 3 5 2 6 4, d' = d
    have hep := k0m_ep (wK x) (x 6 - x 2) (F.N 3) (fun i => x (rimK0MA i)) odW odn oWn hW hD hn
      (show ⟪x 5 - x 2, wK x⟫ = 0 by rw [hW2, h45, sub_self])
      (show ⟪x 4 - x 2, wK x⟫ = 0 by rw [hW2, sub_self])
      (show 0 < ⟪x 3 - x 2, wK x⟫ by rw [hW2]; linarith) rfl
      (show ⟪x 3 - x 2, F.N 3⟫ = ⟪x 5 - x 2, F.N 3⟫ by rw [i3 3 (by decide), i3 5 (by decide)])
      (show ⟪x 4 - x 2, F.N 3⟫ = ⟪x 5 - x 2, F.N 3⟫ by rw [i3 4 (by decide), i3 5 (by decide)])
      (show 0 < ⟪x 5 - x 2, F.N 3⟫ by rw [i3 5 (by decide)]; linarith)
      (show ⟪x 5 - x 2, x 6 - x 2⟫ < ⟪x 3 - x 2, x 6 - x 2⟫ by rw [k0m_zd, k0m_zd]; linarith)
      (show ⟪x 3 - x 2, x 6 - x 2⟫ ≤ ⟪x 4 - x 2, x 6 - x 2⟫ by rw [k0m_zd, k0m_zd]; linarith)
      (show ⟪x 5 - x 2, x 6 - x 2⟫ < ⟪x 6 - x 2, x 6 - x 2⟫ by
        rw [k0m_zd, k0m_zd]; linarith)
      (show 0 < ⟪x 4 - x 2, x 6 - x 2⟫ by rw [k0m_zd]; linarith)
    have f2 : ⟪F.N 2, wK x⟫ < 0 ∨ (⟪F.N 2, wK x⟫ = 0 ∧ ⟪F.N 2, x 6 - x 2⟫ < 0) := by
      rcases hz5.lt_or_eq with h | h
      · left; rw [k0l_f2]; nlinarith [F.neg 2 4 (by decide)]
      · right; refine ⟨by rw [k0l_f2, h]; ring, ?_⟩
        rw [F.inner_sub, F.zero 2 2 (by decide), sub_zero]; exact F.neg 2 6 (by decide)
    have f6 : 0 < ⟪F.N 6, wK x⟫ ∨ (⟪F.N 6, wK x⟫ = 0 ∧ 0 < ⟪F.N 6, x 6 - x 2⟫) :=
      Or.inl (pos_of_mul_pos_right (a := s) (by rw [sp6]; exact mul_pos n6 (by linarith)) hs.le)
    have f8 : 0 < ⟪F.N 8, wK x⟫ ∨ (⟪F.N 8, wK x⟫ = 0 ∧ 0 < ⟪F.N 8, x 6 - x 2⟫) := by
      rcases h34.lt_or_eq with h | h
      · exact Or.inl (pos_of_mul_pos_right (a := t) (by rw [sp8]; exact mul_pos n8 (by linarith)) ht.le)
      · right; refine ⟨?_, ?_⟩
        · have : t * ⟪F.N 8, wK x⟫ = 0 := by rw [sp8, h, sub_self, mul_zero]
          exact (mul_eq_zero.mp this).resolve_left ht.ne'
        · rw [F.inner_sub, F.zero 8 6 (by decide), zero_sub]; linarith [F.neg 8 2 (by decide)]
    have hcell := k0m_cell F (wK x) (x 6 - x 2) f0 f1 f4 f5 f7 f3 (k0k_f3d F hS3) hn f2 f6 f8
    obtain ⟨ε, hE, hc⟩ := (hep.and hcell).exists
    exact edgePlaneAny_of_cellEP F cellK0MA hc (cellK0MA_hid F hc) hE
  · -- case B: zK 3 = zK 5 (< 0), rim 3 4 6 2 5, d' = -d
    have hz5' : zK x 5 < 0 := by
      rcases hz5.lt_or_eq with h | h
      · exact h
      · rw [h] at hB' hz3; nlinarith [mul_pos hs hz4]
    have odW' : ⟪x 2 - x 6, wK x⟫ = 0 := by
      rw [show x 2 - x 6 = -(x 6 - x 2) by abel, inner_neg_left, odW, neg_zero]
    have odn' : ⟪x 2 - x 6, F.N 3⟫ = 0 := by
      rw [show x 2 - x 6 = -(x 6 - x 2) by abel, inner_neg_left, odn, neg_zero]
    have hD' : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := by
      rw [show x 2 - x 6 = -(x 6 - x 2) by abel, inner_neg_left, inner_neg_right, neg_neg]; exact hD
    have hep := k0m_ep (wK x) (x 2 - x 6) (F.N 3) (fun i => x (rimK0MB i)) odW' odn' oWn hW hD' hn
      (show ⟪x 4 - x 6, wK x⟫ = 0 by rw [hW6, sub_self])
      (show ⟪x 5 - x 6, wK x⟫ = 0 by rw [hW6, h45, sub_self])
      (show 0 < ⟪x 3 - x 6, wK x⟫ by rw [hW6]; linarith) rfl
      (show ⟪x 3 - x 6, F.N 3⟫ = ⟪x 4 - x 6, F.N 3⟫ by rw [i3 3 (by decide), i3 4 (by decide)])
      (show ⟪x 5 - x 6, F.N 3⟫ = ⟪x 4 - x 6, F.N 3⟫ by rw [i3 5 (by decide), i3 4 (by decide)])
      (show 0 < ⟪x 4 - x 6, F.N 3⟫ by rw [i3 4 (by decide), ← hS3]; linarith)
      (show ⟪x 4 - x 6, x 2 - x 6⟫ < ⟪x 3 - x 6, x 2 - x 6⟫ by rw [k0m_zd', k0m_zd']; linarith)
      (show ⟪x 3 - x 6, x 2 - x 6⟫ ≤ ⟪x 5 - x 6, x 2 - x 6⟫ by rw [k0m_zd', k0m_zd']; linarith)
      (show ⟪x 4 - x 6, x 2 - x 6⟫ < ⟪x 2 - x 6, x 2 - x 6⟫ by rw [k0m_zd', k0m_zd']; linarith)
      (show 0 < ⟪x 5 - x 6, x 2 - x 6⟫ by rw [k0m_zd']; linarith)
    have f2 : ⟪F.N 2, wK x⟫ < 0 ∨ (⟪F.N 2, wK x⟫ = 0 ∧ ⟪F.N 2, x 2 - x 6⟫ < 0) := by
      left; rw [k0l_f2]; nlinarith [F.neg 2 4 (by decide)]
    have f6 : 0 < ⟪F.N 6, wK x⟫ ∨ (⟪F.N 6, wK x⟫ = 0 ∧ 0 < ⟪F.N 6, x 2 - x 6⟫) := by
      right; refine ⟨?_, ?_⟩
      · have : s * ⟪F.N 6, wK x⟫ = 0 := by rw [sp6, hB', sub_self, mul_zero]
        exact (mul_eq_zero.mp this).resolve_left hs.ne'
      · rw [F.inner_sub, F.zero 6 2 (by decide), zero_sub]; linarith [F.neg 6 6 (by decide)]
    have f8 : 0 < ⟪F.N 8, wK x⟫ ∨ (⟪F.N 8, wK x⟫ = 0 ∧ 0 < ⟪F.N 8, x 2 - x 6⟫) :=
      Or.inl (pos_of_mul_pos_right (a := t) (by rw [sp8]; exact mul_pos n8 (by linarith)) ht.le)
    have hcell := k0m_cell F (wK x) (x 2 - x 6) f0 f1 f4 f5 f7 f3 (k0l_f3d' F hS3) hn f2 f6 f8
    obtain ⟨ε, hE, hc⟩ := (hep.and hcell).exists
    exact edgePlaneAny_of_cellEP F cellK0MB hc (cellK0MB_hid F hc) hE

/-! ### The residue after K0EP -/

/-- What a point of the K0 tie off the lex cells and off the Edge-Plane leaves satisfies after K0EP: `zK 5 ≤ 0`, a
K0I tie, and `a4 = 1` or `zK 4 ≤ 0` (the right-angle tie `C2 = C4` is gone: `edgePlaneAny_of_k0C24`). -/
def K0M0Res (F : S0xFac 9 s0x_S24 x) : Prop :=
  det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 → F.f 3 (x 2) = F.f 3 (x 6) → ⟪x 0 - x 1, x 2 - x 6⟫ = 0 →
    zK x 5 ≤ 0 ∧ K0ITie F ∧ (oblX0 x 4 = 1 ∨ zK x 4 ≤ 0)

/-- **Off the lex cells and the Edge-Plane leaves the K0 tie satisfies `K0M0Res`**: for `a4 > 1`, `zK 4 > 0` the
dispatch `lexAny_of_k0l` or the Edge-Plane leaf `edgePlaneAny_of_k0C24` applies (on the K0I ties too); off the K0I
ties `a4 > 1` and `zK 4 > 0` hold (`k0L0Res_of`'s argument). -/
theorem k0M0Res_of (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hI : K0I0Res F) (hK : K0K0Res F)
    (hL : ¬ Gen.LexAny F) (hE : ¬ Gen.EdgePlaneAny x) : K0M0Res F := by
  intro hkJ hS3 h01
  have hz5 := (hK hkJ hS3 h01).1
  have key : 1 < oblX0 x 4 → 0 < zK x 4 → False := fun hA hz4 => by
    by_cases hT : ⟪x 2, wK x⟫ = ⟪x 4, wK x⟫ ∧ zK x 5 ≤ zK x 3 ∧ zK x 3 ≤ zK x 4
    · exact hE (edgePlaneAny_of_k0C24 F hkJ hS3 hA hs ht hst hdec hbr hz4 hz5 h01 hT.1 hT.2.1 hT.2.2)
    · exact hL (lexAny_of_k0l F hkJ hS3 hA hs ht hst hdec hbr hz4 hz5 hT)
  by_cases hT : K0ITie F
  · refine ⟨hz5, hT, ?_⟩
    by_contra hc
    push Not at hc
    exact key (lt_of_le_of_ne h4 (Ne.symm hc.1)) hc.2
  · exfalso
    have hA : 1 < oblX0 x 4 := lt_of_le_of_ne h4 fun h => hT (Or.inl h.symm)
    have hz4 : 0 < zK x 4 := by
      rcases (hI hkJ hS3 h01).1 with hR | hR | hR
      · exact k0k_z4 F hkJ hS3 h4 hbr hR
      · exact k0l_z4R2 F hR
      · exact absurd hR hT
    exact key hA hz4

/-- `Q45ResWR40` with the K0EP leftover. -/
def Q45ResWR41 (F : S0xFac 9 s0x_S24 x) : Prop := Q45ResWR40 F ∧ K0M0Res F

/-- **`Q45ResWR40 ⊆ Q45ResWR41`** off the lex cells and the Edge-Plane leaves, in the corner `a4 ≥ 1` with the frame
bracket. -/
theorem q45ResWR41_of_R40 {F : S0xFac 9 s0x_S24 x} (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hL : ¬ Gen.LexAny F) (hE : ¬ Gen.EdgePlaneAny x)
    (h : Q45ResWR40 F) : Q45ResWR41 F := by
  obtain ⟨s, t, hs, ht, hst, hd, -⟩ := h.1.1.1.1.1.1.1.1.1.1.2
  exact ⟨h, k0M0Res_of F h4 hs ht hst hd hbr h.1.1.1.2 h.1.2 hL hE⟩

/-- [OPEN] **The special piece after K0EP, Rupert form**: `OpenSpecialR40` with `Q45ResWR41` in place of
`Q45ResWR40` (equivalent to it: `openSpecialR41_iff_R40`). -/
def OpenSpecialR41 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR41 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR41 ↔ OpenSpecialR40` (`q45ResWR41_of_R40` with `¬ LexAny`, `¬ EdgePlaneAny` from
`HoleFull`). -/
theorem openSpecialR41_iff_R40 : OpenSpecialR41 ↔ OpenSpecialR40 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR41_of_R40 h4 b3 hF.1.2.2.2.1 hF.1.2.2.2.2.2.2 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR41 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R41 (h : OpenSpecialR41) : OpenSpecialQU :=
  openSpecialQU_of_R40 (openSpecialR41_iff_R40.1 h)

/-- [PROVED] Generic + special (after K0EP) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R41 (h1 : OpenOB1) (h2 : OpenSpecialR41) : Open24Rupert :=
  open24Rupert_of_split_R40 h1 (openSpecialR41_iff_R40.1 h2)

end IK0M

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR41` (K0EP). -/
theorem open24Rupert_of_cellCoverEmpty28_R41 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR41) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R40 hN (OSpec.openSpecialR41_iff_R40.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR41`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R41 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR41) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R40 hN (OSpec.openSpecialR41_iff_R40.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR41`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R41 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR41) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R40 hN (OSpec.openSpecialR41_iff_R40.1 hS)

end Minimality.T24.Cell
