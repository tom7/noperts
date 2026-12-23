module

public import Minimality.Type29.Transport

/-!
# Type 29: the Transport endgame on the tie `t c = s e` (Astra A206 sections 1-2)

`endgame_tie`: the hypotheses of `Transport.endgame` with its guard `hii` replaced by
`t c = s e ∧ 0 < F0` give a contradiction (a first-order free view near the equal-depth
view of x1, x2, x3, x6).  `endgame'` combines it with `Transport.endgame`, and `dq_nonneg`
is the unguarded exchange row `DQ ≥ 0` (A206 (12)).
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts

namespace Minimality.H29.EndgameTie
open Minimality.H29.Edge34 Minimality.H29.Transport

/-! ### Helper: positivity of small-ε polynomials -/

private lemma ev_pos2 {A B C : ℝ} (h : 0 < A ∨ (A = 0 ∧ 0 < B) ∨ (A = 0 ∧ B = 0 ∧ 0 < C)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < A + ε * B + ε ^ 2 * C := by
  rcases h with h | ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩
  · have hc : Continuous fun ε : ℝ => A + ε * B + ε ^ 2 * C := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa using h))).filter_mono nhdsWithin_le_nhds
  · have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < B + ε * C := eventually_pos_affine (Or.inl h)
    filter_upwards [self_mem_nhdsWithin, hev] with ε hε hBC
    have e0 : (0 : ℝ) + ε * B + ε ^ 2 * C = ε * (B + ε * C) := by ring
    rw [e0]; exact mul_pos hε hBC
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have e0 : (0 : ℝ) + ε * 0 + ε ^ 2 * C = ε ^ 2 * C := by ring
    rw [e0]; exact mul_pos (sq_pos_of_pos hε) h

private lemma ev_pos3 {A B C D : ℝ}
    (h : 0 < A ∨ (A = 0 ∧ 0 < B) ∨ (A = 0 ∧ B = 0 ∧ 0 < C) ∨ (A = 0 ∧ B = 0 ∧ C = 0 ∧ 0 < D)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < A + ε * B + ε ^ 2 * C + ε ^ 3 * D := by
  rcases h with h | ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, h⟩
  · have hc : Continuous fun ε : ℝ => A + ε * B + ε ^ 2 * C + ε ^ 3 * D := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa using h))).filter_mono nhdsWithin_le_nhds
  · have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < B + ε * C + ε ^ 2 * D := ev_pos2 (Or.inl h)
    filter_upwards [self_mem_nhdsWithin, hev] with ε hε hP
    have e0 : (0 : ℝ) + ε * B + ε ^ 2 * C + ε ^ 3 * D = ε * (B + ε * C + ε ^ 2 * D) := by ring
    rw [e0]; exact mul_pos hε hP
  · have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < C + ε * D := eventually_pos_affine (Or.inl h)
    filter_upwards [self_mem_nhdsWithin, hev] with ε hε hP
    have e0 : (0 : ℝ) + ε * 0 + ε ^ 2 * C + ε ^ 3 * D = ε ^ 2 * (C + ε * D) := by ring
    rw [e0]; exact mul_pos (sq_pos_of_pos hε) hP
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have e0 : (0 : ℝ) + ε * 0 + ε ^ 2 * 0 + ε ^ 3 * D = ε ^ 3 * D := by ring
    rw [e0]; exact mul_pos (pow_pos hε 3) h

/-! ### Helper: orthonormal frame cross product and triple product -/

private lemma cross_basis (e1 e2 : ℝ³) (h11 : ⟪e1, e1⟫ = 1) (h22 : ⟪e2, e2⟫ = 1) (h12 : ⟪e1, e2⟫ = 0) :
    let e3 := cross e1 e2
    ⟪e1, e3⟫ = 0 ∧ ⟪e2, e3⟫ = 0 ∧ ⟪e3, e3⟫ = 1 ∧
    cross e2 e3 = e1 ∧ cross e3 e1 = e2 := by
  have h13 : ⟪e1, cross e1 e2⟫ = 0 := by
    simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have h23 : ⟪e2, cross e1 e2⟫ = 0 := by
    simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have h33 : ⟪cross e1 e2, cross e1 e2⟫ = 1 := by
    have lag : ⟪cross e1 e2, cross e1 e2⟫ = ⟪e1, e1⟫ * ⟪e2, e2⟫ - ⟪e1, e2⟫ ^ 2 := by
      simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      norm_num; ring
    rw [lag, h11, h22, h12]; norm_num
  have h231 : cross e2 (cross e1 e2) = e1 := by
    have baccab : cross e2 (cross e1 e2) = ⟪e2, e2⟫ • e1 - ⟪e2, e1⟫ • e2 := by
      ext i; fin_cases i <;>
        (simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
         norm_num; ring)
    rw [baccab, h22, show ⟪e2, e1⟫ = 0 by rw [real_inner_comm]; exact h12]; simp
  have h312 : cross (cross e1 e2) e1 = e2 := by
    have baccab : cross (cross e1 e2) e1 = ⟪e1, e1⟫ • e2 - ⟪e2, e1⟫ • e1 := by
      ext i; fin_cases i <;>
        (simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
         norm_num; ring)
    rw [baccab, h11, show ⟪e2, e1⟫ = 0 by rw [real_inner_comm]; exact h12]; simp
  exact ⟨h13, h23, h33, h231, h312⟩

private lemma cross_in_frame_s {e1 e2 e3 : ℝ³} {so : ℝ}
    (h12 : cross e1 e2 = so • e3) (h23 : cross e2 e3 = so • e1) (h31 : cross e3 e1 = so • e2)
    (a0 a1 a2 b0 b1 b2 : ℝ) :
    cross (a0 • e1 + a1 • e2 + a2 • e3) (b0 • e1 + b1 • e2 + b2 • e3) =
      so • ((a1 * b2 - a2 * b1) • e1 + (a2 * b0 - a0 * b2) • e2 + (a0 * b1 - a1 * b0) • e3) := by
  have hself : ∀ v : ℝ³, cross v v = 0 := fun v => by
    ext i; fin_cases i <;> simp [cross] <;> ring
  have hanti : ∀ u v : ℝ³, cross u v = -cross v u := fun u v => by
    ext i; fin_cases i <;> simp [cross] <;> ring
  have haddl : ∀ u v w : ℝ³, cross (u + v) w = cross u w + cross v w := fun u v w => by
    ext i; fin_cases i <;> simp [cross] <;> ring
  have haddr : ∀ u v w : ℝ³, cross u (v + w) = cross u v + cross u w := fun u v w => by
    ext i; fin_cases i <;> simp [cross] <;> ring
  have hsmull : ∀ (c : ℝ) (u v : ℝ³), cross (c • u) v = c • cross u v := fun c u v => by
    ext i; fin_cases i <;> simp [cross] <;> ring
  have hsmulr : ∀ (c : ℝ) (u v : ℝ³), cross u (c • v) = c • cross u v := fun c u v => by
    ext i; fin_cases i <;> simp [cross] <;> ring
  simp only [haddl, haddr, hsmull, hsmulr, hself, h12, h23, h31,
    hanti e2 e1, hanti e3 e2, hanti e1 e3]
  module

private lemma det3_in_frame_s {e1 e2 e3 : ℝ³} {so : ℝ}
    (h11 : ⟪e1, e1⟫ = 1) (h22 : ⟪e2, e2⟫ = 1) (h33 : ⟪e3, e3⟫ = 1)
    (h12 : ⟪e1, e2⟫ = 0) (h13 : ⟪e1, e3⟫ = 0) (h23 : ⟪e2, e3⟫ = 0)
    (hc12 : cross e1 e2 = so • e3) (hc23 : cross e2 e3 = so • e1) (hc31 : cross e3 e1 = so • e2)
    (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℝ) :
    det3 (a0 • e1 + a1 • e2 + a2 • e3) (b0 • e1 + b1 • e2 + b2 • e3) (c0 • e1 + c1 • e2 + c2 • e3) =
      so * ((a1 * b2 - a2 * b1) * c0 + (a2 * b0 - a0 * b2) * c1 + (a0 * b1 - a1 * b0) * c2) := by
  unfold det3
  rw [cross_in_frame_s hc12 hc23 hc31, real_inner_smul_left]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h11, h22, h33, h12, h13, h23,
    show ⟪e2, e1⟫ = 0 by rw [real_inner_comm]; exact h12,
    show ⟪e3, e1⟫ = 0 by rw [real_inner_comm]; exact h13,
    show ⟪e3, e2⟫ = 0 by rw [real_inner_comm]; exact h23]
  ring

private lemma expand_in_frame {e1 e2 e3 : ℝ³} {so : ℝ}
    (hso : so * so = 1)
    (h11 : ⟪e1, e1⟫ = 1) (h22 : ⟪e2, e2⟫ = 1) (h33 : ⟪e3, e3⟫ = 1)
    (h12 : ⟪e1, e2⟫ = 0) (h13 : ⟪e1, e3⟫ = 0) (h23 : ⟪e2, e3⟫ = 0)
    (hc12 : cross e1 e2 = so • e3) (v : ℝ³) :
    v = ⟪v, e1⟫ • e1 + ⟪v, e2⟫ • e2 + ⟪v, e3⟫ • e3 := by
  set u := v - (⟪v, e1⟫ • e1 + ⟪v, e2⟫ • e2 + ⟪v, e3⟫ • e3)
  have hu1 : ⟪u, e1⟫ = 0 := by
    simp only [u, inner_sub_left, inner_add_left, real_inner_smul_left, h11,
      show ⟪e2, e1⟫ = 0 by rw [real_inner_comm]; exact h12,
      show ⟪e3, e1⟫ = 0 by rw [real_inner_comm]; exact h13]; ring
  have hu2 : ⟪u, e2⟫ = 0 := by
    simp only [u, inner_sub_left, inner_add_left, real_inner_smul_left, h22, h12,
      show ⟪e3, e2⟫ = 0 by rw [real_inner_comm]; exact h23]; ring
  have hu3 : ⟪u, e3⟫ = 0 := by
    simp only [u, inner_sub_left, inner_add_left, real_inner_smul_left, h33, h13, h23]; ring
  have hdet : ⟪cross e1 e2, e3⟫ = so := by rw [hc12, real_inner_smul_left, h33, mul_one]
  have hso_ne : so ≠ 0 := by intro h; rw [h] at hso; norm_num at hso
  simp only [PiLp.inner_apply, Fin.sum_univ_three, cross] at hu1 hu2 hu3 hdet
  norm_num at hu1 hu2 hu3 hdet
  have h0 : so * u 0 = 0 := by
    linear_combination (e2 1 * e3 2 - e2 2 * e3 1) * hu1 -
      (e1 1 * e3 2 - e1 2 * e3 1) * hu2 + (e1 1 * e2 2 - e1 2 * e2 1) * hu3 - u 0 * hdet
  have h1 : so * u 1 = 0 := by
    linear_combination -(e2 0 * e3 2 - e2 2 * e3 0) * hu1 +
      (e1 0 * e3 2 - e1 2 * e3 0) * hu2 - (e1 0 * e2 2 - e1 2 * e2 0) * hu3 - u 1 * hdet
  have h2 : so * u 2 = 0 := by
    linear_combination (e2 0 * e3 1 - e2 1 * e3 0) * hu1 -
      (e1 0 * e3 1 - e1 1 * e3 0) * hu2 + (e1 0 * e2 1 - e1 1 * e2 0) * hu3 - u 2 * hdet
  have hu0 : u = 0 := by
    ext i; fin_cases i
    · exact (mul_eq_zero.1 h0).resolve_left hso_ne
    · exact (mul_eq_zero.1 h1).resolve_left hso_ne
    · exact (mul_eq_zero.1 h2).resolve_left hso_ne
  exact sub_eq_zero.1 hu0

set_option maxHeartbeats 500000 in
/-- A206 section 2 in an orthonormal frame `(e1, e2, e3)` (orientation `so ∈ {1, -1}`) scaled by `Rlen > 0` around `o`.
Also handles the referee's gap at `p = 1, v > 1, B * (v - 1) ≥ j`: choosing `B` to avoid equality
puts `J` strictly inside triangle `(I, F, V)` when `B * (v - 1) > j`, and keeps it a strict corner
of `(I, F, J, V, T)` when `B * (v - 1) < j`. -/
private theorem coplanar_quad_isRupert (V : Finset ℝ³) (o e1 e2 e3 : ℝ³) (Rlen so : ℝ)
    (hso : so * so = 1)
    (h11 : ⟪e1, e1⟫ = 1) (h22 : ⟪e2, e2⟫ = 1) (h33 : ⟪e3, e3⟫ = 1)
    (h12 : ⟪e1, e2⟫ = 0) (h13 : ⟪e1, e3⟫ = 0) (h23 : ⟪e2, e3⟫ = 0)
    (hc12 : cross e1 e2 = so • e3) (hc23 : cross e2 e3 = so • e1) (hc31 : cross e3 e1 = so • e2)
    (hRlen : 0 < Rlen)
    {u v w j p q z z' ox oy oz : ℝ}
    (hu : 0 ≤ u) (hv : 1 ≤ v) (hwj : j ≤ w) (hj : 0 < j)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hz : 0 < z) (hz' : 0 < z')
    (hoy0 : 0 < oy) (hoyj : oy ≤ j) (hoyw : oy < w)
    (hO_IT : 0 < u * oy + w * ox) (hO_JV : 0 < j * (1 - ox) + (v - 1) * oy)
    (hoz : oz ≠ 0)
    (hI : o + Rlen • (0 • e1 + 0 • e2 + 0 • e3) ∈ V)
    (hF : o + Rlen • (p • e1 + 0 • e2 + z • e3) ∈ V)
    (hJ : o + Rlen • (1 • e1 + 0 • e2 + 0 • e3) ∈ V)
    (hV : o + Rlen • (v • e1 + j • e2 + 0 • e3) ∈ V)
    (hT : o + Rlen • ((-u) • e1 + w • e2 + 0 • e3) ∈ V)
    (hV_eq : ∀ y ∈ V,
      y = o + Rlen • (0 • e1 + 0 • e2 + 0 • e3) ∨
      y = o + Rlen • (p • e1 + 0 • e2 + z • e3) ∨
      y = o + Rlen • (1 • e1 + 0 • e2 + 0 • e3) ∨
      y = o + Rlen • (v • e1 + j • e2 + 0 • e3) ∨
      y = o + Rlen • ((-u) • e1 + w • e2 + 0 • e3) ∨
      y = o + Rlen • (q • e1 + 0 • e2 + (-z') • e3) ∨
      y = o + Rlen • (ox • e1 + oy • e2 + oz • e3)) :
    IsRupert V := by
  have hw : 0 < w := lt_of_lt_of_le hj hwj
  set pt : ℝ → ℝ → ℝ → ℝ³ := fun r l d => o + Rlen • (r • e1 + l • e2 + d • e3)
  set vec : ℝ → ℝ → ℝ → ℝ³ := fun r l d => r • e1 + l • e2 + d • e3
  have hsub : ∀ r1 l1 d1 r2 l2 d2,
      pt r1 l1 d1 - pt r2 l2 d2 = Rlen • vec (r1 - r2) (l1 - l2) (d1 - d2) := by
    intro r1 l1 d1 r2 l2 d2; simp only [pt, vec]; module
  have hdet_vec : ∀ a0 a1 a2 b0 b1 b2 c0 c1 c2,
      det3 (vec a0 a1 a2) (vec b0 b1 b2) (so • vec c0 c1 c2) =
        (a1 * b2 - a2 * b1) * c0 + (a2 * b0 - a0 * b2) * c1 + (a0 * b1 - a1 * b0) * c2 := by
    intro a0 a1 a2 b0 b1 b2 c0 c1 c2
    unfold det3; rw [real_inner_smul_right]
    have := det3_in_frame_s h11 h22 h33 h12 h13 h23 hc12 hc23 hc31 a0 a1 a2 b0 b1 b2 c0 c1 c2
    unfold det3 at this; rw [this]; linear_combination
      ((a1 * b2 - a2 * b1) * c0 + (a2 * b0 - a0 * b2) * c1 + (a0 * b1 - a1 * b0) * c2) * hso
  have hdet_smul : ∀ (a b c : ℝ³) (s1 s2 : ℝ), det3 (s1 • a) (s2 • b) c = s1 * s2 * det3 a b c := by
    intro a b c s1 s2; unfold det3
    have hsm : cross (s1 • a) (s2 • b) = (s1 * s2) • cross a b := by
      ext i; fin_cases i <;> simp [cross] <;> ring
    rw [hsm, real_inner_smul_left]
  set c0 : ℝ := 1 / 2
  have hc0 : c0 = 1 / 2 := rfl
  -- Parameter selection for A206 §§2b-2c, also ensuring B * (v - 1) ≠ j (for the p = 1 hull split)
  have hparams : ∃ L B D E f : ℝ,
      0 < L ∧ 0 < B ∧ 0 < D ∧ 0 < E ∧
      B ≤ L ∧
      B * z / p < D ∧
      B * D * w < E ∧
      (u = 0 ∨ L = B → E < B * z * c0 / p) ∧
      (L = B → E < B * z / 2) ∧
      (j < w → 0 < (w - j) * (v + L * j - c0) - (L - B) * (v + u) ^ 2) ∧
      (w = j → L - B = 0 ∧ 0 < c0 + u - L * w ∧ 0 < v + L * w - c0) ∧
      (j < w → 0 < L - B ∧ L = (c0 + u) / w ∧ f + D * w = (u + c0) * (E - B * D * w) / w) ∧
      B * (v - 1) ≠ j := by
    rcases hwj.lt_or_eq with hlt | heq
    · -- Case 2b: w > j
      set L := (c0 + u) / w
      have hL : 0 < L := div_pos (by change 0 < (1 / 2 : ℝ) + u; linarith only [hu]) hw
      have hLw : L * w = c0 + u := div_mul_cancel₀ _ hw.ne'
      have hM : 0 < (w - j) * (v + L * j - c0) :=
        mul_pos (sub_pos.2 hlt) (by change 0 < v + L * j - (1 / 2 : ℝ); linarith only [mul_pos hL hj, hv])
      have hvu : 0 < (v + u) ^ 2 := sq_pos_of_pos (by linarith only [hu, hv])
      set δ0 := min (L / 2) ((w - j) * (v + L * j - c0) / (2 * (v + u) ^ 2))
      have hδ0p : 0 < δ0 := lt_min (by linarith only [hL]) (div_pos hM (by positivity))
      -- Halve δ0 if needed to avoid B * (v - 1) = j
      let δ := if (L - δ0) * (v - 1) = j then δ0 / 2 else δ0
      have hδpos : 0 < δ := by
        dsimp only [δ]; split_ifs
        · exact half_pos hδ0p
        · exact hδ0p
      have hδle : δ ≤ δ0 := by
        dsimp only [δ]; split_ifs
        · exact half_le_self hδ0p.le
        · exact le_refl _
      have hδL : δ < L := lt_of_le_of_lt (hδle.trans (min_le_left _ _)) (by linarith only [hL])
      have hδV : δ * (v + u) ^ 2 < (w - j) * (v + L * j - c0) := by
        have h1 : δ ≤ (w - j) * (v + L * j - c0) / (2 * (v + u) ^ 2) := hδle.trans (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at h1; linarith only [h1, hM]
      set B := L - δ
      have hB : 0 < B := sub_pos.2 hδL
      have hBne : B * (v - 1) ≠ j := by
        dsimp only [B, δ]
        split_ifs with heqb
        · intro heq'
          have hsub0 : (δ0 / 2) * (v - 1) = 0 := by linarith only [heq', heqb]
          rcases mul_eq_zero.1 hsub0 with h0 | hv1
          · linarith only [h0, hδ0p]
          · rw [hv1, mul_zero] at heqb; linarith only [heqb, hj]
        · exact heqb
      set D := (B + L) * z / (2 * p)
      have hD : 0 < D := div_pos (mul_pos (by linarith only [hδL, hδpos]) hz) (by positivity)
      set E := B * D * w + B * δ * w * z / (4 * p)
      have hd0 : 0 < E - B * D * w := by
        have : E - B * D * w = B * δ * w * z / (4 * p) := by ring
        rw [this]; positivity
      have hDlb : B * z / p < D := by
        have : D - B * z / p = δ * z / (2 * p) := by simp only [D, B]; field_simp; ring
        linarith only [show 0 < δ * z / (2 * p) by positivity, hM, hp0, hu, hv, hw, hz, this]
      have hEub : u = 0 ∨ L = B → E < B * z * c0 / p := by
        rintro (hu0 | hLB)
        · have h2 : B * (L * w) * z / p - E = B * δ * w * z / (4 * p) := by
            simp only [E, D, B]; field_simp; ring
          have h3 : B * (L * w) * z / p = B * z * c0 / p := by rw [hLw, hu0]; ring
          linarith only [h2, h3, show 0 < B * δ * w * z / (4 * p) by positivity, hd0]
        · linarith only [hLB, show L - B = δ by ring, hδpos]
      set f := (u + c0) * (E - B * D * w) / w - D * w
      have hLBd : L - B = δ := by simp [B]
      refine ⟨L, B, D, E, f, hL, hB, hD, by linarith only [mul_pos (mul_pos hB hD) hw, hd0], by linarith only [hδpos],
        hDlb, by linarith only [hd0], hEub, fun hLB => by linarith only [show L - B = δ by ring, hLB, hδpos],
        fun _ => by rw [hLBd]; linarith only [hδV],
        fun h => absurd h hlt.ne', fun _ => ⟨by rw [hLBd]; exact hδpos, rfl, by ring⟩, hBne⟩
    · -- Case 2c: w = j
      -- Choose L = p / (16 * w), or p / (32 * w) if that gives L * (v - 1) = w
      let L := if (p / (16 * w)) * (v - 1) = w then p / (32 * w) else p / (16 * w)
      have hL : 0 < L := by dsimp only [L]; split_ifs <;> positivity
      have hLle : L ≤ p / (16 * w) := by
        dsimp only [L]; split_ifs
        · have : 0 < p / (32 * w) := by positivity
          have : p / (16 * w) = 2 * (p / (32 * w)) := by ring
          linarith
        · exact le_refl _
      have hLne : L * (v - 1) ≠ w := by
        dsimp only [L]; split_ifs with heqb
        · intro heq'
          have h2 : p / (16 * w) * (v - 1) = 2 * (p / (32 * w) * (v - 1)) := by ring
          have h1 : (p / (32 * w)) * (v - 1) = 0 := by linarith only [h2, heq', heqb, hoy0, hoyw]
          rcases mul_eq_zero.1 h1 with h0 | hv1
          · linarith only [show 0 < p / (32 * w) by positivity, h2, heq', heqb, hoy0, hoyw]
          · rw [hv1, mul_zero] at heqb; linarith only [heqb, hoy0, hoyw]
        · exact heqb
      set D := 2 * L * z / p
      set E := L * z / 4
      have hD : 0 < D := div_pos (mul_pos (by linarith only [hL]) hz) hp0
      have hE : 0 < E := by positivity
      have hLw_le : L * w ≤ p / 16 := by
        have := mul_le_mul_of_nonneg_right hLle hw.le
        have e : p / (16 * w) * w = p / 16 := by field_simp
        linarith only [e, this]
      have hBDw_le : L * D * w ≤ L * z / 8 := by
        have e : L * D * w = (2 * L * z / p) * (L * w) := by simp only [D]; ring
        rw [e]
        have := mul_le_mul_of_nonneg_left hLw_le (show 0 ≤ 2 * L * z / p by positivity)
        have e2 : (2 * L * z / p) * (p / 16) = L * z / 8 := by field_simp; ring
        linarith only [e2, this]
      refine ⟨L, L, D, E, 0, hL, hL, hD, hE, le_refl _, ?_, ?_, ?_, ?_, ?_, ?_,
        fun h => absurd h (by linarith only [h, heq] : ¬ j < w), heq ▸ hLne⟩
      · have : D - L * z / p = L * z / p := by simp only [D]; ring
        linarith only [show 0 < L * z / p by positivity, hD, this]
      · have hE_eq : E = L * z / 4 := rfl
        have hpz : 0 < L * z := mul_pos hL hz
        linarith only [hBDw_le, hE_eq, hpz, hE]
      · intro _
        have hdiff : L * z * c0 / p - E = L * z * (2 - p) / (4 * p) := by simp only [E, hc0]; field_simp; ring
        have h2p : 0 < 2 - p := by linarith only [hp1]
        have hpos : 0 < L * z * (2 - p) / (4 * p) := div_pos (mul_pos (mul_pos hL hz) h2p) (by positivity)
        have : E < L * z * c0 / p := by linarith only [hdiff, hpos]
        exact this
      · intro _; show L * z / 4 < L * z / 2; linarith only [mul_pos hL hz]
      · intro h; linarith only [h, heq]
      · intro _; refine ⟨by ring, ?_, ?_⟩
        · change 0 < (1 / 2 : ℝ) + u - L * w; linarith only [hp1, hLw_le, hu]
        · change 0 < v + L * w - (1 / 2 : ℝ); linarith only [mul_pos hL hw, hv]
  obtain ⟨L, B, D, E, f, hL, hB, hD, hE, hBL, hDlb, hBDw, hEub, hEhalf, hV_ineq, hEqCase, hLtCase, hBne⟩ := hparams
  set δ := L - B
  have hδnn : 0 ≤ δ := sub_nonneg.2 hBL
  have hd0 : 0 < E - B * D * w := sub_pos.2 hBDw
  -- Velocity & shifted translation
  let vel : ℝ → ℝ → ℝ → ℝ → ℝ³ := fun ε r l d =>
    vec (-d + ε * (c0 - L * l) + ε ^ 2 * f)
        (ε * (L * r + δ * u + D * d) - ε ^ 2 * E)
        (r - ε * D * l)
  let mkTau : ℝ → ℝ³ := fun ε =>
    Rlen • vec (ε * c0 + ε ^ 2 * f) (ε * δ * u - ε ^ 2 * E) 0 -
      cross (so • vec (-(ε * D)) (-1) (ε * L)) o
  have hvel_eq : ∀ ε r l d,
      cross (so • vec (-(ε * D)) (-1) (ε * L)) (Rlen • vec r l d) +
        Rlen • vec (ε * c0 + ε ^ 2 * f) (ε * δ * u - ε ^ 2 * E) 0 =
      Rlen • vel ε r l d := by
    intro ε r l d
    have hsm : cross (so • vec (-(ε * D)) (-1) (ε * L)) (Rlen • vec r l d) =
        (so * Rlen) • cross (vec (-(ε * D)) (-1) (ε * L)) (vec r l d) := by
      ext i; fin_cases i <;> simp [cross] <;> ring
    rw [hsm]; simp only [vec]
    rw [cross_in_frame_s hc12 hc23 hc31, smul_smul, show so * Rlen * so = Rlen by linear_combination Rlen * hso,
      ← smul_add]
    congr 1; module
  have hcross_pt : ∀ ε r l d,
      cross (so • vec (-(ε * D)) (-1) (ε * L)) (pt r l d) + mkTau ε = Rlen • vel ε r l d := by
    intro ε r l d
    have hadd : cross (so • vec (-(ε * D)) (-1) (ε * L)) (o + Rlen • vec r l d) =
        cross (so • vec (-(ε * D)) (-1) (ε * L)) o +
          cross (so • vec (-(ε * D)) (-1) (ε * L)) (Rlen • vec r l d) := by
      ext i; fin_cases i <;> simp [cross] <;> ring
    change cross (so • vec (-(ε * D)) (-1) (ε * L)) (o + Rlen • vec r l d) + mkTau ε = Rlen • vel ε r l d
    rw [hadd]; dsimp only [mkTau]; rw [← hvel_eq ε r l d]; abel
  have hdet_n : ∀ ε a0 a1 a2 b0 b1 b2,
      det3 (vec a0 a1 a2) (vec b0 b1 b2) (so • vec ε (ε * B) 1) =
        (a0 - ε * a2) * (b1 - ε * B * b2) - (a1 - ε * B * a2) * (b0 - ε * b2) := by
    intro ε a0 a1 a2 b0 b1 b2; rw [hdet_vec]; ring
  have hcorner : ∀ ε x0 x1 x2 y00 y01 y02 y10 y11 y12,
      pt y00 y01 y02 ∈ V → pt y10 y11 y12 ∈ V →
      0 < det3 (vec (y10 - x0) (y11 - x1) (y12 - x2)) (vec (y00 - x0) (y01 - x1) (y02 - x2)) (so • vec ε (ε * B) 1) →
      0 < det3 (vec (y10 - x0) (y11 - x1) (y12 - x2)) (vel ε x0 x1 x2) (so • vec ε (ε * B) 1) →
      0 < det3 (vec (x0 - y00) (x1 - y01) (x2 - y02)) (vel ε x0 x1 x2) (so • vec ε (ε * B) 1) →
      TiltCert V (so • vec ε (ε * B) 1) (so • vec (-(ε * D)) (-1) (ε * L)) (mkTau ε) (pt x0 x1 x2) := by
    intro ε x0 x1 x2 y00 y01 y02 y10 y11 y12 hy0 hy1 h0 h1 h2
    left
    refine ⟨pt y00 y01 y02, hy0, pt y10 y11 y12, hy1, ?_, ?_, ?_⟩
    · rw [hsub, hsub, hdet_smul]; exact mul_pos (mul_pos hRlen hRlen) h0
    · rw [hsub, hcross_pt, hdet_smul]; exact mul_pos (mul_pos hRlen hRlen) h1
    · rw [hsub, hcross_pt, hdet_smul]; exact mul_pos (mul_pos hRlen hRlen) h2
  have htri_pt : ∀ ε x0 x1 x2 a0 a1 a2 b0 b1 b2 c0' c1' c2',
      pt a0 a1 a2 ∈ V → pt b0 b1 b2 ∈ V → pt c0' c1' c2' ∈ V →
      0 < det3 (vec (b0 - a0) (b1 - a1) (b2 - a2)) (vec (c0' - a0) (c1' - a1) (c2' - a2)) (so • vec ε (ε * B) 1) →
      0 < det3 (vec (b0 - a0) (b1 - a1) (b2 - a2)) (vec (x0 - a0) (x1 - a1) (x2 - a2)) (so • vec ε (ε * B) 1) →
      0 < det3 (vec (c0' - b0) (c1' - b1) (c2' - b2)) (vec (x0 - b0) (x1 - b1) (x2 - b2)) (so • vec ε (ε * B) 1) →
      0 < det3 (vec (a0 - c0') (a1 - c1') (a2 - c2')) (vec (x0 - c0') (x1 - c1') (x2 - c2')) (so • vec ε (ε * B) 1) →
      TiltCert V (so • vec ε (ε * B) 1) (so • vec (-(ε * D)) (-1) (ε * L)) (mkTau ε) (pt x0 x1 x2) := by
    intro ε x0 x1 x2 a0 a1 a2 b0 b1 b2 c0' c1' c2' ha hb hc h0 h1 h2 h3
    right
    refine ⟨pt a0 a1 a2, ha, pt b0 b1 b2, hb, pt c0' c1' c2', hc, ?_, ?_, ?_, ?_⟩
    · rw [hsub, hsub, hdet_smul]; exact mul_pos (mul_pos hRlen hRlen) h0
    · rw [hsub, hsub, hdet_smul]; exact mul_pos (mul_pos hRlen hRlen) h1
    · rw [hsub, hsub, hdet_smul]; exact mul_pos (mul_pos hRlen hRlen) h2
    · rw [hsub, hsub, hdet_smul]; exact mul_pos (mul_pos hRlen hRlen) h3
  have hDlb' : B * z < p * D := by rw [div_lt_iff₀ hp0] at hDlb; linarith only [hDlb]
  have hEub' : u = 0 ∨ L = B → p * E < B * z * c0 := fun h => by
    have := hEub h; rw [lt_div_iff₀ hp0] at this; linarith only [this]
  -- 1. Corner I = (0,0,0) between T and F
  have ev_I : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      TiltCert V (so • vec ε (ε * B) 1) (so • vec (-(ε * D)) (-1) (ε * L)) (mkTau ε) (pt 0 0 0) := by
    have ev0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < det3 (vec (p - 0) (0 - 0) (z - 0)) (vec ((-u) - 0) (w - 0) (0 - 0)) (so • vec ε (ε * B) 1) := by
      have h := eventually_pos_affine (A := p * w) (B := -(z * w) - B * z * u) (Or.inl (mul_pos hp0 hw))
      filter_upwards [h] with ε hε; rw [hdet_n]; convert hε using 1; ring
    have ev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < det3 (vec (p - 0) (0 - 0) (z - 0)) (vel ε 0 0 0) (so • vec ε (ε * B) 1) := by
      have h := ev_pos3 (A := 0) (B := p * δ * u) (C := B * z * c0 - p * E - z * δ * u) (D := z * E + B * z * f)
        (by by_cases hu0 : 0 < u
            · by_cases hδ0 : 0 < δ
              · exact Or.inr (Or.inl ⟨rfl, mul_pos (mul_pos hp0 hδ0) hu0⟩)
              · have hδeq : δ = 0 := le_antisymm (not_lt.1 hδ0) hδnn
                have hLB : L = B := sub_eq_zero.1 hδeq
                exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp [hδeq], by
                  simp only [hδeq, mul_zero, zero_mul, sub_zero]; linarith only [hEub' (Or.inr hLB)]⟩))
            · have hueq : u = 0 := le_antisymm (not_lt.1 hu0) hu
              exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp [hueq], by
                simp only [hueq, mul_zero, sub_zero]; linarith only [hEub' (Or.inl hueq)]⟩)))
      filter_upwards [h] with ε hε; rw [hdet_n]; convert hε using 1; ring
    have ev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < det3 (vec (0 - (-u)) (0 - w) (0 - 0)) (vel ε 0 0 0) (so • vec ε (ε * B) 1) := by
      have hc0p : 0 < c0 := by norm_num [hc0]
      have hB1 : 0 < u * δ * u + w * c0 :=
        add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hu hδnn) hu) (mul_pos hw hc0p)
      have h := ev_pos2 (A := 0) (B := u * δ * u + w * c0) (C := w * f - u * E)
        (Or.inr (Or.inl ⟨rfl, hB1⟩))
      filter_upwards [h] with ε hε; rw [hdet_n]; convert hε using 1; ring
    filter_upwards [ev0, ev1, ev2] with ε h0 h1 h2
    exact hcorner ε 0 0 0 (-u) w 0 p 0 z (by simpa [pt] using hT) (by simpa [pt] using hF) h0 h1 h2
  -- 2. Corner T = (-u,w,0) between V and I
  have ev_T : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      TiltCert V (so • vec ε (ε * B) 1) (so • vec (-(ε * D)) (-1) (ε * L)) (mkTau ε) (pt (-u) w 0) := by
    have ev0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < det3 (vec (0 - (-u)) (0 - w) (0 - 0)) (vec (v - (-u)) (j - w) (0 - 0)) (so • vec ε (ε * B) 1) := by
      filter_upwards with ε; rw [hdet_n]
      have e : (0 - -u - ε * (0 - 0)) * (j - w - ε * B * (0 - 0)) -
          (0 - w - ε * B * (0 - 0)) * (v - -u - ε * (0 - 0)) = u * j + w * v := by ring
      rw [e]; exact add_pos_of_nonneg_of_pos (mul_nonneg hu hj.le) (mul_pos hw (by linarith only [hv]))
    have ev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < det3 (vec (0 - (-u)) (0 - w) (0 - 0)) (vel ε (-u) w 0) (so • vec ε (ε * B) 1) := by
      have h := ev_pos2 (A := 0) (B := w * (c0 + u - L * w)) (C := w * (f + D * w) - u * (E - B * D * w))
        (by rcases hwj.lt_or_eq with hlt | heq
            · obtain ⟨_, hLw_eq, hf_eq⟩ := hLtCase hlt
              have hLw : L * w = c0 + u := by rw [hLw_eq]; exact div_mul_cancel₀ _ hw.ne'
              have hC : w * (f + D * w) - u * (E - B * D * w) = c0 * (E - B * D * w) := by
                rw [hf_eq]; field_simp; ring
              exact Or.inr (Or.inr ⟨rfl, by rw [hLw]; ring, by
                rw [hC]; exact mul_pos (by norm_num [c0]) hd0⟩)
            · obtain ⟨_, hT1, _⟩ := hEqCase heq.symm
              exact Or.inr (Or.inl ⟨rfl, mul_pos hw hT1⟩))
      filter_upwards [h] with ε hε; rw [hdet_n]; convert hε using 1; ring
    have ev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < det3 (vec ((-u) - v) (w - j) (0 - 0)) (vel ε (-u) w 0) (so • vec ε (ε * B) 1) := by
      have h := ev_pos2 (A := 0) (B := -(w - j) * (c0 + u - L * w))
        (C := (u + v) * (E - B * D * w) - (w - j) * (f + D * w))
        (by rcases hwj.lt_or_eq with hlt | heq
            · obtain ⟨_, hLw_eq, hf_eq⟩ := hLtCase hlt
              have hLw : L * w = c0 + u := by rw [hLw_eq]; exact div_mul_cancel₀ _ hw.ne'
              have hC : (u + v) * (E - B * D * w) - (w - j) * (f + D * w) =
                  (E - B * D * w) * (w * (v - c0) + j * (u + c0)) / w := by
                rw [hf_eq]; field_simp; ring
              exact Or.inr (Or.inr ⟨rfl, by rw [hLw]; ring, by
                rw [hC]; exact div_pos (mul_pos hd0 (by
                  have hvc : 0 < v - c0 := by change 0 < v - (1 / 2); linarith only [hv]
                  have huc : 0 < u + c0 := by change 0 < u + (1 / 2); linarith only [hu]
                  exact add_pos (mul_pos hw hvc) (mul_pos hj huc))) hw⟩)
            · have hw_eq : w = j := heq.symm
              exact Or.inr (Or.inr ⟨rfl, by rw [hw_eq]; ring, by
                rw [hw_eq]; simp only [sub_self, zero_mul, sub_zero]
                rw [← hw_eq]; exact mul_pos (by linarith only [hu, hv]) hd0⟩))
      filter_upwards [h] with ε hε; rw [hdet_n]; convert hε using 1; ring
    filter_upwards [ev0, ev1, ev2] with ε h0 h1 h2
    exact hcorner ε (-u) w 0 v j 0 0 0 0 (by simpa [pt] using hV) (by simpa [pt] using hI) h0 h1 h2
  -- 3. Corner/Hull split for F, J, V (handling p = 1, B * (v - 1) > j)
  have ev_FJV : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      TiltCert V (so • vec ε (ε * B) 1) (so • vec (-(ε * D)) (-1) (ε * L)) (mkTau ε) (pt p 0 z) ∧
      TiltCert V (so • vec ε (ε * B) 1) (so • vec (-(ε * D)) (-1) (ε * L)) (mkTau ε) (pt 1 0 0) ∧
      TiltCert V (so • vec ε (ε * B) 1) (so • vec (-(ε * D)) (-1) (ε * L)) (mkTau ε) (pt v j 0) := by
    have hV_JV : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < det3 (vec (v - 1) (j - 0) (0 - 0)) (vel ε v j 0) (so • vec ε (ε * B) 1) := by
      have hB1 : 0 < (v - 1) * (δ * (v + u)) + j * (v + L * j - c0) := by
        have h1 : 0 ≤ (v - 1) * (δ * (v + u)) := mul_nonneg (sub_nonneg.2 hv) (by positivity)
        have h2 : 0 < j * (v + L * j - c0) := mul_pos hj (by change 0 < v + L * j - (1 / 2 : ℝ); linarith only [mul_pos hL hj, hv])
        linarith only [h1, h2]
      have h := ev_pos2 (A := 0) (B := (v - 1) * (δ * (v + u)) + j * (v + L * j - c0))
        (C := (v - 1) * (B * D * j - E) - j * (f + D * j)) (Or.inr (Or.inl ⟨rfl, hB1⟩))
      filter_upwards [h] with ε hε; rw [hdet_n]; convert hε using 1; ring
    have hV_VT : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < det3 (vec ((-u) - v) (w - j) (0 - 0)) (vel ε v j 0) (so • vec ε (ε * B) 1) := by
      have h := ev_pos2 (A := 0) (B := (w - j) * (v + L * j - c0) - δ * (v + u) ^ 2)
        (C := (u + v) * (E - B * D * j) - (w - j) * (f + D * j))
        (by rcases hwj.lt_or_eq with hlt | heq
            · exact Or.inr (Or.inl ⟨rfl, hV_ineq hlt⟩)
            · have hw_eq : w = j := heq.symm
              obtain ⟨hδ0, _, _⟩ := hEqCase hw_eq
              exact Or.inr (Or.inr ⟨rfl, by rw [hw_eq, hδ0]; ring, by
                rw [hw_eq]; simp only [sub_self, zero_mul, sub_zero]
                rw [← hw_eq]; exact mul_pos (by linarith) hd0⟩))
      filter_upwards [h] with ε hε; rw [hdet_n]; convert hε using 1; ring
    have hF_IF : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < det3 (vec (p - 0) (0 - 0) (z - 0)) (vel ε p 0 z) (so • vec ε (ε * B) 1) := by
      have hB1 : 0 < p * (δ * (p + u) + D * z) - B * z ^ 2 := by
        have h1 : 0 < z * (p * D - B * z) := mul_pos hz (sub_pos.2 hDlb')
        have h2 : 0 ≤ p * (δ * (p + u)) := mul_nonneg hp0.le (mul_nonneg hδnn (by linarith only [hp0, hu]))
        linarith only [h1, h2]
      have hexact := ev_pos3 (A := 0) (B := p * (δ * (p + u) + D * z) - B * z ^ 2)
        (C := -p * E + B * z * (c0 - p) - z * (δ * (p + u) + D * z))
        (D := z * E + B * z * f) (Or.inr (Or.inl ⟨rfl, hB1⟩))
      filter_upwards [hexact] with ε hε; dsimp only [vel]; rw [hdet_n]; convert hε using 1; dsimp only [δ]; ring
    by_cases href : p = 1 ∧ B * (v - 1) > j
    · -- Referee gap case: J is strictly inside triangle (I, F, V); F is corner (I, V), V is corner (F, T)
      obtain ⟨hp_eq, hBv⟩ := href
      have hv1 : 1 < v := by
        by_contra hle; push Not at hle
        have : v - 1 = 0 := le_antisymm (by linarith only [hle]) (sub_nonneg.2 hv)
        rw [this, mul_zero] at hBv; linarith only [hBv, hj]
      have ev_F : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          TiltCert V (so • vec ε (ε * B) 1) (so • vec (-(ε * D)) (-1) (ε * L)) (mkTau ε) (pt p 0 z) := by
        have e0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            0 < det3 (vec (v - p) (j - 0) (0 - z)) (vec (0 - p) (0 - 0) (0 - z)) (so • vec ε (ε * B) 1) := by
          have h := eventually_pos_affine (A := j) (B := B * z * v - z * j) (Or.inl hj)
          filter_upwards [h] with ε hε; rw [hdet_n, hp_eq]; convert hε using 1; ring
        have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            0 < det3 (vec (v - p) (j - 0) (0 - z)) (vel ε p 0 z) (so • vec ε (ε * B) 1) := by
          have h := ev_pos3 (A := j * z)
            (B := (v - 1) * (δ * (1 + u) + D * z) - j * (c0 - 1) + B * z ^ 2)
            (C := -(v - 1) * E + z * (δ * (1 + u) + D * z) - j * f - B * z * (c0 - 1))
            (D := -z * E - B * z * f) (Or.inl (mul_pos hj hz))
          filter_upwards [h] with ε hε; dsimp only [vel]; rw [hdet_n, hp_eq]; convert hε using 1; dsimp only [δ]; ring
        filter_upwards [e0, e1, hF_IF] with ε h0 h1 h2
        exact hcorner ε p 0 z 0 0 0 v j 0 (by simpa [pt] using hI) (by simpa [pt] using hV) h0 h1 h2
      have ev_J : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          TiltCert V (so • vec ε (ε * B) 1) (so • vec (-(ε * D)) (-1) (ε * L)) (mkTau ε) (pt 1 0 0) := by
        have t0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            0 < det3 (vec (p - 0) (0 - 0) (z - 0)) (vec (v - 0) (j - 0) (0 - 0)) (so • vec ε (ε * B) 1) := by
          have h := eventually_pos_affine (A := j) (B := B * z * v - z * j) (Or.inl hj)
          filter_upwards [h] with ε hε; rw [hdet_n, hp_eq]; convert hε using 1; ring
        have t1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            0 < det3 (vec (p - 0) (0 - 0) (z - 0)) (vec (1 - 0) (0 - 0) (0 - 0)) (so • vec ε (ε * B) 1) := by
          have h := eventually_pos_affine (A := 0) (B := B * z) (Or.inr ⟨rfl, mul_pos hB hz⟩)
          filter_upwards [h] with ε hε; rw [hdet_n, hp_eq]; convert hε using 1; ring
        have t2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            0 < det3 (vec (v - p) (j - 0) (0 - z)) (vec (1 - p) (0 - 0) (0 - z)) (so • vec ε (ε * B) 1) := by
          have h := eventually_pos_affine (A := 0) (B := z * (B * (v - 1) - j))
            (Or.inr ⟨rfl, mul_pos hz (sub_pos.2 hBv)⟩)
          filter_upwards [h] with ε hε; rw [hdet_n, hp_eq]; convert hε using 1; ring
        have t3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            0 < det3 (vec (0 - v) (0 - j) (0 - 0)) (vec (1 - v) (0 - j) (0 - 0)) (so • vec ε (ε * B) 1) := by
          filter_upwards with ε; rw [hdet_n]
          have : (0 - v - ε * (0 - 0)) * (0 - j - ε * B * (0 - 0)) -
              (0 - j - ε * B * (0 - 0)) * (1 - v - ε * (0 - 0)) = j := by ring
          rw [this]; exact hj
        filter_upwards [t0, t1, t2, t3] with ε h0 h1 h2 h3
        exact htri_pt ε 1 0 0 0 0 0 p 0 z v j 0 (by simpa [pt] using hI) (by simpa [pt] using hF) (by simpa [pt] using hV) h0 h1 h2 h3
      have ev_V : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          TiltCert V (so • vec ε (ε * B) 1) (so • vec (-(ε * D)) (-1) (ε * L)) (mkTau ε) (pt v j 0) := by
        have e0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            0 < det3 (vec ((-u) - v) (w - j) (0 - 0)) (vec (p - v) (0 - j) (z - 0)) (so • vec ε (ε * B) 1) := by
          have h := eventually_pos_affine (A := (u + 1) * j + (v - 1) * w)
            (B := (u + v) * B * z + (w - j) * z)
            (Or.inl (add_pos_of_pos_of_nonneg (mul_pos (by linarith only [hu]) hj) (mul_nonneg (sub_nonneg.2 hv) hw.le)))
          filter_upwards [h] with ε hε; rw [hdet_n, hp_eq]; convert hε using 1; ring
        have e2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            0 < det3 (vec (v - p) (j - 0) (0 - z)) (vel ε v j 0) (so • vec ε (ε * B) 1) := by
          have hB1 : 0 < (v - 1) * (δ * (v + u)) + j * (v + L * j - c0) := by
            have h1 : 0 ≤ (v - 1) * (δ * (v + u)) := mul_nonneg (sub_nonneg.2 hv) (by positivity)
            have h2 : 0 < j * (v + L * j - c0) := mul_pos hj (by change 0 < v + L * j - (1 / 2 : ℝ); linarith only [mul_pos hL hj, hv1])
            linarith only [h1, h2]
          have h := ev_pos3 (A := 0) (B := (v - 1) * (δ * (v + u)) + j * (v + L * j - c0))
            (C := (v - 1) * (B * D * j - E) + z * (δ * (v + u)) - j * (f + D * j) + B * z * (v - c0 + L * j))
            (D := z * (B * D * j - E) - B * z * (f + D * j))
            (Or.inr (Or.inl ⟨rfl, hB1⟩))
          filter_upwards [h] with ε hε; dsimp only [vel]; rw [hdet_n, hp_eq]; convert hε using 1; dsimp only [δ]; ring
        filter_upwards [e0, hV_VT, e2] with ε h0 h1 h2
        exact hcorner ε v j 0 p 0 z (-u) w 0 (by simpa [pt] using hF) (by simpa [pt] using hT) h0 h1 h2
      filter_upwards [ev_F, ev_J, ev_V] with ε hF' hJ' hV'
      exact ⟨hF', hJ', hV'⟩
    · -- Standard case: outer polygon is I, F, J, V, T (p < 1, or p = 1 with B * (v - 1) < j)
      have hcond : p < 1 ∨ (p = 1 ∧ B * (v - 1) < j) := by
        rcases hp1.lt_or_eq with hlt | heq
        · exact Or.inl hlt
        · refine Or.inr ⟨heq, lt_of_le_of_ne ?_ hBne⟩
          by_contra hgt; push Not at hgt; exact href ⟨heq, hgt⟩
      have ev_F : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          TiltCert V (so • vec ε (ε * B) 1) (so • vec (-(ε * D)) (-1) (ε * L)) (mkTau ε) (pt p 0 z) := by
        have e0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            0 < det3 (vec (1 - p) (0 - 0) (0 - z)) (vec (0 - p) (0 - 0) (0 - z)) (so • vec ε (ε * B) 1) := by
          have h := eventually_pos_affine (A := 0) (B := B * z) (Or.inr ⟨rfl, mul_pos hB hz⟩)
          filter_upwards [h] with ε hε; rw [hdet_n]; convert hε using 1; ring
        have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            0 < det3 (vec (1 - p) (0 - 0) (0 - z)) (vel ε p 0 z) (so • vec ε (ε * B) 1) := by
          have hB1 : 0 < (1 - p) * (δ * (p + u) + D * z) + B * z ^ 2 := by
            have h1 : 0 ≤ (1 - p) * (δ * (p + u) + D * z) := mul_nonneg (sub_nonneg.2 hp1) (by positivity)
            linarith only [mul_pos hB (sq_pos_of_pos hz), h1]
          have h := ev_pos3 (A := 0) (B := (1 - p) * (δ * (p + u) + D * z) + B * z ^ 2)
            (C := -(1 - p) * E + z * (δ * (p + u) + D * z) - B * z * (c0 - p))
            (D := -z * E - B * z * f) (Or.inr (Or.inl ⟨rfl, hB1⟩))
          filter_upwards [h] with ε hε; dsimp only [vel]; rw [hdet_n]; convert hε using 1; dsimp only [δ]; ring
        filter_upwards [e0, e1, hF_IF] with ε h0 h1 h2
        exact hcorner ε p 0 z 0 0 0 1 0 0 (by simpa [pt] using hI) (by simpa [pt] using hJ) h0 h1 h2
      have ev_J : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          TiltCert V (so • vec ε (ε * B) 1) (so • vec (-(ε * D)) (-1) (ε * L)) (mkTau ε) (pt 1 0 0) := by
        have e0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            0 < det3 (vec (v - 1) (j - 0) (0 - 0)) (vec (p - 1) (0 - 0) (z - 0)) (so • vec ε (ε * B) 1) := by
          have h := eventually_pos_affine (A := j * (1 - p)) (B := z * (j - B * (v - 1)))
            (by rcases hcond with hlt | ⟨hp_eq, hBv⟩
                · exact Or.inl (mul_pos hj (sub_pos.2 hlt))
                · exact Or.inr ⟨by rw [hp_eq]; ring, mul_pos hz (sub_pos.2 hBv)⟩)
          filter_upwards [h] with ε hε; rw [hdet_n]; convert hε using 1; ring
        have e2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            0 < det3 (vec (1 - p) (0 - 0) (0 - z)) (vel ε 1 0 0) (so • vec ε (ε * B) 1) := by
          have h := ev_pos3 (A := 0) (B := (1 - p) * (δ * (1 + u)))
            (C := z * (δ * (1 + u)) - (1 - p) * E + B * z * (1 - c0))
            (D := -z * E - B * z * f)
            (by rcases hcond with hlt | ⟨heq, _⟩
                · by_cases hδ0 : 0 < δ
                  · exact Or.inr (Or.inl ⟨rfl, mul_pos (sub_pos.2 hlt) (by positivity)⟩)
                  · have hδeq : δ = 0 := le_antisymm (not_lt.1 hδ0) hδnn
                    have hLB : L = B := sub_eq_zero.1 hδeq
                    have hC : B * z * (1 - c0) - (1 - p) * E > 0 := by
                      have hE2 : E < B * z / 2 := hEhalf hLB
                      have hc0' : 1 - c0 = 1 / 2 := by norm_num [hc0]
                      rw [hc0']
                      nlinarith only [mul_pos hB hz, sub_pos.2 hlt, hE, hE2, hp0]
                    exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp [hδeq], by simpa [hδeq] using hC⟩))
                · exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp [heq], by
                    simp only [heq, sub_self, zero_mul, sub_zero]
                    have : 0 ≤ z * (δ * (1 + u)) := by positivity
                    have hc0' : 0 < 1 - c0 := by norm_num [hc0]
                    linarith only [mul_pos (mul_pos hB hz) hc0', this]⟩)))
          filter_upwards [h] with ε hε; dsimp only [vel]; rw [hdet_n]; convert hε using 1; ring
        have hJ_JV : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            0 < det3 (vec (v - 1) (j - 0) (0 - 0)) (vel ε 1 0 0) (so • vec ε (ε * B) 1) := by
          have hc0' : 0 < 1 - c0 := by norm_num [hc0]
          have hB1 : 0 < (v - 1) * (δ * (1 + u)) + j * (1 - c0) :=
            add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hv) (by positivity)) (mul_pos hj hc0')
          have h := ev_pos2 (A := 0) (B := (v - 1) * (δ * (1 + u)) + j * (1 - c0))
            (C := -(v - 1) * E - j * f) (Or.inr (Or.inl ⟨rfl, hB1⟩))
          filter_upwards [h] with ε hε; dsimp only [vel]; rw [hdet_n]; convert hε using 1; ring
        filter_upwards [e0, hJ_JV, e2] with ε h0 h1 h2
        exact hcorner ε 1 0 0 p 0 z v j 0 (by simpa [pt] using hF) (by simpa [pt] using hV) h0 h1 h2
      have ev_V : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          TiltCert V (so • vec ε (ε * B) 1) (so • vec (-(ε * D)) (-1) (ε * L)) (mkTau ε) (pt v j 0) := by
        have e0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            0 < det3 (vec ((-u) - v) (w - j) (0 - 0)) (vec (1 - v) (0 - j) (0 - 0)) (so • vec ε (ε * B) 1) := by
          filter_upwards with ε; rw [hdet_n]
          have e : (-u - v - ε * (0 - 0)) * (0 - j - ε * B * (0 - 0)) -
              (w - j - ε * B * (0 - 0)) * (1 - v - ε * (0 - 0)) = (u + 1) * j + (v - 1) * w := by ring
          rw [e]
          exact add_pos_of_pos_of_nonneg (mul_pos (by linarith only [hu]) hj)
            (mul_nonneg (sub_nonneg.mpr hv) (hj.le.trans hwj))
        filter_upwards [e0, hV_VT, hV_JV] with ε h0 h1 h2
        exact hcorner ε v j 0 1 0 0 (-u) w 0 (by simpa [pt] using hJ) (by simpa [pt] using hT) h0 h1 h2
      filter_upwards [ev_F, ev_J, ev_V] with ε hF' hJ' hV'
      exact ⟨hF', hJ', hV'⟩
  -- 4. Interior point G = (q, 0, -z') in triangle (I, J, T)
  have ev_G : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      TiltCert V (so • vec ε (ε * B) 1) (so • vec (-(ε * D)) (-1) (ε * L)) (mkTau ε) (pt q 0 (-z')) := by
    have t0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < det3 (vec (1 - 0) (0 - 0) (0 - 0)) (vec ((-u) - 0) (w - 0) (0 - 0)) (so • vec ε (ε * B) 1) := by
      filter_upwards with ε; rw [hdet_n]; simp [hw]
    have t1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < det3 (vec (1 - 0) (0 - 0) (0 - 0)) (vec (q - 0) (0 - 0) (-z' - 0)) (so • vec ε (ε * B) 1) := by
      have h := eventually_pos_affine (A := 0) (B := B * z') (Or.inr ⟨rfl, mul_pos hB hz'⟩)
      filter_upwards [h] with ε hε; rw [hdet_n]; convert hε using 1; ring
    have t2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < det3 (vec ((-u) - 1) (w - 0) (0 - 0)) (vec (q - 1) (0 - 0) (-z' - 0)) (so • vec ε (ε * B) 1) := by
      have h := eventually_pos_affine (A := w * (1 - q)) (B := -z' * (w + B * (u + 1)))
        (Or.inl (mul_pos hw (sub_pos.2 hq1)))
      filter_upwards [h] with ε hε; rw [hdet_n]; convert hε using 1; ring
    have t3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < det3 (vec (0 - (-u)) (0 - w) (0 - 0)) (vec (q - (-u)) (0 - w) (-z' - 0)) (so • vec ε (ε * B) 1) := by
      have h := eventually_pos_affine (A := w * q) (B := z' * (w + u * B))
        (by rcases hq0.lt_or_eq with hqp | hqz
            · exact Or.inl (mul_pos hw hqp)
            · exact Or.inr ⟨by simp [← hqz], mul_pos hz' (by positivity)⟩)
      filter_upwards [h] with ε hε; rw [hdet_n]; convert hε using 1; ring
    filter_upwards [t0, t1, t2, t3] with ε h0 h1 h2 h3
    exact htri_pt ε q 0 (-z') 0 0 0 1 0 0 (-u) w 0 (by simpa [pt] using hI) (by simpa [pt] using hJ) (by simpa [pt] using hT) h0 h1 h2 h3
  -- 5. Interior point O = (ox, oy, oz) in triangle (I, J, T) or (J, V, T)
  have ev_O : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      TiltCert V (so • vec ε (ε * B) 1) (so • vec (-(ε * D)) (-1) (ε * L)) (mkTau ε) (pt ox oy oz) := by
    set sJT := w * (1 - ox) - (u + 1) * oy
    by_cases hIJT : 0 < sJT ∨ (sJT = 0 ∧ 0 < oz)
    · -- Triangle (I, J, T)
      have t0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 < det3 (vec (1 - 0) (0 - 0) (0 - 0)) (vec ((-u) - 0) (w - 0) (0 - 0)) (so • vec ε (ε * B) 1) := by
        filter_upwards with ε; rw [hdet_n]; simp [hw]
      have t1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 < det3 (vec (1 - 0) (0 - 0) (0 - 0)) (vec (ox - 0) (oy - 0) (oz - 0)) (so • vec ε (ε * B) 1) := by
        have h := eventually_pos_affine (A := oy) (B := -B * oz) (Or.inl hoy0)
        filter_upwards [h] with ε hε; rw [hdet_n]; convert hε using 1; ring
      have t2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 < det3 (vec ((-u) - 1) (w - 0) (0 - 0)) (vec (ox - 1) (oy - 0) (oz - 0)) (so • vec ε (ε * B) 1) := by
        have h := eventually_pos_affine (A := sJT) (B := oz * (w + (u + 1) * B))
          (by rcases hIJT with h | ⟨h0, hzp⟩
              · exact Or.inl h
              · exact Or.inr ⟨h0, mul_pos hzp (by positivity)⟩)
        filter_upwards [h] with ε hε; rw [hdet_n]; convert hε using 1; ring
      have t3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 < det3 (vec (0 - (-u)) (0 - w) (0 - 0)) (vec (ox - (-u)) (oy - w) (oz - 0)) (so • vec ε (ε * B) 1) := by
        have h := eventually_pos_affine (A := u * oy + w * ox) (B := -oz * (w + u * B)) (Or.inl hO_IT)
        filter_upwards [h] with ε hε; rw [hdet_n]; convert hε using 1; ring
      filter_upwards [t0, t1, t2, t3] with ε h0 h1 h2 h3
      exact htri_pt ε ox oy oz 0 0 0 1 0 0 (-u) w 0 (by simpa [pt] using hI) (by simpa [pt] using hJ) (by simpa [pt] using hT) h0 h1 h2 h3
    · -- Triangle (J, V, T)
      have hJVT : 0 < -sJT ∨ (-sJT = 0 ∧ oz < 0) := by
        rcases lt_trichotomy sJT 0 with h | h | h
        · exact Or.inl (by linarith only [h])
        · exact Or.inr ⟨by linarith only [h], lt_of_le_of_ne (not_lt.1 fun hp => hIJT (Or.inr ⟨h, hp⟩)) hoz⟩
        · exact absurd (Or.inl h) hIJT
      have hox_lt_v : ox < v := by
        rcases hoyj.lt_or_eq with hylt | hyeq
        · have : 0 < j * (v - ox) := by nlinarith only [hO_JV, hoyj, hv]
          exact sub_pos.1 (pos_of_mul_pos_right this hj.le)
        · have : 0 < j * (v - ox) := by rw [hyeq] at hO_JV; linarith only [hO_JV]
          exact sub_pos.1 (pos_of_mul_pos_right this hj.le)
      have hTVO : 0 < (u + v) * (j - oy) + (w - j) * (v - ox) := by
        rcases hoyj.lt_or_eq with hylt | hyeq
        · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith only [hu, hv]) (sub_pos.mpr hylt))
            (mul_nonneg (sub_nonneg.mpr hwj) (sub_pos.mpr hox_lt_v).le)
        · have hwl : j < w := lt_of_le_of_lt (hyeq ▸ le_refl _) hoyw
          rw [hyeq]; simp only [sub_self, mul_zero, zero_add]
          exact mul_pos (sub_pos.2 hwl) (sub_pos.2 hox_lt_v)
      have t0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 < det3 (vec (v - 1) (j - 0) (0 - 0)) (vec ((-u) - 1) (w - 0) (0 - 0)) (so • vec ε (ε * B) 1) := by
        filter_upwards with ε; rw [hdet_n]
        have e : (v - 1 - ε * (0 - 0)) * (w - 0 - ε * B * (0 - 0)) -
            (j - 0 - ε * B * (0 - 0)) * (-u - 1 - ε * (0 - 0)) = (v - 1) * w + (u + 1) * j := by ring
        rw [e]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hv) (hj.le.trans hwj))
          (mul_pos (by linarith only [hu]) hj)
      have t1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 < det3 (vec (v - 1) (j - 0) (0 - 0)) (vec (ox - 1) (oy - 0) (oz - 0)) (so • vec ε (ε * B) 1) := by
        have h := eventually_pos_affine (A := j * (1 - ox) + (v - 1) * oy)
          (B := oz * (j - (v - 1) * B)) (Or.inl hO_JV)
        filter_upwards [h] with ε hε; rw [hdet_n]; convert hε using 1; ring
      have t2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 < det3 (vec ((-u) - v) (w - j) (0 - 0)) (vec (ox - v) (oy - j) (oz - 0)) (so • vec ε (ε * B) 1) := by
        have h := eventually_pos_affine (A := (u + v) * (j - oy) + (w - j) * (v - ox))
          (B := oz * ((u + v) * B + (w - j))) (Or.inl hTVO)
        filter_upwards [h] with ε hε; rw [hdet_n]; convert hε using 1; ring
      have t3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 < det3 (vec (1 - (-u)) (0 - w) (0 - 0)) (vec (ox - (-u)) (oy - w) (oz - 0)) (so • vec ε (ε * B) 1) := by
        have h := eventually_pos_affine (A := -sJT) (B := -oz * (w + (u + 1) * B))
          (by rcases hJVT with h | ⟨h0, hzn⟩
              · exact Or.inl h
              · exact Or.inr ⟨h0, mul_pos (neg_pos.2 hzn) (by positivity)⟩)
        filter_upwards [h] with ε hε; rw [hdet_n]; convert hε using 1; ring
      filter_upwards [t0, t1, t2, t3] with ε h0 h1 h2 h3
      exact htri_pt ε ox oy oz 1 0 0 v j 0 (-u) w 0 (by simpa [pt] using hJ) (by simpa [pt] using hV) (by simpa [pt] using hT) h0 h1 h2 h3
  -- Combine all 7 vertices and invoke `isRupert_of_tiltCert`
  obtain ⟨ε, hI', hT', ⟨hF', hJ', hV'⟩, hG', hO'⟩ :=
    (ev_I.and (ev_T.and (ev_FJV.and (ev_G.and ev_O)))).exists
  have hw_ne : so • vec ε (ε * B) 1 ≠ 0 := by
    intro h0
    have hso_ne : so ≠ 0 := by intro h; rw [h] at hso; norm_num at hso
    have hvec0 : vec ε (ε * B) 1 = 0 := (smul_eq_zero.1 h0).resolve_left hso_ne
    have hdot : ⟪vec ε (ε * B) 1, e3⟫ = 0 := by rw [hvec0, inner_zero_left]
    simp only [vec, inner_add_left, real_inner_smul_left, h13, h23, h33] at hdot
    norm_num at hdot
  refine isRupert_of_tiltCert V (so • vec ε (ε * B) 1) hw_ne (so • vec (-(ε * D)) (-1) (ε * L)) (mkTau ε) ?_
  intro y hy
  rcases hV_eq y hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [by simpa [pt] using hI', by simpa [pt] using hF', by simpa [pt] using hJ',
    by simpa [pt] using hV', by simpa [pt] using hT', by simpa [pt] using hG',
    by simpa [pt] using hO']

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

set_option maxHeartbeats 500000 in
/-- A206 sections 1-2: `Transport.endgame` on the tie `t c = s e` with `0 < F0`. -/
theorem endgame_tie (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hNn : 0 < t * (k * a - h * c) + (s - 1) * (k * b + h * e))
    (ht1 : t < 1) (hg : 0 < 1 + c - k) (hhk : h < k)
    (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)) (h23 : ⟪x 2 - x 3, QQ x h k⟫ < 0)
    (htie : t * c = s * e)
    (hF0 : 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h))) : False := by
  have hn : ¬ LexAny29 (s0x_fac29 N.facets) :=
    fun hX => hN.2 (Minimality.Gen.lexAny_isRupert (s0x_fac29 N.facets) N.inj hX)
  have hh1 : h ≤ 1 := by rw [L.hh]; exact EdgeStrata.h0_le_one_of_noLex N ha2 hb0 hn
  have hsg : 0 < s + t - 1 := by linarith only [H.hst]
  have hK := H.x0F4
  have hJ : 0 < k * b + h * e := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  obtain ⟨lam, hlam⟩ : ∃ l, l = (s * (k * b + h * e) - (1 - t) * (k * a - h * c)) /
      (t * (k * a - h * c) + (s - 1) * (k * b + h * e)) := ⟨_, rfl⟩
  have hl0 : 0 < lam := by rw [hlam]; exact div_pos hL hNn
  have hlN : lam * (t * (k * a - h * c) + (s - 1) * (k * b + h * e)) =
      s * (k * b + h * e) - (1 - t) * (k * a - h * c) := by rw [hlam]; exact div_mul_cancel₀ _ hNn.ne'
  have af : ∀ (y : ℝ³) (l : ℝ), ⟪y, WW x l⟫ = ⟪y, x 5 - x 6⟫ - l * ⟪y, x 4 - x 6⟫ := by
    intro y l; unfold WW; rw [inner_sub_right, real_inner_smul_right]
  have hQW : (s + t - 1) • QQ x h k = (t * (k * a - h * c) + (s - 1) * (k * b + h * e)) • WW x lam := by
    have e1 : k * (s * (b + h) - (1 - t) * a) - h * (s * k - (1 - t) * c - s * e) =
        lam * (t * (k * a - h * c) + (s - 1) * (k * b + h * e)) := by rw [hlN]; ring
    rw [frameQ N L, e1]; unfold WW; module
  have hDl : ⟪x 2 - x 3, WW x lam⟫ < 0 := by
    have f := congrArg (fun y => ⟪x 2 - x 3, y⟫) hQW
    simp only [real_inner_smul_right] at f
    refine neg_of_mul_neg_right (a := t * (k * a - h * c) + (s - 1) * (k * b + h * e)) ?_ hNn.le
    rw [← f]; exact mul_neg_of_pos_of_neg hsg h23
  have hFl : 0 < (s - lam * (s - 1)) * (b * (1 - k) + e * (1 - h)) -
      (1 - t + lam * t) * (a * (1 - k) - c * (1 - h)) := by
    refine pos_of_mul_pos_right (a := t * (k * a - h * c) + (s - 1) * (k * b + h * e)) ?_ hNn.le
    have j := mul_pos hsg (mul_pos (sub_pos.2 hhk) (add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)))
    refine lt_of_lt_of_eq j ?_
    linear_combination ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h))) * hlN
  have hin : ∀ l, l < lam → l * (t * (k * a - h * c) + (s - 1) * (k * b + h * e)) <
      s * (k * b + h * e) - (1 - t) * (k * a - h * c) := by
    intro l hl; rw [← hlN]; exact mul_lt_mul_of_pos_right hl hNn
  -- Moving pentagons to get the equal-depth view WW x l0
  obtain ⟨c21, c23⟩ := rowsC N hN ha2 hb0 L H ht1 hg hL hF0
  have hF : ∀ l, 0 < l → l < lam →
      0 < (s - l * (s - 1)) * (b * (1 - k) + e * (1 - h)) -
        (1 - t + l * t) * (a * (1 - k) - c * (1 - h)) := by
    intro l h0 h1
    refine pos_of_mul_pos_right (a := lam) ?_ hl0.le
    linarith only [mul_pos (sub_pos.2 h1) hF0, mul_pos h0 hFl]
  have mv := fun l h0 h1 => moving N hn hOB L H hNn ht1 hg hhk h0 (hin l h1) (hF l h0 h1)
  rw [af] at hDl
  have hD1 : 0 < ⟪x 2 - x 3, x 4 - x 6⟫ := pos_of_mul_pos_right (a := lam) (by linarith only [c23, hDl]) hl0.le
  obtain ⟨l0, hl0_eq⟩ : ∃ l, l = ⟪x 2 - x 3, x 5 - x 6⟫ / ⟪x 2 - x 3, x 4 - x 6⟫ := ⟨_, rfl⟩
  have hlD : l0 * ⟪x 2 - x 3, x 4 - x 6⟫ = ⟪x 2 - x 3, x 5 - x 6⟫ := by
    rw [hl0_eq]; exact div_mul_cancel₀ _ hD1.ne'
  have hlnn : 0 ≤ l0 := by rw [hl0_eq]; exact div_nonneg c23 hD1.le
  have hll : l0 < lam := lt_of_mul_lt_mul_right (by linarith only [hDl, hlD]) hD1.le
  have right : ∀ y : ℝ³, (∀ l', l0 < l' → l' < lam → 0 ≤ ⟪y, WW x l'⟫) → 0 ≤ ⟪y, WW x l0⟫ := by
    intro y hy; by_contra hc; push Not at hc
    obtain ⟨τ, h0, h1, e1, -⟩ := aff_near (B := -((lam - l0) * ⟪y, x 4 - x 6⟫)) (D := 0) hc (by norm_num : (-1 : ℝ) < 0)
    have p := mul_pos h0 (sub_pos.2 hll)
    have p' := mul_pos (sub_pos.2 h1) (sub_pos.2 hll)
    have := hy (l0 + τ * (lam - l0)) (by linarith only [p]) (by linarith only [p'])
    rw [af] at this e1; linarith only [e1, this]
  have left : 0 < l0 → ∀ y : ℝ³, (∀ l', 0 < l' → l' < l0 → 0 ≤ ⟪y, WW x l'⟫) → 0 ≤ ⟪y, WW x l0⟫ := by
    intro hlp y hy; by_contra hc; push Not at hc
    obtain ⟨τ, h0, h1, e1, -⟩ := aff_near (B := l0 * ⟪y, x 4 - x 6⟫) (D := 0) hc (by norm_num : (-1 : ℝ) < 0)
    have p := mul_pos h0 hlp
    have p' := mul_pos (sub_pos.2 h1) hlp
    have := hy (l0 - τ * l0) (by linarith only [p']) (by linarith only [p])
    rw [af] at this e1; linarith only [e1, this]
  have neg1 : ∀ l', l0 < l' → ⟪x 2 - x 3, WW x l'⟫ < 0 := fun l' h => by
    rw [af]; linarith only [mul_pos (sub_pos.2 h) hD1, hlD]
  have pos1 : ∀ l', l' < l0 → 0 < ⟪x 2 - x 3, WW x l'⟫ := fun l' h => by
    rw [af]; linarith only [mul_pos (sub_pos.2 h) hD1, hlD]
  have hD0 : ⟪x 2 - x 3, WW x l0⟫ = 0 := by rw [af]; linarith only [hlD]
  have u1 := right (x 3 - x 6) fun l' h h' => ((mv l' (lt_of_le_of_lt hlnn h) h').2 (neg1 l' h)).1
  have v1 := right (x 1 - x 2) fun l' h h' => by
    have := ((mv l' (lt_of_le_of_lt hlnn h) h').2 (neg1 l' h)).2
    rw [← neg_sub (x 2) (x 1), inner_neg_left]; linarith only [this]
  have u2 : 0 ≤ ⟪x 6 - x 3, WW x l0⟫ := by
    rcases hlnn.lt_or_eq with hp | hp
    · refine left hp _ fun l' h h' => ?_
      have := ((mv l' h (h'.trans hll)).1 (pos1 l' h')).1
      rw [← neg_sub (x 3) (x 6), inner_neg_left]; linarith only [this]
    · rw [af, ← hp, ← neg_sub (x 3) (x 6), inner_neg_left]; linarith only [hOB.2.1]
  have v2 : 0 ≤ ⟪x 2 - x 1, WW x l0⟫ := by
    rcases hlnn.lt_or_eq with hp | hp
    · exact left hp _ fun l' h h' => ((mv l' h (h'.trans hll)).1 (pos1 l' h')).2
    · rw [af, ← hp]; linarith only [c21]
  have hcc : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hγ : 0 < ⟪x 5 - x 6, WW x l0⟫ := by
    rw [af, real_inner_comm (x 4 - x 6) (x 5 - x 6)]; linarith only [mul_nonneg hlnn (neg_nonneg.2 hOB.2.2), hcc]
  -- Translate to x1 = 0
  set X := x 4 - x 1
  set Y := x 5 - x 1
  set Z := x 3 - x 1
  set O := x 0 - x 1
  set A := x 2 - x 1
  set R := x 6 - x 1
  set W0 := WW x l0
  have rR : R = s • X + t • Y := by
    simp only [R, X, Y]; rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have rA : A = k • Z - c • X - e • Y := by
    simp only [A, Z, X, Y]; rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have rO : O = (-a) • X + b • Y + h • Z := by
    simp only [O, Z, X, Y]; rw [L.ha, L.hb, L.hh, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have rQ : QQ x h k = k • O - h • A := by
    unfold QQ; simp only [O, A]
  have hRne : R ≠ 0 := sub_ne_zero.2 (N.inj.ne (by decide))
  have hR2_pos : 0 < ⟪R, R⟫ := real_inner_self_pos.2 hRne
  have hRlen : 0 < Real.sqrt ⟪R, R⟫ := Real.sqrt_pos.2 hR2_pos
  set Rlen := Real.sqrt ⟪R, R⟫
  have hRlen2 : Rlen ^ 2 = ⟪R, R⟫ := Real.sq_sqrt hR2_pos.le
  -- Equal-depth consequences at W0
  have hAW0 : ⟪A, W0⟫ = 0 := by
    have h1 : ⟪x 2 - x 1, W0⟫ = 0 := by
      rw [← neg_sub (x 2) (x 1), inner_neg_left] at v1; linarith only [v1, v2]
    exact h1
  have hZW0 : ⟪Z, W0⟫ = 0 := by
    have h2 : ⟪x 3 - x 6, W0⟫ = 0 := by
      rw [← neg_sub (x 3) (x 6), inner_neg_left] at u2; linarith only [u1, u2]
    have : ⟪x 2 - x 3, W0⟫ = 0 := hD0
    simp only [Z, A, W0] at hAW0 ⊢
    simp only [inner_sub_left] at hAW0 h2 this ⊢; linarith only [hAW0, this]
  have hRW0 : ⟪R, W0⟫ = 0 := by
    have h2 : ⟪x 3 - x 6, W0⟫ = 0 := by
      rw [← neg_sub (x 3) (x 6), inner_neg_left] at u2; linarith only [u1, u2]
    simp only [R, Z, W0] at hZW0 ⊢
    simp only [inner_sub_left] at hZW0 h2 ⊢; linarith only [h2, hZW0]
  -- Coordinate decomposition A = k Z - m R with m = c / s = e / t
  set m := c / s
  have hms : m * s = c := div_mul_cancel₀ c H.hs.ne'
  have hmt : m * t = e := by
    have : m * t * s = e * s := by
      calc m * t * s = (m * s) * t := by ring
      _ = c * t := by rw [hms]
      _ = s * e := by linarith only [htie]
      _ = e * s := by ring
    exact mul_right_cancel₀ H.hs.ne' this
  have hA_eq : A = k • Z - m • R := by
    rw [rA, rR]; rw [show m • (s • X + t • Y) = (m * s) • X + (m * t) • Y by module, hms, hmt]; module
  -- W = Z - vv R is perpendicular to X, Y, R
  set vv := ⟪Z, R⟫ / ⟪R, R⟫
  have hvvR : vv * ⟪R, R⟫ = ⟪Z, R⟫ := div_mul_cancel₀ _ hR2_pos.ne'
  set W := Z - vv • R
  have hWR : ⟪W, R⟫ = 0 := by simp only [W]; rw [inner_sub_left, real_inner_smul_left, hvvR]; ring
  have hWX : ⟪W, X⟫ = 0 := by
    have hWW0 : ⟪W, W0⟫ = 0 := by
      simp only [W]; rw [inner_sub_left, real_inner_smul_left, hZW0, hRW0]; ring
    have hWX_eq : (s + l0 * t) * ⟪W, X⟫ = 0 := by
      have e1 : s * ⟪W, X⟫ + t * ⟪W, Y⟫ = 0 := by
        rw [rR, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hWR; exact hWR
      have e2 : (l0 * (s - 1) - s) * ⟪W, X⟫ + (1 - t + l0 * t) * ⟪W, Y⟫ = 0 := by
        have hW0_exp : W0 = (l0 * (s - 1) - s) • X + (1 - t + l0 * t) • Y := by
          simp only [W0, WW, Y, X]; rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
        rw [hW0_exp, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hWW0
        exact hWW0
      linear_combination (1 - t + l0 * t) * e1 - t * e2
    exact (mul_eq_zero.1 hWX_eq).resolve_left (add_pos_of_pos_of_nonneg H.hs (mul_nonneg hlnn H.ht.le)).ne'
  have hWY : ⟪W, Y⟫ = 0 := by
    have hsum : s * ⟪W, X⟫ + t * ⟪W, Y⟫ = 0 := by
      rw [rR, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hWR; exact hWR
    rw [hWX, mul_zero, zero_add] at hsum
    exact (mul_eq_zero.1 hsum).resolve_left H.ht.ne'
  have hWne : W ≠ 0 := by
    intro h0
    have hZ_eq : Z = vv • R := sub_eq_zero.1 h0
    have hdet0 : det3 X Y Z = 0 := by
      rw [hZ_eq, rR]
      simp only [det3, inner_add_right, real_inner_smul_right]
      have h1 : ⟪cross X Y, X⟫ = 0 := by simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
      have h2 : ⟪cross X Y, Y⟫ = 0 := by simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
      rw [h1, h2]; ring
    have hX_E : X = N.E₁ := by simp only [X, N.x1, N.x4, nfP]; module
    have hY_E : Y = N.E₂ := by simp only [Y, N.x1, N.x5, nfP]; module
    have hZ_E : Z = -N.E₃ := by simp only [Z, N.x1, N.x3, nfP]; module
    rw [hX_E, hY_E, hZ_E] at hdet0
    have : det3 N.E₁ N.E₂ (-N.E₃) = -det3 N.E₁ N.E₂ N.E₃ := by unfold det3; rw [inner_neg_right]
    rw [this, neg_eq_zero] at hdet0
    exact N.hD hdet0
  have hW2_pos : 0 < ⟪W, W⟫ := real_inner_self_pos.2 hWne
  have hWlen : 0 < Real.sqrt ⟪W, W⟫ := Real.sqrt_pos.2 hW2_pos
  set Wlen := Real.sqrt ⟪W, W⟫
  have hWlen2 : Wlen ^ 2 = ⟪W, W⟫ := Real.sq_sqrt hW2_pos.le
  -- Weak inequalities u ≥ 0, v ≥ 1 (A206 (5))
  set uu := m - k * vv
  have hDR : x 2 - x 3 = (-(vv + uu)) • R + (k - 1) • W := by
    have : x 2 - x 3 = A - Z := by simp only [A, Z]; module
    rw [this, hA_eq, show Z = vv • R + W by simp only [W]; module]; simp only [uu]; module
  have hvu_pos : 0 < vv + uu := by
    have hSR : (s + t - 1) • R = (-s) • (x 4 - x 6) - t • (x 5 - x 6) := by
      simp only [R]; rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
    have hDR_neg : ⟪x 2 - x 3, R⟫ < 0 := by
      have hpos_prod : (s + t - 1) * ⟪x 2 - x 3, R⟫ =
          (-s) * ⟪x 2 - x 3, x 4 - x 6⟫ - t * ⟪x 2 - x 3, x 5 - x 6⟫ := by
        rw [← real_inner_smul_right, hSR, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
      have hneg_rhs : (-s) * ⟪x 2 - x 3, x 4 - x 6⟫ - t * ⟪x 2 - x 3, x 5 - x 6⟫ < 0 := by
        have h1 : 0 < s * ⟪x 2 - x 3, x 4 - x 6⟫ := mul_pos H.hs hD1
        have h2 : 0 ≤ t * ⟪x 2 - x 3, x 5 - x 6⟫ := mul_nonneg H.ht.le c23
        linarith only [h1, h2]
      exact neg_of_mul_neg_right (hpos_prod.symm ▸ hneg_rhs) hsg.le
    rw [hDR, inner_add_left, real_inner_smul_left, real_inner_smul_left, hWR, mul_zero, add_zero] at hDR_neg
    have : 0 < (vv + uu) * ⟪R, R⟫ := by linarith only [hDR_neg]
    exact pos_of_mul_pos_left this hR2_pos.le
  have hRB_neg : ⟪R, x 4 - x 6⟫ < 0 := by
    have hDB : 0 < ⟪x 2 - x 3, x 4 - x 6⟫ := hD1
    have hWB : ⟪W, x 4 - x 6⟫ = 0 := by
      rw [show x 4 - x 6 = X - R by simp only [X, R]; module, inner_sub_right, hWX, hWR]; ring
    rw [hDR, inner_add_left, real_inner_smul_left, real_inner_smul_left, hWB, mul_zero, add_zero] at hDB
    have : (vv + uu) * ⟪R, x 4 - x 6⟫ < 0 := by linarith only [hDB]
    exact neg_of_mul_neg_right this hvu_pos.le
  have hRC_le : ⟪R, x 5 - x 6⟫ ≤ 0 := by
    have hDC := c23
    have hWC : ⟪W, x 5 - x 6⟫ = 0 := by
      rw [show x 5 - x 6 = Y - R by simp only [Y, R]; module, inner_sub_right, hWY, hWR]; ring
    rw [hDR, inner_add_left, real_inner_smul_left, real_inner_smul_left, hWC, mul_zero, add_zero] at hDC
    have : (vv + uu) * ⟪R, x 5 - x 6⟫ ≤ 0 := by linarith only [hDC]
    exact nonpos_of_mul_nonpos_right this hvu_pos
  -- From moving to the right of l0: vv ≥ 1 and uu ≥ 0
  have hWW_l : ⟪R, WW x ((l0 + lam) / 2)⟫ > 0 := by
    rw [af]; have h0 : ⟪R, x 5 - x 6⟫ - l0 * ⟪R, x 4 - x 6⟫ = 0 := by rw [← af]; exact hRW0
    linarith only [mul_pos (show 0 < (lam - l0) / 2 by linarith) (neg_pos.2 hRB_neg), h0, hll]
  have hW_l : ⟪W, WW x ((l0 + lam) / 2)⟫ = 0 := by
    rw [af]
    have hWB : ⟪W, x 4 - x 6⟫ = 0 := by
      rw [show x 4 - x 6 = X - R by simp only [X, R]; module, inner_sub_right, hWX, hWR]; ring
    have hWC : ⟪W, x 5 - x 6⟫ = 0 := by
      rw [show x 5 - x 6 = Y - R by simp only [Y, R]; module, inner_sub_right, hWY, hWR]; ring
    rw [hWB, hWC]; ring
  have hvv1 : 1 ≤ vv := by
    have h1 := ((mv ((l0 + lam) / 2) (by linarith only [hl0, hlnn]) (by linarith only [hll])).2 (neg1 ((l0 + lam) / 2) (by linarith only [hll]))).1
    have h36 : x 3 - x 6 = (vv - 1) • R + W := by
      rw [show x 3 - x 6 = Z - R by simp only [Z, R]; module, show Z = vv • R + W by simp only [W]; module]; module
    rw [h36, inner_add_left, real_inner_smul_left, hW_l, add_zero] at h1
    linarith only [nonneg_of_mul_nonneg_left h1 hWW_l]
  have huu0 : 0 ≤ uu := by
    have h2 := ((mv ((l0 + lam) / 2) (by linarith only [hl0, hlnn]) (by linarith only [hll])).2 (neg1 ((l0 + lam) / 2) (by linarith only [hll]))).2
    have hA_RW : A = (-uu) • R + k • W := by
      rw [hA_eq, show Z = vv • R + W by simp only [W]; module]; simp only [uu]; module
    change ⟪A, WW x ((l0 + lam) / 2)⟫ ≤ 0 at h2
    rw [hA_RW, inner_add_left, real_inner_smul_left, real_inner_smul_left, hW_l, mul_zero, add_zero] at h2
    linarith only [nonpos_of_mul_nonpos_left h2 hWW_l]
  -- Orthonormal basis (e1, e2, e3)
  set e1 := Rlen⁻¹ • R
  set e2 := Wlen⁻¹ • W
  have he11 : ⟪e1, e1⟫ = 1 := by
    simp only [e1, real_inner_smul_left, real_inner_smul_right]
    rw [show Rlen⁻¹ * (Rlen⁻¹ * ⟪R, R⟫) = (Rlen ^ 2)⁻¹ * ⟪R, R⟫ by ring, hRlen2, inv_mul_cancel₀ hR2_pos.ne']
  have he22 : ⟪e2, e2⟫ = 1 := by
    simp only [e2, real_inner_smul_left, real_inner_smul_right]
    rw [show Wlen⁻¹ * (Wlen⁻¹ * ⟪W, W⟫) = (Wlen ^ 2)⁻¹ * ⟪W, W⟫ by ring, hWlen2, inv_mul_cancel₀ hW2_pos.ne']
  have he12 : ⟪e1, e2⟫ = 0 := by
    simp only [e1, e2, real_inner_smul_left, real_inner_smul_right]
    rw [show ⟪R, W⟫ = ⟪W, R⟫ from real_inner_comm _ _, hWR]; ring
  obtain ⟨he13, he23, he33, hc23, hc31⟩ := cross_basis e1 e2 he11 he22 he12
  set e3 := cross e1 e2
  have hc12 : cross e1 e2 = e3 := rfl
  -- Base coordinates rx, ry, jj
  set rx := ⟪X, R⟫ / ⟪R, R⟫
  set ry := ⟪Y, R⟫ / ⟪R, R⟫
  set jj := Wlen / Rlen
  have hjj : 0 < jj := div_pos hWlen hRlen
  have hrxR : rx * ⟪R, R⟫ = ⟪X, R⟫ := div_mul_cancel₀ _ hR2_pos.ne'
  have hryR : ry * ⟪R, R⟫ = ⟪Y, R⟫ := div_mul_cancel₀ _ hR2_pos.ne'
  have hsxty : s * rx + t * ry = 1 := by
    have h1 : ⟪R, R⟫ = s * ⟪X, R⟫ + t * ⟪Y, R⟫ := by
      rw [show ⟪R, R⟫ = ⟪s • X + t • Y, R⟫ by rw [rR]]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h2 : (s * rx + t * ry) * ⟪R, R⟫ = 1 * ⟪R, R⟫ := by
      linear_combination s * hrxR + t * hryR - h1
    exact mul_right_cancel₀ hR2_pos.ne' h2
  have hRQ_pos : 0 < ⟪R, QQ x h k⟫ := by
    have hWQ : ⟪W, QQ x h k⟫ = 0 := by
      have hWZ : ⟪W, Z⟫ = ⟪W, W⟫ := by
        have hZ_eq : Z = W + vv • R := by simp only [W]; module
        conv_lhs => rw [hZ_eq]
        rw [inner_add_right, real_inner_smul_right, hWR]; ring
      rw [rQ, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        rO, rA, inner_add_right, inner_add_right, inner_sub_right, inner_sub_right]
      simp only [real_inner_smul_right, hWX, hWY, hWZ]; ring
    rw [hDR, inner_add_left, real_inner_smul_left, real_inner_smul_left, hWQ, mul_zero, add_zero] at h23
    have : 0 < (vv + uu) * ⟪R, QQ x h k⟫ := by linarith only [h23]
    exact pos_of_mul_pos_right this hvu_pos.le
  have hrx_lt1 : rx < 1 := by
    have : ⟪R, X - R⟫ = ⟪X, R⟫ - ⟪R, R⟫ := by rw [inner_sub_right, real_inner_comm R X]
    have : rx - 1 = ⟪R, x 4 - x 6⟫ / ⟪R, R⟫ := by
      rw [show x 4 - x 6 = X - R by simp only [X, R]; module, this]; field_simp; linarith only [hrxR]
    linarith only [div_neg_of_neg_of_pos hRB_neg hR2_pos, this]
  have hry_le1 : ry ≤ 1 := by
    have : ⟪R, Y - R⟫ = ⟪Y, R⟫ - ⟪R, R⟫ := by rw [inner_sub_right, real_inner_comm R Y]
    have : ry - 1 = ⟪R, x 5 - x 6⟫ / ⟪R, R⟫ := by
      rw [show x 5 - x 6 = Y - R by simp only [Y, R]; module, this]; field_simp; linarith only [hryR]
    linarith only [div_nonpos_of_nonpos_of_nonneg hRC_le hR2_pos.le, this]
  have hry_pos : 0 < ry := by
    have hQR_exp : ⟪R, QQ x h k⟫ = (-(k * a - h * c)) * ⟪X, R⟫ + (k * b + h * e) * ⟪Y, R⟫ := by
      rw [rQ, rO, rA]
      simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_comm R X, real_inner_comm R Y]
      ring
    have hlin : 0 < (-(k * a - h * c)) * rx + (k * b + h * e) * ry := by
      have hprod : ((-(k * a - h * c)) * rx + (k * b + h * e) * ry) * ⟪R, R⟫ = ⟪R, QQ x h k⟫ := by
        rw [hQR_exp]; linear_combination (-(k * a - h * c)) * hrxR + (k * b + h * e) * hryR
      exact pos_of_mul_pos_left (hprod.symm ▸ hRQ_pos) hR2_pos.le
    have hstep : 0 < (s * (k * b + h * e) + t * (k * a - h * c)) * ry - (k * a - h * c) := by
      have : (s * (k * b + h * e) + t * (k * a - h * c)) * ry - (k * a - h * c) =
          s * ((-(k * a - h * c)) * rx + (k * b + h * e) * ry) + (k * a - h * c) * (s * rx + t * ry - 1) := by ring
      rw [this, hsxty]; simp only [sub_self, mul_zero, add_zero]
      exact mul_pos H.hs hlin
    have hden : 0 < s * (k * b + h * e) + t * (k * a - h * c) :=
      add_pos (mul_pos H.hs hJ) (mul_pos H.ht hK)
    have hmul : 0 < (s * (k * b + h * e) + t * (k * a - h * c)) * ry := by linarith only [hK, hstep]
    exact pos_of_mul_pos_right hmul hden.le
  have hrx_pos : 0 < rx := by
    have hsrx : s * rx = (1 - t) + t * (1 - ry) := by linarith only [hsxty]
    have hpos : 0 < s * rx := by
      rw [hsrx]; exact add_pos_of_pos_of_nonneg (sub_pos.2 ht1) (mul_nonneg H.ht.le (sub_nonneg.2 hry_le1))
    exact pos_of_mul_pos_right hpos H.hs.le
  -- Completeness in ℝ³: Y has nonzero e3-component
  have hYe3_ne : ⟪Y, e3⟫ ≠ 0 := by
    intro h0
    have hY_span : Y = ry • R := by
      have hproj := expand_in_frame (so := 1) (by norm_num) he11 he22 he33 he12 he13 he23
        (by simpa using hc12) (Y - ry • R)
      have c1 : ⟪Y - ry • R, e1⟫ = 0 := by
        simp only [e1]; rw [real_inner_smul_right, inner_sub_left, real_inner_smul_left, hryR]; ring
      have c2 : ⟪Y - ry • R, e2⟫ = 0 := by
        simp only [e2]; rw [real_inner_smul_right, inner_sub_left, real_inner_smul_left,
          show ⟪Y, W⟫ = ⟪W, Y⟫ from real_inner_comm _ _, hWY,
          show ⟪R, W⟫ = ⟪W, R⟫ from real_inner_comm _ _, hWR]; ring
      have c3 : ⟪Y - ry • R, e3⟫ = 0 := by
        rw [inner_sub_left, real_inner_smul_left, h0, show ⟪R, e3⟫ = 0 by
          have : R = Rlen • e1 := by simp [e1, smul_smul, mul_inv_cancel₀ hRlen.ne']
          rw [this, real_inner_smul_left, he13]; ring]
        ring
      rw [c1, c2, c3] at hproj; simp at hproj; exact sub_eq_zero.1 hproj
    have hdet0 : det3 Y R Z = 0 := by
      rw [hY_span]
      simp only [det3]
      have : cross (ry • R) R = 0 := by ext i; fin_cases i <;> simp [cross] <;> ring
      rw [this, inner_zero_left]
    have hX_E : X = N.E₁ := by simp only [X, N.x1, N.x4, nfP]; module
    have hY_E : Y = N.E₂ := by simp only [Y, N.x1, N.x5, nfP]; module
    have hZ_E : Z = -N.E₃ := by simp only [Z, N.x1, N.x3, nfP]; module
    have hdet_eq : det3 Y R Z = s * det3 N.E₁ N.E₂ N.E₃ := by
      rw [rR, hX_E, hY_E, hZ_E]; unfold det3
      have : cross N.E₂ (s • N.E₁ + t • N.E₂) = (-s) • cross N.E₁ N.E₂ := by
        ext i; fin_cases i <;> simp [cross] <;> ring
      rw [this, real_inner_smul_left, inner_neg_right]; ring
    rw [hdet_eq] at hdet0
    exact N.hD ((mul_eq_zero.1 hdet0).resolve_left H.hs.ne')
  -- Orient e3' = so • e3 so that ⟪Y, e3'⟫ > 0
  let so : ℝ := if 0 < ⟪Y, e3⟫ then 1 else -1
  have hso : so * so = 1 := by dsimp only [so]; split_ifs <;> norm_num
  set e3' := so • e3
  have he13' : ⟪e1, e3'⟫ = 0 := by simp [e3', real_inner_smul_right, he13]
  have he23' : ⟪e2, e3'⟫ = 0 := by simp [e3', real_inner_smul_right, he23]
  have he33' : ⟪e3', e3'⟫ = 1 := by
    simp only [e3', real_inner_smul_left, real_inner_smul_right, he33, mul_one]; exact hso
  have hc12' : cross e1 e2 = so • e3' := by
    rw [hc12, show e3' = so • e3 from rfl, smul_smul, hso, one_smul]
  have hc23' : cross e2 e3' = so • e1 := by
    simp only [e3', show cross e2 (so • e3) = so • cross e2 e3 by ext i; fin_cases i <;> simp [cross] <;> ring, hc23]
  have hc31' : cross e3' e1 = so • e2 := by
    simp only [e3', show cross (so • e3) e1 = so • cross e3 e1 by ext i; fin_cases i <;> simp [cross] <;> ring, hc31]
  have hYe3'_pos : 0 < ⟪Y, e3'⟫ := by
    dsimp only [e3', so]
    split_ifs with hp
    · simpa using hp
    · rw [real_inner_smul_right]
      linarith only [lt_of_le_of_ne (not_lt.1 hp) hYe3_ne]
  -- Normalized depth zy = ⟪Y, e3'⟫ / Rlen > 0
  set zy := ⟪Y, e3'⟫ / Rlen
  have hzy : 0 < zy := div_pos hYe3'_pos hRlen
  have hR_e1 : R = Rlen • e1 := by simp [e1, smul_smul, mul_inv_cancel₀ hRlen.ne']
  have hW_e2 : W = Wlen • e2 := by simp [e2, smul_smul, mul_inv_cancel₀ hWlen.ne']
  have hWlen_jj : Wlen = Rlen * jj := by simp only [jj]; field_simp
  -- Expansions of all 7 vertices in (e1, e2, e3')
  have hX_exp : X = Rlen • (rx • e1 + 0 • e2 + (-(t * zy / s)) • e3') := by
    have hproj := expand_in_frame hso he11 he22 he33' he12 he13' he23' hc12' X
    have c1 : ⟪X, e1⟫ = Rlen * rx := by
      simp only [e1, real_inner_smul_right]
      have : Rlen⁻¹ * ⟪X, R⟫ = Rlen * rx := by
        rw [← hrxR, ← hRlen2]; field_simp
      exact this
    have c2 : ⟪X, e2⟫ = 0 := by
      simp only [e2, real_inner_smul_right, show ⟪X, W⟫ = ⟪W, X⟫ from real_inner_comm _ _, hWX, mul_zero]
    have c3 : ⟪X, e3'⟫ = -(Rlen * (t * zy / s)) := by
      have h0 : s * ⟪X, e3'⟫ + t * ⟪Y, e3'⟫ = 0 := by
        have := congrArg (fun u => ⟪u, e3'⟫) rR
        simp only [inner_add_left, real_inner_smul_left] at this
        have hR3 : ⟪R, e3'⟫ = 0 := by rw [hR_e1, real_inner_smul_left, he13', mul_zero]
        linarith only [hR3, this]
      have hY3 : ⟪Y, e3'⟫ = Rlen * zy := by simp only [zy]; field_simp
      rw [hY3] at h0
      have : s * ⟪X, e3'⟫ = -(s * (Rlen * (t * zy / s))) := by
        have hs' : s ≠ 0 := H.hs.ne'
        field_simp; linarith only [h0]
      exact mul_left_cancel₀ H.hs.ne' (by linarith only [this])
    rw [hproj, c1, c2, c3]; module
  have hY_exp : Y = Rlen • (ry • e1 + 0 • e2 + zy • e3') := by
    have hproj := expand_in_frame hso he11 he22 he33' he12 he13' he23' hc12' Y
    have c1 : ⟪Y, e1⟫ = Rlen * ry := by
      simp only [e1, real_inner_smul_right]
      rw [← hryR, ← hRlen2]; field_simp
    have c2 : ⟪Y, e2⟫ = 0 := by
      simp only [e2, real_inner_smul_right, show ⟪Y, W⟫ = ⟪W, Y⟫ from real_inner_comm _ _, hWY, mul_zero]
    have c3 : ⟪Y, e3'⟫ = Rlen * zy := by simp only [zy]; field_simp
    rw [hproj, c1, c2, c3]; module
  have hZ_exp : Z = Rlen • (vv • e1 + jj • e2 + 0 • e3') := by
    have : Z = vv • R + W := by simp only [W]; module
    rw [this, hR_e1, hW_e2, hWlen_jj]; module
  have hA_exp : A = Rlen • ((-uu) • e1 + (k * jj) • e2 + 0 • e3') := by
    rw [hA_eq, hZ_exp, hR_e1]; simp only [uu]; module
  set ro := -a * rx + b * ry + h * vv
  set zO := (b + a * t / s) * zy
  have hO_exp : O = Rlen • (ro • e1 + (h * jj) • e2 + zO • e3') := by
    rw [rO, hX_exp, hY_exp, hZ_exp]; simp only [ro, zO]; module
  have hzO_pos : 0 < zO := mul_pos (by have := H.ha; have := H.hb; have := H.ht; have := H.hs; positivity) hzy
  -- Strict interiority of O in IJVT (A206 §1a)
  have hO_12 : 0 < k * ro + h * uu := by
    have hQR_exp : ⟪R, QQ x h k⟫ = (k * ro + h * uu) * ⟪R, R⟫ := by
      rw [rQ, hO_exp, hA_exp, hR_e1]
      simp only [inner_sub_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        he11, he12, he13', zero_smul, mul_one, mul_zero, add_zero]
      ring
    exact pos_of_mul_pos_left (hQR_exp.symm ▸ hRQ_pos) hR2_pos.le
  have hO_63 : 0 < 1 + h * (vv - 1) - ro := by
    have h1 : (1 - t) * a + s * (1 - b - h) > 0 := by
      have hd := N.d035
      have ea : N.a0 = -a := by linarith only [L.ha]
      have eb : N.b0 = b := L.hb.symm
      have eh : N.h0 = h := L.hh.symm
      have es : N.s = s := L.hs.symm
      have et : N.t = t := L.ht.symm
      rw [ea, eb, eh, es, et] at hd; linarith only [hd]
    have hs_pos : 0 < s := H.hs
    have h2 : s * (1 + h * (vv - 1) - ro) = ((1 - t) * a + s * (1 - b - h)) + (s * b + a * t) * (1 - ry) := by
      simp only [ro]
      have : s * rx = 1 - t * ry := by linarith only [hsxty]
      linear_combination a * this
    have hpos : 0 < s * (1 + h * (vv - 1) - ro) := by
      rw [h2]
      exact add_pos_of_pos_of_nonneg h1
        (mul_nonneg (add_pos (mul_pos H.hs H.hb) (mul_pos H.ha H.ht)).le (sub_nonneg.2 hry_le1))
    exact pos_of_mul_pos_right hpos hs_pos.le
  -- Apply coplanar_quad_isRupert (split on k ≥ 1 vs k < 1)
  have hx1_m : x 1 ∈ univ.image x := mem_image_of_mem x (mem_univ _)
  have hx4_m : x 4 ∈ univ.image x := mem_image_of_mem x (mem_univ _)
  have hx5_m : x 5 ∈ univ.image x := mem_image_of_mem x (mem_univ _)
  have hx3_m : x 3 ∈ univ.image x := mem_image_of_mem x (mem_univ _)
  have hx2_m : x 2 ∈ univ.image x := mem_image_of_mem x (mem_univ _)
  have hx6_m : x 6 ∈ univ.image x := mem_image_of_mem x (mem_univ _)
  have h_all : ∀ y ∈ univ.image x,
      y = x 1 ∨ y = x 5 ∨ y = x 6 ∨ y = x 3 ∨ y = x 2 ∨ y = x 4 ∨ y = x 0 := by
    intro y hy; obtain ⟨i, _, rfl⟩ := mem_image.1 hy
    fin_cases i <;> simp
  have hpt_eq : ∀ {y : ℝ³} {r l d : ℝ}, y - x 1 = Rlen • (r • e1 + l • e2 + d • e3') →
      y = x 1 + Rlen • (r • e1 + l • e2 + d • e3') := fun h => by rw [← h]; abel
  have hR_eq := hpt_eq (show x 6 - x 1 = Rlen • (1 • e1 + 0 • e2 + 0 • e3') by
    change R = _; rw [hR_e1]; module)
  have h1_eq : x 1 = x 1 + Rlen • (0 • e1 + 0 • e2 + 0 • e3') := by module
  have h5_eq : x 5 = x 1 + Rlen • (ry • e1 + 0 • e2 + zy • e3') := by rw [← hY_exp]; simp only [Y]; abel
  have h4_eq : x 4 = x 1 + Rlen • (rx • e1 + 0 • e2 + (-(t * zy / s)) • e3') := by rw [← hX_exp]; simp only [X]; abel
  have h3_eq : x 3 = x 1 + Rlen • (vv • e1 + jj • e2 + 0 • e3') := by rw [← hZ_exp]; simp only [Z]; abel
  have h2_eq : x 2 = x 1 + Rlen • ((-uu) • e1 + (k * jj) • e2 + 0 • e3') := by rw [← hA_exp]; simp only [A]; abel
  have h0_eq : x 0 = x 1 + Rlen • (ro • e1 + (h * jj) • e2 + zO • e3') := by rw [← hO_exp]; simp only [O]; abel
  clear_value e1 e2 e3' Rlen so rx ry jj vv uu zy ro zO W X Y Z A O R
  by_cases hk1 : 1 ≤ k
  · -- k ≥ 1: use frame (e1, e2, e3') around x 1
    exact hN.2 (coplanar_quad_isRupert (univ.image x) (x 1) e1 e2 e3' Rlen so
      hso he11 he22 he33' he12 he13' he23' hc12' hc23' hc31' hRlen
      (u := uu) (v := vv) (w := k * jj) (j := jj)
      (p := ry) (q := rx) (z := zy) (z' := t * zy / s)
      (ox := ro) (oy := h * jj) (oz := zO)
      huu0 hvv1 (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hk1 hjj.le) hjj
      hry_pos hry_le1 hrx_pos.le hrx_lt1
      hzy (div_pos (mul_pos H.ht hzy) H.hs)
      (mul_pos H.hh hjj)
      (by have := mul_le_mul_of_nonneg_right hh1 hjj.le; linarith only [this])
      (mul_lt_mul_of_pos_right hhk hjj)
      (by have e : uu * (h * jj) + k * jj * ro = jj * (k * ro + h * uu) := by ring
          rw [e]; exact mul_pos hjj hO_12)
      (by have e : jj * (1 - ro) + (vv - 1) * (h * jj) = jj * (1 + h * (vv - 1) - ro) := by ring
          rw [e]; exact mul_pos hjj hO_63)
      hzO_pos.ne'
      (by simpa only [← h1_eq] using hx1_m)
      (by simpa only [← h5_eq] using hx5_m)
      (by have e : x 1 + Rlen • (1 • e1 + 0 • e2 + 0 • e3') = x 6 := by simpa using hR_eq.symm
          exact e.symm ▸ hx6_m)
      (by simpa only [← h3_eq] using hx3_m)
      (by simpa only [← h2_eq] using hx2_m)
      (fun y hy => by
        rcases h_all y hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl h1_eq
        · exact Or.inr (Or.inl h5_eq)
        · exact Or.inr (Or.inr (Or.inl (by simpa using hR_eq)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3_eq)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2_eq))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4_eq)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h0_eq)))))))
  · -- k < 1: rotate by (r, l, d) ↦ (1 - r, l, -d), i.e., frame (-e1, e2, -e3') around x 6
    push Not at hk1
    have hf11 : ⟪-e1, -e1⟫ = 1 := by rw [inner_neg_left, inner_neg_right, neg_neg]; exact he11
    have hf33 : ⟪-e3', -e3'⟫ = 1 := by rw [inner_neg_left, inner_neg_right, neg_neg]; exact he33'
    have hf12 : ⟪-e1, e2⟫ = 0 := by rw [inner_neg_left, he12, neg_zero]
    have hf13 : ⟪-e1, -e3'⟫ = 0 := by rw [inner_neg_left, inner_neg_right, neg_neg]; exact he13'
    have hf23 : ⟪e2, -e3'⟫ = 0 := by rw [inner_neg_right, he23', neg_zero]
    have hfc12 : cross (-e1) e2 = so • (-e3') := by
      have : cross (-e1) e2 = -cross e1 e2 := by ext i; fin_cases i <;> simp [cross] <;> ring
      rw [this, hc12']; module
    have hfc23 : cross e2 (-e3') = so • (-e1) := by
      have : cross e2 (-e3') = -cross e2 e3' := by ext i; fin_cases i <;> simp [cross] <;> ring
      rw [this, hc23']; module
    have hfc31 : cross (-e3') (-e1) = so • e2 := by
      have : cross (-e3') (-e1) = cross e3' e1 := by ext i; fin_cases i <;> simp [cross]
      rw [this, hc31']
    have r1' : x 1 = x 6 + Rlen • ((1 : ℝ) • (-e1) + 0 • e2 + 0 • (-e3')) := by rw [hR_eq]; module
    have r5' : x 5 = x 6 + Rlen • ((1 - ry) • (-e1) + 0 • e2 + (-zy) • (-e3')) := by rw [h5_eq, hR_eq]; module
    have r6' : x 6 = x 6 + Rlen • (0 • (-e1) + 0 • e2 + 0 • (-e3')) := by module
    have r3' : x 3 = x 6 + Rlen • ((-(vv - 1)) • (-e1) + jj • e2 + 0 • (-e3')) := by rw [h3_eq, hR_eq]; module
    have r2' : x 2 = x 6 + Rlen • ((1 + uu) • (-e1) + (k * jj) • e2 + 0 • (-e3')) := by rw [h2_eq, hR_eq]; module
    have r4' : x 4 = x 6 + Rlen • ((1 - rx) • (-e1) + 0 • e2 + (t * zy / s) • (-e3')) := by rw [h4_eq, hR_eq]; module
    have r0' : x 0 = x 6 + Rlen • ((1 - ro) • (-e1) + (h * jj) • e2 + (-zO) • (-e3')) := by rw [h0_eq, hR_eq]; module
    exact hN.2 (coplanar_quad_isRupert (univ.image x) (x 6) (-e1) e2 (-e3') Rlen so
      hso hf11 he22 hf33 hf12 hf13 hf23 hfc12 hfc23 hfc31 hRlen
      (u := vv - 1) (v := 1 + uu) (w := jj) (j := k * jj)
      (p := 1 - rx) (q := 1 - ry) (z := t * zy / s) (z' := zy)
      (ox := 1 - ro) (oy := h * jj) (oz := -zO)
      (sub_nonneg.mpr hvv1) (by linarith only [huu0])
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hk1.le hjj.le) (mul_pos H.hk hjj)
      (sub_pos.mpr hrx_lt1) (by linarith only [hrx_pos]) (sub_nonneg.mpr hry_le1)
      (by linarith only [hry_pos])
      (div_pos (mul_pos H.ht hzy) H.hs) hzy
      (mul_pos H.hh hjj)
      (mul_le_mul_of_nonneg_right hhk.le hjj.le)
      (by simpa only [one_mul] using mul_lt_mul_of_pos_right (hhk.trans hk1) hjj)
      (by have e : (vv - 1) * (h * jj) + jj * (1 - ro) = jj * (1 + h * (vv - 1) - ro) := by ring
          rw [e]; exact mul_pos hjj hO_63)
      (by have e : k * jj * (1 - (1 - ro)) + (1 + uu - 1) * (h * jj) = jj * (k * ro + h * uu) := by ring
          rw [e]; exact mul_pos hjj hO_12)
      (neg_ne_zero.2 hzO_pos.ne')
      (by simpa only [← r6'] using hx6_m)
      (by simpa only [← r4'] using hx4_m)
      (by have e : x 6 + Rlen • (1 • (-e1) + 0 • e2 + 0 • (-e3')) = x 1 := by simpa using r1'.symm
          exact e.symm ▸ hx1_m)
      (by simpa only [← r2'] using hx2_m)
      (by simpa only [← r3'] using hx3_m)
      (fun y hy => by
        rcases h_all y hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl (by simpa using r1')))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl r5')))))
        · exact Or.inl r6'
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl r3'))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl r2')))
        · exact Or.inr (Or.inl r4')
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr r0')))))))

/-- `Transport.endgame` without the disequality `t c ≠ s e` in its second guard. -/
theorem endgame' (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hNn : 0 < t * (k * a - h * c) + (s - 1) * (k * b + h * e))
    (ht1 : t < 1) (hg : 0 < 1 + c - k) (hhk : h < k)
    (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)) (h23 : ⟪x 2 - x 3, QQ x h k⟫ < 0)
    (hii : (0 ≤ s * k - (1 - t) * c - s * e ∧ 0 ≤ t * (c - k) - (s - 1) * e ∧
        0 < (s * k - (1 - t) * c - s * e) + (t * (c - k) - (s - 1) * e)) ∨
      0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h))) : False := by
  rcases hii with h1 | hF0
  · exact endgame N hN hOB ha2 hb0 L H hNn ht1 hg hhk hL h23 (Or.inl h1)
  · by_cases htie : t * c = s * e
    · exact endgame_tie N hN hOB ha2 hb0 L H hNn ht1 hg hhk hL h23 htie hF0
    · exact endgame N hN hOB ha2 hb0 L H hNn ht1 hg hhk hL h23 (Or.inr ⟨htie, hF0⟩)

/-- A206 (12): the exchange row `DQ ≥ 0` with no tie guard. -/
theorem dq_nonneg (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hNn : 0 < t * (k * a - h * c) + (s - 1) * (k * b + h * e))
    (ht1 : t < 1) (hg : 0 < 1 + c - k) (hhk : h < k)
    (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    (hF0 : 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h))) :
    0 ≤ ⟪x 2 - x 3, QQ x h k⟫ :=
  le_of_not_gt fun h23 => endgame' N hN hOB ha2 hb0 L H hNn ht1 hg hhk hL h23 (Or.inr hF0)

end Minimality.H29.EndgameTie
