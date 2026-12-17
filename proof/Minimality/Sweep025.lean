module

public import Minimality.Edge02

@[expose] public section

/-!
# Sweep025: the 025 sweep view `T(h) = A - h B + y C` (Astra A40, sec. 1)

`A = x0 - x1`, `B = x2 - x1`, `C = x6 - x1`, `y = (1-h)/m`.  Rim `0-1-6-3-5` at the view `(-T, -C, 0)` via `Edge02.core_r2`.
Only `F : S0xFac 9 s0x_S24 x` is used (no `CoreRestDomain`); the data `m > 0`, `w m > 1` come from `CbarIn`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.ChainAssembly Minimality.T24.Corner Minimality.B17 Minimality.CoverOB1 Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA

namespace Minimality.Sweep025

variable {x : Fin 7 → ℝ³}

/-- the sweep view -/
noncomputable def Tsw (x : Fin 7 → ℝ³) (h y : ℝ) : ℝ³ := (x 0 - x 1) - h • (x 2 - x 1) + y • (x 6 - x 1)

theorem nTsw (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (h y : ℝ) :
    ⟪F.N t, Tsw x h y⟫ = (F.f t (x 0) - F.f t (x 1)) - h * (F.f t (x 2) - F.f t (x 1)) +
      y * (F.f t (x 6) - F.f t (x 1)) := by
  unfold Tsw
  rw [inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, F.inner_sub, F.inner_sub, F.inner_sub]

/-! ## scalar facet computations -/

section scalar
variable {d e f m h y : ℝ}

theorem sc2 (hf : 0 < f) (hmf : m * f = d + e - 1) (hy : y * m = 1 - h) (u v : ℝ)
    (E : 0 - u = d * (0 - u) + e * (0 - u) + f * (v - u)) :
    ((0 - u) - h * (0 - u) + y * (v - u) = 0) ∧ v - u = u * m := by
  have hc : v - u = u * m := mul_left_cancel₀ hf.ne' (by linear_combination (-1) * E - u * hmf)
  exact ⟨by linear_combination y * hc + u * hy, hc⟩

theorem sc3 (hf : 0 < f) (hm : 0 < m) (hh0 : 0 < h) (hh1 : h < 1) (hmf : m * f = d + e - 1) (hy : y * m = 1 - h)
    (he : 0 < e) (u v w : ℝ) (hv : v < 0)
    (E : 0 - u = d * (0 - u) + e * (v - u) + f * (w - u)) :
    0 < (0 - u) - h * (v - u) + y * (w - u) := by
  have key : f * m * ((0 - u) - h * (v - u) + y * (w - u)) = (-v) * (h * f * m + (1 - h) * e) := by
    linear_combination (f * (w - u)) * hy - (u * (1 - h)) * hmf - (1 - h) * E
  have hpos : 0 < (-v) * (h * f * m + (1 - h) * e) := by
    have : 0 < h * f * m + (1 - h) * e := by
      have := mul_pos (mul_pos hh0 hf) hm
      have := mul_pos (sub_pos.2 hh1) he
      linarith
    exact mul_pos (by linarith) this
  rw [← key] at hpos
  exact (pos_of_mul_pos_right hpos (mul_pos hf hm).le)

theorem sc6 (hf : 0 < f) (hm : 0 < m) (hd : 0 < d) (hmf : m * f = d + e - 1) (hy : y * m = 1 - h)
    (hdh : 1 - e < d * h) (a1 u1 c : ℝ) (ha : a1 < 0)
    (E : 0 - u1 = d * (a1 - u1) + e * (0 - u1) + f * (c - u1)) :
    (a1 - u1) - h * (0 - u1) + y * (c - u1) < 0 := by
  have key : d * m * ((a1 - u1) - h * (0 - u1) + y * (c - u1)) =
      -((m * (-u1) + (c - u1)) * (d * h - (1 - e))) := by
    linear_combination (d * (c - u1)) * hy - m * E - (c - u1) * hmf
  have hpos : 0 < m * (-u1) + (c - u1) := by
    have : f * (m * (-u1) + (c - u1)) = d * (-a1) := by linear_combination (-u1) * hmf - E
    have h2 : 0 < f * (m * (-u1) + (c - u1)) := by rw [this]; exact mul_pos hd (by linarith)
    exact pos_of_mul_pos_right h2 hf.le
  have hneg : d * m * ((a1 - u1) - h * (0 - u1) + y * (c - u1)) < 0 := by
    rw [key]; have := mul_pos hpos (sub_pos.2 hdh); linarith
  have hdm : 0 < d * m := mul_pos hd hm
  by_contra hc; push Not at hc; have := mul_nonneg hdm.le hc; linarith

theorem sc7 {p q r w : ℝ} (hm : 0 < m) (hh0 : 0 < h) (hy : y * m = 1 - h) (hwm : 1 < w * m) (hp : 0 < p)
    (hw : w * p = q + r - 1) (a1 u1 : ℝ) (hu : u1 < 0)
    (E : 0 - u1 = p * (a1 - u1) + q * (0 - u1) + r * (0 - u1)) :
    (a1 - u1) - h * (0 - u1) + y * (0 - u1) < 0 := by
  have ha : a1 - u1 = -w * (-u1) := mul_left_cancel₀ hp.ne' (by linear_combination (-1) * E + (-u1) * hw)
  have h1 : m * ((a1 - u1) - h * (0 - u1) + y * (0 - u1)) = (-u1) * (-(w * m) - h * m + (1 - h)) := by
    linear_combination m * ha + (-u1) * hy
  have h2 : 0 < (-u1) * (w * m - 1 + h * m + h) := mul_pos (by linarith) (by nlinarith [mul_pos hh0 hm])
  have h3 : m * ((a1 - u1) - h * (0 - u1) + y * (0 - u1)) < 0 := by rw [h1]; nlinarith
  by_contra hc; push Not at hc; have := mul_nonneg hm.le hc; linarith

end scalar

/-! ## the main closer -/

theorem sweep_lexAny (F : S0xFac 9 s0x_S24 x) (d e f p q r m w I J h y : ℝ)
    (hx5 : x 5 - x 1 = d • (x 0 - x 1) + e • (x 2 - x 1) + f • (x 6 - x 1))
    (hx3 : x 3 - x 1 = p • (x 0 - x 1) + q • (x 2 - x 1) + r • (x 6 - x 1))
    (hmf : m * f = d + e - 1) (hm : 0 < m) (hw : w * p = q + r - 1) (hwm : 1 < w * m)
    (hI : ⟪F.N 8, x 0 - x 1⟫ = I * ⟪F.N 8, x 6 - x 1⟫) (hJ : ⟪F.N 8, x 2 - x 1⟫ = J * ⟪F.N 8, x 6 - x 1⟫)
    (hh0 : 0 < h) (hh1 : h < 1) (hy : y * m = 1 - h)
    (hdh : 1 - e < d * h) (h8 : 0 < I - J * h + y)
    (hz0 : 0 < ⟪x 0 - x 1, Tsw x h y⟫) (hz36 : ⟪x 6 - x 1, Tsw x h y⟫ < ⟪x 3 - x 1, Tsw x h y⟫)
    (hz5 : ⟪x 0 - x 1, Tsw x h y⟫ < ⟪x 5 - x 1, Tsw x h y⟫ ∨ ⟪x 3 - x 1, Tsw x h y⟫ < ⟪x 5 - x 1, Tsw x h y⟫) :
    Gen.LexAny F := by
  have eq5 : ∀ t : Fin 9, F.f t (x 5) - F.f t (x 1) = d * (F.f t (x 0) - F.f t (x 1)) +
      e * (F.f t (x 2) - F.f t (x 1)) + f * (F.f t (x 6) - F.f t (x 1)) := by
    intro t
    have := congrArg (fun v => ⟪F.N t, v⟫) hx5
    simp only [inner_add_right, inner_smul_right, S0xFac.inner_sub] at this
    exact this
  have eq3 : ∀ t : Fin 9, F.f t (x 3) - F.f t (x 1) = p * (F.f t (x 0) - F.f t (x 1)) +
      q * (F.f t (x 2) - F.f t (x 1)) + r * (F.f t (x 6) - F.f t (x 1)) := by
    intro t
    have := congrArg (fun v => ⟪F.N t, v⟫) hx3
    simp only [inner_add_right, inner_smul_right, S0xFac.inner_sub] at this
    exact this
  have z0 : ∀ (t : Fin 9) (i : Fin 7), i ∈ s0x_S24 t → F.f t (x i) = 0 := fun t i hi => F.zero t i hi
  have ng : ∀ (t : Fin 9) (i : Fin 7), i ∉ s0x_S24 t → F.f t (x i) < 0 := fun t i hi => F.neg t i hi
  have hy0 : 0 < y := by
    by_contra hc; push Not at hc
    have := mul_nonneg (neg_nonneg.2 hc) hm.le; nlinarith
  -- positivity of apex coordinates
  have hf : 0 < f := by
    have E := eq5 0
    rw [z0 0 0 (by decide), z0 0 1 (by decide), z0 0 2 (by decide)] at E
    have a := ng 0 5 (by decide); have b := ng 0 6 (by decide)
    by_contra hc; push Not at hc; nlinarith
  have he : 0 < e := by
    have E := eq5 1
    rw [z0 1 0 (by decide), z0 1 1 (by decide), z0 1 6 (by decide)] at E
    have a := ng 1 5 (by decide); have b := ng 1 2 (by decide)
    by_contra hc; push Not at hc; nlinarith
  have hd : 0 < d := by
    have E := eq5 5
    rw [z0 5 1 (by decide), z0 5 2 (by decide), z0 5 6 (by decide)] at E
    have a := ng 5 5 (by decide); have b := ng 5 0 (by decide)
    by_contra hc; push Not at hc; nlinarith
  have hp : 0 < p := by
    have E := eq3 5
    rw [z0 5 1 (by decide), z0 5 2 (by decide), z0 5 6 (by decide)] at E
    have a := ng 5 3 (by decide); have b := ng 5 0 (by decide)
    by_contra hc; push Not at hc; nlinarith
  -- facet signs at T
  have n0 : ⟪F.N 0, Tsw x h y⟫ < 0 := by
    rw [nTsw, z0 0 0 (by decide), z0 0 1 (by decide), z0 0 2 (by decide)]
    have := ng 0 6 (by decide); nlinarith
  have n1 : 0 < ⟪F.N 1, Tsw x h y⟫ := by
    rw [nTsw, z0 1 0 (by decide), z0 1 1 (by decide), z0 1 6 (by decide)]
    have := ng 1 2 (by decide); nlinarith
  have n2 := sc2 (d := d) (e := e) (h := h) hf hmf hy (F.f 2 (x 1)) (F.f 2 (x 6)) (by
    have E := eq5 2
    rwa [z0 2 0 (by decide), z0 2 2 (by decide), z0 2 5 (by decide)] at E)
  have n2' : ⟪F.N 2, Tsw x h y⟫ = 0 := by
    rw [nTsw, z0 2 0 (by decide), z0 2 2 (by decide)]; exact n2.1
  have n3 : 0 < ⟪F.N 3, Tsw x h y⟫ := by
    rw [nTsw, z0 3 0 (by decide)]
    refine sc3 hf hm hh0 hh1 hmf hy he _ _ _ (ng 3 2 (by decide)) ?_
    have E := eq5 3
    rwa [z0 3 0 (by decide), z0 3 5 (by decide)] at E
  have n4 : 0 < ⟪F.N 4, Tsw x h y⟫ := by
    rw [nTsw, z0 4 0 (by decide), z0 4 6 (by decide)]
    have a := ng 4 1 (by decide); have b := ng 4 2 (by decide)
    have c1 := mul_pos (neg_pos.2 a) (show 0 < 1 - h + y by linarith)
    have c2 := mul_pos hh0 (neg_pos.2 b)
    nlinarith
  have n5 : ⟪F.N 5, Tsw x h y⟫ < 0 := by
    rw [nTsw, z0 5 1 (by decide), z0 5 2 (by decide), z0 5 6 (by decide)]
    have := ng 5 0 (by decide); nlinarith
  have n6 : ⟪F.N 6, Tsw x h y⟫ < 0 := by
    rw [nTsw, z0 6 2 (by decide)]
    refine sc6 hf hm hd hmf hy hdh _ _ _ (ng 6 0 (by decide)) ?_
    have E := eq5 6
    rwa [z0 6 5 (by decide), z0 6 2 (by decide)] at E
  have n7 : ⟪F.N 7, Tsw x h y⟫ < 0 := by
    rw [nTsw, z0 7 2 (by decide), z0 7 6 (by decide)]
    refine sc7 hm hh0 hy hwm hp hw _ _ (ng 7 1 (by decide)) ?_
    have E := eq3 7
    rwa [z0 7 3 (by decide), z0 7 2 (by decide), z0 7 6 (by decide)] at E
  have n8 : 0 < ⟪F.N 8, Tsw x h y⟫ := by
    have hI' := hI; have hJ' := hJ
    rw [F.inner_sub, F.inner_sub] at hI' hJ'
    rw [nTsw, hI', hJ']
    rw [z0 8 6 (by decide)]
    have := mul_pos (neg_pos.2 (ng 8 1 (by decide))) h8
    nlinarith
  -- assemble at the view (-T, x1 - x6, 0)
  have hneg : ∀ v w : Fin 7, ⟪x v, -Tsw x h y⟫ < ⟪x w, -Tsw x h y⟫ ↔
      ⟪x w - x 1, Tsw x h y⟫ < ⟪x v - x 1, Tsw x h y⟫ := by
    intro v w
    simp only [inner_sub_left, inner_neg_right]
    constructor <;> intro hh <;> linarith
  have key : ∀ v w : Fin 7, ⟪x w - x 1, Tsw x h y⟫ < ⟪x v - x 1, Tsw x h y⟫ →
      LL x (-Tsw x h y) (x 1 - x 6) 0 v w := fun v w hlt => ll_of_lt ((hneg v w).2 hlt)
  have hC : 0 < ⟪x 1 - x 6, x 1 - x 6⟫ := by
    have hne : x 1 - x 6 ≠ 0 := by
      intro h0
      have := F.inner_sub 0 1 6
      rw [h0, inner_zero_right, z0 0 1 (by decide)] at this
      have := ng 0 6 (by decide); linarith
    exact real_inner_self_pos.2 hne
  refine Edge02.core_r2 F (-Tsw x h y) (x 1 - x 6) 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact lp_pos (by rw [inner_neg_right]; linarith)
  · refine lp_tie (by rw [inner_neg_right, n2', neg_zero]) ?_
    rw [F.inner_sub]
    have hu := ng 2 1 (by decide)
    have := n2.2
    nlinarith [mul_neg_of_neg_of_pos hu hm]
  · exact lp_pos (by rw [inner_neg_right]; linarith)
  · exact lp_pos (by rw [inner_neg_right]; linarith)
  · exact lp_pos (by rw [inner_neg_right]; linarith)
  · exact lp_pos (by rw [inner_neg_right, neg_neg]; exact n1)
  · exact lp_pos (by rw [inner_neg_right, neg_neg]; exact n3)
  · exact lp_pos (by rw [inner_neg_right, neg_neg]; exact n4)
  · exact lp_pos (by rw [inner_neg_right, neg_neg]; exact n8)
  · exact key 0 1 (by simpa using hz0)
  · exact key 3 6 hz36
  · by_cases hc : ⟪x 6 - x 1, Tsw x h y⟫ < ⟪x 1 - x 1, Tsw x h y⟫
    · exact Or.inl (key 1 6 hc)
    · refine Or.inr (ll_of_le_tie ?_ ?_)
      · by_contra hlt; push Not at hlt; exact hc ((hneg 1 6).1 hlt)
      · rw [inner_sub_left] at hC; linarith
  · exact hz5.imp (key 5 0) (key 5 3)

/-! ## the division-free interval form -/

/-- one-variable interval lemma: rows `α + β h > 0`, constant rows positive, and `β γ - α δ > 0` for every
positive-slope row `(α, β)` / negative-slope row `(γ, δ)` give a common solution `h`. -/
theorem exists_h_rows (rows : Finset (ℝ × ℝ)) (hL : ∃ r ∈ rows, 0 < r.2) (hU : ∃ r ∈ rows, r.2 < 0)
    (hc : ∀ r ∈ rows, r.2 = 0 → 0 < r.1)
    (hp : ∀ r ∈ rows, ∀ s ∈ rows, 0 < r.2 → s.2 < 0 → 0 < r.2 * s.1 - r.1 * s.2) :
    ∃ h : ℝ, ∀ r ∈ rows, 0 < r.1 + r.2 * h := by
  classical
  obtain ⟨r0, hr0, hr0p⟩ : ∃ r0 ∈ rows.filter (fun r => 0 < r.2), ∀ r ∈ rows.filter (fun r => 0 < r.2),
      (-r.1) / r.2 ≤ (-r0.1) / r0.2 :=
    Finset.exists_max_image _ (fun r : ℝ × ℝ => (-r.1) / r.2)
      (by obtain ⟨r, hr, h⟩ := hL; exact ⟨r, Finset.mem_filter.2 ⟨hr, h⟩⟩)
  obtain ⟨s0, hs0, hs0p⟩ : ∃ s0 ∈ rows.filter (fun r => r.2 < 0), ∀ s ∈ rows.filter (fun r => r.2 < 0),
      s0.1 / (-s0.2) ≤ s.1 / (-s.2) :=
    Finset.exists_min_image _ (fun r : ℝ × ℝ => r.1 / (-r.2))
      (by obtain ⟨r, hr, h⟩ := hU; exact ⟨r, Finset.mem_filter.2 ⟨hr, h⟩⟩)
  rw [Finset.mem_filter] at hr0 hs0
  have hlt : (-r0.1) / r0.2 < s0.1 / (-s0.2) := by
    have := hp r0 hr0.1 s0 hs0.1 hr0.2 hs0.2
    rw [div_lt_div_iff₀ hr0.2 (neg_pos.2 hs0.2)]
    nlinarith
  refine ⟨((-r0.1) / r0.2 + s0.1 / (-s0.2)) / 2, fun r hr => ?_⟩
  rcases lt_trichotomy r.2 0 with hneg | hzero | hpos
  · have h1 := hs0p r (Finset.mem_filter.2 ⟨hr, hneg⟩)
    have h2 : ((-r0.1) / r0.2 + s0.1 / (-s0.2)) / 2 < r.1 / (-r.2) := by linarith
    rw [lt_div_iff₀ (neg_pos.2 hneg)] at h2
    nlinarith
  · have := hc r hr hzero
    rw [hzero]; linarith
  · have h1 := hr0p r (Finset.mem_filter.2 ⟨hr, hpos⟩)
    have h2 : (-r.1) / r.2 < ((-r0.1) / r0.2 + s0.1 / (-s0.2)) / 2 := by linarith
    rw [div_lt_iff₀ hpos] at h2
    nlinarith

/-- the row of `m * <u, T(h)>` as an affine function of `h` (using `y m = 1 - h`) -/
noncomputable def rowOf (x : Fin 7 → ℝ³) (m : ℝ) (u : ℝ³) : ℝ × ℝ :=
  (m * ⟪u, x 0 - x 1⟫ + ⟪u, x 6 - x 1⟫, -(m * ⟪u, x 2 - x 1⟫ + ⟪u, x 6 - x 1⟫))

theorem rowOf_eq (m h y : ℝ) (hy : y * m = 1 - h) (u : ℝ³) :
    m * ⟪u, Tsw x h y⟫ = (rowOf x m u).1 + (rowOf x m u).2 * h := by
  unfold Tsw rowOf
  rw [inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right]
  linear_combination ⟪u, x 6 - x 1⟫ * hy

/-- the seven rows; `u5` is `x5 - x3` (first alternative) or `x5 - x0` -/
noncomputable def sweepRows (x : Fin 7 → ℝ³) (d e I J m : ℝ) (u5 : ℝ³) : Finset (ℝ × ℝ) :=
  open Classical in
  {(0, 1), (1, -1), (e - 1, d), (m * I + 1, -(m * J + 1)), rowOf x m (x 0 - x 1), rowOf x m (x 3 - x 6),
    rowOf x m u5}

theorem sweep_interval (F : S0xFac 9 s0x_S24 x) (d e f p q r m w I J : ℝ) (u5 : ℝ³)
    (hu5 : u5 = x 5 - x 3 ∨ u5 = x 5 - x 0)
    (hx5 : x 5 - x 1 = d • (x 0 - x 1) + e • (x 2 - x 1) + f • (x 6 - x 1))
    (hx3 : x 3 - x 1 = p • (x 0 - x 1) + q • (x 2 - x 1) + r • (x 6 - x 1))
    (hmf : m * f = d + e - 1) (hm : 0 < m) (hw : w * p = q + r - 1) (hwm : 1 < w * m)
    (hI : ⟪F.N 8, x 0 - x 1⟫ = I * ⟪F.N 8, x 6 - x 1⟫) (hJ : ⟪F.N 8, x 2 - x 1⟫ = J * ⟪F.N 8, x 6 - x 1⟫)
    (hc : ∀ r ∈ sweepRows x d e I J m u5, r.2 = 0 → 0 < r.1)
    (hp' : ∀ r ∈ sweepRows x d e I J m u5, ∀ s ∈ sweepRows x d e I J m u5, 0 < r.2 → s.2 < 0 →
      0 < r.2 * s.1 - r.1 * s.2) :
    Gen.LexAny F := by
  classical
  have hL : ∃ r ∈ sweepRows x d e I J m u5, 0 < r.2 := ⟨(0, 1), by simp [sweepRows], by norm_num⟩
  have hU : ∃ r ∈ sweepRows x d e I J m u5, r.2 < 0 := ⟨(1, -1), by simp [sweepRows], by norm_num⟩
  obtain ⟨h, hh⟩ := exists_h_rows _ hL hU hc hp'
  have hpos : ∀ r ∈ sweepRows x d e I J m u5, 0 < r.1 + r.2 * h := hh
  have hh0 : 0 < h := by simpa [sweepRows] using hpos (0, 1) (by simp [sweepRows])
  have hh1 : h < 1 := by
    have := hpos (1, -1) (by simp [sweepRows]); simp at this; linarith
  have hdh : 1 - e < d * h := by
    have := hpos (e - 1, d) (by simp [sweepRows]); simp at this; linarith
  set y : ℝ := (1 - h) / m with hydef
  have hy : y * m = 1 - h := div_mul_cancel₀ _ hm.ne'
  have h8 : 0 < I - J * h + y := by
    have := hpos (m * I + 1, -(m * J + 1)) (by simp [sweepRows])
    simp only at this
    have h2 : 0 < m * (I - J * h + y) := by nlinarith [this, hy]
    exact pos_of_mul_pos_right h2 hm.le
  have rowpos : ∀ u : ℝ³, rowOf x m u ∈ sweepRows x d e I J m u5 → 0 < ⟪u, Tsw x h y⟫ := by
    intro u hu
    have := hpos _ hu
    rw [← rowOf_eq m h y hy u] at this
    exact pos_of_mul_pos_right this hm.le
  have hz0 : 0 < ⟪x 0 - x 1, Tsw x h y⟫ := rowpos _ (by simp [sweepRows])
  have h36 : 0 < ⟪x 3 - x 6, Tsw x h y⟫ := rowpos _ (by simp [sweepRows])
  have h5 : 0 < ⟪u5, Tsw x h y⟫ := rowpos _ (by simp [sweepRows])
  refine sweep_lexAny F d e f p q r m w I J h y hx5 hx3 hmf hm hw hwm hI hJ hh0 hh1 hy hdh h8 hz0 ?_ ?_
  · have : x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) := by abel
    rw [this, inner_sub_left] at h36; linarith
  · rcases hu5 with rfl | rfl
    · right
      have : x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) := by abel
      rw [this, inner_sub_left] at h5; linarith
    · left
      have : x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
      rw [this, inner_sub_left] at h5; linarith

end Minimality.Sweep025
