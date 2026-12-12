module

public import Minimality.OffBandDepths

@[expose] public section

/-!
# s596: the final algebraic certificate of `OffBandETieLow` (T2), Gram-matrix form

Frame `Y`: `x1 = 0, x0 = E0, x2 = E1, x6 = E2`, `x3 = (p,q,r)`, `x4 = (a,b,c)`, `x5 = (d,e,f)`,
`W = q + r - 1`.  The eight F8 rows (s581) are `pr G (t2S i) (t2R i) ≥ 0`.

* `gform_neg` : root-free dual-cone closer (`κ`, `u` witness).
* `dualOK_neg` : Theorem D closer (`ObtuseDual`, exact pairwise form, with `Real.sqrt`).
* `t2_close` : any nonnegative combination of the rows whose Gram coefficients are `ObDualOK`
  contradicts OB1 + PD.
* `plane_z` : A289 `plane_pd_closer` (z = 0 plane, A + label row), cells `cellA5`, `cellA8`.
* `t2_certificate` : rows + (CellA5 ∨ CellA8 ∨ a ObDualOK combination) → False.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandT2Cert

open Minimality.OffBandDepths

variable {G : Matrix (Fin 3) (Fin 3) ℝ}

/-- Gram form with total coefficients `m = (m00, m11, m22, m01, m02, m12)`. -/
def gform (G : Matrix (Fin 3) (Fin 3) ℝ) (m : Fin 6 → ℝ) : ℝ :=
  m 0 * G 0 0 + m 1 * G 1 1 + m 2 * G 2 2 + m 3 * G 0 1 + m 4 * G 0 2 + m 5 * G 1 2

/-- Coefficients of the symmetric pairing `pr G u v`. -/
def cfG (u v : Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![u 0 * v 0, u 1 * v 1, u 2 * v 2, u 0 * v 1 + u 1 * v 0, u 0 * v 2 + u 2 * v 0,
    u 1 * v 2 + u 2 * v 1]

theorem pr_eq (hs : ∀ i j, G i j = G j i) (u v : Fin 3 → ℝ) :
    pr G u v = gform G (cfG u v) := by
  simp only [pr, gform, cfG, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp [hs 1 0, hs 2 0, hs 2 1]
  ring

theorem diag_pos (hpd : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < pr G w w) :
    0 < G 0 0 ∧ 0 < G 1 1 ∧ 0 < G 2 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := hpd ![1, 0, 0] (fun h => by simpa using congrFun h 0)
    simpa [pr, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
  · have h := hpd ![0, 1, 0] (fun h => by simpa using congrFun h 1)
    simpa [pr, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
  · have h := hpd ![0, 0, 1] (fun h => by simpa using congrFun h 2)
    simpa [pr, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h

/-- **Root-free closer**: `κ (-M) ⪰ u uᵀ` entrywise in the OB1 dual sense. -/
theorem gform_neg (hs : ∀ i j, G i j = G j i) (h01 : G 0 1 ≤ 0) (h02 : G 0 2 ≤ 0)
    (h12 : G 1 2 ≤ 0) (hpd : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < pr G w w)
    (m : Fin 6 → ℝ) (κ : ℝ) (hκ : 0 < κ) (u : Fin 3 → ℝ) (hu : u ≠ 0)
    (c0 : u 0 ^ 2 ≤ -κ * m 0) (c1 : u 1 ^ 2 ≤ -κ * m 1) (c2 : u 2 ^ 2 ≤ -κ * m 2)
    (c3 : -κ * m 3 ≤ 2 * (u 0 * u 1)) (c4 : -κ * m 4 ≤ 2 * (u 0 * u 2))
    (c5 : -κ * m 5 ≤ 2 * (u 1 * u 2)) :
    gform G m < 0 := by
  have hq := hpd u hu
  rw [pr_eq hs] at hq
  simp only [gform, cfG, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hq
  obtain ⟨g0, g1, g2⟩ := diag_pos hpd
  have k : κ * gform G m < 0 := by
    simp only [gform]
    nlinarith [mul_le_mul_of_nonneg_right c0 g0.le, mul_le_mul_of_nonneg_right c1 g1.le,
      mul_le_mul_of_nonneg_right c2 g2.le, mul_le_mul_of_nonpos_right c3 h01,
      mul_le_mul_of_nonpos_right c4 h02, mul_le_mul_of_nonpos_right c5 h12]
  by_contra h
  push Not at h
  nlinarith [mul_nonneg hκ.le h]

/-- One off-diagonal pair of Theorem D: `N_kl ≤ 0` or `N_kl² ≤ N_kk N_ll`. -/
def PairOK (mkk mll mkl : ℝ) : Prop := 0 ≤ mkl ∨ mkl ^ 2 ≤ 4 * mkk * mll

/-- **Theorem D** (exact dual cone of OB1 ∩ PSD) for `N = -M`, strict. -/
def ObDualOK (m : Fin 6 → ℝ) : Prop :=
  m 0 ≤ 0 ∧ m 1 ≤ 0 ∧ m 2 ≤ 0 ∧ (m 0 < 0 ∨ m 1 < 0 ∨ m 2 < 0) ∧
    PairOK (m 0) (m 1) (m 3) ∧ PairOK (m 0) (m 2) (m 4) ∧ PairOK (m 1) (m 2) (m 5)

theorem pair_ok {x y z : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) (h : PairOK x y z) :
    -(1 * z) ≤ 2 * (Real.sqrt (-x) * Real.sqrt (-y)) := by
  have hs : 0 ≤ Real.sqrt (-x) * Real.sqrt (-y) := by positivity
  rcases h with h | h
  · nlinarith
  · have e : (Real.sqrt (-x) * Real.sqrt (-y)) ^ 2 = x * y := by
      rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
    by_contra hc
    push Not at hc
    nlinarith [mul_self_lt_mul_self (by positivity : (0:ℝ) ≤ 2 * (Real.sqrt (-x) * Real.sqrt (-y))) hc]

theorem dualOK_neg (hs : ∀ i j, G i j = G j i) (h01 : G 0 1 ≤ 0) (h02 : G 0 2 ≤ 0)
    (h12 : G 1 2 ≤ 0) (hpd : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < pr G w w)
    (m : Fin 6 → ℝ) (hm : ObDualOK m) : gform G m < 0 := by
  obtain ⟨d0, d1, d2, hneg, p01, p02, p12⟩ := hm
  have hu : ![Real.sqrt (-m 0), Real.sqrt (-m 1), Real.sqrt (-m 2)] ≠ 0 := by
    intro h
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply,
      Real.sqrt_eq_zero', neg_nonpos] at e0 e1 e2
    rcases hneg with h | h | h <;> linarith
  refine gform_neg hs h01 h02 h12 hpd m 1 one_pos _ hu ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · rw [Real.sq_sqrt (by linarith)]; linarith
  · rw [Real.sq_sqrt (by linarith)]; linarith
  · rw [Real.sq_sqrt (by linarith)]; linarith
  · simpa using pair_ok d0 d1 p01
  · simpa using pair_ok d0 d2 p02
  · simpa using pair_ok d1 d2 p12

/-! ### Nonnegative combinations of rows -/

/-- Gram coefficients of `∑ lam i * pr G (S i) (R i)`. -/
def mOf {n : ℕ} (S R : Fin n → Fin 3 → ℝ) (lam : Fin n → ℝ) : Fin 6 → ℝ :=
  fun k => ∑ i, lam i * cfG (S i) (R i) k

theorem gform_mOf {n : ℕ} (S R : Fin n → Fin 3 → ℝ) (lam : Fin n → ℝ) :
    gform G (mOf S R lam) = ∑ i, lam i * gform G (cfG (S i) (R i)) := by
  simp only [gform, mOf, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => by ring)

/-- **Generic Farkas closer.** -/
theorem close_of_dualOK {n : ℕ} (hs : ∀ i j, G i j = G j i) (h01 : G 0 1 ≤ 0)
    (h02 : G 0 2 ≤ 0) (h12 : G 1 2 ≤ 0) (hpd : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < pr G w w)
    (S R : Fin n → Fin 3 → ℝ) (lam : Fin n → ℝ)
    (hrow : ∀ i, 0 ≤ lam i * pr G (S i) (R i)) (hm : ObDualOK (mOf S R lam)) : False := by
  have h1 := dualOK_neg hs h01 h02 h12 hpd _ hm
  have h2 : 0 ≤ gform G (mOf S R lam) := by
    rw [gform_mOf]
    exact Finset.sum_nonneg (fun i _ => by rw [← pr_eq hs]; exact hrow i)
  linarith

/-! ### The F8 rows of T2 -/

/-- Shape coordinates `x3 = (p,q,r)`, `x4 = (a,b,c)`, `x5 = (d,e,f)`. -/
structure Sh where
  (p q r a b c d e f : ℝ)

/-- Left vectors of `A, D1, D4, M4, L2, L5, L8, P4`. -/
def t2S (x : Sh) : Fin 8 → Fin 3 → ℝ :=
  ![![1, -1, 0], ![1 - x.a, -x.b, -x.c], ![1 - x.d, -x.e, -x.f], ![1 - x.a, -x.b, -x.c],
    ![x.p - x.d, x.q - x.e, x.r - x.f], ![x.p - x.a, x.q - x.b, x.r - x.c],
    ![x.p - x.a, x.q - x.b, x.r - x.c], ![-x.d, 1 - x.e, -x.f]]

/-- Right vectors (rays) of `A, D1, D4, M4, L2, L5, L8, P4`. -/
def t2R (x : Sh) : Fin 8 → Fin 3 → ℝ :=
  ![![x.p, x.q + x.r - 1, 0], ![-x.p, -x.q, 1 - x.r], ![-x.p, 1 - x.q, -x.r],
    ![x.p, x.q + x.r - 1, 0], ![x.d + x.e - 1, 0, x.f],
    ![x.d * x.r - x.f * x.p, x.e * x.r - x.f * x.q + x.f - x.r, 0],
    ![x.a + x.c - 1, x.b, 0], ![x.p - x.a, x.q - x.b, x.r - x.c]]

/-- `Γ46 = b f1 + (a + c - 1) be` (A291 §3A): `Γ46 ≤ 0` gives label 5, `Γ46 > 0` label 8. -/
def gam (x : Sh) : ℝ :=
  x.b * (x.d * x.r - x.f * x.p) + (x.a + x.c - 1) * (x.r * (1 - x.e) - x.f * (1 - x.q))

/-- A certificate combination: nonnegative, uses only the valid label, ObDualOK. -/
def CertOK (x : Sh) (lam : Fin 8 → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ (gam x ≤ 0 → lam 6 = 0) ∧ (0 < gam x → lam 5 = 0) ∧
    ObDualOK (mOf (t2S x) (t2R x) lam)

theorem t2_close (x : Sh) (hs : ∀ i j, G i j = G j i) (h01 : G 0 1 ≤ 0) (h02 : G 0 2 ≤ 0)
    (h12 : G 1 2 ≤ 0) (hpd : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < pr G w w)
    (hrow : ∀ i, i ≠ 5 → i ≠ 6 → 0 ≤ pr G (t2S x i) (t2R x i))
    (hL5 : gam x ≤ 0 → 0 ≤ pr G (t2S x 5) (t2R x 5))
    (hL8 : 0 < gam x → 0 ≤ pr G (t2S x 6) (t2R x 6))
    (lam : Fin 8 → ℝ) (hc : CertOK x lam) : False := by
  obtain ⟨hl, h6, h5, hm⟩ := hc
  refine close_of_dualOK hs h01 h02 h12 hpd (t2S x) (t2R x) lam (fun i => ?_) hm
  by_cases i5 : i = 5
  · subst i5
    by_cases hg : gam x ≤ 0
    · exact mul_nonneg (hl 5) (hL5 hg)
    · rw [h5 (by linarith)]; simp
  by_cases i6 : i = 6
  · subst i6
    by_cases hg : gam x ≤ 0
    · rw [h6 hg]; simp
    · exact mul_nonneg (hl 6) (hL8 (by linarith))
  exact mul_nonneg (hl i) (hrow i i5 i6)

/-! ### A289 `plane_pd_closer` (z = 0 plane) and the two natural cells -/

/-- A289 §1A (indices 1 ↔ 2 swapped): `A = <(1,-1,0), (p,W,0)>`, `T = <(-dx,dz,dy), (u,v,0)>`. -/
theorem plane_id (hs : ∀ i j, G i j = G j i) (p W u v dx dy dz : ℝ) :
    (W ^ 2 * (dx * u) + p ^ 2 * (dz * v)) * pr G ![1, -1, 0] ![p, W, 0]
      + p * W * (W + p) * pr G ![-dx, dz, dy] ![u, v, 0]
      = -(W * (dx * u) - p * (dz * v)) * pr G ![p, W, 0] ![p, W, 0]
        + (W + p) * (W * dx + p * dz) * (W * u - p * v) * G 0 1
        + p * W * (W + p) * dy * (u * G 0 2 + v * G 1 2) := by
  simp only [pr_eq hs, gform, cfG, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem plane_z (hs : ∀ i j, G i j = G j i) (h01 : G 0 1 ≤ 0) (h02 : G 0 2 ≤ 0)
    (h12 : G 1 2 ≤ 0) (hpd : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < pr G w w)
    {p W u v dx dy dz : ℝ} (hp : 0 < p) (hW : 0 < W)
    (hΔ : 0 < W * (dx * u) - p * (dz * v)) (hu : 0 ≤ u) (hv : 0 ≤ v) (hdy : 0 ≤ dy)
    (hdz : 0 ≤ dz) (hWp : 0 ≤ W * u - p * v)
    (hA : 0 ≤ pr G ![1, -1, 0] ![p, W, 0]) (hT : 0 ≤ pr G ![-dx, dz, dy] ![u, v, 0]) :
    False := by
  have hI := plane_id hs p W u v dx dy dz
  have hn : 0 < pr G ![p, W, 0] ![p, W, 0] :=
    hpd _ (fun h => by have := congrFun h 0; simp at this; linarith)
  have hdzv : 0 ≤ dz * v := mul_nonneg hdz hv
  have hdxu : 0 < dx * u := by
    by_contra h; push Not at h; nlinarith [mul_nonneg hp.le hdzv]
  have hdx : 0 < dx := by
    by_contra h; push Not at h; exact absurd hdxu (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg h hu))
  have hL : 0 ≤ (W ^ 2 * (dx * u) + p ^ 2 * (dz * v)) * pr G ![1, -1, 0] ![p, W, 0]
      + p * W * (W + p) * pr G ![-dx, dz, dy] ![u, v, 0] := by
    have c1 : 0 ≤ W ^ 2 * (dx * u) + p ^ 2 * (dz * v) := by positivity
    have c2 : 0 ≤ p * W * (W + p) := by positivity
    exact add_nonneg (mul_nonneg c1 hA) (mul_nonneg c2 hT)
  have r1 : 0 < (W * (dx * u) - p * (dz * v)) * pr G ![p, W, 0] ![p, W, 0] := mul_pos hΔ hn
  have r2 : (W + p) * (W * dx + p * dz) * (W * u - p * v) * G 0 1 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by
      have : 0 ≤ W * dx + p * dz := by positivity
      positivity) h01
  have r3 : p * W * (W + p) * dy * (u * G 0 2 + v * G 1 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hu h02, mul_nonpos_of_nonneg_of_nonpos hv h12])
  linarith

/-- Cell A5 (`Γ46 ≤ 0`, `Δ5 > 0`): rows `A`, `L5`. -/
def CellA5 (x : Sh) : Prop :=
  gam x ≤ 0 ∧ 0 < (x.q + x.r - 1) * (x.a - x.p) * (x.d * x.r - x.f * x.p)
    - x.p * (x.q - x.b) * (x.e * x.r - x.f * x.q + x.f - x.r)

/-- Cell A8 (`Γ46 > 0`, `Δ8 > 0`): rows `A`, `L8`. -/
def CellA8 (x : Sh) : Prop :=
  0 < gam x ∧ 0 < (x.q + x.r - 1) * (x.a - x.p) * (x.a + x.c - 1) - x.p * x.b * (x.q - x.b)

/-- T2 scalar facts used by the two natural cells (all T2 facts, see report). -/
structure T2F (x : Sh) : Prop where
  hp : 0 < x.p
  hW : 0 < x.q + x.r - 1
  hr : 0 < x.r
  hb : 0 < x.b
  hbq : x.b ≤ x.q
  hcr : x.c ≤ x.r
  hac : 0 ≤ x.a + x.c - 1
  hf1 : 0 < x.d * x.r - x.f * x.p
  hd5 : 0 ≤ x.d * (x.q + x.r - 1) - x.p * (x.e + x.f - 1)
  hAW : 0 ≤ (x.q + x.r - 1) * (x.a + x.c - 1) - x.p * x.b

theorem vec_eq3 {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  funext i; fin_cases i <;> assumption

theorem cellA5_false (x : Sh) (hx : T2F x) (hs : ∀ i j, G i j = G j i) (h01 : G 0 1 ≤ 0)
    (h02 : G 0 2 ≤ 0) (h12 : G 1 2 ≤ 0) (hpd : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < pr G w w)
    (hA : 0 ≤ pr G (t2S x 0) (t2R x 0)) (hL5 : 0 ≤ pr G (t2S x 5) (t2R x 5))
    (hc : CellA5 x) : False := by
  obtain ⟨hg, hΔ⟩ := hc
  have hbe : 0 ≤ x.e * x.r - x.f * x.q + x.f - x.r := by
    simp only [gam] at hg
    by_contra h; push Not at h
    nlinarith [mul_pos hx.hb hx.hf1,
      mul_nonneg hx.hac (by linarith : 0 ≤ -(x.e * x.r - x.f * x.q + x.f - x.r))]
  have eA : t2S x 0 = ![1, -1, 0] := by simp [t2S]
  have eA' : t2R x 0 = ![x.p, x.q + x.r - 1, 0] := by simp [t2R]
  have e5 : t2S x 5 = ![-(x.a - x.p), x.q - x.b, x.r - x.c] :=
    vec_eq3 (by simp [t2S]) (by simp [t2S]) (by simp [t2S])
  have e5' : t2R x 5 = ![x.d * x.r - x.f * x.p, x.e * x.r - x.f * x.q + x.f - x.r, 0] := by
    simp [t2R]
  rw [eA, eA'] at hA
  rw [e5, e5'] at hL5
  refine plane_z hs h01 h02 h12 hpd hx.hp hx.hW (by linear_combination hΔ) hx.hf1.le hbe
    (by linarith [hx.hcr]) (by linarith [hx.hbq]) ?_ hA hL5
  nlinarith [mul_nonneg hx.hr.le hx.hd5]

theorem cellA8_false (x : Sh) (hx : T2F x) (hs : ∀ i j, G i j = G j i) (h01 : G 0 1 ≤ 0)
    (h02 : G 0 2 ≤ 0) (h12 : G 1 2 ≤ 0) (hpd : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < pr G w w)
    (hA : 0 ≤ pr G (t2S x 0) (t2R x 0)) (hL8 : 0 ≤ pr G (t2S x 6) (t2R x 6))
    (hc : CellA8 x) : False := by
  obtain ⟨-, hΔ⟩ := hc
  have eA : t2S x 0 = ![1, -1, 0] := by simp [t2S]
  have eA' : t2R x 0 = ![x.p, x.q + x.r - 1, 0] := by simp [t2R]
  have e6 : t2S x 6 = ![-(x.a - x.p), x.q - x.b, x.r - x.c] :=
    vec_eq3 (by simp [t2S]) (by simp [t2S]) (by simp [t2S])
  have e6' : t2R x 6 = ![x.a + x.c - 1, x.b, 0] := by simp [t2R]
  rw [eA, eA'] at hA
  rw [e6, e6'] at hL8
  refine plane_z hs h01 h02 h12 hpd hx.hp hx.hW (by linear_combination hΔ) hx.hac hx.hb.le
    (by linarith [hx.hcr]) (by linarith [hx.hbq]) ?_ hA hL8
  linarith [hx.hAW]

/-- **The T2 certificate** (s596).  Rows as hypotheses, L5 / L8 by the `Γ46` split; the cell
disjunction is `CellA5 ∨ CellA8 ∨ ∃ lam, CertOK`. -/
theorem t2_certificate (x : Sh) (hx : T2F x) (hs : ∀ i j, G i j = G j i) (h01 : G 0 1 ≤ 0)
    (h02 : G 0 2 ≤ 0) (h12 : G 1 2 ≤ 0) (hpd : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < pr G w w)
    (hrow : ∀ i, i ≠ 5 → i ≠ 6 → 0 ≤ pr G (t2S x i) (t2R x i))
    (hL5 : gam x ≤ 0 → 0 ≤ pr G (t2S x 5) (t2R x 5))
    (hL8 : 0 < gam x → 0 ≤ pr G (t2S x 6) (t2R x 6))
    (hcell : CellA5 x ∨ CellA8 x ∨ ∃ lam, CertOK x lam) : False := by
  rcases hcell with h | h | ⟨lam, h⟩
  · exact cellA5_false x hx hs h01 h02 h12 hpd (hrow 0 (by decide) (by decide)) (hL5 h.1) h
  · exact cellA8_false x hx hs h01 h02 h12 hpd (hrow 0 (by decide) (by decide)) (hL8 h.1) h
  · exact t2_close x hs h01 h02 h12 hpd hrow hL5 hL8 lam h

/-- **Y-frame form** of `t2_certificate`: rows exactly as in `OffBandFreeRows.t2_rows` /
`OffBandT2Rows` (frame `x1 = 0, x0 = E0, x2 = E1, x6 = E2`). -/
theorem t2_certificate_Y {Y : Fin 7 → Fin 3 → ℝ} {p q r a b c d e f : ℝ}
    (hY0 : Y 0 = ![1, 0, 0]) (hY2 : Y 2 = ![0, 1, 0]) (hY6 : Y 6 = ![0, 0, 1])
    (hY3 : Y 3 = ![p, q, r]) (hY4 : Y 4 = ![a, b, c]) (hY5 : Y 5 = ![d, e, f])
    (hx : T2F ⟨p, q, r, a, b, c, d, e, f⟩)
    (hs : ∀ i j, G i j = G j i) (h01 : G 0 1 ≤ 0) (h02 : G 0 2 ≤ 0) (h12 : G 1 2 ≤ 0)
    (hpd : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < pr G w w)
    (hA : 0 ≤ pr G (Y 0 - Y 2) (rA Y)) (hD1 : 0 ≤ pr G (Y 0 - Y 4) (Y 6 - Y 3))
    (hD4 : 0 ≤ pr G (Y 0 - Y 5) (Y 2 - Y 3)) (hM4 : 0 ≤ pr G (Y 0 - Y 4) (rA Y))
    (hL2 : 0 ≤ pr G (Y 3 - Y 5) ![d + e - 1, 0, f])
    (hL5 : gam ⟨p, q, r, a, b, c, d, e, f⟩ ≤ 0 →
      0 ≤ pr G (Y 3 - Y 4) ![d * r - f * p, e * r - f * q + f - r, 0])
    (hL8 : 0 < gam ⟨p, q, r, a, b, c, d, e, f⟩ → 0 ≤ pr G (Y 3 - Y 4) ![a + c - 1, b, 0])
    (hP4 : 0 ≤ pr G (Y 2 - Y 5) (Y 3 - Y 4))
    (hcell : CellA5 ⟨p, q, r, a, b, c, d, e, f⟩ ∨ CellA8 ⟨p, q, r, a, b, c, d, e, f⟩ ∨
      ∃ lam, CertOK ⟨p, q, r, a, b, c, d, e, f⟩ lam) : False := by
  have e02 : Y 0 - Y 2 = ![1, -1, 0] := by rw [hY0, hY2]; funext k; fin_cases k <;> simp
  have e04 : Y 0 - Y 4 = ![1 - a, -b, -c] := by rw [hY0, hY4]; funext k; fin_cases k <;> simp
  have e05 : Y 0 - Y 5 = ![1 - d, -e, -f] := by rw [hY0, hY5]; funext k; fin_cases k <;> simp
  have e63 : Y 6 - Y 3 = ![-p, -q, 1 - r] := by rw [hY6, hY3]; funext k; fin_cases k <;> simp
  have e23 : Y 2 - Y 3 = ![-p, 1 - q, -r] := by rw [hY2, hY3]; funext k; fin_cases k <;> simp
  have e35 : Y 3 - Y 5 = ![p - d, q - e, r - f] := by rw [hY3, hY5]; funext k; fin_cases k <;> simp
  have e34 : Y 3 - Y 4 = ![p - a, q - b, r - c] := by rw [hY3, hY4]; funext k; fin_cases k <;> simp
  have e25 : Y 2 - Y 5 = ![-d, 1 - e, -f] := by rw [hY2, hY5]; funext k; fin_cases k <;> simp
  have eA : rA Y = ![p, q + r - 1, 0] := by
    funext k; fin_cases k <;> simp [rA, hY3]
  rw [e02, eA] at hA
  rw [e04, e63] at hD1
  rw [e05, e23] at hD4
  rw [e04, eA] at hM4
  rw [e35] at hL2
  rw [e34] at hL5 hL8
  rw [e25, e34] at hP4
  refine t2_certificate _ hx hs h01 h02 h12 hpd (fun i h5 h6 => ?_) (by simpa [t2S, t2R] using hL5)
    (by simpa [t2S, t2R] using hL8) hcell
  fin_cases i
  · simpa [t2S, t2R] using hA
  · simpa [t2S, t2R] using hD1
  · simpa [t2S, t2R] using hD4
  · simpa [t2S, t2R] using hM4
  · simpa [t2S, t2R] using hL2
  · exact absurd rfl h5
  · exact absurd rfl h6
  · simpa [t2S, t2R] using hP4

end Minimality.OffBandT2Cert
