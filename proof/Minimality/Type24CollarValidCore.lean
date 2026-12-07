/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24CollarWireG1

@[expose] public section

/-!
# Collar pivot validity from shape facts (`Type24CollarValidCore`)

`validFA_core`, `validFD_core`, `validG_core`, `validJ_core`, `validK_core`: `PivValid` of the five
collar pivots over the explicit collar point `collarPt a3 b3 c3 a4 b4 c4 s t`, from the named polynomial
facts of the collar (brackets `h0123` = `0 < c3`, ..., `g1 g3 g5 mg6 PhiA PhiB ha3Z`).  Strictness: the
G pivot needs `g1s : 0 < g1poly`, FA needs `PhiBs`, J needs `PhiAs`, `PhiBs` (a literal equals the fact
itself); FD and K use the non-strict `g1`, `PhiA`.
-/

set_option maxHeartbeats 4000000
namespace Minimality.T24.CollarValid
open Minimality Minimality.RimCell Minimality.CoverOB1.K836Cell Minimality.T24.CollarI1
open Minimality.T24.TailS0S60 Minimality.T24.CollarWire Minimality.T24.CollarA2T Minimality.T24.TailCover
open scoped RealInnerProductSpace

def dotV (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- tie direction `(g22 - g12) n1 + (g11 - g12) n2` -/
noncomputable def vq (n1 n2 : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (dotV n2 n2 - dotV n1 n2) • n1 + (dotV n1 n1 - dotV n1 n2) • n2

theorem det_dot (e1 e2 q : Fin 3 → ℝ) :
    (Matrix.of ![e1, e2, q]).det = dotV (crossV e1 e2) q := by
  simp [crossV, dotV, Matrix.det_fin_three, Matrix.vecHead, Matrix.vecTail]; ring

theorem gram_pos (n1 n2 : Fin 3 → ℝ) (hr : crossV n1 n2 ≠ 0) :
    0 < dotV n1 n1 * dotV n2 n2 - dotV n1 n2 ^ 2 := by
  have h : dotV n1 n1 * dotV n2 n2 - dotV n1 n2 ^ 2 =
      crossV n1 n2 0 ^ 2 + crossV n1 n2 1 ^ 2 + crossV n1 n2 2 ^ 2 := by
    simp [crossV, dotV]; ring
  rw [h]
  by_contra hn
  apply hr
  have h0 : crossV n1 n2 0 = 0 := by nlinarith [sq_nonneg (crossV n1 n2 0), sq_nonneg (crossV n1 n2 1), sq_nonneg (crossV n1 n2 2)]
  have h1 : crossV n1 n2 1 = 0 := by nlinarith [sq_nonneg (crossV n1 n2 0), sq_nonneg (crossV n1 n2 1), sq_nonneg (crossV n1 n2 2)]
  have h2 : crossV n1 n2 2 = 0 := by nlinarith [sq_nonneg (crossV n1 n2 0), sq_nonneg (crossV n1 n2 1), sq_nonneg (crossV n1 n2 2)]
  ext i; fin_cases i <;> assumption

/-- a tie whose plane normal is `c * n1` gets a strictly positive value on `vq n1 n2` -/
theorem tie_pos1 {e1 e2 n1 n2 : Fin 3 → ℝ} {c : ℝ} (hc : 0 < c) (hcr : crossV e1 e2 = c • n1)
    (hr : crossV n1 n2 ≠ 0) : 0 < (Matrix.of ![e1, e2, vq n1 n2]).det := by
  have hg := gram_pos n1 n2 hr
  rw [det_dot, hcr]
  have : dotV (c • n1) (vq n1 n2) = c * (dotV n1 n1 * dotV n2 n2 - dotV n1 n2 ^ 2) := by
    simp [dotV, vq]; ring
  rw [this]; exact mul_pos hc hg

theorem tie_pos2 {e1 e2 n1 n2 : Fin 3 → ℝ} {c : ℝ} (hc : 0 < c) (hcr : crossV e1 e2 = c • n2)
    (hr : crossV n1 n2 ≠ 0) : 0 < (Matrix.of ![e1, e2, vq n1 n2]).det := by
  have hg := gram_pos n1 n2 hr
  rw [det_dot, hcr]
  have : dotV (c • n2) (vq n1 n2) = c * (dotV n1 n1 * dotV n2 n2 - dotV n1 n2 ^ 2) := by
    simp [dotV, vq]; ring
  rw [this]; exact mul_pos hc hg

theorem ne_zero_of_det_pos {e1 e2 r : Fin 3 → ℝ} (h : 0 < (Matrix.of ![e1, e2, r]).det) : r ≠ 0 := by
  rintro rfl
  simp [Matrix.det_fin_three] at h

private theorem det_lin {k : ℕ} (Y : Fin 7 → Fin 3 → ℝ) (c : ZMod k → Fin 7)
    (p : ZMod k × Fin 7) (w1 w2 : Fin 3 → ℝ) (a : ℝ) :
    (Matrix.of ![Y (c (p.1 + 1)) - Y (c p.1), Y p.2 - Y (c p.1), w1 + a • w2]).det =
      (Matrix.of ![Y (c (p.1 + 1)) - Y (c p.1), Y p.2 - Y (c p.1), w1]).det +
        a * (Matrix.of ![Y (c (p.1 + 1)) - Y (c p.1), Y p.2 - Y (c p.1), w2]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem om_lin {k : ℕ} (Y : Fin 7 → Fin 3 → ℝ) (c : ZMod k → Fin 7)
    (j : ZMod k) (w1 w2 : Fin 3 → ℝ) (a : ℝ) :
    omega (w1 + a • w2) (Y (c (j + 1)) - Y (c j)) (Y (c (j + 2)) - Y (c j)) =
      omega w1 (Y (c (j + 1)) - Y (c j)) (Y (c (j + 2)) - Y (c j)) +
        a * omega w2 (Y (c (j + 1)) - Y (c j)) (Y (c (j + 2)) - Y (c j)) := by
  simp only [omega, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- generic assembly: non-strict literals at `ρ, σ` plus strict ones on the ties at `v, w` -/
theorem pivValid_mk {k : ℕ} [NeZero k] (Y : Fin 7 → Fin 3 → ℝ) (cyc : ZMod k → Fin 7)
    (ρ σ v w : Fin 3 → ℝ)
    (hne : ∃ i : ZMod k, ∃ u : Fin 7, u ≠ cyc i ∧ u ≠ cyc (i + 1))
    (h1 : ∀ i u, u ≠ cyc i → u ≠ cyc (i + 1) →
      0 ≤ (Matrix.of ![Y (cyc (i + 1)) - Y (cyc i), Y u - Y (cyc i), ρ]).det)
    (h2 : ∀ i, 0 ≤ omega σ (Y (cyc (i + 1)) - Y (cyc i)) (Y (cyc (i + 2)) - Y (cyc i)))
    (h3 : ∀ i u, u ≠ cyc i → u ≠ cyc (i + 1) →
      (Matrix.of ![Y (cyc (i + 1)) - Y (cyc i), Y u - Y (cyc i), ρ]).det = 0 →
      0 < (Matrix.of ![Y (cyc (i + 1)) - Y (cyc i), Y u - Y (cyc i), v]).det)
    (h4 : ∀ i, omega σ (Y (cyc (i + 1)) - Y (cyc i)) (Y (cyc (i + 2)) - Y (cyc i)) = 0 →
      0 < omega w (Y (cyc (i + 1)) - Y (cyc i)) (Y (cyc (i + 2)) - Y (cyc i))) :
    ∃ q s0, PivValid Y cyc ρ σ q s0 := by
  classical
  have hS : ((Finset.univ : Finset (ZMod k × Fin 7)).filter
      fun p => p.2 ≠ cyc p.1 ∧ p.2 ≠ cyc (p.1 + 1)).Nonempty := by
    obtain ⟨i, u, hu0, hu1⟩ := hne
    exact ⟨(i, u), by simp [hu0, hu1]⟩
  let fq : ZMod k × Fin 7 → (Fin 3 → ℝ) → ℝ := fun p q =>
    (Matrix.of ![Y (cyc (p.1 + 1)) - Y (cyc p.1), Y p.2 - Y (cyc p.1), q]).det
  let fs : ZMod k → (Fin 3 → ℝ) → ℝ := fun j q =>
    omega q (Y (cyc (j + 1)) - Y (cyc j)) (Y (cyc (j + 2)) - Y (cyc j))
  have hP := strictPerturb_pos _ hS fq (fun p w1 w2 c => det_lin Y cyc p w1 w2 c) ρ v
    (fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact h1 p.1 p.2 hp.1 hp.2)
    (fun p hp hz => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact h3 p.1 p.2 hp.1 hp.2 hz)
  have hSn : (Finset.univ : Finset (ZMod k)).Nonempty := ⟨0, Finset.mem_univ _⟩
  have hQ := strictPerturb_pos _ hSn fs (fun j w1 w2 c => om_lin Y cyc j w1 w2 c) σ w
    (fun j _ => h2 j) (fun j _ hz => h4 j hz)
  refine ⟨strictPerturb _ hS fq ρ v, strictPerturb _ hSn fs σ w, h1, ?_, h2, ?_⟩
  · intro i u hu0 hu1
    exact hP (i, u) (by simp [hu0, hu1])
  · intro i
    exact hQ i (Finset.mem_univ _)


variable (a3 b3 c3 a4 b4 c4 s t : ℝ)
local notation "YP" => collarPt a3 b3 c3 a4 b4 c4 s t
theorem cp0 : YP 0 = ![1, 0, 0] := rfl
theorem cp1 : YP 1 = ![0, 0, 0] := rfl
theorem cp2 : YP 2 = ![0, 1, 0] := rfl
theorem cp3 : YP 3 = ![a3, b3, c3] := rfl
theorem cp4 : YP 4 = ![a4, b4, c4] := rfl
theorem cp6 : YP 6 = ![0, 0, 1] := rfl
theorem cp5 : YP 5 = ![1 + ((a3 - 1) - s * (a4 - 1)) / t, (b3 - s * b4) / t, (c3 - s * c4) / t] := by
  ext k; fin_cases k <;> simp [collarPt]
include a3 b3 c3 a4 b4 c4 s t
theorem dFAr05w2 (h0253 : 0 < a3*c4*s - a4*c3*s + b3*c4*s - b4*c3*s + c3*s - c4*s) (h0256 : 0 < a3 - a4*s + b3 - b4*s + c3 - c4*s + s - 1) (hb3m1 : 0 < b3 - 1) :
    0 < a3*b3 + a3*c4*s - a3 - a4*b3*s - a4*c3*s + a4*s + b3^2 - b3*b4*s + b3*c3 + b3*s - 2*b3 - b4*c3*s + b4*s + c3*s - c3 - s + 1 := by
  linarith [h0253, (mul_pos hb3m1 h0256)]

theorem dFAr53w1 (h0163 : 0 < b3) (h0164 : 0 < b4) (hs : 0 < s) (htm1 : 0 < t - 1) (hb3c3m1 : 0 < b3 + c3 - 1) (PhiB : 0 ≤ a3*b3*b4 + a3*b3*c4 - a3*b4 - a4*b3^2 - a4*b3*c3 + a4*b3 + b3^2 - b3*b4 + b3*c3 - b3 - b4*c3 + b4) :
    0 < a3*b3*b4*s + a3*b3*c4*s - a3*b4*s - a4*b3^2*s - a4*b3*c3*s + a4*b3*s + b3^2*s + b3^2*t - b3^2 + b3*c3*s + b3*c3*t - b3*c3 - b3*s - b3*t + b3 := by
  linarith [(mul_nonneg hs.le PhiB), (mul_pos (mul_pos htm1 hb3c3m1) h0163), (mul_pos (mul_pos hs hb3c3m1) h0164)]

theorem dFDr23w1 (h1264 : 0 < a4) (hc4m1 : 0 < c4 - 1) :
    0 < a4 + c4 - 1 := by
  linarith [h1264, hc4m1]

theorem dFDr23w4 (h0123 : 0 < c3) (h0124 : 0 < c4) (h0462 : 0 < a4 + b4 + c4 - 1) (g1 : 0 ≤ -a3*b4 + a4*b3 - a4 + b3*c4 - b3 - b4*c3 - c4 + 1) :
    0 < -a3*b4*c4 + a4*b3*c4 + a4*c3 - a4*c4 + b3*c4^2 - b3*c4 - b4*c3*c4 + b4*c3 + c3*c4 - c3 - c4^2 + c4 := by
  linarith [(mul_pos h0123 h0462), (mul_nonneg h0124.le g1)]

theorem dFDr23w5 (h0124 : 0 < c4) (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (g3 : 0 < a3*b4*s - a3*c4*t + a3*c4 + a3*t - a3 - a4*b3*s + a4*c3*t - a4*c3 + a4*s - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 + b4*c3*s + b4*c3*t - b4*c3 + c4*s + c4*t - c4 - s - t + 1) (htm1 : 0 < t - 1) (hc4m1 : 0 < c4 - 1) :
    0 < a3*b4*c4*s - a4*b3*c4*s + a4*c3*t - a4*c3 + a4*c4*s - b3*c4^2*s + b3*c4*s + b4*c3*c4*s + b4*c3*t - b4*c3 + c3*c4*t - c3*c4 - c3*t + c3 + c4^2*s - c4*s := by
  linarith [(mul_pos h0124 g3), (mul_pos (mul_pos htm1 hc4m1) h0254)]

theorem dFDr23w6 (h2360 : 0 < a3 + b3 + c3 - 1) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (hc4m1 : 0 < c4 - 1) :
    0 < -a3*b4 + a4*b3 + a4*c3 - a4 + b3*c4 - b3 + c3*c4 - c3 - c4 + 1 := by
  linarith [h2364, (mul_pos hc4m1 h2360)]

theorem dFDr34w1 (h0124 : 0 < c4) (h0341 : 0 < b3*c4 - b4*c3) (h3461 : 0 < -a3*b4 + a4*b3) (hc4m1 : 0 < c4 - 1) :
    0 < -a3*b4*c4 + a4*b3*c4 + b3*c4^2 - b3*c4 - b4*c3*c4 + b4*c3 := by
  linarith [(mul_pos h0124 h3461), (mul_pos hc4m1 h0341)]

theorem dU2 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (g3 : 0 < a3*b4*s - a3*c4*t + a3*c4 + a3*t - a3 - a4*b3*s + a4*c3*t - a4*c3 + a4*s - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 + b4*c3*s + b4*c3*t - b4*c3 + c4*s + c4*t - c4 - s - t + 1) (htm1 : 0 < t - 1) :
    0 < a3*b4*s + a3*t - a3 - a4*b3*s + a4*s - b3*c4*s + b3*s + b3*t - b3 + b4*c3*s + c3*t - c3 + c4*s - s - t + 1 := by
  linarith [g3, (mul_pos htm1 h0254)]

theorem dGr05w2 (g3 : 0 < a3*b4*s - a3*c4*t + a3*c4 + a3*t - a3 - a4*b3*s + a4*c3*t - a4*c3 + a4*s - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 + b4*c3*s + b4*c3*t - b4*c3 + c4*s + c4*t - c4 - s - t + 1) (mg6 : 0 < -a3*b4*s + a3*b4 + a3*c4*t - a3*t + a4*b3*s - a4*b3 - a4*c3*t + a4*t + b3*c4*s + b3*c4*t - b3*c4 - b3*s - b3*t + b3 - b4*c3*s - b4*c3*t + b4*c3 + b4*s + b4*t - b4) (ht : 0 < t) (htm1 : 0 < t - 1) (hstm1 : 0 < s + t - 1) :
    0 < a3*b4 - a4*b3 + a4*t - b3*c4 + b3 + b4*c3 + b4*t - b4 + c4*t - t := by
  have h : 0 < (a3*b4 - a4*b3 + a4*t - b3*c4 + b3 + b4*c3 + b4*t - b4 + c4*t - t) * ((s + t - 1)) := by
    linarith [(mul_pos ht g3), (mul_pos htm1 mg6)]
  exact (mul_pos_iff_of_pos_right hstm1).mp h

theorem dJr01w4 (h0462 : 0 < a4 + b4 + c4 - 1) (ha3Z : 0 < a3*b4 + a3*c4 - a4*b3 - a4*c3 + b3 - b4 + c3 - c4) :
    0 < a3*b4 + a3*c4 - a4*b3 - a4*c3 + a4 + b3 + c3 - 1 := by
  linarith [h0462, ha3Z]

theorem dJU5 (h0124 : 0 < c4) (h0125 : 0 < c3 - c4*s) (h0462 : 0 < a4 + b4 + c4 - 1) (PhiA : 0 ≤ -a3*b4*c3 - a3*c3*c4 + a3*c4 + a4*b3*c3 + a4*c3^2 - a4*c3 - b3*c3 + b3*c4 - c3^2 + c3*c4 + c3 - c4) (ha3Z : 0 < a3*b4 + a3*c4 - a4*b3 - a4*c3 + b3 - b4 + c3 - c4) :
    0 < -a3*b4*s - a3*c4*s + a3 + a4*b3*s + a4*c3*s - a4*s - b3*s + b3 - c3*s + c3 + s - 1 := by
  have h : 0 < (-a3*b4*s - a3*c4*s + a3 + a4*b3*s + a4*c3*s - a4*s - b3*s + b3 - c3*s + c3 + s - 1) * ((c4)) := by
    linarith [(mul_pos h0462 h0125), (mul_pos ha3Z h0125), PhiA]
  exact (mul_pos_iff_of_pos_right h0124).mp h

theorem dJr12w4 (h0124 : 0 < c4) (h1263 : 0 < a3) (h1264 : 0 < a4) (PhiA : 0 ≤ -a3*b4*c3 - a3*c3*c4 + a3*c4 + a4*b3*c3 + a4*c3^2 - a4*c3 - b3*c3 + b3*c4 - c3^2 + c3*c4 + c3 - c4) (ha3Z : 0 < a3*b4 + a3*c4 - a4*b3 - a4*c3 + b3 - b4 + c3 - c4) :
    0 < a3^2*b4*c4 + a3^2*c4^2 - a3*a4*b3*c4 - a3*a4*b4*c3 - 2*a3*a4*c3*c4 + a3*a4*c4 + a3*b3*c4 - a3*b4*c4 + a3*c3*c4 - a3*c4^2 + a4^2*b3*c3 + a4^2*c3^2 - a4^2*c3 - a4*b3*c3 + a4*b3*c4 - a4*c3^2 + a4*c3*c4 + a4*c3 - a4*c4 := by
  linarith [(mul_nonneg h1264.le PhiA), (mul_pos (mul_pos h0124 h1263) ha3Z)]

theorem dJr12w5 (h0125 : 0 < c3 - c4*s) (h1263 : 0 < a3) (h1265 : 0 < a3 - a4*s + s + t - 1) (PhiA : 0 ≤ -a3*b4*c3 - a3*c3*c4 + a3*c4 + a4*b3*c3 + a4*c3^2 - a4*c3 - b3*c3 + b3*c4 - c3^2 + c3*c4 + c3 - c4) (ha3Z : 0 < a3*b4 + a3*c4 - a4*b3 - a4*c3 + b3 - b4 + c3 - c4) :
    0 < -a3^2*b4*c4*s - a3^2*c4^2*s + a3^2*c4 + a3*a4*b3*c4*s + a3*a4*b4*c3*s + 2*a3*a4*c3*c4*s - a3*a4*c3 - a3*a4*c4*s - a3*b3*c4*s + a3*b3*c4 - a3*b4*c3*s - a3*b4*c3*t + a3*b4*c4*s - 2*a3*c3*c4*s - a3*c3*c4*t + a3*c3*c4 + a3*c3 + a3*c4^2*s + a3*c4*s + a3*c4*t - 2*a3*c4 - a4^2*b3*c3*s - a4^2*c3^2*s + a4^2*c3*s + 2*a4*b3*c3*s + a4*b3*c3*t - a4*b3*c3 - a4*b3*c4*s + 2*a4*c3^2*s + a4*c3^2*t - a4*c3^2 - a4*c3*c4*s - 2*a4*c3*s - a4*c3*t + a4*c3 + a4*c4*s - b3*c3*s - b3*c3*t + b3*c3 + b3*c4*s + b3*c4*t - b3*c4 - c3^2*s - c3^2*t + c3^2 + c3*c4*s + c3*c4*t - c3*c4 + c3*s + c3*t - c3 - c4*s - c4*t + c4 := by
  linarith [(mul_nonneg h1265.le PhiA), (mul_pos (mul_pos h0125 h1263) ha3Z)]

theorem dKr04w1 (h0164 : 0 < b4) (h0341 : 0 < b3*c4 - b4*c3) :
    0 < b3*c4 - b4*c3 + b4 := by
  linarith [h0164, h0341]

theorem dKs625 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (g3 : 0 < a3*b4*s - a3*c4*t + a3*c4 + a3*t - a3 - a4*b3*s + a4*c3*t - a4*c3 + a4*s - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 + b4*c3*s + b4*c3*t - b4*c3 + c4*s + c4*t - c4 - s - t + 1) (mg6 : 0 < -a3*b4*s + a3*b4 + a3*c4*t - a3*t + a4*b3*s - a4*b3 - a4*c3*t + a4*t + b3*c4*s + b3*c4*t - b3*c4 - b3*s - b3*t + b3 - b4*c3*s - b4*c3*t + b4*c3 + b4*s + b4*t - b4) (ht : 0 < t) (htm1 : 0 < t - 1) (hstm1 : 0 < s + t - 1) :
    0 < a3*b4 + a3*c4 - a4*b3 - a4*c3 + a4*t + b3 + b4*t - b4 + c3 + c4*t - c4 - t := by
  linarith [h0254, (dGr05w2 a3 b3 c3 a4 b4 c4 s t g3 mg6 ht htm1 hstm1)]

theorem dKr04w2 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h0462 : 0 < a4 + b4 + c4 - 1) :
    0 < a3*c4 - a4*c3 + a4 + b3*c4 - b4*c3 + b4 + c3 - 1 := by
  linarith [h0254, h0462]

theorem dKr25w1 (h2356 : 0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1) (h2360 : 0 < a3 + b3 + c3 - 1) (h2361 : 0 < a3) (g5 : 0 < a3*c4*s - a3 - a4*c3*s + a4*s + b3*c4*s - b3 - b4*c3*s + b4*s + c3*s - c3 - s + 1) (hc3m1 : 0 < c3 - 1) :
    0 < a3*c4*s - a3 - a4*c3*s + a4*s + c3*s + c3*t - c3 - s - t + 1 := by
  have h : 0 < (a3*c4*s - a3 - a4*c3*s + a4*s + c3*s + c3*t - c3 - s - t + 1) * ((a3 + b3 + c3 - 1)) := by
    linarith [(mul_pos hc3m1 h2356), (mul_pos g5 h2361)]
  exact (mul_pos_iff_of_pos_right h2360).mp h

theorem dKr25w4 (h2356 : 0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1) (mg6 : 0 < -a3*b4*s + a3*b4 + a3*c4*t - a3*t + a4*b3*s - a4*b3 - a4*c3*t + a4*t + b3*c4*s + b3*c4*t - b3*c4 - b3*s - b3*t + b3 - b4*c3*s - b4*c3*t + b4*c3 + b4*s + b4*t - b4) :
    0 < a3*b4 + a3*c4*s + a3*c4*t - a3 - a4*b3 - a4*c3*s - a4*c3*t + a4*s + a4*t + b3*c4*s + b3*c4*t - b3*c4 - b4*c3*s - b4*c3*t + b4*c3 + b4*s + b4*t - b4 + c3*s + c3*t - c3 - s - t + 1 := by
  linarith [h2356, mg6]

theorem dab (h0163 : 0 < b3) (h1263 : 0 < a3) :
    0 < a3 + b3 := by
  linarith [h0163, h1263]

theorem dR1 (h0123 : 0 < c3) (h0125 : 0 < c3 - c4*s) (h0163 : 0 < b3) (h0351 : 0 < b3*c4*s - b4*c3*s) (h1263 : 0 < a3) (hs : 0 < s) (hc3m1 : 0 < c3 - 1) (hb3c3m1 : 0 < b3 + c3 - 1) (PhiA : 0 ≤ -a3*b4*c3 - a3*c3*c4 + a3*c4 + a4*b3*c3 + a4*c3^2 - a4*c3 - b3*c3 + b3*c4 - c3^2 + c3*c4 + c3 - c4) :
    0 < -a3*b4*s + a4*b3*s - b3*s + b3 := by
  have h : 0 < (-a3*b4*s + a4*b3*s - b3*s + b3) * ((c3) * (b3 + c3 - 1)) := by
    linarith [(mul_nonneg (mul_pos hs h0163).le PhiA), (mul_pos (mul_pos h0125 h0163) hb3c3m1), (mul_pos (mul_pos h0351 h1263) hc3m1)]
  exact (mul_pos_iff_of_pos_right (mul_pos h0123 hb3c3m1)).mp h

theorem dKr50w1 (h0123 : 0 < c3) (h0125 : 0 < c3 - c4*s) (h0163 : 0 < b3) (h0351 : 0 < b3*c4*s - b4*c3*s) (h1263 : 0 < a3) (g5 : 0 < a3*c4*s - a3 - a4*c3*s + a4*s + b3*c4*s - b3 - b4*c3*s + b4*s + c3*s - c3 - s + 1) (hs : 0 < s) (hc3m1 : 0 < c3 - 1) (hb3c3m1 : 0 < b3 + c3 - 1) (PhiA : 0 ≤ -a3*b4*c3 - a3*c3*c4 + a3*c4 + a4*b3*c3 + a4*c3^2 - a4*c3 - b3*c3 + b3*c4 - c3^2 + c3*c4 + c3 - c4) :
    0 < b3*c4*s - b3 - b4*c3*s + b4*s := by
  have h : 0 < (b3*c4*s - b3 - b4*c3*s + b4*s) * ((s) * (a3 + b3)) := by
    linarith [(mul_pos (mul_pos hs h0163) g5), (mul_pos (mul_pos hs hc3m1) (dR1 a3 b3 c3 a4 b4 c4 s t h0123 h0125 h0163 h0351 h1263 hs hc3m1 hb3c3m1 PhiA))]
  exact (mul_pos_iff_of_pos_right (mul_pos hs (dab a3 b3 c3 a4 b4 c4 s t h0163 h1263))).mp h

theorem dU7 (h0251 : 0 < c3 - c4*s) (h0451 : 0 < b3*c4 - b4*c3) (h0456 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (g3 : 0 < a3*b4*s - a3*c4*t + a3*c4 + a3*t - a3 - a4*b3*s + a4*c3*t - a4*c3 + a4*s - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 + b4*c3*s + b4*c3*t - b4*c3 + c4*s + c4*t - c4 - s - t + 1) (mg6 : 0 < -a3*b4*s + a3*b4 + a3*c4*t - a3*t + a4*b3*s - a4*b3 - a4*c3*t + a4*t + b3*c4*s + b3*c4*t - b3*c4 - b3*s - b3*t + b3 - b4*c3*s - b4*c3*t + b4*c3 + b4*s + b4*t - b4) (hs : 0 < s) (ht : 0 < t) (htm1 : 0 < t - 1) (hstm1 : 0 < s + t - 1) :
    0 < a3*b3*b4*c4*s - a3*b4^2*c3*s - a3*b4*c3*t + a3*b4*c3 + a3*b4*c4*s*t - a3*b4*c4*s - a4*b3^2*c4*s + a4*b3*b4*c3*s + a4*b3*c3*t - a4*b3*c3 + a4*b3*c4*s - a4*b4*c3*s*t - b3^2*c4^2*s + b3^2*c4*s + 2*b3*b4*c3*c4*s - b3*b4*c3*s + b3*b4*c4*s*t - b3*b4*c4*s + b3*c3*c4*t - b3*c3*c4 - b3*c3*t + b3*c3 + b3*c4^2*s - b3*c4*s - b4^2*c3^2*s - b4^2*c3*s*t + b4^2*c3*s - b4*c3^2*t + b4*c3^2 - b4*c3*c4*s + b4*c3*s*t + b4*c3*t - b4*c3 - b4*c4*s*t + b4*c4*s := by
  have h : 0 < (a3*b3*b4*c4*s - a3*b4^2*c3*s - a3*b4*c3*t + a3*b4*c3 + a3*b4*c4*s*t - a3*b4*c4*s - a4*b3^2*c4*s + a4*b3*b4*c3*s + a4*b3*c3*t - a4*b3*c3 + a4*b3*c4*s - a4*b4*c3*s*t - b3^2*c4^2*s + b3^2*c4*s + 2*b3*b4*c3*c4*s - b3*b4*c3*s + b3*b4*c4*s*t - b3*b4*c4*s + b3*c3*c4*t - b3*c3*c4 - b3*c3*t + b3*c3 + b3*c4^2*s - b3*c4*s - b4^2*c3^2*s - b4^2*c3*s*t + b4^2*c3*s - b4*c3^2*t + b4*c3^2 - b4*c3*c4*s + b4*c3*s*t + b4*c3*t - b4*c3 - b4*c4*s*t + b4*c4*s) * ((s + t - 1)) := by
    linarith [(mul_pos (mul_pos (mul_pos hstm1 htm1) h0251) h0456), (mul_pos (mul_pos (mul_pos hs h0451) ht) g3), (mul_pos (mul_pos (mul_pos hs h0451) htm1) mg6)]
  exact (mul_pos_iff_of_pos_right hstm1).mp h

theorem dU10 (h0456 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (h2356 : 0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1) (h2361 : 0 < a3) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (h3461 : 0 < -a3*b4 + a4*b3) (g1 : 0 ≤ -a3*b4 + a4*b3 - a4 + b3*c4 - b3 - b4*c3 - c4 + 1) (g3 : 0 < a3*b4*s - a3*c4*t + a3*c4 + a3*t - a3 - a4*b3*s + a4*c3*t - a4*c3 + a4*s - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 + b4*c3*s + b4*c3*t - b4*c3 + c4*s + c4*t - c4 - s - t + 1) :
    0 < -a3^2*b4^2*s - a3^2*b4*t + a3^2*b4 + 2*a3*a4*b3*b4*s + a3*a4*b3*t - a3*a4*b3 - a3*a4*b4*s + a3*b3*b4*c4*s - 2*a3*b3*b4*s - a3*b3*b4*t + a3*b3*b4 + a3*b3*c4*t - a3*b3*c4 - a3*b3*t + a3*b3 - a3*b4^2*c3*s - a3*b4*c3*t + a3*b4*c3 - a3*b4*c4*s + a3*b4*s + a3*b4*t - a3*b4 - a4^2*b3^2*s + a4^2*b3*s - a4*b3^2*c4*s + 2*a4*b3^2*s + a4*b3^2*t - a4*b3^2 + a4*b3*b4*c3*s + a4*b3*c4*s - 2*a4*b3*s - a4*b3*t + a4*b3 + b3^2*c4*s + b3^2*c4*t - b3^2*c4 - b3^2*s - b3^2*t + b3^2 - b3*b4*c3*s - b3*b4*c3*t + b3*b4*c3 - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 := by
  have h : 0 < (-a3^2*b4^2*s - a3^2*b4*t + a3^2*b4 + 2*a3*a4*b3*b4*s + a3*a4*b3*t - a3*a4*b3 - a3*a4*b4*s + a3*b3*b4*c4*s - 2*a3*b3*b4*s - a3*b3*b4*t + a3*b3*b4 + a3*b3*c4*t - a3*b3*c4 - a3*b3*t + a3*b3 - a3*b4^2*c3*s - a3*b4*c3*t + a3*b4*c3 - a3*b4*c4*s + a3*b4*s + a3*b4*t - a3*b4 - a4^2*b3^2*s + a4^2*b3*s - a4*b3^2*c4*s + 2*a4*b3^2*s + a4*b3^2*t - a4*b3^2 + a4*b3*b4*c3*s + a4*b3*c4*s - 2*a4*b3*s - a4*b3*t + a4*b3 + b3^2*c4*s + b3^2*c4*t - b3^2*c4 - b3^2*s - b3^2*t + b3^2 - b3*b4*c3*s - b3*b4*c3*t + b3*b4*c3 - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3) * ((-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4)) := by
    linarith [(mul_pos (mul_pos h2361 h0456) g3), (mul_nonneg (mul_pos h3461 h2356).le g1)]
  exact (mul_pos_iff_of_pos_right h2364).mp h

theorem LFAr_051 (h0165 : 0 < b3 - b4*s) (ht : 0 < t) (hb3c3m1 : 0 < b3 + c3 - 1) :
    0 < (Matrix.of ![YP 5 - YP 0, YP 1 - YP 0, rhoFA YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (b3 + c3 - 1) * (b3 - b4*s)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) hb3c3m1) h0165) ht)
  convert key using 1
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFAr_052 (h0253 : 0 < a3*c4*s - a4*c3*s + b3*c4*s - b4*c3*s + c3*s - c4*s) (h0256 : 0 < a3 - a4*s + b3 - b4*s + c3 - c4*s + s - 1) (ht : 0 < t) (hb3m1 : 0 < b3 - 1) :
    0 < (Matrix.of ![YP 5 - YP 0, YP 2 - YP 0, rhoFA YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (a3*b3 + a3*c4*s - a3 - a4*b3*s - a4*c3*s + a4*s + b3^2 - b3*b4*s + b3*c3 + b3*s - 2*b3 - b4*c3*s + b4*s + c3*s - c3 - s + 1)) / ((t)) := (div_pos (mul_pos (by norm_num : (0:ℝ) < 1) (dFAr05w2 a3 b3 c3 a4 b4 c4 s t h0253 h0256 hb3m1)) ht)
  convert key using 1
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFAr_053 (hs : 0 < s) (ht : 0 < t) (PhiBs : 0 < a3*b3*b4 + a3*b3*c4 - a3*b4 - a4*b3^2 - a4*b3*c3 + a4*b3 + b3^2 - b3*b4 + b3*c3 - b3 - b4*c3 + b4) :
    0 < (Matrix.of ![YP 5 - YP 0, YP 3 - YP 0, rhoFA YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (s) * (a3*b3*b4 + a3*b3*c4 - a3*b4 - a4*b3^2 - a4*b3*c3 + a4*b3 + b3^2 - b3*b4 + b3*c3 - b3 - b4*c3 + b4)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) hs) PhiBs) ht)
  convert key using 1
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFAr_054 (ht : 0 < t) (PhiBs : 0 < a3*b3*b4 + a3*b3*c4 - a3*b4 - a4*b3^2 - a4*b3*c3 + a4*b3 + b3^2 - b3*b4 + b3*c3 - b3 - b4*c3 + b4) :
    0 < (Matrix.of ![YP 5 - YP 0, YP 4 - YP 0, rhoFA YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (a3*b3*b4 + a3*b3*c4 - a3*b4 - a4*b3^2 - a4*b3*c3 + a4*b3 + b3^2 - b3*b4 + b3*c3 - b3 - b4*c3 + b4)) / ((t)) := (div_pos (mul_pos (by norm_num : (0:ℝ) < 1) PhiBs) ht)
  convert key using 1
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFAr_056 (h0165 : 0 < b3 - b4*s) (h2360 : 0 < a3 + b3 + c3 - 1) (ht : 0 < t) :
    0 < (Matrix.of ![YP 5 - YP 0, YP 6 - YP 0, rhoFA YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (a3 + b3 + c3 - 1) * (b3 - b4*s)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h2360) h0165) ht)
  convert key using 1
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFAr_530 (hs : 0 < s) (ht : 0 < t) (PhiBs : 0 < a3*b3*b4 + a3*b3*c4 - a3*b4 - a4*b3^2 - a4*b3*c3 + a4*b3 + b3^2 - b3*b4 + b3*c3 - b3 - b4*c3 + b4) :
    0 < (Matrix.of ![YP 3 - YP 5, YP 0 - YP 5, rhoFA YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (s) * (a3*b3*b4 + a3*b3*c4 - a3*b4 - a4*b3^2 - a4*b3*c3 + a4*b3 + b3^2 - b3*b4 + b3*c3 - b3 - b4*c3 + b4)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) hs) PhiBs) ht)
  convert key using 1
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFAr_531 (h0163 : 0 < b3) (h0164 : 0 < b4) (hs : 0 < s) (ht : 0 < t) (htm1 : 0 < t - 1) (hb3c3m1 : 0 < b3 + c3 - 1) (PhiB : 0 ≤ a3*b3*b4 + a3*b3*c4 - a3*b4 - a4*b3^2 - a4*b3*c3 + a4*b3 + b3^2 - b3*b4 + b3*c3 - b3 - b4*c3 + b4) :
    0 < (Matrix.of ![YP 3 - YP 5, YP 1 - YP 5, rhoFA YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (a3*b3*b4*s + a3*b3*c4*s - a3*b4*s - a4*b3^2*s - a4*b3*c3*s + a4*b3*s + b3^2*s + b3^2*t - b3^2 + b3*c3*s + b3*c3*t - b3*c3 - b3*s - b3*t + b3)) / ((t)) := (div_pos (mul_pos (by norm_num : (0:ℝ) < 1) (dFAr53w1 a3 b3 c3 a4 b4 c4 s t h0163 h0164 hs htm1 hb3c3m1 PhiB)) ht)
  convert key using 1
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFAr_532 (h2356 : 0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1) (ht : 0 < t) (hb3m1 : 0 < b3 - 1) :
    0 < (Matrix.of ![YP 3 - YP 5, YP 2 - YP 5, rhoFA YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (b3 - 1) * (a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) hb3m1) h2356) ht)
  convert key using 1
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFAr_534 (ht : 0 < t) (hstm1 : 0 < s + t - 1) (PhiBs : 0 < a3*b3*b4 + a3*b3*c4 - a3*b4 - a4*b3^2 - a4*b3*c3 + a4*b3 + b3^2 - b3*b4 + b3*c3 - b3 - b4*c3 + b4) :
    0 < (Matrix.of ![YP 3 - YP 5, YP 4 - YP 5, rhoFA YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (a3*b3*b4 + a3*b3*c4 - a3*b4 - a4*b3^2 - a4*b3*c3 + a4*b3 + b3^2 - b3*b4 + b3*c3 - b3 - b4*c3 + b4) * (s + t - 1)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) PhiBs) hstm1) ht)
  convert key using 1
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFAr_536 (h0163 : 0 < b3) (h2356 : 0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1) (ht : 0 < t) :
    0 < (Matrix.of ![YP 3 - YP 5, YP 6 - YP 5, rhoFA YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (b3) * (a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0163) h2356) ht)
  convert key using 1
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFAr_360 (h0163 : 0 < b3) (h2360 : 0 < a3 + b3 + c3 - 1) (ht : 0 < t) :
    0 < (Matrix.of ![YP 6 - YP 3, YP 0 - YP 3, rhoFA YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (b3) * (a3 + b3 + c3 - 1) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0163) h2360)
  convert key using 1
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFAr_361 (h0163 : 0 < b3) (h1263 : 0 < a3) (ht : 0 < t) :
    0 < (Matrix.of ![YP 6 - YP 3, YP 1 - YP 3, rhoFA YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (a3) * (b3) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h1263) h0163)
  convert key using 1
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem ZFAr_362 (ht : 0 < t) :
    (Matrix.of ![YP 6 - YP 3, YP 2 - YP 3, rhoFA YP]).det = 0 := by
  have htn : t ≠ 0 := ht.ne'
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem PFAr_362 (ht : 0 < t) (hr : crossV (nV YP 3 6 2) (nV YP 6 0 1) ≠ 0) :
    0 < (Matrix.of ![YP 6 - YP 3, YP 2 - YP 3, vq (nV YP 3 6 2) (nV YP 6 0 1)]).det := by
  have htn : t ≠ 0 := ht.ne'
  have hc : 0 < (1 : ℝ) := (by norm_num : (0:ℝ) < 1)
  have hcr : crossV (YP 6 - YP 3) (YP 2 - YP 3) = ((1 : ℝ)) • (nV YP 3 6 2) := by
    show nV YP 3 6 2 = ((1 : ℝ)) • (nV YP 3 6 2)
    ext j; fin_cases j <;> simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;> field_simp <;> ring
  exact tie_pos1 hc hcr hr

theorem LFAr_364 (h0163 : 0 < b3) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (ht : 0 < t) :
    0 < (Matrix.of ![YP 6 - YP 3, YP 4 - YP 3, rhoFA YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (b3) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0163) h2364)
  convert key using 1
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFAr_365 (h0163 : 0 < b3) (h2356 : 0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1) (ht : 0 < t) :
    0 < (Matrix.of ![YP 6 - YP 3, YP 5 - YP 3, rhoFA YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (b3) * (a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0163) h2356) ht)
  convert key using 1
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem ZFAr_601 (ht : 0 < t) :
    (Matrix.of ![YP 0 - YP 6, YP 1 - YP 6, rhoFA YP]).det = 0 := by
  have htn : t ≠ 0 := ht.ne'
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem PFAr_601 (ht : 0 < t) (hr : crossV (nV YP 3 6 2) (nV YP 6 0 1) ≠ 0) :
    0 < (Matrix.of ![YP 0 - YP 6, YP 1 - YP 6, vq (nV YP 3 6 2) (nV YP 6 0 1)]).det := by
  have htn : t ≠ 0 := ht.ne'
  have hc : 0 < (1 : ℝ) := (by norm_num : (0:ℝ) < 1)
  have hcr : crossV (YP 0 - YP 6) (YP 1 - YP 6) = ((1 : ℝ)) • (nV YP 6 0 1) := by
    show nV YP 6 0 1 = ((1 : ℝ)) • (nV YP 6 0 1)
    ext j; fin_cases j <;> simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;> field_simp <;> ring
  exact tie_pos2 hc hcr hr

theorem LFAr_602 (h2360 : 0 < a3 + b3 + c3 - 1) (ht : 0 < t) :
    0 < (Matrix.of ![YP 0 - YP 6, YP 2 - YP 6, rhoFA YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (a3 + b3 + c3 - 1) := (mul_pos (by norm_num : (0:ℝ) < 1) h2360)
  convert key using 1
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFAr_603 (h0163 : 0 < b3) (h2360 : 0 < a3 + b3 + c3 - 1) (ht : 0 < t) :
    0 < (Matrix.of ![YP 0 - YP 6, YP 3 - YP 6, rhoFA YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (b3) * (a3 + b3 + c3 - 1) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0163) h2360)
  convert key using 1
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFAr_604 (h0164 : 0 < b4) (h2360 : 0 < a3 + b3 + c3 - 1) (ht : 0 < t) :
    0 < (Matrix.of ![YP 0 - YP 6, YP 4 - YP 6, rhoFA YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (b4) * (a3 + b3 + c3 - 1) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0164) h2360)
  convert key using 1
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFAr_605 (h0165 : 0 < b3 - b4*s) (h2360 : 0 < a3 + b3 + c3 - 1) (ht : 0 < t) :
    0 < (Matrix.of ![YP 0 - YP 6, YP 5 - YP 6, rhoFA YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (a3 + b3 + c3 - 1) * (b3 - b4*s)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h2360) h0165) ht)
  convert key using 1
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFAs_053 (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (hs : 0 < s) (ht : 0 < t) :
    0 < (Matrix.of ![YP 5 - YP 0, YP 3 - YP 0, sigFA YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (s) * (s) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) hs) hs) h0346) h0346) (mul_pos ht ht))
  convert key using 1
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFAs_536 (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (hs : 0 < s) (ht : 0 < t) :
    0 < (Matrix.of ![YP 3 - YP 5, YP 6 - YP 5, sigFA YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (s) * (s) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) hs) hs) h0346) h0346) (mul_pos ht ht))
  convert key using 1
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem ZFAs_360 (ht : 0 < t) :
    (Matrix.of ![YP 6 - YP 3, YP 0 - YP 3, sigFA YP]).det = 0 := by
  have htn : t ≠ 0 := ht.ne'
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem PFAs_360 (ht : 0 < t) (hr : crossV (nV YP 3 6 0) (nV YP 6 0 5) ≠ 0) :
    0 < (Matrix.of ![YP 6 - YP 3, YP 0 - YP 3, vq (nV YP 3 6 0) (nV YP 6 0 5)]).det := by
  have htn : t ≠ 0 := ht.ne'
  have hc : 0 < (1 : ℝ) := (by norm_num : (0:ℝ) < 1)
  have hcr : crossV (YP 6 - YP 3) (YP 0 - YP 3) = ((1 : ℝ)) • (nV YP 3 6 0) := by
    show nV YP 3 6 0 = ((1 : ℝ)) • (nV YP 3 6 0)
    ext j; fin_cases j <;> simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;> field_simp <;> ring
  exact tie_pos1 hc hcr hr

theorem ZFAs_605 (ht : 0 < t) :
    (Matrix.of ![YP 0 - YP 6, YP 5 - YP 6, sigFA YP]).det = 0 := by
  have htn : t ≠ 0 := ht.ne'
  simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem PFAs_605 (ht : 0 < t) (hr : crossV (nV YP 3 6 0) (nV YP 6 0 5) ≠ 0) :
    0 < (Matrix.of ![YP 0 - YP 6, YP 5 - YP 6, vq (nV YP 3 6 0) (nV YP 6 0 5)]).det := by
  have htn : t ≠ 0 := ht.ne'
  have hc : 0 < (1 : ℝ) := (by norm_num : (0:ℝ) < 1)
  have hcr : crossV (YP 0 - YP 6) (YP 5 - YP 6) = ((1 : ℝ)) • (nV YP 6 0 5) := by
    show nV YP 6 0 5 = ((1 : ℝ)) • (nV YP 6 0 5)
    ext j; fin_cases j <;> simp only [rhoFA, sigFA, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;> field_simp <;> ring
  exact tie_pos2 hc hcr hr

theorem validFA_core (h0163 : 0 < b3) (h0164 : 0 < b4) (h0165 : 0 < b3 - b4*s) (h0253 : 0 < a3*c4*s - a4*c3*s + b3*c4*s - b4*c3*s + c3*s - c4*s) (h0256 : 0 < a3 - a4*s + b3 - b4*s + c3 - c4*s + s - 1) (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (h1263 : 0 < a3) (h2356 : 0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1) (h2360 : 0 < a3 + b3 + c3 - 1) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (hs : 0 < s) (ht : 0 < t) (htm1 : 0 < t - 1) (hstm1 : 0 < s + t - 1) (hb3m1 : 0 < b3 - 1) (hb3c3m1 : 0 < b3 + c3 - 1) (PhiBs : 0 < a3*b3*b4 + a3*b3*c4 - a3*b4 - a4*b3^2 - a4*b3*c3 + a4*b3 + b3^2 - b3*b4 + b3*c3 - b3 - b4*c3 + b4) :
    ∃ q s0, PivValid (collarPt a3 b3 c3 a4 b4 c4 s t) cycFA (rhoFA (collarPt a3 b3 c3 a4 b4 c4 s t)) (sigFA (collarPt a3 b3 c3 a4 b4 c4 s t)) q s0 := by
  have htn : t ≠ 0 := ht.ne'
  have PhiB : 0 ≤ a3*b3*b4 + a3*b3*c4 - a3*b4 - a4*b3^2 - a4*b3*c3 + a4*b3 + b3^2 - b3*b4 + b3*c3 - b3 - b4*c3 + b4 := PhiBs.le
  have hrhoV : crossV (nV YP 3 6 2) (nV YP 6 0 1) = (1 : ℝ) • rhoFA YP := by
    ext j; fin_cases j <;> simp [rhoFA, crossV, nV] <;> ring
  have hsigV : crossV (nV YP 3 6 0) (nV YP 6 0 5) = (-1 : ℝ) • sigFA YP := by
    ext j; fin_cases j <;> simp [sigFA, crossV, nV] <;> ring
  have hr1 : crossV (nV YP 3 6 2) (nV YP 6 0 1) ≠ 0 := by
    rw [hrhoV]; exact smul_ne_zero (by norm_num) (ne_zero_of_det_pos (LFAr_051 a3 b3 c3 a4 b4 c4 s t h0165 ht hb3c3m1))
  have hs1 : crossV (nV YP 3 6 0) (nV YP 6 0 5) ≠ 0 := by
    rw [hsigV]; exact smul_ne_zero (by norm_num) (ne_zero_of_det_pos (LFAs_053 a3 b3 c3 a4 b4 c4 s t h0346 hs ht))
  refine pivValid_mk (collarPt a3 b3 c3 a4 b4 c4 s t) cycFA (rhoFA YP) (sigFA YP) (vq (nV YP 3 6 2) (nV YP 6 0 1)) (vq (nV YP 3 6 0) (nV YP 6 0 5)) ⟨0, 1, by decide, by decide⟩ ?_ ?_ ?_ ?_
  · intro i u hi hu
    fin_cases i <;> fin_cases u
    · exact (hi (by first | rfl | decide)).elim
    · exact ((LFAr_051 a3 b3 c3 a4 b4 c4 s t h0165 ht hb3c3m1)).le
    · exact ((LFAr_052 a3 b3 c3 a4 b4 c4 s t h0253 h0256 ht hb3m1)).le
    · exact ((LFAr_053 a3 b3 c3 a4 b4 c4 s t hs ht PhiBs)).le
    · exact ((LFAr_054 a3 b3 c3 a4 b4 c4 s t ht PhiBs)).le
    · exact (hu (by first | rfl | decide)).elim
    · exact ((LFAr_056 a3 b3 c3 a4 b4 c4 s t h0165 h2360 ht)).le
    · exact ((LFAr_530 a3 b3 c3 a4 b4 c4 s t hs ht PhiBs)).le
    · exact ((LFAr_531 a3 b3 c3 a4 b4 c4 s t h0163 h0164 hs ht htm1 hb3c3m1 PhiB)).le
    · exact ((LFAr_532 a3 b3 c3 a4 b4 c4 s t h2356 ht hb3m1)).le
    · exact (hu (by first | rfl | decide)).elim
    · exact ((LFAr_534 a3 b3 c3 a4 b4 c4 s t ht hstm1 PhiBs)).le
    · exact (hi (by first | rfl | decide)).elim
    · exact ((LFAr_536 a3 b3 c3 a4 b4 c4 s t h0163 h2356 ht)).le
    · exact ((LFAr_360 a3 b3 c3 a4 b4 c4 s t h0163 h2360 ht)).le
    · exact ((LFAr_361 a3 b3 c3 a4 b4 c4 s t h0163 h1263 ht)).le
    · exact le_of_eq (ZFAr_362 a3 b3 c3 a4 b4 c4 s t ht).symm
    · exact (hi (by first | rfl | decide)).elim
    · exact ((LFAr_364 a3 b3 c3 a4 b4 c4 s t h0163 h2364 ht)).le
    · exact ((LFAr_365 a3 b3 c3 a4 b4 c4 s t h0163 h2356 ht)).le
    · exact (hu (by first | rfl | decide)).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact le_of_eq (ZFAr_601 a3 b3 c3 a4 b4 c4 s t ht).symm
    · exact ((LFAr_602 a3 b3 c3 a4 b4 c4 s t h2360 ht)).le
    · exact ((LFAr_603 a3 b3 c3 a4 b4 c4 s t h0163 h2360 ht)).le
    · exact ((LFAr_604 a3 b3 c3 a4 b4 c4 s t h0164 h2360 ht)).le
    · exact ((LFAr_605 a3 b3 c3 a4 b4 c4 s t h0165 h2360 ht)).le
    · exact (hi (by first | rfl | decide)).elim
  · intro i
    fin_cases i
    · exact ((LFAs_053 a3 b3 c3 a4 b4 c4 s t h0346 hs ht)).le
    · exact ((LFAs_536 a3 b3 c3 a4 b4 c4 s t h0346 hs ht)).le
    · exact le_of_eq (ZFAs_360 a3 b3 c3 a4 b4 c4 s t ht).symm
    · exact le_of_eq (ZFAs_605 a3 b3 c3 a4 b4 c4 s t ht).symm
  · intro i u hi hu hz
    fin_cases i <;> fin_cases u
    · exact (hi (by first | rfl | decide)).elim
    · exact (((LFAr_051 a3 b3 c3 a4 b4 c4 s t h0165 ht hb3c3m1)).ne' hz).elim
    · exact (((LFAr_052 a3 b3 c3 a4 b4 c4 s t h0253 h0256 ht hb3m1)).ne' hz).elim
    · exact (((LFAr_053 a3 b3 c3 a4 b4 c4 s t hs ht PhiBs)).ne' hz).elim
    · exact (((LFAr_054 a3 b3 c3 a4 b4 c4 s t ht PhiBs)).ne' hz).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact (((LFAr_056 a3 b3 c3 a4 b4 c4 s t h0165 h2360 ht)).ne' hz).elim
    · exact (((LFAr_530 a3 b3 c3 a4 b4 c4 s t hs ht PhiBs)).ne' hz).elim
    · exact (((LFAr_531 a3 b3 c3 a4 b4 c4 s t h0163 h0164 hs ht htm1 hb3c3m1 PhiB)).ne' hz).elim
    · exact (((LFAr_532 a3 b3 c3 a4 b4 c4 s t h2356 ht hb3m1)).ne' hz).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact (((LFAr_534 a3 b3 c3 a4 b4 c4 s t ht hstm1 PhiBs)).ne' hz).elim
    · exact (hi (by first | rfl | decide)).elim
    · exact (((LFAr_536 a3 b3 c3 a4 b4 c4 s t h0163 h2356 ht)).ne' hz).elim
    · exact (((LFAr_360 a3 b3 c3 a4 b4 c4 s t h0163 h2360 ht)).ne' hz).elim
    · exact (((LFAr_361 a3 b3 c3 a4 b4 c4 s t h0163 h1263 ht)).ne' hz).elim
    · exact (PFAr_362 a3 b3 c3 a4 b4 c4 s t ht hr1)
    · exact (hi (by first | rfl | decide)).elim
    · exact (((LFAr_364 a3 b3 c3 a4 b4 c4 s t h0163 h2364 ht)).ne' hz).elim
    · exact (((LFAr_365 a3 b3 c3 a4 b4 c4 s t h0163 h2356 ht)).ne' hz).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact (PFAr_601 a3 b3 c3 a4 b4 c4 s t ht hr1)
    · exact (((LFAr_602 a3 b3 c3 a4 b4 c4 s t h2360 ht)).ne' hz).elim
    · exact (((LFAr_603 a3 b3 c3 a4 b4 c4 s t h0163 h2360 ht)).ne' hz).elim
    · exact (((LFAr_604 a3 b3 c3 a4 b4 c4 s t h0164 h2360 ht)).ne' hz).elim
    · exact (((LFAr_605 a3 b3 c3 a4 b4 c4 s t h0165 h2360 ht)).ne' hz).elim
    · exact (hi (by first | rfl | decide)).elim
  · intro i hz
    fin_cases i
    · exact (((LFAs_053 a3 b3 c3 a4 b4 c4 s t h0346 hs ht)).ne' hz).elim
    · exact (((LFAs_536 a3 b3 c3 a4 b4 c4 s t h0346 hs ht)).ne' hz).elim
    · exact (PFAs_360 a3 b3 c3 a4 b4 c4 s t ht hs1)
    · exact (PFAs_605 a3 b3 c3 a4 b4 c4 s t ht hs1)

theorem ZFDr_021 (ht : 0 < t) :
    (Matrix.of ![YP 2 - YP 0, YP 1 - YP 0, rhoFD YP]).det = 0 := by
  have htn : t ≠ 0 := ht.ne'
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem PFDr_021 (ht : 0 < t) (hr : crossV (nV YP 0 2 1) (nV YP 4 0 6) ≠ 0) :
    0 < (Matrix.of ![YP 2 - YP 0, YP 1 - YP 0, vq (nV YP 0 2 1) (nV YP 4 0 6)]).det := by
  have htn : t ≠ 0 := ht.ne'
  have hc : 0 < (1 : ℝ) := (by norm_num : (0:ℝ) < 1)
  have hcr : crossV (YP 2 - YP 0) (YP 1 - YP 0) = ((1 : ℝ)) • (nV YP 0 2 1) := by
    show nV YP 0 2 1 = ((1 : ℝ)) • (nV YP 0 2 1)
    ext j; fin_cases j <;> simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;> field_simp <;> ring
  exact tie_pos1 hc hcr hr

theorem LFDr_023 (h0123 : 0 < c3) (h0462 : 0 < a4 + b4 + c4 - 1) (ht : 0 < t) :
    0 < (Matrix.of ![YP 2 - YP 0, YP 3 - YP 0, rhoFD YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (c3) * (a4 + b4 + c4 - 1) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0123) h0462)
  convert key using 1
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFDr_024 (h0124 : 0 < c4) (h0462 : 0 < a4 + b4 + c4 - 1) (ht : 0 < t) :
    0 < (Matrix.of ![YP 2 - YP 0, YP 4 - YP 0, rhoFD YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (c4) * (a4 + b4 + c4 - 1) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0124) h0462)
  convert key using 1
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFDr_025 (h0125 : 0 < c3 - c4*s) (h0462 : 0 < a4 + b4 + c4 - 1) (ht : 0 < t) :
    0 < (Matrix.of ![YP 2 - YP 0, YP 5 - YP 0, rhoFD YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (a4 + b4 + c4 - 1) * (c3 - c4*s)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0462) h0125) ht)
  convert key using 1
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFDr_026 (h0462 : 0 < a4 + b4 + c4 - 1) (ht : 0 < t) :
    0 < (Matrix.of ![YP 2 - YP 0, YP 6 - YP 0, rhoFD YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (a4 + b4 + c4 - 1) := (mul_pos (by norm_num : (0:ℝ) < 1) h0462)
  convert key using 1
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFDr_230 (h0123 : 0 < c3) (h0462 : 0 < a4 + b4 + c4 - 1) (ht : 0 < t) :
    0 < (Matrix.of ![YP 3 - YP 2, YP 0 - YP 2, rhoFD YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (c3) * (a4 + b4 + c4 - 1) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0123) h0462)
  convert key using 1
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFDr_231 (h0123 : 0 < c3) (h1264 : 0 < a4) (ht : 0 < t) (hc4m1 : 0 < c4 - 1) :
    0 < (Matrix.of ![YP 3 - YP 2, YP 1 - YP 2, rhoFD YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (c3) * (a4 + c4 - 1) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0123) (dFDr23w1 a3 b3 c3 a4 b4 c4 s t h1264 hc4m1))
  convert key using 1
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFDr_234 (h0123 : 0 < c3) (h0124 : 0 < c4) (h0462 : 0 < a4 + b4 + c4 - 1) (g1 : 0 ≤ -a3*b4 + a4*b3 - a4 + b3*c4 - b3 - b4*c3 - c4 + 1) (ht : 0 < t) :
    0 < (Matrix.of ![YP 3 - YP 2, YP 4 - YP 2, rhoFD YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (-a3*b4*c4 + a4*b3*c4 + a4*c3 - a4*c4 + b3*c4^2 - b3*c4 - b4*c3*c4 + b4*c3 + c3*c4 - c3 - c4^2 + c4) := (mul_pos (by norm_num : (0:ℝ) < 1) (dFDr23w4 a3 b3 c3 a4 b4 c4 s t h0123 h0124 h0462 g1))
  convert key using 1
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFDr_235 (h0124 : 0 < c4) (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (g3 : 0 < a3*b4*s - a3*c4*t + a3*c4 + a3*t - a3 - a4*b3*s + a4*c3*t - a4*c3 + a4*s - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 + b4*c3*s + b4*c3*t - b4*c3 + c4*s + c4*t - c4 - s - t + 1) (ht : 0 < t) (htm1 : 0 < t - 1) (hc4m1 : 0 < c4 - 1) :
    0 < (Matrix.of ![YP 3 - YP 2, YP 5 - YP 2, rhoFD YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (a3*b4*c4*s - a4*b3*c4*s + a4*c3*t - a4*c3 + a4*c4*s - b3*c4^2*s + b3*c4*s + b4*c3*c4*s + b4*c3*t - b4*c3 + c3*c4*t - c3*c4 - c3*t + c3 + c4^2*s - c4*s)) / ((t)) := (div_pos (mul_pos (by norm_num : (0:ℝ) < 1) (dFDr23w5 a3 b3 c3 a4 b4 c4 s t h0124 h0254 g3 htm1 hc4m1)) ht)
  convert key using 1
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFDr_236 (h2360 : 0 < a3 + b3 + c3 - 1) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (ht : 0 < t) (hc4m1 : 0 < c4 - 1) :
    0 < (Matrix.of ![YP 3 - YP 2, YP 6 - YP 2, rhoFD YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (-a3*b4 + a4*b3 + a4*c3 - a4 + b3*c4 - b3 + c3*c4 - c3 - c4 + 1) := (mul_pos (by norm_num : (0:ℝ) < 1) (dFDr23w6 a3 b3 c3 a4 b4 c4 s t h2360 h2364 hc4m1))
  convert key using 1
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFDr_340 (h0124 : 0 < c4) (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (ht : 0 < t) :
    0 < (Matrix.of ![YP 4 - YP 3, YP 0 - YP 3, rhoFD YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (c4) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0124) h0346)
  convert key using 1
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFDr_341 (h0124 : 0 < c4) (h0341 : 0 < b3*c4 - b4*c3) (h3461 : 0 < -a3*b4 + a4*b3) (ht : 0 < t) (hc4m1 : 0 < c4 - 1) :
    0 < (Matrix.of ![YP 4 - YP 3, YP 1 - YP 3, rhoFD YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (-a3*b4*c4 + a4*b3*c4 + b3*c4^2 - b3*c4 - b4*c3*c4 + b4*c3) := (mul_pos (by norm_num : (0:ℝ) < 1) (dFDr34w1 a3 b3 c3 a4 b4 c4 s t h0124 h0341 h3461 hc4m1))
  convert key using 1
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFDr_342 (h0123 : 0 < c3) (h0124 : 0 < c4) (h0462 : 0 < a4 + b4 + c4 - 1) (g1 : 0 ≤ -a3*b4 + a4*b3 - a4 + b3*c4 - b3 - b4*c3 - c4 + 1) (ht : 0 < t) :
    0 < (Matrix.of ![YP 4 - YP 3, YP 2 - YP 3, rhoFD YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (-a3*b4*c4 + a4*b3*c4 + a4*c3 - a4*c4 + b3*c4^2 - b3*c4 - b4*c3*c4 + b4*c3 + c3*c4 - c3 - c4^2 + c4) := (mul_pos (by norm_num : (0:ℝ) < 1) (dFDr23w4 a3 b3 c3 a4 b4 c4 s t h0123 h0124 h0462 g1))
  convert key using 1
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFDr_345 (h0124 : 0 < c4) (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (ht : 0 < t) (hstm1 : 0 < s + t - 1) :
    0 < (Matrix.of ![YP 4 - YP 3, YP 5 - YP 3, rhoFD YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (c4) * (s + t - 1)) / ((t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0346) h0124) hstm1) ht)
  convert key using 1
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFDr_346 (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (ht : 0 < t) (hc4m1 : 0 < c4 - 1) :
    0 < (Matrix.of ![YP 4 - YP 3, YP 6 - YP 3, rhoFD YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (c4 - 1) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) hc4m1) h0346)
  convert key using 1
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFDr_401 (h0124 : 0 < c4) (h0164 : 0 < b4) (ht : 0 < t) :
    0 < (Matrix.of ![YP 0 - YP 4, YP 1 - YP 4, rhoFD YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (b4) * (c4) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0164) h0124)
  convert key using 1
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFDr_402 (h0124 : 0 < c4) (h0462 : 0 < a4 + b4 + c4 - 1) (ht : 0 < t) :
    0 < (Matrix.of ![YP 0 - YP 4, YP 2 - YP 4, rhoFD YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (c4) * (a4 + b4 + c4 - 1) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0124) h0462)
  convert key using 1
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFDr_403 (h0124 : 0 < c4) (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (ht : 0 < t) :
    0 < (Matrix.of ![YP 0 - YP 4, YP 3 - YP 4, rhoFD YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (c4) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0124) h0346)
  convert key using 1
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LFDr_405 (h0124 : 0 < c4) (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (ht : 0 < t) :
    0 < (Matrix.of ![YP 0 - YP 4, YP 5 - YP 4, rhoFD YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (c4) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0124) h0346) ht)
  convert key using 1
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem ZFDr_406 (ht : 0 < t) :
    (Matrix.of ![YP 0 - YP 4, YP 6 - YP 4, rhoFD YP]).det = 0 := by
  have htn : t ≠ 0 := ht.ne'
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem PFDr_406 (ht : 0 < t) (hr : crossV (nV YP 0 2 1) (nV YP 4 0 6) ≠ 0) :
    0 < (Matrix.of ![YP 0 - YP 4, YP 6 - YP 4, vq (nV YP 0 2 1) (nV YP 4 0 6)]).det := by
  have htn : t ≠ 0 := ht.ne'
  have hc : 0 < (1 : ℝ) := (by norm_num : (0:ℝ) < 1)
  have hcr : crossV (YP 0 - YP 4) (YP 6 - YP 4) = ((1 : ℝ)) • (nV YP 4 0 6) := by
    show nV YP 4 0 6 = ((1 : ℝ)) • (nV YP 4 0 6)
    ext j; fin_cases j <;> simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;> field_simp <;> ring
  exact tie_pos2 hc hcr hr

theorem LFDs_023 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (ht : 0 < t) :
    0 < (Matrix.of ![YP 2 - YP 0, YP 3 - YP 0, sigFD YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) * (a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0254) h0254)
  convert key using 1
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem ZFDs_234 (ht : 0 < t) :
    (Matrix.of ![YP 3 - YP 2, YP 4 - YP 2, sigFD YP]).det = 0 := by
  have htn : t ≠ 0 := ht.ne'
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem PFDs_234 (ht : 0 < t) (hr : crossV (nV YP 2 3 4) (nV YP 3 4 0) ≠ 0) :
    0 < (Matrix.of ![YP 3 - YP 2, YP 4 - YP 2, vq (nV YP 2 3 4) (nV YP 3 4 0)]).det := by
  have htn : t ≠ 0 := ht.ne'
  have hc : 0 < (1 : ℝ) := (by norm_num : (0:ℝ) < 1)
  have hcr : crossV (YP 3 - YP 2) (YP 4 - YP 2) = ((1 : ℝ)) • (nV YP 2 3 4) := by
    show nV YP 2 3 4 = ((1 : ℝ)) • (nV YP 2 3 4)
    ext j; fin_cases j <;> simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;> field_simp <;> ring
  exact tie_pos1 hc hcr hr

theorem ZFDs_340 (ht : 0 < t) :
    (Matrix.of ![YP 4 - YP 3, YP 0 - YP 3, sigFD YP]).det = 0 := by
  have htn : t ≠ 0 := ht.ne'
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem PFDs_340 (ht : 0 < t) (hr : crossV (nV YP 2 3 4) (nV YP 3 4 0) ≠ 0) :
    0 < (Matrix.of ![YP 4 - YP 3, YP 0 - YP 3, vq (nV YP 2 3 4) (nV YP 3 4 0)]).det := by
  have htn : t ≠ 0 := ht.ne'
  have hc : 0 < (1 : ℝ) := (by norm_num : (0:ℝ) < 1)
  have hcr : crossV (YP 4 - YP 3) (YP 0 - YP 3) = ((1 : ℝ)) • (nV YP 3 4 0) := by
    show nV YP 3 4 0 = ((1 : ℝ)) • (nV YP 3 4 0)
    ext j; fin_cases j <;> simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;> field_simp <;> ring
  exact tie_pos2 hc hcr hr

theorem LFDs_402 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (ht : 0 < t) :
    0 < (Matrix.of ![YP 0 - YP 4, YP 2 - YP 4, sigFD YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) * (a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0254) h0254)
  convert key using 1
  simp only [rhoFD, sigFD, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem validFD_core (h0123 : 0 < c3) (h0124 : 0 < c4) (h0125 : 0 < c3 - c4*s) (h0164 : 0 < b4) (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h0341 : 0 < b3*c4 - b4*c3) (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (h0462 : 0 < a4 + b4 + c4 - 1) (h1264 : 0 < a4) (h2360 : 0 < a3 + b3 + c3 - 1) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (h3461 : 0 < -a3*b4 + a4*b3) (g1 : 0 ≤ -a3*b4 + a4*b3 - a4 + b3*c4 - b3 - b4*c3 - c4 + 1) (g3 : 0 < a3*b4*s - a3*c4*t + a3*c4 + a3*t - a3 - a4*b3*s + a4*c3*t - a4*c3 + a4*s - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 + b4*c3*s + b4*c3*t - b4*c3 + c4*s + c4*t - c4 - s - t + 1) (ht : 0 < t) (htm1 : 0 < t - 1) (hstm1 : 0 < s + t - 1) (hc4m1 : 0 < c4 - 1) :
    ∃ q s0, PivValid (collarPt a3 b3 c3 a4 b4 c4 s t) cycFD (rhoFD (collarPt a3 b3 c3 a4 b4 c4 s t)) (sigFD (collarPt a3 b3 c3 a4 b4 c4 s t)) q s0 := by
  have htn : t ≠ 0 := ht.ne'
  have hrhoV : crossV (nV YP 0 2 1) (nV YP 4 0 6) = (-1 : ℝ) • rhoFD YP := by
    ext j; fin_cases j <;> simp [rhoFD, crossV, nV] <;> ring
  have hsigV : crossV (nV YP 2 3 4) (nV YP 3 4 0) = (-1 : ℝ) • sigFD YP := by
    ext j; fin_cases j <;> simp [sigFD, crossV, nV] <;> ring
  have hr1 : crossV (nV YP 0 2 1) (nV YP 4 0 6) ≠ 0 := by
    rw [hrhoV]; exact smul_ne_zero (by norm_num) (ne_zero_of_det_pos (LFDr_023 a3 b3 c3 a4 b4 c4 s t h0123 h0462 ht))
  have hs1 : crossV (nV YP 2 3 4) (nV YP 3 4 0) ≠ 0 := by
    rw [hsigV]; exact smul_ne_zero (by norm_num) (ne_zero_of_det_pos (LFDs_023 a3 b3 c3 a4 b4 c4 s t h0254 ht))
  refine pivValid_mk (collarPt a3 b3 c3 a4 b4 c4 s t) cycFD (rhoFD YP) (sigFD YP) (vq (nV YP 0 2 1) (nV YP 4 0 6)) (vq (nV YP 2 3 4) (nV YP 3 4 0)) ⟨0, 1, by decide, by decide⟩ ?_ ?_ ?_ ?_
  · intro i u hi hu
    fin_cases i <;> fin_cases u
    · exact (hi (by first | rfl | decide)).elim
    · exact le_of_eq (ZFDr_021 a3 b3 c3 a4 b4 c4 s t ht).symm
    · exact (hu (by first | rfl | decide)).elim
    · exact ((LFDr_023 a3 b3 c3 a4 b4 c4 s t h0123 h0462 ht)).le
    · exact ((LFDr_024 a3 b3 c3 a4 b4 c4 s t h0124 h0462 ht)).le
    · exact ((LFDr_025 a3 b3 c3 a4 b4 c4 s t h0125 h0462 ht)).le
    · exact ((LFDr_026 a3 b3 c3 a4 b4 c4 s t h0462 ht)).le
    · exact ((LFDr_230 a3 b3 c3 a4 b4 c4 s t h0123 h0462 ht)).le
    · exact ((LFDr_231 a3 b3 c3 a4 b4 c4 s t h0123 h1264 ht hc4m1)).le
    · exact (hi (by first | rfl | decide)).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact ((LFDr_234 a3 b3 c3 a4 b4 c4 s t h0123 h0124 h0462 g1 ht)).le
    · exact ((LFDr_235 a3 b3 c3 a4 b4 c4 s t h0124 h0254 g3 ht htm1 hc4m1)).le
    · exact ((LFDr_236 a3 b3 c3 a4 b4 c4 s t h2360 h2364 ht hc4m1)).le
    · exact ((LFDr_340 a3 b3 c3 a4 b4 c4 s t h0124 h0346 ht)).le
    · exact ((LFDr_341 a3 b3 c3 a4 b4 c4 s t h0124 h0341 h3461 ht hc4m1)).le
    · exact ((LFDr_342 a3 b3 c3 a4 b4 c4 s t h0123 h0124 h0462 g1 ht)).le
    · exact (hi (by first | rfl | decide)).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact ((LFDr_345 a3 b3 c3 a4 b4 c4 s t h0124 h0346 ht hstm1)).le
    · exact ((LFDr_346 a3 b3 c3 a4 b4 c4 s t h0346 ht hc4m1)).le
    · exact (hu (by first | rfl | decide)).elim
    · exact ((LFDr_401 a3 b3 c3 a4 b4 c4 s t h0124 h0164 ht)).le
    · exact ((LFDr_402 a3 b3 c3 a4 b4 c4 s t h0124 h0462 ht)).le
    · exact ((LFDr_403 a3 b3 c3 a4 b4 c4 s t h0124 h0346 ht)).le
    · exact (hi (by first | rfl | decide)).elim
    · exact ((LFDr_405 a3 b3 c3 a4 b4 c4 s t h0124 h0346 ht)).le
    · exact le_of_eq (ZFDr_406 a3 b3 c3 a4 b4 c4 s t ht).symm
  · intro i
    fin_cases i
    · exact ((LFDs_023 a3 b3 c3 a4 b4 c4 s t h0254 ht)).le
    · exact le_of_eq (ZFDs_234 a3 b3 c3 a4 b4 c4 s t ht).symm
    · exact le_of_eq (ZFDs_340 a3 b3 c3 a4 b4 c4 s t ht).symm
    · exact ((LFDs_402 a3 b3 c3 a4 b4 c4 s t h0254 ht)).le
  · intro i u hi hu hz
    fin_cases i <;> fin_cases u
    · exact (hi (by first | rfl | decide)).elim
    · exact (PFDr_021 a3 b3 c3 a4 b4 c4 s t ht hr1)
    · exact (hu (by first | rfl | decide)).elim
    · exact (((LFDr_023 a3 b3 c3 a4 b4 c4 s t h0123 h0462 ht)).ne' hz).elim
    · exact (((LFDr_024 a3 b3 c3 a4 b4 c4 s t h0124 h0462 ht)).ne' hz).elim
    · exact (((LFDr_025 a3 b3 c3 a4 b4 c4 s t h0125 h0462 ht)).ne' hz).elim
    · exact (((LFDr_026 a3 b3 c3 a4 b4 c4 s t h0462 ht)).ne' hz).elim
    · exact (((LFDr_230 a3 b3 c3 a4 b4 c4 s t h0123 h0462 ht)).ne' hz).elim
    · exact (((LFDr_231 a3 b3 c3 a4 b4 c4 s t h0123 h1264 ht hc4m1)).ne' hz).elim
    · exact (hi (by first | rfl | decide)).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact (((LFDr_234 a3 b3 c3 a4 b4 c4 s t h0123 h0124 h0462 g1 ht)).ne' hz).elim
    · exact (((LFDr_235 a3 b3 c3 a4 b4 c4 s t h0124 h0254 g3 ht htm1 hc4m1)).ne' hz).elim
    · exact (((LFDr_236 a3 b3 c3 a4 b4 c4 s t h2360 h2364 ht hc4m1)).ne' hz).elim
    · exact (((LFDr_340 a3 b3 c3 a4 b4 c4 s t h0124 h0346 ht)).ne' hz).elim
    · exact (((LFDr_341 a3 b3 c3 a4 b4 c4 s t h0124 h0341 h3461 ht hc4m1)).ne' hz).elim
    · exact (((LFDr_342 a3 b3 c3 a4 b4 c4 s t h0123 h0124 h0462 g1 ht)).ne' hz).elim
    · exact (hi (by first | rfl | decide)).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact (((LFDr_345 a3 b3 c3 a4 b4 c4 s t h0124 h0346 ht hstm1)).ne' hz).elim
    · exact (((LFDr_346 a3 b3 c3 a4 b4 c4 s t h0346 ht hc4m1)).ne' hz).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact (((LFDr_401 a3 b3 c3 a4 b4 c4 s t h0124 h0164 ht)).ne' hz).elim
    · exact (((LFDr_402 a3 b3 c3 a4 b4 c4 s t h0124 h0462 ht)).ne' hz).elim
    · exact (((LFDr_403 a3 b3 c3 a4 b4 c4 s t h0124 h0346 ht)).ne' hz).elim
    · exact (hi (by first | rfl | decide)).elim
    · exact (((LFDr_405 a3 b3 c3 a4 b4 c4 s t h0124 h0346 ht)).ne' hz).elim
    · exact (PFDr_406 a3 b3 c3 a4 b4 c4 s t ht hr1)
  · intro i hz
    fin_cases i
    · exact (((LFDs_023 a3 b3 c3 a4 b4 c4 s t h0254 ht)).ne' hz).elim
    · exact (PFDs_234 a3 b3 c3 a4 b4 c4 s t ht hs1)
    · exact (PFDs_340 a3 b3 c3 a4 b4 c4 s t ht hs1)
    · exact (((LFDs_402 a3 b3 c3 a4 b4 c4 s t h0254 ht)).ne' hz).elim

theorem LGr_051 (h0251 : 0 < c3 - c4*s) (h0451 : 0 < b3*c4 - b4*c3) (h0456 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (g3 : 0 < a3*b4*s - a3*c4*t + a3*c4 + a3*t - a3 - a4*b3*s + a4*c3*t - a4*c3 + a4*s - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 + b4*c3*s + b4*c3*t - b4*c3 + c4*s + c4*t - c4 - s - t + 1) (mg6 : 0 < -a3*b4*s + a3*b4 + a3*c4*t - a3*t + a4*b3*s - a4*b3 - a4*c3*t + a4*t + b3*c4*s + b3*c4*t - b3*c4 - b3*s - b3*t + b3 - b4*c3*s - b4*c3*t + b4*c3 + b4*s + b4*t - b4) (hs : 0 < s) (ht : 0 < t) (htm1 : 0 < t - 1) (hstm1 : 0 < s + t - 1) :
    0 < (Matrix.of ![YP 5 - YP 0, YP 1 - YP 0, rhoG YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (a3*b3*b4*c4*s - a3*b4^2*c3*s - a3*b4*c3*t + a3*b4*c3 + a3*b4*c4*s*t - a3*b4*c4*s - a4*b3^2*c4*s + a4*b3*b4*c3*s + a4*b3*c3*t - a4*b3*c3 + a4*b3*c4*s - a4*b4*c3*s*t - b3^2*c4^2*s + b3^2*c4*s + 2*b3*b4*c3*c4*s - b3*b4*c3*s + b3*b4*c4*s*t - b3*b4*c4*s + b3*c3*c4*t - b3*c3*c4 - b3*c3*t + b3*c3 + b3*c4^2*s - b3*c4*s - b4^2*c3^2*s - b4^2*c3*s*t + b4^2*c3*s - b4*c3^2*t + b4*c3^2 - b4*c3*c4*s + b4*c3*s*t + b4*c3*t - b4*c3 - b4*c4*s*t + b4*c4*s)) / ((t) * (t)) := (div_pos (mul_pos (by norm_num : (0:ℝ) < 1) (dU7 a3 b3 c3 a4 b4 c4 s t h0251 h0451 h0456 g3 mg6 hs ht htm1 hstm1)) (mul_pos ht ht))
  convert key using 1
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LGr_052 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (g3 : 0 < a3*b4*s - a3*c4*t + a3*c4 + a3*t - a3 - a4*b3*s + a4*c3*t - a4*c3 + a4*s - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 + b4*c3*s + b4*c3*t - b4*c3 + c4*s + c4*t - c4 - s - t + 1) (mg6 : 0 < -a3*b4*s + a3*b4 + a3*c4*t - a3*t + a4*b3*s - a4*b3 - a4*c3*t + a4*t + b3*c4*s + b3*c4*t - b3*c4 - b3*s - b3*t + b3 - b4*c3*s - b4*c3*t + b4*c3 + b4*s + b4*t - b4) (hs : 0 < s) (ht : 0 < t) (htm1 : 0 < t - 1) (hstm1 : 0 < s + t - 1) :
    0 < (Matrix.of ![YP 5 - YP 0, YP 2 - YP 0, rhoG YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) * (s) * (a3*b4 - a4*b3 + a4*t - b3*c4 + b3 + b4*c3 + b4*t - b4 + c4*t - t)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0254) hs) (dGr05w2 a3 b3 c3 a4 b4 c4 s t g3 mg6 ht htm1 hstm1)) (mul_pos ht ht))
  convert key using 1
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LGr_053 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (hs : 0 < s) (ht : 0 < t) (htm1 : 0 < t - 1) :
    0 < (Matrix.of ![YP 5 - YP 0, YP 3 - YP 0, rhoG YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) * (s) * (t - 1)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0346) h0254) hs) htm1) (mul_pos ht ht))
  convert key using 1
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LGr_054 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (ht : 0 < t) (htm1 : 0 < t - 1) :
    0 < (Matrix.of ![YP 5 - YP 0, YP 4 - YP 0, rhoG YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) * (t - 1)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0346) h0254) htm1) (mul_pos ht ht))
  convert key using 1
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LGr_056 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (g3 : 0 < a3*b4*s - a3*c4*t + a3*c4 + a3*t - a3 - a4*b3*s + a4*c3*t - a4*c3 + a4*s - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 + b4*c3*s + b4*c3*t - b4*c3 + c4*s + c4*t - c4 - s - t + 1) (ht : 0 < t) (htm1 : 0 < t - 1) :
    0 < (Matrix.of ![YP 5 - YP 0, YP 6 - YP 0, rhoG YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (a3*b4*s + a3*t - a3 - a4*b3*s + a4*s - b3*c4*s + b3*s + b3*t - b3 + b4*c3*s + c3*t - c3 + c4*s - s - t + 1)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0346) (dU2 a3 b3 c3 a4 b4 c4 s t h0254 g3 htm1)) (mul_pos ht ht))
  convert key using 1
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LGr_530 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (hs : 0 < s) (ht : 0 < t) (htm1 : 0 < t - 1) :
    0 < (Matrix.of ![YP 3 - YP 5, YP 0 - YP 5, rhoG YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) * (s) * (t - 1)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0346) h0254) hs) htm1) (mul_pos ht ht))
  convert key using 1
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LGr_531 (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (h2351 : 0 < a3*c4*s - a4*c3*s + c3*s + c3*t - c3) (ht : 0 < t) (htm1 : 0 < t - 1) :
    0 < (Matrix.of ![YP 3 - YP 5, YP 1 - YP 5, rhoG YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (t - 1) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (a3*c4*s - a4*c3*s + c3*s + c3*t - c3)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) htm1) h0346) h2351) (mul_pos ht ht))
  convert key using 1
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem ZGr_532 (ht : 0 < t) :
    (Matrix.of ![YP 3 - YP 5, YP 2 - YP 5, rhoG YP]).det = 0 := by
  have htn : t ≠ 0 := ht.ne'
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem PGr_532 (ht : 0 < t) (hr : crossV (nV YP 5 3 2) (nV YP 6 0 4) ≠ 0) :
    0 < (Matrix.of ![YP 3 - YP 5, YP 2 - YP 5, vq (nV YP 5 3 2) (nV YP 6 0 4)]).det := by
  have htn : t ≠ 0 := ht.ne'
  have hc : 0 < (1 : ℝ) := (by norm_num : (0:ℝ) < 1)
  have hcr : crossV (YP 3 - YP 5) (YP 2 - YP 5) = ((1 : ℝ)) • (nV YP 5 3 2) := by
    show nV YP 5 3 2 = ((1 : ℝ)) • (nV YP 5 3 2)
    ext j; fin_cases j <;> simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;> field_simp <;> ring
  exact tie_pos1 hc hcr hr

theorem LGr_534 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (ht : 0 < t) (htm1 : 0 < t - 1) (hstm1 : 0 < s + t - 1) :
    0 < (Matrix.of ![YP 3 - YP 5, YP 4 - YP 5, rhoG YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (t - 1) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) * (s + t - 1)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) htm1) h0346) h0254) hstm1) (mul_pos ht ht))
  convert key using 1
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LGr_536 (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (h2356 : 0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1) (ht : 0 < t) (htm1 : 0 < t - 1) :
    0 < (Matrix.of ![YP 3 - YP 5, YP 6 - YP 5, rhoG YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (t - 1) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) htm1) h0346) h2356) (mul_pos ht ht))
  convert key using 1
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LGr_360 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (g3 : 0 < a3*b4*s - a3*c4*t + a3*c4 + a3*t - a3 - a4*b3*s + a4*c3*t - a4*c3 + a4*s - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 + b4*c3*s + b4*c3*t - b4*c3 + c4*s + c4*t - c4 - s - t + 1) (ht : 0 < t) (htm1 : 0 < t - 1) :
    0 < (Matrix.of ![YP 6 - YP 3, YP 0 - YP 3, rhoG YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (a3*b4*s + a3*t - a3 - a4*b3*s + a4*s - b3*c4*s + b3*s + b3*t - b3 + b4*c3*s + c3*t - c3 + c4*s - s - t + 1)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0346) (dU2 a3 b3 c3 a4 b4 c4 s t h0254 g3 htm1)) ht)
  convert key using 1
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LGr_361 (h0456 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (h2356 : 0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1) (h2361 : 0 < a3) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (h3461 : 0 < -a3*b4 + a4*b3) (g1 : 0 ≤ -a3*b4 + a4*b3 - a4 + b3*c4 - b3 - b4*c3 - c4 + 1) (g3 : 0 < a3*b4*s - a3*c4*t + a3*c4 + a3*t - a3 - a4*b3*s + a4*c3*t - a4*c3 + a4*s - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 + b4*c3*s + b4*c3*t - b4*c3 + c4*s + c4*t - c4 - s - t + 1) (ht : 0 < t) :
    0 < (Matrix.of ![YP 6 - YP 3, YP 1 - YP 3, rhoG YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3^2*b4^2*s - a3^2*b4*t + a3^2*b4 + 2*a3*a4*b3*b4*s + a3*a4*b3*t - a3*a4*b3 - a3*a4*b4*s + a3*b3*b4*c4*s - 2*a3*b3*b4*s - a3*b3*b4*t + a3*b3*b4 + a3*b3*c4*t - a3*b3*c4 - a3*b3*t + a3*b3 - a3*b4^2*c3*s - a3*b4*c3*t + a3*b4*c3 - a3*b4*c4*s + a3*b4*s + a3*b4*t - a3*b4 - a4^2*b3^2*s + a4^2*b3*s - a4*b3^2*c4*s + 2*a4*b3^2*s + a4*b3^2*t - a4*b3^2 + a4*b3*b4*c3*s + a4*b3*c4*s - 2*a4*b3*s - a4*b3*t + a4*b3 + b3^2*c4*s + b3^2*c4*t - b3^2*c4 - b3^2*s - b3^2*t + b3^2 - b3*b4*c3*s - b3*b4*c3*t + b3*b4*c3 - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3)) / ((t)) := (div_pos (mul_pos (by norm_num : (0:ℝ) < 1) (dU10 a3 b3 c3 a4 b4 c4 s t h0456 h2356 h2361 h2364 h3461 g1 g3)) ht)
  convert key using 1
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LGr_362 (h2356 : 0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1) (ht : 0 < t) (g1s : 0 < -a3*b4 + a4*b3 - a4 + b3*c4 - b3 - b4*c3 - c4 + 1) :
    0 < (Matrix.of ![YP 6 - YP 3, YP 2 - YP 3, rhoG YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 + a4*b3 - a4 + b3*c4 - b3 - b4*c3 - c4 + 1) * (a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) g1s) h2356) ht)
  convert key using 1
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LGr_364 (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (g3 : 0 < a3*b4*s - a3*c4*t + a3*c4 + a3*t - a3 - a4*b3*s + a4*c3*t - a4*c3 + a4*s - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 + b4*c3*s + b4*c3*t - b4*c3 + c4*s + c4*t - c4 - s - t + 1) (ht : 0 < t) :
    0 < (Matrix.of ![YP 6 - YP 3, YP 4 - YP 3, rhoG YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (a3*b4*s - a3*c4*t + a3*c4 + a3*t - a3 - a4*b3*s + a4*c3*t - a4*c3 + a4*s - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 + b4*c3*s + b4*c3*t - b4*c3 + c4*s + c4*t - c4 - s - t + 1)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0346) g3) ht)
  convert key using 1
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LGr_365 (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (h2356 : 0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1) (ht : 0 < t) (htm1 : 0 < t - 1) :
    0 < (Matrix.of ![YP 6 - YP 3, YP 5 - YP 3, rhoG YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (t - 1) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) htm1) h0346) h2356) (mul_pos ht ht))
  convert key using 1
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LGr_601 (h0164 : 0 < b4) (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (g3 : 0 < a3*b4*s - a3*c4*t + a3*c4 + a3*t - a3 - a4*b3*s + a4*c3*t - a4*c3 + a4*s - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 + b4*c3*s + b4*c3*t - b4*c3 + c4*s + c4*t - c4 - s - t + 1) (ht : 0 < t) (htm1 : 0 < t - 1) :
    0 < (Matrix.of ![YP 0 - YP 6, YP 1 - YP 6, rhoG YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (b4) * (a3*b4*s + a3*t - a3 - a4*b3*s + a4*s - b3*c4*s + b3*s + b3*t - b3 + b4*c3*s + c3*t - c3 + c4*s - s - t + 1)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0164) (dU2 a3 b3 c3 a4 b4 c4 s t h0254 g3 htm1)) ht)
  convert key using 1
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LGr_602 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h0462 : 0 < a4 + b4 + c4 - 1) (g3 : 0 < a3*b4*s - a3*c4*t + a3*c4 + a3*t - a3 - a4*b3*s + a4*c3*t - a4*c3 + a4*s - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 + b4*c3*s + b4*c3*t - b4*c3 + c4*s + c4*t - c4 - s - t + 1) (ht : 0 < t) (htm1 : 0 < t - 1) :
    0 < (Matrix.of ![YP 0 - YP 6, YP 2 - YP 6, rhoG YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (a4 + b4 + c4 - 1) * (a3*b4*s + a3*t - a3 - a4*b3*s + a4*s - b3*c4*s + b3*s + b3*t - b3 + b4*c3*s + c3*t - c3 + c4*s - s - t + 1)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0462) (dU2 a3 b3 c3 a4 b4 c4 s t h0254 g3 htm1)) ht)
  convert key using 1
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LGr_603 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (g3 : 0 < a3*b4*s - a3*c4*t + a3*c4 + a3*t - a3 - a4*b3*s + a4*c3*t - a4*c3 + a4*s - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 + b4*c3*s + b4*c3*t - b4*c3 + c4*s + c4*t - c4 - s - t + 1) (ht : 0 < t) (htm1 : 0 < t - 1) :
    0 < (Matrix.of ![YP 0 - YP 6, YP 3 - YP 6, rhoG YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (a3*b4*s + a3*t - a3 - a4*b3*s + a4*s - b3*c4*s + b3*s + b3*t - b3 + b4*c3*s + c3*t - c3 + c4*s - s - t + 1)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0346) (dU2 a3 b3 c3 a4 b4 c4 s t h0254 g3 htm1)) ht)
  convert key using 1
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem ZGr_604 (ht : 0 < t) :
    (Matrix.of ![YP 0 - YP 6, YP 4 - YP 6, rhoG YP]).det = 0 := by
  have htn : t ≠ 0 := ht.ne'
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem PGr_604 (ht : 0 < t) (hr : crossV (nV YP 5 3 2) (nV YP 6 0 4) ≠ 0) :
    0 < (Matrix.of ![YP 0 - YP 6, YP 4 - YP 6, vq (nV YP 5 3 2) (nV YP 6 0 4)]).det := by
  have htn : t ≠ 0 := ht.ne'
  have hc : 0 < (1 : ℝ) := (by norm_num : (0:ℝ) < 1)
  have hcr : crossV (YP 0 - YP 6) (YP 4 - YP 6) = ((1 : ℝ)) • (nV YP 6 0 4) := by
    show nV YP 6 0 4 = ((1 : ℝ)) • (nV YP 6 0 4)
    ext j; fin_cases j <;> simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;> field_simp <;> ring
  exact tie_pos2 hc hcr hr

theorem LGr_605 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (g3 : 0 < a3*b4*s - a3*c4*t + a3*c4 + a3*t - a3 - a4*b3*s + a4*c3*t - a4*c3 + a4*s - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 + b4*c3*s + b4*c3*t - b4*c3 + c4*s + c4*t - c4 - s - t + 1) (ht : 0 < t) (htm1 : 0 < t - 1) :
    0 < (Matrix.of ![YP 0 - YP 6, YP 5 - YP 6, rhoG YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (a3*b4*s + a3*t - a3 - a4*b3*s + a4*s - b3*c4*s + b3*s + b3*t - b3 + b4*c3*s + c3*t - c3 + c4*s - s - t + 1)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0346) (dU2 a3 b3 c3 a4 b4 c4 s t h0254 g3 htm1)) (mul_pos ht ht))
  convert key using 1
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem ZGs_053 (ht : 0 < t) :
    (Matrix.of ![YP 5 - YP 0, YP 3 - YP 0, sigG YP]).det = 0 := by
  have htn : t ≠ 0 := ht.ne'
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem PGs_053 (ht : 0 < t) (hr : crossV (nV YP 0 5 3) (nV YP 1 0 2) ≠ 0) :
    0 < (Matrix.of ![YP 5 - YP 0, YP 3 - YP 0, vq (nV YP 0 5 3) (nV YP 1 0 2)]).det := by
  have htn : t ≠ 0 := ht.ne'
  have hc : 0 < (1 : ℝ) := (by norm_num : (0:ℝ) < 1)
  have hcr : crossV (YP 5 - YP 0) (YP 3 - YP 0) = ((1 : ℝ)) • (nV YP 0 5 3) := by
    show nV YP 0 5 3 = ((1 : ℝ)) • (nV YP 0 5 3)
    ext j; fin_cases j <;> simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;> field_simp <;> ring
  exact tie_pos1 hc hcr hr

theorem LGs_536 (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (hs : 0 < s) (ht : 0 < t) (hcc : 0 < c3*t - c3 + c4*s) :
    0 < (Matrix.of ![YP 3 - YP 5, YP 6 - YP 5, sigG YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (s) * (c3*t - c3 + c4*s)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0346) hs) hcc) (mul_pos ht ht))
  convert key using 1
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LGs_360 (h0123 : 0 < c3) (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (hs : 0 < s) (ht : 0 < t) :
    0 < (Matrix.of ![YP 6 - YP 3, YP 0 - YP 3, sigG YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (c3) * (s) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4)) / ((t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0123) hs) h0346) ht)
  convert key using 1
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LGs_605 (h0125 : 0 < c3 - c4*s) (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (hs : 0 < s) (ht : 0 < t) :
    0 < (Matrix.of ![YP 0 - YP 6, YP 5 - YP 6, sigG YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (s) * (c3 - c4*s)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0346) hs) h0125) (mul_pos ht ht))
  convert key using 1
  simp only [rhoG, sigG, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem validG_core (h0123 : 0 < c3) (h0125 : 0 < c3 - c4*s) (h0164 : 0 < b4) (h0251 : 0 < c3 - c4*s) (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (h0451 : 0 < b3*c4 - b4*c3) (h0456 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (h0462 : 0 < a4 + b4 + c4 - 1) (h2351 : 0 < a3*c4*s - a4*c3*s + c3*s + c3*t - c3) (h2356 : 0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1) (h2361 : 0 < a3) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (h3461 : 0 < -a3*b4 + a4*b3) (g3 : 0 < a3*b4*s - a3*c4*t + a3*c4 + a3*t - a3 - a4*b3*s + a4*c3*t - a4*c3 + a4*s - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 + b4*c3*s + b4*c3*t - b4*c3 + c4*s + c4*t - c4 - s - t + 1) (mg6 : 0 < -a3*b4*s + a3*b4 + a3*c4*t - a3*t + a4*b3*s - a4*b3 - a4*c3*t + a4*t + b3*c4*s + b3*c4*t - b3*c4 - b3*s - b3*t + b3 - b4*c3*s - b4*c3*t + b4*c3 + b4*s + b4*t - b4) (hs : 0 < s) (ht : 0 < t) (htm1 : 0 < t - 1) (hstm1 : 0 < s + t - 1) (hcc : 0 < c3*t - c3 + c4*s) (g1s : 0 < -a3*b4 + a4*b3 - a4 + b3*c4 - b3 - b4*c3 - c4 + 1) :
    ∃ q s0, PivValid (collarPt a3 b3 c3 a4 b4 c4 s t) cycFA (rhoG (collarPt a3 b3 c3 a4 b4 c4 s t)) (sigG (collarPt a3 b3 c3 a4 b4 c4 s t)) q s0 := by
  have htn : t ≠ 0 := ht.ne'
  have g1 : 0 ≤ -a3*b4 + a4*b3 - a4 + b3*c4 - b3 - b4*c3 - c4 + 1 := g1s.le
  have hrhoV : crossV (nV YP 5 3 2) (nV YP 6 0 4) = (1 : ℝ) • rhoG YP := by
    ext j; fin_cases j <;> simp [rhoG, crossV, nV] <;> ring
  have hsigV : crossV (nV YP 0 5 3) (nV YP 1 0 2) = (1 : ℝ) • sigG YP := by
    ext j; fin_cases j <;> simp [sigG, crossV, nV] <;> ring
  have hr1 : crossV (nV YP 5 3 2) (nV YP 6 0 4) ≠ 0 := by
    rw [hrhoV]; exact smul_ne_zero (by norm_num) (ne_zero_of_det_pos (LGr_051 a3 b3 c3 a4 b4 c4 s t h0251 h0451 h0456 g3 mg6 hs ht htm1 hstm1))
  have hs1 : crossV (nV YP 0 5 3) (nV YP 1 0 2) ≠ 0 := by
    rw [hsigV]; exact smul_ne_zero (by norm_num) (ne_zero_of_det_pos (LGs_536 a3 b3 c3 a4 b4 c4 s t h0346 hs ht hcc))
  refine pivValid_mk (collarPt a3 b3 c3 a4 b4 c4 s t) cycFA (rhoG YP) (sigG YP) (vq (nV YP 5 3 2) (nV YP 6 0 4)) (vq (nV YP 0 5 3) (nV YP 1 0 2)) ⟨0, 1, by decide, by decide⟩ ?_ ?_ ?_ ?_
  · intro i u hi hu
    fin_cases i <;> fin_cases u
    · exact (hi (by first | rfl | decide)).elim
    · exact ((LGr_051 a3 b3 c3 a4 b4 c4 s t h0251 h0451 h0456 g3 mg6 hs ht htm1 hstm1)).le
    · exact ((LGr_052 a3 b3 c3 a4 b4 c4 s t h0254 g3 mg6 hs ht htm1 hstm1)).le
    · exact ((LGr_053 a3 b3 c3 a4 b4 c4 s t h0254 h0346 hs ht htm1)).le
    · exact ((LGr_054 a3 b3 c3 a4 b4 c4 s t h0254 h0346 ht htm1)).le
    · exact (hu (by first | rfl | decide)).elim
    · exact ((LGr_056 a3 b3 c3 a4 b4 c4 s t h0254 h0346 g3 ht htm1)).le
    · exact ((LGr_530 a3 b3 c3 a4 b4 c4 s t h0254 h0346 hs ht htm1)).le
    · exact ((LGr_531 a3 b3 c3 a4 b4 c4 s t h0346 h2351 ht htm1)).le
    · exact le_of_eq (ZGr_532 a3 b3 c3 a4 b4 c4 s t ht).symm
    · exact (hu (by first | rfl | decide)).elim
    · exact ((LGr_534 a3 b3 c3 a4 b4 c4 s t h0254 h0346 ht htm1 hstm1)).le
    · exact (hi (by first | rfl | decide)).elim
    · exact ((LGr_536 a3 b3 c3 a4 b4 c4 s t h0346 h2356 ht htm1)).le
    · exact ((LGr_360 a3 b3 c3 a4 b4 c4 s t h0254 h0346 g3 ht htm1)).le
    · exact ((LGr_361 a3 b3 c3 a4 b4 c4 s t h0456 h2356 h2361 h2364 h3461 g1 g3 ht)).le
    · exact ((LGr_362 a3 b3 c3 a4 b4 c4 s t h2356 ht g1s)).le
    · exact (hi (by first | rfl | decide)).elim
    · exact ((LGr_364 a3 b3 c3 a4 b4 c4 s t h0346 g3 ht)).le
    · exact ((LGr_365 a3 b3 c3 a4 b4 c4 s t h0346 h2356 ht htm1)).le
    · exact (hu (by first | rfl | decide)).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact ((LGr_601 a3 b3 c3 a4 b4 c4 s t h0164 h0254 g3 ht htm1)).le
    · exact ((LGr_602 a3 b3 c3 a4 b4 c4 s t h0254 h0462 g3 ht htm1)).le
    · exact ((LGr_603 a3 b3 c3 a4 b4 c4 s t h0254 h0346 g3 ht htm1)).le
    · exact le_of_eq (ZGr_604 a3 b3 c3 a4 b4 c4 s t ht).symm
    · exact ((LGr_605 a3 b3 c3 a4 b4 c4 s t h0254 h0346 g3 ht htm1)).le
    · exact (hi (by first | rfl | decide)).elim
  · intro i
    fin_cases i
    · exact le_of_eq (ZGs_053 a3 b3 c3 a4 b4 c4 s t ht).symm
    · exact ((LGs_536 a3 b3 c3 a4 b4 c4 s t h0346 hs ht hcc)).le
    · exact ((LGs_360 a3 b3 c3 a4 b4 c4 s t h0123 h0346 hs ht)).le
    · exact ((LGs_605 a3 b3 c3 a4 b4 c4 s t h0125 h0346 hs ht)).le
  · intro i u hi hu hz
    fin_cases i <;> fin_cases u
    · exact (hi (by first | rfl | decide)).elim
    · exact (((LGr_051 a3 b3 c3 a4 b4 c4 s t h0251 h0451 h0456 g3 mg6 hs ht htm1 hstm1)).ne' hz).elim
    · exact (((LGr_052 a3 b3 c3 a4 b4 c4 s t h0254 g3 mg6 hs ht htm1 hstm1)).ne' hz).elim
    · exact (((LGr_053 a3 b3 c3 a4 b4 c4 s t h0254 h0346 hs ht htm1)).ne' hz).elim
    · exact (((LGr_054 a3 b3 c3 a4 b4 c4 s t h0254 h0346 ht htm1)).ne' hz).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact (((LGr_056 a3 b3 c3 a4 b4 c4 s t h0254 h0346 g3 ht htm1)).ne' hz).elim
    · exact (((LGr_530 a3 b3 c3 a4 b4 c4 s t h0254 h0346 hs ht htm1)).ne' hz).elim
    · exact (((LGr_531 a3 b3 c3 a4 b4 c4 s t h0346 h2351 ht htm1)).ne' hz).elim
    · exact (PGr_532 a3 b3 c3 a4 b4 c4 s t ht hr1)
    · exact (hu (by first | rfl | decide)).elim
    · exact (((LGr_534 a3 b3 c3 a4 b4 c4 s t h0254 h0346 ht htm1 hstm1)).ne' hz).elim
    · exact (hi (by first | rfl | decide)).elim
    · exact (((LGr_536 a3 b3 c3 a4 b4 c4 s t h0346 h2356 ht htm1)).ne' hz).elim
    · exact (((LGr_360 a3 b3 c3 a4 b4 c4 s t h0254 h0346 g3 ht htm1)).ne' hz).elim
    · exact (((LGr_361 a3 b3 c3 a4 b4 c4 s t h0456 h2356 h2361 h2364 h3461 g1 g3 ht)).ne' hz).elim
    · exact (((LGr_362 a3 b3 c3 a4 b4 c4 s t h2356 ht g1s)).ne' hz).elim
    · exact (hi (by first | rfl | decide)).elim
    · exact (((LGr_364 a3 b3 c3 a4 b4 c4 s t h0346 g3 ht)).ne' hz).elim
    · exact (((LGr_365 a3 b3 c3 a4 b4 c4 s t h0346 h2356 ht htm1)).ne' hz).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact (((LGr_601 a3 b3 c3 a4 b4 c4 s t h0164 h0254 g3 ht htm1)).ne' hz).elim
    · exact (((LGr_602 a3 b3 c3 a4 b4 c4 s t h0254 h0462 g3 ht htm1)).ne' hz).elim
    · exact (((LGr_603 a3 b3 c3 a4 b4 c4 s t h0254 h0346 g3 ht htm1)).ne' hz).elim
    · exact (PGr_604 a3 b3 c3 a4 b4 c4 s t ht hr1)
    · exact (((LGr_605 a3 b3 c3 a4 b4 c4 s t h0254 h0346 g3 ht htm1)).ne' hz).elim
    · exact (hi (by first | rfl | decide)).elim
  · intro i hz
    fin_cases i
    · exact (PGs_053 a3 b3 c3 a4 b4 c4 s t ht hs1)
    · exact (((LGs_536 a3 b3 c3 a4 b4 c4 s t h0346 hs ht hcc)).ne' hz).elim
    · exact (((LGs_360 a3 b3 c3 a4 b4 c4 s t h0123 h0346 hs ht)).ne' hz).elim
    · exact (((LGs_605 a3 b3 c3 a4 b4 c4 s t h0125 h0346 hs ht)).ne' hz).elim

theorem LJr_012 (hs : 0 < s) (ht : 0 < t) (PhiAs : 0 < -a3*b4*c3 - a3*c3*c4 + a3*c4 + a4*b3*c3 + a4*c3^2 - a4*c3 - b3*c3 + b3*c4 - c3^2 + c3*c4 + c3 - c4) :
    0 < (Matrix.of ![YP 1 - YP 0, YP 2 - YP 0, rhoJ YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (s) * (-a3*b4*c3 - a3*c3*c4 + a3*c4 + a4*b3*c3 + a4*c3^2 - a4*c3 - b3*c3 + b3*c4 - c3^2 + c3*c4 + c3 - c4)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) hs) PhiAs) ht)
  convert key using 1
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LJr_013 (h0341 : 0 < b3*c4 - b4*c3) (h2360 : 0 < a3 + b3 + c3 - 1) (hs : 0 < s) (ht : 0 < t) :
    0 < (Matrix.of ![YP 1 - YP 0, YP 3 - YP 0, rhoJ YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (b3*c4 - b4*c3) * (s) * (a3 + b3 + c3 - 1)) / ((t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0341) hs) h2360) ht)
  convert key using 1
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LJr_014 (h0341 : 0 < b3*c4 - b4*c3) (h0462 : 0 < a4 + b4 + c4 - 1) (hs : 0 < s) (ht : 0 < t) (ha3Z : 0 < a3*b4 + a3*c4 - a4*b3 - a4*c3 + b3 - b4 + c3 - c4) :
    0 < (Matrix.of ![YP 1 - YP 0, YP 4 - YP 0, rhoJ YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (b3*c4 - b4*c3) * (s) * (a3*b4 + a3*c4 - a4*b3 - a4*c3 + a4 + b3 + c3 - 1)) / ((t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0341) hs) (dJr01w4 a3 b3 c3 a4 b4 c4 s t h0462 ha3Z)) ht)
  convert key using 1
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LJr_015 (h0124 : 0 < c4) (h0125 : 0 < c3 - c4*s) (h0341 : 0 < b3*c4 - b4*c3) (h0462 : 0 < a4 + b4 + c4 - 1) (hs : 0 < s) (ht : 0 < t) (PhiA : 0 ≤ -a3*b4*c3 - a3*c3*c4 + a3*c4 + a4*b3*c3 + a4*c3^2 - a4*c3 - b3*c3 + b3*c4 - c3^2 + c3*c4 + c3 - c4) (ha3Z : 0 < a3*b4 + a3*c4 - a4*b3 - a4*c3 + b3 - b4 + c3 - c4) :
    0 < (Matrix.of ![YP 1 - YP 0, YP 5 - YP 0, rhoJ YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (b3*c4 - b4*c3) * (s) * (-a3*b4*s - a3*c4*s + a3 + a4*b3*s + a4*c3*s - a4*s - b3*s + b3 - c3*s + c3 + s - 1)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0341) hs) (dJU5 a3 b3 c3 a4 b4 c4 s t h0124 h0125 h0462 PhiA ha3Z)) (mul_pos ht ht))
  convert key using 1
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LJr_016 (hs : 0 < s) (ht : 0 < t) (PhiBs : 0 < a3*b3*b4 + a3*b3*c4 - a3*b4 - a4*b3^2 - a4*b3*c3 + a4*b3 + b3^2 - b3*b4 + b3*c3 - b3 - b4*c3 + b4) :
    0 < (Matrix.of ![YP 1 - YP 0, YP 6 - YP 0, rhoJ YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (s) * (a3*b3*b4 + a3*b3*c4 - a3*b4 - a4*b3^2 - a4*b3*c3 + a4*b3 + b3^2 - b3*b4 + b3*c3 - b3 - b4*c3 + b4)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) hs) PhiBs) ht)
  convert key using 1
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LJr_120 (hs : 0 < s) (ht : 0 < t) (PhiAs : 0 < -a3*b4*c3 - a3*c3*c4 + a3*c4 + a4*b3*c3 + a4*c3^2 - a4*c3 - b3*c3 + b3*c4 - c3^2 + c3*c4 + c3 - c4) :
    0 < (Matrix.of ![YP 2 - YP 1, YP 0 - YP 1, rhoJ YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (s) * (-a3*b4*c3 - a3*c3*c4 + a3*c4 + a4*b3*c3 + a4*c3^2 - a4*c3 - b3*c3 + b3*c4 - c3^2 + c3*c4 + c3 - c4)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) hs) PhiAs) ht)
  convert key using 1
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LJr_123 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h1263 : 0 < a3) (hs : 0 < s) (ht : 0 < t) :
    0 < (Matrix.of ![YP 2 - YP 1, YP 3 - YP 1, rhoJ YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (a3) * (s) * (a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4)) / ((t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h1263) hs) h0254) ht)
  convert key using 1
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LJr_124 (h0124 : 0 < c4) (h1263 : 0 < a3) (h1264 : 0 < a4) (hs : 0 < s) (ht : 0 < t) (PhiA : 0 ≤ -a3*b4*c3 - a3*c3*c4 + a3*c4 + a4*b3*c3 + a4*c3^2 - a4*c3 - b3*c3 + b3*c4 - c3^2 + c3*c4 + c3 - c4) (ha3Z : 0 < a3*b4 + a3*c4 - a4*b3 - a4*c3 + b3 - b4 + c3 - c4) :
    0 < (Matrix.of ![YP 2 - YP 1, YP 4 - YP 1, rhoJ YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (s) * (a3^2*b4*c4 + a3^2*c4^2 - a3*a4*b3*c4 - a3*a4*b4*c3 - 2*a3*a4*c3*c4 + a3*a4*c4 + a3*b3*c4 - a3*b4*c4 + a3*c3*c4 - a3*c4^2 + a4^2*b3*c3 + a4^2*c3^2 - a4^2*c3 - a4*b3*c3 + a4*b3*c4 - a4*c3^2 + a4*c3*c4 + a4*c3 - a4*c4)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) hs) (dJr12w4 a3 b3 c3 a4 b4 c4 s t h0124 h1263 h1264 PhiA ha3Z)) ht)
  convert key using 1
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LJr_125 (h0125 : 0 < c3 - c4*s) (h1263 : 0 < a3) (h1265 : 0 < a3 - a4*s + s + t - 1) (hs : 0 < s) (ht : 0 < t) (PhiA : 0 ≤ -a3*b4*c3 - a3*c3*c4 + a3*c4 + a4*b3*c3 + a4*c3^2 - a4*c3 - b3*c3 + b3*c4 - c3^2 + c3*c4 + c3 - c4) (ha3Z : 0 < a3*b4 + a3*c4 - a4*b3 - a4*c3 + b3 - b4 + c3 - c4) :
    0 < (Matrix.of ![YP 2 - YP 1, YP 5 - YP 1, rhoJ YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (s) * (-a3^2*b4*c4*s - a3^2*c4^2*s + a3^2*c4 + a3*a4*b3*c4*s + a3*a4*b4*c3*s + 2*a3*a4*c3*c4*s - a3*a4*c3 - a3*a4*c4*s - a3*b3*c4*s + a3*b3*c4 - a3*b4*c3*s - a3*b4*c3*t + a3*b4*c4*s - 2*a3*c3*c4*s - a3*c3*c4*t + a3*c3*c4 + a3*c3 + a3*c4^2*s + a3*c4*s + a3*c4*t - 2*a3*c4 - a4^2*b3*c3*s - a4^2*c3^2*s + a4^2*c3*s + 2*a4*b3*c3*s + a4*b3*c3*t - a4*b3*c3 - a4*b3*c4*s + 2*a4*c3^2*s + a4*c3^2*t - a4*c3^2 - a4*c3*c4*s - 2*a4*c3*s - a4*c3*t + a4*c3 + a4*c4*s - b3*c3*s - b3*c3*t + b3*c3 + b3*c4*s + b3*c4*t - b3*c4 - c3^2*s - c3^2*t + c3^2 + c3*c4*s + c3*c4*t - c3*c4 + c3*s + c3*t - c3 - c4*s - c4*t + c4)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) hs) (dJr12w5 a3 b3 c3 a4 b4 c4 s t h0125 h1263 h1265 PhiA ha3Z)) (mul_pos ht ht))
  convert key using 1
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LJr_126 (h1263 : 0 < a3) (hs : 0 < s) (ht : 0 < t) (ha3Z : 0 < a3*b4 + a3*c4 - a4*b3 - a4*c3 + b3 - b4 + c3 - c4) :
    0 < (Matrix.of ![YP 2 - YP 1, YP 6 - YP 1, rhoJ YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (a3) * (s) * (a3*b4 + a3*c4 - a4*b3 - a4*c3 + b3 - b4 + c3 - c4)) / ((t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h1263) hs) ha3Z) ht)
  convert key using 1
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LJr_230 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h2360 : 0 < a3 + b3 + c3 - 1) (hs : 0 < s) (ht : 0 < t) :
    0 < (Matrix.of ![YP 3 - YP 2, YP 0 - YP 2, rhoJ YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (s) * (a3 + b3 + c3 - 1) * (a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4)) / ((t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) hs) h2360) h0254) ht)
  convert key using 1
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LJr_231 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h1263 : 0 < a3) (hs : 0 < s) (ht : 0 < t) :
    0 < (Matrix.of ![YP 3 - YP 2, YP 1 - YP 2, rhoJ YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (a3) * (s) * (a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4)) / ((t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h1263) hs) h0254) ht)
  convert key using 1
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LJr_234 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (hs : 0 < s) (ht : 0 < t) :
    0 < (Matrix.of ![YP 3 - YP 2, YP 4 - YP 2, rhoJ YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (s) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) * (a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4)) / ((t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) hs) h2364) h0254) ht)
  convert key using 1
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LJr_235 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h2356 : 0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1) (hs : 0 < s) (ht : 0 < t) :
    0 < (Matrix.of ![YP 3 - YP 2, YP 5 - YP 2, rhoJ YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) * (s) * (a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0254) hs) h2356) (mul_pos ht ht))
  convert key using 1
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem ZJr_236 (ht : 0 < t) :
    (Matrix.of ![YP 3 - YP 2, YP 6 - YP 2, rhoJ YP]).det = 0 := by
  have htn : t ≠ 0 := ht.ne'
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem PJr_236 (ht : 0 < t) (hr : crossV (nV YP 2 3 6) (nV YP 3 5 0) ≠ 0) :
    0 < (Matrix.of ![YP 3 - YP 2, YP 6 - YP 2, vq (nV YP 2 3 6) (nV YP 3 5 0)]).det := by
  have htn : t ≠ 0 := ht.ne'
  have hc : 0 < (1 : ℝ) := (by norm_num : (0:ℝ) < 1)
  have hcr : crossV (YP 3 - YP 2) (YP 6 - YP 2) = ((1 : ℝ)) • (nV YP 2 3 6) := by
    show nV YP 2 3 6 = ((1 : ℝ)) • (nV YP 2 3 6)
    ext j; fin_cases j <;> simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;> field_simp <;> ring
  exact tie_pos1 hc hcr hr

theorem ZJr_350 (ht : 0 < t) :
    (Matrix.of ![YP 5 - YP 3, YP 0 - YP 3, rhoJ YP]).det = 0 := by
  have htn : t ≠ 0 := ht.ne'
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem PJr_350 (ht : 0 < t) (hr : crossV (nV YP 2 3 6) (nV YP 3 5 0) ≠ 0) :
    0 < (Matrix.of ![YP 5 - YP 3, YP 0 - YP 3, vq (nV YP 2 3 6) (nV YP 3 5 0)]).det := by
  have htn : t ≠ 0 := ht.ne'
  have hc : 0 < (1 : ℝ) := (by norm_num : (0:ℝ) < 1)
  have hcr : crossV (YP 5 - YP 3) (YP 0 - YP 3) = ((1 : ℝ)) • (nV YP 3 5 0) := by
    show nV YP 3 5 0 = ((1 : ℝ)) • (nV YP 3 5 0)
    ext j; fin_cases j <;> simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;> field_simp <;> ring
  exact tie_pos2 hc hcr hr

theorem LJr_351 (h0341 : 0 < b3*c4 - b4*c3) (h2356 : 0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1) (hs : 0 < s) (ht : 0 < t) :
    0 < (Matrix.of ![YP 5 - YP 3, YP 1 - YP 3, rhoJ YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (b3*c4 - b4*c3) * (s) * (a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0341) hs) h2356) (mul_pos ht ht))
  convert key using 1
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LJr_352 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h2356 : 0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1) (hs : 0 < s) (ht : 0 < t) :
    0 < (Matrix.of ![YP 5 - YP 3, YP 2 - YP 3, rhoJ YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) * (s) * (a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0254) hs) h2356) (mul_pos ht ht))
  convert key using 1
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem ZJr_354 (ht : 0 < t) :
    (Matrix.of ![YP 5 - YP 3, YP 4 - YP 3, rhoJ YP]).det = 0 := by
  have htn : t ≠ 0 := ht.ne'
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem PJr_354 (hs : 0 < s) (ht : 0 < t) (hstm1 : 0 < s + t - 1) (hr : crossV (nV YP 2 3 6) (nV YP 3 5 0) ≠ 0) :
    0 < (Matrix.of ![YP 5 - YP 3, YP 4 - YP 3, vq (nV YP 2 3 6) (nV YP 3 5 0)]).det := by
  have htn : t ≠ 0 := ht.ne'
  have hc : 0 < ((1 : ℝ) * (s + t - 1)) / ((s)) := (div_pos (mul_pos (by norm_num : (0:ℝ) < 1) hstm1) hs)
  have hdn0 : (s) ≠ 0 := hs.ne'
  have hcr : crossV (YP 5 - YP 3) (YP 4 - YP 3) = (((1 : ℝ) * (s + t - 1)) / ((s))) • (nV YP 3 5 0) := by
    show nV YP 3 5 4 = (((1 : ℝ) * (s + t - 1)) / ((s))) • (nV YP 3 5 0)
    ext j; fin_cases j <;> simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;> field_simp <;> ring
  exact tie_pos2 hc hcr hr

theorem LJr_356 (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (h2356 : 0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1) (hs : 0 < s) (ht : 0 < t) :
    0 < (Matrix.of ![YP 5 - YP 3, YP 6 - YP 3, rhoJ YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (s) * (a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0346) hs) h2356) (mul_pos ht ht))
  convert key using 1
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LJr_501 (h0124 : 0 < c4) (h0125 : 0 < c3 - c4*s) (h0341 : 0 < b3*c4 - b4*c3) (h0462 : 0 < a4 + b4 + c4 - 1) (hs : 0 < s) (ht : 0 < t) (PhiA : 0 ≤ -a3*b4*c3 - a3*c3*c4 + a3*c4 + a4*b3*c3 + a4*c3^2 - a4*c3 - b3*c3 + b3*c4 - c3^2 + c3*c4 + c3 - c4) (ha3Z : 0 < a3*b4 + a3*c4 - a4*b3 - a4*c3 + b3 - b4 + c3 - c4) :
    0 < (Matrix.of ![YP 0 - YP 5, YP 1 - YP 5, rhoJ YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (b3*c4 - b4*c3) * (s) * (-a3*b4*s - a3*c4*s + a3 + a4*b3*s + a4*c3*s - a4*s - b3*s + b3 - c3*s + c3 + s - 1)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0341) hs) (dJU5 a3 b3 c3 a4 b4 c4 s t h0124 h0125 h0462 PhiA ha3Z)) (mul_pos ht ht))
  convert key using 1
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LJr_502 (h0124 : 0 < c4) (h0125 : 0 < c3 - c4*s) (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h0462 : 0 < a4 + b4 + c4 - 1) (hs : 0 < s) (ht : 0 < t) (PhiA : 0 ≤ -a3*b4*c3 - a3*c3*c4 + a3*c4 + a4*b3*c3 + a4*c3^2 - a4*c3 - b3*c3 + b3*c4 - c3^2 + c3*c4 + c3 - c4) (ha3Z : 0 < a3*b4 + a3*c4 - a4*b3 - a4*c3 + b3 - b4 + c3 - c4) :
    0 < (Matrix.of ![YP 0 - YP 5, YP 2 - YP 5, rhoJ YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) * (s) * (-a3*b4*s - a3*c4*s + a3 + a4*b3*s + a4*c3*s - a4*s - b3*s + b3 - c3*s + c3 + s - 1)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0254) hs) (dJU5 a3 b3 c3 a4 b4 c4 s t h0124 h0125 h0462 PhiA ha3Z)) (mul_pos ht ht))
  convert key using 1
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem ZJr_503 (ht : 0 < t) :
    (Matrix.of ![YP 0 - YP 5, YP 3 - YP 5, rhoJ YP]).det = 0 := by
  have htn : t ≠ 0 := ht.ne'
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem PJr_503 (ht : 0 < t) (hr : crossV (nV YP 2 3 6) (nV YP 3 5 0) ≠ 0) :
    0 < (Matrix.of ![YP 0 - YP 5, YP 3 - YP 5, vq (nV YP 2 3 6) (nV YP 3 5 0)]).det := by
  have htn : t ≠ 0 := ht.ne'
  have hc : 0 < (1 : ℝ) := (by norm_num : (0:ℝ) < 1)
  have hcr : crossV (YP 0 - YP 5) (YP 3 - YP 5) = ((1 : ℝ)) • (nV YP 3 5 0) := by
    show nV YP 5 0 3 = ((1 : ℝ)) • (nV YP 3 5 0)
    ext j; fin_cases j <;> simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;> field_simp <;> ring
  exact tie_pos2 hc hcr hr

theorem ZJr_504 (ht : 0 < t) :
    (Matrix.of ![YP 0 - YP 5, YP 4 - YP 5, rhoJ YP]).det = 0 := by
  have htn : t ≠ 0 := ht.ne'
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem PJr_504 (hs : 0 < s) (ht : 0 < t) (hr : crossV (nV YP 2 3 6) (nV YP 3 5 0) ≠ 0) :
    0 < (Matrix.of ![YP 0 - YP 5, YP 4 - YP 5, vq (nV YP 2 3 6) (nV YP 3 5 0)]).det := by
  have htn : t ≠ 0 := ht.ne'
  have hc : 0 < ((1 : ℝ)) / ((s)) := (div_pos (by norm_num : (0:ℝ) < 1) hs)
  have hdn0 : (s) ≠ 0 := hs.ne'
  have hcr : crossV (YP 0 - YP 5) (YP 4 - YP 5) = (((1 : ℝ)) / ((s))) • (nV YP 3 5 0) := by
    show nV YP 5 0 4 = (((1 : ℝ)) / ((s))) • (nV YP 3 5 0)
    ext j; fin_cases j <;> simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;> field_simp <;> ring
  exact tie_pos2 hc hcr hr

theorem LJr_506 (h0124 : 0 < c4) (h0125 : 0 < c3 - c4*s) (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (h0462 : 0 < a4 + b4 + c4 - 1) (hs : 0 < s) (ht : 0 < t) (PhiA : 0 ≤ -a3*b4*c3 - a3*c3*c4 + a3*c4 + a4*b3*c3 + a4*c3^2 - a4*c3 - b3*c3 + b3*c4 - c3^2 + c3*c4 + c3 - c4) (ha3Z : 0 < a3*b4 + a3*c4 - a4*b3 - a4*c3 + b3 - b4 + c3 - c4) :
    0 < (Matrix.of ![YP 0 - YP 5, YP 6 - YP 5, rhoJ YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (s) * (-a3*b4*s - a3*c4*s + a3 + a4*b3*s + a4*c3*s - a4*s - b3*s + b3 - c3*s + c3 + s - 1)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0346) hs) (dJU5 a3 b3 c3 a4 b4 c4 s t h0124 h0125 h0462 PhiA ha3Z)) (mul_pos ht ht))
  convert key using 1
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LJs_012 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (hs : 0 < s) (ht : 0 < t) (hcc : 0 < c3*t - c3 + c4*s) :
    0 < (Matrix.of ![YP 1 - YP 0, YP 2 - YP 0, sigJ YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) * (s) * (c3*t - c3 + c4*s)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0254) hs) hcc) (mul_pos ht ht))
  convert key using 1
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LJs_123 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h2351 : 0 < a3*c4*s - a4*c3*s + c3*s + c3*t - c3) (hs : 0 < s) (ht : 0 < t) :
    0 < (Matrix.of ![YP 2 - YP 1, YP 3 - YP 1, sigJ YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) * (s) * (a3*c4*s - a4*c3*s + c3*s + c3*t - c3)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0254) hs) h2351) (mul_pos ht ht))
  convert key using 1
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem ZJs_235 (ht : 0 < t) :
    (Matrix.of ![YP 3 - YP 2, YP 5 - YP 2, sigJ YP]).det = 0 := by
  have htn : t ≠ 0 := ht.ne'
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem PJs_235 (ht : 0 < t) (hr : crossV (nV YP 2 3 5) (nV YP 3 5 0) ≠ 0) :
    0 < (Matrix.of ![YP 3 - YP 2, YP 5 - YP 2, vq (nV YP 2 3 5) (nV YP 3 5 0)]).det := by
  have htn : t ≠ 0 := ht.ne'
  have hc : 0 < (1 : ℝ) := (by norm_num : (0:ℝ) < 1)
  have hcr : crossV (YP 3 - YP 2) (YP 5 - YP 2) = ((1 : ℝ)) • (nV YP 2 3 5) := by
    show nV YP 2 3 5 = ((1 : ℝ)) • (nV YP 2 3 5)
    ext j; fin_cases j <;> simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;> field_simp <;> ring
  exact tie_pos1 hc hcr hr

theorem ZJs_350 (ht : 0 < t) :
    (Matrix.of ![YP 5 - YP 3, YP 0 - YP 3, sigJ YP]).det = 0 := by
  have htn : t ≠ 0 := ht.ne'
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem PJs_350 (ht : 0 < t) (hr : crossV (nV YP 2 3 5) (nV YP 3 5 0) ≠ 0) :
    0 < (Matrix.of ![YP 5 - YP 3, YP 0 - YP 3, vq (nV YP 2 3 5) (nV YP 3 5 0)]).det := by
  have htn : t ≠ 0 := ht.ne'
  have hc : 0 < (1 : ℝ) := (by norm_num : (0:ℝ) < 1)
  have hcr : crossV (YP 5 - YP 3) (YP 0 - YP 3) = ((1 : ℝ)) • (nV YP 3 5 0) := by
    show nV YP 3 5 0 = ((1 : ℝ)) • (nV YP 3 5 0)
    ext j; fin_cases j <;> simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;> field_simp <;> ring
  exact tie_pos2 hc hcr hr

theorem LJs_501 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h0341 : 0 < b3*c4 - b4*c3) (hs : 0 < s) (ht : 0 < t) :
    0 < (Matrix.of ![YP 0 - YP 5, YP 1 - YP 5, sigJ YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (b3*c4 - b4*c3) * (s) * (s) * (a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0341) hs) hs) h0254) (mul_pos ht ht))
  convert key using 1
  simp only [rhoJ, sigJ, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem validJ_core (h0124 : 0 < c4) (h0125 : 0 < c3 - c4*s) (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h0341 : 0 < b3*c4 - b4*c3) (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (h0462 : 0 < a4 + b4 + c4 - 1) (h1263 : 0 < a3) (h1264 : 0 < a4) (h1265 : 0 < a3 - a4*s + s + t - 1) (h2351 : 0 < a3*c4*s - a4*c3*s + c3*s + c3*t - c3) (h2356 : 0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1) (h2360 : 0 < a3 + b3 + c3 - 1) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (hs : 0 < s) (ht : 0 < t) (hstm1 : 0 < s + t - 1) (hcc : 0 < c3*t - c3 + c4*s) (ha3Z : 0 < a3*b4 + a3*c4 - a4*b3 - a4*c3 + b3 - b4 + c3 - c4) (PhiAs : 0 < -a3*b4*c3 - a3*c3*c4 + a3*c4 + a4*b3*c3 + a4*c3^2 - a4*c3 - b3*c3 + b3*c4 - c3^2 + c3*c4 + c3 - c4) (PhiBs : 0 < a3*b3*b4 + a3*b3*c4 - a3*b4 - a4*b3^2 - a4*b3*c3 + a4*b3 + b3^2 - b3*b4 + b3*c3 - b3 - b4*c3 + b4) :
    ∃ q s0, PivValid (collarPt a3 b3 c3 a4 b4 c4 s t) cycJ (rhoJ (collarPt a3 b3 c3 a4 b4 c4 s t)) (sigJ (collarPt a3 b3 c3 a4 b4 c4 s t)) q s0 := by
  have htn : t ≠ 0 := ht.ne'
  have PhiA : 0 ≤ -a3*b4*c3 - a3*c3*c4 + a3*c4 + a4*b3*c3 + a4*c3^2 - a4*c3 - b3*c3 + b3*c4 - c3^2 + c3*c4 + c3 - c4 := PhiAs.le
  have PhiB : 0 ≤ a3*b3*b4 + a3*b3*c4 - a3*b4 - a4*b3^2 - a4*b3*c3 + a4*b3 + b3^2 - b3*b4 + b3*c3 - b3 - b4*c3 + b4 := PhiBs.le
  have hrhoV : crossV (nV YP 2 3 6) (nV YP 3 5 0) = (1 : ℝ) • rhoJ YP := by
    ext j; fin_cases j <;> simp [rhoJ, crossV, nV] <;> ring
  have hsigV : crossV (nV YP 2 3 5) (nV YP 3 5 0) = (-1 : ℝ) • sigJ YP := by
    ext j; fin_cases j <;> simp [sigJ, crossV, nV] <;> ring
  have hr1 : crossV (nV YP 2 3 6) (nV YP 3 5 0) ≠ 0 := by
    rw [hrhoV]; exact smul_ne_zero (by norm_num) (ne_zero_of_det_pos (LJr_012 a3 b3 c3 a4 b4 c4 s t hs ht PhiAs))
  have hs1 : crossV (nV YP 2 3 5) (nV YP 3 5 0) ≠ 0 := by
    rw [hsigV]; exact smul_ne_zero (by norm_num) (ne_zero_of_det_pos (LJs_012 a3 b3 c3 a4 b4 c4 s t h0254 hs ht hcc))
  refine pivValid_mk (collarPt a3 b3 c3 a4 b4 c4 s t) cycJ (rhoJ YP) (sigJ YP) (vq (nV YP 2 3 6) (nV YP 3 5 0)) (vq (nV YP 2 3 5) (nV YP 3 5 0)) ⟨0, 4, by decide, by decide⟩ ?_ ?_ ?_ ?_
  · intro i u hi hu
    fin_cases i <;> fin_cases u
    · exact (hi (by first | rfl | decide)).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact ((LJr_012 a3 b3 c3 a4 b4 c4 s t hs ht PhiAs)).le
    · exact ((LJr_013 a3 b3 c3 a4 b4 c4 s t h0341 h2360 hs ht)).le
    · exact ((LJr_014 a3 b3 c3 a4 b4 c4 s t h0341 h0462 hs ht ha3Z)).le
    · exact ((LJr_015 a3 b3 c3 a4 b4 c4 s t h0124 h0125 h0341 h0462 hs ht PhiA ha3Z)).le
    · exact ((LJr_016 a3 b3 c3 a4 b4 c4 s t hs ht PhiBs)).le
    · exact ((LJr_120 a3 b3 c3 a4 b4 c4 s t hs ht PhiAs)).le
    · exact (hi (by first | rfl | decide)).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact ((LJr_123 a3 b3 c3 a4 b4 c4 s t h0254 h1263 hs ht)).le
    · exact ((LJr_124 a3 b3 c3 a4 b4 c4 s t h0124 h1263 h1264 hs ht PhiA ha3Z)).le
    · exact ((LJr_125 a3 b3 c3 a4 b4 c4 s t h0125 h1263 h1265 hs ht PhiA ha3Z)).le
    · exact ((LJr_126 a3 b3 c3 a4 b4 c4 s t h1263 hs ht ha3Z)).le
    · exact ((LJr_230 a3 b3 c3 a4 b4 c4 s t h0254 h2360 hs ht)).le
    · exact ((LJr_231 a3 b3 c3 a4 b4 c4 s t h0254 h1263 hs ht)).le
    · exact (hi (by first | rfl | decide)).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact ((LJr_234 a3 b3 c3 a4 b4 c4 s t h0254 h2364 hs ht)).le
    · exact ((LJr_235 a3 b3 c3 a4 b4 c4 s t h0254 h2356 hs ht)).le
    · exact le_of_eq (ZJr_236 a3 b3 c3 a4 b4 c4 s t ht).symm
    · exact le_of_eq (ZJr_350 a3 b3 c3 a4 b4 c4 s t ht).symm
    · exact ((LJr_351 a3 b3 c3 a4 b4 c4 s t h0341 h2356 hs ht)).le
    · exact ((LJr_352 a3 b3 c3 a4 b4 c4 s t h0254 h2356 hs ht)).le
    · exact (hi (by first | rfl | decide)).elim
    · exact le_of_eq (ZJr_354 a3 b3 c3 a4 b4 c4 s t ht).symm
    · exact (hu (by first | rfl | decide)).elim
    · exact ((LJr_356 a3 b3 c3 a4 b4 c4 s t h0346 h2356 hs ht)).le
    · exact (hu (by first | rfl | decide)).elim
    · exact ((LJr_501 a3 b3 c3 a4 b4 c4 s t h0124 h0125 h0341 h0462 hs ht PhiA ha3Z)).le
    · exact ((LJr_502 a3 b3 c3 a4 b4 c4 s t h0124 h0125 h0254 h0462 hs ht PhiA ha3Z)).le
    · exact le_of_eq (ZJr_503 a3 b3 c3 a4 b4 c4 s t ht).symm
    · exact le_of_eq (ZJr_504 a3 b3 c3 a4 b4 c4 s t ht).symm
    · exact (hi (by first | rfl | decide)).elim
    · exact ((LJr_506 a3 b3 c3 a4 b4 c4 s t h0124 h0125 h0346 h0462 hs ht PhiA ha3Z)).le
  · intro i
    fin_cases i
    · exact ((LJs_012 a3 b3 c3 a4 b4 c4 s t h0254 hs ht hcc)).le
    · exact ((LJs_123 a3 b3 c3 a4 b4 c4 s t h0254 h2351 hs ht)).le
    · exact le_of_eq (ZJs_235 a3 b3 c3 a4 b4 c4 s t ht).symm
    · exact le_of_eq (ZJs_350 a3 b3 c3 a4 b4 c4 s t ht).symm
    · exact ((LJs_501 a3 b3 c3 a4 b4 c4 s t h0254 h0341 hs ht)).le
  · intro i u hi hu hz
    fin_cases i <;> fin_cases u
    · exact (hi (by first | rfl | decide)).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact (((LJr_012 a3 b3 c3 a4 b4 c4 s t hs ht PhiAs)).ne' hz).elim
    · exact (((LJr_013 a3 b3 c3 a4 b4 c4 s t h0341 h2360 hs ht)).ne' hz).elim
    · exact (((LJr_014 a3 b3 c3 a4 b4 c4 s t h0341 h0462 hs ht ha3Z)).ne' hz).elim
    · exact (((LJr_015 a3 b3 c3 a4 b4 c4 s t h0124 h0125 h0341 h0462 hs ht PhiA ha3Z)).ne' hz).elim
    · exact (((LJr_016 a3 b3 c3 a4 b4 c4 s t hs ht PhiBs)).ne' hz).elim
    · exact (((LJr_120 a3 b3 c3 a4 b4 c4 s t hs ht PhiAs)).ne' hz).elim
    · exact (hi (by first | rfl | decide)).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact (((LJr_123 a3 b3 c3 a4 b4 c4 s t h0254 h1263 hs ht)).ne' hz).elim
    · exact (((LJr_124 a3 b3 c3 a4 b4 c4 s t h0124 h1263 h1264 hs ht PhiA ha3Z)).ne' hz).elim
    · exact (((LJr_125 a3 b3 c3 a4 b4 c4 s t h0125 h1263 h1265 hs ht PhiA ha3Z)).ne' hz).elim
    · exact (((LJr_126 a3 b3 c3 a4 b4 c4 s t h1263 hs ht ha3Z)).ne' hz).elim
    · exact (((LJr_230 a3 b3 c3 a4 b4 c4 s t h0254 h2360 hs ht)).ne' hz).elim
    · exact (((LJr_231 a3 b3 c3 a4 b4 c4 s t h0254 h1263 hs ht)).ne' hz).elim
    · exact (hi (by first | rfl | decide)).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact (((LJr_234 a3 b3 c3 a4 b4 c4 s t h0254 h2364 hs ht)).ne' hz).elim
    · exact (((LJr_235 a3 b3 c3 a4 b4 c4 s t h0254 h2356 hs ht)).ne' hz).elim
    · exact (PJr_236 a3 b3 c3 a4 b4 c4 s t ht hr1)
    · exact (PJr_350 a3 b3 c3 a4 b4 c4 s t ht hr1)
    · exact (((LJr_351 a3 b3 c3 a4 b4 c4 s t h0341 h2356 hs ht)).ne' hz).elim
    · exact (((LJr_352 a3 b3 c3 a4 b4 c4 s t h0254 h2356 hs ht)).ne' hz).elim
    · exact (hi (by first | rfl | decide)).elim
    · exact (PJr_354 a3 b3 c3 a4 b4 c4 s t hs ht hstm1 hr1)
    · exact (hu (by first | rfl | decide)).elim
    · exact (((LJr_356 a3 b3 c3 a4 b4 c4 s t h0346 h2356 hs ht)).ne' hz).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact (((LJr_501 a3 b3 c3 a4 b4 c4 s t h0124 h0125 h0341 h0462 hs ht PhiA ha3Z)).ne' hz).elim
    · exact (((LJr_502 a3 b3 c3 a4 b4 c4 s t h0124 h0125 h0254 h0462 hs ht PhiA ha3Z)).ne' hz).elim
    · exact (PJr_503 a3 b3 c3 a4 b4 c4 s t ht hr1)
    · exact (PJr_504 a3 b3 c3 a4 b4 c4 s t hs ht hr1)
    · exact (hi (by first | rfl | decide)).elim
    · exact (((LJr_506 a3 b3 c3 a4 b4 c4 s t h0124 h0125 h0346 h0462 hs ht PhiA ha3Z)).ne' hz).elim
  · intro i hz
    fin_cases i
    · exact (((LJs_012 a3 b3 c3 a4 b4 c4 s t h0254 hs ht hcc)).ne' hz).elim
    · exact (((LJs_123 a3 b3 c3 a4 b4 c4 s t h0254 h2351 hs ht)).ne' hz).elim
    · exact (PJs_235 a3 b3 c3 a4 b4 c4 s t ht hs1)
    · exact (PJs_350 a3 b3 c3 a4 b4 c4 s t ht hs1)
    · exact (((LJs_501 a3 b3 c3 a4 b4 c4 s t h0254 h0341 hs ht)).ne' hz).elim

theorem LKr_041 (h0164 : 0 < b4) (h0341 : 0 < b3*c4 - b4*c3) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (ht : 0 < t) :
    0 < (Matrix.of ![YP 4 - YP 0, YP 1 - YP 0, rhoK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (b3*c4 - b4*c3 + b4) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) (dKr04w1 a3 b3 c3 a4 b4 c4 s t h0164 h0341)) h2364)
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LKr_042 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h0462 : 0 < a4 + b4 + c4 - 1) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (ht : 0 < t) :
    0 < (Matrix.of ![YP 4 - YP 0, YP 2 - YP 0, rhoK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) * (a3*c4 - a4*c3 + a4 + b3*c4 - b4*c3 + b4 + c3 - 1) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h2364) (dKr04w2 a3 b3 c3 a4 b4 c4 s t h0254 h0462))
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LKr_043 (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (ht : 0 < t) :
    0 < (Matrix.of ![YP 4 - YP 0, YP 3 - YP 0, rhoK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0346) h2364)
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LKr_045 (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (ht : 0 < t) :
    0 < (Matrix.of ![YP 4 - YP 0, YP 5 - YP 0, rhoK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0346) h2364) ht)
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LKr_046 (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (ht : 0 < t) :
    0 < (Matrix.of ![YP 4 - YP 0, YP 6 - YP 0, rhoK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0346) h2364)
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LKr_460 (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (ht : 0 < t) :
    0 < (Matrix.of ![YP 6 - YP 4, YP 0 - YP 4, rhoK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0346) h2364)
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LKr_461 (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (h3461 : 0 < -a3*b4 + a4*b3) (ht : 0 < t) :
    0 < (Matrix.of ![YP 6 - YP 4, YP 1 - YP 4, rhoK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (-a3*b4 + a4*b3) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h3461) h2364)
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LKr_462 (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (ht : 0 < t) :
    0 < (Matrix.of ![YP 6 - YP 4, YP 2 - YP 4, rhoK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h2364) h2364)
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem ZKr_463 (ht : 0 < t) :
    (Matrix.of ![YP 6 - YP 4, YP 3 - YP 4, rhoK YP]).det = 0 := by
  have htn : t ≠ 0 := ht.ne'
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem PKr_463 (ht : 0 < t) (hr : crossV (nV YP 4 6 3) (nV YP 6 2 3) ≠ 0) :
    0 < (Matrix.of ![YP 6 - YP 4, YP 3 - YP 4, vq (nV YP 4 6 3) (nV YP 6 2 3)]).det := by
  have htn : t ≠ 0 := ht.ne'
  have hc : 0 < (1 : ℝ) := (by norm_num : (0:ℝ) < 1)
  have hcr : crossV (YP 6 - YP 4) (YP 3 - YP 4) = ((1 : ℝ)) • (nV YP 4 6 3) := by
    show nV YP 4 6 3 = ((1 : ℝ)) • (nV YP 4 6 3)
    ext j; fin_cases j <;> simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;> field_simp <;> ring
  exact tie_pos1 hc hcr hr

theorem LKr_465 (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (ht : 0 < t) (hstm1 : 0 < s + t - 1) :
    0 < (Matrix.of ![YP 6 - YP 4, YP 5 - YP 4, rhoK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) * (s + t - 1)) / ((t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0346) h2364) hstm1) ht)
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LKr_620 (h2360 : 0 < a3 + b3 + c3 - 1) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (ht : 0 < t) :
    0 < (Matrix.of ![YP 2 - YP 6, YP 0 - YP 6, rhoK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (a3 + b3 + c3 - 1) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h2360) h2364)
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LKr_621 (h1263 : 0 < a3) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (ht : 0 < t) :
    0 < (Matrix.of ![YP 2 - YP 6, YP 1 - YP 6, rhoK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (a3) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h1263) h2364)
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem ZKr_623 (ht : 0 < t) :
    (Matrix.of ![YP 2 - YP 6, YP 3 - YP 6, rhoK YP]).det = 0 := by
  have htn : t ≠ 0 := ht.ne'
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem PKr_623 (ht : 0 < t) (hr : crossV (nV YP 4 6 3) (nV YP 6 2 3) ≠ 0) :
    0 < (Matrix.of ![YP 2 - YP 6, YP 3 - YP 6, vq (nV YP 4 6 3) (nV YP 6 2 3)]).det := by
  have htn : t ≠ 0 := ht.ne'
  have hc : 0 < (1 : ℝ) := (by norm_num : (0:ℝ) < 1)
  have hcr : crossV (YP 2 - YP 6) (YP 3 - YP 6) = ((1 : ℝ)) • (nV YP 6 2 3) := by
    show nV YP 6 2 3 = ((1 : ℝ)) • (nV YP 6 2 3)
    ext j; fin_cases j <;> simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;> field_simp <;> ring
  exact tie_pos2 hc hcr hr

theorem LKr_624 (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (ht : 0 < t) :
    0 < (Matrix.of ![YP 2 - YP 6, YP 4 - YP 6, rhoK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < (1 : ℝ) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h2364) h2364)
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LKr_625 (h2356 : 0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (ht : 0 < t) :
    0 < (Matrix.of ![YP 2 - YP 6, YP 5 - YP 6, rhoK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) * (a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h2364) h2356) ht)
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LKr_250 (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (g5 : 0 < a3*c4*s - a3 - a4*c3*s + a4*s + b3*c4*s - b3 - b4*c3*s + b4*s + c3*s - c3 - s + 1) (ht : 0 < t) :
    0 < (Matrix.of ![YP 5 - YP 2, YP 0 - YP 2, rhoK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) * (a3*c4*s - a3 - a4*c3*s + a4*s + b3*c4*s - b3 - b4*c3*s + b4*s + c3*s - c3 - s + 1)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h2364) g5) ht)
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LKr_251 (h2356 : 0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1) (h2360 : 0 < a3 + b3 + c3 - 1) (h2361 : 0 < a3) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (g5 : 0 < a3*c4*s - a3 - a4*c3*s + a4*s + b3*c4*s - b3 - b4*c3*s + b4*s + c3*s - c3 - s + 1) (ht : 0 < t) (hc3m1 : 0 < c3 - 1) :
    0 < (Matrix.of ![YP 5 - YP 2, YP 1 - YP 2, rhoK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) * (a3*c4*s - a3 - a4*c3*s + a4*s + c3*s + c3*t - c3 - s - t + 1)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h2364) (dKr25w1 a3 b3 c3 a4 b4 c4 s t h2356 h2360 h2361 g5 hc3m1)) ht)
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LKr_253 (h2356 : 0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (ht : 0 < t) :
    0 < (Matrix.of ![YP 5 - YP 2, YP 3 - YP 2, rhoK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) * (a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h2364) h2356) ht)
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LKr_254 (h2356 : 0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (mg6 : 0 < -a3*b4*s + a3*b4 + a3*c4*t - a3*t + a4*b3*s - a4*b3 - a4*c3*t + a4*t + b3*c4*s + b3*c4*t - b3*c4 - b3*s - b3*t + b3 - b4*c3*s - b4*c3*t + b4*c3 + b4*s + b4*t - b4) (ht : 0 < t) :
    0 < (Matrix.of ![YP 5 - YP 2, YP 4 - YP 2, rhoK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) * (a3*b4 + a3*c4*s + a3*c4*t - a3 - a4*b3 - a4*c3*s - a4*c3*t + a4*s + a4*t + b3*c4*s + b3*c4*t - b3*c4 - b4*c3*s - b4*c3*t + b4*c3 + b4*s + b4*t - b4 + c3*s + c3*t - c3 - s - t + 1)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h2364) (dKr25w4 a3 b3 c3 a4 b4 c4 s t h2356 mg6)) ht)
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LKr_256 (h2356 : 0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (ht : 0 < t) :
    0 < (Matrix.of ![YP 5 - YP 2, YP 6 - YP 2, rhoK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) * (a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h2364) h2356) ht)
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LKr_501 (h0123 : 0 < c3) (h0125 : 0 < c3 - c4*s) (h0163 : 0 < b3) (h0351 : 0 < b3*c4*s - b4*c3*s) (h1263 : 0 < a3) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (g5 : 0 < a3*c4*s - a3 - a4*c3*s + a4*s + b3*c4*s - b3 - b4*c3*s + b4*s + c3*s - c3 - s + 1) (hs : 0 < s) (ht : 0 < t) (hc3m1 : 0 < c3 - 1) (hb3c3m1 : 0 < b3 + c3 - 1) (PhiA : 0 ≤ -a3*b4*c3 - a3*c3*c4 + a3*c4 + a4*b3*c3 + a4*c3^2 - a4*c3 - b3*c3 + b3*c4 - c3^2 + c3*c4 + c3 - c4) :
    0 < (Matrix.of ![YP 0 - YP 5, YP 1 - YP 5, rhoK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) * (b3*c4*s - b3 - b4*c3*s + b4*s)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h2364) (dKr50w1 a3 b3 c3 a4 b4 c4 s t h0123 h0125 h0163 h0351 h1263 g5 hs hc3m1 hb3c3m1 PhiA)) ht)
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LKr_502 (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (g5 : 0 < a3*c4*s - a3 - a4*c3*s + a4*s + b3*c4*s - b3 - b4*c3*s + b4*s + c3*s - c3 - s + 1) (ht : 0 < t) :
    0 < (Matrix.of ![YP 0 - YP 5, YP 2 - YP 5, rhoK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) * (a3*c4*s - a3 - a4*c3*s + a4*s + b3*c4*s - b3 - b4*c3*s + b4*s + c3*s - c3 - s + 1)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h2364) g5) ht)
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LKr_503 (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (hs : 0 < s) (ht : 0 < t) :
    0 < (Matrix.of ![YP 0 - YP 5, YP 3 - YP 5, rhoK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (s) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4)) / ((t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) hs) h0346) h2364) ht)
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LKr_504 (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (ht : 0 < t) :
    0 < (Matrix.of ![YP 0 - YP 5, YP 4 - YP 5, rhoK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0346) h2364) ht)
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LKr_506 (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (hs : 0 < s) (ht : 0 < t) :
    0 < (Matrix.of ![YP 0 - YP 5, YP 6 - YP 5, rhoK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (s) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (-a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4)) / ((t)) := (div_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) hs) h0346) h2364) ht)
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem ZKs_046 (ht : 0 < t) :
    (Matrix.of ![YP 4 - YP 0, YP 6 - YP 0, sigK YP]).det = 0 := by
  have htn : t ≠ 0 := ht.ne'
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem PKs_046 (ht : 0 < t) (hr : crossV (nV YP 0 4 6) (nV YP 5 0 4) ≠ 0) :
    0 < (Matrix.of ![YP 4 - YP 0, YP 6 - YP 0, vq (nV YP 0 4 6) (nV YP 5 0 4)]).det := by
  have htn : t ≠ 0 := ht.ne'
  have hc : 0 < (1 : ℝ) := (by norm_num : (0:ℝ) < 1)
  have hcr : crossV (YP 4 - YP 0) (YP 6 - YP 0) = ((1 : ℝ)) • (nV YP 0 4 6) := by
    show nV YP 0 4 6 = ((1 : ℝ)) • (nV YP 0 4 6)
    ext j; fin_cases j <;> simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;> field_simp <;> ring
  exact tie_pos1 hc hcr hr

theorem LKs_462 (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (h0462 : 0 < a4 + b4 + c4 - 1) (ht : 0 < t) :
    0 < (Matrix.of ![YP 6 - YP 4, YP 2 - YP 4, sigK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (a4 + b4 + c4 - 1) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4)) / ((t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0462) h0346) ht)
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LKs_625 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (g3 : 0 < a3*b4*s - a3*c4*t + a3*c4 + a3*t - a3 - a4*b3*s + a4*c3*t - a4*c3 + a4*s - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 + b4*c3*s + b4*c3*t - b4*c3 + c4*s + c4*t - c4 - s - t + 1) (mg6 : 0 < -a3*b4*s + a3*b4 + a3*c4*t - a3*t + a4*b3*s - a4*b3 - a4*c3*t + a4*t + b3*c4*s + b3*c4*t - b3*c4 - b3*s - b3*t + b3 - b4*c3*s - b4*c3*t + b4*c3 + b4*s + b4*t - b4) (ht : 0 < t) (htm1 : 0 < t - 1) (hstm1 : 0 < s + t - 1) :
    0 < (Matrix.of ![YP 2 - YP 6, YP 5 - YP 6, sigK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (a3*b4 + a3*c4 - a4*b3 - a4*c3 + a4*t + b3 + b4*t - b4 + c3 + c4*t - c4 - t)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0346) (dKs625 a3 b3 c3 a4 b4 c4 s t h0254 g3 mg6 ht htm1 hstm1)) (mul_pos ht ht))
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem LKs_250 (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (ht : 0 < t) :
    0 < (Matrix.of ![YP 5 - YP 2, YP 0 - YP 2, sigK YP]).det := by
  have htn : t ≠ 0 := ht.ne'
  have key : 0 < ((1 : ℝ) * (-a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) * (a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4)) / ((t) * (t)) := (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1) h0346) h0254) (mul_pos ht ht))
  convert key using 1
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem ZKs_504 (ht : 0 < t) :
    (Matrix.of ![YP 0 - YP 5, YP 4 - YP 5, sigK YP]).det = 0 := by
  have htn : t ≠ 0 := ht.ne'
  simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  first | (field_simp; ring) | field_simp | ring

theorem PKs_504 (ht : 0 < t) (hr : crossV (nV YP 0 4 6) (nV YP 5 0 4) ≠ 0) :
    0 < (Matrix.of ![YP 0 - YP 5, YP 4 - YP 5, vq (nV YP 0 4 6) (nV YP 5 0 4)]).det := by
  have htn : t ≠ 0 := ht.ne'
  have hc : 0 < (1 : ℝ) := (by norm_num : (0:ℝ) < 1)
  have hcr : crossV (YP 0 - YP 5) (YP 4 - YP 5) = ((1 : ℝ)) • (nV YP 5 0 4) := by
    show nV YP 5 0 4 = ((1 : ℝ)) • (nV YP 5 0 4)
    ext j; fin_cases j <;> simp only [rhoK, sigK, nV, crossV, cp0, cp1, cp2, cp3, cp4, cp5, cp6, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;> field_simp <;> ring
  exact tie_pos2 hc hcr hr

theorem validK_core (h0123 : 0 < c3) (h0125 : 0 < c3 - c4*s) (h0163 : 0 < b3) (h0164 : 0 < b4) (h0254 : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) (h0341 : 0 < b3*c4 - b4*c3) (h0346 : 0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4) (h0351 : 0 < b3*c4*s - b4*c3*s) (h0462 : 0 < a4 + b4 + c4 - 1) (h1263 : 0 < a3) (h2356 : 0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1) (h2360 : 0 < a3 + b3 + c3 - 1) (h2361 : 0 < a3) (h2364 : 0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4) (h3461 : 0 < -a3*b4 + a4*b3) (g3 : 0 < a3*b4*s - a3*c4*t + a3*c4 + a3*t - a3 - a4*b3*s + a4*c3*t - a4*c3 + a4*s - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 + b4*c3*s + b4*c3*t - b4*c3 + c4*s + c4*t - c4 - s - t + 1) (g5 : 0 < a3*c4*s - a3 - a4*c3*s + a4*s + b3*c4*s - b3 - b4*c3*s + b4*s + c3*s - c3 - s + 1) (mg6 : 0 < -a3*b4*s + a3*b4 + a3*c4*t - a3*t + a4*b3*s - a4*b3 - a4*c3*t + a4*t + b3*c4*s + b3*c4*t - b3*c4 - b3*s - b3*t + b3 - b4*c3*s - b4*c3*t + b4*c3 + b4*s + b4*t - b4) (hs : 0 < s) (ht : 0 < t) (htm1 : 0 < t - 1) (hstm1 : 0 < s + t - 1) (hc3m1 : 0 < c3 - 1) (hb3c3m1 : 0 < b3 + c3 - 1) (PhiA : 0 ≤ -a3*b4*c3 - a3*c3*c4 + a3*c4 + a4*b3*c3 + a4*c3^2 - a4*c3 - b3*c3 + b3*c4 - c3^2 + c3*c4 + c3 - c4) :
    ∃ q s0, PivValid (collarPt a3 b3 c3 a4 b4 c4 s t) c04625 (rhoK (collarPt a3 b3 c3 a4 b4 c4 s t)) (sigK (collarPt a3 b3 c3 a4 b4 c4 s t)) q s0 := by
  have htn : t ≠ 0 := ht.ne'
  have hrhoV : crossV (nV YP 4 6 3) (nV YP 6 2 3) = (1 : ℝ) • rhoK YP := by
    ext j; fin_cases j <;> simp [rhoK, crossV, nV] <;> ring
  have hsigV : crossV (nV YP 0 4 6) (nV YP 5 0 4) = (1 : ℝ) • sigK YP := by
    ext j; fin_cases j <;> simp [sigK, crossV, nV] <;> ring
  have hr1 : crossV (nV YP 4 6 3) (nV YP 6 2 3) ≠ 0 := by
    rw [hrhoV]; exact smul_ne_zero (by norm_num) (ne_zero_of_det_pos (LKr_041 a3 b3 c3 a4 b4 c4 s t h0164 h0341 h2364 ht))
  have hs1 : crossV (nV YP 0 4 6) (nV YP 5 0 4) ≠ 0 := by
    rw [hsigV]; exact smul_ne_zero (by norm_num) (ne_zero_of_det_pos (LKs_462 a3 b3 c3 a4 b4 c4 s t h0346 h0462 ht))
  refine pivValid_mk (collarPt a3 b3 c3 a4 b4 c4 s t) c04625 (rhoK YP) (sigK YP) (vq (nV YP 4 6 3) (nV YP 6 2 3)) (vq (nV YP 0 4 6) (nV YP 5 0 4)) ⟨0, 1, by decide, by decide⟩ ?_ ?_ ?_ ?_
  · intro i u hi hu
    fin_cases i <;> fin_cases u
    · exact (hi (by first | rfl | decide)).elim
    · exact ((LKr_041 a3 b3 c3 a4 b4 c4 s t h0164 h0341 h2364 ht)).le
    · exact ((LKr_042 a3 b3 c3 a4 b4 c4 s t h0254 h0462 h2364 ht)).le
    · exact ((LKr_043 a3 b3 c3 a4 b4 c4 s t h0346 h2364 ht)).le
    · exact (hu (by first | rfl | decide)).elim
    · exact ((LKr_045 a3 b3 c3 a4 b4 c4 s t h0346 h2364 ht)).le
    · exact ((LKr_046 a3 b3 c3 a4 b4 c4 s t h0346 h2364 ht)).le
    · exact ((LKr_460 a3 b3 c3 a4 b4 c4 s t h0346 h2364 ht)).le
    · exact ((LKr_461 a3 b3 c3 a4 b4 c4 s t h2364 h3461 ht)).le
    · exact ((LKr_462 a3 b3 c3 a4 b4 c4 s t h2364 ht)).le
    · exact le_of_eq (ZKr_463 a3 b3 c3 a4 b4 c4 s t ht).symm
    · exact (hi (by first | rfl | decide)).elim
    · exact ((LKr_465 a3 b3 c3 a4 b4 c4 s t h0346 h2364 ht hstm1)).le
    · exact (hu (by first | rfl | decide)).elim
    · exact ((LKr_620 a3 b3 c3 a4 b4 c4 s t h2360 h2364 ht)).le
    · exact ((LKr_621 a3 b3 c3 a4 b4 c4 s t h1263 h2364 ht)).le
    · exact (hu (by first | rfl | decide)).elim
    · exact le_of_eq (ZKr_623 a3 b3 c3 a4 b4 c4 s t ht).symm
    · exact ((LKr_624 a3 b3 c3 a4 b4 c4 s t h2364 ht)).le
    · exact ((LKr_625 a3 b3 c3 a4 b4 c4 s t h2356 h2364 ht)).le
    · exact (hi (by first | rfl | decide)).elim
    · exact ((LKr_250 a3 b3 c3 a4 b4 c4 s t h2364 g5 ht)).le
    · exact ((LKr_251 a3 b3 c3 a4 b4 c4 s t h2356 h2360 h2361 h2364 g5 ht hc3m1)).le
    · exact (hi (by first | rfl | decide)).elim
    · exact ((LKr_253 a3 b3 c3 a4 b4 c4 s t h2356 h2364 ht)).le
    · exact ((LKr_254 a3 b3 c3 a4 b4 c4 s t h2356 h2364 mg6 ht)).le
    · exact (hu (by first | rfl | decide)).elim
    · exact ((LKr_256 a3 b3 c3 a4 b4 c4 s t h2356 h2364 ht)).le
    · exact (hu (by first | rfl | decide)).elim
    · exact ((LKr_501 a3 b3 c3 a4 b4 c4 s t h0123 h0125 h0163 h0351 h1263 h2364 g5 hs ht hc3m1 hb3c3m1 PhiA)).le
    · exact ((LKr_502 a3 b3 c3 a4 b4 c4 s t h2364 g5 ht)).le
    · exact ((LKr_503 a3 b3 c3 a4 b4 c4 s t h0346 h2364 hs ht)).le
    · exact ((LKr_504 a3 b3 c3 a4 b4 c4 s t h0346 h2364 ht)).le
    · exact (hi (by first | rfl | decide)).elim
    · exact ((LKr_506 a3 b3 c3 a4 b4 c4 s t h0346 h2364 hs ht)).le
  · intro i
    fin_cases i
    · exact le_of_eq (ZKs_046 a3 b3 c3 a4 b4 c4 s t ht).symm
    · exact ((LKs_462 a3 b3 c3 a4 b4 c4 s t h0346 h0462 ht)).le
    · exact ((LKs_625 a3 b3 c3 a4 b4 c4 s t h0254 h0346 g3 mg6 ht htm1 hstm1)).le
    · exact ((LKs_250 a3 b3 c3 a4 b4 c4 s t h0254 h0346 ht)).le
    · exact le_of_eq (ZKs_504 a3 b3 c3 a4 b4 c4 s t ht).symm
  · intro i u hi hu hz
    fin_cases i <;> fin_cases u
    · exact (hi (by first | rfl | decide)).elim
    · exact (((LKr_041 a3 b3 c3 a4 b4 c4 s t h0164 h0341 h2364 ht)).ne' hz).elim
    · exact (((LKr_042 a3 b3 c3 a4 b4 c4 s t h0254 h0462 h2364 ht)).ne' hz).elim
    · exact (((LKr_043 a3 b3 c3 a4 b4 c4 s t h0346 h2364 ht)).ne' hz).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact (((LKr_045 a3 b3 c3 a4 b4 c4 s t h0346 h2364 ht)).ne' hz).elim
    · exact (((LKr_046 a3 b3 c3 a4 b4 c4 s t h0346 h2364 ht)).ne' hz).elim
    · exact (((LKr_460 a3 b3 c3 a4 b4 c4 s t h0346 h2364 ht)).ne' hz).elim
    · exact (((LKr_461 a3 b3 c3 a4 b4 c4 s t h2364 h3461 ht)).ne' hz).elim
    · exact (((LKr_462 a3 b3 c3 a4 b4 c4 s t h2364 ht)).ne' hz).elim
    · exact (PKr_463 a3 b3 c3 a4 b4 c4 s t ht hr1)
    · exact (hi (by first | rfl | decide)).elim
    · exact (((LKr_465 a3 b3 c3 a4 b4 c4 s t h0346 h2364 ht hstm1)).ne' hz).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact (((LKr_620 a3 b3 c3 a4 b4 c4 s t h2360 h2364 ht)).ne' hz).elim
    · exact (((LKr_621 a3 b3 c3 a4 b4 c4 s t h1263 h2364 ht)).ne' hz).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact (PKr_623 a3 b3 c3 a4 b4 c4 s t ht hr1)
    · exact (((LKr_624 a3 b3 c3 a4 b4 c4 s t h2364 ht)).ne' hz).elim
    · exact (((LKr_625 a3 b3 c3 a4 b4 c4 s t h2356 h2364 ht)).ne' hz).elim
    · exact (hi (by first | rfl | decide)).elim
    · exact (((LKr_250 a3 b3 c3 a4 b4 c4 s t h2364 g5 ht)).ne' hz).elim
    · exact (((LKr_251 a3 b3 c3 a4 b4 c4 s t h2356 h2360 h2361 h2364 g5 ht hc3m1)).ne' hz).elim
    · exact (hi (by first | rfl | decide)).elim
    · exact (((LKr_253 a3 b3 c3 a4 b4 c4 s t h2356 h2364 ht)).ne' hz).elim
    · exact (((LKr_254 a3 b3 c3 a4 b4 c4 s t h2356 h2364 mg6 ht)).ne' hz).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact (((LKr_256 a3 b3 c3 a4 b4 c4 s t h2356 h2364 ht)).ne' hz).elim
    · exact (hu (by first | rfl | decide)).elim
    · exact (((LKr_501 a3 b3 c3 a4 b4 c4 s t h0123 h0125 h0163 h0351 h1263 h2364 g5 hs ht hc3m1 hb3c3m1 PhiA)).ne' hz).elim
    · exact (((LKr_502 a3 b3 c3 a4 b4 c4 s t h2364 g5 ht)).ne' hz).elim
    · exact (((LKr_503 a3 b3 c3 a4 b4 c4 s t h0346 h2364 hs ht)).ne' hz).elim
    · exact (((LKr_504 a3 b3 c3 a4 b4 c4 s t h0346 h2364 ht)).ne' hz).elim
    · exact (hi (by first | rfl | decide)).elim
    · exact (((LKr_506 a3 b3 c3 a4 b4 c4 s t h0346 h2364 hs ht)).ne' hz).elim
  · intro i hz
    fin_cases i
    · exact (PKs_046 a3 b3 c3 a4 b4 c4 s t ht hs1)
    · exact (((LKs_462 a3 b3 c3 a4 b4 c4 s t h0346 h0462 ht)).ne' hz).elim
    · exact (((LKs_625 a3 b3 c3 a4 b4 c4 s t h0254 h0346 g3 mg6 ht htm1 hstm1)).ne' hz).elim
    · exact (((LKs_250 a3 b3 c3 a4 b4 c4 s t h0254 h0346 ht)).ne' hz).elim
    · exact (PKs_504 a3 b3 c3 a4 b4 c4 s t ht hs1)

end Minimality.T24.CollarValid
