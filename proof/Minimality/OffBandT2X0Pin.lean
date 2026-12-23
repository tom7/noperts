module

public import Minimality.OffBandT2Res4

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandT2X0Pin

open Minimality Minimality.OffBandDepths Minimality.OffBandT2Cert Minimality.OffBandT2Res4

/-- I1 on the X = 0 edge (a = lam d, b = lam (e-1), c = 1 + lam f), as a coefficient identity:
`lam f D1 + L8 + lam (1 + lam f) P4 + lam^2 f N5 = 0` (this is `d (c-1) D1 + d L8 + a c P4 + a (c-1) N5`
divided by `d`). -/
private theorem I1_cf (x : Sh) (lam : ℝ) (ha : x.a = lam * x.d) (hb : x.b = lam * (x.e - 1))
    (hc : x.c = 1 + lam * x.f) :
    mOf (t2S9 x) (t2R9 x)
      ![0, lam * x.f, 0, 0, 0, 0, 1, lam * (1 + lam * x.f), lam ^ 2 * x.f] = 0 := by
  rcases x with ⟨p, q, r, a, b, c, d, e, f⟩
  simp only at ha hb hc
  subst ha hb hc
  funext k
  fin_cases k <;>
    simp [mOf, cfG, t2S9, t2R9, Fin.sum_univ_succ] <;> ring

/-- I2 (all T2): `t E D4 + t L2 + (t e - 1) P4 + (s - 1 + t e) N5 = 0`, with `E = e - 1`,
using only `x3 - x0 = s (x4 - x0) + t (x5 - x0)`. -/
private theorem I2_cf (x : Sh) (s t : ℝ) (hp : x.p = 1 + s * (x.a - 1) + t * (x.d - 1))
    (hq : x.q = s * x.b + t * x.e) (hr : x.r = s * x.c + t * x.f) :
    mOf (t2S9 x) (t2R9 x)
      ![0, 0, t * (x.e - 1), 0, t, 0, 0, t * x.e - 1, s - 1 + t * x.e] = 0 := by
  rcases x with ⟨p, q, r, a, b, c, d, e, f⟩
  simp only at hp hq hr
  subst hp hq hr
  funext k
  fin_cases k <;>
    simp [mOf, cfG, t2S9, t2R9, Fin.sum_univ_succ] <;> ring

/-- Weighted sum of rows equals the Gram form of `mOf`. -/
private theorem sum_rows {G : Matrix (Fin 3) (Fin 3) ℝ} (hs : ∀ i j, G i j = G j i) (x : Sh)
    (lam : Fin 9 → ℝ) :
    ∑ i, lam i * pr G (t2S9 x i) (t2R9 x i) = gform G (mOf (t2S9 x) (t2R9 x) lam) := by
  rw [gform_mOf]
  exact Finset.sum_congr rfl (fun i _ => by rw [pr_eq hs])

private theorem zero_of_pos_mul {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) (h : c * R ≤ 0) : R = 0 := by
  by_contra hne
  have := mul_pos hc (lt_of_le_of_ne hR (Ne.symm hne))
  linarith

/-- On the X = 0 edge the six rows D1, D4, L2, L8, P4, N5 vanish when they are all `>= 0`. -/
theorem rows_zero_of_X0 {G : Matrix (Fin 3) (Fin 3) ℝ} (hs : ∀ i j, G i j = G j i) (x : Sh)
    (lam s t : ℝ) (hlam : 0 < lam) (hf : 0 < x.f) (ht : 0 < t) (he : 1 < x.e)
    (ha : x.a = lam * x.d) (hb : x.b = lam * (x.e - 1)) (hc : x.c = 1 + lam * x.f)
    (hp : x.p = 1 + s * (x.a - 1) + t * (x.d - 1))
    (hq : x.q = s * x.b + t * x.e) (hr : x.r = s * x.c + t * x.f)
    (hD1 : 0 ≤ pr G (t2S9 x 1) (t2R9 x 1)) (hD4 : 0 ≤ pr G (t2S9 x 2) (t2R9 x 2))
    (hL2 : 0 ≤ pr G (t2S9 x 4) (t2R9 x 4)) (hL8 : 0 ≤ pr G (t2S9 x 6) (t2R9 x 6))
    (hP4 : 0 ≤ pr G (t2S9 x 7) (t2R9 x 7)) (hN5 : 0 ≤ pr G (t2S9 x 8) (t2R9 x 8)) :
    pr G (t2S9 x 1) (t2R9 x 1) = 0 ∧ pr G (t2S9 x 2) (t2R9 x 2) = 0 ∧
    pr G (t2S9 x 4) (t2R9 x 4) = 0 ∧ pr G (t2S9 x 6) (t2R9 x 6) = 0 ∧
    pr G (t2S9 x 7) (t2R9 x 7) = 0 ∧ pr G (t2S9 x 8) (t2R9 x 8) = 0 := by
  have e1 := sum_rows hs x ![0, lam * x.f, 0, 0, 0, 0, 1, lam * (1 + lam * x.f), lam ^ 2 * x.f]
  rw [I1_cf x lam ha hb hc] at e1
  have e2 := sum_rows hs x ![0, 0, t * (x.e - 1), 0, t, 0, 0, t * x.e - 1, s - 1 + t * x.e]
  rw [I2_cf x s t hp hq hr] at e2
  simp only [gform, Fin.sum_univ_succ, Fin.sum_univ_zero] at e1 e2
  simp at e1 e2
  have c1 : 0 < lam * x.f := mul_pos hlam hf
  have c7 : 0 < lam * (1 + lam * x.f) := mul_pos hlam (by linarith)
  have c8 : 0 < lam ^ 2 * x.f := mul_pos (by positivity) hf
  have n1 := mul_nonneg c1.le hD1
  have n7 := mul_nonneg c7.le hP4
  have n8 := mul_nonneg c8.le hN5
  have z1 := zero_of_pos_mul c1 hD1 (by linarith)
  have z6 : pr G (t2S9 x 6) (t2R9 x 6) = 0 := by linarith
  have z7 := zero_of_pos_mul c7 hP4 (by linarith)
  have z8 := zero_of_pos_mul c8 hN5 (by linarith)
  rw [z7, z8] at e2
  have cE : 0 < t * (x.e - 1) := mul_pos ht (by linarith)
  have z2 := zero_of_pos_mul cE hD4 (by linarith only [mul_nonneg ht.le hL2, e2, ht, hL2])
  have z4 := zero_of_pos_mul ht hL2 (by linarith only [mul_nonneg cE.le hD4, e2, cE, hD4])
  exact ⟨z1, z2, z4, z6, z7, z8⟩

/-- Exact satisfiable instance of the shape hypotheses: lam = 1, d = 1, e = 2, f = 1, s = 2, t = 1. -/
example : ∃ (x : Sh) (lam s t : ℝ), 0 < lam ∧ 0 < x.f ∧ 0 < t ∧ 1 < x.e ∧
    x.a = lam * x.d ∧ x.b = lam * (x.e - 1) ∧ x.c = 1 + lam * x.f ∧
    x.p = 1 + s * (x.a - 1) + t * (x.d - 1) ∧ x.q = s * x.b + t * x.e ∧ x.r = s * x.c + t * x.f :=
  by
  refine ⟨⟨1, 4, 5, 1, 1, 2, 1, 2, 1⟩, 1, 2, 1, ?_⟩
  norm_num

/-- The pins: with D1, D4, P4, N5 = 0 on the X = 0 edge,
`G(u, α) = 0`, `G(u, β) = 0`, `(s-1)|α|² + t<α,β> = 0` i.e. `G(α, x3-x4) = 0`,
`s<α,β> + (t-1)|β|² = 0` i.e. `G(β, x3-x5) = 0`; here `α = x4-x0`, `β = x5-x0`, `u = x5-x2`. -/
theorem pins_of_X0 {G : Matrix (Fin 3) (Fin 3) ℝ} (hs : ∀ i j, G i j = G j i) (x : Sh)
    (lam s t : ℝ) (ht : 0 < t)
    (ha : x.a = lam * x.d) (hb : x.b = lam * (x.e - 1)) (hc : x.c = 1 + lam * x.f)
    (hp : x.p = 1 + s * (x.a - 1) + t * (x.d - 1))
    (hq : x.q = s * x.b + t * x.e) (hr : x.r = s * x.c + t * x.f)
    (hD1 : pr G (t2S9 x 1) (t2R9 x 1) = 0) (hD4 : pr G (t2S9 x 2) (t2R9 x 2) = 0)
    (hP4 : pr G (t2S9 x 7) (t2R9 x 7) = 0) (hN5 : pr G (t2S9 x 8) (t2R9 x 8) = 0) :
    pr G ![x.d, x.e - 1, x.f] ![x.a - 1, x.b, x.c] = 0 ∧
    pr G ![x.d, x.e - 1, x.f] ![x.d - 1, x.e, x.f] = 0 ∧
    (s - 1) * pr G ![x.a - 1, x.b, x.c] ![x.a - 1, x.b, x.c]
      + t * pr G ![x.a - 1, x.b, x.c] ![x.d - 1, x.e, x.f] = 0 ∧
    s * pr G ![x.a - 1, x.b, x.c] ![x.d - 1, x.e, x.f]
      + (t - 1) * pr G ![x.d - 1, x.e, x.f] ![x.d - 1, x.e, x.f] = 0 := by
  rcases x with ⟨p, q, r, a, b, c, d, e, f⟩
  simp only at ha hb hc hp hq hr
  simp only [pr, Matrix.mulVec, dotProduct, Fin.sum_univ_three, t2S9, t2R9, hs 1 0, hs 2 0,
    hs 2 1] at hD1 hD4 hP4 hN5 ⊢
  simp at hD1 hD4 hP4 hN5 ⊢
  have i : (G 0 0 * d + G 0 1 * (e - 1) + G 0 2 * f) * (a - 1) +
      (G 0 1 * d + G 1 1 * (e - 1) + G 1 2 * f) * b + (G 0 2 * d + G 1 2 * (e - 1) + G 2 2 * f) * c
      = 0 := by linear_combination (-1) * hN5
  have ii : (G 0 0 * d + G 0 1 * (e - 1) + G 0 2 * f) * (d - 1) +
      (G 0 1 * d + G 1 1 * (e - 1) + G 1 2 * f) * e + (G 0 2 * d + G 1 2 * (e - 1) + G 2 2 * f) * f
      = 0 := by
    have h : t * ((G 0 0 * d + G 0 1 * (e - 1) + G 0 2 * f) * (d - 1) +
      (G 0 1 * d + G 1 1 * (e - 1) + G 1 2 * f) * e + (G 0 2 * d + G 1 2 * (e - 1) + G 2 2 * f) * f)
      = 0 := by
      subst hp hq hr
      linear_combination (-1) * hP4 - (s - 1) * i
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h ht.ne'
    · exact h
  refine ⟨i, ii, ?_, ?_⟩
  · subst ha hb hc hp hq hr
    linear_combination hD1 + lam * hN5
  · subst hp hq hr
    linear_combination hD4 - ii

end Minimality.OffBandT2X0Pin
