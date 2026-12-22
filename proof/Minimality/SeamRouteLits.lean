module
public import Minimality.SeamInstances
public import Minimality.MidG0SeamS
public import Minimality.SeamRoute


@[expose] public section

set_option autoImplicit false

namespace Minimality.SeamRoute2

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame
  Minimality.T24.M4 Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute

/-- `K1 = (a-1)(e+f) - (d-1)(b+c)` in the corner frame `Y = frameY x 1 0 2 6` (`x4 = (a,b,c)`,
`x5 = (d,e,f)`). -/
noncomputable def K1 (x : Fin 7 → ℝ³) : ℝ :=
  (frameY x 1 0 2 6 4 0 - 1) * (frameY x 1 0 2 6 5 1 + frameY x 1 0 2 6 5 2)
    - (frameY x 1 0 2 6 5 0 - 1) * (frameY x 1 0 2 6 4 1 + frameY x 1 0 2 6 4 2)

/-- Orientation of the corner frame: `det E = det3 (x0-x1) (x2-x1) (x6-x1)`. -/
noncomputable def Delta (x : Fin 7 → ℝ³) : ℝ := det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)

/-! ### Algebra -/

theorem det3_comb (e0 e1 e2 : ℝ³) (u v w : Fin 3 → ℝ) :
    det3 (u 0 • e0 + u 1 • e1 + u 2 • e2) (v 0 • e0 + v 1 • e1 + v 2 • e2)
        (w 0 • e0 + w 1 • e1 + w 2 • e2) =
      det3 e0 e1 e2 * (u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0)
        + u 2 * (v 0 * w 1 - v 1 * w 0)) := by
  simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem det3_frame {x : Fin 7 → ℝ³} (cv : Fin 7 → Fin 3 → ℝ)
    (hc : ∀ i, x i - x 1 = cv i 0 • (x 0 - x 1) + cv i 1 • (x 2 - x 1) + cv i 2 • (x 6 - x 1))
    (i j k l m n : Fin 7) :
    det3 (x i - x j) (x k - x l) (x m - x n) = Delta x *
      ((cv i 0 - cv j 0) * ((cv k 1 - cv l 1) * (cv m 2 - cv n 2) - (cv k 2 - cv l 2) * (cv m 1 - cv n 1))
      - (cv i 1 - cv j 1) * ((cv k 0 - cv l 0) * (cv m 2 - cv n 2) - (cv k 2 - cv l 2) * (cv m 0 - cv n 0))
      + (cv i 2 - cv j 2) * ((cv k 0 - cv l 0) * (cv m 1 - cv n 1) - (cv k 1 - cv l 1) * (cv m 0 - cv n 0))) := by
  have hd : ∀ i j : Fin 7, x i - x j = (cv i - cv j) 0 • (x 0 - x 1) + (cv i - cv j) 1 • (x 2 - x 1)
      + (cv i - cv j) 2 • (x 6 - x 1) := by
    intro i j
    have : x i - x j = (x i - x 1) - (x j - x 1) := by abel
    rw [this, hc i, hc j]
    simp only [Pi.sub_apply, sub_smul]; abel
  rw [hd i j, hd k l, hd m n, det3_comb]
  simp only [Delta, Pi.sub_apply]

/-- the frame vectors of `x` as coefficient vectors (`x3` from `hx3`). -/
noncomputable def cvf (a b c d e f s t : ℝ) : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![1 + s * (a - 1) + t * (d - 1), s * b + t * e, s * c + t * f],
    ![a, b, c], ![d, e, f], ![0, 0, 1]]

theorem cvf_dec {x : Fin 7 → ℝ³} {a b c d e f s t : ℝ}
    (h4 : x 4 - x 1 = a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1))
    (h5 : x 5 - x 1 = d • (x 0 - x 1) + e • (x 2 - x 1) + f • (x 6 - x 1))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (i : Fin 7) :
    x i - x 1 = cvf a b c d e f s t i 0 • (x 0 - x 1) + cvf a b c d e f s t i 1 • (x 2 - x 1)
      + cvf a b c d e f s t i 2 • (x 6 - x 1) := by
  have e3 : x 3 - x 1 = (x 0 - x 1) + s • ((x 4 - x 1) - (x 0 - x 1))
      + t • ((x 5 - x 1) - (x 0 - x 1)) := by
    have : x 3 = x 0 + (s • (x 4 - x 0) + t • (x 5 - x 0)) := by rw [← hx3]; abel
    have e4 : x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) := by abel
    have e5 : x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
    rw [this, e4, e5]; module
  fin_cases i
  · simp [cvf]
  · simp [cvf]
  · simp [cvf]
  · simp only [cvf]
    simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val]
    rw [e3, h4, h5]; module
  · simpa [cvf] using h4
  · simpa [cvf] using h5
  · simp [cvf]

structure FD (x : Fin 7 → ℝ³) (s t a b c d e f : ℝ) : Prop where
  hb : 0 < b
  hc : 0 < c
  he : 0 < e
  hf : 0 < f
  K2 : a * f + b * f - c * d - c * e + c - f < 0
  c6 : 0 < d + e + f - 1
  abc : 1 < a + b + c
  pa0 : det3 (x 2 - x 6) (x 5 - x 6) (x 4 - x 3) = Delta x *
    (-(a*e*s) + a*e - a*f*s + a*f + a*s - a + b*d*s - b*d + c*d*s - c*d + d*t + e*s + e*t - e
      + f*s + f*t - f - s - t + 1)
  pa1 : det3 (x 2 - x 6) (x 0 - x 5) (x 4 - x 3) = Delta x *
    ((s - 1) * (a*e + a*f - b*d + b - c*d + c - e - f))
  pa2 : det3 (x 2 - x 6) (x 4 - x 5) (x 4 - x 3) = Delta x *
    ((s + t - 1) * (a*e + a*f - b*d + b - c*d + c - e - f))
  pb0 : det3 (x 0 - x 5) (x 2 - x 5) (x 4 - x 3) = Delta x *
    (-((s - 1) * (a*f + b*f - c*d - c*e + c - f)))
  pb1 : det3 (x 0 - x 5) (x 4 - x 2) (x 4 - x 3) = Delta x *
    ((s - 1) * (a*f + b*f - c*d - c*e + c - f))
  pb2 : det3 (x 0 - x 5) (x 6 - x 2) (x 4 - x 3) = Delta x *
    ((s - 1) * (a*e + a*f - b*d + b - c*d + c - e - f))
  pc0 : det3 (x 3 - x 2) (x 6 - x 2) (x 3 - x 5) = Delta x *
    (a*e*s + a*f*s - a*s - b*d*s - c*d*s - d*t + d - e*s - e*t + e - f*s - f*t + f + s + t - 1)
  pc1 : det3 (x 3 - x 2) (x 1 - x 6) (x 3 - x 5) = Delta x *
    (-(a*e*s) + a*s + b*d*s + d*t - d + e*s + e*t - e - s - t + 1)
  pc2 : det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5) = Delta x *
    (-(a*e*s) + a*f*t - a*f + a*s + b*d*s + b*f*s + b*f*t - b*f - c*d*t + c*d - c*e*s - c*e*t
      + c*e + c*s + c*t - c + d*t - d + e*s + e*t - e - s - t + 1)

theorem phi_aff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (i : Fin 7) (u0 u1 u2 : ℝ)
    (h : x i - x 1 = u0 • (x 0 - x 1) + u1 • (x 2 - x 1) + u2 • (x 6 - x 1)) :
    F.f k (x i) = F.f k (x 1) + u0 * (F.f k (x 0) - F.f k (x 1)) + u1 * (F.f k (x 2) - F.f k (x 1))
      + u2 * (F.f k (x 6) - F.f k (x 1)) := by
  have := F.inner_sub k i 1
  rw [h, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, F.inner_sub, F.inner_sub, F.inner_sub] at this
  linarith

theorem fd_facts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {a b c d e f : ℝ}
    (h4 : x 4 - x 1 = a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1))
    (h5 : x 5 - x 1 = d • (x 0 - x 1) + e • (x 2 - x 1) + f • (x 6 - x 1))
    (hb : 0 < b) (hf : 0 < f) :
    a * f + b * f - c * d - c * e + c - f < 0 ∧ 0 < d + e + f - 1 ∧ 1 < a + b + c := by
  have p24 := phi_aff F 2 4 a b c h4
  have p25 := phi_aff F 2 5 d e f h5
  have z20 := F.zero 2 0 (by decide)
  have z22 := F.zero 2 2 (by decide)
  have z25 := F.zero 2 5 (by decide)
  have n21 := F.neg 2 1 (by decide)
  have n26 := F.neg 2 6 (by decide)
  have n24 := F.neg 2 4 (by decide)
  rw [z20, z22] at p24 p25
  rw [z25] at p25
  have q44 := phi_aff F 4 4 a b c h4
  have y40 := F.zero 4 0 (by decide)
  have y44 := F.zero 4 4 (by decide)
  have y46 := F.zero 4 6 (by decide)
  have m41 := F.neg 4 1 (by decide)
  have m42 := F.neg 4 2 (by decide)
  rw [y44, y40, y46] at q44
  refine ⟨?_, ?_, ?_⟩
  · have key : f * F.f 2 (x 4) = -(F.f 2 (x 1) * (a * f + b * f - c * d - c * e + c - f)) := by
      linear_combination f * p24 - c * p25
    by_contra hK
    push Not at hK
    nlinarith [mul_nonneg (neg_nonneg.2 n21.le) hK, mul_neg_of_pos_of_neg hf n24]
  · by_contra hK
    push Not at hK
    have key : F.f 2 (x 1) * (d + e + f - 1) = f * F.f 2 (x 6) := by linear_combination p25
    nlinarith [mul_nonneg_of_nonpos_of_nonpos n21.le hK, mul_neg_of_pos_of_neg hf n26]
  · by_contra hK
    push Not at hK
    have key : F.f 4 (x 1) * (1 - a - b - c) = -(b * F.f 4 (x 2)) := by linear_combination -q44
    nlinarith [mul_nonneg (neg_nonneg.2 m41.le) (by linarith : 0 ≤ 1 - a - b - c),
      mul_neg_of_pos_of_neg hb m42]

theorem fd_eqs {x : Fin 7 → ℝ³} {a b c d e f s t : ℝ}
    (h4 : x 4 - x 1 = a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1))
    (h5 : x 5 - x 1 = d • (x 0 - x 1) + e • (x 2 - x 1) + f • (x 6 - x 1))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (hf : 0 < f) (hk : a * f + b * f - c * d - c * e + c - f < 0) (c6 : 0 < d + e + f - 1)
    (abc : 1 < a + b + c) : FD x s t a b c d e f := by
  have D := det3_frame (cvf a b c d e f s t) (cvf_dec h4 h5 hx3)
  refine ⟨hb, hc, he, hf, hk, c6, abc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [D]; congr 1; simp [cvf]; ring)

theorem fd_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    FD x s t (frameY x 1 0 2 6 4 0) (frameY x 1 0 2 6 4 1) (frameY x 1 0 2 6 4 2)
      (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) := by
  have hE := frameE_det_ne F
  have h4 := frame_decomp209 hE 4
  have h5 := frame_decomp209 hE 5
  have hb := coord_pos_1 F 4 (by decide)
  have hc := coord_pos_0 F 4 (by decide)
  have he := coord_pos_1 F 5 (by decide)
  have hf := coord_pos_0 F 5 (by decide)
  obtain ⟨k2, c6, abc⟩ := fd_facts F h4 h5 hb hf
  exact fd_eqs h4 h5 hx3 hb hc he hf k2 c6 abc

/-! ### Facings (real level, only `S0xFac` and `x3 = x0 + s (x4-x0) + t (x5-x0)`) -/

theorem inner34 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (k : Fin 9) (h0 : F.f k (x 0) = 0) :
    ⟪F.N k, x 4 - x 3⟫ = (1 - s) * F.f k (x 4) - t * F.f k (x 5) ∧
    ⟪F.N k, x 3 - x 5⟫ = s * F.f k (x 4) + (t - 1) * F.f k (x 5) := by
  have h := F.inner_sub k 3 0
  rw [hx3, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub,
    F.inner_sub] at h
  rw [h0] at h
  rw [F.inner_sub, F.inner_sub]
  constructor <;> nlinarith

theorem fA34_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : 1 < s) (ht : 0 < t) :
    0 < ⟪F.N 0, x 4 - x 3⟫ := by
  rw [(inner34 F hx3 0 (F.zero 0 0 (by decide))).1]
  nlinarith [mul_pos (sub_pos.2 hs1) (neg_pos.2 (F.neg 0 4 (by decide))),
    mul_pos ht (neg_pos.2 (F.neg 0 5 (by decide)))]

theorem fB34_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : 1 < s) (ht : 0 < t) :
    0 < ⟪F.N 1, x 4 - x 3⟫ := by
  rw [(inner34 F hx3 1 (F.zero 1 0 (by decide))).1]
  nlinarith [mul_pos (sub_pos.2 hs1) (neg_pos.2 (F.neg 1 4 (by decide))),
    mul_pos ht (neg_pos.2 (F.neg 1 5 (by decide)))]

theorem fC34_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : 1 < s) :
    0 < ⟪F.N 2, x 4 - x 3⟫ := by
  rw [(inner34 F hx3 2 (F.zero 2 0 (by decide))).1, F.zero 2 5 (by decide)]
  nlinarith [mul_pos (sub_pos.2 hs1) (neg_pos.2 (F.neg 2 4 (by decide)))]

theorem fA53_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht1 : 1 < t) :
    ⟪F.N 0, x 3 - x 5⟫ < 0 := by
  rw [(inner34 F hx3 0 (F.zero 0 0 (by decide))).2]
  nlinarith [mul_pos hs (neg_pos.2 (F.neg 0 4 (by decide))),
    mul_pos (sub_pos.2 ht1) (neg_pos.2 (F.neg 0 5 (by decide)))]

theorem fB53_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht1 : 1 < t) :
    ⟪F.N 1, x 3 - x 5⟫ < 0 := by
  rw [(inner34 F hx3 1 (F.zero 1 0 (by decide))).2]
  nlinarith [mul_pos hs (neg_pos.2 (F.neg 1 4 (by decide))),
    mul_pos (sub_pos.2 ht1) (neg_pos.2 (F.neg 1 5 (by decide)))]

theorem fE53_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht1 : 1 < t) :
    ⟪F.N 4, x 3 - x 5⟫ < 0 := by
  rw [(inner34 F hx3 4 (F.zero 4 0 (by decide))).2, F.zero 4 4 (by decide)]
  nlinarith [mul_pos (sub_pos.2 ht1) (neg_pos.2 (F.neg 4 5 (by decide)))]

theorem K1_poly {a b c d e f : ℝ} (h : (a - 1) * (e + f) - (d - 1) * (b + c) < 0) :
    a*e + a*f - b*d + b - c*d + c - e - f < 0 := by linarith

theorem W_neg {a b c d e f : ℝ} (h : (a - 1) * (e + f) - (d - 1) * (b + c) < 0)
    (abc : 1 < a + b + c) :
    (a - 1) * (e + f) - (d - 1) * (b + c) - (a + b + c - 1) < 0 := by linarith

/-! ### ParPair literals (frame determinants; `Delta x > 0` is the orientation) -/

theorem pb0_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : 1 < s) (hD : 0 < Delta x) :
    0 < det3 (x 0 - x 5) (x 2 - x 5) (x 4 - x 3) := by
  have D := fd_of F hx3
  rw [D.pb0]
  exact mul_pos hD (by nlinarith [mul_pos (sub_pos.2 hs1) (neg_pos.2 D.K2)])

theorem pb1_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : 1 < s) (hD : 0 < Delta x) :
    det3 (x 0 - x 5) (x 4 - x 2) (x 4 - x 3) < 0 := by
  have D := fd_of F hx3
  rw [D.pb1]
  exact mul_neg_of_pos_of_neg hD (mul_neg_of_pos_of_neg (sub_pos.2 hs1) D.K2)

theorem pa1_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : 1 < s) (hD : 0 < Delta x)
    (hK1 : K1 x < 0) : det3 (x 2 - x 6) (x 0 - x 5) (x 4 - x 3) < 0 := by
  have D := fd_of F hx3
  rw [D.pa1]
  have hK := K1_poly hK1
  exact mul_neg_of_pos_of_neg hD (mul_neg_of_pos_of_neg (sub_pos.2 hs1) hK)

theorem pa2_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : 1 < s) (ht : 0 < t)
    (hD : 0 < Delta x) (hK1 : K1 x < 0) : det3 (x 2 - x 6) (x 4 - x 5) (x 4 - x 3) < 0 := by
  have D := fd_of F hx3
  rw [D.pa2]
  have hK := K1_poly hK1
  exact mul_neg_of_pos_of_neg hD (mul_neg_of_pos_of_neg (by linarith) hK)

theorem pb2_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : 1 < s) (hD : 0 < Delta x)
    (hK1 : K1 x < 0) : det3 (x 0 - x 5) (x 6 - x 2) (x 4 - x 3) < 0 := by
  have D := fd_of F hx3
  rw [D.pb2]
  have hK := K1_poly hK1
  exact mul_neg_of_pos_of_neg hD (mul_neg_of_pos_of_neg (sub_pos.2 hs1) hK)

theorem pa0_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : 1 < s) (ht : 0 < t)
    (hD : 0 < Delta x) (hK1 : K1 x < 0) : 0 < det3 (x 2 - x 6) (x 5 - x 6) (x 4 - x 3) := by
  have D := fd_of F hx3
  rw [D.pa0]
  refine mul_pos hD ?_
  have hW := W_neg hK1 D.abc
  nlinarith [mul_pos ht D.c6, mul_pos (sub_pos.2 hs1) (neg_pos.2 hW)]

theorem pc0_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht1 : 1 < t)
    (hD : 0 < Delta x) (hK1 : K1 x < 0) : det3 (x 3 - x 2) (x 6 - x 2) (x 3 - x 5) < 0 := by
  have D := fd_of F hx3
  rw [D.pc0]
  refine mul_neg_of_pos_of_neg hD ?_
  have hW := W_neg hK1 D.abc
  nlinarith [mul_pos hs (neg_pos.2 hW), mul_pos (sub_pos.2 ht1) D.c6]

/-! ### Split structures and the route -/

/-- Case A' (`z5 < z4` at `u = x4 - x3`): the fields not discharged by `fd_of`. -/
structure SeamLitsA (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  fF34 : 0 < ⟪F.N 5, x 4 - x 3⟫
  p1 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → (D53 x s t β α).Lits
  p1mu : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    (D53 x s t β α).dl ≤ (D53 x s t β α).m43

/-- Case B (`z4 ≤ z5` at `u = x4 - x3`): the fields not discharged by `fd_of`. -/
structure SeamLitsB (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  fF53 : 0 < ⟪F.N 5, x 3 - x 5⟫
  pc1 : 0 < det3 (x 3 - x 2) (x 1 - x 6) (x 3 - x 5)
  pc2 : 0 < det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5)
  p2a : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    P2Lits (D53 x s t β α) (p2T (D53 x s t β α) β (1 - α) 0)
  p2b : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    P2Lits (D53 x s t β α) (p2T (D53 x s t β α) (s * β) (1 - s * α) t)
  p3 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → P3Lits (D53 x s t β α)
  p4 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → P4Lits (D53 x s t β α)

/-- The seam route with `SeamLits` split per case and the metric-free fields discharged. -/
theorem seam_route' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hM : MidShape x F s t) (hg : gdet x = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h30 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s)
    (hD : 0 < Delta x) (ht1 : 1 < t) (hK1 : K1 x < 0)
    (LA : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → SeamLitsA x F s t)
    (LB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫ → SeamLitsB x F s t)
    (hC : ¬ SeamCaseCp x) :
    IsRupert (univ.image x) := by
  obtain ⟨⟨hO, _, _, _, _, ht, hx3, _⟩, hb⟩ := hM
  have hs : 0 < s := by linarith
  by_cases hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫
  · have L := LB hB
    have fA53 := fA53_of F hx3 hs ht1
    have fB53 := fB53_of F hx3 hs ht1
    have fE53 := fE53_of F hx3 ht1
    have pc0 := pc0_of F hx3 hs ht1 hD hK1
    have z64 := seam53_z6_lt_z4 F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hB L.p2a
    have z63 := seam53_z6_lt_z3 F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hB L.p2b
    have z16 := seam53_z1_lt_z6 F hO hs1 ht hx3 hb hg h5 h60 ha56 h30 h40' hB L.p3
    have z26 := seam53_z2_lt_z6 F hO hs1 ht hx3 hb hg h5 h60 h30 h43 hB L.p4
    refine isRupert_seam53 F fA53 fB53 fE53 L.fF53 pc0 L.pc1 L.pc2 ?_ ?_ ?_ ?_
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
  · push Not at hB
    have L := LA hB
    have z24 : ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ := by
      by_contra h
      exact hC ⟨hB, not_lt.1 h⟩
    have z50 := seam34_z5_lt_z0' F hs ht hx3 hb hg h5 h60 ha5 ha56 h40'
    have z56 := seam34_z5_lt_z6' F hs ht hx3 hb hg h5 h60 ha5 ha56 h40' h43
    have z26 := seam34_z2_lt_z6 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 hd L.p1
    have z20 := seam34_z2_lt_z0 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 hd
      (fun α β hq => ⟨L.p1 α β hq, L.p1mu α β hq⟩)
    refine isRupert_seam34 F (fA34_of F hx3 hs1 ht) (fB34_of F hx3 hs1 ht) (fC34_of F hx3 hs1)
      L.fF34 (pa0_of F hx3 hs1 ht hD hK1) (pa1_of F hx3 hs1 hD hK1) (pa2_of F hx3 hs1 ht hD hK1)
      (pb0_of F hx3 hs1 hD) (pb1_of F hx3 hs1 hD) (pb2_of F hx3 hs1 hD hK1)
      ?_ ?_ ?_ ?_ ?_ ?_
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith

/-! ### Satisfiability at `xe` (SeamInstances), `s = 26/25`, `t = 56/25` -/

theorem frameE_xe : frameE xe 1 0 2 6 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frameE, xe]

theorem hx3_xe : xe 3 - xe 0 = (26 / 25 : ℝ) • (xe 4 - xe 0) + (56 / 25 : ℝ) • (xe 5 - xe 0) := by
  ext i; fin_cases i <;> norm_num [xe]

theorem K1_xe : K1 xe < 0 := by
  simp only [K1, frameY, frameE_xe, inv_one, Matrix.one_mulVec]
  simp [xe]
  norm_num

theorem Delta_xe : 0 < Delta xe := by
  simp only [Delta, xe, det3_expand, PiLp.sub_apply]
  norm_num

/-- All 13 discharged fields, the hypotheses `ht1`, `hK1`, `Delta > 0` and the four remaining frame
fields (`fF34`, `fF53`, `pc1`, `pc2`) hold at one exact shape. -/
theorem sat305 : ∃ s t : ℝ, 1 < s ∧ 1 < t ∧ 0 < Delta xe ∧ K1 xe < 0 ∧
    (0 < ⟪Fe.N 0, xe 4 - xe 3⟫ ∧ 0 < ⟪Fe.N 1, xe 4 - xe 3⟫ ∧ 0 < ⟪Fe.N 2, xe 4 - xe 3⟫ ∧
      0 < det3 (xe 2 - xe 6) (xe 5 - xe 6) (xe 4 - xe 3) ∧
      det3 (xe 2 - xe 6) (xe 0 - xe 5) (xe 4 - xe 3) < 0 ∧
      det3 (xe 2 - xe 6) (xe 4 - xe 5) (xe 4 - xe 3) < 0 ∧
      0 < det3 (xe 0 - xe 5) (xe 2 - xe 5) (xe 4 - xe 3) ∧
      det3 (xe 0 - xe 5) (xe 4 - xe 2) (xe 4 - xe 3) < 0 ∧
      det3 (xe 0 - xe 5) (xe 6 - xe 2) (xe 4 - xe 3) < 0 ∧
      ⟪Fe.N 0, xe 3 - xe 5⟫ < 0 ∧ ⟪Fe.N 1, xe 3 - xe 5⟫ < 0 ∧ ⟪Fe.N 4, xe 3 - xe 5⟫ < 0 ∧
      det3 (xe 3 - xe 2) (xe 6 - xe 2) (xe 3 - xe 5) < 0) ∧
    (0 < ⟪Fe.N 5, xe 4 - xe 3⟫ ∧ 0 < ⟪Fe.N 5, xe 3 - xe 5⟫ ∧
      0 < det3 (xe 3 - xe 2) (xe 1 - xe 6) (xe 3 - xe 5) ∧
      0 < det3 (xe 3 - xe 2) (xe 4 - xe 6) (xe 3 - xe 5)) := by
  refine ⟨26 / 25, 56 / 25, by norm_num, by norm_num, Delta_xe, K1_xe, ?_, ?_⟩
  · have h := hx3_xe
    have s1 : (1 : ℝ) < 26 / 25 := by norm_num
    have t1 : (1 : ℝ) < 56 / 25 := by norm_num
    exact ⟨fA34_of Fe h s1 (by linarith), fB34_of Fe h s1 (by linarith), fC34_of Fe h s1,
      pa0_of Fe h s1 (by linarith) Delta_xe K1_xe, pa1_of Fe h s1 Delta_xe K1_xe,
      pa2_of Fe h s1 (by linarith) Delta_xe K1_xe, pb0_of Fe h s1 Delta_xe,
      pb1_of Fe h s1 Delta_xe, pb2_of Fe h s1 Delta_xe K1_xe, fA53_of Fe h (by linarith) t1,
      fB53_of Fe h (by linarith) t1, fE53_of Fe h t1, pc0_of Fe h (by linarith) t1 Delta_xe K1_xe⟩
  · obtain ⟨⟨_, _, _, f34⟩, _⟩ := sat34
    obtain ⟨⟨_, _, _, f53⟩, _, c1, c2⟩ := sat53
    exact ⟨f34, f53, c1, c2⟩

end Minimality.SeamRoute2
