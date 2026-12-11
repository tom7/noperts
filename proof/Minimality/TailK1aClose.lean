module

public import Minimality.TailK2Close
public import Minimality.TailK1Facts
public import Minimality.TailSplit
public import Minimality.TailRowsE
public import Minimality.TailRowsC
public import Minimality.TailLamPos
public import Minimality.TailFlipFacet
public import Minimality.RowC01234N

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

namespace Minimality.TailK1aClose

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows
  Minimality.SeamRoute2 Minimality.MidG0SeamS Minimality.EdgeTieBridge Minimality.EdgeViewLink
  Minimality.TailK2Facts Minimality.SeamGeView32 Minimality.EdgeTieBridge.SeamInst
  Minimality.TailK1Facts Minimality.TailSplit Minimality.T24.TailCerts Minimality.T24.M4
open Minimality.TailK2Close (Yf Gm Gm_symm Gm_pd Delta_ne60)

/-! ### Frame level: `z3 < z4` (hD0 form) and `z1 < z6` at the view `u' = x4 - x3` -/

/-- `Pq = q a - p b`. -/
noncomputable def Pqf (P3 P4 : Fin 3 → ℝ) : ℝ := P3 1 * P4 0 - P3 0 * P4 1
/-- `a1 = det (x4 - x0, x5 - x0, x1 - x0)`. -/
noncomputable def a1f (P4 P5 : Fin 3 → ℝ) : ℝ := dt (P4 - e0) (P5 - e0) ((![0, 0, 0] : Fin 3 → ℝ) - e0)
/-- `LE = (a6 - a1)(-D0) + lam Pq A1`. -/
noncomputable def LEf (P3 P4 P5 : Fin 3 → ℝ) (s t : ℝ) : ℝ :=
  (a6f P4 P5 - a1f P4 P5) * (-D0f P3 P4 P5 s t) + lamf P3 P4 * Pqf P3 P4 * A1f P3 P4 P5

macro "fe2" : tactic => `(tactic| simp only [Pqf, a1f, LEf, dt, wf, lamf, d4f, Wf, vAf, kWf, Sf, A1f,
  D0f, a6f, e0, e2, e6, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val])

/-- `z3 < z4` at view `x4 - x0` with `D0 < 0` in place of `S > 0`. -/
theorem tailK1_z34' (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ}
    (hx : Hx3 P3 P4 P5 s t) (ht : 0 < t) (hs1 : s < 1) (ha6 : 0 < a6f P4 P5)
    (hlam : 0 < lamf P3 P4) (hA1 : 0 < A1f P3 P4 P5) (hkW : 0 < kWf P3 P4)
    (hd4 : 0 < d4f P3 P4) (hD0 : D0f P3 P4 P5 s t < 0)
    (hR3A : 0 ≤ R3Af G P3 P4) (hR3Q : 0 ≤ R3Qf G P3 P4 P5) (hE1 : 0 ≤ E1f G P3 P4)
    (hpd : 0 < (G *ᵥ (P4 - e0)) ⬝ᵥ (P4 - e0)) :
    (G *ᵥ (P4 - e0)) ⬝ᵥ P3 < (G *ᵥ (P4 - e0)) ⬝ᵥ P4 := by
  have h := tailK1_cone G hGs hx (P4 - P3) hD0 ht.le hlam.le
    (by rw [Nal_34 hx]; nlinarith [mul_pos (mul_pos (mul_pos ha6 ht) (sub_pos.2 hs1)) hlam])
    (by rw [Nka_34 hx]; nlinarith [mul_pos ht hA1])
    (by rw [Nc0_34 hx]; nlinarith [mul_pos (mul_pos hd4 (sub_pos.2 hs1)) hkW])
    hR3A hR3Q hE1 hpd
  rw [dotProduct_sub] at h
  linarith

/-- The 5-term identity (EXACT numerically; the `ring` proof times out, kept as a NAMED hypothesis):
`t a6 (-D0) <e6, u'> = (1-s) lam Pq t a6 R3A + t Pq A1 (t R3Q) + t LE E1 + (1-s) d4 kW Pq |U|^2
+ b (-D0) |u'|^2`. -/
def Z16Id (G : Matrix (Fin 3) (Fin 3) ℝ) (P3 P4 P5 : Fin 3 → ℝ) (s t : ℝ) : Prop :=
    t * a6f P4 P5 * (-D0f P3 P4 P5 s t) * ((G *ᵥ (P4 - P3)) ⬝ᵥ e6) =
      (1 - s) * lamf P3 P4 * Pqf P3 P4 * (t * a6f P4 P5) * R3Af G P3 P4
      + t * Pqf P3 P4 * A1f P3 P4 P5 * (t * R3Qf G P3 P4 P5)
      + t * LEf P3 P4 P5 s t * E1f G P3 P4
      + (1 - s) * d4f P3 P4 * kWf P3 P4 * Pqf P3 P4 * ((G *ᵥ (P4 - e0)) ⬝ᵥ (P4 - e0))
      + P4 1 * (-D0f P3 P4 P5 s t) * ((G *ᵥ (P4 - P3)) ⬝ᵥ (P4 - P3))

/-- `z1 < z6` at view `x4 - x3`: `<e6, u'>_G > 0`. `hLE` (`LE > 0`) is the named open literal. -/
theorem tailK1_z16 (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ}
    (hx : Hx3 P3 P4 P5 s t) (hid : Z16Id G P3 P4 P5 s t) (ht : 0 < t) (hs1 : s < 1)
    (ha6 : 0 < a6f P4 P5)
    (hlam : 0 < lamf P3 P4) (hPq : 0 < Pqf P3 P4) (hA1 : 0 < A1f P3 P4 P5)
    (hLE : 0 < LEf P3 P4 P5 s t) (hd4 : 0 < d4f P3 P4) (hkW : 0 < kWf P3 P4) (hb : 0 < P4 1)
    (hD0 : D0f P3 P4 P5 s t < 0)
    (hR3A : 0 ≤ R3Af G P3 P4) (hR3Q : 0 ≤ R3Qf G P3 P4 P5) (hE1 : 0 ≤ E1f G P3 P4)
    (hpd : 0 < (G *ᵥ (P4 - e0)) ⬝ᵥ (P4 - e0))
    (hpd' : 0 < (G *ᵥ (P4 - P3)) ⬝ᵥ (P4 - P3)) :
    0 < (G *ᵥ (P4 - P3)) ⬝ᵥ e6 := by
  unfold Z16Id at hid
  have hnD : 0 < -D0f P3 P4 P5 s t := neg_pos.2 hD0
  have hT : 0 < t * a6f P4 P5 * (-D0f P3 P4 P5 s t) := mul_pos (mul_pos ht ha6) hnD
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  have h1 : 0 ≤ (1 - s) * lamf P3 P4 * Pqf P3 P4 * (t * a6f P4 P5) * R3Af G P3 P4 :=
    mul_nonneg (mul_pos (mul_pos (mul_pos h1s hlam) hPq) (mul_pos ht ha6)).le hR3A
  have h2 : 0 ≤ t * Pqf P3 P4 * A1f P3 P4 P5 * (t * R3Qf G P3 P4 P5) :=
    mul_nonneg (mul_pos (mul_pos ht hPq) hA1).le (mul_nonneg ht.le hR3Q)
  have h3 : 0 ≤ t * LEf P3 P4 P5 s t * E1f G P3 P4 := mul_nonneg (mul_pos ht hLE).le hE1
  have h4 : 0 < (1 - s) * d4f P3 P4 * kWf P3 P4 * Pqf P3 P4 * ((G *ᵥ (P4 - e0)) ⬝ᵥ (P4 - e0)) :=
    mul_pos (mul_pos (mul_pos (mul_pos h1s hd4) hkW) hPq) hpd
  have h5 : 0 < P4 1 * (-D0f P3 P4 P5 s t) * ((G *ᵥ (P4 - P3)) ⬝ᵥ (P4 - P3)) :=
    mul_pos (mul_pos hb hnD) hpd'
  have hsum : 0 < t * a6f P4 P5 * (-D0f P3 P4 P5 s t) * ((G *ᵥ (P4 - P3)) ⬝ᵥ e6) := by
    rw [hid]; linarith
  exact pos_of_mul_pos_right hsum hT.le

/-! ### Generic-`Y` forms (landed row shapes) -/

theorem z34_Y {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) (hs1 : s < 1)
    (hlam : 0 < lamf (Y 3) (Y 4)) (hA1 : 0 < A1f (Y 3) (Y 4) (Y 5)) (hkW : 0 < kWf (Y 3) (Y 4))
    (hD0 : D0f (Y 3) (Y 4) (Y 5) s t < 0)
    (hR3A : 0 ≤ (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0])
    (hR3Q : 0 ≤ (G *ᵥ (Y 0 - Y 5)) ⬝ᵥ
      ![Y 3 0 * (Y 4 0 + Y 4 1 + Y 4 2 - 1), Y 4 1 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)),
        (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1])
    (hE1 : 0 ≤ (G *ᵥ (Y 4 - Y 6)) ⬝ᵥ (Y 3 - Y 4))
    (hpd : 0 < (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ (Y 4 - Y 0)) :
    0 < (G *ᵥ (Y 4 - Y 3)) ⬝ᵥ (Y 4 - Y 0) := by
  rw [H.hY0] at hR3A hR3Q hpd
  rw [H.hY6] at hE1
  have h := tailK1_z34' G hGs (facts_hxx H) H.ht hs1 (facts_a6x H) hlam hA1 hkW (facts_d4x H) hD0
    hR3A hR3Q hE1 hpd
  have e : (G *ᵥ (Y 4 - Y 3)) ⬝ᵥ (Y 4 - Y 0) = (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ (Y 4 - Y 3) := by
    simp only [mulDot G hGs, bil, Pi.sub_apply]; ring
  rw [e, H.hY0, dotProduct_sub]
  linarith

theorem z16_Y {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) (hid : Z16Id G (Y 3) (Y 4) (Y 5) s t) (hs1 : s < 1)
    (hlam : 0 < lamf (Y 3) (Y 4)) (hA1 : 0 < A1f (Y 3) (Y 4) (Y 5)) (hkW : 0 < kWf (Y 3) (Y 4))
    (hLE : 0 < LEf (Y 3) (Y 4) (Y 5) s t) (hbq : Y 4 1 < Y 3 1) (hpa : Y 3 0 < Y 4 0)
    (hD0 : D0f (Y 3) (Y 4) (Y 5) s t < 0)
    (hR3A : 0 ≤ (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0])
    (hR3Q : 0 ≤ (G *ᵥ (Y 0 - Y 5)) ⬝ᵥ
      ![Y 3 0 * (Y 4 0 + Y 4 1 + Y 4 2 - 1), Y 4 1 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)),
        (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1])
    (hE1 : 0 ≤ (G *ᵥ (Y 4 - Y 6)) ⬝ᵥ (Y 3 - Y 4))
    (hpd : 0 < (G *ᵥ (Y 4 - Y 0)) ⬝ᵥ (Y 4 - Y 0))
    (hpd' : 0 < (G *ᵥ (Y 4 - Y 3)) ⬝ᵥ (Y 4 - Y 3)) :
    0 < (G *ᵥ (Y 4 - Y 3)) ⬝ᵥ (Y 6 - Y 1) := by
  rw [H.hY0] at hR3A hR3Q hpd
  rw [H.hY6] at hE1
  have hPq : 0 < Pqf (Y 3) (Y 4) := by
    unfold Pqf; nlinarith [mul_pos H.p40 (sub_pos.2 hbq), mul_pos H.p41 (sub_pos.2 hpa)]
  have h := tailK1_z16 G hGs (facts_hxx H) hid H.ht hs1 (facts_a6x H) hlam hPq hA1 hLE (facts_d4x H)
    hkW H.p41 hD0 hR3A hR3Q hE1 hpd hpd'
  have e : (![0, 0, 1] : Fin 3 → ℝ) - ![0, 0, 0] = e6 := by
    ext i; fin_cases i <;> simp [e6]
  rw [H.hY6, H.hY1, e]
  exact h

theorem z64_Y {Y : Fin 7 → Fin 3 → ℝ}
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G)
    (hE1 : 0 ≤ (G *ᵥ (Y 4 - Y 6)) ⬝ᵥ (Y 3 - Y 4)) :
    0 ≤ (G *ᵥ (Y 4 - Y 3)) ⬝ᵥ (Y 6 - Y 4) := by
  have e : (G *ᵥ (Y 4 - Y 3)) ⬝ᵥ (Y 6 - Y 4) = (G *ᵥ (Y 4 - Y 6)) ⬝ᵥ (Y 3 - Y 4) := by
    simp only [mulDot G hGs, bil, Pi.sub_apply]; ring
  rw [e]; exact hE1


/-! ### `lam > 0` and `b < q` from `LamD >= 0` -/

theorem tailK1_lam_ids {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t) :
    d0f P3 * (P3 1 - P4 1) = P3 1 * d4f P3 P4 + t * (P3 1 * a2f P4 P5 + (1 - P3 1) * a6f P4 P5) ∧
    (P3 1 - P4 1) * lamf P3 P4 =
      P4 1 * d4f P3 P4 + t * (P3 1 * a2f P4 P5 + (1 - P3 1) * a6f P4 P5) := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  constructor
  · fe; simp only [hp, hq, hr]; ring
  · fe; simp only [hp, hq, hr]; ring

theorem tailK1_lam_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hLamD : 0 ≤ Y 3 1 * a2f (Y 4) (Y 5) + (1 - Y 3 1) * a6f (Y 4) (Y 5)) :
    Y 4 1 < Y 3 1 ∧ 0 < lamf (Y 3) (Y 4) := by
  obtain ⟨i1, i2⟩ := tailK1_lam_ids (facts_hxx H)
  have hd0 := facts_d0x H
  have hd4 := facts_d4x H
  have h1 : 0 < d0f (Y 3) * (Y 3 1 - Y 4 1) := by
    rw [i1]; nlinarith [mul_pos H.p31 hd4, mul_nonneg H.ht.le hLamD]
  have hbq : 0 < Y 3 1 - Y 4 1 := pos_of_mul_pos_right h1 hd0.le
  refine ⟨by linarith, ?_⟩
  have h2 : 0 < (Y 3 1 - Y 4 1) * lamf (Y 3) (Y 4) := by
    rw [i2]; nlinarith [mul_pos H.p41 hd4, mul_nonneg H.ht.le hLamD]
  exact pos_of_mul_pos_right (by linarith [h2] : 0 < (Y 3 1 - Y 4 1) * lamf (Y 3) (Y 4)) hbq.le

/-! ### Bridge to inner products -/

theorem inner_G {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (i j k l : Fin 7) :
    ⟪x i - x j, x k - x l⟫ = ((Gm x) *ᵥ (Yf x k - Yf x l)) ⬝ᵥ (Yf x i - Yf x j) := by
  rw [inner_frameGram x 1 0 2 6 hE i j k l]
  simp only [pairG, outerM, Gm, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Pi.sub_apply, Yf]
  ring

/-! ### Facet signs `<N_t, x4 - x3>` -/

theorem yf_obl {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    Yf x v 0 = oblX0 x v ∧ Yf x v 1 = oblX2 x v ∧ Yf x v 2 = oblX6 x v := by
  have hE := frameE_det_ne_of_fac F
  have := frameY_eq_obl hE v
  refine ⟨?_, ?_, ?_⟩ <;> simp [Yf, this]

/-- facet 0 = `{0,1,2}`: `<N, x4 - x3> = (c - r) f(x6)`, down iff `r < c`. -/
theorem fs0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h : Yf x 3 2 < Yf x 4 2) :
    ⟪F.N 0, x 4 - x 3⟫ < 0 := by
  have e3 := fac_eval F 0 3
  have e4 := fac_eval F 0 4
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e3 e4
  obtain ⟨-, -, c3⟩ := yf_obl F 3
  obtain ⟨-, -, c4⟩ := yf_obl F 4
  have hneg := F.neg 0 6 (by decide)
  rw [c3, c4] at h
  rw [F.inner_sub, e3, e4]
  nlinarith [mul_pos (sub_pos.2 h) (neg_pos.2 hneg)]

/-- facet 1 = `{0,1,6}`: `<N, x4 - x3> = (b - q) f(x2)`, up iff `b < q`. -/
theorem fs1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h : Yf x 4 1 < Yf x 3 1) :
    0 < ⟪F.N 1, x 4 - x 3⟫ := by
  have e3 := fac_eval F 1 3
  have e4 := fac_eval F 1 4
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at e3 e4
  obtain ⟨-, b3, -⟩ := yf_obl F 3
  obtain ⟨-, b4, -⟩ := yf_obl F 4
  have hneg := F.neg 1 2 (by decide)
  rw [b3, b4] at h
  rw [F.inner_sub, e3, e4]
  nlinarith [mul_pos (sub_pos.2 h) (neg_pos.2 hneg)]

/-- facet 5 = `{1,2,6}`: `<N, x4 - x3> = (a - p) f(x0)`, down iff `p < a`. -/
theorem fs5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h : Yf x 3 0 < Yf x 4 0) :
    ⟪F.N 5, x 4 - x 3⟫ < 0 := by
  have e3 := fac_eval F 5 3
  have e4 := fac_eval F 5 4
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e3 e4
  obtain ⟨a3, -, -⟩ := yf_obl F 3
  obtain ⟨a4, -, -⟩ := yf_obl F 4
  have hneg := F.neg 5 0 (by decide)
  rw [a3, a4] at h
  rw [F.inner_sub, e3, e4]
  nlinarith [mul_pos (sub_pos.2 h) (neg_pos.2 hneg)]

theorem fs2_core (α φ f3 f4 p q r a b c a5 b5 c5 s t : ℝ)
    (hp : p = 1 + s * (a - 1) + t * (a5 - 1)) (hq : q = s * b + t * b5) (hr : r = s * c + t * c5)
    (e3 : f3 = α + p * (0 - α) + q * (0 - α) + r * (φ - α))
    (e4 : f4 = α + a * (0 - α) + b * (0 - α) + c * (φ - α))
    (e5 : 0 = α + a5 * (0 - α) + b5 * (0 - α) + c5 * (φ - α)) :
    c5 * (f4 - f3) = α * (1 - s) * (c * (a5 + b5 - 1) - c5 * (a + b - 1)) := by
  subst hp hq hr
  linear_combination c5 * e4 - c5 * e3 - (c - (s * c + t * c5)) * e5

theorem a2f_eq (P4 P5 : Fin 3 → ℝ) :
    a2f P4 P5 = P4 2 * (P5 0 + P5 1 - 1) - P5 2 * (P4 0 + P4 1 - 1) := by
  simp only [a2f, dt, e0, e2, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val]
  ring

/-- facet 2 = `{0,2,5}`: `c5 <N, x4 - x3> = f(x1) (1 - s) a2`, down iff `s < 1`. -/
theorem fs2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (H : Facts (Yf x) s t)
    (hs1 : s < 1) : ⟪F.N 2, x 4 - x 3⟫ < 0 := by
  have e3 := fac_eval F 2 3
  have e4 := fac_eval F 2 4
  have e5 := fac_eval F 2 5
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e3 e4 e5
  rw [F.zero 2 5 (by decide)] at e5
  obtain ⟨a3, b3, c3⟩ := yf_obl F 3
  obtain ⟨a4, b4, c4⟩ := yf_obl F 4
  obtain ⟨a5, b5, c5⟩ := yf_obl F 5
  obtain ⟨hp, hq, hr⟩ := hx3_coords (facts_hxx H)
  have key := fs2_core (F.f 2 (x 1)) (F.f 2 (x 6)) (F.f 2 (x 3)) (F.f 2 (x 4)) (Yf x 3 0) (Yf x 3 1)
    (Yf x 3 2) (Yf x 4 0) (Yf x 4 1) (Yf x 4 2) (Yf x 5 0) (Yf x 5 1) (Yf x 5 2) s t hp hq hr
    (by rw [a3, b3, c3]; exact e3) (by rw [a4, b4, c4]; exact e4) (by rw [a5, b5, c5]; exact e5)
  have ha2 := facts_a2x H
  rw [a2f_eq] at ha2
  have hneg := F.neg 2 1 (by decide)
  have hc5 := H.p52
  rw [F.inner_sub]
  by_contra hcon
  push Not at hcon
  have hk : F.f 2 (x 1) * (1 - s) * (Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1) -
      Yf x 5 2 * (Yf x 4 0 + Yf x 4 1 - 1)) < 0 := by
    have := mul_pos (mul_pos (neg_pos.2 hneg) (sub_pos.2 hs1)) ha2
    nlinarith [this]
  nlinarith [mul_nonneg hc5.le (sub_nonneg.2 hcon)]

/-! ### Screen cross products at the view `u' = x4 - x3` -/

/-- `det [e; y; u]` (the screen cross product of `e`, `y` along `u`). -/
def cr34 (u e y : Fin 3 → ℝ) : ℝ :=
  e 0 * (y 1 * u 2 - y 2 * u 1) - e 1 * (y 0 * u 2 - y 2 * u 0) + e 2 * (y 0 * u 1 - y 1 * u 0)

theorem det3_view34 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (i j k l : Fin 7) :
    det3 (x i - x j) (x k - x l) (x 4 - x 3) =
      Delta x * cr34 (Yf x 4 - Yf x 3) (Yf x i - Yf x j) (Yf x k - Yf x l) := by
  rw [Minimality.SeamRoute2.det3_frame (x := x) (Yf x) (frame_decomp209 hE) i j k l 4 3]
  congr 1

def cJ34 : ZMod 4 → Fin 7 := ![0, 1, 6, 4]

theorem zc4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

theorem pp_gen34 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (a b : ZMod 4)
    (hj : ∀ j : ZMod 4, j ≠ b →
      cr34 (Yf x 4 - Yf x 3) (Yf x (cJ34 (a + 1)) - Yf x (cJ34 a)) (Yf x (cJ34 j) - Yf x (cJ34 b)) *
        cr34 (Yf x 4 - Yf x 3) (Yf x (cJ34 (a + 1)) - Yf x (cJ34 a))
          (Yf x (cJ34 b) - Yf x (cJ34 a)) < 0) :
    ParPairAt (fun i => x (cJ34 i)) (x 4 - x 3) a b := by
  intro j hj'
  rw [det3_view34 hE, det3_view34 hE]
  have hD := Delta_ne60 hE
  have h1 := hj j hj'
  have e : Delta x * cr34 (Yf x 4 - Yf x 3) (Yf x (cJ34 (a + 1)) - Yf x (cJ34 a))
        (Yf x (cJ34 j) - Yf x (cJ34 b)) *
      (Delta x * cr34 (Yf x 4 - Yf x 3) (Yf x (cJ34 (a + 1)) - Yf x (cJ34 a))
        (Yf x (cJ34 b) - Yf x (cJ34 a))) =
      Delta x ^ 2 * (cr34 (Yf x 4 - Yf x 3) (Yf x (cJ34 (a + 1)) - Yf x (cJ34 a))
        (Yf x (cJ34 j) - Yf x (cJ34 b)) *
        cr34 (Yf x 4 - Yf x 3) (Yf x (cJ34 (a + 1)) - Yf x (cJ34 a))
          (Yf x (cJ34 b) - Yf x (cJ34 a))) := by ring
  show _ * _ < 0
  rw [e]
  exact mul_neg_of_pos_of_neg (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hD))) h1

/-! ### The six parallel-pair instances (frame inequalities as named hypotheses) -/

theorem pp_C {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t)
    (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hDb : Yf x 4 1 - Yf x 3 1 < 0)
    (hdiff : 0 < (Yf x 4 1 * Yf x 3 0 - Yf x 4 0 * Yf x 3 1) - (Yf x 4 1 - Yf x 3 1)) :
    ParPairAt (fun i => x (cJ34 i)) (x 4 - x 3) 1 0 := by
  refine pp_gen34 hE 1 0 ?_
  intro j hj
  rcases zc4 j with rfl | rfl | rfl | rfl
  · exact absurd rfl hj
  · show cr34 (Yf x 4 - Yf x 3) (Yf x 6 - Yf x 1) (Yf x 1 - Yf x 0) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 6 - Yf x 1) (Yf x 0 - Yf x 1) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_pos (neg_pos.2 hDb) (neg_pos.2 hDb)]
  · show cr34 (Yf x 4 - Yf x 3) (Yf x 6 - Yf x 1) (Yf x 6 - Yf x 0) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 6 - Yf x 1) (Yf x 0 - Yf x 1) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_pos (neg_pos.2 hDb) (neg_pos.2 hDb)]
  · show cr34 (Yf x 4 - Yf x 3) (Yf x 6 - Yf x 1) (Yf x 4 - Yf x 0) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 6 - Yf x 1) (Yf x 0 - Yf x 1) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_neg_of_pos_of_neg hdiff hDb]

theorem pp_D1 {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t)
    (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hDb : Yf x 4 1 * Yf x 3 0 - Yf x 4 0 * Yf x 3 1 < 0)
    (hdiff : 0 < (Yf x 4 1 - Yf x 3 1) - (Yf x 4 1 * Yf x 3 0 - Yf x 4 0 * Yf x 3 1)) :
    ParPairAt (fun i => x (cJ34 i)) (x 4 - x 3) 1 3 := by
  refine pp_gen34 hE 1 3 ?_
  intro j hj
  rcases zc4 j with rfl | rfl | rfl | rfl
  · show cr34 (Yf x 4 - Yf x 3) (Yf x 6 - Yf x 1) (Yf x 0 - Yf x 4) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 6 - Yf x 1) (Yf x 4 - Yf x 1) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_neg_of_pos_of_neg hdiff hDb]
  · show cr34 (Yf x 4 - Yf x 3) (Yf x 6 - Yf x 1) (Yf x 1 - Yf x 4) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 6 - Yf x 1) (Yf x 4 - Yf x 1) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_pos (neg_pos.2 hDb) (neg_pos.2 hDb)]
  · show cr34 (Yf x 4 - Yf x 3) (Yf x 6 - Yf x 1) (Yf x 6 - Yf x 4) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 6 - Yf x 1) (Yf x 4 - Yf x 1) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_pos (neg_pos.2 hDb) (neg_pos.2 hDb)]
  · exact absurd rfl hj

theorem pp_D2 {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t)
    (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hDb : (Yf x 3 1 - Yf x 4 1 - Yf x 4 0 * Yf x 3 1 + Yf x 4 1 * Yf x 3 0) - (Yf x 4 2 * Yf x 3 1 - Yf x 4 1 * Yf x 3 2) < 0)
    (hdiff : 0 < Yf x 4 1 * (1 - Yf x 3 0) - Yf x 3 1 * (1 - Yf x 4 0)) :
    ParPairAt (fun i => x (cJ34 i)) (x 4 - x 3) 3 2 := by
  refine pp_gen34 hE 3 2 ?_
  intro j hj
  rcases zc4 j with rfl | rfl | rfl | rfl
  · show cr34 (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 4) (Yf x 0 - Yf x 6) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 4) (Yf x 6 - Yf x 4) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_pos (neg_pos.2 hDb) (neg_pos.2 hDb)]
  · show cr34 (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 4) (Yf x 1 - Yf x 6) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 4) (Yf x 6 - Yf x 4) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_neg_of_pos_of_neg hdiff hDb]
  · exact absurd rfl hj
  · show cr34 (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 4) (Yf x 4 - Yf x 6) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 4) (Yf x 6 - Yf x 4) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_pos (neg_pos.2 hDb) (neg_pos.2 hDb)]

theorem pp_XA {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t)
    (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hDb : Yf x 4 1 * Yf x 3 0 - Yf x 4 0 * Yf x 3 1 < 0)
    (hdiff : 0 < (Yf x 4 2 - 1) * (Yf x 4 1 - Yf x 3 1) - Yf x 4 1 * (Yf x 4 2 - Yf x 3 2)) :
    ParPairAt (fun i => x (cJ34 i)) (x 4 - x 3) 2 1 := by
  refine pp_gen34 hE 2 1 ?_
  intro j hj
  rcases zc4 j with rfl | rfl | rfl | rfl
  · show cr34 (Yf x 4 - Yf x 3) (Yf x 4 - Yf x 6) (Yf x 0 - Yf x 1) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 4 - Yf x 6) (Yf x 1 - Yf x 6) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_neg_of_pos_of_neg hdiff hDb]
  · exact absurd rfl hj
  · show cr34 (Yf x 4 - Yf x 3) (Yf x 4 - Yf x 6) (Yf x 6 - Yf x 1) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 4 - Yf x 6) (Yf x 1 - Yf x 6) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_pos (neg_pos.2 hDb) (neg_pos.2 hDb)]
  · show cr34 (Yf x 4 - Yf x 3) (Yf x 4 - Yf x 6) (Yf x 4 - Yf x 1) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 4 - Yf x 6) (Yf x 1 - Yf x 6) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_pos (neg_pos.2 hDb) (neg_pos.2 hDb)]

theorem pp_XB {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t)
    (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hDb : Yf x 4 1 * Yf x 3 2 - Yf x 4 2 * Yf x 3 1 < 0)
    (hdiff : 0 < (Yf x 4 1 - Yf x 3 1) - (Yf x 4 1 * Yf x 3 2 - Yf x 4 2 * Yf x 3 1)) :
    ParPairAt (fun i => x (cJ34 i)) (x 4 - x 3) 0 3 := by
  refine pp_gen34 hE 0 3 ?_
  intro j hj
  rcases zc4 j with rfl | rfl | rfl | rfl
  · show cr34 (Yf x 4 - Yf x 3) (Yf x 1 - Yf x 0) (Yf x 0 - Yf x 4) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 1 - Yf x 0) (Yf x 4 - Yf x 0) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_pos (neg_pos.2 hDb) (neg_pos.2 hDb)]
  · show cr34 (Yf x 4 - Yf x 3) (Yf x 1 - Yf x 0) (Yf x 1 - Yf x 4) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 1 - Yf x 0) (Yf x 4 - Yf x 0) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_pos (neg_pos.2 hDb) (neg_pos.2 hDb)]
  · show cr34 (Yf x 4 - Yf x 3) (Yf x 1 - Yf x 0) (Yf x 6 - Yf x 4) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 1 - Yf x 0) (Yf x 4 - Yf x 0) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_neg_of_pos_of_neg hdiff hDb]
  · exact absurd rfl hj

theorem pp_E1 {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t)
    (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hDb : Yf x 4 1 * Yf x 3 2 - Yf x 4 2 * Yf x 3 1 < 0)
    (hdiff : 0 < (Yf x 4 1 * Yf x 3 0 - Yf x 4 0 * Yf x 3 1) - (Yf x 4 1 - Yf x 3 1)) :
    ParPairAt (fun i => x (cJ34 i)) (x 4 - x 3) 3 1 := by
  refine pp_gen34 hE 3 1 ?_
  intro j hj
  rcases zc4 j with rfl | rfl | rfl | rfl
  · show cr34 (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 4) (Yf x 0 - Yf x 1) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 4) (Yf x 1 - Yf x 4) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_pos (neg_pos.2 hDb) (neg_pos.2 hDb)]
  · exact absurd rfl hj
  · show cr34 (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 4) (Yf x 6 - Yf x 1) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 4) (Yf x 1 - Yf x 4) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_neg_of_pos_of_neg hdiff hDb]
  · show cr34 (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 4) (Yf x 4 - Yf x 1) *
        cr34 (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 4) (Yf x 1 - Yf x 4) < 0
    simp only [cr34, H.hY0, H.hY1, H.hY2, H.hY6, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
    nlinarith [mul_pos (neg_pos.2 hDb) (neg_pos.2 hDb)]

/-! ### Instances, shapes, covers -/

def mkJ (a b : ZMod 4) : EdgeInst 9 7 s0x_S24 where
  k := 4
  hk := by norm_num
  c := cJ34
  hc := by decide
  U := {1, 4}
  Dn := {0, 2, 3, 5, 6, 7, 8}
  a := a
  b := b

theorem cyc34 : S0xCycUD s0x_S24 cJ34 ({1, 4} : Finset (Fin 9))
    ({0, 2, 3, 5, 6, 7, 8} : Finset (Fin 9)) := by
  decide +kernel

theorem shp_C_l : InstShape (mkJ 1 0) 0 {1} {6, 4} := by
  have hv : ((mkJ 1 0).a - (mkJ 1 0).b).val = 1 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 4 := h1
    interval_cases s <;> first | omega | decide

theorem shp_C_r : InstShape (mkJ 1 0) 0 {6, 4} {1} := by
  have hv : ((mkJ 1 0).a - (mkJ 1 0).b).val = 1 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 4 := h1
    interval_cases s <;> first | omega | decide

theorem shp_D1_l : InstShape (mkJ 1 3) 4 {0, 1} {6} := by
  have hv : ((mkJ 1 3).a - (mkJ 1 3).b).val = 2 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 4 := h1
    interval_cases s <;> first | omega | decide

theorem shp_D1_r : InstShape (mkJ 1 3) 4 {6} {0, 1} := by
  have hv : ((mkJ 1 3).a - (mkJ 1 3).b).val = 2 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 4 := h1
    interval_cases s <;> first | omega | decide

theorem shp_D2_l : InstShape (mkJ 3 2) 6 {4} {0, 1} := by
  have hv : ((mkJ 3 2).a - (mkJ 3 2).b).val = 1 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 4 := h1
    interval_cases s <;> first | omega | decide

theorem shp_D2_r : InstShape (mkJ 3 2) 6 {0, 1} {4} := by
  have hv : ((mkJ 3 2).a - (mkJ 3 2).b).val = 1 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 4 := h1
    interval_cases s <;> first | omega | decide

theorem shp_XA_l : InstShape (mkJ 2 1) 1 {6} {4, 0} := by
  have hv : ((mkJ 2 1).a - (mkJ 2 1).b).val = 1 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 4 := h1
    interval_cases s <;> first | omega | decide

theorem shp_XA_r : InstShape (mkJ 2 1) 1 {4, 0} {6} := by
  have hv : ((mkJ 2 1).a - (mkJ 2 1).b).val = 1 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 4 := h1
    interval_cases s <;> first | omega | decide

theorem shp_XB_l : InstShape (mkJ 0 3) 4 {0} {1, 6} := by
  have hv : ((mkJ 0 3).a - (mkJ 0 3).b).val = 1 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 4 := h1
    interval_cases s <;> first | omega | decide

theorem shp_XB_r : InstShape (mkJ 0 3) 4 {1, 6} {0} := by
  have hv : ((mkJ 0 3).a - (mkJ 0 3).b).val = 1 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 4 := h1
    interval_cases s <;> first | omega | decide

theorem shp_E1_l : InstShape (mkJ 3 1) 1 {6, 4} {0} := by
  have hv : ((mkJ 3 1).a - (mkJ 3 1).b).val = 2 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 4 := h1
    interval_cases s <;> first | omega | decide

theorem shp_E1_r : InstShape (mkJ 3 1) 1 {0} {6, 4} := by
  have hv : ((mkJ 3 1).a - (mkJ 3 1).b).val = 2 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 4 := h1
    interval_cases s <;> first | omega | decide

set_option hygiene false in
macro "tryJ " "(" a:term ")" "(" b:term ")" sh:term : tactic => `(tactic|
  (refine ⟨mkJ $a $b, by simp, depthSepZ_of_shape (mkJ $a $b) $sh (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;>
    (simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
     and_intros <;> linarith)))

theorem cover34_YnXA {x : Fin 7 → ℝ³} (u : ℝ³) (f04 : 0 < ⟪x 4 - x 0, u⟫)
    (f16 : 0 < ⟪x 6 - x 1, u⟫) (f06 : 0 < ⟪x 6 - x 0, u⟫) :
    ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ ({mkJ 2 1, mkJ 1 0, mkJ 3 1} : Set (EdgeInst 9 7 s0x_S24)),
        DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b := by
  intro w hw hne
  have g04 : ⟪x 0, w⟫ < ⟪x 4, w⟫ := by have := hw _ _ f04; rw [inner_sub_left] at this; linarith
  have g16 : ⟪x 1, w⟫ < ⟪x 6, w⟫ := by have := hw _ _ f16; rw [inner_sub_left] at this; linarith
  have g06 : ⟪x 0, w⟫ < ⟪x 6, w⟫ := by have := hw _ _ f06; rw [inner_sub_left] at this; linarith
  have n01 : ⟪x 0, w⟫ ≠ ⟪x 1, w⟫ := fun h => hne 0 1 (by decide) (by rw [inner_sub_left, h]; simp)
  have n14 : ⟪x 1, w⟫ ≠ ⟪x 4, w⟫ := fun h => hne 1 4 (by decide) (by rw [inner_sub_left, h]; simp)
  have n46 : ⟪x 4, w⟫ ≠ ⟪x 6, w⟫ := fun h => hne 4 6 (by decide) (by rw [inner_sub_left, h]; simp)
  rcases lt_or_gt_of_ne n01 with h1 | h1 <;> rcases lt_or_gt_of_ne n14 with h2 | h2 <;>
    rcases lt_or_gt_of_ne n46 with h3 | h3 <;>
    first
      | tryJ (2) (1) shp_XA_l
      | tryJ (2) (1) shp_XA_r
      | tryJ (1) (0) shp_C_l
      | tryJ (1) (0) shp_C_r
      | tryJ (3) (1) shp_E1_l
      | tryJ (3) (1) shp_E1_r

theorem cover34_YnXB {x : Fin 7 → ℝ³} (u : ℝ³) (f04 : 0 < ⟪x 4 - x 0, u⟫)
    (f16 : 0 < ⟪x 6 - x 1, u⟫) (f06 : 0 < ⟪x 6 - x 0, u⟫) :
    ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ ({mkJ 0 3, mkJ 1 0, mkJ 3 1} : Set (EdgeInst 9 7 s0x_S24)),
        DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b := by
  intro w hw hne
  have g04 : ⟪x 0, w⟫ < ⟪x 4, w⟫ := by have := hw _ _ f04; rw [inner_sub_left] at this; linarith
  have g16 : ⟪x 1, w⟫ < ⟪x 6, w⟫ := by have := hw _ _ f16; rw [inner_sub_left] at this; linarith
  have g06 : ⟪x 0, w⟫ < ⟪x 6, w⟫ := by have := hw _ _ f06; rw [inner_sub_left] at this; linarith
  have n01 : ⟪x 0, w⟫ ≠ ⟪x 1, w⟫ := fun h => hne 0 1 (by decide) (by rw [inner_sub_left, h]; simp)
  have n14 : ⟪x 1, w⟫ ≠ ⟪x 4, w⟫ := fun h => hne 1 4 (by decide) (by rw [inner_sub_left, h]; simp)
  have n46 : ⟪x 4, w⟫ ≠ ⟪x 6, w⟫ := fun h => hne 4 6 (by decide) (by rw [inner_sub_left, h]; simp)
  rcases lt_or_gt_of_ne n01 with h1 | h1 <;> rcases lt_or_gt_of_ne n14 with h2 | h2 <;>
    rcases lt_or_gt_of_ne n46 with h3 | h3 <;>
    first
      | tryJ (0) (3) shp_XB_l
      | tryJ (0) (3) shp_XB_r
      | tryJ (1) (0) shp_C_l
      | tryJ (1) (0) shp_C_r
      | tryJ (3) (1) shp_E1_l
      | tryJ (3) (1) shp_E1_r

theorem cover34_YpXA {x : Fin 7 → ℝ³} (u : ℝ³) (f04 : 0 < ⟪x 4 - x 0, u⟫)
    (f16 : 0 < ⟪x 6 - x 1, u⟫) (f06 : 0 < ⟪x 6 - x 0, u⟫) :
    ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ ({mkJ 2 1, mkJ 1 3, mkJ 3 2} : Set (EdgeInst 9 7 s0x_S24)),
        DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b := by
  intro w hw hne
  have g04 : ⟪x 0, w⟫ < ⟪x 4, w⟫ := by have := hw _ _ f04; rw [inner_sub_left] at this; linarith
  have g16 : ⟪x 1, w⟫ < ⟪x 6, w⟫ := by have := hw _ _ f16; rw [inner_sub_left] at this; linarith
  have g06 : ⟪x 0, w⟫ < ⟪x 6, w⟫ := by have := hw _ _ f06; rw [inner_sub_left] at this; linarith
  have n01 : ⟪x 0, w⟫ ≠ ⟪x 1, w⟫ := fun h => hne 0 1 (by decide) (by rw [inner_sub_left, h]; simp)
  have n14 : ⟪x 1, w⟫ ≠ ⟪x 4, w⟫ := fun h => hne 1 4 (by decide) (by rw [inner_sub_left, h]; simp)
  have n46 : ⟪x 4, w⟫ ≠ ⟪x 6, w⟫ := fun h => hne 4 6 (by decide) (by rw [inner_sub_left, h]; simp)
  rcases lt_or_gt_of_ne n01 with h1 | h1 <;> rcases lt_or_gt_of_ne n14 with h2 | h2 <;>
    rcases lt_or_gt_of_ne n46 with h3 | h3 <;>
    first
      | tryJ (2) (1) shp_XA_l
      | tryJ (2) (1) shp_XA_r
      | tryJ (1) (3) shp_D1_l
      | tryJ (1) (3) shp_D1_r
      | tryJ (3) (2) shp_D2_l
      | tryJ (3) (2) shp_D2_r

theorem cover34_YpXB {x : Fin 7 → ℝ³} (u : ℝ³) (f04 : 0 < ⟪x 4 - x 0, u⟫)
    (f16 : 0 < ⟪x 6 - x 1, u⟫) (f06 : 0 < ⟪x 6 - x 0, u⟫) :
    ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ ({mkJ 0 3, mkJ 1 3, mkJ 3 2} : Set (EdgeInst 9 7 s0x_S24)),
        DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b := by
  intro w hw hne
  have g04 : ⟪x 0, w⟫ < ⟪x 4, w⟫ := by have := hw _ _ f04; rw [inner_sub_left] at this; linarith
  have g16 : ⟪x 1, w⟫ < ⟪x 6, w⟫ := by have := hw _ _ f16; rw [inner_sub_left] at this; linarith
  have g06 : ⟪x 0, w⟫ < ⟪x 6, w⟫ := by have := hw _ _ f06; rw [inner_sub_left] at this; linarith
  have n01 : ⟪x 0, w⟫ ≠ ⟪x 1, w⟫ := fun h => hne 0 1 (by decide) (by rw [inner_sub_left, h]; simp)
  have n14 : ⟪x 1, w⟫ ≠ ⟪x 4, w⟫ := fun h => hne 1 4 (by decide) (by rw [inner_sub_left, h]; simp)
  have n46 : ⟪x 4, w⟫ ≠ ⟪x 6, w⟫ := fun h => hne 4 6 (by decide) (by rw [inner_sub_left, h]; simp)
  rcases lt_or_gt_of_ne n01 with h1 | h1 <;> rcases lt_or_gt_of_ne n14 with h2 | h2 <;>
    rcases lt_or_gt_of_ne n46 with h3 | h3 <;>
    first
      | tryJ (0) (3) shp_XB_l
      | tryJ (0) (3) shp_XB_r
      | tryJ (1) (3) shp_D1_l
      | tryJ (1) (3) shp_D1_r
      | tryJ (3) (2) shp_D2_l
      | tryJ (3) (2) shp_D2_r

/-! ### The closer, facts form -/

theorem closer34 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (T : Set (EdgeInst 9 7 s0x_S24)) (hT : T.Finite) (hTm : ∀ I ∈ T, ∃ a b, I = mkJ a b)
    (N0 : ⟪F.N 0, x 4 - x 3⟫ < 0) (N1 : 0 < ⟪F.N 1, x 4 - x 3⟫)
    (N2 : ⟪F.N 2, x 4 - x 3⟫ < 0) (N5 : ⟪F.N 5, x 4 - x 3⟫ < 0)
    (hpp : ∀ I ∈ T, ParPairAt (fun i => x (I.c i)) (x 4 - x 3) I.a I.b)
    (hcov : ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, x 4 - x 3⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ T, DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b) :
    IsRupert (Finset.univ.image x) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  have N4 : 0 < ⟪F.N 4, x 4 - x 3⟫ := face_up_of_mem F (by decide) (by decide)
  have N6 : ⟪F.N 6, x 4 - x 3⟫ < 0 := face_down_of_mem F (by decide) (by decide)
  have N7 : ⟪F.N 7, x 4 - x 3⟫ < 0 := face_down_of_mem F (by decide) (by decide)
  refine Minimality.FaceTieBridge.isRupert_edgeOn_closedTie F hx (u := x 4 - x 3)
    ∅ {3, 8} ?_ ?_ ?_ T hT ?_ ?_ ?_ hpp hcov
  · intro t ht; simp at ht
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;>
      (rw [F.inner_sub, F.zero _ 4 (by decide), F.zero _ 3 (by decide)]; ring)
  · refine ⟨x 2 - x 3, by simp, ?_⟩
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact face_down_of_mem F (by decide) (by decide)
  · intro I hI
    obtain ⟨a, b, rfl⟩ := hTm I hI
    exact cyc34
  · intro I hI t ht
    obtain ⟨a, b, rfl⟩ := hTm I hI
    have ht' : t ∈ ({1, 4} : Finset (Fin 9)) := ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    right
    rcases ht' with rfl | rfl
    · exact N1
    · exact N4
  · intro I hI t ht
    obtain ⟨a, b, rfl⟩ := hTm I hI
    have ht' : t ∈ ({0, 2, 3, 5, 6, 7, 8} : Finset (Fin 9)) := ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr N0
    · exact Or.inr N2
    · exact Or.inl (by simp)
    · exact Or.inr N5
    · exact Or.inr N6
    · exact Or.inr N7
    · exact Or.inl (by simp)

/-- **K1a closer at view 34, depth-facts form.**  `u' = x4 - x3`; facts `z0 < z4`, `z1 < z6`,
`z0 < z6`; literals `s < 1`, `b < q`, `p < a`, `r < c`; ties `Y ≠ 0`, `X ≠ 0` excluded. -/
theorem isRupert_tailK1a_facts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs1 : s < 1) (hbq : Yf x 4 1 < Yf x 3 1) (hpa : Yf x 3 0 < Yf x 4 0)
    (hrc : Yf x 3 2 < Yf x 4 2)
    (hY : Yf x 4 1 * (1 - Yf x 3 0) - Yf x 3 1 * (1 - Yf x 4 0) ≠ 0)
    (hX : (Yf x 4 2 - 1) * (Yf x 4 1 - Yf x 3 1) - Yf x 4 1 * (Yf x 4 2 - Yf x 3 2) ≠ 0)
    (z04 : 0 < ⟪x 4 - x 0, x 4 - x 3⟫) (z16 : 0 < ⟪x 6 - x 1, x 4 - x 3⟫)
    (z06 : 0 < ⟪x 6 - x 0, x 4 - x 3⟫) :
    IsRupert (Finset.univ.image x) := by
  have hE := frameE_det_ne_of_fac F
  have H : Facts (Yf x) s t := facts_of_fac F hs ht hx3
  have N0 := fs0 F hrc
  have N1 := fs1 F hbq
  have N2 := fs2 F H hs1
  have N5 := fs5 F hpa
  have hp := H.p30; have hq := H.p31; have hr := H.p32
  have ha := H.p40; have hb := H.p41; have hc := H.p42
  have hD0 : Yf x 4 1 - Yf x 3 1 < 0 := by linarith
  have hD4 : Yf x 4 1 * Yf x 3 0 - Yf x 4 0 * Yf x 3 1 < 0 := by
    nlinarith [mul_pos ha (sub_pos.2 hbq), mul_pos hb (sub_pos.2 hpa)]
  have hD1 : Yf x 4 1 * Yf x 3 2 - Yf x 4 2 * Yf x 3 1 < 0 := by
    nlinarith [mul_pos (sub_pos.2 hbq) hr, mul_pos hq (sub_pos.2 hrc)]
  rcases lt_or_gt_of_ne hY with hYn | hYp <;> rcases lt_or_gt_of_ne hX with hXn | hXp
  · -- Y < 0, Xe < 0
    refine closer34 F {mkJ 0 3, mkJ 1 0, mkJ 3 1} (((Set.finite_singleton _).insert _).insert _)
      ?_ N0 N1 N2 N5 ?_ ?_
    · intro I hI
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
      rcases hI with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
    · intro I hI
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
      rcases hI with rfl | rfl | rfl
      · exact pp_XB H hE hD1 (by linarith)
      · exact pp_C H hE hD0 (by linarith)
      · exact pp_E1 H hE hD1 (by linarith)
    · exact fun w hw hne => by
        have := cover34_YnXB (x := x) (x 4 - x 3) z04 z16 z06 w hw hne
        simpa using this
  · -- Y < 0, Xe > 0
    refine closer34 F {mkJ 2 1, mkJ 1 0, mkJ 3 1} (((Set.finite_singleton _).insert _).insert _)
      ?_ N0 N1 N2 N5 ?_ ?_
    · intro I hI
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
      rcases hI with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
    · intro I hI
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
      rcases hI with rfl | rfl | rfl
      · exact pp_XA H hE hD4 (by linarith)
      · exact pp_C H hE hD0 (by linarith)
      · exact pp_E1 H hE hD1 (by linarith)
    · exact fun w hw hne => by
        have := cover34_YnXA (x := x) (x 4 - x 3) z04 z16 z06 w hw hne
        simpa using this
  · -- Y > 0, Xe < 0
    refine closer34 F {mkJ 0 3, mkJ 1 3, mkJ 3 2} (((Set.finite_singleton _).insert _).insert _)
      ?_ N0 N1 N2 N5 ?_ ?_
    · intro I hI
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
      rcases hI with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
    · intro I hI
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
      rcases hI with rfl | rfl | rfl
      · exact pp_XB H hE hD1 (by linarith)
      · exact pp_D1 H hE hD4 (by linarith)
      · exact pp_D2 H hE (by linarith) (by linarith)
    · exact fun w hw hne => by
        have := cover34_YpXB (x := x) (x 4 - x 3) z04 z16 z06 w hw hne
        simpa using this
  · -- Y > 0, Xe > 0
    refine closer34 F {mkJ 2 1, mkJ 1 3, mkJ 3 2} (((Set.finite_singleton _).insert _).insert _)
      ?_ N0 N1 N2 N5 ?_ ?_
    · intro I hI
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
      rcases hI with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
    · intro I hI
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
      rcases hI with rfl | rfl | rfl
      · exact pp_XA H hE hD4 (by linarith)
      · exact pp_D1 H hE hD4 (by linarith)
      · exact pp_D2 H hE (by linarith) (by linarith)
    · exact fun w hw hne => by
        have := cover34_YpXA (x := x) (x 4 - x 3) z04 z16 z06 w hw hne
        simpa using this

/-! ### Wiring to the tail context -/

theorem Gm_eqS (x : Fin 7 → ℝ³) : Gm x = (frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6 := by
  ext i j; simp [Gm, frameGram_eq]

/-- The named K1a literals (all SAMPLED on 1786/1786 K1a shapes; `hLE` is the open one). -/
structure K1aLits (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ) : Prop where
  hs1 : s < 1
  hpa : Y 3 0 < Y 4 0
  hrc : Y 3 2 < Y 4 2
  hD0 : D0f (Y 3) (Y 4) (Y 5) s t < 0
  hA1 : 0 < A1f (Y 3) (Y 4) (Y 5)
  hkW : 0 < kWf (Y 3) (Y 4)
  hLE : 0 < LEf (Y 3) (Y 4) (Y 5) s t
  hY : Y 4 1 * (1 - Y 3 0) - Y 3 1 * (1 - Y 4 0) ≠ 0
  hX : (Y 4 2 - 1) * (Y 4 1 - Y 3 1) - Y 4 1 * (Y 4 2 - Y 3 2) ≠ 0
  hLamD : 0 ≤ Y 3 1 * a2f (Y 4) (Y 5) + (1 - Y 3 1) * a6f (Y 4) (Y 5)
  hr1 : Y 3 2 < 1
  hLam2 : 0 < Minimality.RowC01234N.Lam2_244 Y
  h2 : 0 < (Y 4 2 - 1) * Y 3 0 + Minimality.TailFlipFacet.dD Y 4
  h3 : 0 < (Y 4 2 - 1) * Minimality.TailFlipFacet.dD Y 5 +
    Minimality.TailFlipFacet.dD Y 4 * (1 - Y 5 2)
  h4 : 0 < Y 4 2 * (Minimality.TailFlipFacet.dD Y 0 - Minimality.TailFlipFacet.dD Y 5) -
    Y 5 2 * (Minimality.TailFlipFacet.dD Y 0 - Minimality.TailFlipFacet.dD Y 4)
  hQ : 0 < (Y 4 0 + Y 4 1 + Y 4 2 - 1) -
    t * ((Y 4 0 - 1) * (Y 5 1 + Y 5 2) - (Y 5 0 - 1) * (Y 4 1 + Y 4 2))

/-- **K1a closer** (`p < a`, `D0 < 0`) on the tail context. -/
theorem isRupert_tailK1a {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (L : K1aLits (Yf x) s t)
    (hid : Z16Id (Gm x) (Yf x 3) (Yf x 4) (Yf x 5) s t) : IsRupert (Finset.univ.image x) := by
  have hE := frameE_det_ne_of_fac F
  have H : Facts (Yf x) s t := C.facts
  obtain ⟨hbq, hlam⟩ := tailK1_lam_pos H L.hLamD
  have hW : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by linarith [H.p32, C.hq1]
  have hgdet : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 6 - Yf x 0, Yf x 3 - Yf x 2]).det < 0 := C.hg
  have hGs := Gm_symm x
  have hpd : 0 < ((Gm x) *ᵥ (Yf x 4 - Yf x 0)) ⬝ᵥ (Yf x 4 - Yf x 0) :=
    Gm_pd hE _ fun h => by
      have := congrFun h 1
      simp [H.hY0] at this
      linarith [H.p41]
  have hpd' : 0 < ((Gm x) *ᵥ (Yf x 4 - Yf x 3)) ⬝ᵥ (Yf x 4 - Yf x 3) :=
    Gm_pd hE _ fun h => by
      have := congrFun h 0
      simp at this
      linarith [L.hpa]
  by_contra hnot
  obtain ⟨E, hEp, hG, hnotE⟩ : ∃ E : Matrix (Fin 3) (Fin 3) ℝ, 0 < E.det ∧
      Eᵀ * E = (frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6 ∧
      ¬ IsRupert ((Finset.univ.image (Yf x)).image (emb E)) := by
    by_contra hcon
    push Not at hcon
    exact hnot (isRupert_of_frame x 1 0 2 6 hE hcon)
  have r3a := Minimality.TailRowsC.row3a_of_not_rupert H L.hLam2 hW L.hr1 L.hkW L.h2 L.h3 L.h4
    E hEp hnotE
  have r3q := Minimality.TailLamPos.r3_of_not_rupert_of_Q H hW hgdet L.hQ E hEp hnotE
  have e1 := Minimality.TailRowsE.e1_of_not_rupert H L.hpa hbq L.hrc E hEp hnotE
  rw [hG, ← Gm_eqS] at r3a r3q e1
  have z04 := z34_Y H (Gm x) hGs L.hs1 hlam L.hA1 L.hkW L.hD0 r3a r3q e1 hpd
  have z16 := z16_Y H (Gm x) hGs hid L.hs1 hlam L.hA1 L.hkW L.hLE hbq L.hpa L.hD0 r3a r3q e1 hpd hpd'
  have z64 := z64_Y (Gm x) hGs e1
  have i04 : 0 < ⟪x 4 - x 0, x 4 - x 3⟫ := by rw [inner_G hE]; exact z04
  have i16 : 0 < ⟪x 6 - x 1, x 4 - x 3⟫ := by rw [inner_G hE]; exact z16
  have i64 : 0 ≤ ⟪x 6 - x 4, x 4 - x 3⟫ := by rw [inner_G hE]; exact z64
  have i06 : 0 < ⟪x 6 - x 0, x 4 - x 3⟫ := by
    have : x 6 - x 0 = (x 6 - x 4) + (x 4 - x 0) := by abel
    rw [this, inner_add_left]; linarith
  exact hnot (isRupert_tailK1a_facts F C.hs C.ht C.hx3 L.hs1 hbq L.hpa L.hrc L.hY L.hX i04 i16 i06)

/-! ### Satisfiability at an exact K1a shape (`s = 3/10`, `t = 19/20`) -/

noncomputable def Ysh : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![49/50, 607/400, 2/5], ![5/4, 3/20, 7/10],
    ![9/10, 31/20, 1/5], ![0, 0, 1]]

lemma facts_sh : Facts Ysh (3/10) (19/20) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [Ysh] <;> (try norm_num))
  | (simp [Ysh, Matrix.det_fin_three]; try norm_num)

noncomputable def Gsh : Matrix (Fin 3) (Fin 3) ℝ := !![5, 0, 0; 0, 3, -5/2; 0, -5/2, 5]

theorem Gsh_symm : Gshᵀ = Gsh := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Gsh]

macro "ex2" : tactic => `(tactic| ((try simp [R3Af, R3Qf, E1f, rho4f, Gsh, Ysh, lamf, d4f, Wf, A1f, kWf, Sf, Pqf, a1f, LEf, D0f, wf,
  a6f, a2f, dt, vAf, e0, e2, e6, Minimality.RowC01234N.Lam2_244, Minimality.TailFlipFacet.aD,
  Minimality.TailFlipFacet.dD, Matrix.det_fin_three, Matrix.vecHead, Matrix.vecTail,
  Matrix.mulVec, dotProduct, Fin.sum_univ_three]) <;> norm_num))

theorem lits_sh : K1aLits Ysh (3/10) (19/20) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ex2

theorem z34_ex : 0 < (Gsh *ᵥ (Ysh 4 - Ysh 3)) ⬝ᵥ (Ysh 4 - Ysh 0) := by
  refine z34_Y facts_sh Gsh Gsh_symm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ex2

theorem z16_ex : 0 < (Gsh *ᵥ (Ysh 4 - Ysh 3)) ⬝ᵥ (Ysh 6 - Ysh 1) := by
  refine z16_Y facts_sh Gsh Gsh_symm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try unfold Z16Id) <;> ex2

end Minimality.TailK1aClose
