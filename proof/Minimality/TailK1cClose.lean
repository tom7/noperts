module

public import Minimality.TailK2Wire
public import Minimality.TailRowsE
public import Minimality.RowC01234N
public import Minimality.TailK2Facts
public import Minimality.TailK1Facts

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Minimality.TailK1cClose

open scoped RealInnerProductSpace Topology Matrix
open Finset Matrix Minimality Minimality.TailK1Facts Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows
  Minimality.TailK2Facts Minimality.TailK2Close Minimality.TailK2Close2 Minimality.TailSplit
  Minimality.TailWire Minimality.T24.TailCerts Minimality.TailFlipFacet Minimality.TailRowsC
  Minimality.MidAssembly Minimality.TailK2Wire
  Minimality.SeamRoute2 Minimality.MidG0SeamS Minimality.EdgeTieBridge Minimality.EdgeViewLink
  Minimality.SeamGeView32 Minimality.EdgeTieBridge.SeamInst Minimality.RowC01234N

/-! ### Part 1: frame identities at the view `v = x3 - x6` (P3 P4 P5 level) -/

theorem Nka_36 {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t) :
    dt (vAf P3) (P3 - e6) (P4 - e0) = (1 - P3 2) * lamf P3 P4 := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  fe; simp only [hp, hq, hr]; ring

theorem Nc0_36 {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t) :
    dt (vAf P3) (wf P3 P4 P5 s t) (P3 - e6) = (1 - P3 2) * d4f P3 P4 ^ 2 := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  fe; simp only [hp, hq, hr]; ring

theorem Nal_36 {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t) :
    dt (P3 - e6) (wf P3 P4 P5 s t) (P4 - e0) =
      t * a6f P4 P5 * ((1 - s) * lamf P3 P4 - d4f P3 P4) := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  fe; simp only [hp, hq, hr]; ring

theorem kW_eq (P3 P4 : Fin 3 → ℝ) : kWf P3 P4 = -(gf P3 P4) - P3 2 * b2f P4 := by
  fe; ring

theorem D0_a' {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t) :
    D0f P3 P4 P5 s t = kWf P3 P4 * ((1 - s) * lamf P3 P4 - d4f P3 P4) -
      lamf P3 P4 * (1 - P3 2) * d4f P3 P4 := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  fe; simp only [hp, hq, hr]; ring

/-- `LamD` (TailFlipFacet) in `P` form. -/
def LamDf (P3 P4 P5 : Fin 3 → ℝ) : ℝ := P3 1 * a2f P4 P5 + (1 - P3 1) * a6f P4 P5

theorem d0q {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t) :
    d0f P3 * (P3 1 - P4 1) = P3 1 * d4f P3 P4 + t * LamDf P3 P4 P5 := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  simp only [LamDf]
  fe; simp only [hp, hq, hr]; ring

theorem lamq {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t) :
    (P3 1 - P4 1) * lamf P3 P4 = P4 1 * d4f P3 P4 + t * LamDf P3 P4 P5 := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  simp only [LamDf]
  fe; simp only [hp, hq, hr]; ring

/-- `lam > 0` (and `b < q`) from `LamD >= 0`. -/
theorem lam_pos {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t)
    (hd0 : 0 < d0f P3) (hd4 : 0 < d4f P3 P4) (hb : 0 < P4 1) (hq : 0 < P3 1) (ht : 0 < t)
    (hL : 0 ≤ LamDf P3 P4 P5) : P4 1 < P3 1 ∧ 0 < lamf P3 P4 := by
  have h1 : 0 < d0f P3 * (P3 1 - P4 1) := by
    rw [d0q hx]; nlinarith [mul_pos hq hd4, mul_nonneg ht.le hL]
  have h2 : 0 < P3 1 - P4 1 := pos_of_mul_pos_right h1 hd0.le
  have h3 : 0 < (P3 1 - P4 1) * lamf P3 P4 := by
    rw [lamq hx]; nlinarith [mul_pos hb hd4, mul_nonneg ht.le hL]
  exact ⟨by linarith, pos_of_mul_pos_right h3 h2.le⟩

theorem tailK1c_z04 (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ}
    (hx : Hx3 P3 P4 P5 s t) (ht : 0 < t) (ha6 : 0 < a6f P4 P5) (hd4 : 0 < d4f P3 P4)
    (hlam : 0 < lamf P3 P4) (hr1 : P3 2 < 1) (hkW : 0 < kWf P3 P4) (hD0 : 0 < D0f P3 P4 P5 s t)
    (hR3A : 0 ≤ R3Af G P3 P4) (hR3Q : 0 ≤ R3Qf G P3 P4 P5) (hE1 : 0 ≤ E1f G P3 P4)
    (hpd : 0 < (G *ᵥ (P4 - e0)) ⬝ᵥ (P4 - e0)) :
    0 < (G *ᵥ (P4 - e0)) ⬝ᵥ (P3 - e6) := by
  have hD0e := D0_a' hx
  have ha' : 0 < (1 - s) * lamf P3 P4 - d4f P3 P4 := by
    by_contra hneg
    push Not at hneg
    rw [hD0e] at hD0
    nlinarith [mul_nonneg hkW.le (neg_nonneg.2 hneg),
      mul_pos (mul_pos hlam (sub_pos.2 hr1)) hd4]
  have hb := tailK1_basis G hGs hx (P3 - e6)
  rw [Nal_36 hx, Nka_36 hx, Nc0_36 hx] at hb
  by_contra hneg
  push Not at hneg
  have h1 : 0 ≤ t * a6f P4 P5 * ((1 - s) * lamf P3 P4 - d4f P3 P4) * R3Af G P3 P4 :=
    mul_nonneg (mul_pos (mul_pos ht ha6) ha').le hR3A
  have h2 : 0 ≤ (1 - P3 2) * lamf P3 P4 * (t * R3Qf G P3 P4 P5 + lamf P3 P4 * E1f G P3 P4) :=
    mul_nonneg (mul_pos (sub_pos.2 hr1) hlam).le
      (add_nonneg (mul_nonneg ht.le hR3Q) (mul_nonneg hlam.le hE1))
  have h3 : 0 < (1 - P3 2) * d4f P3 P4 ^ 2 * ((G *ᵥ (P4 - e0)) ⬝ᵥ (P4 - e0)) :=
    mul_pos (mul_pos (sub_pos.2 hr1) (pow_pos hd4 2)) hpd
  nlinarith [mul_nonneg hD0.le (neg_nonneg.2 hneg)]

theorem dot_symm (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) (u v : Fin 3 → ℝ) :
    (G *ᵥ u) ⬝ᵥ v = (G *ᵥ v) ⬝ᵥ u := by
  rw [mulDot G hGs, mulDot G hGs, bil_comm]

theorem z43_pos (G : Matrix (Fin 3) (Fin 3) ℝ) (P3 P4 : Fin 3 → ℝ) (hE1 : 0 ≤ E1f G P3 P4)
    (hne : 0 < (G *ᵥ (P3 - P4)) ⬝ᵥ (P3 - P4)) : 0 < (G *ᵥ (P3 - e6)) ⬝ᵥ (P3 - P4) := by
  have e : (G *ᵥ (P3 - e6)) ⬝ᵥ (P3 - P4) =
      (G *ᵥ (P3 - P4)) ⬝ᵥ (P3 - P4) + (G *ᵥ (P4 - e6)) ⬝ᵥ (P3 - P4) := by
    rw [show P3 - e6 = (P3 - P4) + (P4 - e6) by abel, Matrix.mulVec_add, add_dotProduct]
  rw [e]; unfold E1f at hE1; linarith

theorem z64_pos (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) (P3 P4 : Fin 3 → ℝ)
    (hE1 : 0 ≤ E1f G P3 P4) (hne : 0 < (G *ᵥ (P4 - e6)) ⬝ᵥ (P4 - e6)) :
    0 < (G *ᵥ (P3 - e6)) ⬝ᵥ (P4 - e6) := by
  have e : (G *ᵥ (P3 - e6)) ⬝ᵥ (P4 - e6) =
      (G *ᵥ (P4 - e6)) ⬝ᵥ (P4 - e6) + (G *ᵥ (P3 - P4)) ⬝ᵥ (P4 - e6) := by
    rw [show P3 - e6 = (P3 - P4) + (P4 - e6) by abel, Matrix.mulVec_add, add_dotProduct]
    ring
  rw [e, dot_symm G hGs (P3 - P4) (P4 - e6)]; unfold E1f at hE1; linarith

/-- frame coefficients of the F3 identity (`l2 + l3 = a + c - 1`). -/
def l1f (P3 P4 : Fin 3 → ℝ) : ℝ := P4 0 - P3 0 - (P4 0 * P3 2 - P4 2 * P3 0)
def l3f (P3 P4 : Fin 3 → ℝ) : ℝ := P3 2 * (P4 0 - 1) + P4 2 * (1 - P3 0)
def l23f (P4 : Fin 3 → ℝ) : ℝ := P4 0 + P4 2 - 1

theorem f3_id {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t) (w : Fin 3 → ℝ) :
    t * a6f P4 P5 * w 1 = l1f P3 P4 * (w ⬝ᵥ (P4 - e0)) + l23f P4 * (w ⬝ᵥ (P3 - P4)) +
      l3f P3 P4 * (w ⬝ᵥ (P4 - e6)) := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  simp only [l1f, l23f, l3f, dotProduct, Fin.sum_univ_three]
  fe; simp only [hp, hq, hr]; ring

theorem tailK1c_z12 {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t) (ht : 0 < t)
    (ha6 : 0 < a6f P4 P5) (w : Fin 3 → ℝ) (hl1 : 0 < l1f P3 P4) (hl23 : 0 < l23f P4)
    (hl3 : 0 < l3f P3 P4) (h1 : 0 < w ⬝ᵥ (P4 - e0)) (h2 : 0 < w ⬝ᵥ (P3 - P4))
    (h3 : 0 < w ⬝ᵥ (P4 - e6)) : 0 < w 1 := by
  have h := f3_id hx w
  have : 0 < t * a6f P4 P5 * w 1 := by
    rw [h]; nlinarith [mul_pos hl1 h1, mul_pos hl23 h2, mul_pos hl3 h3]
  exact pos_of_mul_pos_right this (mul_pos ht ha6).le

/-! ### Part 2: the rim `0 1 2 3 4` at the view `x3 - x6` -/

noncomputable def cr36 (v e y : Fin 3 → ℝ) : ℝ :=
  e 0 * (y 1 * v 2 - y 2 * v 1) - e 1 * (y 0 * v 2 - y 2 * v 0) + e 2 * (y 0 * v 1 - y 1 * v 0)

theorem det3_view36 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (i j k l : Fin 7) :
    det3 (x i - x j) (x k - x l) (x 3 - x 6) =
      Delta x * cr36 (Yf x 3 - Yf x 6) (Yf x i - Yf x j) (Yf x k - Yf x l) := by
  have := Minimality.SeamRoute2.det3_frame (x := x) (Yf x) (frame_decomp209 hE) i j k l 3 6
  rw [this]
  congr 1

theorem zc5_36 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

theorem pp36_gen {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (a b : ZMod 5)
    (hd0 : 0 < cr36 (Yf x 3 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
      (Yf x (cI60 b) - Yf x (cI60 a)))
    (hdj : ∀ j : ZMod 5, j ≠ b → cr36 (Yf x 3 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
      (Yf x (cI60 j) - Yf x (cI60 b)) < 0) :
    ParPairAt (fun i => x (cI60 i)) (x 3 - x 6) a b := by
  intro j hj
  rw [det3_view36 hE, det3_view36 hE]
  have hD := Delta_ne60 hE
  have h1 := mul_neg_of_neg_of_pos (hdj j hj) hd0
  have e : Delta x * cr36 (Yf x 3 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
        (Yf x (cI60 j) - Yf x (cI60 b)) *
      (Delta x * cr36 (Yf x 3 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
        (Yf x (cI60 b) - Yf x (cI60 a))) =
      Delta x ^ 2 * (cr36 (Yf x 3 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
        (Yf x (cI60 j) - Yf x (cI60 b)) *
        cr36 (Yf x 3 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
        (Yf x (cI60 b) - Yf x (cI60 a))) := by ring
  show _ * _ < 0
  rw [e]
  exact mul_neg_of_pos_of_neg (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hD))) h1

/-- the eight signs of the screen pentagon `0 1 2 3 4` (edges `e_i = Y(i+1) - Y i`, `d_ij = det(e_i,e_j,v)`). -/
structure Pent (x : Fin 7 → ℝ³) : Prop where
  q01 : 0 < cr36 (Yf x 3 - Yf x 6) (Yf x 1 - Yf x 0) (Yf x 2 - Yf x 1)
  q12 : 0 < cr36 (Yf x 3 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 3 - Yf x 2)
  q23 : 0 < cr36 (Yf x 3 - Yf x 6) (Yf x 3 - Yf x 2) (Yf x 4 - Yf x 3)
  q34 : 0 < cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 4)
  q40 : 0 < cr36 (Yf x 3 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 1 - Yf x 0)
  q02 : 0 < cr36 (Yf x 3 - Yf x 6) (Yf x 1 - Yf x 0) (Yf x 3 - Yf x 2)
  q13 : 0 < cr36 (Yf x 3 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 4 - Yf x 3)
  q24 : 0 < cr36 (Yf x 3 - Yf x 6) (Yf x 3 - Yf x 2) (Yf x 0 - Yf x 4)

/-- `Y1 = det(e0, e3, v) = b (1-r) - q (1-c)` and `Y2 = det(e1, e4, v) = (1-a)(1-r) - c p`. -/
noncomputable def Y1c (x : Fin 7 → ℝ³) : ℝ :=
  cr36 (Yf x 3 - Yf x 6) (Yf x 1 - Yf x 0) (Yf x 4 - Yf x 3)
noncomputable def Y2c (x : Fin 7 → ℝ³) : ℝ :=
  cr36 (Yf x 3 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 0 - Yf x 4)

theorem Y2c_eq {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t) :
    Y2c x = (1 - Yf x 4 0) * (1 - Yf x 3 2) - Yf x 4 2 * Yf x 3 0 := by
  simp [Y2c, cr36, H.hY0, H.hY1, H.hY2, H.hY6]; ring

theorem pent_of {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t) (hr1 : Yf x 3 2 < 1)
    (hq1 : 1 < Yf x 3 1)
    (hD : 0 < Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2))
    (hlam : 0 < lamf (Yf x 3) (Yf x 4)) : Pent x := by
  have d4 := facts_d4x H
  have e0' := H.e0
  simp only [d4f, Wf] at d4
  simp only [lamf, d4f, Wf] at hlam
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6] at e0'
  simp at e0'
  have p30 := H.p30; have p31 := H.p31; have p32 := H.p32; have p41 := H.p41; have p42 := H.p42
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [cr36, H.hY0, H.hY1, H.hY2, H.hY6] <;>
    nlinarith [mul_pos p41 (sub_pos.2 hr1), mul_pos p42 p31]

/-! ### Part 3: instances, closer -/

def mkJ (a b : ZMod 5) : EdgeInst 9 7 s0x_S24 where
  k := 5
  hk := by norm_num
  c := cI60
  hc := by decide
  U := {0, 2, 3, 6}
  Dn := {1, 4, 5, 7, 8}
  a := a
  b := b

theorem cyc36 : S0xCycUD s0x_S24 cI60 ({0, 2, 3, 6} : Finset (Fin 9)) ({1, 4, 5, 7, 8} : Finset (Fin 9)) := by
  decide +kernel

theorem hcov_of_core {x : Fin 7 → ℝ³} (u : ℝ³) (T : Set (EdgeInst 9 7 s0x_S24))
    (core : ∀ z : Fin 7 → ℝ, z 0 < z 4 → z 1 < z 2 → z 4 < z 3 → (∀ i j : Fin 7, i ≠ j → z i ≠ z j) →
      ∃ I ∈ T, DepthSepZ (fun i => z (I.c i)) I.a I.b)
    (f04 : 0 < ⟪x 4 - x 0, u⟫) (f12 : 0 < ⟪x 2 - x 1, u⟫) (f43 : 0 < ⟪x 3 - x 4, u⟫) :
    ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ T, DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b := by
  intro w hw hne
  have g : ∀ a b, 0 < ⟪x b - x a, u⟫ → ⟪x a, w⟫ < ⟪x b, w⟫ := fun a b h => by
    have := hw a b h; rw [inner_sub_left] at this; linarith
  exact core (fun v => ⟪x v, w⟫) (g _ _ f04) (g _ _ f12) (g _ _ f43)
    (fun i j hij h => hne i j hij (by
      have h' : ⟪x i, w⟫ = ⟪x j, w⟫ := h
      rw [inner_sub_left, h']; simp))

theorem close36 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hx : Function.Injective x)
    (hc0 : 0 < ⟪F.N 0, x 3 - x 6⟫) (hc2 : 0 < ⟪F.N 2, x 3 - x 6⟫)
    (T : Set (EdgeInst 9 7 s0x_S24)) (hT : T.Finite)
    (hTm : ∀ I ∈ T, ∃ a b, I = mkJ a b)
    (hpp : ∀ I ∈ T, ParPairAt (fun i => x (I.c i)) (x 3 - x 6) I.a I.b)
    (hcov : ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, x 3 - x 6⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ T, DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b) :
    IsRupert (Finset.univ.image x) := by
  refine Minimality.FaceTieBridge.isRupert_edgeOn_closedTie F hx (u := x 3 - x 6)
    ∅ {7, 8} ?_ ?_ ?_ T hT ?_ ?_ ?_ hpp hcov
  · intro t ht; simp at ht
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;>
      (rw [F.inner_sub, F.zero _ 3 (by decide), F.zero _ 6 (by decide)]; ring)
  · refine ⟨x 0 - x 3, by simp, ?_⟩
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact face_down_of_mem F (by decide) (by decide)
  · intro I hI
    obtain ⟨a, b, rfl⟩ := hTm I hI
    exact cyc36
  · intro I hI t ht
    obtain ⟨a, b, rfl⟩ := hTm I hI
    have hU : ∀ t ∈ ({0, 2, 3, 6} : Finset (Fin 9)),
        t ∈ (∅ : Finset (Fin 9)) ∨ 0 < ⟪F.N t, x 3 - x 6⟫ := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact Or.inr hc0
      · exact Or.inr hc2
      · exact Or.inr (face_up_of_mem F (by decide) (by decide))
      · exact Or.inr (face_up_of_mem F (by decide) (by decide))
    exact hU t ht
  · intro I hI t ht
    obtain ⟨a, b, rfl⟩ := hTm I hI
    have hD' : ∀ t ∈ ({1, 4, 5, 7, 8} : Finset (Fin 9)),
        t ∈ ({7, 8} : Finset (Fin 9)) ∨ ⟪F.N t, x 3 - x 6⟫ < 0 := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (face_down_of_mem F (by decide) (by decide))
      · exact Or.inr (face_down_of_mem F (by decide) (by decide))
      · exact Or.inr (face_down_of_mem F (by decide) (by decide))
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
    exact hD' t ht

theorem shapeI1 : InstShape (mkJ 2 0) 0 ({1, 2} : Finset (Fin 7)) ({3, 4} : Finset (Fin 7)) := by
  have hv : ((mkJ 2 0).a - (mkJ 2 0).b).val = 2 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem lf201 (z : Fin 7 → ℝ) (h0 : z 1 < z 0) (h1 : z 2 < z 0) (h2 : z 0 < z 3) (h3 : z 0 < z 4) : DepthSepZ (fun i => z (cI60 i)) (2 : ZMod 5) 0 :=
  depthSepZ_of_shape (mkJ 2 0) shapeI1 z
    (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> linarith)
    (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> linarith)

theorem shapeI2 : InstShape (mkJ 0 4) 4 ({0} : Finset (Fin 7)) ({1, 2, 3} : Finset (Fin 7)) := by
  have hv : ((mkJ 0 4).a - (mkJ 0 4).b).val = 1 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s; decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem lf041 (z : Fin 7 → ℝ) (h0 : z 4 < z 1) (h1 : z 4 < z 2) (h2 : z 4 < z 3) (h3 : z 0 < z 4) : DepthSepZ (fun i => z (cI60 i)) (0 : ZMod 5) 4 :=
  depthSepZ_of_shape (mkJ 0 4) shapeI2 z
    (fun i hi => by simp at hi; rcases hi with rfl; linarith)
    (fun i hi => by simp at hi; rcases hi with rfl | rfl | rfl <;> linarith)

theorem shapeI3 : InstShape (mkJ 4 2) 2 ({0, 1} : Finset (Fin 7)) ({3, 4} : Finset (Fin 7)) := by
  have hv : ((mkJ 4 2).a - (mkJ 4 2).b).val = 2 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem lf420 (z : Fin 7 → ℝ) (h0 : z 0 < z 2) (h1 : z 1 < z 2) (h2 : z 2 < z 3) (h3 : z 2 < z 4) : DepthSepZ (fun i => z (cI60 i)) (4 : ZMod 5) 2 :=
  depthSepZ_of_shape (mkJ 4 2) shapeI3 z
    (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> linarith)
    (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> linarith)

theorem shapeI4 : InstShape (mkJ 1 4) 4 ({0, 1} : Finset (Fin 7)) ({2, 3} : Finset (Fin 7)) := by
  have hv : ((mkJ 1 4).a - (mkJ 1 4).b).val = 2 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem lf141 (z : Fin 7 → ℝ) (h0 : z 4 < z 2) (h1 : z 4 < z 3) (h2 : z 0 < z 4) (h3 : z 1 < z 4) : DepthSepZ (fun i => z (cI60 i)) (1 : ZMod 5) 4 :=
  depthSepZ_of_shape (mkJ 1 4) shapeI4 z
    (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> linarith)
    (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> linarith)

theorem shapeI5 : InstShape (mkJ 4 1) 1 ({0} : Finset (Fin 7)) ({2, 3, 4} : Finset (Fin 7)) := by
  have hv : ((mkJ 4 1).a - (mkJ 4 1).b).val = 3 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s; first | omega | decide

theorem lf410 (z : Fin 7 → ℝ) (h0 : z 0 < z 1) (h1 : z 1 < z 2) (h2 : z 1 < z 3) (h3 : z 1 < z 4) : DepthSepZ (fun i => z (cI60 i)) (4 : ZMod 5) 1 :=
  depthSepZ_of_shape (mkJ 4 1) shapeI5 z
    (fun i hi => by simp at hi; rcases hi with rfl; linarith)
    (fun i hi => by simp at hi; rcases hi with rfl | rfl | rfl <;> linarith)

theorem shapeI6 : InstShape (mkJ 1 0) 0 ({1} : Finset (Fin 7)) ({2, 3, 4} : Finset (Fin 7)) := by
  have hv : ((mkJ 1 0).a - (mkJ 1 0).b).val = 1 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s; decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem lf101 (z : Fin 7 → ℝ) (h0 : z 1 < z 0) (h1 : z 0 < z 2) (h2 : z 0 < z 3) (h3 : z 0 < z 4) : DepthSepZ (fun i => z (cI60 i)) (1 : ZMod 5) 0 :=
  depthSepZ_of_shape (mkJ 1 0) shapeI6 z
    (fun i hi => by simp at hi; rcases hi with rfl; linarith)
    (fun i hi => by simp at hi; rcases hi with rfl | rfl | rfl <;> linarith)

theorem shapeI7 : InstShape (mkJ 3 1) 1 ({0, 4} : Finset (Fin 7)) ({2, 3} : Finset (Fin 7)) := by
  have hv : ((mkJ 3 1).a - (mkJ 3 1).b).val = 2 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem lf310 (z : Fin 7 → ℝ) (h0 : z 0 < z 1) (h1 : z 4 < z 1) (h2 : z 1 < z 2) (h3 : z 1 < z 3) : DepthSepZ (fun i => z (cI60 i)) (3 : ZMod 5) 1 :=
  depthSepZ_of_shape (mkJ 3 1) shapeI7 z
    (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> linarith)
    (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> linarith)

theorem shapeI8 : InstShape (mkJ 0 3) 3 ({0, 4} : Finset (Fin 7)) ({1, 2} : Finset (Fin 7)) := by
  have hv : ((mkJ 0 3).a - (mkJ 0 3).b).val = 2 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem lf031 (z : Fin 7 → ℝ) (h0 : z 3 < z 1) (h1 : z 3 < z 2) (h2 : z 0 < z 3) (h3 : z 4 < z 3) : DepthSepZ (fun i => z (cI60 i)) (0 : ZMod 5) 3 :=
  depthSepZ_of_shape (mkJ 0 3) shapeI8 z
    (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> linarith)
    (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> linarith)

theorem core_pm (z : Fin 7 → ℝ) (h04 : z 0 < z 4) (h12 : z 1 < z 2) (h43 : z 4 < z 3)
    (hne : ∀ i j : Fin 7, i ≠ j → z i ≠ z j) :
    ∃ I ∈ ({mkJ 2 0, mkJ 0 4, mkJ 4 2, mkJ 1 4} : Set (EdgeInst 9 7 s0x_S24)), DepthSepZ (fun i => z (I.c i)) I.a I.b := by
  rcases lt_or_gt_of_ne (hne 0 2 (by decide)) with h02 | h02
  · rcases lt_or_gt_of_ne (hne 1 4 (by decide)) with h14 | h14
    · rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with h24 | h24
      · exact ⟨mkJ 4 2, by simp, lf420 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
      · exact ⟨mkJ 1 4, by simp, lf141 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
    · exact ⟨mkJ 0 4, by simp, lf041 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
  · exact ⟨mkJ 2 0, by simp, lf201 z (by linarith) (by linarith) (by linarith) (by linarith)⟩

theorem core_pp (z : Fin 7 → ℝ) (h04 : z 0 < z 4) (h12 : z 1 < z 2) (h43 : z 4 < z 3)
    (hne : ∀ i j : Fin 7, i ≠ j → z i ≠ z j) :
    ∃ I ∈ ({mkJ 2 0, mkJ 1 0, mkJ 4 1, mkJ 0 4} : Set (EdgeInst 9 7 s0x_S24)), DepthSepZ (fun i => z (I.c i)) I.a I.b := by
  rcases lt_or_gt_of_ne (hne 0 1 (by decide)) with h01 | h01
  · rcases lt_or_gt_of_ne (hne 1 4 (by decide)) with h14 | h14
    · exact ⟨mkJ 4 1, by simp, lf410 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
    · exact ⟨mkJ 0 4, by simp, lf041 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
  · rcases lt_or_gt_of_ne (hne 0 2 (by decide)) with h02 | h02
    · exact ⟨mkJ 1 0, by simp, lf101 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
    · exact ⟨mkJ 2 0, by simp, lf201 z (by linarith) (by linarith) (by linarith) (by linarith)⟩

theorem core_mp (z : Fin 7 → ℝ) (h04 : z 0 < z 4) (h12 : z 1 < z 2) (h43 : z 4 < z 3)
    (hne : ∀ i j : Fin 7, i ≠ j → z i ≠ z j) :
    ∃ I ∈ ({mkJ 2 0, mkJ 1 0, mkJ 3 1, mkJ 4 1, mkJ 0 3} : Set (EdgeInst 9 7 s0x_S24)), DepthSepZ (fun i => z (I.c i)) I.a I.b := by
  rcases lt_or_gt_of_ne (hne 0 1 (by decide)) with h01 | h01
  · rcases lt_or_gt_of_ne (hne 1 3 (by decide)) with h13 | h13
    · rcases lt_or_gt_of_ne (hne 1 4 (by decide)) with h14 | h14
      · exact ⟨mkJ 4 1, by simp, lf410 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
      · exact ⟨mkJ 3 1, by simp, lf310 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
    · exact ⟨mkJ 0 3, by simp, lf031 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
  · rcases lt_or_gt_of_ne (hne 0 2 (by decide)) with h02 | h02
    · exact ⟨mkJ 1 0, by simp, lf101 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
    · exact ⟨mkJ 2 0, by simp, lf201 z (by linarith) (by linarith) (by linarith) (by linarith)⟩

theorem core_mm (z : Fin 7 → ℝ) (h04 : z 0 < z 4) (h12 : z 1 < z 2) (h43 : z 4 < z 3)
    (hne : ∀ i j : Fin 7, i ≠ j → z i ≠ z j) :
    ∃ I ∈ ({mkJ 2 0, mkJ 3 1, mkJ 0 3, mkJ 4 2, mkJ 1 4} : Set (EdgeInst 9 7 s0x_S24)), DepthSepZ (fun i => z (I.c i)) I.a I.b := by
  rcases lt_or_gt_of_ne (hne 0 2 (by decide)) with h02 | h02
  · rcases lt_or_gt_of_ne (hne 1 3 (by decide)) with h13 | h13
    · rcases lt_or_gt_of_ne (hne 1 4 (by decide)) with h14 | h14
      · rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with h24 | h24
        · exact ⟨mkJ 4 2, by simp, lf420 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
        · exact ⟨mkJ 1 4, by simp, lf141 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
      · exact ⟨mkJ 3 1, by simp, lf310 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
    · exact ⟨mkJ 0 3, by simp, lf031 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
  · exact ⟨mkJ 2 0, by simp, lf201 z (by linarith) (by linarith) (by linarith) (by linarith)⟩

/-! ### Part 4: x-level assembly -/

theorem inner_u {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (a b : Fin 7) :
    ⟪x a - x b, x 3 - x 6⟫ = ((Gm x) *ᵥ (Yf x 3 - Yf x 6)) ⬝ᵥ (Yf x a - Yf x b) := by
  rw [inner_frameGram x 1 0 2 6 hE a b 3 6]
  simp only [pairG, outerM, Gm, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Pi.sub_apply]
  ring

/-! ### Satisfiability: exact K1c shape `Q9_1123` (w442/K1c.txt, `LamD >= 0`) -/

noncomputable def YS461 : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
    ![4178807/8000000, 17457676749/12500000000, 5102879373/12500000000],
    ![137619/200000, 169537/500000, 580249/500000],
    ![827017/1000000, 27183/50000, 17751/200000], ![0, 0, 1]]

macro "exs" : tactic => `(tactic| ((try simp [YS461, D0f, wf, lamf, d4f, Wf, vAf, dt, e0, e2, e6, LamD, aD,
  Lam2_244, dD, l3f, Matrix.det_fin_three, Matrix.vecHead, Matrix.vecTail]) <;> norm_num))

end Minimality.TailK1cClose
