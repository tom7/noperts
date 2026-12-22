module

public import Minimality.TailBandTriple

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Minimality.TailBandC3

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality Minimality.MidQuad Minimality.MidQuad2 Minimality.T24 Minimality.T24.TailCerts Minimality.T24.ResidueRows Minimality.TailSplit Minimality.T24.Corner Minimality.TailLam2Split Minimality.TailBandTies Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.Frame Minimality.T24.SAT Minimality.TailBandTriple Minimality.T24.Z0

theorem inner3 (A y : ℝ³) : ⟪A, y⟫ = A 0 * y 0 + A 1 * y 1 + A 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- Three orthogonality constraints with a triangular witness matrix force `w = 0`. -/
theorem zero_of_orth3 {A B C y1 y2 y3 w : ℝ³} (h21 : ⟪B, y1⟫ = 0) (h31 : ⟪C, y1⟫ = 0)
    (h32 : ⟪C, y2⟫ = 0) (h1 : ⟪A, y1⟫ ≠ 0) (h2 : ⟪B, y2⟫ ≠ 0) (h3 : ⟪C, y3⟫ ≠ 0)
    (hA : ⟪A, w⟫ = 0) (hB : ⟪B, w⟫ = 0) (hC : ⟪C, w⟫ = 0) : w = 0 := by
  simp only [inner3] at *
  set D := A 0 * (B 1 * C 2 - B 2 * C 1) - A 1 * (B 0 * C 2 - B 2 * C 0) + A 2 * (B 0 * C 1 - B 1 * C 0) with hD
  set E := y1 0 * (y2 1 * y3 2 - y2 2 * y3 1) - y1 1 * (y2 0 * y3 2 - y2 2 * y3 0) + y1 2 * (y2 0 * y3 1 - y2 1 * y3 0) with hE
  have hDE : D * E = (A 0 * y1 0 + A 1 * y1 1 + A 2 * y1 2) * (B 0 * y2 0 + B 1 * y2 1 + B 2 * y2 2) *
      (C 0 * y3 0 + C 1 * y3 1 + C 2 * y3 2) := by
    linear_combination
      (-(A 0 * y2 0 + A 1 * y2 1 + A 2 * y2 2) * (C 0 * y3 0 + C 1 * y3 1 + C 2 * y3 2)
        + (A 0 * y3 0 + A 1 * y3 1 + A 2 * y3 2) * (C 0 * y2 0 + C 1 * y2 1 + C 2 * y2 2)) * h21
      + ((A 0 * y2 0 + A 1 * y2 1 + A 2 * y2 2) * (B 0 * y3 0 + B 1 * y3 1 + B 2 * y3 2)
        - (A 0 * y3 0 + A 1 * y3 1 + A 2 * y3 2) * (B 0 * y2 0 + B 1 * y2 1 + B 2 * y2 2)) * h31
      - (A 0 * y1 0 + A 1 * y1 1 + A 2 * y1 2) * (B 0 * y3 0 + B 1 * y3 1 + B 2 * y3 2) * h32
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hDE
    exact mul_ne_zero (mul_ne_zero h1 h2) h3 hDE.symm
  have c0 : D * w 0 = 0 := by
    linear_combination (B 1 * C 2 - B 2 * C 1) * hA + (C 1 * A 2 - C 2 * A 1) * hB + (A 1 * B 2 - A 2 * B 1) * hC
  have c1 : D * w 1 = 0 := by
    linear_combination (B 2 * C 0 - B 0 * C 2) * hA + (C 2 * A 0 - C 0 * A 2) * hB + (A 2 * B 0 - A 0 * B 2) * hC
  have c2 : D * w 2 = 0 := by
    linear_combination (B 0 * C 1 - B 1 * C 0) * hA + (C 0 * A 1 - C 1 * A 0) * hB + (A 0 * B 1 - A 1 * B 0) * hC
  ext i; fin_cases i
  · simpa [hD0] using c0
  · simpa [hD0] using c1
  · simpa [hD0] using c2

section facets

variable {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)

theorem fz (t : Fin 9) (i : Fin 7) (h : i ∈ s0x_S24 t := by decide) : F.f t (x i) = 0 := F.zero t i h
theorem fn (t : Fin 9) (i : Fin 7) (h : i ∉ s0x_S24 t := by decide) : F.f t (x i) < 0 := F.neg t i h

/-- The lex view of the band triple cell. -/
noncomputable def bb : ℝ³ := F.f 7 (x 4) • (x 0 - x 6) - F.f 7 (x 0) • (x 4 - x 6)

theorem exists_M {p q c1 c2 : ℝ} (hp : 0 < p) (hq : q < 0) : ∃ M : ℝ, 0 < M * p + c1 ∧ M * q + c2 < 0 := by
  refine ⟨|c1| / p + |c2| / (-q) + 1, ?_, ?_⟩
  · have h1 : |c1| / p * p = |c1| := div_mul_cancel₀ _ hp.ne'
    have h2 : 0 ≤ |c2| / (-q) := div_nonneg (abs_nonneg _) (by linarith)
    nlinarith [abs_nonneg c1, neg_abs_le c1, mul_nonneg h2 hp.le]
  · have h1 : |c2| / (-q) * (-q) = |c2| := div_mul_cancel₀ _ (by linarith)
    have h2 : 0 ≤ |c1| / p := div_nonneg (abs_nonneg _) hp.le
    nlinarith [abs_nonneg c2, le_abs_self c2, mul_nonneg h2 (show 0 ≤ -q by linarith)]

/-! ### Cramer identities -/

noncomputable def PP : ℝ := F.f 4 (x 2) * F.f 3 (x 6)
noncomputable def RR : ℝ := F.f 4 (x 3) * F.f 3 (x 2)
noncomputable def WW : ℝ := F.f 4 (x 3) * F.f 3 (x 6)
noncomputable def NN : ℝ := -F.f 2 (x 4)
noncomputable def KAP : ℝ := -(RR F * F.f 2 (x 6) + PP F * F.f 2 (x 3))

theorem PP_pos : 0 < PP F := mul_pos_of_neg_of_neg (fn F 4 2) (fn F 3 6)
theorem RR_pos : 0 < RR F := mul_pos_of_neg_of_neg (fn F 4 3) (fn F 3 2)
theorem WW_pos : 0 < WW F := mul_pos_of_neg_of_neg (fn F 4 3) (fn F 3 6)
theorem NN_pos : 0 < NN F := by unfold NN; linarith [fn F 2 4]
theorem KAP_pos : 0 < KAP F := by
  unfold KAP
  have h1 := mul_neg_of_pos_of_neg (RR_pos F) (fn F 2 6)
  have h2 := mul_neg_of_pos_of_neg (PP_pos F) (fn F 2 3)
  linarith

theorem vec3 : (NN F * (PP F + RR F)) • (x 3 - x 0) =
    (NN F * WW F) • (x 2 - x 0) + KAP F • (x 4 - x 0) - (NN F * RR F) • (x 6 - x 3) := by
  have z20 := fz F 2 0; have z22 := fz F 2 2
  have z30 := fz F 3 0; have z33 := fz F 3 3; have z34 := fz F 3 4
  have z40 := fz F 4 0; have z44 := fz F 4 4; have z46 := fz F 4 6
  have h := zero_of_orth3 (A := F.N 2) (B := F.N 3) (C := F.N 4) (y1 := x 4 - x 0) (y2 := x 6 - x 0)
    (y3 := x 2 - x 0)
    (w := (NN F * (PP F + RR F)) • (x 3 - x 0) -
      ((NN F * WW F) • (x 2 - x 0) + KAP F • (x 4 - x 0) - (NN F * RR F) • (x 6 - x 3)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact sub_eq_zero.1 h
  · rw [F.inner_sub, z34, z30]; ring
  · rw [F.inner_sub, z44, z40]; ring
  · rw [F.inner_sub, z46, z40]; ring
  · rw [F.inner_sub, z20, sub_zero]; exact (fn F 2 4).ne
  · rw [F.inner_sub, z30, sub_zero]; exact (fn F 3 6).ne
  · rw [F.inner_sub, z40, sub_zero]; exact (fn F 4 2).ne
  · simp only [inner_sub_right, inner_add_right, real_inner_smul_right, F.inner_sub, z20, z22]
    simp only [NN, PP, RR, WW, KAP]; ring
  · simp only [inner_sub_right, inner_add_right, real_inner_smul_right, F.inner_sub, z30, z33, z34]
    simp only [NN, PP, RR, WW, KAP]; ring
  · simp only [inner_sub_right, inner_add_right, real_inner_smul_right, F.inner_sub, z40, z44, z46]
    simp only [NN, PP, RR, WW, KAP]; ring

theorem vec3_inner (m : ℝ³) : NN F * (PP F + RR F) * ⟪x 3 - x 0, m⟫ =
    NN F * WW F * ⟪x 2 - x 0, m⟫ + KAP F * ⟪x 4 - x 0, m⟫ - NN F * RR F * ⟪x 6 - x 3, m⟫ := by
  have := congrArg (fun v => ⟪v, m⟫) (vec3 F)
  simpa only [inner_sub_left, inner_add_left, real_inner_smul_left] using this

theorem inner_N (t : Fin 9) (a b : Fin 7) : ⟪x a - x b, F.N t⟫ = F.f t (x a) - F.f t (x b) := by
  rw [real_inner_comm]; exact F.inner_sub t a b

/-- The tie identity: `kap * (f7 x4 - f7 x0) = - N * f7 x0 * (P + R - W)`. -/
theorem r7 : KAP F * (F.f 7 (x 4) - F.f 7 (x 0)) =
    -NN F * F.f 7 (x 0) * (PP F + RR F - WW F) := by
  have := vec3_inner F (F.N 7)
  simp only [inner_N, fz F 7 3, fz F 7 2, fz F 7 6] at this
  linear_combination (-1 : ℝ) * this

/-- `P + R - W > 0` iff strict C3. -/
theorem y_pos (hc3 : F.f 7 (x 0) < F.f 7 (x 4)) : 0 < PP F + RR F - WW F := by
  by_contra hn
  push Not at hn
  have h1 := mul_pos (KAP_pos F) (sub_pos.2 hc3)
  have h2 := mul_pos (NN_pos F) (neg_pos.2 (fn F 7 0))
  have h3 := mul_nonpos_of_nonneg_of_nonpos h2.le hn
  have := r7 F
  nlinarith

theorem d2_core {aa ae ee uu ga ge gu gg c7 s f23 f24 f26 f70 P R W : ℝ}
    (hK : f24 * (P + R) ≠ 0) (hkap : -(R * f26 + P * f23) ≠ 0) (hf24 : f24 ≠ 0) (hs : s * f24 = f23)
    (hga : (-f24) * (P + R) * ga = (-f24) * W * aa + (-(R * f26 + P * f23)) * ae)
    (hge : (-f24) * (P + R) * ge = (-f24) * W * ae + (-(R * f26 + P * f23)) * ee)
    (hgu : (-f24) * (P + R) * gu = -((-f24) * R) * uu)
    (hgg : (-f24) * (P + R) * gg = (-f24) * W * ga + (-(R * f26 + P * f23)) * ge - (-f24) * R * gu)
    (hR7 : (-(R * f26 + P * f23)) * c7 = -(-f24) * f70 * (P + R - W)) :
    (P + R) ^ 2 * (-(R * f26 + P * f23)) * ((-c7 * gg - c7 * gu - f70 * ge) - s * (-c7 * ge - f70 * ee)) =
      (-f70) * (W ^ 2 * (P + R) * (-f24) * (-aa + ga) + W * R * (P + R) * (f23 - f26) * (-ae + ge) +
        (P + R - W) * R * P * (-f24) * uu) := by
  have hK' : (-f24) * (P + R) ≠ 0 := by intro h; apply hK; linarith
  have hPR : P + R ≠ 0 := fun h => hK (by rw [h]; ring)
  have hk2 : R * f26 + P * f23 ≠ 0 := fun h => hkap (by rw [h]; ring)
  have e1 : ga = ((-f24) * W * aa + (-(R * f26 + P * f23)) * ae) / ((-f24) * (P + R)) :=
    eq_div_of_mul_eq hK' (by linarith)
  have e2 : ge = ((-f24) * W * ae + (-(R * f26 + P * f23)) * ee) / ((-f24) * (P + R)) :=
    eq_div_of_mul_eq hK' (by linarith)
  have e3 : gu = (-((-f24) * R) * uu) / ((-f24) * (P + R)) := eq_div_of_mul_eq hK' (by linarith)
  have e4 : gg = ((-f24) * W * ga + (-(R * f26 + P * f23)) * ge - (-f24) * R * gu) / ((-f24) * (P + R)) :=
    eq_div_of_mul_eq hK' (by linarith)
  have e5 : c7 = (-(-f24) * f70 * (P + R - W)) / (-(R * f26 + P * f23)) :=
    eq_div_of_mul_eq hkap (by linarith)
  have e6 : s = f23 / f24 := eq_div_of_mul_eq hf24 hs
  rw [e4, e1, e2, e3, e5, e6]
  field_simp
  ring

include F in
theorem u_ne : x 6 - x 3 ≠ 0 := Minimality.T24.ViewGen.sub_ne_zero_of_ne F (by decide)

theorem inner_swap_zero {a b : ℝ³} (h : ⟪a, b⟫ = 0) : ⟪b, a⟫ = 0 := by rw [real_inner_comm]; exact h

theorem tie_neg {p q : Fin 7} {u : ℝ³} (h : ⟪x p - x q, u⟫ = 0) : ⟪x q - x p, u⟫ = 0 := by
  have : x q - x p = -(x p - x q) := by abel
  rw [this, inner_neg_left, h, neg_zero]

include F in
/-- **L5 (h)**: `⟪u, x 6 - x 0⟫ > 0` for `u = x 6 - x 3` under the two ties. -/
theorem h_pos (T1 : ⟪x 0 - x 2, x 6 - x 3⟫ = 0) (T2 : ⟪x 0 - x 4, x 6 - x 3⟫ = 0) :
    0 < ⟪x 6 - x 3, x 6 - x 0⟫ := by
  have a0 : ⟪x 2 - x 0, x 6 - x 3⟫ = 0 := tie_neg T1
  have e0 : ⟪x 4 - x 0, x 6 - x 3⟫ = 0 := tie_neg T2
  have hv := vec3_inner F (x 6 - x 3)
  rw [a0, e0] at hv
  have hu : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := real_inner_self_pos.2 (u_ne F)
  have hx : x 6 - x 0 = (x 3 - x 0) + (x 6 - x 3) := by abel
  have hh : ⟪x 6 - x 3, x 6 - x 0⟫ = ⟪x 3 - x 0, x 6 - x 3⟫ + ⟪x 6 - x 3, x 6 - x 3⟫ := by
    rw [hx, inner_add_right, real_inner_comm (x 3 - x 0) (x 6 - x 3)]
  have hK : 0 < NN F * (PP F + RR F) := mul_pos (NN_pos F) (add_pos (PP_pos F) (RR_pos F))
  have key : NN F * (PP F + RR F) * ⟪x 6 - x 3, x 6 - x 0⟫ = NN F * PP F * ⟪x 6 - x 3, x 6 - x 3⟫ := by
    rw [hh]; linear_combination hv
  have hr : 0 < NN F * PP F * ⟪x 6 - x 3, x 6 - x 3⟫ := mul_pos (mul_pos (NN_pos F) (PP_pos F)) hu
  by_contra hn
  push Not at hn
  have := mul_nonpos_of_nonneg_of_nonpos hK.le hn
  linarith

theorem hb_expand : bb F = (-(F.f 7 (x 4) - F.f 7 (x 0))) • (x 3 - x 0) - (F.f 7 (x 4) - F.f 7 (x 0)) • (x 6 - x 3)
    - F.f 7 (x 0) • (x 4 - x 0) := by
  unfold bb; module

/-- **L6 (D2)**: `⟪x 5 - x 0, b⟫ > 0` from the ties, `BT1`, `BT3`, band, strict C3. -/
theorem d2_pos {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (T1 : ⟪x 0 - x 2, x 6 - x 3⟫ = 0) (T2 : ⟪x 0 - x 4, x 6 - x 3⟫ = 0)
    (BT1 : 0 ≤ ⟪x 0 - x 2, x 2 - x 3⟫) (BT3 : 0 ≤ ⟪x 0 - x 4, x 2 - x 3⟫)
    (hC : ⟪F.N 2, x 6 - x 3⟫ < 0) (hc3 : F.f 7 (x 0) < F.f 7 (x 4)) :
    0 < ⟪x 5 - x 0, bb F⟫ := by
  have a0 : ⟪x 2 - x 0, x 6 - x 3⟫ = 0 := tie_neg T1
  have e0 : ⟪x 4 - x 0, x 6 - x 3⟫ = 0 := tie_neg T2
  have a0' : ⟪x 6 - x 3, x 2 - x 0⟫ = 0 := inner_swap_zero a0
  have e0' : ⟪x 6 - x 3, x 4 - x 0⟫ = 0 := inner_swap_zero e0
  have c_ea : ⟪x 4 - x 0, x 2 - x 0⟫ = ⟪x 2 - x 0, x 4 - x 0⟫ := real_inner_comm _ _
  have c_ag : ⟪x 2 - x 0, x 3 - x 0⟫ = ⟪x 3 - x 0, x 2 - x 0⟫ := real_inner_comm _ _
  have c_eg : ⟪x 4 - x 0, x 3 - x 0⟫ = ⟪x 3 - x 0, x 4 - x 0⟫ := real_inner_comm _ _
  have c_ug : ⟪x 6 - x 3, x 3 - x 0⟫ = ⟪x 3 - x 0, x 6 - x 3⟫ := real_inner_comm _ _
  have hga := vec3_inner F (x 2 - x 0)
  have hge := vec3_inner F (x 4 - x 0)
  have hgu := vec3_inner F (x 6 - x 3)
  have hgg := vec3_inner F (x 3 - x 0)
  rw [c_ea, a0'] at hga
  rw [e0'] at hge
  rw [a0, e0] at hgu
  rw [c_ag, c_eg, c_ug] at hgg
  have hf2 : F.f 2 (x 3) = s * F.f 2 (x 4) := by
    have := congrArg (fun v => ⟪F.N 2, v⟫) hx3
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub, fz F 2 0, fz F 2 5] at this
    linarith
  have hu : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := real_inner_self_pos.2 (u_ne F)
  have hY := y_pos F hc3
  have hR7 := r7 F
  have hK := KAP_pos F
  have hN := NN_pos F
  have hPR : 0 < PP F + RR F := add_pos (PP_pos F) (RR_pos F)
  have hf24 : F.f 2 (x 4) < 0 := fn F 2 4
  have hKN : F.f 2 (x 4) * (PP F + RR F) ≠ 0 := (mul_neg_of_neg_of_pos hf24 hPR).ne
  have hkap : -(RR F * F.f 2 (x 6) + PP F * F.f 2 (x 3)) ≠ 0 := by
    have := hK; unfold KAP at this; exact this.ne'
  have hga' : (-F.f 2 (x 4)) * (PP F + RR F) * ⟪x 3 - x 0, x 2 - x 0⟫ =
      (-F.f 2 (x 4)) * WW F * ⟪x 2 - x 0, x 2 - x 0⟫ +
        (-(RR F * F.f 2 (x 6) + PP F * F.f 2 (x 3))) * ⟪x 2 - x 0, x 4 - x 0⟫ := by
    simp only [NN, KAP] at hga; linear_combination hga
  have hge' : (-F.f 2 (x 4)) * (PP F + RR F) * ⟪x 3 - x 0, x 4 - x 0⟫ =
      (-F.f 2 (x 4)) * WW F * ⟪x 2 - x 0, x 4 - x 0⟫ +
        (-(RR F * F.f 2 (x 6) + PP F * F.f 2 (x 3))) * ⟪x 4 - x 0, x 4 - x 0⟫ := by
    simp only [NN, KAP] at hge; linear_combination hge
  have hgu' : (-F.f 2 (x 4)) * (PP F + RR F) * ⟪x 3 - x 0, x 6 - x 3⟫ =
      -((-F.f 2 (x 4)) * RR F) * ⟪x 6 - x 3, x 6 - x 3⟫ := by
    simp only [NN, KAP] at hgu; linear_combination hgu
  have hgg' : (-F.f 2 (x 4)) * (PP F + RR F) * ⟪x 3 - x 0, x 3 - x 0⟫ =
      (-F.f 2 (x 4)) * WW F * ⟪x 3 - x 0, x 2 - x 0⟫ +
        (-(RR F * F.f 2 (x 6) + PP F * F.f 2 (x 3))) * ⟪x 3 - x 0, x 4 - x 0⟫ -
        (-F.f 2 (x 4)) * RR F * ⟪x 3 - x 0, x 6 - x 3⟫ := by
    simp only [NN, KAP] at hgg; linear_combination hgg
  have hR7' : (-(RR F * F.f 2 (x 6) + PP F * F.f 2 (x 3))) * (F.f 7 (x 4) - F.f 7 (x 0)) =
      -(-F.f 2 (x 4)) * F.f 7 (x 0) * (PP F + RR F - WW F) := by
    simp only [NN, KAP] at hR7; linear_combination hR7
  have core := d2_core (aa := ⟪x 2 - x 0, x 2 - x 0⟫) (ae := ⟪x 2 - x 0, x 4 - x 0⟫)
    (ee := ⟪x 4 - x 0, x 4 - x 0⟫) (uu := ⟪x 6 - x 3, x 6 - x 3⟫)
    (ga := ⟪x 3 - x 0, x 2 - x 0⟫) (ge := ⟪x 3 - x 0, x 4 - x 0⟫) (gu := ⟪x 3 - x 0, x 6 - x 3⟫)
    (gg := ⟪x 3 - x 0, x 3 - x 0⟫) (c7 := F.f 7 (x 4) - F.f 7 (x 0)) (s := s) (f23 := F.f 2 (x 3))
    (f24 := F.f 2 (x 4)) (f26 := F.f 2 (x 6)) (f70 := F.f 7 (x 0)) (P := PP F) (R := RR F) (W := WW F)
    hKN hkap hf24.ne hf2.symm hga' hge' hgu' hgg' hR7'
  -- the depth difference
  have h5 : t • (x 5 - x 0) = (x 3 - x 0) - s • (x 4 - x 0) := by rw [hx3]; abel
  have h6 : t * ⟪x 5 - x 0, bb F⟫ = ⟪x 3 - x 0, bb F⟫ - s * ⟪x 4 - x 0, bb F⟫ := by
    rw [← real_inner_smul_left, h5, inner_sub_left, real_inner_smul_left]
  have hg3b : ⟪x 3 - x 0, bb F⟫ = -(F.f 7 (x 4) - F.f 7 (x 0)) * ⟪x 3 - x 0, x 3 - x 0⟫ -
      (F.f 7 (x 4) - F.f 7 (x 0)) * ⟪x 3 - x 0, x 6 - x 3⟫ - F.f 7 (x 0) * ⟪x 3 - x 0, x 4 - x 0⟫ := by
    rw [hb_expand F]; simp only [inner_sub_right, real_inner_smul_right]
  have heb : ⟪x 4 - x 0, bb F⟫ = -(F.f 7 (x 4) - F.f 7 (x 0)) * ⟪x 3 - x 0, x 4 - x 0⟫ -
      F.f 7 (x 0) * ⟪x 4 - x 0, x 4 - x 0⟫ := by
    rw [hb_expand F]; simp only [inner_sub_right, real_inner_smul_right, c_eg, e0]; ring
  have b1 : ⟪x 0 - x 2, x 2 - x 3⟫ = -⟪x 2 - x 0, x 2 - x 0⟫ + ⟪x 3 - x 0, x 2 - x 0⟫ := by
    have q1 : x 0 - x 2 = -(x 2 - x 0) := by abel
    have q2 : x 2 - x 3 = (x 2 - x 0) - (x 3 - x 0) := by abel
    rw [q1, q2, inner_neg_left, inner_sub_right, c_ag]; ring
  have b3 : ⟪x 0 - x 4, x 2 - x 3⟫ = -⟪x 2 - x 0, x 4 - x 0⟫ + ⟪x 3 - x 0, x 4 - x 0⟫ := by
    have q1 : x 0 - x 4 = -(x 4 - x 0) := by abel
    have q2 : x 2 - x 3 = (x 2 - x 0) - (x 3 - x 0) := by abel
    rw [q1, q2, inner_neg_left, inner_sub_right, c_ea, c_eg]; ring
  rw [b1] at BT1
  rw [b3] at BT3
  have hband : 0 < F.f 2 (x 3) - F.f 2 (x 6) := by
    rw [F.inner_sub] at hC; linarith
  have hT1 : 0 ≤ WW F ^ 2 * (PP F + RR F) * (-F.f 2 (x 4)) * (-⟪x 2 - x 0, x 2 - x 0⟫ + ⟪x 3 - x 0, x 2 - x 0⟫) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hPR.le) (by linarith)) BT1
  have hT2 : 0 ≤ WW F * RR F * (PP F + RR F) * (F.f 2 (x 3) - F.f 2 (x 6)) *
      (-⟪x 2 - x 0, x 4 - x 0⟫ + ⟪x 3 - x 0, x 4 - x 0⟫) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (WW_pos F).le (RR_pos F).le) hPR.le) hband.le) BT3
  have hT3 : 0 < (PP F + RR F - WW F) * RR F * PP F * (-F.f 2 (x 4)) * ⟪x 6 - x 3, x 6 - x 3⟫ :=
    mul_pos (mul_pos (mul_pos (mul_pos hY (RR_pos F)) (PP_pos F)) (by linarith)) hu
  have hR : 0 < (-F.f 7 (x 0)) * (WW F ^ 2 * (PP F + RR F) * (-F.f 2 (x 4)) *
      (-⟪x 2 - x 0, x 2 - x 0⟫ + ⟪x 3 - x 0, x 2 - x 0⟫) + WW F * RR F * (PP F + RR F) *
      (F.f 2 (x 3) - F.f 2 (x 6)) * (-⟪x 2 - x 0, x 4 - x 0⟫ + ⟪x 3 - x 0, x 4 - x 0⟫) +
      (PP F + RR F - WW F) * RR F * PP F * (-F.f 2 (x 4)) * ⟪x 6 - x 3, x 6 - x 3⟫) :=
    mul_pos (by linarith [fn F 7 0]) (by linarith)
  have hC0 : 0 < (PP F + RR F) ^ 2 * (-(RR F * F.f 2 (x 6) + PP F * F.f 2 (x 3))) := by
    have : KAP F = -(RR F * F.f 2 (x 6) + PP F * F.f 2 (x 3)) := rfl
    rw [← this]; exact mul_pos (pow_pos hPR 2) hK
  rw [hg3b, heb] at h6
  have hX : 0 < t * ⟪x 5 - x 0, bb F⟫ := by
    have hXpos : 0 < (-(F.f 7 (x 4) - F.f 7 (x 0)) * ⟪x 3 - x 0, x 3 - x 0⟫ -
      (F.f 7 (x 4) - F.f 7 (x 0)) * ⟪x 3 - x 0, x 6 - x 3⟫ - F.f 7 (x 0) * ⟪x 3 - x 0, x 4 - x 0⟫) -
        s * (-(F.f 7 (x 4) - F.f 7 (x 0)) * ⟪x 3 - x 0, x 4 - x 0⟫ - F.f 7 (x 0) * ⟪x 4 - x 0, x 4 - x 0⟫) := by
      by_contra hn
      push Not at hn
      have hm := mul_nonpos_of_nonneg_of_nonpos hC0.le (show _ ≤ 0 from hn)
      have e : (PP F + RR F) ^ 2 * (-(RR F * F.f 2 (x 6) + PP F * F.f 2 (x 3))) *
          ((-(F.f 7 (x 4) - F.f 7 (x 0)) * ⟪x 3 - x 0, x 3 - x 0⟫ -
            (F.f 7 (x 4) - F.f 7 (x 0)) * ⟪x 3 - x 0, x 6 - x 3⟫ - F.f 7 (x 0) * ⟪x 3 - x 0, x 4 - x 0⟫) -
            s * (-(F.f 7 (x 4) - F.f 7 (x 0)) * ⟪x 3 - x 0, x 4 - x 0⟫ - F.f 7 (x 0) * ⟪x 4 - x 0, x 4 - x 0⟫)) =
          _ := core
      linarith
    linarith
  exact pos_of_mul_pos_right hX ht.le

/-- The silhouette cycle of the band triple cell. -/
def cyc4 : ZMod 4 → Fin 7 := ![0, 5, 3, 6]

end facets

end Minimality.TailBandC3
