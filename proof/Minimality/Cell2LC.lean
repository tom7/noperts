module

public import Minimality.Type24Kenobi
public import Minimality.M4Type24
public import Minimality.Type24HiddenCone

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Kenobi Minimality.T24.HC

namespace Minimality.Cell2LC

variable {x : Fin 7 → ℝ³}

/-- `u' = g22 + h02 = <x6 - x1, x6 - x0>`. -/
noncomputable def Uu (x : Fin 7 → ℝ³) : ℝ := ⟪x 6 - x 1, x 6 - x 0⟫
/-- `v' = g00 + h02 = <x0 - x1, x0 - x6>`. -/
noncomputable def Vv (x : Fin 7 → ℝ³) : ℝ := ⟪x 0 - x 1, x 0 - x 6⟫
/-- The view `V_016 = (u', 0, v')` in the frame at vertex 1. -/
noncomputable def WvC (x : Fin 7 → ℝ³) : ℝ³ := capView x (Uu x) 0 (Vv x)

/-- Projected first coordinate `S' = v' X0 - u' X6`. -/
noncomputable def SxC (x : Fin 7 → ℝ³) (t : Fin 7) : ℝ := Vv x * oblX0 x t - Uu x * oblX6 x t
/-- 2D cross product of the edge `a -> b` with `a -> c` in the projection along `WvC`. -/
noncomputable def crC (x : Fin 7 → ℝ³) (a b c : Fin 7) : ℝ :=
  (SxC x b - SxC x a) * (oblX2 x c - oblX2 x a) - (oblX2 x b - oblX2 x a) * (SxC x c - SxC x a)

theorem uv_sum (x : Fin 7 → ℝ³) : Uu x + Vv x = ⟪x 0 - x 6, x 0 - x 6⟫ := by
  unfold Uu Vv
  simp only [inner_sub_left, inner_sub_right]
  rw [real_inner_comm (x 6) (x 0)]
  ring

theorem footVec_eq_smul (x : Fin 7 → ℝ³) (hu : 0 < Uu x) (hv : 0 < Vv x) :
    footVec (x 0) (x 6) (x 1) = (Uu x + Vv x)⁻¹ • WvC x := by
  have hs : Uu x + Vv x ≠ 0 := by linarith
  have h1 : footLam (x 0) (x 6) (x 1) = Vv x / (Uu x + Vv x) := by
    unfold footLam; rw [uv_sum]; rfl
  unfold footVec
  rw [h1, WvC, capView]
  have h2 : 1 - Vv x / (Uu x + Vv x) = Uu x / (Uu x + Vv x) := by field_simp; ring
  rw [h2]
  simp only [div_eq_inv_mul]
  module

theorem hrep (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have hv := T.rep v
  rw [sub_eq_iff_eq_add, hv]; abel

theorem det3_W (F : S0xFac 9 s0x_S24 x) (a b c : Fin 7) :
    det3 (x b - x a) (x c - x a) (WvC x) = det24 x * crC x a b c := by
  have hb : x b - x a = (oblX0 x b - oblX0 x a) • (x 0 - x 1) + (oblX2 x b - oblX2 x a) • (x 2 - x 1)
      + (oblX6 x b - oblX6 x a) • (x 6 - x 1) := by
    calc x b - x a = (x b - x 1) - (x a - x 1) := by abel
      _ = _ := by rw [hrep x F b, hrep x F a]; module
  have hc : x c - x a = (oblX0 x c - oblX0 x a) • (x 0 - x 1) + (oblX2 x c - oblX2 x a) • (x 2 - x 1)
      + (oblX6 x c - oblX6 x a) • (x 6 - x 1) := by
    calc x c - x a = (x c - x 1) - (x a - x 1) := by abel
      _ = _ := by rw [hrep x F c, hrep x F a]; module
  rw [hb, hc, WvC, capView, det3_comb]
  unfold crC SxC det24
  ring

/-- Vertex coordinates of the frame vertices. -/
theorem obl_valsC (F : S0xFac 9 s0x_S24 x) :
    oblX0 x 0 = 1 ∧ oblX2 x 0 = 0 ∧ oblX6 x 0 = 0 ∧
    oblX0 x 1 = 0 ∧ oblX2 x 1 = 0 ∧ oblX6 x 1 = 0 ∧
    oblX0 x 2 = 0 ∧ oblX2 x 2 = 1 ∧ oblX6 x 2 = 0 ∧
    oblX0 x 6 = 0 ∧ oblX2 x 6 = 0 ∧ oblX6 x 6 = 1 := by
  have T := Minimality.T24.M4.type24OfFac F
  have hD : vol3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 := T.det_ne
  have z : ∀ a c : ℝ³, vol3 a a c = 0 ∧ vol3 a c a = 0 ∧ vol3 c a a = 0 := by
    intro a c; refine ⟨?_, ?_, ?_⟩ <;> simp [vol3] <;> ring
  have z0 : ∀ a b : ℝ³, vol3 (0 : ℝ³) a b = 0 ∧ vol3 a (0 : ℝ³) b = 0 ∧ vol3 a b (0 : ℝ³) = 0 := by
    intro a b; refine ⟨?_, ?_, ?_⟩ <;> simp [vol3]
  have s1 : x 1 - x 1 = 0 := sub_self _
  have a1 := z (x 0 - x 1) (x 2 - x 1)
  have a2 := z (x 0 - x 1) (x 6 - x 1)
  have a3 := z (x 2 - x 1) (x 0 - x 1)
  have a4 := z (x 2 - x 1) (x 6 - x 1)
  have a5 := z (x 6 - x 1) (x 0 - x 1)
  have a6 := z (x 6 - x 1) (x 2 - x 1)
  have b1 := z0 (x 2 - x 1) (x 6 - x 1)
  have b2 := z0 (x 0 - x 1) (x 6 - x 1)
  have b3 := z0 (x 0 - x 1) (x 2 - x 1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [oblX0, oblX2, oblX6, det24, s1, a1, a2, a3, a4, a5, a6, b1, b2, b3] <;>
    first | exact div_self hD | simp

set_option maxHeartbeats 1000000 in
/-- The 14 rim rows of the 4-rim `0 - 6 - 3 - 2` (read `0 - 2 - 3 - 6`), given the two Carbon rows
`F1b`, `L3`, `q >= 1` and the four extra rows `h634 h635 h324 h325`. -/
theorem rim_rows (F : S0xFac 9 s0x_S24 x) (hq1 : 1 ≤ oblX2 x 3) (hu : 0 < Uu x) (hv : 0 < Vv x)
    (hF1b : Vv x < Uu x * omega3 x) (hL3 : omega5 x * Vv x < Uu x)
    (h634 : crC x 6 3 4 < 0) (h635 : crC x 6 3 5 < 0)
    (h324 : crC x 3 2 4 < 0) (h325 : crC x 3 2 5 < 0) :
    (∀ q, q ≠ 6 → q ≠ 3 → crC x 6 3 q < 0) ∧ (∀ q, q ≠ 3 → q ≠ 2 → crC x 3 2 q < 0) ∧
    (∀ q, q ≠ 2 → q ≠ 0 → crC x 2 0 q < 0) := by
  have T := Minimality.T24.M4.type24OfFac F
  obtain ⟨v00, v02, v06, v10, v12, v16, v20, v22, v26, v60, v62, v66⟩ := obl_valsC F
  have hp := T.X0_pos (v := 3) (by decide)
  have hq := T.X2_pos (v := 3) (by decide)
  have hr := T.X6_pos (v := 3) (by decide)
  have hc := T.X6_pos (v := 4) (by decide)
  have hf := T.X6_pos (v := 5) (by decide)
  have e3 := T.eq3
  have e5 := T.eq5
  have l3 := T.lt025 (v := 3) (by decide)
  have l4 := T.lt025 (v := 4) (by decide)
  have F1 : Vv x * oblX0 x 3 < Uu x * (oblX2 x 3 + oblX6 x 3 - 1) := by
    have h := mul_lt_mul_of_pos_right hF1b hp
    have : Uu x * (oblX2 x 3 + oblX6 x 3 - 1) = Uu x * omega3 x * oblX0 x 3 := by
      rw [show oblX2 x 3 + oblX6 x 3 - 1 = omega3 x * oblX0 x 3 by linarith]; ring
    linarith
  have H3 : Vv x * (oblX0 x 3 + oblX2 x 3 - 1) < Uu x * oblX6 x 3 := by
    calc Vv x * (oblX0 x 3 + oblX2 x 3 - 1) < Vv x * (omega5 x * oblX6 x 3) :=
          mul_lt_mul_of_pos_left (by linarith) hv
      _ = (omega5 x * Vv x) * oblX6 x 3 := by ring
      _ < Uu x * oblX6 x 3 := mul_lt_mul_of_pos_right hL3 hr
  have H4 : Vv x * (oblX0 x 4 + oblX2 x 4 - 1) < Uu x * oblX6 x 4 := by
    calc Vv x * (oblX0 x 4 + oblX2 x 4 - 1) < Vv x * (omega5 x * oblX6 x 4) :=
          mul_lt_mul_of_pos_left (by linarith) hv
      _ = (omega5 x * Vv x) * oblX6 x 4 := by ring
      _ < Uu x * oblX6 x 4 := mul_lt_mul_of_pos_right hL3 hc
  have H5 : Vv x * (oblX0 x 5 + oblX2 x 5 - 1) < Uu x * oblX6 x 5 := by
    calc Vv x * (oblX0 x 5 + oblX2 x 5 - 1) = (omega5 x * Vv x) * oblX6 x 5 := by
          rw [show oblX0 x 5 + oblX2 x 5 - 1 = omega5 x * oblX6 x 5 by linarith]; ring
      _ < Uu x * oblX6 x 5 := mul_lt_mul_of_pos_right hL3 hf
  have hq7 : ∀ q : Fin 7, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by decide
  have hS3 : Vv x * oblX0 x 3 < Uu x * oblX6 x 3 := by
    nlinarith [mul_nonneg hv.le (sub_nonneg.2 hq1)]
  refine ⟨?_, ?_, ?_⟩ <;> intro q h1 h2 <;> rcases hq7 q with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | exact h634 | exact h635 | exact h324 | exact h325
    | (simp only [crC, SxC, v00, v02, v06, v10, v12, v16, v20, v22, v26, v60, v62, v66]
       linarith [mul_pos hq hu, mul_pos hq hv, F1, H3, H4, H5, hS3])

theorem det3_smul3 (A B C : ℝ³) (k : ℝ) : det3 A B (k • C) = k * det3 A B C := by
  simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring

theorem det3_eq_vol3 (a b c : ℝ³) : det3 a b c = vol3 a b c := by
  simp only [det3_expand, vol3]; ring

/-- Orientation of the chord row: `det3 N (e2 - e0) W * vol3 e0 e1 e2 = <N, e1> |W|^2 < 0`. -/
theorem hdir_core (e0 e1 e2 N : ℝ³) (hD : vol3 e0 e1 e2 ≠ 0) (h0 : ⟪N, e0⟫ = 0) (h2 : ⟪N, e2⟫ = 0)
    (hT : ⟪N, e1⟫ < 0) (U V : ℝ) (hU : U = ⟪e2, e2 - e0⟫) (hV : V = ⟪e0, e0 - e2⟫)
    (hUp : 0 < U) (hVp : 0 < V) :
    det3 N (e2 - e0) (U • e0 + (0 : ℝ) • e1 + V • e2) * vol3 e0 e1 e2 < 0 := by
  have cb := vol3_mul_inner N (e2 - e0) (U • e0 + (0 : ℝ) • e1 + V • e2) e0 e1 e2
  have hW : ⟪U • e0 + (0 : ℝ) • e1 + V • e2, U • e0 + (0 : ℝ) • e1 + V • e2⟫ ≠ 0 := by
    intro h
    have h0' := inner_self_eq_zero.1 h
    have c := det3_comb e0 e1 e2 1 0 0 0 1 0 U 0 V
    have e : (1 : ℝ) • e0 + (0 : ℝ) • e1 + (0 : ℝ) • e2 = e0 := by module
    have e' : (0 : ℝ) • e0 + (1 : ℝ) • e1 + (0 : ℝ) • e2 = e1 := by module
    rw [e, e', h0'] at c
    have z : det3 e0 e1 (0 : ℝ³) = 0 := by simp [det3_expand]
    rw [z] at c
    have h3 : V * vol3 e0 e1 e2 = 0 := by linear_combination (-1 : ℝ) * c
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · exact hD h
  have hpos : 0 < ⟪U • e0 + (0 : ℝ) • e1 + V • e2, U • e0 + (0 : ℝ) • e1 + V • e2⟫ :=
    lt_of_le_of_ne real_inner_self_nonneg (Ne.symm hW)
  have key : det3 N (e2 - e0) (U • e0 + (0 : ℝ) • e1 + V • e2) * vol3 e0 e1 e2 =
      ⟪N, e1⟫ * ⟪U • e0 + (0 : ℝ) • e1 + V • e2, U • e0 + (0 : ℝ) • e1 + V • e2⟫ := by
    rw [det3_eq_vol3, cb]
    simp only [inner_sub_left, inner_add_left, inner_add_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, h0, h2, real_inner_comm e0 e1,
      real_inner_comm e0 e2, real_inner_comm e1 e2]
    rw [hU, hV]
    simp only [inner_sub_left, inner_add_left, inner_add_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm e0 e1,
      real_inner_comm e0 e2, real_inner_comm e1 e2]
    ring
  rw [key]
  exact mul_neg_of_neg_of_pos hT hpos

theorem det3_cyc_W (A B N e0 e1 e2 : ℝ³) (U V : ℝ) :
    det3 N (e2 - e0) (U • e0 + (0 : ℝ) • e1 + V • e2) =
      -(U + V) * det3 (e2 - e0) (-e0) N := by
  simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
    smul_eq_mul]
  ring

/-- Depth difference at the view, scaled: `<x s, m> - <x t, m> = k <x s - x t, W>`. -/
theorem depth_smul (k : ℝ) (W y z : ℝ³) : ⟪y, k • W⟫ - ⟪z, k • W⟫ = k * ⟪y - z, W⟫ := by
  rw [inner_sub_left, real_inner_smul_right, real_inner_smul_right]; ring

/-- **Cell 2 letter `LC016_06` as a 4-rim `0 - 2 - 3 - 6`.** -/
theorem lc016_four (F : S0xFac 9 s0x_S24 x) (hq1 : 1 ≤ oblX2 x 3) (hu : 0 < Uu x) (hv : 0 < Vv x)
    (hF1b : Vv x < Uu x * omega3 x) (hL3 : omega5 x * Vv x < Uu x)
    (h634 : crC x 6 3 4 < 0) (h635 : crC x 6 3 5 < 0)
    (h324 : crC x 3 2 4 < 0) (h325 : crC x 3 2 5 < 0)
    (hd63 : ⟪x 3 - x 6, WvC x⟫ ≠ 0) (hd32 : ⟪x 2 - x 3, WvC x⟫ ≠ 0)
    (hd62 : ⟪x 2 - x 6, WvC x⟫ ≠ 0) : LCTriAny F := by
  obtain ⟨R63, R32, R20⟩ := rim_rows F hq1 hu hv hF1b hL3 h634 h635 h324 h325
  have T := Minimality.T24.M4.type24OfFac F
  have hD : det24 x ≠ 0 := T.det_ne
  have hfoot := footVec_eq_smul x hu hv
  have hκ : 0 < (Uu x + Vv x)⁻¹ := inv_pos.2 (by linarith)
  set κ := (Uu x + Vv x)⁻¹ with hκdef
  let σ : ℝ := if 0 < det24 x then -1 else 1
  have hσ : σ = 1 ∨ σ = -1 := by
    by_cases h : 0 < det24 x
    · right; simp [σ, h]
    · left; simp [σ, h]
  have hσD : σ * det24 x < 0 := by
    by_cases h : 0 < det24 x
    · simp only [σ, ite_eq_left h]; linarith
    · have : det24 x < 0 := lt_of_le_of_ne (not_lt.1 h) hD
      simp only [σ, ite_eq_right h]; linarith
  have hσsq : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  -- rim rows
  have key : ∀ a b c : Fin 7, crC x a b c < 0 →
      0 < σ * det3 (x b - x a) (x c - x a) (footVec (x 0) (x 6) (x 1)) := by
    intro a b c hc
    rw [hfoot, det3_smul3, det3_W F]
    have e : σ * (κ * (det24 x * crC x a b c)) = κ * ((σ * det24 x) * crC x a b c) := by ring
    rw [e]
    exact mul_pos hκ (mul_pos_of_neg_of_neg hσD hc)
  have edge : ∀ A B : Fin 7, (∀ q, q ≠ A → q ≠ B → crC x A B q < 0) → ∀ q, x q ≠ x A → x q ≠ x B →
      0 < σ * det3 (x B - x A) (x q - x A) (footVec (x 0) (x 6) (x 1)) :=
    fun A B hR q h1 h2 => key A B q (hR q (fun h => h1 (h ▸ rfl)) (fun h => h2 (h ▸ rfl)))
  -- chord orientation
  have hT : ⟪F.N 1, x 2 - x 1⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 1 (by decide)]; simpa using F.neg 1 2 (by decide)
  have hp0 : ⟪F.N 1, x 0 - x 1⟫ = 0 := kfacet_perp F (by decide) (by decide)
  have hp6 : ⟪F.N 1, x 6 - x 1⟫ = 0 := kfacet_perp F (by decide) (by decide)
  have hcore := hdir_core (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (F.N 1) hD hp0 hp6 hT (Uu x) (Vv x)
    (by unfold Uu; rw [sub_sub_sub_cancel_right]) (by unfold Vv; rw [sub_sub_sub_cancel_right])
    hu hv
  have hA : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
  have hX : det3 (F.N 1) (x 6 - x 0) (WvC x) * det24 x < 0 := by
    rw [hA, WvC, capView]; exact hcore
  have hdir : 0 < σ * det3 (F.N 1) (x 6 - x 0) (footVec (x 0) (x 6) (x 1)) := by
    rw [hfoot, det3_smul3]
    have hXD := hX
    by_contra hn
    have h1 : σ * (κ * det3 (F.N 1) (x 6 - x 0) (WvC x)) ≤ 0 := not_lt.1 hn
    have h2 : 0 ≤ (σ * (κ * det3 (F.N 1) (x 6 - x 0) (WvC x))) * (σ * det24 x) :=
      mul_nonneg_of_nonpos_of_nonpos h1 hσD.le
    have h3 : (σ * (κ * det3 (F.N 1) (x 6 - x 0) (WvC x))) * (σ * det24 x) =
        κ * (det3 (F.N 1) (x 6 - x 0) (WvC x) * det24 x) * (σ * σ) := by ring
    rw [h3, hσsq] at h2
    nlinarith [mul_pos hκ (neg_pos.2 hXD)]
  -- facet row
  have hnz : det3 (x 6 - x 0) (x 1 - x 0) (F.N 1) ≠ 0 := by
    intro h0
    have hcyc := det3_cyc_W (x 6 - x 0) (x 1 - x 0) (F.N 1) (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)
      (Uu x) (Vv x)
    rw [sub_sub_sub_cancel_right, neg_sub, h0, mul_zero] at hcyc
    have hX0 : det3 (F.N 1) (x 6 - x 0) (WvC x) = 0 := by
      rw [WvC, capView]; exact hcyc
    rw [hX0] at hX; simp at hX
  have hq3 : ∀ q ∈ s0x_S24 1, q = 0 ∨ q = 1 ∨ q = 6 := by decide
  have hF : ∀ q ∈ s0x_S24 1, x q ≠ x 0 → x q ≠ x 6 →
      0 < det3 (x 6 - x 0) (x 1 - x 0) (F.N 1) * det3 (x 6 - x 0) (x q - x 0) (F.N 1) := by
    intro q hq h1 h2
    rcases hq3 q hq with rfl | rfl | rfl
    · exact absurd rfl h1
    · exact mul_self_pos.2 hnz
    · exact absurd rfl h2
  -- depths
  have hne : ∀ s t : Fin 7, ⟪x s - x t, WvC x⟫ ≠ 0 → ⟪x s, footVec (x 0) (x 6) (x 1)⟫ ≠
      ⟪x t, footVec (x 0) (x 6) (x 1)⟫ := by
    intro s t h hst
    have := depth_smul κ (WvC x) (x s) (x t)
    rw [← hfoot, hst, sub_self] at this
    rcases mul_eq_zero.1 this.symm with h' | h'
    · exact hκ.ne' h'
    · exact h h'
  let r : ZMod 4 → Fin 7 := ![0, 6, 3, 2]
  have hdist : Function.Injective
      (skipAt (m := 3) (fun i => ⟪x (r i), footVec (x 0) (x 6) (x 1)⟫) 0) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hij (hne 3 6 hd63) | exact absurd hij.symm (hne 3 6 hd63)
      | exact absurd hij (hne 2 3 hd32) | exact absurd hij.symm (hne 2 3 hd32)
      | exact absurd hij (hne 2 6 hd62) | exact absurd hij.symm (hne 2 6 hd62)
  have hR : ∀ i : ZMod 4, i ≠ 0 → ∀ q : Fin 7, x q ≠ x (r i) → x q ≠ x (r (i + 1)) →
      0 < σ * det3 (x (r (i + 1)) - x (r i)) (x q - x (r i)) (footVec (x 0) (x 6) (x 1)) := by
    intro i hi q h1 h2
    fin_cases i
    · exact absurd rfl hi
    · exact edge 6 3 R63 q h1 h2
    · exact edge 3 2 R32 q h1 h2
    · exact edge 2 0 R20 q h1 h2
  exact ⟨1, 0, 6, 1, by decide, by decide, by decide,
    lcRows_of_four F r σ (det3 (x 6 - x 0) (x 1 - x 0) (F.N 1)) hσ rfl rfl hdir hF hR hdist⟩
