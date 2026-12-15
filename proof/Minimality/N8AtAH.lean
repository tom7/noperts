module

public import Minimality.X1ExtremeNoRim

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.N8AtAH

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.X1ExtremeNoRim

private theorem strict_cs_local {u w n : ℝ³} (hu : u ≠ 0) (hw : w ≠ 0) (hnw : ⟪n, w⟫ = 0) (hnu : ⟪n, u⟫ ≠ 0) :
    ⟪u, w⟫ ^ 2 < ⟪u, u⟫ * ⟪w, w⟫ := by
  have p0 : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
  have hle := real_inner_mul_inner_self_le u w
  refine lt_of_le_of_ne (by nlinarith) ?_
  intro heq
  have hww : ⟪w, u⟫ = ⟪u, w⟫ := real_inner_comm _ _
  have hs : ⟪⟪u, u⟫ • w - ⟪u, w⟫ • u, ⟪u, u⟫ • w - ⟪u, w⟫ • u⟫ = 0 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hww]
    nlinarith
  have hz := inner_self_eq_zero.1 hs
  have e := congrArg (fun z => ⟪n, z⟫) hz
  simp only [inner_sub_right, real_inner_smul_right, inner_zero_right, hnw] at e
  have g0 : ⟪u, w⟫ = 0 := by
    rcases mul_eq_zero.1 (show ⟪u, w⟫ * ⟪n, u⟫ = 0 by linarith) with h | h
    · exact h
    · exact absurd h hnu
  rw [g0] at hz
  simp only [zero_smul, sub_zero, smul_eq_zero] at hz
  rcases hz with h | h
  · exact p0.ne' h
  · exact hw h

private theorem det3_x0216_ne_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    det3 (x 6 - x 0) (x 2 - x 0) (x 1 - x 0) ≠ 0 := by
  have hinj := inj_of_fac F
  let u := x 2 - x 1
  let v := x 0 - x 1
  let w := x 6 - x 1
  have eq_det : det3 (x 6 - x 0) (x 2 - x 0) (x 1 - x 0) = -det3 u v w := by
    simp only [u, v, w, det3_expand, PiLp.sub_apply]; ring
  rw [eq_det, neg_ne_zero]
  let c : ℝ³ := !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
  have inner_eq : ∀ p q : ℝ³, ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
    intro p q; simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
  have hcu : ⟪c, u⟫ = 0 := by simp only [inner_eq, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hcv : ⟪c, v⟫ = 0 := by simp only [inner_eq, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hcw : ⟪c, w⟫ = det3 u v w := by simp only [inner_eq, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, det3_expand]
  have hcc : ⟪c, c⟫ = ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 := by
    simp only [inner_eq, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have n5u : ⟪F.N 5, u⟫ = 0 := by rw [F.inner_sub, F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_zero]
  have n5v : ⟪F.N 5, v⟫ ≠ 0 := by
    rw [F.inner_sub, F.zero 5 1 (by decide), sub_zero]; exact (F.neg 5 0 (by decide)).ne
  have hcs := strict_cs_local (sub_ne_zero.2 (hinj.ne (by decide))) (sub_ne_zero.2 (hinj.ne (by decide))) n5u n5v
  have hcc_pos : 0 < ⟪c, c⟫ := by
    rw [hcc]
    change 0 < ⟪x 2 - x 1, x 2 - x 1⟫ * ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 2 - x 1, x 0 - x 1⟫ ^ 2
    have hcom : ⟪x 2 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ := real_inner_comm _ _
    rw [hcom]
    linarith
  intro hd
  have hcw0 : ⟪c, w⟫ = 0 := by rw [hcw, hd]
  obtain ⟨a, b, d, hc, _, _, _⟩ := x1_basis_decomp F c
  have h0 : ⟪c, c⟫ = 0 := by
    nth_rw 2 [hc]
    simp only [inner_add_right, real_inner_smul_right]
    change a * ⟪c, v⟫ + b * ⟪c, u⟫ + d * ⟪c, w⟫ = 0
    rw [hcv, hcu, hcw0]; ring
  linarith

/-- Algebraic identity [ID-N8-AT-AH] (Carbon A450) in invariant `S0xFac` form:
for `b = -(x 0 - x 1) - lam • (x 2 - x 1)` on circle A (`012`) with `⟪F.N 7, b⟫ = 0` (`A ∩ H`),
if `x 3 - x 1 = p • (x 0 - x 1) + q • (x 2 - x 1) + r • (x 6 - x 1)`, then
`p * ⟪F.N 8, b⟫ = (r - 1) * (-F.f 8 (x 2))`, with `0 < p` and `0 < -F.f 8 (x 2)`. -/
theorem n8_at_ah_identity {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (lam : ℝ)
    (h7 : ⟪F.N 7, -(x 0 - x 1) - lam • (x 2 - x 1)⟫ = 0) :
    ∃ p q r : ℝ,
      x 3 - x 1 = p • (x 0 - x 1) + q • (x 2 - x 1) + r • (x 6 - x 1) ∧
      0 < p ∧
      0 < -F.f 8 (x 2) ∧
      F.f 0 (x 3) = r * F.f 0 (x 6) ∧
      p * ⟪F.N 8, -(x 0 - x 1) - lam • (x 2 - x 1)⟫ = (r - 1) * (-F.f 8 (x 2)) := by
  obtain ⟨p, q, r, hx3, hN5, _, hN0⟩ := x1_basis_decomp F (x 3 - x 1)
  have n50 : ⟪F.N 5, x 0 - x 1⟫ < 0 := by rw [F.inner_sub, F.zero 5 1 (by decide), sub_zero]; exact F.neg 5 0 (by decide)
  have n53 : ⟪F.N 5, x 3 - x 1⟫ < 0 := by rw [F.inner_sub, F.zero 5 1 (by decide), sub_zero]; exact F.neg 5 3 (by decide)
  have hp : 0 < p := by
    by_contra hle; push Not at hle
    have : 0 ≤ p * ⟪F.N 5, x 0 - x 1⟫ := mul_nonneg_of_nonpos_of_nonpos hle n50.le
    linarith
  have n82 : ⟪F.N 8, x 6 - x 2⟫ = -F.f 8 (x 2) := by
    rw [F.inner_sub, F.zero 8 6 (by decide), zero_sub]
  have hf82 : 0 < -F.f 8 (x 2) := neg_pos.2 (F.neg 8 2 (by decide))
  have hf03 : F.f 0 (x 3) = r * F.f 0 (x 6) := by
    have h03 : ⟪F.N 0, x 3 - x 1⟫ = F.f 0 (x 3) := by rw [F.inner_sub, F.zero 0 1 (by decide), sub_zero]
    have h06 : ⟪F.N 0, x 6 - x 1⟫ = F.f 0 (x 6) := by rw [F.inner_sub, F.zero 0 1 (by decide), sub_zero]
    rw [h03, h06] at hN0; exact hN0
  have pb_eq : p • (-(x 0 - x 1) - lam • (x 2 - x 1)) =
      -(x 3 - x 6) + (r - 1) • (x 6 - x 1) + (q - p * lam) • (x 2 - x 1) := by
    have hp0 : p • (x 0 - x 1) = (x 3 - x 1) - q • (x 2 - x 1) - r • (x 6 - x 1) := by
      rw [hx3]; abel
    calc p • (-(x 0 - x 1) - lam • (x 2 - x 1))
        = -(p • (x 0 - x 1)) - (p * lam) • (x 2 - x 1) := by module
      _ = -((x 3 - x 1) - q • (x 2 - x 1) - r • (x 6 - x 1)) - (p * lam) • (x 2 - x 1) := by rw [hp0]
      _ = -(x 3 - x 6) + (r - 1) • (x 6 - x 1) + (q - p * lam) • (x 2 - x 1) := by module
  have n7_36 : ⟪F.N 7, x 3 - x 6⟫ = 0 := by rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 6 (by decide), sub_zero]
  have n7_61 : ⟪F.N 7, x 6 - x 1⟫ = ⟪F.N 7, x 2 - x 1⟫ := by
    rw [F.inner_sub, F.inner_sub, F.zero 7 6 (by decide), F.zero 7 2 (by decide)]
  have n7_21 : 0 < ⟪F.N 7, x 2 - x 1⟫ := by
    rw [F.inner_sub, F.zero 7 2 (by decide), zero_sub, neg_pos]; exact F.neg 7 1 (by decide)
  have hq_lam : q - p * lam = -(r - 1) := by
    have h0 := congrArg (⟪F.N 7, ·⟫) pb_eq
    simp only [real_inner_smul_right, h7, mul_zero, inner_add_right, inner_neg_right, n7_36,
      neg_zero, zero_add, n7_61] at h0
    have hfac : ((r - 1) + (q - p * lam)) * ⟪F.N 7, x 2 - x 1⟫ = 0 := by linarith
    have := (mul_eq_zero.1 hfac).resolve_right n7_21.ne'
    linarith
  have pb_eq2 : p • (-(x 0 - x 1) - lam • (x 2 - x 1)) = -(x 3 - x 6) + (r - 1) • (x 6 - x 2) := by
    rw [pb_eq, hq_lam]; module
  have n8_36 : ⟪F.N 8, x 3 - x 6⟫ = 0 := by rw [F.inner_sub, F.zero 8 3 (by decide), F.zero 8 6 (by decide), sub_zero]
  have h8 : p * ⟪F.N 8, -(x 0 - x 1) - lam • (x 2 - x 1)⟫ = (r - 1) * (-F.f 8 (x 2)) := by
    have h0 := congrArg (⟪F.N 8, ·⟫) pb_eq2
    simp only [real_inner_smul_right, inner_add_right, inner_neg_right, n8_36, neg_zero, zero_add, n82] at h0
    exact h0
  exact ⟨p, q, r, hx3, hp, hf82, hf03, h8⟩

/-- Coordinate-free sign characterization at `A ∩ H`:
`0 < ⟪F.N 8, b⟫ ↔ F.f 0 (x 3) < F.f 0 (x 6)` (i.e. `r > 1`). -/
theorem n8_at_ah_iff_f0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (lam : ℝ)
    (h7 : ⟪F.N 7, -(x 0 - x 1) - lam • (x 2 - x 1)⟫ = 0) :
    0 < ⟪F.N 8, -(x 0 - x 1) - lam • (x 2 - x 1)⟫ ↔ F.f 0 (x 3) < F.f 0 (x 6) := by
  obtain ⟨p, _, r, _, hp, hf82, hf03, h8⟩ := n8_at_ah_identity F lam h7
  have hf06 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have hr1 : 1 < r ↔ F.f 0 (x 3) < F.f 0 (x 6) := by
    rw [hf03]
    constructor <;> intro h <;> nlinarith
  rw [← hr1]
  constructor
  · intro hb
    have hpos : 0 < (r - 1) * (-F.f 8 (x 2)) := by rw [← h8]; exact mul_pos hp hb
    nlinarith
  · intro hr
    have hpos : 0 < p * ⟪F.N 8, -(x 0 - x 1) - lam • (x 2 - x 1)⟫ := by rw [h8]; exact mul_pos (sub_pos.2 hr) hf82
    nlinarith

/-- Invariant `det3` ratio characterization at `A ∩ H`:
`0 < ⟪F.N 8, b⟫ ↔ 1 < det3 (x 3 - x 0) (x 2 - x 0) (x 1 - x 0) / det3 (x 6 - x 0) (x 2 - x 0) (x 1 - x 0)`. -/
theorem n8_at_ah_iff_det3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (lam : ℝ)
    (h7 : ⟪F.N 7, -(x 0 - x 1) - lam • (x 2 - x 1)⟫ = 0) :
    0 < ⟪F.N 8, -(x 0 - x 1) - lam • (x 2 - x 1)⟫ ↔
      1 < det3 (x 3 - x 0) (x 2 - x 0) (x 1 - x 0) / det3 (x 6 - x 0) (x 2 - x 0) (x 1 - x 0) := by
  obtain ⟨p, _, r, _, hp, hf82, hf03, h8⟩ := n8_at_ah_identity F lam h7
  have hN0_ne : F.N 0 ≠ 0 := by
    intro h0
    have := F.neg 0 6 (by decide)
    have h06 : ⟪F.N 0, x 6 - x 0⟫ = F.f 0 (x 6) := by rw [F.inner_sub, F.zero 0 0 (by decide), sub_zero]
    rw [h0, inner_zero_left] at h06; linarith
  have hNN : 0 < ⟪F.N 0, F.N 0⟫ := real_inner_self_pos.2 hN0_ne
  have nu : ⟪F.N 0, x 2 - x 0⟫ = 0 := by rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 0 (by decide), sub_zero]
  have nv : ⟪F.N 0, x 1 - x 0⟫ = 0 := by rw [F.inner_sub, F.zero 0 1 (by decide), F.zero 0 0 (by decide), sub_zero]
  have d3 := det_perp' (x 2 - x 0) (x 1 - x 0) (x 3 - x 0) (F.N 0) nu nv
  have d6 := det_perp' (x 2 - x 0) (x 1 - x 0) (x 6 - x 0) (F.N 0) nu nv
  have h03 : ⟪F.N 0, x 3 - x 0⟫ = F.f 0 (x 3) := by rw [F.inner_sub, F.zero 0 0 (by decide), sub_zero]
  have h06 : ⟪F.N 0, x 6 - x 0⟫ = F.f 0 (x 6) := by rw [F.inner_sub, F.zero 0 0 (by decide), sub_zero]
  rw [h03, hf03] at d3
  rw [h06] at d6
  have cyc : ∀ a b c : ℝ³, det3 c a b = det3 a b c := by
    intro a b c; simp only [det3_expand]; ring
  have hratio : det3 (x 3 - x 0) (x 2 - x 0) (x 1 - x 0) / det3 (x 6 - x 0) (x 2 - x 0) (x 1 - x 0) = r := by
    rw [cyc (x 2 - x 0) (x 1 - x 0) (x 3 - x 0), cyc (x 2 - x 0) (x 1 - x 0) (x 6 - x 0)]
    have h6_ne : det3 (x 2 - x 0) (x 1 - x 0) (x 6 - x 0) ≠ 0 := by
      rw [← cyc (x 2 - x 0) (x 1 - x 0) (x 6 - x 0)]
      exact det3_x0216_ne_zero F
    have h3_eq : det3 (x 2 - x 0) (x 1 - x 0) (x 3 - x 0) = r * det3 (x 2 - x 0) (x 1 - x 0) (x 6 - x 0) := by
      have hmul : det3 (x 2 - x 0) (x 1 - x 0) (x 3 - x 0) * ⟪F.N 0, F.N 0⟫ =
          (r * det3 (x 2 - x 0) (x 1 - x 0) (x 6 - x 0)) * ⟪F.N 0, F.N 0⟫ := by
        calc det3 (x 2 - x 0) (x 1 - x 0) (x 3 - x 0) * ⟪F.N 0, F.N 0⟫
            = det3 (x 2 - x 0) (x 1 - x 0) (F.N 0) * (r * F.f 0 (x 6)) := d3
          _ = r * (det3 (x 2 - x 0) (x 1 - x 0) (F.N 0) * F.f 0 (x 6)) := by ring
          _ = r * (det3 (x 2 - x 0) (x 1 - x 0) (x 6 - x 0) * ⟪F.N 0, F.N 0⟫) := by rw [← d6]
          _ = (r * det3 (x 2 - x 0) (x 1 - x 0) (x 6 - x 0)) * ⟪F.N 0, F.N 0⟫ := by ring
      exact mul_right_cancel₀ hNN.ne' hmul
    rw [h3_eq]; field_simp
  rw [hratio]
  constructor
  · intro hb
    have hpos : 0 < (r - 1) * (-F.f 8 (x 2)) := by rw [← h8]; exact mul_pos hp hb
    nlinarith
  · intro hr
    have hpos : 0 < p * ⟪F.N 8, -(x 0 - x 1) - lam • (x 2 - x 1)⟫ := by rw [h8]; exact mul_pos (sub_pos.2 hr) hf82
    nlinarith

/-- Mirror identity: for `b' = -(x 0 - x 1) - lam • (x 6 - x 1)` on circle A' (`016`)
with `⟪F.N 7, b'⟫ = 0`, `p * ⟪F.N 6, b'⟫ = (q - 1) * (-F.f 6 (x 6))`. -/
theorem n6_at_ah'_identity {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (lam : ℝ)
    (h7 : ⟪F.N 7, -(x 0 - x 1) - lam • (x 6 - x 1)⟫ = 0) :
    ∃ p q r : ℝ,
      x 3 - x 1 = p • (x 0 - x 1) + q • (x 2 - x 1) + r • (x 6 - x 1) ∧
      0 < p ∧
      0 < -F.f 6 (x 6) ∧
      F.f 1 (x 3) = q * F.f 1 (x 2) ∧
      p * ⟪F.N 6, -(x 0 - x 1) - lam • (x 6 - x 1)⟫ = (q - 1) * (-F.f 6 (x 6)) := by
  obtain ⟨p, q, r, hx3, hN5, hN1, _⟩ := x1_basis_decomp F (x 3 - x 1)
  have n50 : ⟪F.N 5, x 0 - x 1⟫ < 0 := by rw [F.inner_sub, F.zero 5 1 (by decide), sub_zero]; exact F.neg 5 0 (by decide)
  have n53 : ⟪F.N 5, x 3 - x 1⟫ < 0 := by rw [F.inner_sub, F.zero 5 1 (by decide), sub_zero]; exact F.neg 5 3 (by decide)
  have hp : 0 < p := by
    by_contra hle; push Not at hle
    have : 0 ≤ p * ⟪F.N 5, x 0 - x 1⟫ := mul_nonneg_of_nonpos_of_nonpos hle n50.le
    linarith
  have n66 : ⟪F.N 6, x 2 - x 6⟫ = -F.f 6 (x 6) := by
    rw [F.inner_sub, F.zero 6 2 (by decide), zero_sub]
  have hf66 : 0 < -F.f 6 (x 6) := neg_pos.2 (F.neg 6 6 (by decide))
  have hf13 : F.f 1 (x 3) = q * F.f 1 (x 2) := by
    have h13 : ⟪F.N 1, x 3 - x 1⟫ = F.f 1 (x 3) := by rw [F.inner_sub, F.zero 1 1 (by decide), sub_zero]
    have h12 : ⟪F.N 1, x 2 - x 1⟫ = F.f 1 (x 2) := by rw [F.inner_sub, F.zero 1 1 (by decide), sub_zero]
    rw [h13, h12] at hN1; exact hN1
  have pb_eq : p • (-(x 0 - x 1) - lam • (x 6 - x 1)) =
      -(x 3 - x 2) + (q - 1) • (x 2 - x 1) + (r - p * lam) • (x 6 - x 1) := by
    have hp0 : p • (x 0 - x 1) = (x 3 - x 1) - q • (x 2 - x 1) - r • (x 6 - x 1) := by
      rw [hx3]; abel
    calc p • (-(x 0 - x 1) - lam • (x 6 - x 1))
        = -(p • (x 0 - x 1)) - (p * lam) • (x 6 - x 1) := by module
      _ = -((x 3 - x 1) - q • (x 2 - x 1) - r • (x 6 - x 1)) - (p * lam) • (x 6 - x 1) := by rw [hp0]
      _ = -(x 3 - x 2) + (q - 1) • (x 2 - x 1) + (r - p * lam) • (x 6 - x 1) := by module
  have n7_32 : ⟪F.N 7, x 3 - x 2⟫ = 0 := by rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_zero]
  have n7_21 : ⟪F.N 7, x 2 - x 1⟫ = ⟪F.N 7, x 6 - x 1⟫ := by
    rw [F.inner_sub, F.inner_sub, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
  have n7_61 : 0 < ⟪F.N 7, x 6 - x 1⟫ := by
    rw [F.inner_sub, F.zero 7 6 (by decide), zero_sub, neg_pos]; exact F.neg 7 1 (by decide)
  have hr_lam : r - p * lam = -(q - 1) := by
    have h0 := congrArg (⟪F.N 7, ·⟫) pb_eq
    simp only [real_inner_smul_right, h7, mul_zero, inner_add_right, inner_neg_right, n7_32,
      neg_zero, zero_add, n7_21] at h0
    have hfac : ((q - 1) + (r - p * lam)) * ⟪F.N 7, x 6 - x 1⟫ = 0 := by linarith
    have := (mul_eq_zero.1 hfac).resolve_right n7_61.ne'
    linarith
  have pb_eq2 : p • (-(x 0 - x 1) - lam • (x 6 - x 1)) = -(x 3 - x 2) + (q - 1) • (x 2 - x 6) := by
    rw [pb_eq, hr_lam]; module
  have n6_32 : ⟪F.N 6, x 3 - x 2⟫ = 0 := by rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 2 (by decide), sub_zero]
  have h6 : p * ⟪F.N 6, -(x 0 - x 1) - lam • (x 6 - x 1)⟫ = (q - 1) * (-F.f 6 (x 6)) := by
    have h0 := congrArg (⟪F.N 6, ·⟫) pb_eq2
    simp only [real_inner_smul_right, inner_add_right, inner_neg_right, n6_32, neg_zero, zero_add, n66] at h0
    exact h0
  exact ⟨p, q, r, hx3, hp, hf66, hf13, h6⟩

/-- Mirror coordinate-free sign characterization: `0 < ⟪F.N 6, b'⟫ ↔ F.f 1 (x 3) < F.f 1 (x 2)` (`q > 1`). -/
theorem n6_at_ah'_iff_f1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (lam : ℝ)
    (h7 : ⟪F.N 7, -(x 0 - x 1) - lam • (x 6 - x 1)⟫ = 0) :
    0 < ⟪F.N 6, -(x 0 - x 1) - lam • (x 6 - x 1)⟫ ↔ F.f 1 (x 3) < F.f 1 (x 2) := by
  obtain ⟨p, q, _, _, hp, hf66, hf13, h6⟩ := n6_at_ah'_identity F lam h7
  have hf12 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
  have hq1 : 1 < q ↔ F.f 1 (x 3) < F.f 1 (x 2) := by
    rw [hf13]
    constructor <;> intro h <;> nlinarith
  rw [← hq1]
  constructor
  · intro hb
    have hpos : 0 < (q - 1) * (-F.f 6 (x 6)) := by rw [← h6]; exact mul_pos hp hb
    nlinarith
  · intro hq
    have hpos : 0 < p * ⟪F.N 6, -(x 0 - x 1) - lam • (x 6 - x 1)⟫ := by rw [h6]; exact mul_pos (sub_pos.2 hq) hf66
    nlinarith

/-- Mirror invariant `det3` ratio characterization:
`0 < ⟪F.N 6, b'⟫ ↔ 1 < det3 (x 3 - x 0) (x 6 - x 0) (x 1 - x 0) / det3 (x 2 - x 0) (x 6 - x 0) (x 1 - x 0)`. -/
theorem n6_at_ah'_iff_det3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (lam : ℝ)
    (h7 : ⟪F.N 7, -(x 0 - x 1) - lam • (x 6 - x 1)⟫ = 0) :
    0 < ⟪F.N 6, -(x 0 - x 1) - lam • (x 6 - x 1)⟫ ↔
      1 < det3 (x 3 - x 0) (x 6 - x 0) (x 1 - x 0) / det3 (x 2 - x 0) (x 6 - x 0) (x 1 - x 0) := by
  obtain ⟨p, q, _, _, hp, hf66, hf13, h6⟩ := n6_at_ah'_identity F lam h7
  have hN1_ne : F.N 1 ≠ 0 := by
    intro h0
    have := F.neg 1 2 (by decide)
    have h12 : ⟪F.N 1, x 2 - x 0⟫ = F.f 1 (x 2) := by rw [F.inner_sub, F.zero 1 0 (by decide), sub_zero]
    rw [h0, inner_zero_left] at h12; linarith
  have hNN : 0 < ⟪F.N 1, F.N 1⟫ := real_inner_self_pos.2 hN1_ne
  have nu : ⟪F.N 1, x 6 - x 0⟫ = 0 := by rw [F.inner_sub, F.zero 1 6 (by decide), F.zero 1 0 (by decide), sub_zero]
  have nv : ⟪F.N 1, x 1 - x 0⟫ = 0 := by rw [F.inner_sub, F.zero 1 1 (by decide), F.zero 1 0 (by decide), sub_zero]
  have d3 := det_perp' (x 6 - x 0) (x 1 - x 0) (x 3 - x 0) (F.N 1) nu nv
  have d2 := det_perp' (x 6 - x 0) (x 1 - x 0) (x 2 - x 0) (F.N 1) nu nv
  have h13 : ⟪F.N 1, x 3 - x 0⟫ = F.f 1 (x 3) := by rw [F.inner_sub, F.zero 1 0 (by decide), sub_zero]
  have h12 : ⟪F.N 1, x 2 - x 0⟫ = F.f 1 (x 2) := by rw [F.inner_sub, F.zero 1 0 (by decide), sub_zero]
  rw [h13, hf13] at d3
  rw [h12] at d2
  have cyc : ∀ a b c : ℝ³, det3 c a b = det3 a b c := by
    intro a b c; simp only [det3_expand]; ring
  have h2_ne : det3 (x 2 - x 0) (x 6 - x 0) (x 1 - x 0) ≠ 0 := by
    have sw : det3 (x 2 - x 0) (x 6 - x 0) (x 1 - x 0) = -det3 (x 6 - x 0) (x 2 - x 0) (x 1 - x 0) := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    rw [sw, neg_ne_zero]
    exact det3_x0216_ne_zero F
  have hratio : det3 (x 3 - x 0) (x 6 - x 0) (x 1 - x 0) / det3 (x 2 - x 0) (x 6 - x 0) (x 1 - x 0) = q := by
    rw [cyc (x 6 - x 0) (x 1 - x 0) (x 3 - x 0), cyc (x 6 - x 0) (x 1 - x 0) (x 2 - x 0)]
    have h2_ne' : det3 (x 6 - x 0) (x 1 - x 0) (x 2 - x 0) ≠ 0 := by
      rw [← cyc (x 6 - x 0) (x 1 - x 0) (x 2 - x 0)]; exact h2_ne
    have h3_eq : det3 (x 6 - x 0) (x 1 - x 0) (x 3 - x 0) = q * det3 (x 6 - x 0) (x 1 - x 0) (x 2 - x 0) := by
      have hmul : det3 (x 6 - x 0) (x 1 - x 0) (x 3 - x 0) * ⟪F.N 1, F.N 1⟫ =
          (q * det3 (x 6 - x 0) (x 1 - x 0) (x 2 - x 0)) * ⟪F.N 1, F.N 1⟫ := by
        calc det3 (x 6 - x 0) (x 1 - x 0) (x 3 - x 0) * ⟪F.N 1, F.N 1⟫
            = det3 (x 6 - x 0) (x 1 - x 0) (F.N 1) * (q * F.f 1 (x 2)) := d3
          _ = q * (det3 (x 6 - x 0) (x 1 - x 0) (F.N 1) * F.f 1 (x 2)) := by ring
          _ = q * (det3 (x 6 - x 0) (x 1 - x 0) (x 2 - x 0) * ⟪F.N 1, F.N 1⟫) := by rw [← d2]
          _ = (q * det3 (x 6 - x 0) (x 1 - x 0) (x 2 - x 0)) * ⟪F.N 1, F.N 1⟫ := by ring
      exact mul_right_cancel₀ hNN.ne' hmul
    rw [h3_eq]; field_simp
  rw [hratio]
  constructor
  · intro hb
    have hpos : 0 < (q - 1) * (-F.f 6 (x 6)) := by rw [← h6]; exact mul_pos hp hb
    nlinarith
  · intro hq
    have hpos : 0 < p * ⟪F.N 6, -(x 0 - x 1) - lam • (x 6 - x 1)⟫ := by rw [h6]; exact mul_pos (sub_pos.2 hq) hf66
    nlinarith


end Minimality.N8AtAH
