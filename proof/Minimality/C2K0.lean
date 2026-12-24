module

public import Minimality.C2A9

@[expose] public section

/-!
# The `k3 = 0` corner of Cell 2 (`C2ResK0`), reduced to a residual Prop (Astra A7 sec. 3, A9 sec. 3)

`k = <N_0345, b'>`, `H = b' = bE9 x`, `u = <x3 - x0, x2 - x0>`.
* crown alternative at `H` (tilt `vT`, `0345` up since `2/o + Z > 0`); crown B dies as for `k > 0`
  (`C2A9.shape_1b` needs only `k >= 0`); crown A gives `z0 = z2 = T > z1`, `z4 <= T <= z3`.
* (d) `z3 > T`: lex view `H`, tilts `x2 - x6`, `x1 - x6`, rim `0-1-2-3-5`.  Hence the triple tie `z3 = T`.
* key identity at `k = 0`: `o (r <x5 - x0, v> - f <x3 - x0, v>) = (r e - f q) <H, v>`; gives `f < r`.
Residual `C2ResK0R`: the triple tie, closed in `LeafE` for every sign of `u`.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC Minimality.LexCell
  Minimality.H24K.SAT Minimality.ChainAssembly Minimality.G10Core5 Minimality.MidAssembly

namespace Minimality.C2K0

variable {x : Fin 7 → ℝ³}

/-! ### Generic tilt closer -/

/-! ### Facet `0345` at `k = 0` -/

private theorem k_eq (F : S0xFac 9 s0x_S24 x) (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0) :
    -F.f 3 (x 1) + omega3 x * (F.f 3 (x 2) - F.f 3 (x 1)) = 0 := by
  rw [← K1Switch.k3_eq F]; exact hk

private theorem e3_eq (F : S0xFac 9 s0x_S24 x) :
    0 = F.f 3 (x 1) + oblX0 x 3 * (0 - F.f 3 (x 1)) + oblX2 x 3 * (F.f 3 (x 2) - F.f 3 (x 1)) +
      oblX6 x 3 * (F.f 3 (x 6) - F.f 3 (x 1)) := by
  have e3 := T24.M4.fac_eval F 3 3
  rw [F.zero 3 3 (by decide), F.zero 3 0 (by decide)] at e3
  exact e3

private theorem e5_eq (F : S0xFac 9 s0x_S24 x) :
    0 = F.f 3 (x 1) + oblX0 x 5 * (0 - F.f 3 (x 1)) + oblX2 x 5 * (F.f 3 (x 2) - F.f 3 (x 1)) +
      oblX6 x 5 * (F.f 3 (x 6) - F.f 3 (x 1)) := by
  have e5 := T24.M4.fac_eval F 3 5
  rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e5
  exact e5

/-- `r (α + o γ) = α (1 + o)` at `k = 0` (`1 + oZ = (1 + o)/r`). -/
private theorem gam_id (F : S0xFac 9 s0x_S24 x) (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0) :
    oblX6 x 3 * (-F.f 3 (x 1) + omega3 x * (F.f 3 (x 6) - F.f 3 (x 1))) =
      (-F.f 3 (x 1)) * (1 + omega3 x) := by
  have e3 := e3_eq F
  have hk' := k_eq F hk
  have hop := C2E36.omega3_mul_X0 F
  linear_combination (-omega3 x) * e3 + (-oblX2 x 3) * hk' + F.f 3 (x 1) * hop

private theorem A1_pos (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0) :
    0 < -F.f 3 (x 1) + omega3 x * (F.f 3 (x 6) - F.f 3 (x 1)) := by
  have e := gam_id F hk
  have ho := C2E9.omega3_pos_of_r F hr
  have hα : 0 < -F.f 3 (x 1) := neg_pos.2 (F.neg 3 1 (by decide))
  have : 0 < oblX6 x 3 * (-F.f 3 (x 1) + omega3 x * (F.f 3 (x 6) - F.f 3 (x 1))) := by
    rw [e]; exact mul_pos hα (by linarith)
  exact pos_of_mul_pos_right this (by linarith)

/-- `0345` up along `vT` at `k = 0`. -/
private theorem n3_vT (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0) :
    0 < ⟪F.N 3, C2E9.vT x⟫ := by
  have hA := A1_pos F hr hk
  have hk' := k_eq F hk
  have ho := C2E9.omega3_pos_of_r F hr
  have hα : 0 < -F.f 3 (x 1) := neg_pos.2 (F.neg 3 1 (by decide))
  rw [C2E9.vT, Belt.inner_cap, F.zero 3 0 (by decide)]
  have : 0 < omega3 x * (0 * (0 - F.f 3 (x 1)) + -2 * (F.f 3 (x 2) - F.f 3 (x 1)) +
      1 * (F.f 3 (x 6) - F.f 3 (x 1))) := by nlinarith only [hA, hk', hα]
  exact pos_of_mul_pos_right this ho.le

/-- `0345` down along `x2 - x6` at `k = 0`. -/
private theorem n3_26 (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0) :
    ⟪F.N 3, x 2 - x 6⟫ < 0 := by
  have hA := A1_pos F hr hk
  have hk' := k_eq F hk
  have ho := C2E9.omega3_pos_of_r F hr
  rw [← F.hN]
  by_contra hc; push Not at hc
  linarith only [mul_nonneg ho.le hc, hA, hk', ho, hc]

/-! ### Crown alternative at `k = 0`; crown B dies -/

theorem crown_k0 (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (hr : 1 < oblX6 x 3)
    (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0) :
    C2Asm.CrownA x ∨ C2Asm.CrownB x := by
  by_contra hcon
  simp only [not_or, C2Asm.CrownA, C2Asm.CrownB] at hcon
  have ho := C2E9.omega3_pos_of_r F hr
  apply hL
  refine VVFree.lexAny_of_lexView F (by norm_num) C2E9.c0234_inj Cell0234.cyc0234 (C2E9.bE9 x) (C2E9.vT x) 0
    ?_ ?_ ?_
  · intro t ht
    have : t = 2 ∨ t = 3 ∨ t = 6 := by revert ht; revert t; decide
    rcases this with rfl | rfl | rfl
    · exact Or.inl (C2E9.n2_b F ho)
    · exact Or.inr ⟨hk, Or.inl (n3_vT F hr hk)⟩
    · exact Or.inl (C2E9.k6_pos F)
  · intro t ht
    have : t = 0 ∨ t = 1 ∨ t = 4 ∨ t = 5 ∨ t = 7 ∨ t = 8 := by revert ht; revert t; decide
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨by rw [C2E9.n0_b F, neg_zero], Or.inl (neg_pos.2 (C2E9.n0_v F))⟩
    · exact Or.inl (neg_pos.2 (C2E9.n1_b F ho))
    · exact Or.inl (neg_pos.2 (C2E9.k4_of_r F hr.le))
    · exact Or.inl (neg_pos.2 (C2E9.n5_b F))
    · exact Or.inr ⟨by rw [C2E9.n7_b F, neg_zero], Or.inl (neg_pos.2 (C2E9.n7_v F))⟩
    · exact Or.inl (neg_pos.2 (C2E9.k8_of_r F hr))
  · exact E1Endpoint.robUni_four_of_pairs (by simpa [Cell0234.c0234] using hcon.1)
      (by simpa [Cell0234.c0234] using hcon.2)

theorem crownB_k0_false {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (C : C2Asm.C2Ctx x F s t)
    (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0) (hBc : C2Asm.CrownB x) : False := by
  obtain ⟨hCR, -, hB, -, -, -, hq, hr, -, -, -⟩ := id C
  obtain ⟨y30, y31, y32⟩ := TailK1aClose.yf_obl F 3
  have hq' : oblX2 x 3 ≤ 1 := by rw [← y31]; exact hq
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact hr
  have hpq : 1 < oblX0 x 3 + oblX2 x 3 := by rw [← y30, ← y31]; exact hB.2.2
  have hFCF : ¬ T24.Z0.FacetCellF F := hCR.2.1.1.2.1
  have hO : OB1 x := hCR.1
  have ho := C2E9.omega3_pos_of_r F hr'
  obtain ⟨hbq, -⟩ := C2Asm.nocell_bq_fr F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1 hFCF
  rcases le_or_gt (oblX6 x 4) (oblX6 x 3) with hcr | hcr
  · exact C2Asm.crownB_false_cle F ho hk.ge hcr hBc
  have h1b := C2A9.shape_1b F hk.ge hcr hq' hpq
  have hz6 := C2Asm.z6_le_z1 hO ho
  by_cases hz0 : ⟪x 0, C2E9.bE9 x⟫ ≤ ⟪x 1, C2E9.bE9 x⟫
  · have := K1Switch.z4_lt_z3_of_z0_nonpos F ho hbq hcr hz0 hz6 (Or.inr (Or.inl h1b.1))
    linarith [hBc.2.2.2]
  · push Not at hz0
    have hz0' : 0 < ⟪x 0, C2E9.bE9 x⟫ - ⟪x 1, C2E9.bE9 x⟫ := by linarith
    by_cases hy : 0 ≤ oblX6 x 3 * (1 - oblX2 x 4) - oblX6 x 4 * (1 - oblX2 x 3)
    · exact C2Asm.crownB_false_y9' F hq' hy hz0' hBc
    push Not at hy
    have hq1 : oblX2 x 3 < 1 := by
      rcases hq'.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [h] at hy hbq
        linarith only [mul_nonneg (by linarith : (0 : ℝ) ≤ oblX6 x 3) (sub_nonneg.2 hbq), hr,
          y32, hy, hbq]
    exact C2E9.crownB_false_1b F hy.le h1b.1 hq1 h1b.2 hz0' (sub_nonpos.2 hz6) hBc

/-! ### Quad decomposition of depths -/

private theorem quad_depth (F : S0xFac 9 s0x_S24 x) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ ∀ w : ℝ³,
      ⟪x 3, w⟫ - ⟪x 0, w⟫ = s * (⟪x 4, w⟫ - ⟪x 0, w⟫) + t * (⟪x 5, w⟫ - ⟪x 0, w⟫) := by
  obtain ⟨s, t, hs, ht, -, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  refine ⟨s, t, hs, ht, fun w => ?_⟩
  rw [← inner_sub_left, hdec, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_sub_left, inner_sub_left]

/-! ### (d): `z3 > z0` at `H` -/

/-- rim `0-1-2-3-5` (up `012, 025, 235`) -/
def rimD : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 5]
private theorem rimD_inj : Function.Injective rimD := by decide
private theorem rimD_cyc : S0xCycUD s0x_S24 rimD {0, 2, 6} {1, 3, 4, 5, 7, 8} := by decide +kernel

theorem d_close (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0)
    (htie : ⟪x 0, C2E9.bE9 x⟫ = ⟪x 2, C2E9.bE9 x⟫) (hz0 : 0 < ⟪x 0, C2E9.bE9 x⟫ - ⟪x 1, C2E9.bE9 x⟫)
    (h40 : ⟪x 4, C2E9.bE9 x⟫ ≤ ⟪x 0, C2E9.bE9 x⟫) (h03 : ⟪x 0, C2E9.bE9 x⟫ < ⟪x 3, C2E9.bE9 x⟫) :
    Gen.LexAny F := by
  have ho := C2E9.omega3_pos_of_r F hr
  obtain ⟨s, t, hs, ht, hq⟩ := quad_depth F
  have q := hq (C2E9.bE9 x)
  have h05 : ⟪x 0, C2E9.bE9 x⟫ < ⟪x 5, C2E9.bE9 x⟫ := by
    by_contra hc; push Not at hc
    linarith only [mul_nonneg hs.le (sub_nonneg.2 h40), mul_nonneg ht.le (sub_nonneg.2 hc), h03, q,
      hs, h40, ht, hc]
  refine VVFree.lexAny_of_lexView F (by norm_num) rimD_inj rimD_cyc (C2E9.bE9 x) (x 2 - x 6) (x 1 - x 6)
    ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · refine Or.inr ⟨C2E9.n0_b F, Or.inl ?_⟩
      rw [← F.hN, F.zero 0 2 (by decide)]; linarith [F.neg 0 6 (by decide)]
    · exact Or.inl (C2E9.n2_b F ho)
    · exact Or.inl (C2E9.k6_pos F)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 (C2E9.n1_b F ho))
    · exact Or.inr ⟨by rw [hk, neg_zero], Or.inl (neg_pos.2 (n3_26 F hr hk))⟩
    · exact Or.inl (neg_pos.2 (C2E9.k4_of_r F hr.le))
    · exact Or.inl (neg_pos.2 (C2E9.n5_b F))
    · refine Or.inr ⟨by rw [C2E9.n7_b F, neg_zero], Or.inr ⟨?_, ?_⟩⟩
      · rw [← F.hN, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]; ring
      · rw [← F.hN, F.zero 7 6 (by decide)]; linarith [F.neg 7 1 (by decide)]
    · exact Or.inl (neg_pos.2 (C2E9.k8_of_r F hr))
  · apply C2Up025.robUni5_path
    · show ⟪x 1, C2E9.bE9 x⟫ < ⟪x 2, C2E9.bE9 x⟫; linarith
    · show ⟪x 2, C2E9.bE9 x⟫ < ⟪x 3, C2E9.bE9 x⟫; linarith
    · show ⟪x 0, C2E9.bE9 x⟫ < ⟪x 5, C2E9.bE9 x⟫; exact h05

/-! ### The key identity at `k = 0` -/

private theorem s5_id (F : S0xFac 9 s0x_S24 x) (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0) :
    omega3 x * (oblX6 x 3 * (oblX0 x 5 - 1) - oblX6 x 5 * (oblX0 x 3 - 1)) =
      oblX6 x 3 * oblX2 x 5 - oblX6 x 5 * oblX2 x 3 := by
  have e3 := e3_eq F
  have e5 := e5_eq F
  have hk' := k_eq F hk
  have hα : 0 < -F.f 3 (x 1) := neg_pos.2 (F.neg 3 1 (by decide))
  have h : (-F.f 3 (x 1)) * (omega3 x * (oblX6 x 3 * (oblX0 x 5 - 1) - oblX6 x 5 * (oblX0 x 3 - 1)) -
      (oblX6 x 3 * oblX2 x 5 - oblX6 x 5 * oblX2 x 3)) = 0 := by
    linear_combination (-(omega3 x * oblX6 x 3)) * e5 + (omega3 x * oblX6 x 5) * e3 -
      (oblX6 x 3 * oblX2 x 5 - oblX6 x 5 * oblX2 x 3) * hk'
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · linarith

theorem eb (x : Fin 7 → ℝ³) : C2E9.bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by
  simp only [C2E9.bE9, capView, one_smul, zero_smul, add_zero]

/-- **Key identity** (`k = 0`): `o (r <x5 - x0, v> - f <x3 - x0, v>) = (r e - f q) <H, v>`. -/
theorem key_k0 (F : S0xFac 9 s0x_S24 x) (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0) (v : ℝ³) :
    omega3 x * (oblX6 x 3 * ⟪x 5 - x 0, v⟫ - oblX6 x 5 * ⟪x 3 - x 0, v⟫) =
      (oblX6 x 3 * oblX2 x 5 - oblX6 x 5 * oblX2 x 3) * ⟪C2E9.bE9 x, v⟫ := by
  have hs := s5_id F hk
  have h5 := C2Up025.zrep F v 5
  have h3 := C2Up025.zrep F v 3
  have e50 : ⟪x 5 - x 0, v⟫ = ⟪x 5 - x 1, v⟫ - ⟪x 0 - x 1, v⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have e30 : ⟪x 3 - x 0, v⟫ = ⟪x 3 - x 1, v⟫ - ⟪x 0 - x 1, v⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have eH : ⟪C2E9.bE9 x, v⟫ = ⟪x 0 - x 1, v⟫ + omega3 x * ⟪x 2 - x 1, v⟫ := by
    rw [eb, inner_add_left, real_inner_smul_left]
  rw [eH]
  linear_combination (omega3 x * oblX6 x 3) * e50 - (omega3 x * oblX6 x 5) * e30 +
    (omega3 x * oblX6 x 3) * h5 - (omega3 x * oblX6 x 5) * h3 + ⟪x 0 - x 1, v⟫ * hs

private theorem ref_pos (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0) :
    0 < oblX6 x 3 * oblX2 x 5 - oblX6 x 5 * oblX2 x 3 := by
  have T := T24.M4.type24OfFac F
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have ho := C2E9.omega3_pos_of_r F hr
  have e := key_k0 F hk (F.N 2)
  have a5 : ⟪x 5 - x 0, F.N 2⟫ = 0 := by
    rw [real_inner_comm, ← F.hN, F.zero 2 5 (by decide), F.zero 2 0 (by decide), sub_self]
  have a3 : ⟪x 3 - x 0, F.N 2⟫ = F.f 2 (x 3) := by
    rw [real_inner_comm, ← F.hN, F.zero 2 0 (by decide), sub_zero]
  have aH : ⟪C2E9.bE9 x, F.N 2⟫ = ⟪F.N 2, C2E9.bE9 x⟫ := real_inner_comm _ _
  rw [a5, a3, aH] at e
  have n2 := C2E9.n2_b F ho
  have f23 := F.neg 2 3 (by decide)
  by_contra hc; push Not at hc
  linarith only [mul_nonpos_of_nonpos_of_nonneg hc n2.le, mul_pos ho (mul_pos hf (neg_pos.2 f23)),
    e, hc, n2, ho, hf, f23]

theorem f_lt_r (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0) :
    oblX6 x 5 < oblX6 x 3 := by
  have ho := C2E9.omega3_pos_of_r F hr
  have hR := ref_pos F hr hk
  have e := key_k0 F hk (F.N 6)
  have a5 : ⟪x 5 - x 0, F.N 6⟫ = -F.f 6 (x 0) := by
    rw [real_inner_comm, ← F.hN, F.zero 6 5 (by decide)]; ring
  have a3 : ⟪x 3 - x 0, F.N 6⟫ = -F.f 6 (x 0) := by
    rw [real_inner_comm, ← F.hN, F.zero 6 3 (by decide)]; ring
  have aH : ⟪C2E9.bE9 x, F.N 6⟫ = ⟪F.N 6, C2E9.bE9 x⟫ := real_inner_comm _ _
  rw [a5, a3, aH] at e
  have n6 := C2E9.k6_pos F
  have f60 := F.neg 6 0 (by decide)
  by_contra hc; push Not at hc
  linarith only [mul_pos hR n6, mul_nonneg ho.le (mul_nonneg (sub_nonneg.2 hc) (neg_pos.2 f60).le),
    e, hR, n6, ho, hc, f60]

/-! ### `u = <x3 - x0, E>` -/

/-! ### (a): `u < 0` -/

/-! ### (b): `u > 0`, `346` down at `E`, `z3 < z6` at `E` -/

/-! ### (e): `z1 < z0`, `z3 <= z0` at `w = x2 - x6` -/

/-! ### (c): `u = 0`, edge view `w = x5 - x0` (A7 sec. 3, last part) -/

/-! ### `q = 1` with `z6 <= z3` at `E` falls into (e) (A9: the `delta = 1` metric) -/

theorem cs_strict (u v : ℝ³) (hu : 0 < ⟪u, u⟫) (hne : ⟪u, u⟫ • v - ⟪u, v⟫ • u ≠ 0) :
    0 < ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 := by
  have hp := real_inner_self_pos.2 hne
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at hp
  rw [real_inner_comm u v] at hp
  by_contra hn; push Not at hn
  linarith only [mul_nonpos_of_nonneg_of_nonpos hu.le hn, hp, hu, hn]

theorem cs06 (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ ^ 2 := by
  have h0 := C2E36.g00_pos F
  refine cs_strict _ _ h0 fun h => ?_
  have e : ⟪F.N 0, ⟪x 0 - x 1, x 0 - x 1⟫ • (x 6 - x 1) - ⟪x 0 - x 1, x 6 - x 1⟫ • (x 0 - x 1)⟫ =
      ⟪F.N 0, (0 : ℝ³)⟫ := by rw [h]
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_zero_right, ← F.hN, ← F.hN,
    F.zero 0 0 (by decide), F.zero 0 1 (by decide)] at e
  have e' : ⟪x 0 - x 1, x 0 - x 1⟫ * F.f 0 (x 6) = 0 := by linear_combination e
  have := F.neg 0 6 (by decide)
  rcases mul_eq_zero.1 e' with h | h <;> linarith

/-! ### Assembly -/

/-- **The residual of the `k = 0` corner**: the triple tie `z0 = z2 = z3` at `H`. -/
def C2ResK0R : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), C2Asm.C2Ctx x F s t →
    ⟪F.N 3, C2E9.bE9 x⟫ = 0 → ⟪x 0, C2E9.bE9 x⟫ = ⟪x 2, C2E9.bE9 x⟫ →
    ⟪x 3, C2E9.bE9 x⟫ = ⟪x 0, C2E9.bE9 x⟫ →
    IsRupert (univ.image x)

theorem c2ResK0_of_R (hR : C2ResK0R) : C2Asm.C2ResK0 := by
  intro x F s t C hk
  obtain ⟨hCR, -, hB, -, -, -, hq, hr, -, -, -⟩ := id C
  obtain ⟨y30, y31, y32⟩ := TailK1aClose.yf_obl F 3
  have hq' : oblX2 x 3 ≤ 1 := by rw [← y31]; exact hq
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact hr
  have hpq : 1 < oblX0 x 3 + oblX2 x 3 := by rw [← y30, ← y31]; exact hB.2.2
  have hLx : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have hO : OB1 x := hCR.1
  have ho := C2E9.omega3_pos_of_r F hr'
  rcases crown_k0 F hLx hr' hk with hA | hBc
  swap
  · exact (crownB_k0_false C hk hBc).elim
  have hz0 : 0 < ⟪x 0, C2E9.bE9 x⟫ - ⟪x 1, C2E9.bE9 x⟫ := by
    by_contra hz; push Not at hz
    exact C2E9.crownA_false_of_z0_nonpos F ho hz hA.1
  have htie := le_antisymm ((C2CrownA.n7_V012_nonpos_iff F).1 hB.1.2) hA.1
  have h03 : ⟪x 0, C2E9.bE9 x⟫ ≤ ⟪x 3, C2E9.bE9 x⟫ := htie ▸ hA.2.1
  have h40 := hA.2.2.1
  -- (d)
  have h30 : ⟪x 3, C2E9.bE9 x⟫ = ⟪x 0, C2E9.bE9 x⟫ := by
    rcases h03.lt_or_eq with h | h
    · exact (hLx (d_close F hr' hk htie hz0 h40 h)).elim
    · exact h.symm
  exact hR x F s t C hk htie h30

end Minimality.C2K0
