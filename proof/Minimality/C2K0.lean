module

public import Minimality.C2A9

@[expose] public section

/-!
# The `k3 = 0` corner of Cell 2 (`C2ResK0`), reduced to a residual Prop (Astra A7 sec. 3, A9 sec. 3)

`k = <N_0345, b'>`, `H = b' = bE9 x`, `E = x2 - x0`, `u = <x3 - x0, E>` (`= r A0 (delta + oZ)`, same sign).
* crown alternative at `H` (tilt `vT`, `0345` up since `2/o + Z > 0`); crown B dies as for `k > 0`
  (`C2A9.shape_1b` needs only `k >= 0`); crown A gives `z0 = z2 = T > z1`, `z4 <= T <= z3`.
* (d) `z3 > T`: lex view `H`, tilts `x2 - x6`, `x1 - x6`, rim `0-1-2-3-5`.  Hence the triple tie `z3 = T`.
* key identity at `k = 0`: `o (r <x5 - x0, v> - f <x3 - x0, v>) = (r e - f q) <H, v>` (and `key4` for `x4`);
  gives `re > fq`, `f < r`, `c < r`.
* (a) `u < 0`: view `H` tilted by `Bn e2 + Dd e6` (`B = Bn/Dd` in `(oZ, -delta)`), rim `0-2-6-3-5`.
* (b) `u > 0`, `346` down at `E`, `z3 < z6` at `E`: edge view `E`, rims P1 / P2 of C2Up025; `z3 < z6` at `E` holds
  for `q < 1`; at `q = 1`, `z6 <= z3` at `E` forces `h01 = h12 = 0`, `h02 = G22` (A9's `delta = 1`) and (e) (`q1_e`).
* (c) `u = 0`: edge view `w = x5 - x0` (`025`, quad tangent): `u4 > 0` tilt up (rims `0-2-6-4` / `0-2-6-3-4`),
  `u4 <= 0` lex tilt down (rims `2-5-3-6` / `2-5-3-4-6`), either `346` sign.
* (e) `z1 < z0` and `z3 <= z0` at `x2 - x6` (A9: `h02 > h01`, `J0 >= 0`): lex view `x2 - x6`, tilt `x1 - x0`,
  rim `0-1-6-3-5`.
Residual `C2ResK0R`: triple tie, `u > 0`, `346` not down at `E`, not (e).
-/

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC Minimality.LexCell
  Minimality.H24K.SAT Minimality.ChainAssembly Minimality.G10Core5 Minimality.MidAssembly

namespace Minimality.C2K0

variable {x : Fin 7 → ℝ³}

/-! ### Generic tilt closer -/

private theorem ev_inner_pos {v w d : ℝ³} (h : 0 < ⟪v, w⟫ ∨ (⟪v, w⟫ = 0 ∧ 0 < ⟪v, d⟫)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪v, w + ε • d⟫ := by
  have e : ∀ ε : ℝ, ⟪v, w + ε • d⟫ = ⟪v, w⟫ + ⟪v, d⟫ * ε := fun ε => by
    rw [inner_add_right, real_inner_smul_right]; ring
  rcases h with h | ⟨h0, h⟩
  · exact (Belt.ev_pos _ _ h).mono fun ε hε => by rw [e]; exact hε
  · exact Belt.ev_gt0.mono fun ε hε => by rw [e, h0, zero_add]; exact mul_pos h hε

private theorem ev_depth_lt {a b w d : ℝ³} (h : ⟪a, w⟫ < ⟪b, w⟫ ∨ (⟪a, w⟫ = ⟪b, w⟫ ∧ ⟪a, d⟫ < ⟪b, d⟫)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ⟪a, w + ε • d⟫ < ⟪b, w + ε • d⟫ := by
  have h' : 0 < ⟪b - a, w⟫ ∨ (⟪b - a, w⟫ = 0 ∧ 0 < ⟪b - a, d⟫) := by
    simp only [inner_sub_left]
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, by linarith⟩
  exact (ev_inner_pos h').mono fun ε hε => by rw [inner_sub_left] at hε; linarith

/-- A strict cell next to `w` (tilt `ε d`) whose rim depths are eventually `RobUni`: `LexAny`. -/
theorem lexAny_of_tilt {k : ℕ} [NeZero k] (hk : 4 ≤ k) (F : S0xFac 9 s0x_S24 x) {c : ZMod k → Fin 7}
    (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn) (w d : ℝ³)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, w⟫ ∨ (⟪F.N t, w⟫ = 0 ∧ 0 < ⟪F.N t, d⟫))
    (hD : ∀ t ∈ Dn, ⟪F.N t, w⟫ < 0 ∨ (⟪F.N t, w⟫ = 0 ∧ ⟪F.N t, d⟫ < 0))
    (hR : ∀ᶠ ε : ℝ in 𝓝[>] 0, RobUni (fun i => ⟪x (c i), w + ε • d⟫)) : Gen.LexAny F := by
  have hcell : ∀ᶠ ε : ℝ in 𝓝[>] 0, CellAt F U Dn (w + ε • d) := by
    refine (Filter.eventually_all_finset U |>.2 fun t ht => ev_inner_pos (hU t ht)).and
      (Filter.eventually_all_finset Dn |>.2 fun t ht => ?_)
    have h' : 0 < ⟪-F.N t, w⟫ ∨ (⟪-F.N t, w⟫ = 0 ∧ 0 < ⟪-F.N t, d⟫) := by
      simp only [inner_neg_left]
      rcases hD t ht with h | ⟨h1, h2⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by rw [h1, neg_zero], by linarith⟩
    exact (ev_inner_pos h').mono fun ε hε => by rw [inner_neg_left] at hε; linarith
  obtain ⟨ε, h1, h2⟩ := (hcell.and hR).exists
  exact VVFree.lexAny_of_cellAt_robUni' F hk hc hcyc h1 h2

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

/-- `α u = r (o γ A0 + α ε6)` on the tie (`A0 = <x2 - x1, E>`, `ε6 = <x6 - x1, E>`). -/
private theorem u_id (F : S0xFac 9 s0x_S24 x) (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0)
    (htie : ⟪x 0, C2E9.bE9 x⟫ = ⟪x 2, C2E9.bE9 x⟫) :
    (-F.f 3 (x 1)) * ⟪x 3 - x 0, x 2 - x 0⟫ =
      oblX6 x 3 * (omega3 x * (F.f 3 (x 6) - F.f 3 (x 1)) * ⟪x 2 - x 1, x 2 - x 0⟫ +
        (-F.f 3 (x 1)) * ⟪x 6 - x 1, x 2 - x 0⟫) := by
  have h3 := C2Up025.zrep F (x 2 - x 0) 3
  have ht := C2Up025.tie_e htie
  have hop := C2E36.omega3_mul_X0 F
  have hg := gam_id F hk
  have e30 : ⟪x 3 - x 0, x 2 - x 0⟫ = ⟪x 3 - x 1, x 2 - x 0⟫ - ⟪x 0 - x 1, x 2 - x 0⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  rw [e30, h3, ht]
  linear_combination (-(⟪x 2 - x 1, x 2 - x 0⟫)) * hg + (F.f 3 (x 1) * ⟪x 2 - x 1, x 2 - x 0⟫) * hop

/-! ### (a): `u < 0` -/

/-- rim `0-2-6-3-5` (up `025, 235, 236`) -/
def rimA : ZMod 5 → Fin 7 := ![2, 6, 3, 5, 0]
private theorem rimA_inj : Function.Injective rimA := by decide
private theorem rimA_cyc : S0xCycUD s0x_S24 rimA {2, 6, 7} {0, 1, 3, 4, 5, 8} := by decide +kernel

theorem a_close (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hr : 1 < oblX6 x 3)
    (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0)
    (htie : ⟪x 0, C2E9.bE9 x⟫ = ⟪x 2, C2E9.bE9 x⟫)
    (h63 : ⟪x 6, C2E9.bE9 x⟫ < ⟪x 3, C2E9.bE9 x⟫) (h35 : ⟪x 3, C2E9.bE9 x⟫ < ⟪x 5, C2E9.bE9 x⟫)
    (hu : ⟪x 3 - x 0, x 2 - x 0⟫ < 0) : Gen.LexAny F := by
  have ho := C2E9.omega3_pos_of_r F hr
  have hα : 0 < -F.f 3 (x 1) := neg_pos.2 (F.neg 3 1 (by decide))
  have hA0 := C2Up025.Z2e_pos F hO
  have hA1 := A1_pos F hr hk
  have hk' := k_eq F hk
  have hQ : omega3 x * (F.f 3 (x 6) - F.f 3 (x 1)) * ⟪x 2 - x 1, x 2 - x 0⟫ +
      (-F.f 3 (x 1)) * ⟪x 6 - x 1, x 2 - x 0⟫ < 0 := by
    have e := u_id F hk htie
    have : (-F.f 3 (x 1)) * ⟪x 3 - x 0, x 2 - x 0⟫ < 0 := mul_neg_of_pos_of_neg hα hu
    rw [e] at this
    by_contra hc; push Not at hc
    linarith only [mul_nonneg (by linarith : (0 : ℝ) ≤ oblX6 x 3) hc, hr, this, hc]
  obtain ⟨α, hαd⟩ : ∃ α : ℝ, α = -F.f 3 (x 1) := ⟨_, rfl⟩
  obtain ⟨γ, hγd⟩ : ∃ γ : ℝ, γ = F.f 3 (x 6) - F.f 3 (x 1) := ⟨_, rfl⟩
  obtain ⟨A0, hA0d⟩ : ∃ A0 : ℝ, A0 = ⟪x 2 - x 1, x 2 - x 0⟫ := ⟨_, rfl⟩
  obtain ⟨ε6, hε6d⟩ : ∃ ε6 : ℝ, ε6 = ⟪x 6 - x 1, x 2 - x 0⟫ := ⟨_, rfl⟩
  rw [← hαd, ← hγd, ← hA0d, ← hε6d] at hQ
  rw [← hαd] at hα
  rw [← hA0d] at hA0
  rw [← hαd, ← hγd] at hA1
  rw [← hαd] at hk'
  obtain ⟨Bn, hBn⟩ : ∃ Bn : ℝ, Bn = omega3 x * γ * A0 - α * ε6 := ⟨_, rfl⟩
  obtain ⟨Dd, hDd⟩ : ∃ Dd : ℝ, Dd = 2 * α * A0 := ⟨_, rfl⟩
  have hDd0 : 0 < Dd := by rw [hDd]; nlinarith only [mul_pos hα hA0, hα, hA0]
  have nd : ∀ t : Fin 9, ⟪F.N t, Bn • (x 2 - x 1) + Dd • (x 6 - x 1)⟫ =
      Bn * (F.f t (x 2) - F.f t (x 1)) + Dd * (F.f t (x 6) - F.f t (x 1)) := fun t => by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ← F.hN, ← F.hN]
  have dE : ⟪x 2 - x 0, Bn • (x 2 - x 1) + Dd • (x 6 - x 1)⟫ = Bn * A0 + Dd * ε6 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (x 2 - x 1) (x 2 - x 0), real_inner_comm (x 6 - x 1) (x 2 - x 0), hA0d, hε6d]
  refine lexAny_of_tilt (by norm_num) F rimA_inj rimA_cyc (C2E9.bE9 x) (Bn • (x 2 - x 1) + Dd • (x 6 - x 1)) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl (C2E9.n2_b F ho)
    · exact Or.inl (C2E9.k6_pos F)
    · refine Or.inr ⟨C2E9.n7_b F, ?_⟩
      rw [nd, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
      have n71 := F.neg 7 1 (by decide)
      have hγA : 0 < α + omega3 x * γ := hA1
      have : 0 < Bn + Dd := by
        rw [hBn, hDd]; nlinarith only [mul_pos hA0 hA1, hQ, hA0, hA1]
      linarith only [mul_pos this (neg_pos.2 n71), this, n71]
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · refine Or.inr ⟨C2E9.n0_b F, ?_⟩
      rw [nd, F.zero 0 2 (by decide), F.zero 0 1 (by decide)]
      linarith only [mul_pos hDd0 (neg_pos.2 (F.neg 0 6 (by decide))), hDd0]
    · exact Or.inl (C2E9.n1_b F ho)
    · refine Or.inr ⟨hk, ?_⟩
      rw [nd]
      have e : omega3 x * (Bn * (F.f 3 (x 2) - F.f 3 (x 1)) + Dd * (F.f 3 (x 6) - F.f 3 (x 1))) =
          α * (omega3 x * γ * A0 + α * ε6) := by
        rw [hBn, hDd, ← hγd]; linear_combination (omega3 x * γ * A0 - α * ε6) * hk'
      have : omega3 x * (Bn * (F.f 3 (x 2) - F.f 3 (x 1)) + Dd * (F.f 3 (x 6) - F.f 3 (x 1))) < 0 := by
        rw [e]; exact mul_neg_of_pos_of_neg hα hQ
      by_contra hc; push Not at hc
      linarith only [mul_nonneg ho.le hc, this, ho, hc]
    · exact Or.inl (C2E9.k4_of_r F hr.le)
    · exact Or.inl (C2E9.n5_b F)
    · exact Or.inl (C2E9.k8_of_r F hr)
  · have r1 := ev_depth_lt (w := C2E9.bE9 x) (d := Bn • (x 2 - x 1) + Dd • (x 6 - x 1)) (Or.inl h63)
    have r2 := ev_depth_lt (w := C2E9.bE9 x) (d := Bn • (x 2 - x 1) + Dd • (x 6 - x 1)) (Or.inl h35)
    have r3 := ev_depth_lt (a := x 2) (b := x 0) (w := C2E9.bE9 x)
      (d := Bn • (x 2 - x 1) + Dd • (x 6 - x 1)) (Or.inr ⟨htie.symm, by
        have : ⟪x 2 - x 0, Bn • (x 2 - x 1) + Dd • (x 6 - x 1)⟫ < 0 := by
          rw [dE, hBn, hDd]; linarith only [mul_neg_of_pos_of_neg hA0 hQ, hA0, hQ]
        rw [inner_sub_left] at this; linarith⟩)
    filter_upwards [r1, r2, r3] with ε e1 e2 e3
    apply C2Up025.robUni5_path
    · show ⟪x 6, _⟫ < ⟪x 3, _⟫; exact e1
    · show ⟪x 3, _⟫ < ⟪x 5, _⟫; exact e2
    · show ⟪x 2, _⟫ < ⟪x 0, _⟫; exact e3

/-! ### (b): `u > 0`, `346` down at `E`, `z3 < z6` at `E` -/

private theorem z5_lt_z3_E (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0)
    (htie : ⟪x 0, C2E9.bE9 x⟫ = ⟪x 2, C2E9.bE9 x⟫) (hu : 0 < ⟪x 3 - x 0, x 2 - x 0⟫) :
    ⟪x 5, x 2 - x 0⟫ < ⟪x 3, x 2 - x 0⟫ := by
  have ho := C2E9.omega3_pos_of_r F hr
  have hfr := f_lt_r F hr hk
  have e := key_k0 F hk (x 2 - x 0)
  have hH : ⟪C2E9.bE9 x, x 2 - x 0⟫ = 0 := by
    rw [real_inner_comm, inner_sub_left, htie, sub_self]
  rw [hH, mul_zero] at e
  have e' : oblX6 x 3 * ⟪x 5 - x 0, x 2 - x 0⟫ = oblX6 x 5 * ⟪x 3 - x 0, x 2 - x 0⟫ := by
    rcases mul_eq_zero.1 e with h | h
    · linarith
    · linarith
  rw [inner_sub_left, inner_sub_left] at e'
  rw [inner_sub_left] at hu
  have T := T24.M4.type24OfFac F
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  by_contra hc; push Not at hc
  nlinarith only [mul_pos (sub_pos.2 hfr) hu, e', hc, hfr, hu, hr]

theorem b_close (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (h346 : ⟪F.N 8, x 2 - x 0⟫ < 0)
    (h36 : ⟪x 3, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫) (h53 : ⟪x 5, x 2 - x 0⟫ < ⟪x 3, x 2 - x 0⟫) :
    Gen.LexAny F := by
  have h12 := C2Up025.z1_lt_z2_e F hO
  rcases lt_or_ge ⟪x 6, x 2 - x 0⟫ ⟪x 1, x 2 - x 0⟫ with h61 | h16
  · exact C2Up025.e5_P1 F h346 h36 h61 (by linarith)
  · exact C2Up025.e5_P2 F h346 h53 h36 (C2Up025.z0_lt_z1_e F hO)

/-! ### (e): `z1 < z0`, `z3 <= z0` at `w = x2 - x6` -/

/-- rim `0-5-3-6-1` rotated to `3-6-1-0-5` (up `012, 025, 126, 235, 236`) -/
def rimE : ZMod 5 → Fin 7 := ![3, 6, 1, 0, 5]
private theorem rimE_inj : Function.Injective rimE := by decide
private theorem rimE_cyc : S0xCycUD s0x_S24 rimE {0, 2, 5, 6, 7} {1, 3, 4, 8} := by decide +kernel

theorem e_close (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hr : 1 < oblX6 x 3)
    (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0) (h62 : ⟪x 6, C2E9.bE9 x⟫ < ⟪x 2, C2E9.bE9 x⟫)
    (h10 : ⟪x 1, x 2 - x 6⟫ < ⟪x 0, x 2 - x 6⟫) (h30 : ⟪x 3, x 2 - x 6⟫ ≤ ⟪x 0, x 2 - x 6⟫) :
    Gen.LexAny F := by
  have ho := C2E9.omega3_pos_of_r F hr
  have T := T24.M4.type24OfFac F
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hfr := f_lt_r F hr hk
  have hR := ref_pos F hr hk
  -- z3 < z5 at w
  have h35 : ⟪x 3, x 2 - x 6⟫ < ⟪x 5, x 2 - x 6⟫ := by
    have e := key_k0 F hk (x 2 - x 6)
    have hH : 0 < ⟪C2E9.bE9 x, x 2 - x 6⟫ := by
      rw [real_inner_comm, inner_sub_left]; linarith
    rw [inner_sub_left, inner_sub_left] at e
    have h1 : 0 < omega3 x * (oblX6 x 3 * (⟪x 5, x 2 - x 6⟫ - ⟪x 0, x 2 - x 6⟫) -
        oblX6 x 5 * (⟪x 3, x 2 - x 6⟫ - ⟪x 0, x 2 - x 6⟫)) := by rw [e]; exact mul_pos hR hH
    have h2 := pos_of_mul_pos_right h1 ho.le
    by_contra hc; push Not at hc
    linarith only [mul_nonneg (sub_pos.2 hfr).le (sub_nonneg.2 h30),
      mul_nonneg (by linarith : (0 : ℝ) ≤ oblX6 x 3)
      (sub_nonneg.2 hc), hr, h2, hfr, h30,
      hc]
  -- z6 < z1 at w (OB1)
  have h61 : ⟪x 6, x 2 - x 6⟫ < ⟪x 1, x 2 - x 6⟫ := by
    have h12 : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0 := hO.2.2
    have hne : x 6 - x 1 ≠ 0 := by
      intro h
      have h0 : x 6 = x 1 := sub_eq_zero.1 h
      have n := F.neg 0 6 (by decide)
      rw [h0, F.zero 0 1 (by decide)] at n; exact lt_irrefl _ n
    have hp := real_inner_self_pos.2 hne
    have e : ⟪x 1, x 2 - x 6⟫ - ⟪x 6, x 2 - x 6⟫ = ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ := by
      rw [← inner_sub_left]
      have : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
      rw [this, show x 1 - x 6 = -(x 6 - x 1) by abel, inner_neg_left, inner_sub_right,
        real_inner_comm (x 6 - x 1) (x 2 - x 1)]; ring
    linarith
  refine VVFree.lexAny_of_lexView F (by norm_num) rimE_inj rimE_cyc (x 2 - x 6) (x 1 - x 0) 0 ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · refine Or.inl ?_
      rw [← F.hN, F.zero 0 2 (by decide)]; linarith [F.neg 0 6 (by decide)]
    · refine Or.inl ?_
      rw [← F.hN, F.zero 2 2 (by decide)]; linarith [F.neg 2 6 (by decide)]
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [← F.hN, F.zero 5 2 (by decide), F.zero 5 6 (by decide)]; ring
      · rw [← F.hN, F.zero 5 1 (by decide)]; linarith [F.neg 5 0 (by decide)]
    · refine Or.inl ?_
      rw [← F.hN, F.zero 6 2 (by decide)]; linarith [F.neg 6 6 (by decide)]
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [← F.hN, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]; ring
      · rw [← F.hN]
        have r7 := Belt.f7_rel F
        linarith only [mul_pos ho (neg_pos.2 (F.neg 7 1 (by decide))), r7, ho]
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine Or.inl (neg_pos.2 ?_)
      rw [← F.hN, F.zero 1 6 (by decide)]; linarith [F.neg 1 2 (by decide)]
    · exact Or.inl (neg_pos.2 (n3_26 F hr hk))
    · refine Or.inl (neg_pos.2 ?_)
      rw [← F.hN, F.zero 4 6 (by decide)]; linarith [F.neg 4 2 (by decide)]
    · refine Or.inl (neg_pos.2 ?_)
      rw [← F.hN, F.zero 8 6 (by decide)]; linarith [F.neg 8 2 (by decide)]
  · apply C2Up025.robUni5_path
    · show ⟪x 6, x 2 - x 6⟫ < ⟪x 1, x 2 - x 6⟫; exact h61
    · show ⟪x 1, x 2 - x 6⟫ < ⟪x 0, x 2 - x 6⟫; exact h10
    · show ⟪x 3, x 2 - x 6⟫ < ⟪x 5, x 2 - x 6⟫; exact h35

/-! ### (c): `u = 0`, edge view `w = x5 - x0` (A7 sec. 3, last part) -/

private theorem e4_eq (F : S0xFac 9 s0x_S24 x) :
    0 = F.f 3 (x 1) + oblX0 x 4 * (0 - F.f 3 (x 1)) + oblX2 x 4 * (F.f 3 (x 2) - F.f 3 (x 1)) +
      oblX6 x 4 * (F.f 3 (x 6) - F.f 3 (x 1)) := by
  have e4 := T24.M4.fac_eval F 3 4
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e4
  exact e4

private theorem s4_id (F : S0xFac 9 s0x_S24 x) (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0) :
    omega3 x * (oblX6 x 3 * (oblX0 x 4 - 1) - oblX6 x 4 * (oblX0 x 3 - 1)) =
      oblX6 x 3 * oblX2 x 4 - oblX6 x 4 * oblX2 x 3 := by
  have e3 := e3_eq F
  have e4 := e4_eq F
  have hk' := k_eq F hk
  have h : (-F.f 3 (x 1)) * (omega3 x * (oblX6 x 3 * (oblX0 x 4 - 1) - oblX6 x 4 * (oblX0 x 3 - 1)) -
      (oblX6 x 3 * oblX2 x 4 - oblX6 x 4 * oblX2 x 3)) = 0 := by
    linear_combination (-(omega3 x * oblX6 x 3)) * e4 + (omega3 x * oblX6 x 4) * e3 -
      (oblX6 x 3 * oblX2 x 4 - oblX6 x 4 * oblX2 x 3) * hk'
  rcases mul_eq_zero.1 h with h | h
  · linarith [F.neg 3 1 (by decide)]
  · linarith

/-- Key identity for `x4` (`k = 0`). -/
private theorem key4 (F : S0xFac 9 s0x_S24 x) (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0) (v : ℝ³) :
    omega3 x * (oblX6 x 3 * ⟪x 4 - x 0, v⟫ - oblX6 x 4 * ⟪x 3 - x 0, v⟫) =
      (oblX6 x 3 * oblX2 x 4 - oblX6 x 4 * oblX2 x 3) * ⟪C2E9.bE9 x, v⟫ := by
  have hs := s4_id F hk
  have h4 := C2Up025.zrep F v 4
  have h3 := C2Up025.zrep F v 3
  have e40 : ⟪x 4 - x 0, v⟫ = ⟪x 4 - x 1, v⟫ - ⟪x 0 - x 1, v⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have e30 : ⟪x 3 - x 0, v⟫ = ⟪x 3 - x 1, v⟫ - ⟪x 0 - x 1, v⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have eH : ⟪C2E9.bE9 x, v⟫ = ⟪x 0 - x 1, v⟫ + omega3 x * ⟪x 2 - x 1, v⟫ := by
    rw [eb, inner_add_left, real_inner_smul_left]
  rw [eH]
  linear_combination (omega3 x * oblX6 x 3) * e40 - (omega3 x * oblX6 x 4) * e30 +
    (omega3 x * oblX6 x 3) * h4 - (omega3 x * oblX6 x 4) * h3 + ⟪x 0 - x 1, v⟫ * hs

/-- `r (x6 - x0) = D + (r - 1) E - p H` (no `k = 0` needed). -/
private theorem x6_id (F : S0xFac 9 s0x_S24 x) (v : ℝ³) :
    oblX6 x 3 * ⟪x 6 - x 0, v⟫ =
      ⟪x 3 - x 0, v⟫ + (oblX6 x 3 - 1) * ⟪x 2 - x 0, v⟫ - oblX0 x 3 * ⟪C2E9.bE9 x, v⟫ := by
  have hop := C2E36.omega3_mul_X0 F
  have h3 := C2Up025.zrep F v 3
  have e60 : ⟪x 6 - x 0, v⟫ = ⟪x 6 - x 1, v⟫ - ⟪x 0 - x 1, v⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have e30 : ⟪x 3 - x 0, v⟫ = ⟪x 3 - x 1, v⟫ - ⟪x 0 - x 1, v⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have e20 : ⟪x 2 - x 0, v⟫ = ⟪x 2 - x 1, v⟫ - ⟪x 0 - x 1, v⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have eH : ⟪C2E9.bE9 x, v⟫ = ⟪x 0 - x 1, v⟫ + omega3 x * ⟪x 2 - x 1, v⟫ := by
    rw [eb, inner_add_left, real_inner_smul_left]
  linear_combination oblX6 x 3 * e60 - e30 - (oblX6 x 3 - 1) * e20 + oblX0 x 3 * eH - h3 +
    ⟪x 2 - x 1, v⟫ * hop

private theorem c_lt_r_k0 (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0) :
    oblX6 x 4 < oblX6 x 3 := by
  have ho := C2E9.omega3_pos_of_r F hr
  have ht := Minimality.VV03.t_pos F
  have e := key4 F hk (F.N 8)
  have a4 : ⟪x 4 - x 0, F.N 8⟫ = -F.f 8 (x 0) := by
    rw [real_inner_comm, ← F.hN, F.zero 8 4 (by decide)]; ring
  have a3 : ⟪x 3 - x 0, F.N 8⟫ = -F.f 8 (x 0) := by
    rw [real_inner_comm, ← F.hN, F.zero 8 3 (by decide)]; ring
  have aH : ⟪C2E9.bE9 x, F.N 8⟫ = ⟪F.N 8, C2E9.bE9 x⟫ := real_inner_comm _ _
  rw [a4, a3, aH] at e
  have n8 := C2E9.k8_of_r F hr
  have f80 := F.neg 8 0 (by decide)
  by_contra hc; push Not at hc
  linarith only [mul_pos ht (neg_pos.2 n8),
    mul_nonneg ho.le (mul_nonneg (sub_nonneg.2 hc) (neg_pos.2 f80).le), e, ht, n8, ho, hc, f80]

private theorem d_gt_one (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0)
    (ha : 1 < oblX0 x 4) : 1 < oblX0 x 5 := by
  have e4 := e4_eq F
  have e5 := e5_eq F
  have hk' := k_eq F hk
  have ho := C2E9.omega3_pos_of_r F hr
  have hD := T24.A1.D45_pos F
  have T := T24.M4.type24OfFac F
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have h : (-F.f 3 (x 1)) * (omega3 x * (oblX6 x 4 * (oblX0 x 5 - 1) - oblX6 x 5 * (oblX0 x 4 - 1)) -
      (oblX6 x 4 * oblX2 x 5 - oblX6 x 5 * oblX2 x 4)) = 0 := by
    linear_combination (-(omega3 x * oblX6 x 4)) * e5 + (omega3 x * oblX6 x 5) * e4 -
      (oblX6 x 4 * oblX2 x 5 - oblX6 x 5 * oblX2 x 4) * hk'
  have hs : omega3 x * (oblX6 x 4 * (oblX0 x 5 - 1) - oblX6 x 5 * (oblX0 x 4 - 1)) =
      oblX6 x 4 * oblX2 x 5 - oblX6 x 5 * oblX2 x 4 := by
    rcases mul_eq_zero.1 h with h | h
    · linarith [F.neg 3 1 (by decide)]
    · linarith
  have h1 : 0 < oblX6 x 4 * (oblX0 x 5 - 1) - oblX6 x 5 * (oblX0 x 4 - 1) := by
    have : 0 < omega3 x * (oblX6 x 4 * (oblX0 x 5 - 1) - oblX6 x 5 * (oblX0 x 4 - 1)) := by
      rw [hs]; linarith
    exact pos_of_mul_pos_right this ho.le
  by_contra hd; push Not at hd
  linarith only [mul_pos hf (sub_pos.2 ha), mul_nonneg hc.le (sub_nonneg.2 hd), h1, hf, ha, hc, hd]

/-- `236` up at `w = x5 - x0` (value `f (1 + oZ) > 0`). -/
private theorem n7_w (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0) :
    0 < ⟪F.N 7, x 5 - x 0⟫ := by
  have ev7 := T24.M4.fac_eval F 7 5
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev7
  have r7 := Belt.f7_rel F
  have e5 := e5_eq F
  have hk' := k_eq F hk
  have hA := A1_pos F hr hk
  have T := T24.M4.type24OfFac F
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hα : 0 < -F.f 3 (x 1) := neg_pos.2 (F.neg 3 1 (by decide))
  have h : (-F.f 3 (x 1)) * (F.f 7 (x 5) - F.f 7 (x 0)) =
      -(oblX6 x 5 * F.f 7 (x 1) * (-F.f 3 (x 1) + omega3 x * (F.f 3 (x 6) - F.f 3 (x 1)))) := by
    linear_combination (-F.f 3 (x 1)) * ev7 + (-F.f 3 (x 1)) * (oblX0 x 5 - 1) * r7 -
      F.f 7 (x 1) * omega3 x * e5 - F.f 7 (x 1) * oblX2 x 5 * hk'
  rw [← F.hN]
  have : 0 < (-F.f 3 (x 1)) * (F.f 7 (x 5) - F.f 7 (x 0)) := by
    rw [h]; linarith only [mul_pos (mul_pos hf (neg_pos.2 (F.neg 7 1 (by decide)))) hA, hf, hA]
  exact pos_of_mul_pos_right this hα.le

private theorem lexPos3_neg {a b c : ℝ} (hc : 0 < c) (h : ¬ LexPos3 a b c) : LexPos3 (-a) (-b) (-c) := by
  unfold LexPos3 at *
  rcases lt_trichotomy a 0 with ha | ha | ha
  · exact Or.inl (by linarith)
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · exact Or.inr ⟨by rw [ha, neg_zero], Or.inl (by linarith)⟩
    · exact absurd (Or.inr ⟨ha, Or.inr ⟨hb, hc⟩⟩) h
    · exact absurd (Or.inr ⟨ha, Or.inl hb⟩) h
  · exact absurd (Or.inl ha) h

/-- up rims (`025`, quad up): `0-2-6-4` (`346` up), `0-2-6-3-4` (`346` down) -/
def rimCu4 : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
private theorem rimCu4_inj : Function.Injective rimCu4 := by decide
private theorem rimCu4_cyc : S0xCycUD s0x_S24 rimCu4 {2, 3, 6, 7, 8} {0, 1, 4, 5} := by decide +kernel
def rimCu5 : ZMod 5 → Fin 7 := ![6, 2, 0, 4, 3]
private theorem rimCu5_inj : Function.Injective rimCu5 := by decide
private theorem rimCu5_cyc : S0xCycUD s0x_S24 rimCu5 {2, 3, 6, 7} {0, 1, 4, 5, 8} := by decide +kernel
/-- down rims (`025`, quad down): `2-5-3-6` (`346` down), `2-5-3-4-6` (`346` up) -/
def rimCd4 : ZMod 4 → Fin 7 := ![2, 5, 3, 6]
private theorem rimCd4_inj : Function.Injective rimCd4 := by decide
private theorem rimCd4_cyc : S0xCycUD s0x_S24 rimCd4 {6, 7} {0, 1, 2, 3, 4, 5, 8} := by decide +kernel
def rimCd5 : ZMod 5 → Fin 7 := ![4, 6, 2, 5, 3]
private theorem rimCd5_inj : Function.Injective rimCd5 := by decide
private theorem rimCd5_cyc : S0xCycUD s0x_S24 rimCd5 {6, 7, 8} {0, 1, 2, 3, 4, 5} := by decide +kernel

set_option maxHeartbeats 1000000 in
/-- The depth facts at `w = x5 - x0` on `u = 0` (A7: `u2 = 0 < u4 < u3`, `u6 < u3`, `u4 <= 0 -> u6 < u4`). -/
private theorem c_depths (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 ≤ 1)
    (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0)
    (htie : ⟪x 0, C2E9.bE9 x⟫ = ⟪x 2, C2E9.bE9 x⟫) (h30 : ⟪x 3, C2E9.bE9 x⟫ = ⟪x 0, C2E9.bE9 x⟫)
    (hu : ⟪x 3 - x 0, x 2 - x 0⟫ = 0) :
    ⟪x 2, x 5 - x 0⟫ = ⟪x 0, x 5 - x 0⟫ ∧ ⟪x 0, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ ∧
      ⟪x 4, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫ ∧ ⟪x 6, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫ ∧
      (⟪x 4, x 5 - x 0⟫ ≤ ⟪x 0, x 5 - x 0⟫ → ⟪x 6, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫) ∧
      ⟪x 4 - x 0, x 2 - x 0⟫ = 0 := by
  have ho := C2E9.omega3_pos_of_r F hr
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq0 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hR := ref_pos F hr hk
  have hcr := c_lt_r_k0 F hr hk
  have ht := Minimality.VV03.t_pos F
  have hop := C2E36.omega3_mul_X0 F
  -- nonzero vectors
  have hD0 : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ := by
    have hne : x 3 - x 0 ≠ 0 := by
      intro h
      have := F.neg 2 3 (by decide)
      rw [show x 3 = x 0 from sub_eq_zero.1 h, F.zero 2 0 (by decide)] at this
      exact lt_irrefl _ this
    exact real_inner_self_pos.2 hne
  have hW0 : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := by
    have hne : x 5 - x 0 ≠ 0 := by
      intro h
      have := F.neg 0 5 (by decide)
      rw [show x 5 = x 0 from sub_eq_zero.1 h, F.zero 0 0 (by decide)] at this
      exact lt_irrefl _ this
    exact real_inner_self_pos.2 hne
  have hH0 : 0 < ⟪C2E9.bE9 x, C2E9.bE9 x⟫ := by
    have hne : C2E9.bE9 x ≠ 0 := by
      intro h
      have := C2E9.n2_b F ho
      rw [h, inner_zero_right] at this
      exact lt_irrefl _ this
    exact real_inner_self_pos.2 hne
  have hHD : ⟪C2E9.bE9 x, x 3 - x 0⟫ = 0 := by
    rw [real_inner_comm, inner_sub_left, h30, sub_self]
  have hHE : ⟪C2E9.bE9 x, x 2 - x 0⟫ = 0 := by
    rw [real_inner_comm, inner_sub_left, htie, sub_self]
  -- P = <D, w> > 0
  have kD := key_k0 F hk (x 3 - x 0)
  rw [hHD, mul_zero] at kD
  have hP : 0 < ⟪x 3 - x 0, x 5 - x 0⟫ := by
    rw [real_inner_comm]
    have h1 : oblX6 x 3 * ⟪x 5 - x 0, x 3 - x 0⟫ = oblX6 x 5 * ⟪x 3 - x 0, x 3 - x 0⟫ := by
      rcases mul_eq_zero.1 kD with h | h
      · linarith
      · linarith only [h]
    exact pos_of_mul_pos_right (h1.symm ▸ mul_pos hf hD0) (zero_lt_one.trans hr).le
  -- Q = <H, w> > 0
  have kH := key_k0 F hk (C2E9.bE9 x)
  rw [real_inner_comm (C2E9.bE9 x) (x 3 - x 0), hHD] at kH
  have hQ : 0 < ⟪C2E9.bE9 x, x 5 - x 0⟫ := by
    rw [real_inner_comm]
    have : 0 < omega3 x * (oblX6 x 3 * ⟪x 5 - x 0, C2E9.bE9 x⟫ - oblX6 x 5 * 0) := by
      rw [kH]; exact mul_pos hR hH0
    have h2 := pos_of_mul_pos_right this ho.le
    simp only [mul_zero, sub_zero] at h2
    exact pos_of_mul_pos_right h2 (zero_lt_one.trans hr).le
  -- u2 = 0
  have kE := key_k0 F hk (x 2 - x 0)
  rw [hu, hHE] at kE
  simp only [mul_zero, sub_zero] at kE
  have hu2 : ⟪x 2 - x 0, x 5 - x 0⟫ = 0 := by
    rw [real_inner_comm]
    rcases mul_eq_zero.1 kE with h | h
    · linarith
    · rcases mul_eq_zero.1 h with h' | h'
      · linarith
      · exact h'
  -- u4 and <x4 - x0, E> = 0
  have k4 := key4 F hk (x 5 - x 0)
  have k4E := key4 F hk (x 2 - x 0)
  rw [hu, hHE] at k4E
  simp only [mul_zero, sub_zero] at k4E
  have h4E : ⟪x 4 - x 0, x 2 - x 0⟫ = 0 := by
    rcases mul_eq_zero.1 k4E with h | h
    · linarith
    · rcases mul_eq_zero.1 h with h' | h'
      · linarith
      · exact h'
  -- u6
  have k6 := x6_id F (x 5 - x 0)
  rw [hu2] at k6
  rw [inner_sub_left] at hu2
  have hW0' := hW0
  rw [inner_sub_left] at hW0'
  -- strict facts
  have hq3 : 0 < oblX0 x 3 * ⟪C2E9.bE9 x, x 5 - x 0⟫ := mul_pos hp hQ
  have hu43 : ⟪x 4 - x 0, x 5 - x 0⟫ < ⟪x 3 - x 0, x 5 - x 0⟫ := by
    by_contra hn; push Not at hn
    linarith only [k4, mul_pos ht hQ,
      mul_le_mul_of_nonneg_left hn (mul_nonneg ho.le (by linarith : (0 : ℝ) ≤ oblX6 x 3)),
      mul_pos ho (mul_pos (sub_pos.2 hcr) hP)]
  have hu63 : ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 3 - x 0, x 5 - x 0⟫ := by
    have e6 : oblX6 x 3 * ⟪x 6 - x 0, x 5 - x 0⟫ =
        ⟪x 3 - x 0, x 5 - x 0⟫ - oblX0 x 3 * ⟪C2E9.bE9 x, x 5 - x 0⟫ := by rw [k6]; ring
    have : oblX6 x 3 * ⟪x 6 - x 0, x 5 - x 0⟫ < oblX6 x 3 * ⟪x 3 - x 0, x 5 - x 0⟫ := by
      rw [e6]; linarith only [hq3, mul_pos (sub_pos.2 hr) hP]
    exact lt_of_mul_lt_mul_left this (by linarith)
  have hu64 : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 → ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 4 - x 0, x 5 - x 0⟫ := by
    intro h4
    -- t Q >= o c P, and o p - t > 0
    have hTQ : omega3 x * oblX6 x 4 * ⟪x 3 - x 0, x 5 - x 0⟫ ≤
        (oblX6 x 4 * oblX2 x 3 - oblX2 x 4 * oblX6 x 3) * ⟪C2E9.bE9 x, x 5 - x 0⟫ := by
      linarith only [k4, mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ho.le (by linarith : (0 : ℝ) ≤ oblX6 x 3)) h4]
    have hpt : 0 < omega3 x * oblX0 x 3 - (oblX6 x 4 * oblX2 x 3 - oblX2 x 4 * oblX6 x 3) := by
      rw [hop]
      rcases le_or_gt (oblX6 x 4) 1 with hc1 | hc1
      · linarith only [hr, mul_nonneg hq0.le (sub_nonneg.2 hc1), mul_pos hb (by linarith : (0 : ℝ) < oblX6 x 3)]
      · linarith only [hcr, mul_nonneg (sub_nonneg.2 hq) (sub_pos.2 hc1).le, mul_pos hb (by linarith : (0 : ℝ) < oblX6 x 3)]
    have hrb : 0 < oblX6 x 4 * (oblX6 x 3 - 1) + oblX2 x 4 * oblX6 x 3 := by
      exact add_pos (mul_pos hc (sub_pos.2 hr)) (mul_pos hb (zero_lt_one.trans hr))
    have hX : 0 < omega3 x * (oblX6 x 4 - 1) * ⟪x 3 - x 0, x 5 - x 0⟫ +
        (omega3 x * oblX0 x 3 - (oblX6 x 4 * oblX2 x 3 - oblX2 x 4 * oblX6 x 3)) * ⟪C2E9.bE9 x, x 5 - x 0⟫ := by
      have e2 : (oblX6 x 4 * oblX2 x 3 - oblX2 x 4 * oblX6 x 3) * (omega3 x * (oblX6 x 4 - 1) * ⟪x 3 - x 0, x 5 - x 0⟫ +
          (omega3 x * oblX0 x 3 - (oblX6 x 4 * oblX2 x 3 - oblX2 x 4 * oblX6 x 3)) * ⟪C2E9.bE9 x, x 5 - x 0⟫) =
          (omega3 x * oblX0 x 3 - (oblX6 x 4 * oblX2 x 3 - oblX2 x 4 * oblX6 x 3)) *
            ((oblX6 x 4 * oblX2 x 3 - oblX2 x 4 * oblX6 x 3) * ⟪C2E9.bE9 x, x 5 - x 0⟫ -
              omega3 x * oblX6 x 4 * ⟪x 3 - x 0, x 5 - x 0⟫) +
          omega3 x * ⟪x 3 - x 0, x 5 - x 0⟫ * (oblX6 x 4 * (oblX6 x 3 - 1) + oblX2 x 4 * oblX6 x 3) := by
        linear_combination (omega3 x * ⟪x 3 - x 0, x 5 - x 0⟫ * oblX6 x 4) * hop
      have : 0 < (oblX6 x 4 * oblX2 x 3 - oblX2 x 4 * oblX6 x 3) * (omega3 x * (oblX6 x 4 - 1) * ⟪x 3 - x 0, x 5 - x 0⟫ +
          (omega3 x * oblX0 x 3 - (oblX6 x 4 * oblX2 x 3 - oblX2 x 4 * oblX6 x 3)) * ⟪C2E9.bE9 x, x 5 - x 0⟫) := by
        rw [e2]
        exact add_pos_of_nonneg_of_pos (mul_nonneg hpt.le (sub_nonneg.2 hTQ))
          (mul_pos (mul_pos ho hP) hrb)
      exact pos_of_mul_pos_right this ht.le
    have key : 0 < omega3 x * oblX6 x 3 * (⟪x 4 - x 0, x 5 - x 0⟫ - ⟪x 6 - x 0, x 5 - x 0⟫) := by
      have e : omega3 x * oblX6 x 3 * (⟪x 4 - x 0, x 5 - x 0⟫ - ⟪x 6 - x 0, x 5 - x 0⟫) =
          omega3 x * (oblX6 x 4 - 1) * ⟪x 3 - x 0, x 5 - x 0⟫ +
            (omega3 x * oblX0 x 3 - (oblX6 x 4 * oblX2 x 3 - oblX2 x 4 * oblX6 x 3)) *
              ⟪C2E9.bE9 x, x 5 - x 0⟫ := by
        linear_combination k4 - omega3 x * k6
      rw [e]; exact hX
    have h3 := pos_of_mul_pos_right key (mul_pos ho (by linarith : (0 : ℝ) < oblX6 x 3)).le
    linarith
  rw [inner_sub_left, inner_sub_left] at hu43 hu63
  refine ⟨by linarith only [hu2, hW0', hu43, hu63], by linarith only [hu2, hW0', hu43, hu63], by linarith only [hu2, hW0', hu43, hu63], by linarith only [hu2, hW0', hu43, hu63], fun h => ?_, h4E⟩
  have := hu64 (by rw [inner_sub_left]; linarith)
  rw [inner_sub_left, inner_sub_left] at this
  linarith

private theorem w_signs (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0)
    (ha : 1 < oblX0 x 4) :
    ⟪F.N 0, x 5 - x 0⟫ < 0 ∧ ⟪F.N 1, x 5 - x 0⟫ < 0 ∧ ⟪F.N 2, x 5 - x 0⟫ = 0 ∧ ⟪F.N 3, x 5 - x 0⟫ = 0 ∧
      ⟪F.N 4, x 5 - x 0⟫ < 0 ∧ ⟪F.N 5, x 5 - x 0⟫ < 0 ∧ 0 < ⟪F.N 6, x 5 - x 0⟫ ∧
      0 < ⟪F.N 7, x 5 - x 0⟫ := by
  have hd := d_gt_one F hr hk ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, n7_w F hr hk⟩
  · rw [← F.hN, F.zero 0 0 (by decide)]; linarith [F.neg 0 5 (by decide)]
  · rw [← F.hN, F.zero 1 0 (by decide)]; linarith [F.neg 1 5 (by decide)]
  · rw [← F.hN, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring
  · rw [← F.hN, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  · rw [← F.hN, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)]
  · have ev := T24.M4.fac_eval F 5 5
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at ev
    rw [← F.hN, ev]
    linarith only [mul_pos (sub_pos.2 hd) (neg_pos.2 (F.neg 5 0 (by decide))), hd]
  · rw [← F.hN, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)]

/-- (c), down case `u4 <= 0`: lex view `w`, tilts `(x1 - x0) + (x2 - x0)`, `x4 - x0`. -/
theorem c_down (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0)
    (ha : 1 < oblX0 x 4)
    (h20 : ⟪x 2, x 5 - x 0⟫ = ⟪x 0, x 5 - x 0⟫) (h05 : ⟪x 0, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)
    (h43 : ⟪x 4, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫) (h63 : ⟪x 6, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫)
    (h40 : ⟪x 4, x 5 - x 0⟫ ≤ ⟪x 0, x 5 - x 0⟫) (h64 : ⟪x 6, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫) :
    Gen.LexAny F := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := w_signs F hr hk ha
  have d2 : ⟪F.N 2, (x 1 - x 0) + (x 2 - x 0)⟫ < 0 := by
    rw [inner_add_right, ← F.hN, ← F.hN, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]
    linarith [F.neg 2 1 (by decide)]
  have d3 : ⟪F.N 3, (x 1 - x 0) + (x 2 - x 0)⟫ < 0 := by
    rw [inner_add_right, ← F.hN, ← F.hN, F.zero 3 0 (by decide)]
    linarith [F.neg 3 1 (by decide), F.neg 3 2 (by decide)]
  have d8 : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
    rw [← F.hN, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)]
  by_cases h8 : LexPos3 ⟪F.N 8, x 5 - x 0⟫ ⟪F.N 8, (x 1 - x 0) + (x 2 - x 0)⟫ ⟪F.N 8, x 4 - x 0⟫
  · refine VVFree.lexAny_of_lexView F (by norm_num) rimCd5_inj rimCd5_cyc (x 5 - x 0)
      ((x 1 - x 0) + (x 2 - x 0)) (x 4 - x 0) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact Or.inl s6
      · exact Or.inl s7
      · exact h8
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (neg_pos.2 s0)
      · exact Or.inl (neg_pos.2 s1)
      · exact Or.inr ⟨by rw [s2, neg_zero], Or.inl (neg_pos.2 d2)⟩
      · exact Or.inr ⟨by rw [s3, neg_zero], Or.inl (neg_pos.2 d3)⟩
      · exact Or.inl (neg_pos.2 s4)
      · exact Or.inl (neg_pos.2 s5)
    · apply C2Up025.robUni5_path
      · show ⟪x 6, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫; linarith
      · show ⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫; linarith
      · show ⟪x 4, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫; exact h43
  · have h8' := lexPos3_neg d8 h8
    refine VVFree.lexAny_of_lexView F (by norm_num) rimCd4_inj rimCd4_cyc (x 5 - x 0)
      ((x 1 - x 0) + (x 2 - x 0)) (x 4 - x 0) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Or.inl s6
      · exact Or.inl s7
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (neg_pos.2 s0)
      · exact Or.inl (neg_pos.2 s1)
      · exact Or.inr ⟨by rw [s2, neg_zero], Or.inl (neg_pos.2 d2)⟩
      · exact Or.inr ⟨by rw [s3, neg_zero], Or.inl (neg_pos.2 d3)⟩
      · exact Or.inl (neg_pos.2 s4)
      · exact Or.inl (neg_pos.2 s5)
      · exact h8'
    · apply E1Endpoint.robUni_four_of_pairs
      · rintro ⟨h1, -, -, -⟩
        exact absurd h1 (not_le.2 (show ⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ by linarith))
      · rintro ⟨-, -, -, h4⟩
        exact absurd h4 (not_le.2 h63)

/-- (c), up case `u4 > 0`: tilt `d = (x0 - x2) + (x0 - x1) + λ (x0 - x4)` (`025`, quad up, `z2 < z0`). -/
theorem c_up (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hr : 1 < oblX6 x 3) (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0)
    (ha : 1 < oblX0 x 4) (htie : ⟪x 0, C2E9.bE9 x⟫ = ⟪x 2, C2E9.bE9 x⟫)
    (h20 : ⟪x 2, x 5 - x 0⟫ = ⟪x 0, x 5 - x 0⟫) (h63 : ⟪x 6, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫)
    (h04 : ⟪x 0, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫) (h4E : ⟪x 4 - x 0, x 2 - x 0⟫ = 0) (l : ℝ) (hl : 0 ≤ l)
    (h8 : ⟪F.N 8, x 5 - x 0⟫ ≠ 0 ∨ ⟪F.N 8, (x 0 - x 2) + (x 0 - x 1) + l • (x 0 - x 4)⟫ ≠ 0) :
    Gen.LexAny F := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := w_signs F hr hk ha
  have ho := C2E9.omega3_pos_of_r F hr
  set d := (x 0 - x 2) + (x 0 - x 1) + l • (x 0 - x 4) with hd
  have nd : ∀ t : Fin 9, ⟪F.N t, d⟫ = (F.f t (x 0) - F.f t (x 2)) + (F.f t (x 0) - F.f t (x 1)) +
      l * (F.f t (x 0) - F.f t (x 4)) := fun t => by
    rw [hd, inner_add_right, inner_add_right, real_inner_smul_right, ← F.hN, ← F.hN, ← F.hN]
  have d2 : 0 < ⟪F.N 2, d⟫ := by
    rw [nd, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]
    linarith only [F.neg 2 1 (by decide), mul_nonneg hl (neg_pos.2 (F.neg 2 4 (by decide))).le, hl]
  have d3 : 0 < ⟪F.N 3, d⟫ := by
    rw [nd, F.zero 3 0 (by decide), F.zero 3 4 (by decide)]
    linarith [F.neg 3 1 (by decide), F.neg 3 2 (by decide)]
  have dE : ⟪x 2, d⟫ < ⟪x 0, d⟫ := by
    have hA0 := C2Up025.Z2e_pos F hO
    have ht := C2Up025.tie_e htie
    have hEE : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ := by
      have hne : x 2 - x 0 ≠ 0 := by
        intro h
        have := F.neg 1 2 (by decide)
        rw [show x 2 = x 0 from sub_eq_zero.1 h, F.zero 1 0 (by decide)] at this
        exact lt_irrefl _ this
      exact real_inner_self_pos.2 hne
    have e : ⟪x 2 - x 0, d⟫ = -⟪x 2 - x 0, x 2 - x 0⟫ + ⟪x 0 - x 1, x 2 - x 0⟫ -
        l * ⟪x 4 - x 0, x 2 - x 0⟫ := by
      rw [hd, inner_add_right, inner_add_right, real_inner_smul_right,
        show x 0 - x 2 = -(x 2 - x 0) by abel, inner_neg_right,
        show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_right,
        real_inner_comm (x 0 - x 1), real_inner_comm (x 4 - x 0)]; ring
    rw [h4E, ht] at e
    have : ⟪x 2 - x 0, d⟫ < 0 := by rw [e]; linarith only [mul_pos ho hA0, hEE, ho, hA0]
    rw [inner_sub_left] at this; linarith
  have r1 := ev_depth_lt (w := x 5 - x 0) (d := d) (Or.inr ⟨h20, dE⟩)
  have r2 := ev_depth_lt (w := x 5 - x 0) (d := d) (Or.inl h04)
  have r3 := ev_depth_lt (w := x 5 - x 0) (d := d) (Or.inl h63)
  have h8' : (⟪F.N 8, x 5 - x 0⟫ < 0 ∨ (⟪F.N 8, x 5 - x 0⟫ = 0 ∧ ⟪F.N 8, d⟫ < 0)) ∨
      (0 < ⟪F.N 8, x 5 - x 0⟫ ∨ (⟪F.N 8, x 5 - x 0⟫ = 0 ∧ 0 < ⟪F.N 8, d⟫)) := by
    rcases lt_trichotomy ⟪F.N 8, x 5 - x 0⟫ 0 with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases h8 with h' | h'
      · exact absurd h h'
      · rcases lt_or_gt_of_ne h' with h'' | h''
        · exact Or.inl (Or.inr ⟨h, h''⟩)
        · exact Or.inr (Or.inr ⟨h, h''⟩)
    · exact Or.inr (Or.inl h)
  rcases h8' with h' | h'
  · refine lexAny_of_tilt (by norm_num) F rimCu5_inj rimCu5_cyc (x 5 - x 0) d ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact Or.inr ⟨s2, d2⟩
      · exact Or.inr ⟨s3, d3⟩
      · exact Or.inl s6
      · exact Or.inl s7
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl s0
      · exact Or.inl s1
      · exact Or.inl s4
      · exact Or.inl s5
      · exact h'
    · filter_upwards [r1, r2, r3] with ε e1 e2 e3
      apply C2Up025.robUni5_path
      · show ⟪x 2, _⟫ < ⟪x 0, _⟫; exact e1
      · show ⟪x 0, _⟫ < ⟪x 4, _⟫; exact e2
      · show ⟪x 6, _⟫ < ⟪x 3, _⟫; exact e3
  · refine lexAny_of_tilt (by norm_num) F rimCu4_inj rimCu4_cyc (x 5 - x 0) d ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr ⟨s2, d2⟩
      · exact Or.inr ⟨s3, d3⟩
      · exact Or.inl s6
      · exact Or.inl s7
      · exact h'
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact Or.inl s0
      · exact Or.inl s1
      · exact Or.inl s4
      · exact Or.inl s5
    · filter_upwards [r1, r2] with ε e1 e2
      apply E1Endpoint.robUni_four_of_pairs
      · rintro ⟨-, -, h3, -⟩
        exact absurd h3 (not_le.2 e2)
      · rintro ⟨h1, -, -, -⟩
        exact absurd h1 (not_le.2 e1)


/-! ### `q = 1` with `z6 <= z3` at `E` falls into (e) (A9: the `delta = 1` metric) -/

/-- Pure algebra: on the triple tie at `q = 1` (`w p = r`), `z2 <= z6` at `E` forces `h01 = h12 = 0`, `h02 = -G22`,
hence `z1 < z0` and `z3 < z0` at `x2 - x6` (strict Cauchy-Schwarz for `e0, e6`). -/
private theorem q1_alg (e0 e2 e6 : ℝ³) (p r w : ℝ) (hr : 1 < r) (hp : 0 < p) (hw0 : 0 < w) (hw : w * p = r)
    (h01 : ⟪e0, e2⟫ ≤ 0) (h12 : ⟪e2, e6⟫ ≤ 0) (hc : 0 < ⟪e2, e2⟫)
    (hind : 0 < ⟪e0, e0⟫ * ⟪e6, e6⟫ - ⟪e0, e6⟫ ^ 2)
    (htie : ⟪e2 - e0, e0 + w • e2⟫ = 0) (h30 : ⟪(p - 1) • e0 + e2 + r • e6, e0 + w • e2⟫ = 0)
    (h62 : ⟪e2 - e6, e2 - e0⟫ ≤ 0) :
    0 < ⟪e0, e2 - e6⟫ ∧ ⟪(p - 1) • e0 + e2 + r • e6, e2 - e6⟫ < 0 := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right] at htie h30 h62 ⊢
  rw [real_inner_comm e0 e2, real_inner_comm e0 e6, real_inner_comm e2 e6] at *
  set a := ⟪e0, e0⟫; set b := ⟪e0, e2⟫; set c := ⟪e2, e2⟫; set g := ⟪e0, e6⟫; set k := ⟪e2, e6⟫
  set m := ⟪e6, e6⟫
  have key : r * w * (c - b - k + g) = (p * w ^ 2 + r) * (-b) + r * w * (1 + w) * (-k) := by
    linear_combination w * h30 + (r - w) * htie - a * hw
  have hrw : 0 < r * w := mul_pos (by linarith) hw0
  have t1 : 0 ≤ (p * w ^ 2 + r) * (-b) := mul_nonneg (by positivity) (by linarith)
  have t2 : 0 ≤ r * w * (1 + w) * (-k) := mul_nonneg (by positivity) (by linarith)
  have t0 : r * w * (c - b - k + g) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hrw.le (by linarith)
  have hb : b = 0 := by
    have : (p * w ^ 2 + r) * (-b) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · nlinarith only [sq_nonneg w, hr, h, hp, h01]
    · linarith
  have hk : k = 0 := by
    have : r * w * (1 + w) * (-k) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · nlinarith only [hrw, h, hr, h12]
    · linarith
  have ha : a = w * c := by rw [hb] at htie; linarith
  have hg : r * g = -(r * c) := by
    rw [hb, hk, ha] at h30; linear_combination h30 - c * hw
  have hg' : g = -c := by
    have : r * (g + c) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  refine ⟨by rw [hb, hg']; linarith, ?_⟩
  rw [hb, hk, hg']
  rw [ha, hg'] at hind
  have h1 : c < w * m := by nlinarith only [hc, hind]
  nlinarith only [mul_lt_mul_of_pos_left h1 hp, h01, htie, h30, t0, ha, hg, h1, hr, hp, hb, hw0]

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

/-- **`q = 1`, `z6 <= z3` at `E`: the (e) condition holds.** -/
private theorem q1_e (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hr : 1 < oblX6 x 3) (hq1 : oblX2 x 3 = 1)
    (htie : ⟪x 0, C2E9.bE9 x⟫ = ⟪x 2, C2E9.bE9 x⟫) (h30 : ⟪x 3, C2E9.bE9 x⟫ = ⟪x 0, C2E9.bE9 x⟫)
    (h63 : ⟪x 6, x 2 - x 0⟫ ≤ ⟪x 3, x 2 - x 0⟫) :
    ⟪x 1, x 2 - x 6⟫ < ⟪x 0, x 2 - x 6⟫ ∧ ⟪x 3, x 2 - x 6⟫ ≤ ⟪x 0, x 2 - x 6⟫ := by
  have ho := C2E9.omega3_pos_of_r F hr
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hop := C2E36.omega3_mul_X0 F
  rw [hq1] at hop
  have hw : omega3 x * oblX0 x 3 = oblX6 x 3 := by linarith
  have e36 := C2Up025.z3_sub_z6 F htie
  have h62 : ⟪x 2, x 2 - x 0⟫ ≤ ⟪x 6, x 2 - x 0⟫ := by
    by_contra hn; push Not at hn
    linarith only [mul_pos (by linarith : (0 : ℝ) < oblX6 x 3 - 1) (sub_pos.2 hn), hr, h63,
      e36, hn]
  have hrep := Minimality.Cell2LC.hrep x F 3
  rw [hq1, one_smul] at hrep
  have eD : x 3 - x 0 = (oblX0 x 3 - 1) • (x 0 - x 1) + (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [sub_smul, one_smul, show x 3 - x 0 = (x 3 - x 1) - (x 0 - x 1) by abel, hrep]; abel
  have eE : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  have eW : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
  have hc : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := by
    have hne : x 2 - x 1 ≠ 0 := by
      intro h
      have n := F.neg 1 2 (by decide)
      rw [show x 2 = x 1 from sub_eq_zero.1 h, F.zero 1 1 (by decide)] at n; exact lt_irrefl _ n
    exact real_inner_self_pos.2 hne
  obtain ⟨c1, c2⟩ := q1_alg (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (oblX0 x 3) (oblX6 x 3) (omega3 x) hr hp ho hw
    hO.1 hO.2.2 hc (cs06 F)
    (by rw [← eE, ← eb, inner_sub_left, htie, sub_self])
    (by rw [← eD, ← eb, inner_sub_left, h30, sub_self])
    (by rw [show x 2 - x 1 - (x 6 - x 1) = x 2 - x 6 by abel, ← eE, inner_sub_left]; linarith)
  rw [← eW] at c1 c2
  rw [← eD] at c2
  rw [show x 0 - x 1 = x 0 - x 1 from rfl, inner_sub_left] at c1
  rw [inner_sub_left] at c2
  exact ⟨by linarith, by linarith⟩

/-- `z3 < z6` at `E` for `q < 1` (so (b) needs only `346` down at `E` there). -/
private theorem z3_lt_z6_E_of_q (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 < 1)
    (hpq : 1 < oblX0 x 3 + oblX2 x 3) (htie : ⟪x 0, C2E9.bE9 x⟫ = ⟪x 2, C2E9.bE9 x⟫)
    (h03 : ⟪x 0, C2E9.bE9 x⟫ ≤ ⟪x 3, C2E9.bE9 x⟫) : ⟪x 3, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫ :=
  C2Up025.z3_lt_z6_e F hO hr hq hpq htie h03

/-! ### Assembly -/

/-- **The residual of the `k = 0` corner**: triple tie at `H`, `u = <x3 - x0, x2 - x0> > 0` (A7 `delta + oZ > 0`),
`346` not down at `E = x2 - x0` (A7 `n8.E >= 0`), not (e) (`z1 < z0`, `z3 <= z0` at `x2 - x6`). -/
def C2ResK0R : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), C2Asm.C2Ctx x F s t →
    ⟪F.N 3, C2E9.bE9 x⟫ = 0 → ⟪x 0, C2E9.bE9 x⟫ = ⟪x 2, C2E9.bE9 x⟫ →
    ⟪x 3, C2E9.bE9 x⟫ = ⟪x 0, C2E9.bE9 x⟫ →
    0 < ⟪x 3 - x 0, x 2 - x 0⟫ →
    0 ≤ ⟪F.N 8, x 2 - x 0⟫ →
    ¬ (⟪x 1, x 2 - x 6⟫ < ⟪x 0, x 2 - x 6⟫ ∧ ⟪x 3, x 2 - x 6⟫ ≤ ⟪x 0, x 2 - x 6⟫) →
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
  have hab := C2CrownA.ab_of_boxL1a F hB
  have h61 := C2CrownA.tie_z6_lt F htie h40 hab hz0
  have h43 := C2CrownA.tie_z4_lt_z3 F htie h40 h03 hz0
  obtain ⟨s', t', hs', ht', hq4⟩ := quad_depth F
  have q := hq4 (C2E9.bE9 x)
  have h35 : ⟪x 3, C2E9.bE9 x⟫ < ⟪x 5, C2E9.bE9 x⟫ := by
    by_contra hc; push Not at hc
    linarith only [mul_pos hs' (by linarith : (0 : ℝ) < ⟪x 0, C2E9.bE9 x⟫ - ⟪x 4, C2E9.bE9 x⟫),
      mul_nonneg ht'.le (by linarith : (0 : ℝ) ≤ ⟪x 0, C2E9.bE9 x⟫ - ⟪x 5, C2E9.bE9 x⟫), h30,
      h43, h03, q, hs', ht', hc]
  -- (e)
  by_cases hE : ⟪x 1, x 2 - x 6⟫ < ⟪x 0, x 2 - x 6⟫ ∧ ⟪x 3, x 2 - x 6⟫ ≤ ⟪x 0, x 2 - x 6⟫
  · exact (hLx (e_close F hO hr' hk (by linarith) hE.1 hE.2)).elim
  -- (a)
  rcases lt_or_ge ⟪x 3 - x 0, x 2 - x 0⟫ 0 with hu | hu
  · exact (hLx (a_close F hO hr' hk htie (by linarith) h35 hu)).elim
  rcases hu.lt_or_eq with hu' | hu'
  · -- (b)
    refine hR x F s t C hk htie h30 hu' ?_ hE
    by_contra h8; push Not at h8
    by_cases h36 : ⟪x 3, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫
    · exact hLx (b_close F hO h8 h36 (z5_lt_z3_E F hr' hk htie hu'))
    rcases hq'.lt_or_eq with hq1 | hq1
    · exact h36 (z3_lt_z6_E_of_q F hO hr' hq1 hpq htie h03)
    · exact hE (q1_e F hO hr' hq1 htie h30 (not_lt.1 h36))
  -- (c)
  obtain ⟨-, -, -, -, -, -, -, -, ha', -, -⟩ := id C
  obtain ⟨y40, -, -⟩ := TailK1aClose.yf_obl F 4
  have ha : 1 < oblX0 x 4 := by rw [← y40]; exact ha'
  obtain ⟨c20, c05, c43, c63, c64, c4E⟩ := c_depths F hr' hq' hk htie h30 hu'.symm
  by_cases h40 : ⟪x 4, x 5 - x 0⟫ ≤ ⟪x 0, x 5 - x 0⟫
  · exact (hLx (c_down F hr' hk ha c20 c05 c43 c63 h40 (c64 h40))).elim
  push Not at h40
  by_cases h8 : ⟪F.N 8, x 5 - x 0⟫ ≠ 0 ∨ ⟪F.N 8, (x 0 - x 2) + (x 0 - x 1) + (0 : ℝ) • (x 0 - x 4)⟫ ≠ 0
  · exact (hLx (c_up F hO hr' hk ha htie c20 c63 h40 c4E 0 le_rfl h8)).elim
  · push Not at h8
    refine (hLx (c_up F hO hr' hk ha htie c20 c63 h40 c4E 1 zero_le_one (Or.inr ?_))).elim
    have e := h8.2
    rw [inner_add_right, real_inner_smul_right, zero_mul, add_zero] at e
    rw [inner_add_right, real_inner_smul_right, one_mul, e, zero_add, ← F.hN, F.zero 8 4 (by decide), sub_zero]
    exact (F.neg 8 0 (by decide)).ne

end Minimality.C2K0
