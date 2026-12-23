module

public import Minimality.G10Core5
public import Minimality.Cell3
public import Minimality.K1Switch
public import Minimality.Cell2Up025
public import Minimality.Cell2Corner
public import Minimality.Cell2CrownA
public import Minimality.NoCell24
public import Minimality.TailK1aClose
public import Minimality.ResidueRows

@[expose] public section

/-!
# Cell 2 of `G10DUOpenSym` (`q <= 1 < r`, hence `a > 1`), assembled, with the open corners as named Props

Context `C2Ctx`: the `G10DUOpenSym` hypotheses, Cell 2 (`q <= 1 < r`, `a > 1`), and the two free `gdet` signs
(`gdet x < 0` is `Cell3.cell3_rupert_gen`'s second disjunct, `gdet (x ∘ pi24) >= 0` is `Cell3.piece2`).
All depths `z_i = <x_i, b'>` at `b' = bE9 x`; `k = <N_0345, b'>`.

* `k < 0`: `K1Switch.k1_switch_hl`, with `f <= r` (NoCell row) and `c < r` (new: `c_lt_r_of_k1`, Astra A7
  sec. 1: `c >= r` at the quad-plane view `W0` gives a facet cell `346`).
* `k = 0`: open (`C2ResK0`).
* `k > 0`: `C2E9.e9p0234_fail_r` gives crown A or crown B on the rim `0-2-3-4`.
  * crown A: `z0 > z1` (else `crownA_false_of_z0_nonpos`), so `Cell2TieRes` (`tieRes_of_crownA`, no `c <= r`
    and no `q < 1`); then `C2Up025.cell2_tie_E5` (no `c <= r`) unless `E5Res` fails (`C2ResTieE5`) or `q = 1`
    (`C2ResTieQ1`).
  * crown B: `c <= r` impossible (new: `crownB_false_cle`, Astra A7 sec. 2 `r A - c v = -P U`, no `q < 1`,
    no `z0 > z1`); `c > r ∧ z0 <= z1` by `K1Switch.z4_lt_z3_of_z0_nonpos` except the codim-3 exception
    `z0 = z1, b = q, z6 = z1` (`C2ResBEx`); `c > r ∧ z0 > z1`: `y9 >= 0` impossible (`crownB_false_y9'`, `q <= 1`),
    `y9 < 0` forces `q < 1`, then the `1b` rows close (`crownB_false_1b`), else `C2ResBY9`.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.ChainAssembly Minimality.G10Core5 Minimality.MidAssembly
  Minimality.TailK2Close Minimality.T24.Corner Minimality.FootView126

namespace Minimality.C2Asm

variable {x : Fin 7 → ℝ³}

/-! ### Small facts -/

/-- NoCell rows `b <= q`, `f <= r` in oblique coordinates. -/
theorem nocell_bq_fr (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h : ¬ T24.Z0.FacetCellF F) :
    oblX2 x 4 ≤ oblX2 x 3 ∧ oblX6 x 5 ≤ oblX6 x 3 := by
  obtain ⟨-, -, -, hb, hf, -⟩ := NoCell24.noCellIneqs_frameY F hs ht hx3 h
  have c := NoCell24.coords_of_facts (T24.ResidueRows.facts_of_fac F hs ht hx3)
  simp only [NoCell24.cfgY, NoCell24.Cfg.q, NoCell24.Cfg.r] at hb hf
  obtain ⟨-, y31, y32⟩ := TailK1aClose.yf_obl F 3
  obtain ⟨-, y41, -⟩ := TailK1aClose.yf_obl F 4
  obtain ⟨-, -, y52⟩ := TailK1aClose.yf_obl F 5
  simp only [Yf] at y31 y32 y41 y52
  constructor
  · rw [← y41, ← y31, c.2.1]; exact hb
  · rw [← y52, ← y32, c.2.2]; exact hf

/-- `z6 <= z1` at `b'` under `OB1`. -/
theorem z6_le_z1 (hO : OB1 x) (ho : 0 < omega3 x) : ⟪x 6, C2E9.bE9 x⟫ ≤ ⟪x 1, C2E9.bE9 x⟫ := by
  have e := C2E9.bE9_z6 x
  have a1 : 0 ≤ C2E9.ch02 x := by have := hO.2.1; simp only [C2E9.ch02]; linarith
  have a2 : 0 ≤ C2E9.ch12 x := by have := hO.2.2; simp only [C2E9.ch12]; linarith
  nlinarith [mul_nonneg ho.le a2]

/-- `z0 + ω3 z2 > 0` (frame-relative depths at `b'`; positive definiteness). -/
private theorem pd_b (F : S0xFac 9 s0x_S24 x) (ho : 0 < omega3 x) :
    0 < (⟪x 0, C2E9.bE9 x⟫ - ⟪x 1, C2E9.bE9 x⟫) + omega3 x * (⟪x 2, C2E9.bE9 x⟫ - ⟪x 1, C2E9.bE9 x⟫) := by
  rw [C2E9.bE9_z0, C2E9.bE9_z2]
  have hC := C2E9.c2_gram_pos F
  have hg := C2E9.c2_G00_pos F
  have e : C2E9.cG00 x * (C2E9.cG00 x - omega3 x * C2E9.ch01 x + omega3 x * (omega3 x * C2E9.cG11 x - C2E9.ch01 x)) =
      (C2E9.cG00 x - omega3 x * C2E9.ch01 x) ^ 2 +
        omega3 x ^ 2 * (C2E9.cG00 x * C2E9.cG11 x - C2E9.ch01 x ^ 2) := by ring
  have h1 : 0 < C2E9.cG00 x * (C2E9.cG00 x - omega3 x * C2E9.ch01 x +
      omega3 x * (omega3 x * C2E9.cG11 x - C2E9.ch01 x)) := by
    rw [e]; linarith only [sq_nonneg (C2E9.cG00 x - omega3 x * C2E9.ch01 x), mul_pos (pow_pos ho 2) hC, ho, hC]
  by_contra hn; push Not at hn
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hg.le hn]

/-! ### K1: `c < r` from no facet cell (Astra A7 sec. 1) -/

/-- On the strict K1 corner, `r <= c` gives a facet cell `346` (index 8) at `W0 + ε (x6 - x0)`. -/
theorem c_lt_r_of_k1 (F : S0xFac 9 s0x_S24 x) (hk : ⟪F.N 3, C2E9.bE9 x⟫ < 0)
    (hFC : ¬ T24.Z0.FacetCellF F) : oblX6 x 4 < oblX6 x 3 := by
  by_contra hcr; push Not at hcr
  have T := T24.M4.type24OfFac F
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hD := T24.A1.D45_pos F
  obtain ⟨s, t, hs, ht, hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hr := K1Switch.r_decomp F hdec
  have dq : ∀ u : Fin 9, F.f u (x 3) - F.f u (x 0) =
      s * (F.f u (x 4) - F.f u (x 0)) + t * (F.f u (x 5) - F.f u (x 0)) := fun u => by
    rw [F.hN, F.hN, F.hN, hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hα : 0 < -F.f 3 (x 1) := neg_pos.2 (F.neg 3 1 (by decide))
  have hk' : -F.f 3 (x 1) + omega3 x * (F.f 3 (x 2) - F.f 3 (x 1)) < 0 := by
    rw [← K1Switch.k3_eq F]; exact hk
  have hK7 := K1Switch.alg_K7_pos hα hD hk' (K1Switch.key3 F)
  have s3 : ⟪F.N 3, K1Switch.W0 x⟫ = 0 := by
    rw [K1Switch.inner_W0, F.zero 3 0 (by decide), F.zero 3 4 (by decide), F.zero 3 5 (by decide)]; ring
  have s4 : ⟪F.N 4, K1Switch.W0 x⟫ < 0 := by
    rw [K1Switch.inner_W0, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]
    linarith only [mul_pos hc (neg_pos.2 (F.neg 4 5 (by decide))), hc]
  have s7 : ⟪F.N 7, K1Switch.W0 x⟫ < 0 := by
    have e : ⟪F.N 7, K1Switch.W0 x⟫ = F.f 7 (x 1) *
        ((oblX6 x 4 * (oblX0 x 5 - 1) - oblX6 x 5 * (oblX0 x 4 - 1)) * omega3 x -
          (oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5)) := by
      rw [K1Switch.inner_W0_cap, F.zero 7 2 (by decide), Belt.f7_rel F]; ring
    rw [e]; exact mul_neg_of_neg_of_pos (F.neg 7 1 (by decide)) hK7
  have s8 : 0 ≤ ⟪F.N 8, K1Switch.W0 x⟫ := by
    have d8 := dq 8
    rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at d8
    have e : t * ⟪F.N 8, K1Switch.W0 x⟫ = F.f 8 (x 0) * (oblX6 x 3 - oblX6 x 4) := by
      rw [K1Switch.inner_W0, F.zero 8 4 (by decide), hr]; linear_combination (-oblX6 x 4) * d8
    have n0 := F.neg 8 0 (by decide)
    by_contra h; push Not at h
    linarith only [mul_nonneg (neg_pos.2 n0).le (sub_nonneg.2 hcr), mul_pos ht (neg_pos.2 h), e,
      n0, hcr, ht, h]
  have d6 : ∀ u : Fin 9, ⟪F.N u, x 6 - x 0⟫ = F.f u (x 6) - F.f u (x 0) := fun u => (F.hN u _ _).symm
  obtain ⟨w, hw⟩ := K1Switch.exists_cellAt_tilt F {8} {3, 4, 7} (K1Switch.W0 x) (x 6 - x 0)
    (fun u hu => by
      have : u = 8 := by simpa using hu
      subst this
      rcases s8.lt_or_eq with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h.symm, ?_⟩
        rw [d6, F.zero 8 6 (by decide)]; linarith [F.neg 8 0 (by decide)])
    (fun u hu => by
      have : u = 3 ∨ u = 4 ∨ u = 7 := by simpa using hu
      rcases this with rfl | rfl | rfl
      · refine Or.inr ⟨by rw [s3]; simp, ?_⟩
        rw [d6, F.zero 3 0 (by decide)]; linarith [F.neg 3 6 (by decide)]
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith))
  apply hFC
  have hnb : T24.Z0.nb 8 = {3, 4, 7} := by decide
  exact ⟨8, w, hw.1 8 (by simp), fun u hu => hw.2 u (by rw [hnb] at hu; exact hu)⟩

/-! ### Crown B -/

/-- Algebraic core of `crownB_false_cle` (`f1, f2, f6` = facet-`0345` values at `x1, x2, x6`). -/
private theorem cle_core {p q r a b c f1 f2 f6 Z0 Z2 Z6 o : ℝ}
    (e3 : 0 = f1 + p * (0 - f1) + q * (f2 - f1) + r * (f6 - f1))
    (e4 : 0 = f1 + a * (0 - f1) + b * (f2 - f1) + c * (f6 - f1))
    (hf1 : f1 < 0) (hf2 : f2 < 0) (ho : 0 < o) (hk : 0 ≤ -f1 + o * (f2 - f1)) (hpd : 0 < Z0 + o * Z2)
    (hP : 0 < c * q - b * r) (hc : 0 < c) (hcr : c ≤ r)
    (h02 : Z0 ≤ Z2) (h04 : Z0 ≤ a * Z0 + b * Z2 + c * Z6)
    (h34 : p * Z0 + q * Z2 + r * Z6 ≤ a * Z0 + b * Z2 + c * Z6) : False := by
  have key : (-f1) * (r * (a * Z0 + b * Z2 + c * Z6 - Z0) - c * (p * Z0 + q * Z2 + r * Z6 - Z0)) =
      -(c * q - b * r) * ((-f1) * Z2 - (f2 - f1) * Z0) := by
    linear_combination (-(r * Z0)) * e4 + (c * Z0) * e3
  have hL : 0 ≤ r * (a * Z0 + b * Z2 + c * Z6 - Z0) - c * (p * Z0 + q * Z2 + r * Z6 - Z0) := by
    linarith only [mul_nonneg (sub_nonneg.2 hcr) (sub_nonneg.2 h04),
      mul_nonneg hc.le (sub_nonneg.2 h34), hcr, h04, hc, h34]
  have hU : 0 < (-f1) * Z2 - (f2 - f1) * Z0 := by
    rcases lt_or_ge 0 Z0 with hz | hz
    · have e : (-f1) * Z2 - (f2 - f1) * Z0 = (-f1) * (Z2 - Z0) + (-f2) * Z0 := by ring
      rw [e]; linarith only [mul_nonneg (neg_pos.2 hf1).le (sub_nonneg.2 h02), mul_pos (neg_pos.2 hf2) hz, hf1, h02, hf2, hz]
    · have e : o * ((-f1) * Z2 - (f2 - f1) * Z0) = (-f1) * (Z0 + o * Z2) - (-f1 + o * (f2 - f1)) * Z0 := by
        ring
      have : 0 < o * ((-f1) * Z2 - (f2 - f1) * Z0) := by
        rw [e]; linarith only [mul_pos (neg_pos.2 hf1) hpd, mul_nonneg hk (neg_nonneg.2 hz), hf1, hpd, hk, hz]
      by_contra hn; push Not at hn
      linarith only [mul_nonpos_of_nonneg_of_nonpos ho.le hn, this, ho, hn]
  have h1 := mul_nonneg (neg_pos.2 hf1).le hL
  rw [key] at h1
  linarith only [mul_pos hP hU, h1, hP, hU]

/-- **Crown B is impossible when `c <= r`** (Astra A7 sec. 2: `r A - c v = -P U`, `P = c q - b r > 0`,
`U > 0`); needs only `ω3 > 0` and `k >= 0` (no `q < 1`, no `z0 > z1`, no OB1). -/
theorem crownB_false_cle (F : S0xFac 9 s0x_S24 x) (ho : 0 < omega3 x) (hk : 0 ≤ ⟪F.N 3, C2E9.bE9 x⟫)
    (hcr : oblX6 x 4 ≤ oblX6 x 3) :
    ¬ (⟪x 0, C2E9.bE9 x⟫ ≤ ⟪x 2, C2E9.bE9 x⟫ ∧ ⟪x 0, C2E9.bE9 x⟫ ≤ ⟪x 4, C2E9.bE9 x⟫ ∧
      ⟪x 3, C2E9.bE9 x⟫ ≤ ⟪x 2, C2E9.bE9 x⟫ ∧ ⟪x 3, C2E9.bE9 x⟫ ≤ ⟪x 4, C2E9.bE9 x⟫) := by
  rintro ⟨h02, h04, -, h34⟩
  have T := T24.M4.type24OfFac F
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have e3 := T24.M4.fac_eval F 3 3
  have e4 := T24.M4.fac_eval F 3 4
  rw [F.zero 3 3 (by decide), F.zero 3 0 (by decide)] at e3
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e4
  have hk' := K1Switch.k3_eq F
  have d3 := C2E9.depth_rel F (C2E9.bE9 x) 3
  have d4 := C2E9.depth_rel F (C2E9.bE9 x) 4
  exact cle_core (Z0 := ⟪x 0, C2E9.bE9 x⟫ - ⟪x 1, C2E9.bE9 x⟫) (Z2 := ⟪x 2, C2E9.bE9 x⟫ - ⟪x 1, C2E9.bE9 x⟫)
    (Z6 := ⟪x 6, C2E9.bE9 x⟫ - ⟪x 1, C2E9.bE9 x⟫) e3 e4 (F.neg 3 1 (by decide)) (F.neg 3 2 (by decide)) ho (by rw [← hk']; exact hk)
    (pd_b F ho) (Minimality.VV03.t_pos F) hc hcr (by linarith only [h02, h04, d4, h34, d3]) (by linarith only [h02, h04, d4, h34, d3]) (by linarith only [h02, h04, d4, h34, d3])

/-- `crownB_false_y9` with `q <= 1` (the proof only needs `c (1 - q) + b r > 0`). -/
theorem crownB_false_y9' (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 ≤ 1)
    (hy : 0 ≤ oblX6 x 3 * (1 - oblX2 x 4) - oblX6 x 4 * (1 - oblX2 x 3))
    (hz0 : 0 < ⟪x 0, C2E9.bE9 x⟫ - ⟪x 1, C2E9.bE9 x⟫) :
    ¬ (⟪x 0, C2E9.bE9 x⟫ ≤ ⟪x 2, C2E9.bE9 x⟫ ∧ ⟪x 0, C2E9.bE9 x⟫ ≤ ⟪x 4, C2E9.bE9 x⟫ ∧
      ⟪x 3, C2E9.bE9 x⟫ ≤ ⟪x 2, C2E9.bE9 x⟫ ∧ ⟪x 3, C2E9.bE9 x⟫ ≤ ⟪x 4, C2E9.bE9 x⟫) := by
  rintro ⟨-, h04, h32, h34⟩
  have T := Minimality.T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hr : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hv := Minimality.VV03.v0_pos F
  have ht := Minimality.VV03.t_pos F
  have hcop := Minimality.VV03.cop F
  unfold Minimality.VV03.v0 at hv
  unfold Minimality.VV03.v0 Minimality.VV03.vy at hcop
  have hK := C2E9.K_neg F
  have hM : oblX6 x 3 * (oblX0 x 4 + oblX2 x 4 - 1) - oblX6 x 4 * (oblX0 x 3 + oblX2 x 3 - 1) < 0 := by
    have e := C2E9.algM _ _ _ _ _ _ _ _ _ hcop
    by_contra hn; push Not at hn
    linarith only [mul_nonneg hv.le hn, mul_neg_of_pos_of_neg ht hK, e, hv, hn, ht, hK]
  have d3 := C2E9.depth_rel F (C2E9.bE9 x) 3
  have d4 := C2E9.depth_rel F (C2E9.bE9 x) 4
  have id := C2E9.crownB_identity (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
    (⟪x 0, C2E9.bE9 x⟫ - ⟪x 1, C2E9.bE9 x⟫) (⟪x 2, C2E9.bE9 x⟫ - ⟪x 1, C2E9.bE9 x⟫)
    (⟪x 3, C2E9.bE9 x⟫ - ⟪x 1, C2E9.bE9 x⟫)
    (⟪x 4, C2E9.bE9 x⟫ - ⟪x 1, C2E9.bE9 x⟫) (⟪x 6, C2E9.bE9 x⟫ - ⟪x 1, C2E9.bE9 x⟫) d3 d4
  have y3 : 0 < oblX6 x 4 * oblX2 x 3 - oblX2 x 4 * oblX6 x 3 := ht
  have y4 : 0 < oblX6 x 4 * (1 - oblX2 x 3) + oblX2 x 4 * oblX6 x 3 := by
    linarith only [mul_nonneg hc.le (sub_nonneg.2 hq), mul_pos hb hr, hc, hq, hb, hr]
  have s1 := mul_nonneg y3.le (sub_nonneg.2 h32)
  have s2 := mul_nonneg y4.le (sub_nonneg.2 h34)
  have s3 := mul_nonneg hy (sub_nonneg.2 h04)
  have s4 := mul_neg_of_neg_of_pos hM hz0
  linarith only [id, s1, s2, s3, s4]

/-! ### Crown A -/

/-- `cell2_residual` from crown A directly (no `q < 1`, no `c <= r`). -/
theorem tieRes_of_crownA (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (hr : 1 < oblX6 x 3)
    (k3 : 0 < ⟪F.N 3, C2E9.bE9 x⟫) (hB : BoxL1a x F)
    (hA : ⟪x 2, C2E9.bE9 x⟫ ≤ ⟪x 0, C2E9.bE9 x⟫ ∧ ⟪x 2, C2E9.bE9 x⟫ ≤ ⟪x 3, C2E9.bE9 x⟫ ∧
      ⟪x 4, C2E9.bE9 x⟫ ≤ ⟪x 0, C2E9.bE9 x⟫ ∧ ⟪x 4, C2E9.bE9 x⟫ ≤ ⟪x 3, C2E9.bE9 x⟫)
    (hz0 : 0 < ⟪x 0, C2E9.bE9 x⟫ - ⟪x 1, C2E9.bE9 x⟫) : C2CrownA.Cell2TieRes x := by
  have h7 := hB.1.2
  have hab := C2CrownA.ab_of_boxL1a F hB
  have htie := le_antisymm ((C2CrownA.n7_V012_nonpos_iff F).1 h7) hA.1
  have h03 : ⟪x 0, C2E9.bE9 x⟫ ≤ ⟪x 3, C2E9.bE9 x⟫ := htie ▸ hA.2.1
  have h43 := C2CrownA.tie_z4_lt_z3 F htie hA.2.2.1 h03 hz0
  refine ⟨htie, C2CrownA.tie_z6_lt F htie hA.2.2.1 hab hz0, ?_, hA.2.2.1, h03, h43⟩
  by_contra hc
  exact hL (C2CrownA.tie_lexAny F hr k3 htie h43 (not_le.1 hc))

/-! ### The context and the named residue -/

/-- The Cell-2 context: `G10DUOpenSym`'s hypotheses, Cell 2 with `a > 1`, and the free `gdet` signs. -/
def C2Ctx (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  CoreRestDomain x F s t ∧ ¬ Minimality.T24.Z0.FacetCellF (sym24 F) ∧ BoxL1a x F ∧ BoxR1a x F ∧
    (LC126Fail x F ∨ LC126Tie x F) ∧ G10DULeafAnte x F ∧
    Yf x 3 1 ≤ 1 ∧ 1 < Yf x 3 2 ∧ 1 < Yf x 4 0 ∧ 0 ≤ gdet x ∧ gdet (x ∘ pi24) < 0

/-- Crown A at `b'` (rim `0-2-3-4`, `x2, x4` low). -/
def CrownA (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 2, C2E9.bE9 x⟫ ≤ ⟪x 0, C2E9.bE9 x⟫ ∧ ⟪x 2, C2E9.bE9 x⟫ ≤ ⟪x 3, C2E9.bE9 x⟫ ∧
    ⟪x 4, C2E9.bE9 x⟫ ≤ ⟪x 0, C2E9.bE9 x⟫ ∧ ⟪x 4, C2E9.bE9 x⟫ ≤ ⟪x 3, C2E9.bE9 x⟫

/-- Crown B at `b'` (rim `0-2-3-4`, `x0, x3` low). -/
def CrownB (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 0, C2E9.bE9 x⟫ ≤ ⟪x 2, C2E9.bE9 x⟫ ∧ ⟪x 0, C2E9.bE9 x⟫ ≤ ⟪x 4, C2E9.bE9 x⟫ ∧
    ⟪x 3, C2E9.bE9 x⟫ ≤ ⟪x 2, C2E9.bE9 x⟫ ∧ ⟪x 3, C2E9.bE9 x⟫ ≤ ⟪x 4, C2E9.bE9 x⟫

/-- Open corner 1: the boundary `k = <N_0345, b'> = 0`. -/
def C2ResK0 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), C2Ctx x F s t →
    ⟪F.N 3, C2E9.bE9 x⟫ = 0 → IsRupert (univ.image x)

/-- Open corner 2: the tie slice at `q = 1`. -/
def C2ResTieQ1 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), C2Ctx x F s t →
    0 < ⟪F.N 3, C2E9.bE9 x⟫ → C2CrownA.Cell2TieRes x → oblX2 x 3 = 1 → IsRupert (univ.image x)

/-- Open corner 3: the tie slice at `q < 1` with `E5Res` false. -/
def C2ResTieE5 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), C2Ctx x F s t →
    0 < ⟪F.N 3, C2E9.bE9 x⟫ → C2CrownA.Cell2TieRes x → oblX2 x 3 < 1 → ¬ C2Up025.E5Res x F →
    IsRupert (univ.image x)

/-- Open corner 4: crown B, `c > r`, the codim-3 exception `z0 = z1, b = q, z6 = z1` (Astra A7 (2)). -/
def C2ResBEx : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), C2Ctx x F s t →
    0 < ⟪F.N 3, C2E9.bE9 x⟫ → CrownB x → oblX6 x 3 < oblX6 x 4 →
    ⟪x 0, C2E9.bE9 x⟫ = ⟪x 1, C2E9.bE9 x⟫ → oblX2 x 4 = oblX2 x 3 →
    ⟪x 6, C2E9.bE9 x⟫ = ⟪x 1, C2E9.bE9 x⟫ → IsRupert (univ.image x)

/-- Open corner 5: crown B, `c > r`, `z0 > z1`, `y9 < 0`, not the `1b` rows. -/
def C2ResBY9 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), C2Ctx x F s t →
    0 < ⟪F.N 3, C2E9.bE9 x⟫ → CrownB x → oblX6 x 3 < oblX6 x 4 →
    ⟪x 1, C2E9.bE9 x⟫ < ⟪x 0, C2E9.bE9 x⟫ →
    oblX6 x 3 * (1 - oblX2 x 4) - oblX6 x 4 * (1 - oblX2 x 3) < 0 →
    ¬ (oblX2 x 4 < oblX2 x 3 ∧ oblX0 x 4 * (1 - oblX2 x 3) < oblX0 x 3 * (1 - oblX2 x 4)) →
    IsRupert (univ.image x)

/-- **The Cell-2 residue**: the five open corners. -/
def Cell2Residue : Prop := C2ResK0 ∧ C2ResTieQ1 ∧ C2ResTieE5 ∧ C2ResBEx ∧ C2ResBY9

/-! ### Assembly -/

private theorem cell2_ctx (hRes : Cell2Residue) {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (C : C2Ctx x F s t) :
    IsRupert (univ.image x) := by
  obtain ⟨hCR, -, hB, -, -, -, hq, hr, -, -, -⟩ := id C
  obtain ⟨y30, y31, y32⟩ := TailK1aClose.yf_obl F 3
  have hq' : oblX2 x 3 ≤ 1 := by rw [← y31]; exact hq
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact hr
  have hpq : 1 < oblX0 x 3 + oblX2 x 3 := by rw [← y30, ← y31]; exact hB.2.2
  have hH := hCR.2.1
  have hLx : ¬ Gen.LexAny F := hH.1.2.2.2.1
  have hFCF : ¬ T24.Z0.FacetCellF F := hH.1.2.1
  have hO : OB1 x := hCR.1
  have ho := C2E9.omega3_pos_of_r F hr'
  obtain ⟨hbq, hfr⟩ := nocell_bq_fr F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1 hFCF
  rcases lt_trichotomy ⟪F.N 3, C2E9.bE9 x⟫ 0 with hk | hk | hk
  · exact (K1Switch.k1_switch_hl F hH.1 hr' hk hfr (c_lt_r_of_k1 F hk hFCF)).elim
  · exact hRes.1 x F s t C hk
  rcases C2E9.e9p0234_fail_r F hLx hr' hk with hA | hBc
  · -- crown A
    have hz0 : 0 < ⟪x 0, C2E9.bE9 x⟫ - ⟪x 1, C2E9.bE9 x⟫ := by
      by_contra hz; push Not at hz
      exact C2E9.crownA_false_of_z0_nonpos F ho hz hA.1
    have hres := tieRes_of_crownA F hLx hr' hk hB hA hz0
    rcases hq'.lt_or_eq with hq1 | hq1
    · by_cases hE : C2Up025.E5Res x F
      · exact (hLx (C2Up025.cell2_tie_E5 F hO hres hr' hq1 hpq hE)).elim
      · exact hRes.2.2.1 x F s t C hk hres hq1 hE
    · exact hRes.2.1 x F s t C hk hres hq1
  · -- crown B
    rcases le_or_gt (oblX6 x 4) (oblX6 x 3) with hcr | hcr
    · exact (crownB_false_cle F ho hk.le hcr hBc).elim
    have hz6 := z6_le_z1 hO ho
    by_cases hz0 : ⟪x 0, C2E9.bE9 x⟫ ≤ ⟪x 1, C2E9.bE9 x⟫
    · by_cases hcase : ⟪x 0, C2E9.bE9 x⟫ < ⟪x 1, C2E9.bE9 x⟫ ∨ oblX2 x 4 < oblX2 x 3 ∨
          ⟪x 6, C2E9.bE9 x⟫ < ⟪x 1, C2E9.bE9 x⟫
      · have := K1Switch.z4_lt_z3_of_z0_nonpos F ho hbq hcr hz0 hz6 hcase
        linarith [hBc.2.2.2]
      · push Not at hcase
        obtain ⟨h1, h2, h3⟩ := hcase
        exact hRes.2.2.2.1 x F s t C hk hBc hcr (le_antisymm hz0 h1) (le_antisymm hbq h2)
          (le_antisymm hz6 h3)
    · push Not at hz0
      have hz0' : 0 < ⟪x 0, C2E9.bE9 x⟫ - ⟪x 1, C2E9.bE9 x⟫ := by linarith
      by_cases hy : 0 ≤ oblX6 x 3 * (1 - oblX2 x 4) - oblX6 x 4 * (1 - oblX2 x 3)
      · exact (crownB_false_y9' F hq' hy hz0' hBc).elim
      push Not at hy
      have hq1 : oblX2 x 3 < 1 := by
        rcases hq'.lt_or_eq with h | h
        · exact h
        · exfalso
          rw [h] at hy hbq
          linarith only [mul_nonneg (by linarith : (0 : ℝ) ≤ oblX6 x 3) (sub_nonneg.2 hbq),
            hr, y32, hy, hbq]
      by_cases h1b : oblX2 x 4 < oblX2 x 3 ∧ oblX0 x 4 * (1 - oblX2 x 3) < oblX0 x 3 * (1 - oblX2 x 4)
      · exact (C2E9.crownB_false_1b F hy.le h1b.1 hq1 h1b.2 hz0' (sub_nonpos.2 hz6) hBc).elim
      · exact hRes.2.2.2.2 x F s t C hk hBc hcr hz0 hy h1b

/-- **Cell 2 of `G10DUOpenSym`, modulo `Cell2Residue`.** -/
theorem cell2_rupert_mod (hRes : Cell2Residue) :
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      CoreRestDomain x F s t → ¬ Minimality.T24.Z0.FacetCellF (sym24 F) → BoxL1a x F → BoxR1a x F →
      (LC126Fail x F ∨ LC126Tie x F) → G10DULeafAnte x F →
      (Yf x 3 1 ≤ 1 ∨ 1 < Yf x 5 0) → (Yf x 3 2 ≤ 1 ∨ 1 < Yf x 4 0) →
      Yf x 3 1 ≤ 1 → 1 < Yf x 3 2 → IsRupert (univ.image x) := by
  intro x F s t hCR hFC hL hR h126 hd _ h2 hq hr
  have ha : 1 < Yf x 4 0 := h2.resolve_left (not_le.2 hr)
  by_cases hT : gdet x < 0
  · exact Cell3.cell3_rupert_gen hCR (Or.inr ⟨hT, hr⟩)
  by_cases hT' : gdet (x ∘ pi24) < 0
  · exact cell2_ctx hRes ⟨hCR, hFC, hL, hR, h126, hd, hq, hr, ha, not_lt.1 hT, hT'⟩
  · exact Cell3.piece2 hCR hr (not_lt.1 hT')

end Minimality.C2Asm
