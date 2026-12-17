module

public import Minimality.A11
public import Minimality.O38Pencil
public import Minimality.B17S5
public import Minimality.A34

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.CoverOB1 Minimality.B17Bridge Minimality.O38Pencil

namespace Minimality.A38

variable {x : Fin 7 → ℝ³}

theorem vol3_self' (a b : ℝ³) : vol3 a b a = 0 := by
  simp only [vol3]; ring

/-! ## (A) the rim `0625` closer (A38 sec. 2) -/

def rimM0625 : ZMod 4 → Fin 7 := ![0, 6, 2, 5]
theorem rimM0625_inj : Function.Injective rimM0625 := by decide
theorem rimM0625_cyc : S0xCycUD s0x_S24 rimM0625 {3, 4, 6, 7, 8} {0, 1, 2, 5} := by decide +kernel

/-- generic closer on `0625` (up `3,4,6,7,8`, down `0,1,2,5`). -/
theorem rimM0625_closer (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (hU : ∀ t ∈ ({3, 4, 6, 7, 8} : Finset (Fin 9)), LexPos3 ⟪F.N t, b⟫ ⟪F.N t, d⟫ ⟪F.N t, e⟫)
    (hD : ∀ t ∈ ({0, 1, 2, 5} : Finset (Fin 9)), LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, d⟫) (-⟪F.N t, e⟫))
    (prs : List (ℕ × ℕ)) (h : ∀ p ∈ prs, LL x b d e (rimM0625 (p.1 : ℕ)) (rimM0625 (p.2 : ℕ)))
    (hok : pairsRU 4 prs = true) : Gen.LexAny F :=
  gen_closer F rimM0625 (by norm_num) rimM0625_inj _ _ rimM0625_cyc b d e hU hD prs h hok

/-- (6): `b4 > 0` branch: `0 < 5 < 2` at `M` (strict depths). -/
theorem close6 (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (hU : ∀ t ∈ ({3, 4, 6, 7, 8} : Finset (Fin 9)), LexPos3 ⟪F.N t, b⟫ ⟪F.N t, d⟫ ⟪F.N t, e⟫)
    (hD : ∀ t ∈ ({0, 1, 2, 5} : Finset (Fin 9)), LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, d⟫) (-⟪F.N t, e⟫))
    (h05 : ⟪x 0, b⟫ < ⟪x 5, b⟫) (h52 : ⟪x 5, b⟫ < ⟪x 2, b⟫) : Gen.LexAny F := by
  refine rimM0625_closer F b d e hU hD [(0, 3), (3, 2)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact ll_of_lt h05
  · exact ll_of_lt h52

/-- (7): `5 < 0 < 6` at `M`. -/
theorem close7 (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (hU : ∀ t ∈ ({3, 4, 6, 7, 8} : Finset (Fin 9)), LexPos3 ⟪F.N t, b⟫ ⟪F.N t, d⟫ ⟪F.N t, e⟫)
    (hD : ∀ t ∈ ({0, 1, 2, 5} : Finset (Fin 9)), LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, d⟫) (-⟪F.N t, e⟫))
    (h50 : ⟪x 5, b⟫ < ⟪x 0, b⟫) (h06 : ⟪x 0, b⟫ < ⟪x 6, b⟫) : Gen.LexAny F := by
  refine rimM0625_closer F b d e hU hD [(3, 0), (0, 1)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact ll_of_lt h50
  · exact ll_of_lt h06

/-! ## (B) section 2c: `q < 1`, `t >= 1` is impossible -/

section common
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem coords_comb' (hCR : CoreRestDomain x F s t) :
    Yf x 3 0 = 1 + s * (Yf x 4 0 - 1) + t * (Yf x 5 0 - 1) ∧
    Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 ∧
    Yf x 3 2 = s * Yf x 4 2 + t * Yf x 5 2 := by
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have h : x 3 = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0) := by
    calc x 3 = x 0 + (x 3 - x 0) := by abel
      _ = _ := by rw [hx3]; abel
  obtain ⟨m0, m2⟩ := Minimality.AxM.lemM F hs ht hx3
  have m6 := Minimality.Type24.oblX6_comb h
  have o6 : oblX6 x 0 = 0 := by unfold oblX6; rw [vol3_self']; simp
  rw [o6] at m6
  obtain ⟨a3, a4, a5⟩ := (yf_obl F 3)
  obtain ⟨b3, b4, b5⟩ := (yf_obl F 4)
  obtain ⟨c3, c4, c5⟩ := (yf_obl F 5)
  refine ⟨?_, ?_, ?_⟩
  · rw [a3, b3, c3]; linarith
  · rw [a4, b4, c4]; exact m2
  · rw [a5, b5, c5]; linarith

theorem mirror_cut' (hCR : CoreRestDomain x F s t) (hr : 1 < Yf x 3 2) (hq : Yf x 3 1 < 1) :
    0 ≤ Yf x 5 0 * (1 - Yf x 3 1) - Yf x 3 0 * (1 - Yf x 5 1) := by
  have hR := Minimality.G10DUWire.notRupert_of_coreRest hCR
  have hm := Minimality.G13Assembly2.coreRest_mirror hCR hR
  obtain ⟨a3, b3, c3⟩ := Minimality.G13Q.yf_pi24_swapQ F 3 3 rfl
  obtain ⟨a4, b4, c4⟩ := Minimality.G13Q.yf_pi24_swapQ F 4 5 rfl
  have hr' : 1 < Yf (x ∘ Minimality.T24.Sym.pi24) 3 1 := by rw [b3]; exact hr
  have hq' : Yf (x ∘ Minimality.T24.Sym.pi24) 3 2 < 1 := by rw [c3]; exact hq
  have := (Minimality.A8.tail_cuts hm hr' hq').1
  rw [a4, c3, a3, c4] at this
  exact this

theorem rd_pf_yf' : 0 < Yf x 3 2 * Yf x 5 0 - Yf x 3 0 * Yf x 5 2 := by
  have := rd_pf_pos F
  rw [(yf_obl F 3).1, (yf_obl F 3).2.2, (yf_obl F 5).1, (yf_obl F 5).2.2]; exact this

/-- `K >= 0` on `q < 1` (A38 2c). -/
theorem K_nonneg' (hCR : CoreRestDomain x F s t) (hr : 1 < Yf x 3 2) (hq : Yf x 3 1 < 1) :
    0 ≤ Kc F := by
  obtain ⟨e1, e2⟩ := Kc_eqs F
  have hm := mirror_cut' F hCR hr hq
  have hrd := rd_pf_yf' F
  by_contra hK; push Not at hK
  have key : (Yf x 3 2 * Yf x 5 0 - Yf x 3 0 * Yf x 5 2) * Kc F =
      Yf x 5 0 * (1 - Yf x 3 1) - Yf x 3 0 * (1 - Yf x 5 1) := by
    linear_combination Yf x 5 0 * e1 - Yf x 3 0 * e2
  nlinarith [mul_neg_of_pos_of_neg hrd hK]

theorem L_lt_one : Lc F < 1 := by
  have h6 := c6_pos F
  have h0 := F.neg 6 0 (by decide)
  unfold Lc
  rw [div_lt_one h6]; linarith

/-- (2c) `q < 1`, `t >= 1` is impossible on `C2Ctx`. -/
theorem q_lt1_t_ge1 (C : C2Asm.C2Ctx x F s t) (hq : Yf x 3 1 < 1) (ht1 : 1 ≤ t) : False := by
  obtain ⟨hCR, hFC, -, -, -, -, -, hr, ha, -, -⟩ := C
  have hs : 0 < s := hCR.2.2.2.2.1
  obtain ⟨-, hfr⟩ := C2Asm.nocell_bq_fr F hs hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1 hCR.2.1.1.2.1
  obtain ⟨-, -, y32⟩ := yf_obl F 3
  obtain ⟨-, -, y52⟩ := yf_obl F 5
  have hfr' : Yf x 5 2 ≤ Yf x 3 2 := by rw [y32, y52]; exact hfr
  obtain ⟨c0, c1, c2⟩ := coords_comb' F hCR
  obtain ⟨-, hb, hc⟩ := yf_pos' F 4 (by decide)
  obtain ⟨-, he, -⟩ := yf_pos' F 5 (by decide)
  have hK := K_nonneg' F hCR hr hq
  obtain ⟨e1, e2⟩ := Kc_eqs F
  have hrd := rd_pf_yf' F
  have hL1 := L_lt_one F
  have hqe : Yf x 5 1 < Yf x 3 1 := by nlinarith [mul_pos hs hb]
  have hL : 0 < Lc F := by
    have key : (Yf x 3 2 * Yf x 5 0 - Yf x 3 0 * Yf x 5 2) * Lc F =
        Yf x 3 2 * (1 - Yf x 5 1) - Yf x 5 2 * (1 - Yf x 3 1) := by
      linear_combination Yf x 3 2 * e2 - Yf x 5 2 * e1
    have h3 : 0 < Yf x 3 2 * (1 - Yf x 5 1) - Yf x 5 2 * (1 - Yf x 3 1) := by
      have hr0 : 0 < Yf x 3 2 := by linarith
      nlinarith [mul_pos hr0 (sub_pos.2 hqe), mul_nonneg (sub_nonneg.2 hfr') (sub_pos.2 hq).le]
    by_contra hL0; push Not at hL0
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hrd.le hL0]
  have n6 : s * ((Yf x 4 0 - 1) * Lc F + Yf x 4 1 + Yf x 4 2 * Kc F) = (1 - t) * (1 - Lc F) := by
    linear_combination e1 - t * e2 - Lc F * c0 - Kc F * c2 - c1
  have : 0 < s * ((Yf x 4 0 - 1) * Lc F + Yf x 4 1 + Yf x 4 2 * Kc F) := by
    apply mul_pos hs
    nlinarith [mul_pos (sub_pos.2 ha) hL, mul_nonneg hc.le hK]
  nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_pos.2 hL1).le]

end common

/-! ## (C) the residue `FEnd` and the reduction -/

/-- A38 3a (the rows derived here): `q = 1`, `t >= 1`, `e < 1`, `N.P = 0` (`b3 = b2`), `L > 0 > K`, `L = -w K`. -/
def FEnd (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  Yf x 3 1 = 1 ∧ 1 ≤ t ∧ Yf x 5 1 < 1 ∧ ⟪x 5 - x 0, x 3 - x 2⟫ = 0 ∧
    Kc F < 0 ∧ 0 < Lc F ∧ Lc F = -(omega3 x) * Kc F

/-- the `t < 1` part of leaf f (A38 sec. 1a + 2: hand proof, NOT formalized here). -/
def TLt1Closed : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), C2Asm.C2Ctx x F s t →
    0 < ⟪F.N 3, C2E9.bE9 x⟫ → C2CrownA.Cell2TieRes x → t < 1 → False

def FEndEmpty : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), C2Asm.C2Ctx x F s t →
    0 < ⟪F.N 3, C2E9.bE9 x⟫ → C2CrownA.Cell2TieRes x → FEnd x F t → False

section red
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem fend_of (C : C2Asm.C2Ctx x F s t) (hq1 : Yf x 3 1 = 1)
    (ht1 : 1 ≤ t) : FEnd x F t := by
  obtain ⟨hCR, -, -, -, -, -, -, hr, ha, -, -⟩ := C
  have hs : 0 < s := hCR.2.2.2.2.1
  obtain ⟨c0, c1, c2⟩ := coords_comb' F hCR
  obtain ⟨-, hb, -⟩ := yf_pos' F 4 (by decide)
  obtain ⟨-, he, -⟩ := yf_pos' F 5 (by decide)
  have he1 : Yf x 5 1 < 1 := by nlinarith [mul_pos hs hb]
  -- the tie-04 equality at the mirror (as in `A11.z6_lt_z2_e_q1'`)
  have hq : oblX2 x 3 = 1 := by rw [← (yf_obl F 3).2.1]; exact hq1
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  have hC' := ChainTails3.cbarIn_of_coreRestDomain hCR'
  have hL' : ¬ Gen.LexAny (sym24 F) := hCR'.2.1.1.2.2.2.1
  have hc3' : oblX6 (x ∘ pi24) 3 = 1 := by
    obtain ⟨-, y31, -⟩ := TailK1aClose.yf_obl F 3
    obtain ⟨-, -, y32'⟩ := TailK1aClose.yf_obl (sym24 F) 3
    rw [← y32', (G13Q.yf_pi24_swapQ F 3 3 rfl).2.2, y31, hq]
  have h16 := TailFacetTieWeak.h16_of_ob1 (sym24 F) hCR'.1 hc3'
  have h04 : ⟪x 0, x 3 - x 2⟫ = ⟪x 5, x 3 - x 2⟫ := by
    by_contra hne
    exact hL' (TailFacetTieWeak.c3eq1_closed_weak (sym24 F) hC' hc3' h16 (fun h => hne h.1))
  have hNP : ⟪x 5 - x 0, x 3 - x 2⟫ = 0 := by rw [inner_sub_left]; linarith
  -- K, L
  obtain ⟨e1, e2⟩ := Kc_eqs F
  have hwp := w_mul_p F
  have hrd := rd_pf_yf' F
  have hp := p_pos F
  have hw := w_pos hCR
  have hL1 := L_lt_one F
  have hKL : Lc F = -(omega3 x) * Kc F := by
    have hr' : Yf x 3 2 = omega3 x * Yf x 3 0 := by linarith
    have : Yf x 3 0 * (Lc F + omega3 x * Kc F) = 0 := by
      linear_combination e1 - Kc F * hr' - hq1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · linarith
  have hK : Kc F < 0 := by
    have hr' : Yf x 3 2 = omega3 x * Yf x 3 0 := by linarith
    have key : (Yf x 3 2 * Yf x 5 0 - Yf x 3 0 * Yf x 5 2) * Kc F =
        Yf x 5 0 * (1 - Yf x 3 1) - Yf x 3 0 * (1 - Yf x 5 1) := by
      linear_combination Yf x 5 0 * e1 - Yf x 3 0 * e2
    rw [hq1] at key
    by_contra hK0; push Not at hK0
    nlinarith [mul_nonneg hrd.le hK0, mul_pos hp (sub_pos.2 he1)]
  refine ⟨hq1, ht1, he1, hNP, hK, ?_, hKL⟩
  rw [hKL]; nlinarith [mul_pos hw (neg_pos.2 hK)]

end red

/-- **Reduction of leaf f** (A38): modulo the hand-proved `t < 1` closure and the emptiness of `FEnd`,
`C2ResTie` holds.  The `q < 1`, `t >= 1` part is proved here (`q_lt1_t_ge1`). -/
theorem c2ResTie_of (hT : TLt1Closed) (hF : FEndEmpty) : A11.C2ResTie := by
  intro x F s t C hk hres
  exfalso
  have hq : Yf x 3 1 ≤ 1 := C.2.2.2.2.2.2.1
  by_cases ht : t < 1
  · exact hT x F s t C hk hres ht
  · have ht1 : 1 ≤ t := not_lt.1 ht
    rcases hq.lt_or_eq with h | h
    · exact q_lt1_t_ge1 F C h ht1
    · exact hF x F s t C hk hres (fend_of F C h ht1)

end Minimality.A38
