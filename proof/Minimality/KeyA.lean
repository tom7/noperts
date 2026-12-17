module

public import Minimality.B17S5
public import Minimality.A33Rows
public import Minimality.ChainTails3
public import Minimality.Type24CornerOpen

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17 Minimality.B17Bridge Minimality.TailK1aClose Minimality.TailK2Close
  Minimality.T24.Corner

namespace Minimality.KeyA

variable {x : Fin 7 → ℝ³}

/-- rim `0-1-2-5-3-4` (a 6-cycle of the type-24 solid). -/
def keyARim : ZMod 6 → Fin 7 := ![0, 1, 2, 5, 3, 4]
theorem keyARim_inj : Function.Injective keyARim := by decide
/-- up facets `1,4,5,6,8`, down facets `0,2,3`. -/
theorem keyARim_cyc : S0xCycUD s0x_S24 keyARim {1, 4, 5, 6, 8} {0, 2, 3} := by decide +kernel

theorem kr_0 : keyARim ((0 : ℕ) : ZMod 6) = 0 := by decide
theorem kr_1 : keyARim ((1 : ℕ) : ZMod 6) = 1 := by decide
theorem kr_2 : keyARim ((2 : ℕ) : ZMod 6) = 2 := by decide
theorem kr_3 : keyARim ((3 : ℕ) : ZMod 6) = 5 := by decide
theorem kr_4 : keyARim ((4 : ℕ) : ZMod 6) = 3 := by decide
theorem kr_5 : keyARim ((5 : ℕ) : ZMod 6) = 4 := by decide

theorem keyA_pairs : pairsRU 6 [(3, 4), (4, 5), (5, 0), (2, 1)] = true := by decide

/-- Rim closer, lex form: view `(b, d, e)`; up facets `1,4,5,6,8`, down facets `0,2,3`;
strict depths `z5 < z3 < z4 < z0` and `z2 < z1` (the weakest chain the rim checker accepts). -/
theorem keyA_closer (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f1 : FU F b d e 1) (f4 : FU F b d e 4) (f5 : FU F b d e 5) (f6 : FU F b d e 6)
    (f8 : FU F b d e 8)
    (g0 : FD F b d e 0) (g2 : FD F b d e 2) (g3 : FD F b d e 3)
    (l53 : LL x b d e 5 3) (l34 : LL x b d e 3 4) (l40 : LL x b d e 4 0) (l21 : LL x b d e 2 1) :
    Gen.LexAny F := by
  refine gen_closer F keyARim (by norm_num) keyARim_inj _ _ keyARim_cyc b d e ?_ ?_
    [(3, 4), (4, 5), (5, 0), (2, 1)] ?_ keyA_pairs
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simp only [kr_3, kr_4]; exact l53
    · simp only [kr_4, kr_5]; exact l34
    · simp only [kr_5, kr_0]; exact l40
    · simp only [kr_2, kr_1]; exact l21

/-- Rim closer in inner-product form.  `u` is the view (facets `0`, `4` edge-on), `d` the tilt
(`x6 - x1`): `n0.d < 0`, `n4.d > 0`; depths are `z_v = <x v, u>`. -/
theorem keyA_lexAny (F : S0xFac 9 s0x_S24 x) (u d : ℝ³)
    (h0 : ⟪F.N 0, u⟫ = 0) (h4 : ⟪F.N 4, u⟫ = 0) (t0 : ⟪F.N 0, d⟫ < 0) (t4 : 0 < ⟪F.N 4, d⟫)
    (h1 : 0 < ⟪F.N 1, u⟫) (h2 : ⟪F.N 2, u⟫ < 0) (h3 : ⟪F.N 3, u⟫ < 0) (h5 : 0 < ⟪F.N 5, u⟫)
    (h6 : 0 < ⟪F.N 6, u⟫) (h8 : 0 < ⟪F.N 8, u⟫)
    (z53 : ⟪x 5, u⟫ < ⟪x 3, u⟫) (z34 : ⟪x 3, u⟫ < ⟪x 4, u⟫) (z40 : ⟪x 4, u⟫ < ⟪x 0, u⟫)
    (z21 : ⟪x 2, u⟫ < ⟪x 1, u⟫) : Gen.LexAny F :=
  keyA_closer F u d d (lp_pos h1) (lp_tie h4 t4) (lp_pos h5) (lp_pos h6) (lp_pos h8)
    (lp_tie (by rw [h0, neg_zero]) (neg_pos.2 t0)) (lp_neg h2) (lp_neg h3)
    (ll_of_lt z53) (ll_of_lt z34) (ll_of_lt z40) (ll_of_lt z21)

/-! ## Facet signs at the view `u = -ω4 • (x0 - x1) - (x2 - x1)` from `CoreRestDomain` -/

/-- the view: covector coordinates `(-l, -1, 0)` in the frame `A = x0-x1, B = x2-x1, C = x6-x1`,
`l = ω4 = (a+c-1)/b` (`(a,b,c)` the frame coordinates of `x4`). -/
noncomputable def keyAu (x : Fin 7 → ℝ³) : ℝ³ := (-omega4 x) • (x 0 - x 1) - (x 2 - x 1)

theorem ku_inner (x : Fin 7 → ℝ³) (N : ℝ³) :
    ⟪N, keyAu x⟫ = -omega4 x * ⟪N, x 0 - x 1⟫ - ⟪N, x 2 - x 1⟫ := by
  unfold keyAu; rw [inner_sub_right, real_inner_smul_right]

theorem nyf (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 7) :
    ⟪F.N t, x v - x 1⟫ = Yf x v 0 * ⟪F.N t, x 0 - x 1⟫ + Yf x v 1 * ⟪F.N t, x 2 - x 1⟫ +
      Yf x v 2 * ⟪F.N t, x 6 - x 1⟫ := by
  rw [hxY F v]
  simp only [inner_add_right, real_inner_smul_right]

theorem negOff (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v w : Fin 7) (hw : w ∈ s0x_S24 t)
    (hv : v ∉ s0x_S24 t) : ⟪F.N t, x v - x w⟫ < 0 := by
  rw [F.inner_sub, F.zero t w hw]; linarith [F.neg t v hv]

theorem ka_b4 (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 4 1 := by
  have h := nyf F 1 4
  have e0 := perp24 F 1 0 1 (by decide) (by decide)
  have e6 := perp24 F 1 6 1 (by decide) (by decide)
  have n4 := negOff F 1 4 1 (by decide) (by decide)
  have n2 := negOff F 1 2 1 (by decide) (by decide)
  rw [e0, e6] at h
  nlinarith

theorem ka_c4 (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 4 2 := by
  have h := nyf F 0 4
  have e0 := perp24 F 0 0 1 (by decide) (by decide)
  have e2 := perp24 F 0 2 1 (by decide) (by decide)
  have n4 := negOff F 0 4 1 (by decide) (by decide)
  have n6 := negOff F 0 6 1 (by decide) (by decide)
  rw [e0, e2] at h
  nlinarith

theorem ka_n0 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 0, keyAu x⟫ = 0 := by
  rw [ku_inner, perp24 F 0 0 1 (by decide) (by decide), perp24 F 0 2 1 (by decide) (by decide)]; ring

theorem ka_tilt0 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 0, x 6 - x 1⟫ < 0 :=
  negOff F 0 6 1 (by decide) (by decide)

theorem ka_n1 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 1, keyAu x⟫ := by
  rw [ku_inner, perp24 F 1 0 1 (by decide) (by decide)]
  linarith [negOff F 1 2 1 (by decide) (by decide)]

theorem ka_n4 {s t : ℝ} {F : S0xFac 9 s0x_S24 x} (hCR : CoreRestDomain x F s t) :
    ⟪F.N 4, keyAu x⟫ = 0 ∧ 0 < ⟪F.N 4, x 6 - x 1⟫ := by
  have hl : 0 < omega4 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).2.1
  have hb := ka_b4 F
  have hα : 0 < ⟪F.N 4, x 0 - x 1⟫ := by
    have := off24 F 4 0 1 (by decide) (by decide); exact this
  have hγ : ⟪F.N 4, x 6 - x 1⟫ = ⟪F.N 4, x 0 - x 1⟫ := by
    have e := perp24 F 4 6 0 (by decide) (by decide)
    have : x 6 - x 1 = (x 6 - x 0) + (x 0 - x 1) := by abel
    rw [this, inner_add_right, e]; ring
  have h := nyf F 4 4
  have h4 : ⟪F.N 4, x 4 - x 1⟫ = ⟪F.N 4, x 0 - x 1⟫ := by
    have e := perp24 F 4 4 0 (by decide) (by decide)
    have : x 4 - x 1 = (x 4 - x 0) + (x 0 - x 1) := by abel
    rw [this, inner_add_right, e]; ring
  refine ⟨?_, hγ ▸ hα⟩
  obtain ⟨y0, y1, y2⟩ := yf_obl F 4
  rw [ku_inner]
  unfold omega4
  rw [← y0, ← y1, ← y2]
  rw [h4, hγ] at h
  field_simp
  nlinarith

theorem ka_n2 {s t : ℝ} {F : S0xFac 9 s0x_S24 x} (hCR : CoreRestDomain x F s t) :
    ⟪F.N 2, keyAu x⟫ < 0 := by
  have hl : 0 < omega4 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).2.1
  have hα : 0 < ⟪F.N 2, x 0 - x 1⟫ := off24 F 2 0 1 (by decide) (by decide)
  have hB : ⟪F.N 2, x 2 - x 1⟫ = ⟪F.N 2, x 0 - x 1⟫ := by
    have e := perp24 F 2 2 0 (by decide) (by decide)
    have : x 2 - x 1 = (x 2 - x 0) + (x 0 - x 1) := by abel
    rw [this, inner_add_right, e]; ring
  rw [ku_inner, hB]; nlinarith

theorem ka_n5 {s t : ℝ} {F : S0xFac 9 s0x_S24 x} (hCR : CoreRestDomain x F s t) :
    0 < ⟪F.N 5, keyAu x⟫ := by
  have hl : 0 < omega4 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).2.1
  have hα := negOff F 5 0 1 (by decide) (by decide)
  rw [ku_inner, perp24 F 5 2 1 (by decide) (by decide)]; nlinarith

theorem ka_n3 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, keyAu x⟫ < 0 := by
  have hb := ka_b4 F
  have hc := ka_c4 F
  have h := nyf F 3 4
  have h4 : ⟪F.N 3, x 4 - x 1⟫ = ⟪F.N 3, x 0 - x 1⟫ := by
    have e := perp24 F 3 4 0 (by decide) (by decide)
    have : x 4 - x 1 = (x 4 - x 0) + (x 0 - x 1) := by abel
    rw [this, inner_add_right, e]; ring
  have hd : 0 < ⟪F.N 3, x 0 - x 1⟫ - ⟪F.N 3, x 6 - x 1⟫ := by
    have := off24 F 3 0 6 (by decide) (by decide)
    have e : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) := by abel
    rw [e, inner_sub_right] at this; exact this
  obtain ⟨y0, y1, y2⟩ := yf_obl F 4
  rw [ku_inner]
  unfold omega4
  rw [← y0, ← y1, ← y2]
  rw [h4] at h
  have key : Yf x 4 1 * (-((Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1) * ⟪F.N 3, x 0 - x 1⟫ - ⟪F.N 3, x 2 - x 1⟫)
      = -(Yf x 4 2 * (⟪F.N 3, x 0 - x 1⟫ - ⟪F.N 3, x 6 - x 1⟫)) := by
    field_simp; linarith
  have : Yf x 4 1 * (-((Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1) * ⟪F.N 3, x 0 - x 1⟫ - ⟪F.N 3, x 2 - x 1⟫) < 0 := by
    rw [key]; nlinarith [mul_pos hc hd]
  exact neg_of_mul_neg_right this hb.le

theorem ka_n7 {s t : ℝ} {F : S0xFac 9 s0x_S24 x} (hCR : CoreRestDomain x F s t) :
    0 < ⟪F.N 7, keyAu x⟫ := by
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  have hl : 0 < omega4 x := hC.2.1
  have hw : 0 < omega3 x := hC.1
  have hprod := ChainTails3.omega34_gt_one hC
  have hβ : 0 < ⟪F.N 7, x 2 - x 1⟫ := off24 F 7 2 1 (by decide) (by decide)
  have hγ : ⟪F.N 7, x 6 - x 1⟫ = ⟪F.N 7, x 2 - x 1⟫ := by
    have e := perp24 F 7 6 2 (by decide) (by decide)
    have : x 6 - x 1 = (x 6 - x 2) + (x 2 - x 1) := by abel
    rw [this, inner_add_right, e]; ring
  have h3 : ⟪F.N 7, x 3 - x 1⟫ = ⟪F.N 7, x 2 - x 1⟫ := by
    have e := perp24 F 7 3 2 (by decide) (by decide)
    have : x 3 - x 1 = (x 3 - x 2) + (x 2 - x 1) := by abel
    rw [this, inner_add_right, e]; ring
  have h := nyf F 7 3
  obtain ⟨y0, y1, y2⟩ := yf_obl F 3
  have hp : Yf x 3 0 ≠ 0 := by
    intro h0
    have : omega3 x = 0 := by unfold omega3; rw [← y0, h0]; simp
    linarith
  have hα : ⟪F.N 7, x 0 - x 1⟫ = -omega3 x * ⟪F.N 7, x 2 - x 1⟫ := by
    unfold omega3; rw [← y0, ← y1, ← y2]
    rw [h3, hγ] at h
    field_simp
    nlinarith
  rw [ku_inner, hα]
  nlinarith [mul_pos (sub_pos.2 hprod) hβ]

/-- **Key A from the domain.**  On `CoreRestDomain` the facet signs `n0 = n4 = 0` (edge-on, tilts
`n0.d < 0`, `n4.d > 0` for `d = x6 - x1`), `n1 > 0`, `n2 < 0`, `n3 < 0`, `n5 > 0` and `n7 > 0`
at `keyAu x` are automatic; `n6 > 0`, `n8 > 0` and the depth chain stay hypotheses. -/
theorem keyA_of_domain {s t : ℝ} {F : S0xFac 9 s0x_S24 x} (hCR : CoreRestDomain x F s t)
    (h6 : 0 < ⟪F.N 6, keyAu x⟫) (h8 : 0 < ⟪F.N 8, keyAu x⟫)
    (z53 : ⟪x 5, keyAu x⟫ < ⟪x 3, keyAu x⟫) (z34 : ⟪x 3, keyAu x⟫ < ⟪x 4, keyAu x⟫)
    (z40 : ⟪x 4, keyAu x⟫ < ⟪x 0, keyAu x⟫) (z21 : ⟪x 2, keyAu x⟫ < ⟪x 1, keyAu x⟫) :
    Gen.LexAny F :=
  keyA_lexAny F (keyAu x) (x 6 - x 1) (ka_n0 F) (ka_n4 hCR).1 (ka_tilt0 F) (ka_n4 hCR).2
    (ka_n1 F) (ka_n2 hCR) (ka_n3 F) (ka_n5 hCR) h6 h8 z53 z34 z40 z21

end Minimality.KeyA
