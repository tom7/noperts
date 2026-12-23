module

public import MathlibSubset
public import Minimality.LeafBP3
public import Minimality.LeafBP4b
public import Minimality.LeafBUV

@[expose] public section

set_option autoImplicit false

/-!
# LeafBUV10: the generic comparisons `k >= V i`, `k >= U j` on `UVCtx` (Astra A136 sec. 1b, (10))

View `T = V A - C` (with `A = x0 - x1, B = x2 - x1, C = x6 - x1`), lexicographic secondary direction
`B - (U+1) A` (case `N6.T < 0`, rim `0125`) or `A + B` (case `N6.T >= 0`, rim `01234`).
-/

namespace Minimality.LeafB.UV10

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.B17
  Minimality.T24.ViewGen Minimality.O38Pencil Minimality.A100
open Minimality.T24.HC Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.A65 Minimality.A66 Minimality.A70 Minimality.T24.Corner Minimality.LeafB Minimality.LeafBP3
  Minimality.LeafB.P4b Minimality.FootView012 Minimality.FootView012b

variable {x : Fin 7 → ℝ³}

/-! ### pure scalar inequality: `z3 < z2` -/

private theorem z3lt {p q r g X Y i j k V : ℝ} (hp : 0 < p) (hq : q ≤ 1) (hr : 0 ≤ r) (hX : 0 < X) (hi : 0 ≤ i)
    (hj : 0 ≤ j) (hk : 0 ≤ k) (hV1 : V < 1) (hM : 0 < g * X - i ^ 2)
    (hcap : r * ((X + i) * j + (g + i) * k) < (p + q - 1) * (g * X - i ^ 2))
    (hγ : p * (g + j) ≤ (q + r - 1) * (Y + j)) (hiY : i < Y + j) :
    p * (V * g + j) + (1 - q) * (V * i - k) - r * (Y + V * j) < 0 := by
  have h1 : 0 ≤ r * ((g + i) * k) := mul_nonneg hr (mul_nonneg (by nlinarith only [sq_nonneg i, hM, hX, hi]) hk)
  have h2 : 0 ≤ (1 - q) * (g * X - i ^ 2) := mul_nonneg (sub_nonneg.2 hq) hM.le
  have h3 : 0 ≤ r * (i * j) := mul_nonneg hr (mul_nonneg hi hj)
  have h4 : 0 ≤ p * i ^ 2 := mul_nonneg hp.le (sq_nonneg i)
  have hs0 : 0 < X * (p * g - r * j) := by linarith only [hcap, h1, h2, h3, h4]
  have hs1 : 0 < p * g - r * j := by
    by_contra h; have h := not_lt.1 h; linarith only [mul_nonneg hX.le (neg_nonneg.2 h), hcap, h1, h2, h3, h4, hX, h]
  have hs : 0 < p * g + (1 - q) * i - r * j := by linarith only [mul_nonneg (sub_nonneg.2 hq) hi, hs1, hq, hi]
  have e1 : p * (V * g + j) + (1 - q) * (V * i - k) - r * (Y + V * j) =
      (p * (g + j) + (1 - q) * (i - k) - r * (Y + j)) - (1 - V) * (p * g + (1 - q) * i - r * j) := by ring
  have h5 : 0 ≤ (1 - q) * (Y + j - i + k) := mul_nonneg (sub_nonneg.2 hq) (by linarith)
  rw [e1]
  linarith only [mul_pos (sub_pos.2 hV1) hs, hγ, h5, hV1, hs]

/-! ### the direction family `α A + β B + γ C` -/

noncomputable def dirv (x : Fin 7 → ℝ³) (α β γ : ℝ) : ℝ³ := α • (x 0 - x 1) + β • (x 2 - x 1) + γ • (x 6 - x 1)

theorem fdir (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (α β γ : ℝ) :
    ⟪F.N t, dirv x α β γ⟫ = α * (F.f t (x 0) - F.f t (x 1)) + β * (F.f t (x 2) - F.f t (x 1)) +
      γ * (F.f t (x 6) - F.f t (x 1)) := by
  unfold dirv
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub]

theorem gA (x : Fin 7 → ℝ³) (α β γ : ℝ) :
    ⟪x 0 - x 1, dirv x α β γ⟫ = α * Gm x 0 0 + β * Gm x 0 1 + γ * Gm x 0 2 := by
  unfold dirv; rw [p3_gm00, p3_gm01, p3_gm02]
  simp only [inner_add_right, real_inner_smul_right]

theorem gB (x : Fin 7 → ℝ³) (α β γ : ℝ) :
    ⟪x 2 - x 1, dirv x α β γ⟫ = α * Gm x 0 1 + β * Gm x 1 1 + γ * Gm x 1 2 := by
  unfold dirv; rw [p3_gm01, p3_gm11, p3_gm12, real_inner_comm (x 2 - x 1) (x 0 - x 1)]
  simp only [inner_add_right, real_inner_smul_right]

theorem gC (x : Fin 7 → ℝ³) (α β γ : ℝ) :
    ⟪x 6 - x 1, dirv x α β γ⟫ = α * Gm x 0 2 + β * Gm x 1 2 + γ * Gm x 2 2 := by
  unfold dirv; rw [p3_gm22, p3_gm02, p3_gm12, real_inner_comm (x 6 - x 1) (x 0 - x 1),
    real_inner_comm (x 6 - x 1) (x 2 - x 1)]
  simp only [inner_add_right, real_inner_smul_right]

theorem gV (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (α β γ : ℝ) :
    ⟪x v - x 1, dirv x α β γ⟫ = Yf x v 0 * ⟪x 0 - x 1, dirv x α β γ⟫ + Yf x v 1 * ⟪x 2 - x 1, dirv x α β γ⟫ +
      Yf x v 2 * ⟪x 6 - x 1, dirv x α β γ⟫ := by
  rw [A88.a88_xi_eq F v]
  simp only [inner_add_left, real_inner_smul_left]

theorem dsub (v w : Fin 7) (T : ℝ³) : ⟪x w - x v, T⟫ = ⟪x w - x 1, T⟫ - ⟪x v - x 1, T⟫ := by
  rw [← inner_sub_left]; congr 1; abel

/-! ### rims -/

def rmR : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
private theorem rmR_inj : Function.Injective rmR := by decide
private theorem rmR_cyc : S0xCycUD s0x_S24 rmR ({0, 2, 3, 6} : Finset (Fin 9)) {1, 4, 5, 7, 8} := by decide +kernel
private theorem rmR_ok : cnfRU 5 [[(1,0)], [(2,1)], [(3,2)], [(4,0)], [(4,1), (1,4)], [(4,2), (2,4)], [(4,3), (3,4)]] = true := by
  decide +kernel
private theorem rmS_ok : cnfRU 4 [[(1,0)], [(2,1)], [(3,0), (0,3)], [(3,1), (1,3)], [(3,2), (2,3)]] = true := by
  decide +kernel

private theorem htri (b d e : ℝ³) (he : ∀ v w : Fin 7, v ≠ w → ⟪x w - x v, e⟫ ≠ 0) (v w : Fin 7) (hvw : v ≠ w) :
    Zl100 x b d e v w ∨ Zl100 x b d e w v := by
  have h := lexpos3_dich (a := ⟪x w, b⟫ - ⟪x v, b⟫) (b := ⟪x w, d⟫ - ⟪x v, d⟫)
    (c := ⟪x w, e⟫ - ⟪x v, e⟫) (by rw [← inner_sub_left]; exact he v w hvw)
  rcases h with h | h
  · left; exact h
  · right; unfold Zl100 zt LexLt3; simpa using h

/-- rim `01234` (positive facets `{0,2,3,6}`). -/
theorem rimR_false (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (cr : CoreRestDomain x F s t) (b d : ℝ³)
    (f0 : Q2a ⟪F.N 0, b⟫ ⟪F.N 0, d⟫) (f2 : Q2a ⟪F.N 2, b⟫ ⟪F.N 2, d⟫)
    (f3 : Q2a ⟪F.N 3, b⟫ ⟪F.N 3, d⟫) (f6 : Q2a ⟪F.N 6, b⟫ ⟪F.N 6, d⟫)
    (g1 : Q2a (-⟪F.N 1, b⟫) (-⟪F.N 1, d⟫)) (g4 : Q2a (-⟪F.N 4, b⟫) (-⟪F.N 4, d⟫))
    (g5 : Q2a (-⟪F.N 5, b⟫) (-⟪F.N 5, d⟫)) (g7 : Q2a (-⟪F.N 7, b⟫) (-⟪F.N 7, d⟫))
    (g8 : Q2a (-⟪F.N 8, b⟫) (-⟪F.N 8, d⟫))
    (z10 : 0 < ⟪x 0 - x 1, b⟫) (z21 : 0 < ⟪x 1 - x 2, b⟫) (z32 : 0 < ⟪x 2 - x 3, b⟫)
    (z40 : 0 < ⟪x 0 - x 4, b⟫) : False := by
  have hLex : ¬ Gen.LexAny F := cr.2.1.1.2.2.2.1
  obtain ⟨e, he, hxe⟩ := generic_e F
  apply hLex
  have hU : ∀ t ∈ ({0, 2, 3, 6} : Finset (Fin 9)), LP F b d e t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    exacts [Q2a.lex _ f0, Q2a.lex _ f2, Q2a.lex _ f3, Q2a.lex _ f6]
  have hD : ∀ t ∈ ({1, 4, 5, 7, 8} : Finset (Fin 9)), LN F b d e t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    exacts [Q2a.lex _ g1, Q2a.lex _ g4, Q2a.lex _ g5, Q2a.lex _ g7, Q2a.lex _ g8]
  exact lexAny_core (k := 5) F b d e rmR (by norm_num) rmR_inj _ _ rmR_cyc hU hD
    [[(1,0)], [(2,1)], [(3,2)], [(4,0)], [(4,1), (1,4)], [(4,2), (2,4)], [(4,3), (3,4)]]
    (by
      simp only [CnfP, AllP, AnyP]
      exact ⟨zl_of b d e z10, zl_of b d e z21, zl_of b d e z32, zl_of b d e z40,
        htri b d e hxe 4 1 (by decide), htri b d e hxe 4 2 (by decide), htri b d e hxe 4 3 (by decide)⟩)
    rmR_ok

/-- rim `0125` (positive facets `{0,2}`). -/
theorem rimS_false (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (cr : CoreRestDomain x F s t) (b d : ℝ³)
    (f0 : Q2a ⟪F.N 0, b⟫ ⟪F.N 0, d⟫) (f2 : Q2a ⟪F.N 2, b⟫ ⟪F.N 2, d⟫)
    (g1 : Q2a (-⟪F.N 1, b⟫) (-⟪F.N 1, d⟫)) (g3 : Q2a (-⟪F.N 3, b⟫) (-⟪F.N 3, d⟫))
    (g5 : Q2a (-⟪F.N 5, b⟫) (-⟪F.N 5, d⟫)) (g6 : Q2a (-⟪F.N 6, b⟫) (-⟪F.N 6, d⟫))
    (z10 : 0 < ⟪x 0 - x 1, b⟫) (z21 : 0 < ⟪x 1 - x 2, b⟫) : False := by
  have hLex : ¬ Gen.LexAny F := cr.2.1.1.2.2.2.1
  obtain ⟨e, he, hxe⟩ := generic_e F
  apply hLex
  have hU : ∀ t ∈ ({0, 2} : Finset (Fin 9)), LP F b d e t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    exacts [Q2a.lex _ f0, Q2a.lex _ f2]
  have hD : ∀ t ∈ ({1, 3, 5, 6} : Finset (Fin 9)), LN F b d e t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    exacts [Q2a.lex _ g1, Q2a.lex _ g3, Q2a.lex _ g5, Q2a.lex _ g6]
  exact lexAny_core (k := 4) F b d e rm0125 (by norm_num) rm0125_inj _ _ rm0125_cyc hU hD
    [[(1,0)], [(2,1)], [(3,0), (0,3)], [(3,1), (1,3)], [(3,2), (2,3)]]
    (by
      simp only [CnfP, AllP, AnyP]
      exact ⟨zl_of b d e z10, zl_of b d e z21,
        htri b d e hxe 5 0 (by decide), htri b d e hxe 5 1 (by decide), htri b d e hxe 5 2 (by decide)⟩)
    rmS_ok

/-! ### facet data of the frame -/

/-- facet increments on the frame `A, B, C` -/
noncomputable def fa (F : S0xFac 9 s0x_S24 x) (t : Fin 9) : ℝ := F.f t (x 0) - F.f t (x 1)
noncomputable def fb (F : S0xFac 9 s0x_S24 x) (t : Fin 9) : ℝ := F.f t (x 2) - F.f t (x 1)
noncomputable def fc (F : S0xFac 9 s0x_S24 x) (t : Fin 9) : ℝ := F.f t (x 6) - F.f t (x 1)

theorem fa3_pos (F : S0xFac 9 s0x_S24 x) : 0 < fa F 3 := by
  unfold fa; rw [F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]

theorem Vq_eq (F : S0xFac 9 s0x_S24 x) : Vq F * fa F 3 = fc F 3 := by
  unfold Vq fa fc
  rw [F.inner_sub, F.inner_sub]
  have := fa3_pos F; unfold fa at this
  field_simp

theorem Uq_eq (F : S0xFac 9 s0x_S24 x) : Uq F * fa F 3 = fb F 3 := by
  unfold Uq fa fb
  rw [F.inner_sub, F.inner_sub]
  have := fa3_pos F; unfold fa at this
  field_simp

private theorem Uq_lt_one (F : S0xFac 9 s0x_S24 x) : Uq F < 1 := by
  have h := Uq_eq F; have hp := fa3_pos F
  have : fb F 3 < fa F 3 := by
    unfold fb fa; rw [F.zero 3 0 (by decide)]; linarith [F.neg 3 2 (by decide)]
  by_contra hc; have hc := not_lt.1 hc; nlinarith

theorem Vq_lt_one (F : S0xFac 9 s0x_S24 x) : Vq F < 1 := by
  have h := Vq_eq F; have hp := fa3_pos F
  have : fc F 3 < fa F 3 := by
    unfold fc fa; rw [F.zero 3 0 (by decide)]; linarith [F.neg 3 6 (by decide)]
  by_contra hc; have hc := not_lt.1 hc; nlinarith

/-- vertex `v` on facet 3: `Yf v 0 + Yf v 1 U + Yf v 2 V = 1` -/
private theorem relv (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (hv : F.f 3 (x v) = 0) :
    Yf x v 0 + Yf x v 1 * Uq F + Yf x v 2 * Vq F = 1 := by
  have h := coordf F 3 v
  have hp := fa3_pos F
  have hU := Uq_eq F; have hV := Vq_eq F
  have h0 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have : fa F 3 * (Yf x v 0 + Yf x v 1 * Uq F + Yf x v 2 * Vq F - 1) = 0 := by
    simp only [fa, fb, fc] at hU hV hp ⊢
    rw [hv] at h
    rw [h0] at h hU hV hp ⊢
    linear_combination (-1 : ℝ) * h + Yf x v 1 * hU + Yf x v 2 * hV
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 hp.ne'
  · linarith only [h1]

private theorem rel5 (F : S0xFac 9 s0x_S24 x) : Yf x 5 0 + Yf x 5 1 * Uq F + Yf x 5 2 * Vq F = 1 :=
  relv F 5 (F.zero 3 5 (by decide))
private theorem rel4 (F : S0xFac 9 s0x_S24 x) : Yf x 4 0 + Yf x 4 1 * Uq F + Yf x 4 2 * Vq F = 1 :=
  relv F 4 (F.zero 3 4 (by decide))

/-! ### facet values at `T = V A - C` -/

private theorem nT0 (F : S0xFac 9 s0x_S24 x) (V : ℝ) : 0 < ⟪F.N 0, dirv x V 0 (-1)⟫ := by
  rw [fdir, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]
  linarith only [F.neg 0 6 (by decide)]

private theorem nT1 (F : S0xFac 9 s0x_S24 x) (V : ℝ) : ⟪F.N 1, dirv x V 0 (-1)⟫ = 0 := by
  rw [fdir, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]; ring

private theorem nT3 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, dirv x (Vq F) 0 (-1)⟫ = 0 := by
  have h := Vq_eq F
  rw [fdir]; unfold fa fc at h
  linear_combination h

theorem nT4 (F : S0xFac 9 s0x_S24 x) (V : ℝ) (hV1 : V < 1) : ⟪F.N 4, dirv x V 0 (-1)⟫ < 0 := by
  rw [fdir, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]
  linarith only [mul_pos (sub_pos.2 hV1) (neg_pos.2 (F.neg 4 1 (by decide))), hV1]

private theorem nT5 (F : S0xFac 9 s0x_S24 x) (V : ℝ) (hV : 0 < V) : ⟪F.N 5, dirv x V 0 (-1)⟫ < 0 := by
  rw [fdir, F.zero 5 1 (by decide), F.zero 5 6 (by decide)]
  nlinarith [mul_pos hV (neg_pos.2 (F.neg 5 0 (by decide)))]

private theorem nT7 (F : S0xFac 9 s0x_S24 x) (V : ℝ) (hV : 0 ≤ V) (hw : 0 < omega3 x) :
    ⟪F.N 7, dirv x V 0 (-1)⟫ < 0 := by
  have h7 := p3_fac7 F
  have hn := F.neg 7 1 (by decide)
  rw [fdir, F.zero 7 6 (by decide), h7]
  linarith only [mul_nonneg (mul_nonneg hV hw.le) (neg_nonneg.2 hn.le), hn, hV, hw]

private theorem nT8 (F : S0xFac 9 s0x_S24 x) (V : ℝ) (hV : 0 < V) (hV1 : V < 1) :
    ⟪F.N 8, dirv x V 0 (-1)⟫ < 0 := by
  rw [fdir, F.zero 8 6 (by decide)]
  linarith only [mul_neg_of_pos_of_neg hV (F.neg 8 0 (by decide)),
    mul_neg_of_pos_of_neg (sub_pos.2 hV1) (F.neg 8 1 (by decide)), hV, hV1]

private theorem nT2 (F : S0xFac 9 s0x_S24 x) (he : 0 < Yf x 5 1) (hf : 0 < Yf x 5 2) :
    0 < ⟪F.N 2, dirv x (Vq F) 0 (-1)⟫ := by
  have h := coordf F 2 5
  have h5 := rel5 F
  have hU1 := Uq_lt_one F
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at h
  have key : Yf x 5 2 * ⟪F.N 2, dirv x (Vq F) 0 (-1)⟫ = (-F.f 2 (x 1)) * Yf x 5 1 * (1 - Uq F) := by
    rw [fdir, F.zero 2 0 (by decide)]
    linear_combination h - F.f 2 (x 1) * h5
  have hn := F.neg 2 1 (by decide)
  have hpos : 0 < Yf x 5 2 * ⟪F.N 2, dirv x (Vq F) 0 (-1)⟫ := by
    rw [key]; exact mul_pos (mul_pos (neg_pos.2 hn) he) (sub_pos.2 hU1)
  by_contra hc; have hc := not_lt.1 hc
  linarith only [mul_nonneg hf.le (neg_nonneg.2 hc), hpos, hf, hc]

/-! ### depths -/

theorem zA (x : Fin 7 → ℝ³) (V : ℝ) :
    ⟪x 0 - x 1, dirv x V 0 (-1)⟫ = V * Gm x 0 0 - Gm x 0 2 := by rw [gA]; ring
theorem zB (x : Fin 7 → ℝ³) (V : ℝ) :
    ⟪x 2 - x 1, dirv x V 0 (-1)⟫ = V * Gm x 0 1 - Gm x 1 2 := by rw [gB]; ring
theorem zC (x : Fin 7 → ℝ³) (V : ℝ) :
    ⟪x 6 - x 1, dirv x V 0 (-1)⟫ = V * Gm x 0 2 - Gm x 2 2 := by rw [gC]; ring

theorem dep10 (T : ℝ³) (a b : Fin 7) : ⟪x a - x 1, T⟫ - ⟪x b - x 1, T⟫ = ⟪x a - x b, T⟫ := by
  rw [← inner_sub_left]; congr 1; abel

/-! ### mirror Gram -/

private theorem mgm00 (x : Fin 7 → ℝ³) : Gm (x ∘ Sym.pi24) 0 0 = Gm x 0 0 := by simp [Gm, frameGram, Sym.pi24]
private theorem mgm11 (x : Fin 7 → ℝ³) : Gm (x ∘ Sym.pi24) 1 1 = Gm x 2 2 := by simp [Gm, frameGram, Sym.pi24]
private theorem mgm01 (x : Fin 7 → ℝ³) : Gm (x ∘ Sym.pi24) 0 1 = Gm x 0 2 := by simp [Gm, frameGram, Sym.pi24]
private theorem mgm12 (x : Fin 7 → ℝ³) : Gm (x ∘ Sym.pi24) 1 2 = Gm x 1 2 := by
  simp [Gm, frameGram, Sym.pi24]; exact real_inner_comm _ _

/-- the pointwise scalar inputs of `LH` -/
theorem cap3 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : LH x F s t) :
    Yf x 3 2 * ((Gm x 1 1 + -Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 + -Gm x 0 1) * (-Gm x 1 2)) <
      (Yf x 3 0 + Yf x 3 1 - 1) * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) := by
  have hCR := h.cr
  have P := (A8.pkg2 hCR h.r1).2.2.1
  obtain ⟨-, -, hM, -⟩ := FootView012b.v012_pos_of_ob1 F hCR.1
  have hM22 : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hM.ne'
  rw [h012_eq F hM22, mu012_eq] at P
  have h1 : Yf x 3 2 * (((Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2)) /
      (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2)) < Yf x 3 0 + Yf x 3 1 - 1 := by linarith
  rw [← mul_div_assoc, div_lt_iff₀ hM] at h1
  linarith only [h1]

private theorem Ypos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : LH x F s t) : 0 < Gm x 2 2 := by
  have := (A81.ingredients (Sym.sym24 F) (lh_mirror h).cr (lh_mirror h).q1 (lh_mirror h).r1).2.2.1
  rwa [mgm11] at this

theorem gamC {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : LH x F s t) :
    Yf x 3 0 * (Gm x 0 0 + -Gm x 0 2) ≤ (Yf x 3 1 + Yf x 3 2 - 1) * (Gm x 2 2 + -Gm x 0 2) := by
  obtain ⟨hp, -, -, -, -, -, -, e3, -⟩ := A81.ingredients F h.cr h.q1 h.r1
  have m := (A81.ingredients (Sym.sym24 F) (lh_mirror h).cr (lh_mirror h).q1 (lh_mirror h).r1).2.2.2.2.2.2.2.2.2.1
  rw [mgm00, mgm01, mgm11, A20Mirror.omega3_pi24] at m
  have m2 := mul_le_mul_of_nonneg_left m hp.le
  rw [← e3]; linarith only [m2]

/-! ### the main comparison -/

theorem k_ge_Vi_LH {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) (hU0 : 0 ≤ Uq F)
    (hV0 : 0 ≤ Vq F) : Vq F * (-Gm x 0 1) ≤ -Gm x 1 2 := by
  by_contra hk
  have hk := not_le.1 hk
  have hCR := hL.cr
  obtain ⟨hp, hr0, g11, g00, i0, j0, k0, e3, hwi, hrow1, hj, hiY, hpq⟩ := A81.ingredients F hCR hL.q1 hL.r1
  have hY := Ypos hL
  have hVpos : 0 < Vq F := by
    rcases hV0.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at hk; linarith
  have hV1 := Vq_lt_one F
  have hU1 := Uq_lt_one F
  have hw : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
  have Tt := M4.type24OfFac F
  have ob4 := TailK1aClose.yf_obl F 4
  have ob5 := TailK1aClose.yf_obl F 5
  have he : 0 < Yf x 5 1 := by rw [ob5.2.1]; exact Tt.X2_pos (v := 5) (by decide)
  have hf : 0 < Yf x 5 2 := by rw [ob5.2.2]; exact Tt.X6_pos (v := 5) (by decide)
  have hb : 0 < Yf x 4 1 := by rw [ob4.2.1]; exact Tt.X2_pos (v := 4) (by decide)
  have hc : 0 < Yf x 4 2 := by rw [ob4.2.2]; exact Tt.X6_pos (v := 4) (by decide)
  have hα : 0 ≤ 1 - Yf x 4 0 := by
    have := rel4 F
    linarith only [mul_nonneg hU0 hb.le, mul_nonneg hV0 hc.le, this, hU0, hb, hV0, hc]
  -- depths
  have hk' : -Gm x 1 2 < Vq F * (-Gm x 0 1) := hk
  have z0 : 0 < ⟪x 0 - x 1, dirv x (Vq F) 0 (-1)⟫ := by
    rw [zA]; nlinarith only [mul_pos hVpos g00, j0]
  have z2 : ⟪x 2 - x 1, dirv x (Vq F) 0 (-1)⟫ < 0 := by rw [zB]; linarith only [hk']
  have z6 : ⟪x 6 - x 1, dirv x (Vq F) 0 (-1)⟫ < 0 := by
    rw [zC]; nlinarith only [mul_nonneg hV0 j0, hY]
  have z21 : 0 < ⟪x 1 - x 2, dirv x (Vq F) 0 (-1)⟫ := by
    rw [← dep10 (dirv x (Vq F) 0 (-1)) 1 2, sub_self, inner_zero_left]; linarith only [z2]
  have e0 := nT0 F (Vq F)
  have e1 := nT1 F (Vq F)
  have e2 := nT2 F he hf
  have e3' := nT3 F
  have e4 := nT4 F (Vq F) hV1
  have e5 := nT5 F (Vq F) hVpos
  have e7 := nT7 F (Vq F) hV0 hw
  have e8 := nT8 F (Vq F) hVpos hV1
  have f12 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
  have hfa3 := fa3_pos F
  have hUe := Uq_eq F
  have hfb3 : 0 ≤ fb F 3 := by rw [← hUe]; exact mul_nonneg hU0 hfa3.le
  rcases lt_or_ge ⟪F.N 6, dirv x (Vq F) 0 (-1)⟫ 0 with h6 | h6
  · -- rim 0125, secondary B - (U+1) A
    refine rimS_false F hCR (dirv x (Vq F) 0 (-1)) (dirv x (-(Uq F + 1)) 1 0)
      (Or.inl e0) (Or.inl e2) ?_ ?_ (Or.inl (neg_pos.2 e5)) (Or.inl (neg_pos.2 h6)) z0 z21
    · right
      refine ⟨by rw [e1]; simp, ?_⟩
      rw [fdir, F.zero 1 0 (by decide), F.zero 1 1 (by decide)]; nlinarith only [f12]
    · right
      refine ⟨by rw [e3']; simp, ?_⟩
      rw [fdir]; simp only [fa, fb] at hfa3 hUe
      nlinarith only [hfa3, hUe]
  · -- rim 01234, secondary A + B
    have hgm : 0 < Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 := (FootView012b.v012_pos_of_ob1 F hCR.1).2.2.1
    have z3 : ⟪x 3 - x 1, dirv x (Vq F) 0 (-1)⟫ < ⟪x 2 - x 1, dirv x (Vq F) 0 (-1)⟫ := by
      have := z3lt (p := Yf x 3 0) (q := Yf x 3 1) (r := Yf x 3 2) (g := Gm x 0 0) (X := Gm x 1 1)
        (Y := Gm x 2 2) (i := -Gm x 0 1) (j := -Gm x 0 2) (k := -Gm x 1 2) (V := Vq F) hp
        hL.q1 hr0 g11 i0 j0 k0 hV1 (by rw [neg_sq]; exact hgm) (by rw [neg_sq]; exact cap3 hL)
        (gamC hL) hiY
      rw [gV F 3, zA, zB, zC]
      linarith only [this]
    have z4 : ⟪x 4 - x 1, dirv x (Vq F) 0 (-1)⟫ < ⟪x 0 - x 1, dirv x (Vq F) 0 (-1)⟫ := by
      rw [gV F 4, zA, zB, zC]
      rw [zA] at z0; rw [zB] at z2; rw [zC] at z6
      nlinarith only [mul_nonneg hα z0.le, mul_pos hb (neg_pos.2 z2), mul_pos hc (neg_pos.2 z6)]
    have z32 : 0 < ⟪x 2 - x 3, dirv x (Vq F) 0 (-1)⟫ := by
      rw [← dep10 (dirv x (Vq F) 0 (-1)) 2 3]; linarith only [z3]
    have z40 : 0 < ⟪x 0 - x 4, dirv x (Vq F) 0 (-1)⟫ := by
      rw [← dep10 (dirv x (Vq F) 0 (-1)) 0 4]; linarith only [z4]
    have sec3 : 0 < ⟪F.N 3, dirv x 1 1 0⟫ := by
      rw [fdir]; simp only [fa, fb] at hfa3 hfb3; linarith only [hfa3, hfb3]
    have sec6 : ⟪F.N 6, dirv x (Vq F) 0 (-1)⟫ = 0 → 0 < ⟪F.N 6, dirv x 1 1 0⟫ := by
      intro h0
      have cf := coordf F 6 3
      rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at cf
      rw [fdir] at h0
      have hn := F.neg 6 1 (by decide)
      have key : (Yf x 3 0 + Yf x 3 2 * Vq F) * (F.f 6 (x 0) - F.f 6 (x 1)) =
          (1 - Yf x 3 1) * (-F.f 6 (x 1)) := by
        linear_combination (-1 : ℝ) * cf + Yf x 3 2 * h0
      have hq0 : 0 ≤ (1 - Yf x 3 1) * (-F.f 6 (x 1)) :=
        mul_nonneg (sub_nonneg.2 hL.q1) (neg_nonneg.2 hn.le)
      have hpp : 0 < Yf x 3 0 + Yf x 3 2 * Vq F := by nlinarith only [hp, mul_nonneg hr0 hV0]
      have hfa : 0 ≤ F.f 6 (x 0) - F.f 6 (x 1) := by
        by_contra hc'; have hc' := not_le.1 hc'
        nlinarith only [mul_neg_of_pos_of_neg hpp hc', key, hq0]
      rw [fdir, F.zero 6 2 (by decide)]
      nlinarith only [hfa, hn]
    refine rimR_false F hCR (dirv x (Vq F) 0 (-1)) (dirv x 1 1 0) (Or.inl e0) (Or.inl e2)
      (Or.inr ⟨e3', sec3⟩) ?_ ?_ (Or.inl (neg_pos.2 e4)) (Or.inl (neg_pos.2 e5))
      (Or.inl (neg_pos.2 e7)) (Or.inl (neg_pos.2 e8)) z0 z21 z32 z40
    · rcases h6.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.symm, sec6 h.symm⟩
    · right
      refine ⟨by rw [e1]; simp, ?_⟩
      rw [fdir, F.zero 1 0 (by decide), F.zero 1 1 (by decide)]; nlinarith only [f12]

theorem k_ge_Vi {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : UVCtx x F s t) :
    Vq F * (-Gm x 0 1) ≤ -Gm x 1 2 := k_ge_Vi_LH h.1 h.2.2.2.1 h.2.2.2.2

/-- mirror: `U j <= k` -/
theorem k_ge_Uj {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : UVCtx x F s t) :
    Uq F * (-Gm x 0 2) ≤ -Gm x 1 2 := by
  have := k_ge_Vi (uvctx_mirror h)
  rwa [Vq_sym, mgm01, mgm12] at this

end Minimality.LeafB.UV10
