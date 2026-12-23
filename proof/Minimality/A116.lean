module

public import Minimality.A103e

@[expose] public section

set_option autoImplicit false

/-!
# A116: guard `k > j`, closer F1 (view `T = alpha A + beta B - C`, up `{0,2}`, rim `0125`)
-/

namespace Minimality.A116

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym
open Minimality.B17 Minimality.Res236K
open Minimality.A59 Minimality.A46 Minimality.A88 Minimality.A65 Minimality.A95 Minimality.T24.ViewGen
open Minimality.A97 Minimality.A66 Minimality.A99 Minimality.A103 Minimality.A103c Minimality.A103e

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-- value of the facet-`t` form on the view `a A + b B - C` -/
private theorem fvT_116 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (a b : ℝ) :
    ⟪F.N t, V3_103 x a b (-1)⟫ = a * (F.f t (x 0) - F.f t (x 1)) + b * (F.f t (x 2) - F.f t (x 1))
      - (F.f t (x 6) - F.f t (x 1)) := by
  rw [fv_103]; ring

/-- the view lemma: facet signs of `T = alpha A + beta B - C` and the two rim comparisons -/
private theorem lexany_view_116 (c : Ctx F s t) (hK : 1 < Yf x 3 1 + Yf x 3 2)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (hs : α + β ≤ 1)
    (hU : α + Uq103 F * β < Vq103 F)
    (h6 : α * (F.f 6 (x 0) - F.f 6 (x 1)) + β * (F.f 6 (x 2) - F.f 6 (x 1)) <
      F.f 6 (x 6) - F.f 6 (x 1))
    (h1 : ⟪x 1, V3_103 x α β (-1)⟫ < ⟪x 0, V3_103 x α β (-1)⟫)
    (h2 : ⟪x 2, V3_103 x α β (-1)⟫ < ⟪x 5, V3_103 x α β (-1)⟫) : Gen.LexAny F := by
  have n2C : F.f 2 (x 6) - F.f 2 (x 1) < 0 := by
    have := n2_C_neg F c.hde (yf52_pos F); rwa [F.inner_sub] at this
  have A3 : 0 < -F.f 3 (x 1) := neg_pos.2 (F.neg 3 1 (by decide))
  have hUe : Uq103 F * (-F.f 3 (x 1)) = F.f 3 (x 2) - F.f 3 (x 1) := by
    unfold Uq103; exact div_mul_cancel₀ _ A3.ne'
  have hVe : Vq103 F * (-F.f 3 (x 1)) = F.f 3 (x 6) - F.f 3 (x 1) := by
    unfold Vq103; exact div_mul_cancel₀ _ A3.ne'
  have a7 := a7_103 F (A95.hp3 F) hK
  have hβ1 : β ≤ 1 := by linarith
  -- facet signs
  have s0 : 0 < ⟪F.N 0, V3_103 x α β (-1)⟫ := by
    rw [fvT_116, F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
    linarith [F.neg 0 6 (by decide)]
  have s2 : 0 < ⟪F.N 2, V3_103 x α β (-1)⟫ := by
    rw [fvT_116, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]
    have A2 : 0 < -F.f 2 (x 1) := neg_pos.2 (F.neg 2 1 (by decide))
    linarith only [mul_pos hα A2, mul_pos hβ A2, n2C, hα, A2, hβ]
  have s1 : ⟪F.N 1, V3_103 x α β (-1)⟫ < 0 := by
    rw [fvT_116, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
    linarith only [mul_pos hβ (neg_pos.2 (F.neg 1 2 (by decide))), hβ]
  have s3 : ⟪F.N 3, V3_103 x α β (-1)⟫ < 0 := by
    rw [fvT_116, F.zero 3 0 (by decide)]
    nlinarith only [mul_pos A3 (sub_pos.2 hU), hVe, A3, hU, hβ, hUe]
  have s4 : ⟪F.N 4, V3_103 x α β (-1)⟫ < 0 := by
    rw [fvT_116, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]
    have n41 := F.neg 4 1 (by decide)
    linarith only [mul_pos hβ (neg_pos.2 (F.neg 4 2 (by decide))),
      mul_nonneg (neg_pos.2 n41).le (sub_nonneg.2 hs), hβ, n41, hs]
  have s5 : ⟪F.N 5, V3_103 x α β (-1)⟫ < 0 := by
    rw [fvT_116, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
    linarith only [mul_pos hα (neg_pos.2 (F.neg 5 0 (by decide))), hα]
  have s6 : ⟪F.N 6, V3_103 x α β (-1)⟫ < 0 := by
    rw [fvT_116]; linarith
  have s7 : ⟪F.N 7, V3_103 x α β (-1)⟫ < 0 := by
    rw [fvT_116, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
    have n71 := F.neg 7 1 (by decide)
    linarith only [mul_pos hα (neg_pos.2 a7), mul_nonneg (neg_pos.2 n71).le (sub_nonneg.2 hβ1), hα,
      a7, n71, hβ1]
  have s8 : ⟪F.N 8, V3_103 x α β (-1)⟫ < 0 := by
    rw [fvT_116, F.zero 8 6 (by decide)]
    have n81 := F.neg 8 1 (by decide)
    linarith only [mul_pos hα (neg_pos.2 (F.neg 8 0 (by decide))),
      mul_pos hβ (neg_pos.2 (F.neg 8 2 (by decide))),
      mul_nonneg (neg_pos.2 n81).le (sub_nonneg.2 hs), hα, hβ, n81, hs]
  refine ⟨4, inferInstance, rim4_103, {0, 2}, {1, 3, 4, 5, 6, 7, 8}, V3_103 x α β (-1),
    V3_103 x 0 1 0, V3_103 x 1 0 0, by norm_num, rim4_103_inj,
    rim4_103_cyc, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact lp0_103 s0
    · exact lp0_103 s2
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lp0_103 (neg_pos.2 s1)
    · exact lp0_103 (neg_pos.2 s3)
    · exact lp0_103 (neg_pos.2 s4)
    · exact lp0_103 (neg_pos.2 s5)
    · exact lp0_103 (neg_pos.2 s6)
    · exact lp0_103 (neg_pos.2 s7)
    · exact lp0_103 (neg_pos.2 s8)
  · refine robUniLex_four_of_mixed ?_ ?_
    · exact ⟨((2 : ZMod 4), (3 : ZMod 4)), by decide,
        Or.inl (by dsimp only [rim4_103, Matrix.cons_val]; linarith)⟩
    · exact ⟨((0 : ZMod 4), (1 : ZMod 4)), by decide,
        Or.inl (by dsimp only [rim4_103, Matrix.cons_val]; linarith)⟩

/-- facet 6 at the view `V A - C`: `V a - c < 0` (as `fD6_103`, but as a plain inequality) -/
private theorem row6_116 (c : Ctx F s t) (hqe : Yf x 3 1 < Yf x 5 1) :
    Vq103 F * (F.f 6 (x 0) - F.f 6 (x 1)) - (F.f 6 (x 6) - F.f 6 (x 1)) < 0 := by
  have hU1 := Uq103_lt_one F
  have inc3 := inc_103 F 3 (Or.inl rfl)
  have inc5 := inc_103 F 5 (Or.inr rfl)
  have hE3 := ex_103 F 6 3
  have hE5 := ex_103 F 6 5
  have z62 := F.zero 6 2 (by decide)
  have z63 := F.zero 6 3 (by decide)
  have z65 := F.zero 6 5 (by decide)
  have n61 := F.neg 6 1 (by decide)
  rw [z63, z62] at hE3
  rw [z65, z62] at hE5
  have hβ0 : 0 < -F.f 6 (x 1) := neg_pos.2 n61
  have G1 : Yf x 3 0 * (F.f 6 (x 0) - F.f 6 (x 1)) + Yf x 3 2 * (F.f 6 (x 6) - F.f 6 (x 1)) =
      (1 - Yf x 3 1) * (-F.f 6 (x 1)) := by linarith [hE3]
  have G2 : Yf x 5 0 * (F.f 6 (x 0) - F.f 6 (x 1)) + Yf x 5 2 * (F.f 6 (x 6) - F.f 6 (x 1)) =
      (1 - Yf x 5 1) * (-F.f 6 (x 1)) := by linarith [hE5]
  exact d6_pure_103 (yf50_pos F) (yf52_pos F) hβ0 (f_lt_r c) c.dp hU1 hqe G1 G2 inc3 inc5

/-- the closer F1 for `k > j`: view `T = alpha A + beta B - C` with `alpha = V - (|U|+1) delta`, `beta = delta`.
Residual scalar condition `hE` (Gram names, `V = Vq103 F`):
`f y - d j - (e-1) k < V (d g - (e-1) i - f j)`, with `(d,e,f) = Yf x 5`. -/
theorem f1_closed_116 (c : Ctx F s t) (hp1 : Yf x 3 0 < 1) (hqe : Yf x 3 1 < Yf x 5 1)
    (g i j k y : ℝ) (hg : Gm x 0 0 = g * Gm x 1 1) (hi : Gm x 0 1 = -(i * Gm x 1 1))
    (hj : Gm x 0 2 = -(j * Gm x 1 1)) (hk : Gm x 1 2 = -(k * Gm x 1 1)) (hy : Gm x 2 2 = y * Gm x 1 1)
    (hkj : Gm x 1 2 < Gm x 0 2)
    (hE : Yf x 5 2 * y - Yf x 5 0 * j - (Yf x 5 1 - 1) * k <
      Vq103 F * (Yf x 5 0 * g - (Yf x 5 1 - 1) * i - Yf x 5 2 * j)) : Gen.LexAny F := by
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F c.hCR.1
  have g22 := Gm22_pos (x := x) F
  obtain ⟨m, h, hm, hh, -, hmh, -, -⟩ := foot_kj c
  have hK : 1 < Yf x 3 1 + Yf x 3 2 := by linarith only [hmh, hm, hh]
  have hV := Vq103_pos c hp1
  have hV1 := Vq103_lt_one F
  have hU1 := Uq103_lt_one F
  have hi0 : 0 ≤ i := by
    by_contra hn; push Not at hn
    rw [hi] at g01; linarith only [g01, mul_pos (neg_pos.2 hn) g11]
  have hj0 : 0 ≤ j := by
    by_contra hn; push Not at hn
    rw [hj] at g02; linarith only [g02, mul_pos (neg_pos.2 hn) g11]
  have hjk : j < k := by
    rw [hk, hj] at hkj
    by_contra hn; push Not at hn
    linarith only [hkj, mul_le_mul_of_nonneg_right hn g11.le]
  have hk0 : 0 < k := lt_of_le_of_lt hj0 hjk
  have hg0 : 0 < g := by
    rw [hg] at g00; exact pos_of_mul_pos_left g00 g11.le
  have hy0 : 0 < y := by
    rw [hy] at g22; exact pos_of_mul_pos_left g22 g11.le
  set d := Yf x 5 0 with hd_def
  set e := Yf x 5 1 with he_def
  set f := Yf x 5 2 with hf_def
  set V := Vq103 F with hV_def
  set U := Uq103 F with hU_def
  have hd := yf50_pos F
  have hf := yf52_pos F
  have r6 := row6_116 c hqe
  have B6 : 0 < -F.f 6 (x 1) := neg_pos.2 (F.neg 6 1 (by decide))
  -- coefficients
  set a6 := F.f 6 (x 0) - F.f 6 (x 1) with ha6
  set c6 := F.f 6 (x 6) - F.f 6 (x 1) with hc6
  set Aα := d * g - (e - 1) * i - f * j with hAα
  set Aβ := -d * i + (e - 1) - f * k with hAβ
  have hu1 : 0 < |U| + 1 := by positivity
  obtain ⟨z, hz, hall⟩ := small_list
    [ (V, -(|U| + 1)), (1 - V, |U|), (c6 - V * a6, (|U| + 1) * a6 - (-F.f 6 (x 1))),
      (V * Aα + d * j + (e - 1) * k - f * y, Aβ - (|U| + 1) * Aα),
      (g * V + j, -(g * (|U| + 1)) - i) ]
    (by
      intro ab hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl | rfl | rfl | rfl <;> dsimp only
      · exact hV
      · linarith
      · linarith
      · linarith only [hE]
      · linarith only [mul_pos hg0 hV, hj0, hg0, hV])
  have P1 := hall z hz le_rfl (V, -(|U| + 1)) (by simp)
  have P3 := hall z hz le_rfl (1 - V, |U|) (by simp)
  have P4 := hall z hz le_rfl (c6 - V * a6, (|U| + 1) * a6 - (-F.f 6 (x 1))) (by simp)
  have P5 := hall z hz le_rfl (V * Aα + d * j + (e - 1) * k - f * y, Aβ - (|U| + 1) * Aα) (by simp)
  have P6 := hall z hz le_rfl (g * V + j, -(g * (|U| + 1)) - i) (by simp)
  dsimp only at P1 P3 P4 P5 P6
  obtain ⟨α, hαd⟩ : ∃ α, α = V - (|U| + 1) * z := ⟨_, rfl⟩
  have hα : 0 < α := by rw [hαd]; linarith only [P1]
  have hU : α + U * z < V := by
    rw [hαd]
    have := mul_pos hz (by linarith [le_abs_self U] : 0 < |U| + 1 - U)
    linarith only [this]
  have h4 : α + z ≤ 1 := by rw [hαd]; linarith only [P3]
  have h6 : α * a6 + z * (F.f 6 (x 2) - F.f 6 (x 1)) < c6 := by
    rw [F.zero 6 2 (by decide), hαd]; linarith only [P4]
  -- the two rim comparisons
  set T := V3_103 x α z (-1) with hT
  have e01 : x 0 - x 1 = V3_103 x 1 0 0 := by unfold V3_103; module
  have e25 : x 5 - x 2 = V3_103 x d (e - 1) f := by
    unfold V3_103
    rw [show x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) by abel, a88_xi_eq F 5]; module
  have l1 : ⟪x 1, T⟫ < ⟪x 0, T⟫ := by
    have key : ⟪V3_103 x 1 0 0, T⟫ = Gm x 1 1 * (g * α - i * z + j) := by
      rw [hT, ipV_103, hg, hi, hj]; ring
    have : 0 < ⟪x 0 - x 1, T⟫ := by
      rw [e01, key]
      refine mul_pos g11 ?_
      rw [hαd]; linarith only [P6]
    rw [inner_sub_left] at this; linarith only [this]
  have l2 : ⟪x 2, T⟫ < ⟪x 5, T⟫ := by
    have key : ⟪V3_103 x d (e - 1) f, T⟫ = Gm x 1 1 * (d * (g * α - i * z + j) +
        (e - 1) * (-i * α + z + k) + f * (-j * α - k * z - y)) := by
      rw [hT, ipV_103, hg, hi, hj, hk, hy]; ring
    have : 0 < ⟪x 5 - x 2, T⟫ := by
      rw [e25, key]
      refine mul_pos g11 ?_
      rw [hαd]; rw [hAα, hAβ] at P5; linarith only [P5]
    rw [inner_sub_left] at this; linarith only [this]
  exact lexany_view_116 c hK α z hα hz h4 hU h6 l1 l2

end Minimality.A116
