module

public import Minimality.TailFacetTieTau

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace
open Finset

namespace Minimality.TailFacetTieZ8

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.M4 Minimality.T24.A7 Minimality.T24.A10
  Minimality.T24.A8 Minimality.T24.Q24 Minimality.T24 Minimality.T24.A15 Minimality.T24.A20
  Minimality.TailFacetTieWeak Minimality.TailFacetTieZ Minimality.TailFacetTieRes
  Minimality.Frame Minimality.TailFacetTieTau

variable {x : Fin 7 → ℝ³}

theorem l7_view_Z_gen' (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hdep : 1 ≤ t ∨ (1 - t) * ⟪x 6 - x 0, l7 F⟫ < s * ⟪x 4 - x 0, l7 F⟫)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h0 : ⟪F.N 0, x 3 - x 6⟫ = 0)
    (h16 : ⟪x 6, x 3 - x 6⟫ ≤ ⟪x 1, x 3 - x 6⟫) (h02 : ⟪x 0, x 3 - x 6⟫ = ⟪x 2, x 3 - x 6⟫)
    (h04 : ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫)
    (h7 : 0 < ⟪F.N 7, x 4 - x 0⟫) (hW : 0 ≤ ⟪x 2 - x 0, l7 F⟫) (hN1 : ⟪F.N 1, l7 F⟫ ≤ 0) :
    Gen.LexAny F := by
  rw [inner_sub_left, inner_sub_left] at hdep
  have hc3 := Minimality.TailTies.obl_eq_one_of_N0 F h0
  have z6 := z6_lt_z0 F hc3 h16 h02
  have hDl := d_l7_pos F h7.le hW
  obtain ⟨κ, α, β, γ, hκ, hα, hβ, E⟩ := decomp6_pos F hc3 h02 h04 z6
  have hwl : ⟪x 3, l7 F⟫ = ⟪x 6, l7 F⟫ := by
    have a : ⟪x 3 - x 6, x 4 - x 0⟫ = 0 := by
      rw [real_inner_comm, inner_sub_left, ← h04]; ring
    have b : ⟪x 3 - x 6, x 2 - x 0⟫ = 0 := by
      rw [real_inner_comm, inner_sub_left, ← h02]; ring
    have c : ⟪x 3 - x 6, l7 F⟫ = 0 := by rw [inner_l7, a, b]; ring
    rw [inner_sub_left] at c; linarith
  rw [inner_sub_left] at hDl hW
  have El := congrArg (fun v => ⟪v, l7 F⟫) E
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at El
  rw [hwl, sub_self, mul_zero, sub_zero] at El
  have hZ6 : 0 < ⟪x 6, l7 F⟫ - ⟪x 0, l7 F⟫ := by
    have : 0 < κ * (⟪x 6, l7 F⟫ - ⟪x 0, l7 F⟫) := by
      rw [El]; nlinarith [mul_pos hβ hDl, mul_nonneg hα.le hW]
    exact pos_of_mul_pos_right this hκ.le
  have Eq := congrArg (fun v => ⟪v, l7 F⟫) hq
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at Eq
  have h35 : 0 < ⟪x 3, l7 F⟫ - ⟪x 5, l7 F⟫ := by
    have key : t * (⟪x 3, l7 F⟫ - ⟪x 5, l7 F⟫) =
        (t - 1) * (⟪x 6, l7 F⟫ - ⟪x 0, l7 F⟫) + s * (⟪x 4, l7 F⟫ - ⟪x 0, l7 F⟫) := by
      linear_combination Eq + (t - 1) * hwl
    have hpos : 0 < t * (⟪x 3, l7 F⟫ - ⟪x 5, l7 F⟫) := by
      rw [key]
      rcases hdep with ht1 | hd
      · nlinarith [mul_nonneg (sub_nonneg.2 ht1) hZ6.le, mul_pos hs hDl]
      · linarith
    exact pos_of_mul_pos_right hpos ht.le
  have hk : ∀ k : Fin 9, F.f k (x 3) - F.f k (x 0) =
      s * (F.f k (x 4) - F.f k (x 0)) + t * (F.f k (x 5) - F.f k (x 0)) := by
    intro k
    have := congrArg (fun v => ⟪F.N k, v⟫) hq
    simp only [inner_add_right, real_inner_smul_right, S0xFac.inner_sub] at this
    exact this
  have n7d : 0 < F.f 7 (x 4) - F.f 7 (x 0) := by rw [← F.inner_sub]; exact h7
  have f7 := n7_l7 F
  have f8 := n8_l7 F h7.le
  have f2 : ⟪F.N 2, l7 F⟫ < 0 := by
    rw [fac_l7, F.zero 7 2 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)]
    nlinarith [mul_pos (neg_pos.2 (F.neg 7 0 (by decide))) (neg_pos.2 (F.neg 2 4 (by decide)))]
  have f6 : ⟪F.N 6, l7 F⟫ < 0 := by
    have h6 := hk 6
    have h7' := hk 7
    rw [F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at h6
    rw [F.zero 7 3 (by decide)] at h7'
    rw [fac_l7, F.zero 7 2 (by decide), F.zero 6 2 (by decide)]
    have key : s * ((0 - F.f 7 (x 0)) * (F.f 6 (x 4) - F.f 6 (x 0)) -
        (F.f 7 (x 4) - F.f 7 (x 0)) * (0 - F.f 6 (x 0))) =
        -(t * (F.f 7 (x 5) * F.f 6 (x 0))) := by
      linear_combination (F.f 7 (x 0)) * h6 - F.f 6 (x 0) * h7'
    have hp : 0 < t * (F.f 7 (x 5) * F.f 6 (x 0)) :=
      mul_pos ht (mul_pos_of_neg_of_neg (F.neg 7 5 (by decide)) (F.neg 6 0 (by decide)))
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hs.le hn]
  have f34 : ∀ k : Fin 9, k = 3 ∨ k = 4 →
      LexPos3 (-⟪F.N k, -l7 F⟫) (-⟪F.N k, x 6 - x 4⟫) (-⟪F.N k, x 3 - x 6⟫) := by
    intro k hk'
    have z0 : F.f k (x 0) = 0 := by rcases hk' with rfl | rfl <;> exact F.zero _ 0 (by decide)
    have z4 : F.f k (x 4) = 0 := by rcases hk' with rfl | rfl <;> exact F.zero _ 4 (by decide)
    have n2 : F.f k (x 2) < 0 := by rcases hk' with rfl | rfl <;> exact F.neg _ 2 (by decide)
    have key : 0 < ⟪F.N k, l7 F⟫ := by
      rw [fac_l7, z0, z4, F.zero 7 2 (by decide)]
      nlinarith [mul_pos n7d (neg_pos.2 n2)]
    left; rw [inner_neg_right, neg_neg]; exact key
  have hA : Minimality.GenQuad.LexClause (x 6) (x 5) (x 0) (x 3) (-l7 F) (x 6 - x 4) (x 3 - x 6) := by
    refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    show 0 < ⟪x 5, -l7 F⟫ - ⟪x 3, -l7 F⟫
    rw [inner_neg_right, inner_neg_right]; linarith
  have hB : Minimality.GenQuad.LexClause (x 0) (x 3) (x 6) (x 5) (-l7 F) (x 6 - x 4) (x 3 - x 6) := by
    refine Or.inl (Or.inl ?_)
    show 0 < ⟪x 0, -l7 F⟫ - ⟪x 6, -l7 F⟫
    rw [inner_neg_right, inner_neg_right]; linarith
  have g1 : LexPos3 ⟪F.N 1, -l7 F⟫ ⟪F.N 1, x 6 - x 4⟫ ⟪F.N 1, x 3 - x 6⟫ := by
    rcases hN1.lt_or_eq with h | h
    · left; rw [inner_neg_right]; linarith
    · right
      refine ⟨by rw [inner_neg_right, h, neg_zero], Or.inl ?_⟩
      rw [F.inner_sub, F.zero 1 6 (by decide)]
      linarith [F.neg 1 4 (by decide)]
  have g2 : 0 < ⟪F.N 2, -l7 F⟫ := by rw [inner_neg_right]; linarith
  have g6 : 0 < ⟪F.N 6, -l7 F⟫ := by rw [inner_neg_right]; linarith
  have g7 : LexPos3 ⟪F.N 7, -l7 F⟫ ⟪F.N 7, x 6 - x 4⟫ ⟪F.N 7, x 3 - x 6⟫ := by
    right
    refine ⟨by rw [inner_neg_right, f7, neg_zero], Or.inl ?_⟩
    rw [F.inner_sub, F.zero 7 6 (by decide)]
    linarith [F.neg 7 4 (by decide)]
  have g8 : 0 < -⟪F.N 8, -l7 F⟫ := by rw [inner_neg_right, neg_neg]; exact f8
  exact closeW_k4 F cL0635_inj cycL0635 (-l7 F) (x 6 - x 4) (x 3 - x 6)
    (fun k hk => by
      fin_cases k <;> simp at hk
      · exact g1
      · exact Or.inl g2
      · exact Or.inl g6
      · exact g7)
    (fun k hk => by
      fin_cases k <;> simp at hk
      · exact f34 3 (Or.inl rfl)
      · exact f34 4 (Or.inr rfl)
      · exact Or.inl g8)
    hA hB

theorem zcase' (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h0 : ⟪F.N 0, x 3 - x 6⟫ = 0)
    (hO : Minimality.H24K.SAT.OB1 x) (hno : ¬ Minimality.T24.Z0.FacetCellF F)
    (hnl : ¬ Gen.LexAny F)
    (hz : ⟪x 0, x 3 - x 6⟫ = ⟪x 2, x 3 - x 6⟫) (h04 : ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫)
    (h7 : 0 < ⟪F.N 7, x 4 - x 0⟫) :
    F.f 0 (x 6) < F.f 0 (x 4) := by
  have hc3 := Minimality.TailTies.obl_eq_one_of_N0 F h0
  have h16 := Minimality.TailFacetTieWeak.h16_of_ob1 F hO hc3
  have hW : 0 ≤ ⟪x 2 - x 0, l7 F⟫ := by
    by_contra hn; push Not at hn; exact hnl (w_view_Z F h0 h16 hz h7.le hn)
  have hN1 : ⟪F.N 1, l7 F⟫ ≤ 0 := by
    by_contra hn; push Not at hn
    obtain ⟨_, hc⟩ := z_corner F hs ht hq h0 hO hz h04 hn.le
    obtain ⟨a, _, _⟩ := hc hW
    linarith
  by_cases ht1 : 1 ≤ t
  · exact absurd (l7_view_Z_gen' F hs ht (Or.inl ht1) hq h0 h16 hz h04 h7 hW hN1) hnl
  by_cases hd : (1 - t) * ⟪x 6 - x 0, l7 F⟫ < s * ⟪x 4 - x 0, l7 F⟫
  · exact absurd (l7_view_Z_gen' F hs ht (Or.inr hd) hq h0 h16 hz h04 h7 hW hN1) hnl
  push Not at ht1 hd
  obtain ⟨hf, _⟩ := z_tlt1 F hs ht hq h0 hno hz h04 h7.le hW hd
  have hr := Minimality.TailFacetTieIds.r_one F hs ht hq h0
  obtain ⟨_, _, e32⟩ := Minimality.TailFacetTieIds.frameCoords F hs ht hq
  rw [hr, hf] at e32
  have hc : frameY x 1 0 2 6 4 2 < 1 := by
    by_contra hn; push Not at hn
    nlinarith [mul_le_mul_of_nonneg_left hn hs.le]
  have a04 := Minimality.FacetCell236.affine_f F hs ht hq 0 4
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at a04
  have f6 := F.neg 0 6 (by decide)
  nlinarith [mul_pos (sub_pos.2 hc) (neg_pos.2 f6)]

def TailFacetTieW63Open8 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    Minimality.T24.Corner.CoreRestDomain x F s t → Minimality.TailSplit.Tail x →
    ⟪F.N 0, x 3 - x 6⟫ = 0 →
    ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫ → ⟪x 1, x 3 - x 6⟫ ≤ ⟪x 0, x 3 - x 6⟫ →
    ⟪x 0, x 3 - x 6⟫ ≤ ⟪x 2, x 3 - x 6⟫ →
    (¬ ∃ d1 : ℝ³, ⟪F.N 0, d1⟫ < 0 ∧ 0 < ⟪F.N 8, d1⟫ ∧ ⟪x 4 - x 0, d1⟫ < 0 ∧
        (0 < ⟪F.N 7, d1⟫ ∨ ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫)) →
    F.f 0 (x 6) ≤ F.f 0 (x 4) →
      IsRupert (univ.image x)

theorem W63Open7_of8 (h : TailFacetTieW63Open8) : TailFacetTieW63Open7 := by
  intro x F s t hdom hT h0 h04 h10 h02 hns hX
  by_contra hR
  have hres := Minimality.ChamberRes.chamberRes24_of_dom hdom hR
  have hnl : ¬ Gen.LexAny F := hdom.2.1.1.2.2.2.1
  have hno : ¬ Minimality.T24.Z0.FacetCellF F := hdom.2.1.1.2.1
  have hch := Minimality.T24.chamber24_of_hole hdom
  have hst := hch.hst
  have hdom0 := hdom
  obtain ⟨hO, _, _, _, hs, ht, hq, _⟩ := hdom
  have h7 := n7_pos_of_lamD F hs ht hq h0 hres.lamD
  apply hR
  refine h x F s t hdom0 hT h0 h04 h10 h02 hns ?_
  rcases hX with ⟨hz, _⟩ | hf
  · exact (zcase' F hs ht hst hq h0 hO hno hnl hz h04 h7).le
  · exact hf

end Minimality.TailFacetTieZ8
