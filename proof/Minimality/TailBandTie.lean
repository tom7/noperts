module

public import Minimality.TailBandC3

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Minimality.TailBandTie

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality Minimality.MidQuad Minimality.MidQuad2 Minimality.T24 Minimality.T24.TailCerts Minimality.T24.ResidueRows Minimality.TailSplit Minimality.T24.Corner Minimality.TailLam2Split Minimality.TailBandTies Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.Frame Minimality.T24.SAT Minimality.UnionQuad Minimality.TailBand Minimality.TailBandTriple Minimality.T24.Z0 Minimality.TailBandC3

section facets

variable {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)

theorem bt_PR (hc3 : F.f 7 (x 0) = F.f 7 (x 4)) : WW F = PP F + RR F := by
  have h := r7 F
  rw [← hc3, sub_self, mul_zero] at h
  have h1 : 0 < NN F * (-F.f 7 (x 0)) := mul_pos (NN_pos F) (neg_pos.2 (fn F 7 0))
  have h2 : (NN F * (-F.f 7 (x 0))) * (PP F + RR F - WW F) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 h1.ne'
  · linarith

theorem bt_bb (hc3 : F.f 7 (x 0) = F.f 7 (x 4)) : bb F = (-F.f 7 (x 0)) • (x 4 - x 0) := by
  have : F.f 7 (x 4) - F.f 7 (x 0) = 0 := by linarith
  rw [hb_expand F, this]; simp

theorem bt_d2_pos {s t : ℝ} (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (T1 : ⟪x 0 - x 2, x 6 - x 3⟫ = 0) (T2 : ⟪x 0 - x 4, x 6 - x 3⟫ = 0)
    (BT1 : 0 ≤ ⟪x 0 - x 2, x 2 - x 3⟫)
    (hC : ⟪F.N 2, x 6 - x 3⟫ < 0) (hc3 : F.f 7 (x 0) = F.f 7 (x 4)) :
    0 < ⟪x 5 - x 0, bb F⟫ := by
  have a0 : ⟪x 2 - x 0, x 6 - x 3⟫ = 0 := tie_neg T1
  have e0 : ⟪x 4 - x 0, x 6 - x 3⟫ = 0 := tie_neg T2
  have a0' : ⟪x 6 - x 3, x 2 - x 0⟫ = 0 := inner_swap_zero a0
  have e0' : ⟪x 6 - x 3, x 4 - x 0⟫ = 0 := inner_swap_zero e0
  have c_ea : ⟪x 4 - x 0, x 2 - x 0⟫ = ⟪x 2 - x 0, x 4 - x 0⟫ := real_inner_comm _ _
  have c_ag : ⟪x 2 - x 0, x 3 - x 0⟫ = ⟪x 3 - x 0, x 2 - x 0⟫ := real_inner_comm _ _
  have hW := bt_PR F hc3
  have hA := vec3_inner F (x 2 - x 0)
  have hE := vec3_inner F (x 4 - x 0)
  rw [c_ea, a0', hW] at hA
  rw [e0', hW] at hE
  have hf2 : F.f 2 (x 3) = s * F.f 2 (x 4) := by
    have := congrArg (fun v => ⟪F.N 2, v⟫) hx3
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub, fz F 2 0, fz F 2 5] at this
    linarith
  have hK := KAP_pos F
  have hN := NN_pos F
  have hPR : 0 < PP F + RR F := add_pos (PP_pos F) (RR_pos F)
  have b1 : ⟪x 0 - x 2, x 2 - x 3⟫ = -⟪x 2 - x 0, x 2 - x 0⟫ + ⟪x 3 - x 0, x 2 - x 0⟫ := by
    have q1 : x 0 - x 2 = -(x 2 - x 0) := by abel
    have q2 : x 2 - x 3 = (x 2 - x 0) - (x 3 - x 0) := by abel
    rw [q1, q2, inner_neg_left, inner_sub_right, c_ag]; ring
  rw [b1] at BT1
  have hAE0 : KAP F * ⟪x 2 - x 0, x 4 - x 0⟫ =
      NN F * (PP F + RR F) * (-⟪x 2 - x 0, x 2 - x 0⟫ + ⟪x 3 - x 0, x 2 - x 0⟫) := by
    linear_combination (-1 : ℝ) * hA
  have hAE : 0 ≤ ⟪x 2 - x 0, x 4 - x 0⟫ := by
    by_contra hn
    push Not at hn
    have h1 := mul_neg_of_pos_of_neg hK hn
    have h2 := mul_nonneg (mul_pos hN hPR).le BT1
    linarith
  have hee : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.2 (by
    intro h
    have : x 4 = x 0 := sub_eq_zero.1 h
    exact absurd this (Minimality.T24.ViewGen.sub_ne_zero_of_ne F (a := 4) (b := 0) (by decide) |> fun h' => by
      intro hh; exact h' (sub_eq_zero.2 hh)))
  have hband : 0 < F.f 2 (x 3) - F.f 2 (x 6) := by
    rw [F.inner_sub] at hC; linarith
  have h5 : t • (x 5 - x 0) = (x 3 - x 0) - s • (x 4 - x 0) := by rw [hx3]; abel
  have h6 : t * ⟪x 5 - x 0, x 4 - x 0⟫ = ⟪x 3 - x 0, x 4 - x 0⟫ - s * ⟪x 4 - x 0, x 4 - x 0⟫ := by
    rw [← real_inner_smul_left, h5, inner_sub_left, real_inner_smul_left]
  have hD : NN F * (PP F + RR F) * (t * ⟪x 5 - x 0, x 4 - x 0⟫) =
      NN F * (PP F + RR F) * ⟪x 2 - x 0, x 4 - x 0⟫ +
        RR F * (F.f 2 (x 3) - F.f 2 (x 6)) * ⟪x 4 - x 0, x 4 - x 0⟫ := by
    rw [h6]
    simp only [NN, KAP] at hE ⊢
    linear_combination hE - (PP F + RR F) * ⟪x 4 - x 0, x 4 - x 0⟫ * hf2
  have hpos : 0 < NN F * (PP F + RR F) * (t * ⟪x 5 - x 0, x 4 - x 0⟫) := by
    rw [hD]
    have := mul_nonneg (mul_pos hN hPR).le hAE
    have := mul_pos (mul_pos (RR_pos F) hband) hee
    linarith
  have hDpos : 0 < ⟪x 5 - x 0, x 4 - x 0⟫ := by
    by_contra hn
    push Not at hn
    have := mul_nonpos_of_nonneg_of_nonpos ht.le hn
    have := mul_nonpos_of_nonneg_of_nonpos (mul_pos hN hPR).le this
    linarith
  rw [bt_bb F hc3, real_inner_smul_right]
  exact mul_pos (neg_pos.2 (fn F 7 0)) hDpos

theorem lexAny_bandTriple_tie {s t : ℝ} (C : TailCtx x F s t) (hC : ⟪F.N 2, x 6 - x 3⟫ < 0)
    (hb : BandTriple x) (hc3 : F.f 7 (x 0) = F.f 7 (x 4)) : Minimality.T24.RCell.LexAny F := by
  obtain ⟨T1, T2, -, BT1, -, -⟩ := hb
  have hD2 := bt_d2_pos F C.ht C.hx3 T1 T2 BT1 hC hc3
  have hf2 := f2_bb' F C.hE
  have hf6 := f6_bb' F C.hE
  have hn2 : ⟪F.N 2, bb F⟫ < 0 := by
    have hp := par_bb F (F.N 2)
    by_contra hn
    push Not at hn
    have h1 := mul_nonpos_of_nonneg_of_nonpos hn (n8_bb'_neg F).le
    have h2 := mul_pos hf2 (n8_bb_pos F)
    linarith
  have hn6 : ⟪F.N 6, bb F⟫ < 0 := by
    have hp := par_bb F (F.N 6)
    by_contra hn
    push Not at hn
    have h1 := mul_nonpos_of_nonneg_of_nonpos hn (n8_bb'_neg F).le
    have h2 := mul_pos hf6 (n8_bb_pos F)
    linarith
  have hd1 : ⟪x 3 - x 6, bb F⟫ = 0 := by
    rw [d1_eq F T2]; rw [hc3]; ring
  have hd1b : ⟪x 3 - x 6, x 0 - x 2⟫ = 0 := by
    have : x 3 - x 6 = -(x 6 - x 3) := by abel
    rw [this, inner_neg_left, real_inner_comm, T1, neg_zero]
  have hu : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := by
    apply real_inner_self_pos.2
    have := u_ne F
    intro h; apply this
    have : x 3 - x 6 = -(x 6 - x 3) := by abel
    rw [this] at h
    exact neg_eq_zero.1 h
  refine ⟨4, inferInstance, cyc4, {3, 4, 8}, {1, 2, 6, 7}, bb F, x 0 - x 2, x 3 - x 6, le_refl _,
    cyc4_inj, cyc4_ud, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · refine Or.inr ⟨by rw [n3_bb, hc3]; ring, Or.inl ?_⟩
      rw [F.inner_sub, fz F 3 0]; linarith [fn F 3 2]
    · exact Or.inr ⟨n4_bb F, Or.inl (by rw [F.inner_sub, fz F 4 0]; linarith [fn F 4 2])⟩
    · exact Or.inl (n8_bb_pos F)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 (n1_bb_neg F))
    · exact Or.inl (neg_pos.2 hn2)
    · exact Or.inl (neg_pos.2 hn6)
    · exact Or.inr ⟨by rw [n7_bb]; simp,
        Or.inl (by rw [F.inner_sub, fz F 7 2]; linarith [fn F 7 0])⟩
  · refine Minimality.LexCell.robUniLex_four_of_mixed ⟨(0, 1), by decide, ?_⟩ ⟨(2, 3), by decide, ?_⟩
    · exact Or.inl (by
        show 0 < ⟪x 5, bb F⟫ - ⟪x 0, bb F⟫
        rw [← inner_sub_left]; exact hD2)
    · show Minimality.LexCell.LexPos3 (⟪x 3, bb F⟫ - ⟪x 6, bb F⟫)
        (⟪x 3, x 0 - x 2⟫ - ⟪x 6, x 0 - x 2⟫) (⟪x 3, x 3 - x 6⟫ - ⟪x 6, x 3 - x 6⟫)
      rw [← inner_sub_left, ← inner_sub_left, ← inner_sub_left]
      exact Or.inr ⟨hd1, Or.inr ⟨hd1b, hu⟩⟩

theorem isRupert_bandTriple_tie {s t : ℝ} (C : TailCtx x F s t) (hC : ⟪F.N 2, x 6 - x 3⟫ < 0)
    (hb : BandTriple x) (hc3 : F.f 7 (x 0) = F.f 7 (x 4)) : IsRupert (univ.image x) :=
  Minimality.T24.RCell.lexAny_isRupert F (lexAny_bandTriple_tie F C hC hb hc3)

end facets

theorem tailBandTripleC3Tie_proof : TailBandC3.TailBandTripleC3TieOpen := by
  intro x F s t hdom hT hr hL hC hb heq
  exact isRupert_bandTriple_tie F (tailCtx_of hdom hT) hC hb heq

end Minimality.TailBandTie
