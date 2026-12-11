/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OffBandSeamTie
public import Minimality.TailBandTie

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Minimality.TailGen1211

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.MidAssembly
  Minimality.T24.Corner Minimality.T24.Sym Minimality.TailWire Minimality.TailSplit
  Minimality.OffBandWlog Minimality.HeadMirrorMid
  Minimality.TailBandTies Minimality.TailBandTriple Minimality.TailBandC3 Minimality.TailBandTie

/-! ### (1) Generalized `OffBandSeamTie.offBandSeamTie_of` -/

/-- `OffBandSeamTie` only needs `CoreRestDomain x F s t` and `gdet (x ∘ pi24) = 0`. -/
theorem rupert_of_mirror_seam (hS : OpenSeven.SeamT1GeNeg')
    {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) (hg : gdet (x ∘ pi24) = 0) :
    IsRupert (univ.image x) := by
  rcases mirror_dom' hdom with hR | ⟨G, _, hd⟩
  · exact hR
  obtain ⟨_, hH, _, _, hs, ht, hx3, _⟩ := hd
  have hb : 1 < b3 (x ∘ pi24) :=
    tail_b3_of_g G hH.1.1 hs ht hx3 hg.le
  exact head_mirror_middle hS hdom hb hg.ge

/-- One-line derivation of `OffBandSeamTie.offBandSeamTie_of`. -/
theorem offBandSeamTie_of' (hS : OpenSeven.SeamT1GeNeg') : OffBandSeamTie :=
  fun _ _ _ _ hdom _ _ _ _ _ hg => rupert_of_mirror_seam hS hdom hg

/-! ### (2) Generalized `TailBandTie.isRupert_bandTriple_tie` and `TailBandC3.isRupert_bandTriple_C3` -/

/-- `TailBandTie.isRupert_bandTriple_tie` generalized: drops `T3, BT2, BT3` and unused `TailCtx` fields. -/
theorem isRupert_bandTriple_tie_gen {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hE : 0 < ⟪F.N 4, x 2 - x 3⟫) (hC : ⟪F.N 2, x 6 - x 3⟫ < 0)
    (T1 : ⟪x 0 - x 2, x 6 - x 3⟫ = 0) (T2 : ⟪x 0 - x 4, x 6 - x 3⟫ = 0)
    (BT1 : 0 ≤ ⟪x 0 - x 2, x 2 - x 3⟫) (hc3 : F.f 7 (x 0) = F.f 7 (x 4)) :
    IsRupert (univ.image x) := by
  have hD2 := bt_d2_pos F ht hx3 T1 T2 BT1 hC hc3
  have hf2 := f2_bb' F hE
  have hf6 := f6_bb' F hE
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
  refine Minimality.T24.RCell.lexAny_isRupert F
    ⟨4, inferInstance, cyc4, {3, 4, 8}, {1, 2, 6, 7}, bb F, x 0 - x 2, x 3 - x 6, le_refl _,
      cyc4_inj, cyc4_ud, ?_, ?_, ?_⟩
  · intro t ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl
    · refine Or.inr ⟨by rw [n3_bb, hc3]; ring, Or.inl ?_⟩
      rw [F.inner_sub, fz F 3 0]; linarith [fn F 3 2]
    · exact Or.inr ⟨n4_bb F, Or.inl (by rw [F.inner_sub, fz F 4 0]; linarith [fn F 4 2])⟩
    · exact Or.inl (n8_bb_pos F)
  · intro t ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl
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

/-- One-line derivation of `TailBandTie.isRupert_bandTriple_tie`. -/
theorem isRupert_bandTriple_tie' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (C : TailCtx x F s t) (hC : ⟪F.N 2, x 6 - x 3⟫ < 0)
    (hb : BandTriple x) (hc3 : F.f 7 (x 0) = F.f 7 (x 4)) : IsRupert (univ.image x) :=
  isRupert_bandTriple_tie_gen F C.ht C.hx3 C.hE hC hb.1 hb.2.1 hb.2.2.2.1 hc3

/-- `TailBandC3.isRupert_bandTriple_C3` generalized: drops `T3, BT2` and unused `TailCtx` fields. -/
theorem isRupert_bandTriple_C3_gen {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hE : 0 < ⟪F.N 4, x 2 - x 3⟫) (hC : ⟪F.N 2, x 6 - x 3⟫ < 0)
    (T1 : ⟪x 0 - x 2, x 6 - x 3⟫ = 0) (T2 : ⟪x 0 - x 4, x 6 - x 3⟫ = 0)
    (BT1 : 0 ≤ ⟪x 0 - x 2, x 2 - x 3⟫) (BT3 : 0 ≤ ⟪x 0 - x 4, x 2 - x 3⟫)
    (hc3 : F.f 7 (x 0) < F.f 7 (x 4)) :
    IsRupert (univ.image x) := by
  have hD2 := d2_pos F ht hx3 T1 T2 BT1 BT3 hC hc3
  have hh := h_pos F T1 T2
  have hD1 : 0 < ⟪x 3 - x 6, bb F⟫ := by
    rw [d1_eq F T2]; exact mul_pos (by linarith) hh
  have hf2 := f2_bb' F hE
  have hf6 := f6_bb' F hE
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
  refine Minimality.T24.RCell.lexAny_isRupert F
    ⟨4, inferInstance, cyc4, {3, 4, 8}, {1, 2, 6, 7}, bb F, x 0 - x 2, 0, le_refl _,
      cyc4_inj, cyc4_ud, ?_, ?_, ?_⟩
  · intro t ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl
    · exact Or.inl (by rw [n3_bb]; exact mul_pos_of_neg_of_neg (fn F 3 6) (by linarith))
    · exact Or.inr ⟨n4_bb F, Or.inl (by rw [F.inner_sub, fz F 4 0]; linarith [fn F 4 2])⟩
    · exact Or.inl (n8_bb_pos F)
  · intro t ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 (n1_bb_neg F))
    · exact Or.inl (neg_pos.2 hn2)
    · exact Or.inl (neg_pos.2 hn6)
    · exact Or.inr ⟨by rw [n7_bb]; simp,
        Or.inl (by rw [F.inner_sub, fz F 7 2]; linarith [fn F 7 0])⟩
  · refine Minimality.LexCell.robUniLex_four_of_mixed ⟨(0, 1), by decide, ?_⟩ ⟨(2, 3), by decide, ?_⟩
    · exact Or.inl (by
        show 0 < ⟪x 5, bb F⟫ - ⟪x 0, bb F⟫
        rw [← inner_sub_left]; exact hD2)
    · exact Or.inl (by
        show 0 < ⟪x 3, bb F⟫ - ⟪x 6, bb F⟫
        rw [← inner_sub_left]; exact hD1)

/-- One-line derivation of `TailBandC3.isRupert_bandTriple_C3`. -/
theorem isRupert_bandTriple_C3' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (C : TailCtx x F s t) (hC : ⟪F.N 2, x 6 - x 3⟫ < 0)
    (hb : BandTriple x) (hc3 : F.f 7 (x 0) < F.f 7 (x 4)) : IsRupert (univ.image x) :=
  isRupert_bandTriple_C3_gen F C.ht C.hx3 C.hE hC hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.2 hc3

end Minimality.TailGen1211
