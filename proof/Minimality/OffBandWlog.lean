module

public import Minimality.OpenSeven
public import Minimality.TailLam2Neg
public import Minimality.HeadMirrorMid
public import Minimality.HeadSelf

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandWlog

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.T24 Minimality.Frame
  Minimality.T24.TailCerts
  Minimality.T24.ResidueRows Minimality.TailFlipFacet
  Minimality.T24.Corner Minimality.T24.Stmt
  Minimality.TailWire Minimality.TailSplit Minimality.TailK2Wire Minimality.TailK2Close
  Minimality.T24.Sym Minimality.TailMirror Minimality.TailLam2Split Minimality.OpenSeven
  Minimality.HeadMirrorMid Minimality.TailAssembly Minimality.T24.ChamberAssembly Minimality.T24.M4

/-- Step 1: the off-band class-B core with `0 ≤ LamD` (the `LamD < 0` half is free). -/
def OffBandL : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → 0 ≤ LamD (Yf x) → IsRupert (univ.image x)

theorem offBand_of_L (h : OffBandL) : TailClassBOffBandOpen := by
  intro x F s t hdom hT hr hL hC
  have C := tailCtx_of hdom hT
  by_cases hL' : 0 ≤ LamD (Yf x)
  · exact h x F s t hdom hT hr hL hC hL'
  · exact Minimality.TailLam2Neg.tail_lam_neg_rupert' F C.hs C.ht C.hx3
      (T24.TailCerts.frameE_det_ne_of_fac F) (not_le.1 hL') C.hnf

/-- `sigma = f8(x2) - f8(x5)`. -/
noncomputable def sigma542 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : ℝ :=
  F.f 8 (x 2) - F.f 8 (x 5)

/-- `tau = f6(x6) - f6(x4)`. -/
noncomputable def tau542 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : ℝ :=
  F.f 6 (x 6) - F.f 6 (x 4)

/-- Half with `g' < 0` and `Delta = sigma - tau <= 0`. -/
def OffBandHalf : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → 0 ≤ LamD (Yf x) → gdet (x ∘ pi24) < 0 →
      sigma542 F ≤ tau542 F → IsRupert (univ.image x)

/-- Residue: the mirror lies on the seam `g' = 0`. -/
def OffBandSeamTie : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → 0 ≤ LamD (Yf x) → gdet (x ∘ pi24) = 0 →
      IsRupert (univ.image x)

/-- `mirror_or_hole` remembering that the mirror facet data is `sym24 F` as functions. -/
theorem mirror_or_hole' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    IsRupert (univ.image (x ∘ pi24)) ∨
      ∃ G : S0xFac 9 s0x_S24 (x ∘ pi24), (∀ t y, G.f t y = F.f (sig24 t) y) ∧ Hole24 (x ∘ pi24) G := by
  have hsol : (interior (convexHull ℝ ((univ.image (x ∘ pi24) : Finset ℝ³) : Set ℝ³))).Nonempty := by
    rw [image_comp_pi24]; exact solid_of_fac F
  have hh : ∀ t i, (i ∈ s0x_S24 t → facAff532 (sym24 F) t ((x ∘ pi24) i) = 0) ∧
      (i ∉ s0x_S24 t → facAff532 (sym24 F) t ((x ∘ pi24) i) < 0) :=
    fun t i => ⟨fun hi => (sym24 F).zero t i hi, fun hi => (sym24 F).neg t i hi⟩
  rcases type24_rupert_or_hole hsol (facAff532 (sym24 F) 0) (facAff532 (sym24 F) 1) (facAff532 (sym24 F) 5)
    (facAff532 (sym24 F) 7) (facAff532 (sym24 F) 4) (facAff532 (sym24 F) 2) (facAff532 (sym24 F) 3) (facAff532 (sym24 F) 6)
    (facAff532 (sym24 F) 8) (hh 0) (hh 1) (hh 5) (hh 7) (hh 4) (hh 2) (hh 3) (hh 6) (hh 8) with hR | ⟨_, hH⟩
  · exact Or.inl hR
  · exact Or.inr ⟨_, fun t y => by fin_cases t <;> rfl, hH⟩

theorem mirror_dom' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) :
    IsRupert (univ.image x) ∨ ∃ G : S0xFac 9 s0x_S24 (x ∘ pi24),
      (∀ t y, G.f t y = F.f (sig24 t) y) ∧ CoreRestDomain (x ∘ pi24) G t s := by
  obtain ⟨hO, hH, _, _, hs, ht, hx3, _⟩ := hdom
  rcases mirror_or_hole' F with hR | ⟨G, hGf, hG⟩
  · exact Or.inl (isRupert_of_comp_pi24 hR)
  have hO' : H24K.SAT.OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hx3' : (x ∘ pi24) 3 - (x ∘ pi24) 0 = t • ((x ∘ pi24) 4 - (x ∘ pi24) 0)
      + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
    simpa [pi24, add_comm] using hx3
  by_cases hL : Minimality.T24.Kenobi.LCTriAny G
  · exact Or.inl (isRupert_of_comp_pi24 (Minimality.T24.Kenobi.isRupert_of_LCTriAny G hL))
  by_cases hF : Gen.FreeAny (x ∘ pi24)
  · exact Or.inl (isRupert_of_comp_pi24 (Gen.freeAny_isRupert hF))
  have hC : CbarIn (x ∘ pi24) := hG.1.1
  have hGo := Minimality.T24.ChamberAssembly.frameGram_offdiag_nonpos_of_OB1 hO'
  by_cases hCarved : CarvedOut (x ∘ pi24) G t s
  · refine Or.inl (isRupert_of_comp_pi24 ?_)
    rcases hCarved with hRup | hT | hCollar | hMoat
    · exact hRup
    · exact Minimality.T24.TailRegion.tail_region_rupert G hC ht hs hx3'
        hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2.1 hT.2.2.2.2.2.2 hGo
    · exact Minimality.T24.CollarFinal.collar_cover_final_v G hC ht hs hx3'
        hCollar.1 hCollar.2.1 hCollar.2.2.1 hCollar.2.2.2.1 hGo
        hCollar.2.2.2.2.1 hCollar.2.2.2.2.2.1 hCollar.2.2.2.2.2.2
    · exact Minimality.T24.Moat.moat_rupert G hC ht hs hx3' hMoat.1
        hMoat.2.1 hMoat.2.2.1 hMoat.2.2.2.1 hMoat.2.2.2.2.1 hMoat.2.2.2.2.2.1
        hMoat.2.2.2.2.2.2 hGo
  · exact Or.inr ⟨G, hGf, hO', hG, hL, hF, ht, hs, hx3', hCarved⟩

/-- Mirror swaps `Lam2` and `LamD`. -/
theorem lam_mirror {x : Fin 7 → ℝ³} (hdet : (frameE x 1 0 2 6).det ≠ 0) :
    Lam2 (x ∘ pi24) = LamD (Yf x) ∧ LamD (Yf (x ∘ pi24)) = Lam2 x := by
  have hf : Yf (x ∘ pi24) = fun j => Yf x (pi24 j) ∘ TailLam2Neg.sg :=
    funext (TailLam2Neg.frameY_pi24 hdet)
  have e4 : pi24 4 = 5 := rfl
  have e5 : pi24 5 = 4 := rfl
  have e0 : pi24 0 = 0 := rfl
  have e6 : pi24 6 = 2 := rfl
  have e3 : pi24 3 = 3 := rfl
  have e2 : pi24 2 = 6 := rfl
  constructor
  · unfold Lam2 LamD aD
    rw [hf]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Function.comp_apply]
    simp [e4, e5, e0, e6, e3, e2, TailLam2Neg.sg, Equiv.swap_apply_def]
    ring
  · unfold Lam2 LamD aD
    rw [hf]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Function.comp_apply]
    simp [e4, e5, e0, e6, e3, e2, TailLam2Neg.sg, Equiv.swap_apply_def]
    ring

/-- Off band (`0 ≤ ⟪N2, x6 - x3⟫`) forces `g' ≤ 0`. -/
theorem gdet_mirror_nonpos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h : 0 ≤ ⟪F.N 2, x 6 - x 3⟫) : gdet (x ∘ pi24) ≤ 0 := by
  have hE := frameE_det_ne_of_fac F
  have h0 := frameY_0 hE
  have h2 := frameY_2 hE
  have h6 := frameY_6 hE
  have h3 := frameY_eq_obl hE 3
  have h5 := frameY_eq_obl hE 5
  have hdet : (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3]).det =
      (oblX0 x 5 + oblX2 x 5 - 1) * (oblX6 x 3 - 1) -
        oblX6 x 5 * (oblX0 x 3 + oblX2 x 3) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h0, h2, h6, h3, h5]
    simp; ring
  have ev3 := fac_eval F 2 3
  have ev5 := fac_eval F 2 5
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev3 ev5
  rw [F.zero 2 5 (by decide)] at ev5
  have hid : oblX6 x 5 * ⟪F.N 2, x 6 - x 3⟫ = (-F.f 2 (x 1)) *
      (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3]).det := by
    rw [hdet, F.inner_sub]
    linear_combination (oblX6 x 3 - 1) * ev5 - oblX6 x 5 * ev3
  have hc5 : 0 < oblX6 x 5 := (type24OfFac F).X6_pos (v := 5) (by decide)
  have hf1 : 0 < -F.f 2 (x 1) := neg_pos.mpr (F.neg 2 1 (by decide))
  have hD : 0 ≤ (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3]).det := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg hf1 hneg
    have h2' := mul_nonneg hc5.le h
    linarith
  rw [gdet_comp_pi24 hE]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply] at hD ⊢
  linarith

theorem offBandL_of (h1 : OffBandHalf) (h2 : OffBandSeamTie) : OffBandL := by
  intro x F s t hdom hT hr hL hC hLD
  have hdet := frameE_det_ne_of_fac F
  have hg' := gdet_mirror_nonpos F hC
  rcases hg'.lt_or_eq with hlt | heq
  · by_cases hst : sigma542 F ≤ tau542 F
    · exact h1 x F s t hdom hT hr hL hC hLD hlt hst
    · rcases mirror_dom' hdom with hR | ⟨G, hGf, hd⟩
      · exact hR
      have C := tailCtx_of hdom hT
      have hlam := lam_mirror hdet
      have hcc : (x ∘ pi24) ∘ pi24 = x := by
        funext i; simp [Function.comp_apply, pi24_pi24]
      have eN : ∀ (u : Fin 9) (a b : ℝ³), ⟪G.N u, a - b⟫ = F.f (sig24 u) a - F.f (sig24 u) b := by
        intro u a b
        rw [← G.hN, hGf, hGf]
      have hB : ⟪G.N 0, (x ∘ pi24) 3 - (x ∘ pi24) 6⟫ < 0 := by
        rw [eN]
        have := F.hN 1 (x 2) (x 3)
        have hC1 := C.hB
        change F.f 1 (x 3) - F.f 1 (x 2) < 0
        linarith
      have hO : 0 ≤ ⟪G.N 2, (x ∘ pi24) 6 - (x ∘ pi24) 3⟫ := by
        rw [eN]
        have := F.hN 4 (x 2) (x 3)
        have hC1 := C.hE
        change 0 ≤ F.f 4 (x 2) - F.f 4 (x 3)
        linarith
      have hsig : sigma542 G ≤ tau542 G := by
        unfold sigma542 tau542
        rw [hGf, hGf, hGf, hGf]
        unfold sigma542 tau542 at hst
        change F.f 6 (x 6) - F.f 6 (x 4) ≤ F.f 8 (x 2) - F.f 8 (x 5)
        linarith
      have hT' : Tail (x ∘ pi24) := hlt
      have hr' := h1 (x ∘ pi24) G t s hd hT' hB (by rw [hlam.1]; exact hLD) hO
        (by rw [hlam.2]; exact hL) (by rw [hcc]; exact hT) hsig
      exact isRupert_of_comp_pi24 hr'
  · exact h2 x F s t hdom hT hr hL hC hLD heq

end Minimality.OffBandWlog
