module

public import Minimality.TailSplit
public import Minimality.TailLam2Neg
public import Minimality.Sym24Transport
public import Minimality.M4Sym24
public import Minimality.TailK1cTies
public import Minimality.TailK2Facts
public import Minimality.TailK2Wire
public import Minimality.RowC01234N
public import Minimality.TailLamPos
public import Minimality.TailRowsC
public import Minimality.TailK1aClose
public import Minimality.SeamT1Pos
public import Minimality.HeadLeafR
public import Minimality.RDispatch24
public import Minimality.Type24Regions
public import Minimality.TailK2Closed
public import Minimality.TailClassC

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace Minimality.TailMirror

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.T24.SAT Minimality.T24
  Minimality.T24.Sym Minimality.T24.Z0 Minimality.TailLam2Neg Minimality.TailSplit
  Minimality.MidAssembly Minimality.TailWire Minimality.T24.ResidueRows Minimality.TailK2Wire Minimality.TailK2Close Minimality.TailFlipFacet Minimality.T24.Stmt
  Minimality.MidG0SeamS Minimality.Frame Minimality.TailClassC Minimality.T24.Corner Minimality.TailK1Facts

/-- converse of `facetCellF_sym`: `FacetCellF` depends only on the normals. -/
theorem facetCellF_sym' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h : FacetCellF F) :
    FacetCellF (sym24 F) := by
  obtain ⟨t, u, hu, hn⟩ := h
  have hss : ∀ a : Fin 9, sig24 (sig24 a) = a := by decide
  refine ⟨sig24 t, u, by simpa [hss] using hu, fun s hs => ?_⟩
  have h1 := (nb_sig (sig24 t) s).1 hs
  rw [hss] at h1
  simpa using hn (sig24 s) h1

theorem not_facetCellF_sym {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h : ¬ FacetCellF F) :
    ¬ FacetCellF (sym24 F) := fun hc => h (facetCellF_sym F hc)

/-- (3) The mirror `g`-determinant, in frame coordinates `Y = frameY x 1 0 2 6`
(`gdet (x ∘ pi24) = det[x2-x0, x5-x0, x3-x6]` read in frame coordinates; frame form
`f (p + q) - (r - 1)(d + e - 1)` not expanded here). -/
theorem gdet_comp_pi24 {x : Fin 7 → ℝ³} (hdet : (frameE x 1 0 2 6).det ≠ 0) :
    gdet (x ∘ pi24) =
      (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 3 - frameY x 1 0 2 6 6]).det := by
  have hf : frameY (x ∘ pi24) 1 0 2 6 = fun j => frameY x 1 0 2 6 (pi24 j) ∘ sg :=
    funext (frameY_pi24 hdet)
  unfold gdet
  rw [hf]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, Function.comp_apply]
  have e4 : pi24 4 = 5 := rfl
  have e0 : pi24 0 = 0 := rfl
  have e6 : pi24 6 = 2 := rfl
  have e3 : pi24 3 = 3 := rfl
  have e2 : pi24 2 = 6 := rfl
  simp [e4, e0, e6, e3, e2, TailLam2Neg.sg, Equiv.swap_apply_def]
  ring

/-- (2, partial) What of `CoreRestDomain x F s t` transports to the mirror, in the form the
tail closers need: `TailCtx (x ∘ pi24) (sym24 F) t s`. -/
theorem tailCtx_mirror {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hO : H24K.SAT.OB1 x) (hC : CbarIn x) (hnf : ¬ FacetCellF F) (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet (x ∘ pi24) < 0) : TailCtx (x ∘ pi24) (sym24 F) t s := by
  have hO' : H24K.SAT.OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hC' : CbarIn (x ∘ pi24) := (cbarIn_comp_pi24 x).2 hC
  have hx3' : (x ∘ pi24) 3 - (x ∘ pi24) 0 = t • ((x ∘ pi24) 4 - (x ∘ pi24) 0)
      + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
    simpa [pi24, add_comm] using hx3
  have hq := tail_b3_of_g (sym24 F) hC' ht hs hx3' hg.le
  exact { hs := ht, ht := hs, hx3 := hx3', cbar := hC', hg := hg
          facts := facts_of_fac (sym24 F) ht hs hx3'
          hGo := Minimality.T24.ChamberAssembly.frameGram_offdiag_nonpos_of_OB1 hO'
          hq1 := hq
          hA4 := a4c4_gt_one (sym24 F) hC'
          hnf := not_facetCellF_sym F hnf
          hE := (facE_iff (sym24 F)).2 hg
          hB := (facB_iff (sym24 F)).2 hq }

/-- (4) payoff. -/
theorem rupert_of_mirror_tail {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) (hg : gdet (x ∘ pi24) < 0)
    (hT : TailCtx (x ∘ pi24) (sym24 F) t s → IsRupert (univ.image (x ∘ pi24))) :
    IsRupert (univ.image x) := by
  obtain ⟨hO, hH, _, _, hs, ht, hx3, _⟩ := hdom
  exact isRupert_of_comp_pi24
    (hT (tailCtx_mirror hO hH.1.1 hH.1.2.1 hs ht hx3 hg))

/-- Corollary: class C of the mirror, via `classC_rupert`. -/
theorem rupert_of_mirror_classC {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) (hg : gdet (x ∘ pi24) < 0)
    (hcl : ClassC (x ∘ pi24) (sym24 F))
    (hQ : ¬ Q45HalfPred (sym24 F))
    (hpne : Yf (x ∘ pi24) 3 0 ≠ Yf (x ∘ pi24) 4 0)
    (hD0ne : D0f (Yf (x ∘ pi24) 3) (Yf (x ∘ pi24) 4)
      (Yf (x ∘ pi24) 5) t s ≠ 0)
    (hR : ¬ CellK2 (x ∘ pi24) → 0 ≤ LamD (Yf (x ∘ pi24)) →
      Yf (x ∘ pi24) 3 0 < Yf (x ∘ pi24) 4 0 →
      Yf (x ∘ pi24) 4 2 ≤ Yf (x ∘ pi24) 3 2 →
      IsRupert (univ.image (x ∘ pi24))) :
    IsRupert (univ.image x) :=
  rupert_of_mirror_tail hdom hg fun C => classC_rupert C hcl hQ hpne hD0ne hR

/-- Corollary: K2 cell of the mirror, via `TailK2Closed.tailK2_closed'`. -/
theorem rupert_of_mirror_tailK2 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) (hg : gdet (x ∘ pi24) < 0)
    (hcl : ClassC (x ∘ pi24) (sym24 F)) (hK : CellK2 (x ∘ pi24)) :
    IsRupert (univ.image x) :=
  rupert_of_mirror_tail hdom hg fun C => Minimality.TailK2Closed.tailK2_closed' C hcl hK

end Minimality.TailMirror
