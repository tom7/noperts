module

public import Minimality.OffBandT2Wire
public import Minimality.OffBandT2Cert

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandT2Assemble

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.RimCell Minimality.T24 Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.T24.Sym Minimality.TailSplit Minimality.TailK2Close
  Minimality.TailK2Wire Minimality.TailLam2Split Minimality.TailFlipFacet Minimality.OffBandWlog
  Minimality.CoverOB1 Minimality.HeadMirrorMid Minimality.T24.Corner Minimality.Frame Minimality.H21
  Minimality.T24.Stmt Minimality.TailWire Minimality.T24.ChamberAssembly
  Minimality.EdgeTilt Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.TailMirror Minimality.OpenSeven
  Minimality.TailAssembly Minimality.T24.M4 Minimality.TailEVT
  Minimality.OffBandView36 Minimality.OffBandDepths Minimality.OffBandShape Minimality.OffBandTies
  Minimality.OffBandT2Guards Minimality.OffBandT2Rows Minimality.OffBandFreeRows
  Minimality.OffBandT2Wire Minimality.OffBandT2Cert

/-- Shape coordinates of a frame `Y`: `x3 = (p,q,r)`, `x4 = (a,b,c)`, `x5 = (d,e,f)`. -/
def shY (Y : Fin 7 → Fin 3 → ℝ) : Sh :=
  ⟨Y 3 0, Y 3 1, Y 3 2, Y 4 0, Y 4 1, Y 4 2, Y 5 0, Y 5 1, Y 5 2⟩

/-- All ten `T2F` fields from `Facts`, `s > 1`, `q > 1`, `a + c > 1` and the tail determinant. -/
theorem t2f_of_facts {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : 1 < s)
    (hq1 : 1 < Y 3 1) (hA4 : 1 < Y 4 0 + Y 4 2)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0) : T2F (shY Y) := by
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  have hs1p : 0 < s - 1 := sub_pos.2 hs1
  have ef1 : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 1 - Y 2]).det * (-1) =
      Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0 := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY1, H.hY2]
    simp; ring
  have ed5 : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det =
      Y 5 0 * (Y 3 1 + Y 3 2 - 1) - Y 3 0 * (Y 5 1 + Y 5 2 - 1) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6]
    simp; ring
  have eg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det =
      Y 4 1 * (Y 3 0 + Y 3 2) - (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - 1) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
    simp; ring
  have f1 := H.f1
  have d5 := H.d5
  rw [ef1] at f1
  rw [ed5] at d5
  rw [eg] at hg
  refine ⟨H.p30, by show 0 < Y 3 1 + Y 3 2 - 1; linarith [H.p32], H.p32, H.p41, ?_, ?_,
    by show 0 ≤ Y 4 0 + Y 4 2 - 1; linarith, f1, d5.le, ?_⟩
  · show Y 4 1 ≤ Y 3 1
    rw [e31]; nlinarith [mul_pos hs1p H.p41, mul_pos H.ht H.p51]
  · show Y 4 2 ≤ Y 3 2
    rw [e32]; nlinarith [mul_pos hs1p H.p42, mul_pos H.ht H.p52]
  · show 0 ≤ (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1
    nlinarith [mul_pos H.p32 H.p41, mul_pos H.p32 (sub_pos.2 hA4)]

/-- The named residual of the T2 low half: the shape-level guards `P4N`, `L2N`, `Gamma_46 ≠ 0`,
and a cell / certificate for the eight F8 rows, for every point of the `OffBandETieLow` domain.
Satisfiability (comment, grade EXACT per shape / SAMPLED metric): the shape conjuncts hold on the
363 T2 shapes (s595 / s596, reports w595, w596: `P4N`, `L2N`, `Gamma_46 ≠ 0`, `CertOK` checked
shape by shape).  All `T2F` fields are derived (`t2f_of_facts`), none is left in the Prop. -/
def OffBandT2Residual : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → 0 ≤ LamD (Yf x) → gdet (x ∘ pi24) < 0 →
      sigma542 F ≤ tau542 F → sigma542 F = 0 → F.f 4 (x 5) ≤ F.f 4 (x 2) →
      ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ⟪x 5, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 0, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ((⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∨
        (⟪x 5, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 6, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) ∨
        (⟪x 2, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧
          ⟪x 5, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫)) →
      P4N (frameY x 1 0 2 6) ∧ L2N (frameY x 1 0 2 6) ∧ gam46 (frameY x 1 0 2 6) ≠ 0 ∧
        (CellA5 (shY (frameY x 1 0 2 6)) ∨ CellA8 (shY (frameY x 1 0 2 6)) ∨
          ∃ lam, CertOK (shY (frameY x 1 0 2 6)) lam)

theorem gam_eq (Y : Fin 7 → Fin 3 → ℝ) : gam (shY Y) = gam46 Y := by
  simp only [gam, gam46, shY]

theorem vec_ext3 {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  funext i; fin_cases i <;> assumption

theorem offBandETieLow_of_residual (h : OffBandT2Residual) : OffBandTies.OffBandETieLow := by
  intro x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat
  obtain ⟨hP, hQ, hG0, hcell⟩ := h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat
  rcases t2_all_rows hdom hT hL hLD hg' hst hσ hP hQ with hR | ⟨hAD, hL2, hGsplit, hP4⟩
  · exact hR
  exfalso
  set Y := frameY x 1 0 2 6 with hYdef
  have C := tailCtx_of hdom hT
  have H := C.facts
  have hs1 := s_gt_one_T2 hdom hT hg' hσ
  have hx := t2f_of_facts H hs1 C.hq1 C.hA4 C.hg
  have hE := frameE_det_ne_of_fac F
  obtain ⟨⟨hD1, -, -, hD4⟩, ⟨hA, -, hM4⟩, -⟩ := hAD
  have hsym : ∀ i j, Gm x i j = Gm x j i := fun i j => by
    have := congrFun (congrFun (Gm_symm x) i) j
    simpa using this.symm
  have hoff : ∀ i j : Fin 3, i ≠ j → Gm x i j ≤ 0 := fun i j hij => by
    simpa [Gm] using C.hGo i j hij
  have hpd : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < pr (Gm x) w w := fun w hw => Gm_pd hE w hw
  have e6 : rayS6 Y = Y 3 - Y 4 := by
    funext k; fin_cases k <;> simp [rayS6] <;> ring
  rw [e6] at hP4
  have hY3 : Y 3 = ![Y 3 0, Y 3 1, Y 3 2] := by funext k; fin_cases k <;> rfl
  have hY4 : Y 4 = ![Y 4 0, Y 4 1, Y 4 2] := by funext k; fin_cases k <;> rfl
  have hY5 : Y 5 = ![Y 5 0, Y 5 1, Y 5 2] := by funext k; fin_cases k <;> rfl
  refine t2_certificate_Y (Y := Y) H.hY0 H.hY2 H.hY6 hY3 hY4 hY5 hx hsym
    (hoff 0 1 (by decide)) (hoff 0 2 (by decide)) (hoff 1 2 (by decide)) hpd hA hD1 hD4 hM4 hL2
    (fun hle => ?_) (fun hgt => ?_) hP4 hcell
  · have hle' : gam46 Y ≤ 0 := by rw [← gam_eq Y]; exact hle
    have hlt : gam46 Y < 0 := lt_of_le_of_ne hle' hG0
    rcases hGsplit with ⟨-, hl5⟩ | ⟨hpos, -⟩ | heq
    · exact hl5
    · linarith
    · exact absurd heq hG0
  · have hgt' : 0 < gam46 Y := by rw [← gam_eq Y]; exact hgt
    rcases hGsplit with ⟨hneg, -⟩ | ⟨-, hl8⟩ | heq
    · linarith
    · exact hl8
    · exact absurd heq hG0

end Minimality.OffBandT2Assemble
