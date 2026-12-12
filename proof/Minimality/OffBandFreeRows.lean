module

public import Minimality.OffBandTies
public import Minimality.OffBandDepths
public import Minimality.OffBandView36
public import Minimality.OffBandWlog
public import Minimality.OffBandShape

@[expose] public section

/-!
# s583: certificate-independent rows of the T2 low half (`OffBandETieLow`)

* `fin_low` (finite check), `low_of_view36`: at `u = x 6 - x 3`, on the four strict depth facts,
  Rupert or `z4, z5 ≤ z0`.
* `t2_rows`: Rupert or the Gram rows `A, C, R1, P36, R6` (the OffBandDepths rows), `M4`, `M5`,
  `D1..D4` (`z4, z5 ≤ z0` at `x 6 - x 3`, `z'4, z'5 ≤ z'0` at `x 2 - x 3`), all as
  `0 ≤ pr (Gm x) _ _` in the frame `frameY x 1 0 2 6`.

Satisfiability (EXACT frame data, SAMPLED metric): the hypotheses are those of
`OffBandDepths.offBand4`; the T2 shapes of s569 (`fable160/w569/t2_shapes.txt`, e.g. `F2_11717`)
satisfy `CoreRestDomain`, Tail, `0 ≤ Lam2`, `0 ≤ LamD`, `g' < 0`.

Lint: the T2 hypotheses `⟪N0, x3 - x6⟫ < 0`, `0 ≤ ⟪N2, x6 - x3⟫`, `sigma542 ≤ tau542`,
`sigma542 = 0`, `F.f 4 (x 5) ≤ F.f 4 (x 2)`, and the four strict facts and depth patterns are NOT
needed (the strict facts come from `offBand4`; `0 ≤ ⟪N2, x6-x3⟫` only gave `g' ≤ 0`, and `g' < 0`
is a hypothesis here).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandFreeRows

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.RimCell Minimality.T24 Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.T24.Sym Minimality.TailSplit Minimality.TailK2Close
  Minimality.TailK2Wire Minimality.TailLam2Split Minimality.TailFlipFacet Minimality.OffBandWlog
  Minimality.CoverOB1 Minimality.HeadMirrorMid Minimality.T24.Corner Minimality.Frame Minimality.H21
  Minimality.T24.Stmt Minimality.TailWire Minimality.T24.ChamberAssembly
  Minimality.EdgeTilt Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.TailMirror Minimality.OpenSeven
  Minimality.TailAssembly Minimality.T24.M4 Minimality.TailEVT
  Minimality.OffBandView36 Minimality.OffBandDepths Minimality.OffBandShape

set_option maxRecDepth 100000 in
theorem fin_low : ∀ r : Fin 5 → Fin 5, r 0 < r 1 → r 2 < r 4 → r 3 < r 1 → r 0 < r 4 →
    ¬ NoViol r → r 2 ≤ r 0 ∧ r 3 ≤ r 0 := by
  decide +kernel

theorem low_of_view36 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : 0 < ⟪F.N 2, x 6 - x 3⟫)
    (h02 : ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) (h46 : ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫)
    (h52 : ⟪x 5, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) (h06 : ⟪x 0, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) :
    IsRupert (univ.image x) ∨
      (⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧ ⟪x 5, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫) := by
  set zf : Fin 5 → ℝ := fun i => ⟪x (idx552 i), x 6 - x 3⟫ with hzf
  by_cases hnv : NoViol (rk552 zf)
  · exact Or.inl (Gen.lexAny_isRupert F (EdgeViewLink.inj_of_fac24 F) (lexAny_view36 F hC hnv))
  right
  obtain ⟨a, b⟩ := fin_low (rk552 zf) ((rk552_lt_iff zf 0 1).1 h02) ((rk552_lt_iff zf 2 4).1 h46)
    ((rk552_lt_iff zf 3 1).1 h52) ((rk552_lt_iff zf 0 4).1 h06) hnv
  refine ⟨?_, ?_⟩
  · by_contra h; push Not at h
    exact absurd ((rk552_lt_iff zf 0 2).1 h) (not_lt.2 a)
  · by_contra h; push Not at h
    exact absurd ((rk552_lt_iff zf 0 3).1 h) (not_lt.2 b)

theorem pr_symm {G : Matrix (Fin 3) (Fin 3) ℝ} (hs : ∀ i j, G i j = G j i) (u v : Fin 3 → ℝ) :
    pr G u v = pr G v u := by
  simp only [pr, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hs 0 1, hs 0 2, hs 1 2]
  ring

/-- Depth differences at `x 2 - x 3` in Gram form. -/
theorem z_eq23 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (i j : Fin 7) :
    ⟪x j, x 2 - x 3⟫ - ⟪x i, x 2 - x 3⟫ =
      pr (Gm x) (frameY x 1 0 2 6 2 - frameY x 1 0 2 6 3) (frameY x 1 0 2 6 j - frameY x 1 0 2 6 i) := by
  rw [← inner_sub_left, inner_frameGram x 1 0 2 6 hE j i 2 3]
  simp only [pairG, outerM, pr, Gm, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Mirror: `z'4, z'5 ≤ z'0` at the mirror view, i.e. `z5, z4 ≤ z0` at `x 2 - x 3`. -/
theorem low_mirror {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) (hT : Tail x) (hL : 0 ≤ Lam2 x) (hLD : 0 ≤ LamD (Yf x))
    (hg' : gdet (x ∘ pi24) < 0) :
    IsRupert (univ.image x) ∨
      (⟪x 5, x 2 - x 3⟫ ≤ ⟪x 0, x 2 - x 3⟫ ∧ ⟪x 4, x 2 - x 3⟫ ≤ ⟪x 0, x 2 - x 3⟫) := by
  have hdet := frameE_det_ne_of_fac F
  rcases mirror_dom' hdom with hR | ⟨G, hGf, hd⟩
  · exact Or.inl hR
  have hlam := lam_mirror hdet
  have hcc : (x ∘ pi24) ∘ pi24 = x := by
    funext i; simp [Function.comp_apply, pi24_pi24]
  have hg'' : gdet ((x ∘ pi24) ∘ pi24) < 0 := by rw [hcc]; exact hT
  have hT' : Tail (x ∘ pi24) := hg'
  rcases offBand4 hd hT' (by rw [hlam.1]; exact hLD) (by rw [hlam.2]; exact hL) hg'' with hR' | ⟨h02, h46, h52, h06⟩
  · exact Or.inl (isRupert_of_comp_pi24 hR')
  rcases low_of_view36 G (n2u_pos G hg'') h02 h46 h52 h06 with hR' | hlow
  · exact Or.inl (isRupert_of_comp_pi24 hR')
  exact Or.inr hlow

/-- **Certificate-independent rows of T2 low.** -/
theorem t2_rows {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) (hT : Tail x) (hL : 0 ≤ Lam2 x) (hLD : 0 ≤ LamD (Yf x))
    (hg' : gdet (x ∘ pi24) < 0) :
    IsRupert (univ.image x) ∨
      (let Y := frameY x 1 0 2 6
       let G := Gm x
       -- D1, D2 (view x 6 - x 3), D3, D4 (mirror, view x 2 - x 3)
       (0 ≤ pr G (Y 0 - Y 4) (Y 6 - Y 3) ∧ 0 ≤ pr G (Y 0 - Y 5) (Y 6 - Y 3) ∧
        0 ≤ pr G (Y 0 - Y 4) (Y 2 - Y 3) ∧ 0 ≤ pr G (Y 0 - Y 5) (Y 2 - Y 3)) ∧
       -- A, C (mirror of R1, P36), M4 (mirror of M5)
       (0 ≤ pr G (Y 0 - Y 2) (rA Y) ∧ 0 ≤ pr G (Y 3 - Y 2) (rA Y) ∧ 0 ≤ pr G (Y 0 - Y 4) (rA Y)) ∧
       -- R1, P36, R6, M5
       (0 ≤ pr G (Y 0 - Y 6) (rho1 Y) ∧ 0 ≤ pr G (Y 3 - Y 6) (rho1 Y) ∧
        0 ≤ pr G (Y 3 - Y 6) (rho4 Y) ∧ 0 ≤ pr G (Y 0 - Y 5) (rho1 Y))) := by
  by_cases hR : IsRupert (univ.image x)
  · exact Or.inl hR
  right
  have C := tailCtx_of hdom hT
  have H : Facts (frameY x 1 0 2 6) s t := C.facts
  have hE := frameE_det_ne_of_fac F
  -- depth rows D1..D4
  have hd1 : ⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧ ⟪x 5, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ := by
    rcases offBand4 hdom hT hL hLD hg' with h | ⟨h02, h46, h52, h06⟩
    · exact absurd h hR
    rcases low_of_view36 F (n2u_pos F hg') h02 h46 h52 h06 with h | h
    · exact absurd h hR
    · exact h
  have hd2 : ⟪x 5, x 2 - x 3⟫ ≤ ⟪x 0, x 2 - x 3⟫ ∧ ⟪x 4, x 2 - x 3⟫ ≤ ⟪x 0, x 2 - x 3⟫ := by
    rcases low_mirror hdom hT hL hLD hg' with h | h
    · exact absurd h hR
    · exact h
  have sy := pr_symm (Gm_s x)
  have D1 : 0 ≤ pr (Gm x) (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 4)
      (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3) := by
    rw [sy, ← z_eq hE 4 0]; linarith [hd1.1]
  have D2 : 0 ≤ pr (Gm x) (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 5)
      (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3) := by
    rw [sy, ← z_eq hE 5 0]; linarith [hd1.2]
  have D3 : 0 ≤ pr (Gm x) (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 4)
      (frameY x 1 0 2 6 2 - frameY x 1 0 2 6 3) := by
    rw [sy, ← z_eq23 hE 4 0]; linarith [hd2.2]
  have D4 : 0 ≤ pr (Gm x) (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 5)
      (frameY x 1 0 2 6 2 - frameY x 1 0 2 6 3) := by
    rw [sy, ← z_eq23 hE 5 0]; linarith [hd2.1]
  -- mirror frame rows
  rcases mirror_dom' hdom with hR0 | ⟨G', _, hdom'⟩
  · exact absurd hR0 hR
  have C' := tailCtx_of hdom' hg'
  have H' : Facts (frameY (x ∘ pi24) 1 0 2 6) t s := C'.facts
  have hY' : ∀ i, frameY (x ∘ pi24) 1 0 2 6 i = frameY x 1 0 2 6 (pi24 i) ∘ TailLam2Neg.sg :=
    TailLam2Neg.frameY_pi24 hE
  have hlam := lam_mirror hE
  obtain ⟨E, hEp, hG, hnotE⟩ := gram_of_not_rupert hE hR
  obtain ⟨hw, -, -, -, hQ⟩ := guards H C.hq1 hLD
  obtain ⟨hR1, hP36⟩ := r1p36 H C.hq1 hLD E hEp hnotE
  have hR6 := r6_of_not_rupert_of_Q H hw C.hg hQ E hEp hnotE
  obtain ⟨hw1, hXi, hLam, hOm1, -⟩ := guards H C.hq1 hLD
  have hM5 := LamZeroRows.r2_ge_of_not_rupert H hw1 C.hq1 hXi hLam hOm1 E hEp hnotE
  rw [hG] at hR1 hP36 hR6 hM5
  have hM5p : 0 ≤ pr (Gm x) (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 5) (rho1 (frameY x 1 0 2 6)) := hM5
  have hR'' : ¬ IsRupert (univ.image (x ∘ pi24)) := by rw [image_comp_pi24]; exact hR
  have hE' := frameE_det_ne_of_fac G'
  obtain ⟨E', hEp', hG', hnotE'⟩ := gram_of_not_rupert hE' hR''
  have hLD' : 0 ≤ LamD (Yf (x ∘ pi24)) := by rw [(lam_mirror hE).2]; exact hL
  obtain ⟨hA', hC'⟩ := r1p36 H' C'.hq1 hLD' E' hEp' hnotE'
  obtain ⟨hw', hXi', hLam', hOm1', -⟩ := guards H' C'.hq1 hLD'
  have hM4' := LamZeroRows.r2_ge_of_not_rupert H' hw' C'.hq1 hXi' hLam' hOm1' E' hEp' hnotE'
  rw [hG'] at hA' hC' hM4'
  have hM4p : 0 ≤ pr (Gm (x ∘ pi24)) (frameY (x ∘ pi24) 1 0 2 6 0 - frameY (x ∘ pi24) 1 0 2 6 5)
      (rho1 (frameY (x ∘ pi24) 1 0 2 6)) := hM4'
  have v1 : frameY (x ∘ pi24) 1 0 2 6 0 - frameY (x ∘ pi24) 1 0 2 6 6 =
      (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 2) ∘ TailLam2Neg.sg := by
    rw [hY' 0, hY' 6]; rfl
  have v2 : frameY (x ∘ pi24) 1 0 2 6 3 - frameY (x ∘ pi24) 1 0 2 6 6 =
      (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2) ∘ TailLam2Neg.sg := by
    rw [hY' 3, hY' 6]; rfl
  have v4 : frameY (x ∘ pi24) 1 0 2 6 0 - frameY (x ∘ pi24) 1 0 2 6 5 =
      (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 4) ∘ TailLam2Neg.sg := by
    rw [hY' 0, hY' 5]; rfl
  have v3 : rho1 (frameY (x ∘ pi24) 1 0 2 6) = rA (frameY x 1 0 2 6) ∘ TailLam2Neg.sg := by
    have s0 : TailLam2Neg.sg 0 = 0 := by decide
    have s1 : TailLam2Neg.sg 1 = 2 := by decide
    have s2 : TailLam2Neg.sg 2 = 1 := by decide
    funext k
    fin_cases k
    · simp [rho1, rA, hY' 3, Function.comp_apply, s0, s1, s2]
    · simp [rho1, rA, hY' 3, Function.comp_apply, s0, s1, s2]
    · simp [rho1, rA, hY' 3, Function.comp_apply, s0, s1, s2]; ring
  rw [v1, v3, pr_mirror] at hA'
  rw [v2, v3, pr_mirror] at hC'
  rw [v4, v3, pr_mirror] at hM4p
  exact ⟨⟨D1, D2, D3, D4⟩, ⟨hA', hC', hM4p⟩, ⟨hR1, hP36, hR6, hM5p⟩⟩

end Minimality.OffBandFreeRows
