module

public import Minimality.G13Corner7

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G13Corner8 (Carbon A390)
-/

namespace Minimality.G13Corner8Proof

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.T24.Z0 Minimality.T24.ChamberAssembly
  Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain Minimality.MuReciprocal
  Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
  Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails6 Minimality.ChainTails13
  Minimality.ViewA Minimality.G13ViewA Minimality.G13ViewA2 Minimality.G13Carbon Minimality.W7Circle
  Minimality.G13Generic Minimality.G13Kill Minimality.G13Assembly2 Minimality.G13Tie Minimality.G13Q
  Minimality.RimCell Minimality.Circle012Lex Minimality.RimBridge24 Minimality.RimBridge Minimality.ViewP
  Minimality.EdgeOrient24 Minimality.G13TieProof Minimality.G13TieCProof Minimality.G13NoAlt
  Minimality.G13CornerProof Minimality.HeadAltitude Minimality.T24.ResidueRows Minimality.G13FinalProof
  Minimality.BoxV012Proof Minimality.G13Corner3Proof Minimality.G13Corner4Proof Minimality.W7Mid
  Minimality.Gen Minimality.G13Corner5Proof
  Minimality.G13Corner6Proof Minimality.G13Corner7Proof Minimality.FootView012b Minimality.FootView025 Minimality.T24.Kenobi


variable {x : Fin 7 → ℝ³}

/-! ### 1. `h5 > 1` from `h3 >= 1` -/

/-- **`h5 > 1`** (the weak `h3 >= 1` suffices): `l2_strict` plus `h2 = 1`. -/
theorem h5_gt_of_h3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (h3 : 1 ≤ h012 x 3) : 1 < h012 x 5 := by
  have hch := chamber24_of_hole hCR
  have B := base_of_ob1 F hCR.1
  rcases l2_strict F B.hMpos.ne' hch (fr_of_chamber hch) with h | h
  · rw [B.hh2] at h; exact h
  · linarith

/-! ### 2. `V025` is a negative multiple of `V025v` -/

/-- Vectors orthogonal to `u` and `N` (with `u ⟂ N`) lie on the line through `u x N`. -/
theorem perp_expand8 (u N V : ℝ³) (huN : ⟪N, u⟫ = 0) (hu : ⟪V, u⟫ = 0) (hN : ⟪V, N⟫ = 0) :
    (⟪Minimality.cross u N, Minimality.cross u N⟫) • V =
      ⟪V, Minimality.cross u N⟫ • Minimality.cross u N := by
  have h := expand_dual u N V
  have e1 : ⟪V, Minimality.cross N (Minimality.cross u N)⟫ = 0 := by
    have : ⟪V, Minimality.cross N (Minimality.cross u N)⟫ = ⟪N, N⟫ * ⟪V, u⟫ - ⟪N, u⟫ * ⟪V, N⟫ := by
      crd; ring
    rw [this, hu, huN]; ring
  have e2 : ⟪V, Minimality.cross (Minimality.cross u N) u⟫ = 0 := by
    have : ⟪V, Minimality.cross (Minimality.cross u N) u⟫ = ⟪u, u⟫ * ⟪V, N⟫ - ⟪N, u⟫ * ⟪V, u⟫ := by
      crd; ring
    rw [this, hN, huN]; ring
  rw [e1, e2] at h; simpa using h

theorem smul_of_perp (u N V W : ℝ³) (huN : ⟪N, u⟫ = 0) (hVu : ⟪V, u⟫ = 0) (hVN : ⟪V, N⟫ = 0)
    (hWu : ⟪W, u⟫ = 0) (hWN : ⟪W, N⟫ = 0) (hm : Minimality.cross u N ≠ 0)
    (hW : ⟪W, Minimality.cross u N⟫ ≠ 0) : ∃ r : ℝ, V = r • W := by
  have hd : 0 < ⟪Minimality.cross u N, Minimality.cross u N⟫ := real_inner_self_pos.mpr hm
  have a := perp_expand8 u N V huN hVu hVN
  have b := perp_expand8 u N W huN hWu hWN
  refine ⟨⟪V, Minimality.cross u N⟫ / ⟪W, Minimality.cross u N⟫, ?_⟩
  set m := Minimality.cross u N
  set d := ⟪m, m⟫
  have hd0 : d ≠ 0 := hd.ne'
  have hV : V = (⟪V, m⟫ / d) • m := by
    rw [div_eq_inv_mul, mul_smul, ← a, smul_smul, inv_mul_cancel₀ hd0, one_smul]
  have hW' : W = (⟪W, m⟫ / d) • m := by
    rw [div_eq_inv_mul, mul_smul, ← b, smul_smul, inv_mul_cancel₀ hd0, one_smul]
  have key : ∀ c : ℝ, c ≠ 0 → W = (c / d) • m → (⟪V, m⟫ / c) • W = (⟪V, m⟫ / d) • m := by
    intro c hc h; rw [h, smul_smul]; congr 1; field_simp
  rw [key _ hW hW']
  exact hV

/-- **`V025 = r V025v`, `r < 0`**: both are orthogonal to `x2 - x0` and `N2`, and their `N0`-pairings have
opposite signs (`v025_fixed_02`, `n0_W`). -/
theorem v025_eq_neg_smul (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hh5 : 1 < h012 x 5) : ∃ r : ℝ, r < 0 ∧ V025 x = r • V025v x F := by
  have hO : OB1 x := hCR.1
  have hch := chamber24_of_hole hCR
  have B := base_of_ob1 F hO
  have H : Minimality.T24.ResidueRows.Facts (Yf x) s t :=
    Minimality.T24.ResidueRows.facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  obtain ⟨hN0V, hN2V, hDen⟩ := v025_fixed_02 F hO H
  have heq : ∀ i, ⟪x i - x 5, V025 x⟫ = Den025 x * h025 x i := fun i => by
    rw [h025]; field_simp [hDen.ne']
  have hu_V : ⟪x 2 - x 0, V025 x⟫ = 0 := by
    have h := h025_502 F hDen.ne'
    rw [show x 2 - x 0 = (x 2 - x 5) - (x 0 - x 5) by abel, inner_sub_left, heq, heq, h.2.1, h.2.2]; ring
  have hu_W : ⟪x 2 - x 0, V025v x F⟫ = 0 := by
    rw [diff_W F hO 0 2, B.hh0, B.hh2, B.hY02, B.hY22]; ring
  have hN2W := n2_W F hch hO hh5
  have hN0W := n0_W F hch hO hh5
  have huN : ⟪F.N 2, x 2 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]; ring
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hu0 : x 2 - x 0 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have hN2ne : F.N 2 ≠ 0 := fun h => by have := B.hf2; rw [h, inner_zero_left] at this; exact lt_irrefl _ this
  have huu := real_inner_self_pos.mpr hu0
  have hNN := real_inner_self_pos.mpr hN2ne
  have hm : Minimality.cross (x 2 - x 0) (F.N 2) ≠ 0 := by
    intro h
    have := inner_cross_cross' (x 2 - x 0) (F.N 2) (x 2 - x 0) (F.N 2)
    rw [h, inner_zero_left, real_inner_comm, huN] at this
    nlinarith [mul_pos huu hNN]
  have hWne : ⟪V025v x F, Minimality.cross (x 2 - x 0) (F.N 2)⟫ ≠ 0 := by
    intro h0
    have := perp_expand8 (x 2 - x 0) (F.N 2) (V025v x F) huN
      (by rw [real_inner_comm]; exact hu_W) (by rw [real_inner_comm]; exact hN2W)
    rw [h0, zero_smul] at this
    have hd := real_inner_self_pos.mpr hm
    rcases smul_eq_zero.mp this with h | h
    · exact hd.ne' h
    · rw [h, inner_zero_right] at hN0W; exact lt_irrefl _ hN0W
  obtain ⟨r, hr⟩ := smul_of_perp (x 2 - x 0) (F.N 2) (V025 x) (V025v x F) huN
    (by rw [real_inner_comm]; exact hu_V) (by rw [real_inner_comm]; exact hN2V)
    (by rw [real_inner_comm]; exact hu_W) (by rw [real_inner_comm]; exact hN2W) hm hWne
  refine ⟨r, ?_, hr⟩
  by_contra hr0; push Not at hr0
  rw [hr, real_inner_smul_right] at hN0V
  nlinarith

/-! ### 3. The letter `Letter025` from facet signs at `W = V025v` -/

/-- **`Letter025` from `W`.**  Facet signs at `W` (`N0 < 0`, `N2 = 0`, `N5 < 0` are automatic from `h5 > 1`),
`N1 < 0, N3 > 0, N4 < 0, N6 > 0, N7 > 0`, either `N8 > 0` or (`N8 < 0` and the alternating quad fails),
and pairwise distinct depths of `x2..x6` at `W`.  (`V025 = r W`, `r < 0`.) -/
theorem letter025_of_W (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hh5 : 1 < h012 x 5)
    (hn1 : ⟪F.N 1, V025v x F⟫ < 0) (hn3 : 0 < ⟪F.N 3, V025v x F⟫) (hn4 : ⟪F.N 4, V025v x F⟫ < 0)
    (hn6 : 0 < ⟪F.N 6, V025v x F⟫) (hn7 : 0 < ⟪F.N 7, V025v x F⟫)
    (hn8 : 0 < ⟪F.N 8, V025v x F⟫ ∨
      (⟪F.N 8, V025v x F⟫ < 0 ∧ ¬ AltQuad025 (h025 x 2) (h025 x 6) (h025 x 3) (h025 x 4)))
    (hdist : ∀ i ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), ∀ j ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)),
      i ≠ j → ⟪x i - x j, V025v x F⟫ ≠ 0) :
    Letter025 x F := by
  have hO : OB1 x := hCR.1
  have hch := chamber24_of_hole hCR
  have H : Minimality.T24.ResidueRows.Facts (Yf x) s t :=
    Minimality.T24.ResidueRows.facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  obtain ⟨-, -, hDen⟩ := v025_fixed_02 F hO H
  obtain ⟨r, hr, hV⟩ := v025_eq_neg_smul F hCR hh5
  have hN5 := n5_W F hch hO hh5
  have pair : ∀ k, ⟪F.N k, V025 x⟫ = r * ⟪F.N k, V025v x F⟫ := fun k => by
    rw [hV, real_inner_smul_right]
  have heq : ∀ i, ⟪x i - x 5, V025 x⟫ = Den025 x * h025 x i := fun i => by
    rw [h025]; field_simp [hDen.ne']
  have hnt : ¬ LC025Tie x F := by
    unfold LC025Tie
    rintro (h | h | h | h | h | ⟨i, hi, j, hj, hij, he⟩)
    · rw [pair] at h; nlinarith
    · rw [pair] at h; nlinarith
    · rw [pair] at h; nlinarith
    · rw [pair] at h; nlinarith
    · rw [pair] at h; rcases hn8 with h8 | ⟨h8, -⟩ <;> nlinarith
    · apply hdist i hi j hj hij
      have e : ⟪x i - x j, V025 x⟫ = 0 := by
        rw [show x i - x j = (x i - x 5) - (x j - x 5) by abel, inner_sub_left, heq, heq, he]; ring
      rw [hV, real_inner_smul_right] at e
      rcases mul_eq_zero.mp e with h | h
      · exact absurd h hr.ne
      · exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hnt, ?_⟩
  · rw [pair]; nlinarith
  · rw [pair]; nlinarith
  · rw [pair]; nlinarith
  · rw [pair]; nlinarith
  · rw [pair]; nlinarith
  · rw [pair]; nlinarith
  · rcases hn8 with h8 | ⟨h8, hA⟩
    · left; rw [pair]; nlinarith
    · right; exact ⟨by rw [pair]; nlinarith, hA⟩

theorem letterOK_of_W (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hh5 : 1 < h012 x 5)
    (hn1 : ⟪F.N 1, V025v x F⟫ < 0) (hn3 : 0 < ⟪F.N 3, V025v x F⟫) (hn4 : ⟪F.N 4, V025v x F⟫ < 0)
    (hn6 : 0 < ⟪F.N 6, V025v x F⟫) (hn7 : 0 < ⟪F.N 7, V025v x F⟫)
    (hn8 : 0 < ⟪F.N 8, V025v x F⟫ ∨
      (⟪F.N 8, V025v x F⟫ < 0 ∧ ¬ AltQuad025 (h025 x 2) (h025 x 6) (h025 x 3) (h025 x 4)))
    (hdist : ∀ i ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), ∀ j ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)),
      i ≠ j → ⟪x i - x j, V025v x F⟫ ≠ 0) : LetterOK x F :=
  letterOK_of_letter025 (letter025_of_W F hCR hh5 hn1 hn3 hn4 hn6 hn7 hn8 hdist)

/-! ### 4. The mirror `W'` (A390 section 1) -/

/-- **Mirror facts (A390 section 1, automatic part).**  At the mirror `(x o pi24, sym24 F)`, `h'_3 >= 1` gives
`h'_5 > 1` (`h012 (x o pi24) 5` is the height of `x4` over `V016`), hence `tau' > 0` and, at
`W' = V025v (x o pi24) (sym24 F)` (`= V016 + tau' (-N1)`), in `x`-labels (`sig24`: `N0 <-> N1`, `N2 <-> N4`):
`N1.W' < 0`, `N4.W' = 0`, `N5.W' < 0`. -/
theorem mirror_W_facts (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (h3 : 1 ≤ h012 (x ∘ pi24) 3) :
    1 < h012 (x ∘ pi24) 5 ∧
    0 < ⟪F.N 4, V012 (x ∘ pi24)⟫ / (-⟪F.N 4, -F.N 1⟫) ∧
    ⟪F.N 1, V025v (x ∘ pi24) (sym24 F)⟫ < 0 ∧ ⟪F.N 4, V025v (x ∘ pi24) (sym24 F)⟫ = 0 ∧
    ⟪F.N 5, V025v (x ∘ pi24) (sym24 F)⟫ < 0 := by
  have hC := coreRest_mirror hCR hR
  have hh5 := h5_gt_of_h3 (sym24 F) hC h3
  have hch := chamber24_of_hole hC
  have hO := hC.1
  exact ⟨hh5, tau025_pos (sym24 F) hch hO hh5, n0_W (sym24 F) hch hO hh5, n2_W (sym24 F) hch hO hh5,
    n5_W (sym24 F) hch hO hh5⟩

/-- **`MirrorW`**: the checkable mirror signs of A390 section 1 (in the `sym24` labels of the mirror point;
`x`-labels: `N0.W' < 0, N2.W' < 0, N3.W' > 0, N7.W' > 0, N8.W' > 0` and `N6.W' > 0`, or `N6.W' < 0` with the
alternating quad failing; depths `z6, z3, z5, z4, z2` pairwise distinct at `W'`). -/
def MirrorW (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  1 ≤ h012 (x ∘ pi24) 3 ∧
  ⟪(sym24 F).N 1, V025v (x ∘ pi24) (sym24 F)⟫ < 0 ∧ 0 < ⟪(sym24 F).N 3, V025v (x ∘ pi24) (sym24 F)⟫ ∧
  ⟪(sym24 F).N 4, V025v (x ∘ pi24) (sym24 F)⟫ < 0 ∧ 0 < ⟪(sym24 F).N 6, V025v (x ∘ pi24) (sym24 F)⟫ ∧
  0 < ⟪(sym24 F).N 7, V025v (x ∘ pi24) (sym24 F)⟫ ∧
  (0 < ⟪(sym24 F).N 8, V025v (x ∘ pi24) (sym24 F)⟫ ∨
    (⟪(sym24 F).N 8, V025v (x ∘ pi24) (sym24 F)⟫ < 0 ∧
      ¬ AltQuad025 (h025 (x ∘ pi24) 2) (h025 (x ∘ pi24) 6) (h025 (x ∘ pi24) 3) (h025 (x ∘ pi24) 4))) ∧
  ∀ i ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), ∀ j ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)),
    i ≠ j → ⟪(x ∘ pi24) i - (x ∘ pi24) j, V025v (x ∘ pi24) (sym24 F)⟫ ≠ 0

/-- **`LC046_06` closes under `MirrorW`.** -/
theorem letterOK_mirror_of_W (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hM : MirrorW x F) : LetterOK (x ∘ pi24) (sym24 F) := by
  obtain ⟨h3, hn1, hn3, hn4, hn6, hn7, hn8, hd⟩ := hM
  have hC := coreRest_mirror hCR hR
  exact letterOK_of_W (sym24 F) hC (h5_gt_of_h3 (sym24 F) hC h3) hn1 hn3 hn4 hn6 hn7 hn8 hd

/-! ### 5. The corner `B1LCorner8` and the assembly -/

/-- **`B1LCorner8`**: `B1LCorner7` minus the points with `MirrorW`. -/
def B1LCorner8 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop := B1LCorner7 x F ∧ ¬ MirrorW x F

theorem b1l_closed8 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hL1b : BoxL1b x F) (hc : ¬ B1LCorner8 x F) : IsRupert (univ.image x) := by
  by_contra hR
  have h7 : B1LCorner7 x F := by
    by_contra h
    exact hR (b1l_closed7 F hCR hL1b h)
  have hM : MirrorW x F := by
    by_contra h
    exact hc ⟨h7, h⟩
  exact h7.2.2 (letterOK_mirror_of_W F hCR hR hM)

/-- **Open corner (left).** -/
def G13TieB1L_open8 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxL1b x F → (H3_num x ≤ 0 ∨ H4_num x ≤ 0) → LC012Tie x F → B1LCorner8 x F →
    G13b1 (x ∘ pi24) (sym24 F)

/-- **Open corner (right, mirror).** -/
def G13TieB1R_open8 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxR1b x F → (H3_num (x ∘ pi24) ≤ 0 ∨ H4_num (x ∘ pi24) ≤ 0) →
    LC012Tie (x ∘ pi24) (sym24 F) → B1LCorner8 (x ∘ pi24) (sym24 F) → G13b1 x F

theorem open7_of_open8L (h : G13TieB1L_open8) : G13TieB1L_open7 := by
  intro x F s t hh hbox hH ht hc7
  by_cases hc : B1LCorner8 x F
  · exact h x F s t hh hbox hH ht hc
  · exact (hh.1.2.2.2.2.2.2.2 (Or.inl (b1l_closed8 F hh.1 hbox hc))).elim

theorem open7_of_open8R (h : G13TieB1R_open8) : G13TieB1R_open7 := by
  intro x F s t hh hbox hH ht hc7
  by_cases hc : B1LCorner8 (x ∘ pi24) (sym24 F)
  · exact h x F s t hh hbox hH ht hc
  · have hR : ¬ IsRupert (univ.image x) := fun h => hh.1.2.2.2.2.2.2.2 (Or.inl h)
    exact (hR (isRupert_of_comp_pi24
      (b1l_closed8 (sym24 F) (coreRest_mirror hh.1 hR) hbox hc))).elim

/-- **Assembly 12.**  `ChainTailG13_leaf2` from the two corner Props of `B1LCorner8`. -/
theorem chainTailG13_leaf2_of_props12 (hL : G13TieB1L_open8) (hR : G13TieB1R_open8) :
    ChainTailG13_leaf2 :=
  chainTailG13_leaf2_of_props11 (open7_of_open8L hL) (open7_of_open8R hR)


/-! ### 6. RH4: the denominator-free view `w35` (A390 section 2) -/

/-- `w35 = <a,a> b - <a,b> a`, `a = x3 - x5`, `b = x5 - x2` (Euclidean inner products; the frame Gram
matrix is the Euclidean one in `R^3`). -/
noncomputable def w35 (x : Fin 7 → ℝ³) : ℝ³ :=
  ⟪x 3 - x 5, x 3 - x 5⟫ • (x 5 - x 2) - ⟪x 3 - x 5, x 5 - x 2⟫ • (x 3 - x 5)

/-- Identity 1: `N6.w35 = 0 = N6.(x3 - x5)` (facet 6 = `{2,3,5}`). -/
theorem w35_n6 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 6, w35 x⟫ = 0 ∧ ⟪F.N 6, x 3 - x 5⟫ = 0 := by
  have ha : ⟪F.N 6, x 3 - x 5⟫ = 0 := by
    rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring
  have hb : ⟪F.N 6, x 5 - x 2⟫ = 0 := by
    rw [F.inner_sub, F.zero 6 5 (by decide), F.zero 6 2 (by decide)]; ring
  refine ⟨?_, ha⟩
  unfold w35
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, ha, hb]; ring

/-- Identity 2: `z3(w35) = z5(w35)` identically. -/
theorem w35_z35 (x : Fin 7 → ℝ³) : ⟪x 3 - x 5, w35 x⟫ = 0 := by
  unfold w35
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring

/-- Identity 3: `z5(w35) - z2(w35) > 0` strictly (Cauchy-Schwarz; `x2, x3, x5` not collinear). -/
theorem w35_z52 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪x 5 - x 2, w35 x⟫ := by
  have hb3 : 0 < -F.f 3 (x 2) := by have := F.neg 3 2 (by decide); linarith
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have ha0 : x 3 - x 5 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have ha : ⟪F.N 3, x 3 - x 5⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 3 (by decide), F.zero 3 5 (by decide)]; ring
  have hb : ⟪F.N 3, x 5 - x 2⟫ = -F.f 3 (x 2) := by
    rw [F.inner_sub, F.zero 3 5 (by decide)]; ring
  have hcr : Minimality.cross (x 3 - x 5) (x 5 - x 2) ≠ 0 := by
    intro hz
    have h := cross_cross_eq (x 3 - x 5) (x 5 - x 2) (F.N 3)
    rw [hz, cross_zero_left', real_inner_comm, ha, zero_smul, zero_sub] at h
    have h2 : ⟪x 5 - x 2, F.N 3⟫ • (x 3 - x 5) = 0 := by
      have := h.symm; rwa [neg_eq_zero] at this
    rcases smul_eq_zero.mp h2 with h3 | h3
    · rw [real_inner_comm, hb] at h3; linarith
    · exact ha0 h3
  have h1 := inner_cross_cross' (x 3 - x 5) (x 5 - x 2) (x 3 - x 5) (x 5 - x 2)
  have hpos := real_inner_self_pos.mpr hcr
  have hba : ⟪x 5 - x 2, x 3 - x 5⟫ = ⟪x 3 - x 5, x 5 - x 2⟫ := real_inner_comm _ _
  unfold w35
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hba]
  rw [hba] at h1
  nlinarith [h1, hpos]

/-- Identity 4: `N3.w35 = <a,a> (-f3(x2)) > 0` (`f3(x3) = f3(x5) = 0`, `f3(x2) < 0`), always. -/
theorem w35_n3 (F : S0xFac 9 s0x_S24 x) (hne : x 3 ≠ x 5) :
    ⟪F.N 3, w35 x⟫ = ⟪x 3 - x 5, x 3 - x 5⟫ * (-F.f 3 (x 2)) ∧ 0 < ⟪F.N 3, w35 x⟫ := by
  have ha : ⟪F.N 3, x 3 - x 5⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 3 (by decide), F.zero 3 5 (by decide)]; ring
  have hb : ⟪F.N 3, x 5 - x 2⟫ = -F.f 3 (x 2) := by
    rw [F.inner_sub, F.zero 3 5 (by decide)]; ring
  have e : ⟪F.N 3, w35 x⟫ = ⟪x 3 - x 5, x 3 - x 5⟫ * (-F.f 3 (x 2)) := by
    unfold w35
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, ha, hb]; ring
  refine ⟨e, ?_⟩
  rw [e]
  exact mul_pos (real_inner_self_pos.mpr (sub_ne_zero.mpr hne)) (by have := F.neg 3 2 (by decide); linarith)

/-- Identity 5: `N2.w35 = -<a,b> f2(x3)` and `N7.w35 = <x3 - x5, x3 - x2> f7(x5)`. -/
theorem w35_n2_n7 (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 2, w35 x⟫ = -⟪x 3 - x 5, x 5 - x 2⟫ * F.f 2 (x 3) ∧
    ⟪F.N 7, w35 x⟫ = ⟪x 3 - x 5, x 3 - x 2⟫ * F.f 7 (x 5) := by
  constructor
  · have ha : ⟪F.N 2, x 3 - x 5⟫ = F.f 2 (x 3) := by
      rw [F.inner_sub, F.zero 2 5 (by decide)]; ring
    have hb : ⟪F.N 2, x 5 - x 2⟫ = 0 := by
      rw [F.inner_sub, F.zero 2 5 (by decide), F.zero 2 2 (by decide)]; ring
    unfold w35
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, ha, hb]; ring
  · have ha : ⟪F.N 7, x 3 - x 5⟫ = -F.f 7 (x 5) := by
      rw [F.inner_sub, F.zero 7 3 (by decide)]; ring
    have hb : ⟪F.N 7, x 5 - x 2⟫ = F.f 7 (x 5) := by
      rw [F.inner_sub, F.zero 7 2 (by decide)]; ring
    have hc : ⟪x 3 - x 5, x 3 - x 2⟫ = ⟪x 3 - x 5, x 3 - x 5⟫ + ⟪x 3 - x 5, x 5 - x 2⟫ := by
      rw [← inner_add_right]; congr 1; abel
    unfold w35
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, ha, hb, hc]; ring

end Minimality.G13Corner8Proof
