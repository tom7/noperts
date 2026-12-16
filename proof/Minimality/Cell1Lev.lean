import Minimality.Cell1E9EP
import Minimality.Cell1E5T6
import Minimality.HiddenCapFree

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
  Minimality.Cell1E5T Minimality.Cell1E5T6 Minimality.Cell1E9EP

namespace Minimality.Cell1Lev

variable {x : Fin 7 → ℝ³}

/-- slope of the level-1-6 view: `u5 / G22 = capView (-1) 1 eps`. -/
noncomputable def eps (x : Fin 7 → ℝ³) : ℝ := (h12 x - h02 x) / G22 x
noncomputable def uV (x : Fin 7 → ℝ³) : ℝ³ := capView x (-1) 1 (eps x)
/-- cofactor row `z_v(u5)` of a vertex with frame coordinates `(X, Y, *)` -/
noncomputable def zrow (x : Fin 7 → ℝ³) (X Y : ℝ) : ℝ :=
  G22 x * (Y * (G11 x + h01 x) - X * (G00 x + h01 x)) - (X * h02 x + Y * h12 x) * (h12 x - h02 x)

theorem G22_pos (F : S0xFac 9 s0x_S24 x) : 0 < G22 x := by
  have := pd_Q F 0 0 1 (by simp)
  simp only [Cell1Leaves.Q] at this
  linarith

theorem eps_pos (F : S0xFac 9 s0x_S24 x) (hM3 : h02 x < h12 x) : 0 < eps x :=
  div_pos (sub_pos.2 hM3) (G22_pos F)

theorem inner_uV (F : S0xFac 9 s0x_S24 x) {v : Fin 7} {X Y Z : ℝ}
    (hu : x v - x 1 = X • (x 0 - x 1) + Y • (x 2 - x 1) + Z • (x 6 - x 1)) :
    ⟪x v - x 1, uV x⟫ * G22 x = zrow x X Y := by
  have hG := (G22_pos F).ne'
  rw [uV, depthU hu, eps]; unfold zrow; field_simp; ring

theorem z6_uV (F : S0xFac 9 s0x_S24 x) : ⟪x 6 - x 1, uV x⟫ = 0 := by
  have hG := (G22_pos F).ne'
  have hu6 : x 6 - x 1 = (0:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (1:ℝ) • (x 6 - x 1) := by module
  rw [uV, depthU hu6, eps]; field_simp; ring

theorem pos_of_inner (F : S0xFac 9 s0x_S24 x) {v : Fin 7} {X Y Z : ℝ}
    (hu : x v - x 1 = X • (x 0 - x 1) + Y • (x 2 - x 1) + Z • (x 6 - x 1))
    (hz : 0 < zrow x X Y) : 0 < ⟪x v - x 1, uV x⟫ := by
  have e := inner_uV F hu
  have hG := G22_pos F
  by_contra hn; push Not at hn
  have := mul_le_mul_of_nonneg_right hn hG.le
  rw [zero_mul] at this; linarith

/-- the five facings of `u5` that need no shape hypothesis. -/
theorem facets_auto (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hε : 0 < eps x) :
    ⟪F.N 0, uV x⟫ < 0 ∧ ⟪F.N 1, uV x⟫ < 0 ∧ ⟪F.N 2, uV x⟫ < 0 ∧ 0 < ⟪F.N 5, uV x⟫ ∧
      0 < ⟪F.N 7, uV x⟫ := by
  have hC : T24.CbarIn x := h.1
  have fN := fN_cap (x := x) F
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold uV
  · rw [fN, F.zero 0 2 (by decide), F.zero 0 0 (by decide), F.zero 0 1 (by decide)]
    nlinarith [F.neg 0 6 (by decide)]
  · rw [fN, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
    linarith [F.neg 1 2 (by decide)]
  · rw [fN, F.zero 2 2 (by decide), F.zero 2 0 (by decide), f2rel F]
    have h21 := F.neg 2 1 (by decide)
    have h5 := hC.2.2.1
    nlinarith [mul_pos h5 hε, mul_pos (mul_pos h5 hε) (neg_pos.2 h21)]
  · rw [fN, F.zero 5 2 (by decide), F.zero 5 1 (by decide), F.zero 5 6 (by decide)]
    linarith [F.neg 5 0 (by decide)]
  · rw [fN, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
    nlinarith [F.neg 7 0 (by decide), mul_pos hε (neg_pos.2 (F.neg 7 1 (by decide)))]

theorem det_fr (F : S0xFac 9 s0x_S24 x) (A B m : Fin 7) (w0 w1 w2 : ℝ) :
    Split.det3 (x B - x A) (x m - x A) (capView x w0 w1 w2) =
      det24 x * cd3 (oblX0 x B - oblX0 x A) (oblX2 x B - oblX2 x A) (oblX6 x B - oblX6 x A)
        (oblX0 x m - oblX0 x A) (oblX2 x m - oblX2 x A) (oblX6 x m - oblX6 x A) w0 w1 w2 := by
  exact det_edge F A B m w0 w1 w2

theorem side_val (F : S0xFac 9 s0x_S24 x) (w : ℝ³) (hw : w = -uV x) (v : Fin 7) :
    ⟪x v - x 6, w⟫ = -⟪x v - x 1, uV x⟫ := by
  have e : x v - x 6 = (x v - x 1) - (x 6 - x 1) := by abel
  rw [hw, inner_neg_right, e, inner_sub_left, z6_uV F]; ring

theorem side_val1 (w : ℝ³) (hw : w = -uV x) (v : Fin 7) :
    ⟪x v - x 1, w⟫ = -⟪x v - x 1, uV x⟫ := by
  rw [hw, inner_neg_right]

set_option maxHeartbeats 4000000 in
/-- **Level-1-6 failure rows on `M3`.**  At a hole point with `h02 < h12`, the view
`u5 = G22 * capView (-1) 1 eps` has the level rim edge `1-6`; the lemma returns one of the rows. -/
theorem lev16_fail (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hM3 : h02 x < h12 x) :
    (1 - oblX6 x 3) * G22 x - oblX0 x 3 * (h12 x - h02 x) ≤ 0 ∨
    zrow x 0 1 ≤ 0 ∨ zrow x (oblX0 x 3) (oblX2 x 3) ≤ 0 ∨ zrow x (oblX0 x 5) (oblX2 x 5) ≤ 0 ∨
    oblX6 x 5 * G22 x - oblX2 x 5 * (h12 x - h02 x) ≤ 0 ∨
    0 ≤ ⟪F.N 3, uV x⟫ ∨ 0 ≤ ⟪F.N 4, uV x⟫ ∨ ⟪F.N 6, uV x⟫ ≤ 0 ∨ 0 ≤ ⟪F.N 8, uV x⟫ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hA, hz2, hz3, hz5, hW0, k3, k4, k6, k8⟩ := hcon
  have T := T24.M4.type24OfFac F
  have hC : T24.CbarIn x := h.1
  have hε := eps_pos F hM3
  have hG := G22_pos F
  obtain ⟨n0, n1, n2, n5, n7⟩ := facets_auto F h hε
  obtain ⟨a0, b0, c0', a1, b1, c1', a2, b2, c2', a6, b6, c6'⟩ := obl_vals F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hd : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have he : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hw5 : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by unfold omega5; field_simp
  have hdet := T.det_ne
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ³, w = capView x 1 (-1) (-eps x) := ⟨_, rfl⟩
  have hwneg : w = -uV x := by rw [hwdef, uV]; simp only [capView]; module
  have m0 : 0 < ⟪F.N 0, w⟫ := by rw [hwneg, inner_neg_right]; linarith
  have m1 : 0 < ⟪F.N 1, w⟫ := by rw [hwneg, inner_neg_right]; linarith
  have m2 : 0 < ⟪F.N 2, w⟫ := by rw [hwneg, inner_neg_right]; linarith
  have m3 : 0 < ⟪F.N 3, w⟫ := by rw [hwneg, inner_neg_right]; linarith
  have m4 : 0 < ⟪F.N 4, w⟫ := by rw [hwneg, inner_neg_right]; linarith
  have m5 : ⟪F.N 5, w⟫ < 0 := by rw [hwneg, inner_neg_right]; linarith
  have m6 : ⟪F.N 6, w⟫ < 0 := by rw [hwneg, inner_neg_right]; linarith
  have m7 : ⟪F.N 7, w⟫ < 0 := by rw [hwneg, inner_neg_right]; linarith
  have m8 : 0 < ⟪F.N 8, w⟫ := by rw [hwneg, inner_neg_right]; linarith
  have hfac : ∀ t, (E5AV.p5 t = true → 0 < ⟪F.N t, w⟫) ∧ (E5AV.p5 t = false → ⟪F.N t, w⟫ < 0) := by
    intro t
    fin_cases t <;> simp [E5AV.p5] <;> assumption
  -- representation of vertices
  have hu2 : x 2 - x 1 = (0:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by module
  have hu3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [T.rep 3]; module
  have hu5 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; module
  have s2 : 0 < ⟪x 2 - x 1, uV x⟫ := pos_of_inner F hu2 hz2
  have s3 : 0 < ⟪x 3 - x 1, uV x⟫ := pos_of_inner F hu3 hz3
  have s5 : 0 < ⟪x 5 - x 1, uV x⟫ := pos_of_inner F hu5 hz5
  have v2 := side_val F w hwneg 2
  have v3 := side_val F w hwneg 3
  have v5 := side_val F w hwneg 5
  have w2 := side_val1 w hwneg 2
  have w3 := side_val1 w hwneg 3
  have w5 := side_val1 w hwneg 5
  -- hidden x4
  have h4 := T24.Cell.hidden_of_three_facets_sign F (w := w) 4 0 3 6 3 8 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨m3, m8, m4⟩)
  -- hidden x0 by the cone 1,2,5
  have h0 : ∃ p ∈ univ.image x, ∃ q ∈ univ.image x, ∃ r ∈ univ.image x,
      0 < Split.det3 (q - p) (r - p) w ∧ 0 < Split.det3 (q - p) (x 0 - p) w ∧
      0 < Split.det3 (r - q) (x 0 - q) w ∧ 0 < Split.det3 (p - r) (x 0 - r) w := by
    have e1 : x 1 - x 0 = (-1:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by module
    have e2 : x 2 - x 0 = (-1:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by module
    have e5 : x 5 - x 0 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) +
        oblX6 x 5 • (x 6 - x 1) := by rw [T.rep 5]; module
    have hD : Split.det3 (x 1 - x 0) (x 2 - x 0) (x 5 - x 0) ≠ 0 := by
      rw [e1, e2, e5, Minimality.Cell1E9EP.det3_frame, Minimality.Cell1E9EP.det24_eq]
      have : cd3 (-1) 0 0 (-1) 1 0 (oblX0 x 5 - 1) (oblX2 x 5) (oblX6 x 5) = -oblX6 x 5 := by
        simp only [cd3]; ring
      rw [this]
      exact mul_ne_zero hdet (neg_ne_zero.2 hf.ne')
    have hdo : 0 < oblX0 x 5 + oblX2 x 5 - 1 := by rw [← hw5]; exact mul_pos hC.2.2.1 hf
    have hle : oblX2 x 5 * eps x < oblX6 x 5 := by
      rw [eps, ← mul_div_assoc, div_lt_iff₀ hG]; linarith
    have hcone : w = (-((oblX0 x 5 + oblX2 x 5 - 1) * eps x) / oblX6 x 5) • (x 1 - x 0) +
        ((oblX2 x 5 * eps x - oblX6 x 5) / oblX6 x 5) • (x 2 - x 0) +
        (-eps x / oblX6 x 5) • (x 5 - x 0) := by
      rw [hwdef, e1, e2, e5]; simp only [capView]
      match_scalars <;> field_simp <;> ring
    have hc : (0 < (-((oblX0 x 5 + oblX2 x 5 - 1) * eps x) / oblX6 x 5) ∧
        0 < ((oblX2 x 5 * eps x - oblX6 x 5) / oblX6 x 5) ∧ 0 < (-eps x / oblX6 x 5)) ∨
      ((-((oblX0 x 5 + oblX2 x 5 - 1) * eps x) / oblX6 x 5) < 0 ∧
        ((oblX2 x 5 * eps x - oblX6 x 5) / oblX6 x 5) < 0 ∧ (-eps x / oblX6 x 5) < 0) := by
      right
      refine ⟨div_neg_of_neg_of_pos (by nlinarith [mul_pos hdo hε]) hf,
        div_neg_of_neg_of_pos (by linarith) hf, div_neg_of_neg_of_pos (by linarith) hf⟩
    have key := Split.det3_pos_triangle_of_cone (x 0) (x 1) (x 2) (x 5) _ _ _ hD hc
    dsimp only at key
    rw [← hcone] at key
    have mi : ∀ i : Fin 7, x i ∈ univ.image x := fun i => mem_image_of_mem _ (mem_univ _)
    rcases key with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩
    · exact ⟨x 1, mi 1, x 2, mi 2, x 5, mi 5, g1, g2, g3, g4⟩
    · exact ⟨x 1, mi 1, x 5, mi 5, x 2, mi 2, g1, g2, g3, g4⟩
  -- the arch determinant and the orientation tests
  have archP : Split.det3 (x 6 - x 3) (x 2 - x 1) w =
      det24 x * (oblX0 x 3 * eps x - (1 - oblX6 x 3)) := by
    have e63 : x 6 - x 3 = (-oblX0 x 3) • (x 0 - x 1) + (-oblX2 x 3) • (x 2 - x 1) +
        (1 - oblX6 x 3) • (x 6 - x 1) := by rw [T.rep 3]; module
    rw [hu2, e63, hwdef, capView, Minimality.Cell1E9EP.det3_frame, Minimality.Cell1E9EP.det24_eq]
    simp only [cd3]; ring
  have archN : Split.det3 (x 1 - x 2) (x 3 - x 6) w =
      det24 x * ((1 - oblX6 x 3) - oblX0 x 3 * eps x) := by
    have e12 : x 1 - x 2 = (0:ℝ) • (x 0 - x 1) + (-1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by module
    have e36 : x 3 - x 6 = (oblX0 x 3) • (x 0 - x 1) + (oblX2 x 3) • (x 2 - x 1) +
        (oblX6 x 3 - 1) • (x 6 - x 1) := by rw [T.rep 3]; module
    rw [e12, e36, hwdef, capView, Minimality.Cell1E9EP.det3_frame, Minimality.Cell1E9EP.det24_eq]
    simp only [cd3]; ring
  have horP : Split.det3 (x 2 - x 1) (x 5 - x 1) w = det24 x * (oblX6 x 5 + oblX0 x 5 * eps x) := by
    rw [hwdef, det_fr F 1 2 5]
    simp only [cd3, a1, b1, c1', a2, b2, c2']; ring
  have horN : Split.det3 (x 6 - x 1) (x 3 - x 1) w = det24 x * (-(oblX0 x 3 + oblX2 x 3)) := by
    rw [hwdef, det_fr F 1 6 3]
    simp only [cd3, a1, b1, c1', a6, b6, c6']; ring
  have hlev6 : ⟪x 6 - x 1, w⟫ = 0 := by rw [side_val1 w hwneg, z6_uV F]; ring
  have hrange : ∀ m : Fin 7, (∀ i : ZMod 5, m ≠ E5AV.c5 i) → m = 0 ∨ m = 4 := by decide
  have hrangeN : ∀ m : Fin 7, (∀ i : ZMod 5, m ≠ E5AV.c5 (-i)) → m = 0 ∨ m = 4 := by decide
  have hεG : eps x * G22 x = h12 x - h02 x := by
    have := (G22_pos F).ne'
    rw [eps]; field_simp
  have contra : ¬ (1 - oblX6 x 3 ≤ oblX0 x 3 * eps x) := by
    intro hle
    have : (1 - oblX6 x 3) * G22 x ≤ oblX0 x 3 * eps x * G22 x :=
      mul_le_mul_of_nonneg_right hle hG.le
    nlinarith
  obtain ⟨cp0, cp1, cp2, cp3, cp4, -⟩ := c5_vals
  have cn : E5AV.c5 (-0) = 1 ∧ E5AV.c5 (-1) = 6 ∧ E5AV.c5 (-2) = 3 ∧ E5AV.c5 (-3) = 5 ∧
      E5AV.c5 (-4) = 2 := by decide
  obtain ⟨cn0, cn1, cn2, cn3, cn4⟩ := cn
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · -- reversed rim, a = 0
    have horr : 0 < Split.det3 (x (E5AV.c5 (-1)) - x (E5AV.c5 (-0)))
        (x (E5AV.c5 (-2)) - x (E5AV.c5 (-0))) w := by
      rw [cn0, cn1, cn2, horN]; exact mul_pos_of_neg_of_neg hneg (by linarith)
    obtain ⟨hinj, hR⟩ := T24.EH.strictRimN_of_facets F (by norm_num) E5AV.c5 E5AV.c5_inj E5AV.p5
      E5AV.c5_cyc w hfac (fun i => E5AV.c5 (-i)) (Or.inr rfl) horr
    have hH : Split.HiddenInTriangles x w (fun i => E5AV.c5 (-i)) := by
      intro m hm
      rcases hrangeN m hm with rfl | rfl
      · exact h0
      · exact h4
    have hlev : ⟪x (E5AV.c5 (-(0 + 1))) - x (E5AV.c5 (-0)), w⟫ = 0 := by
      rw [zero_add, cn0, cn1]; exact hlev6
    have key : ∀ j : ZMod 5, j ≠ 0 → j ≠ 0 + 1 → j = 2 ∨ j = 3 ∨ j = 4 := by decide
    have hs : ∀ j : ZMod 5, j ≠ 0 → j ≠ 0 + 1 →
        0 < (-1 : ℝ) * ⟪x (E5AV.c5 (-j)) - x (E5AV.c5 (-0)), w⟫ := by
      intro j hj hj'
      rw [cn0]
      rcases key j hj hj' with rfl | rfl | rfl
      · rw [cn2, w3]; linarith
      · rw [cn3, w5]; linarith
      · rw [cn4, w2]; linarith
    have ext := T24.Atlas.holeLeaf_level_extremum_wrap h (k := 5) (by norm_num)
      (fun i => E5AV.c5 (-i)) hinj w hR hH 0 hlev (-1) (Or.inr rfl) hs
    have q1 : (-(0 - 1) : ZMod 5) = 1 := by decide
    have q2 : (-(0 + 2) : ZMod 5) = 3 := by decide
    have q3 : (-(0 + 1) : ZMod 5) = 4 := by decide
    have ext' : 0 ≤ Split.det3 (x (E5AV.c5 (-0)) - x (E5AV.c5 (-(0 - 1))))
        (x (E5AV.c5 (-(0 + 2))) - x (E5AV.c5 (-(0 + 1)))) w := ext
    rw [q1, q2, q3, cn0, cp1, cp3, cp4] at ext'
    rw [archN] at ext'
    have hpos' : 0 < (1 - oblX6 x 3) - oblX0 x 3 * eps x := by linarith [not_le.1 contra]
    have := mul_neg_of_neg_of_pos hneg hpos'
    linarith
  · -- rim `c5`, a = 4
    have horp : 0 < Split.det3 (x (E5AV.c5 1) - x (E5AV.c5 0)) (x (E5AV.c5 2) - x (E5AV.c5 0)) w := by
      rw [cp0, cp1, cp2, horP]; exact mul_pos hpos (by nlinarith [mul_pos hd hε])
    obtain ⟨hinj, hR⟩ := T24.EH.strictRimN_of_facets F (by norm_num) E5AV.c5 E5AV.c5_inj E5AV.p5
      E5AV.c5_cyc w hfac E5AV.c5 (Or.inl rfl) horp
    have hH : Split.HiddenInTriangles x w E5AV.c5 := by
      intro m hm
      rcases hrange m hm with rfl | rfl
      · exact h0
      · exact h4
    have hlev : ⟪x (E5AV.c5 (4 + 1)) - x (E5AV.c5 4), w⟫ = 0 := by
      have e : (4 + 1 : ZMod 5) = 0 := by decide
      rw [e, cp0, cp4]
      have : x 1 - x 6 = -(x 6 - x 1) := by abel
      rw [this, inner_neg_left, hlev6, neg_zero]
    have key : ∀ j : ZMod 5, j ≠ 4 → j ≠ 4 + 1 → j = 1 ∨ j = 2 ∨ j = 3 := by decide
    have hs : ∀ j : ZMod 5, j ≠ 4 → j ≠ 4 + 1 →
        0 < (-1 : ℝ) * ⟪x (E5AV.c5 j) - x (E5AV.c5 4), w⟫ := by
      intro j hj hj'
      rw [cp4]
      rcases key j hj hj' with rfl | rfl | rfl
      · rw [cp1, v2]; linarith
      · rw [cp2, v5]; linarith
      · rw [cp3, v3]; linarith
    have ext := T24.Atlas.holeLeaf_level_extremum_wrap h (k := 5) (by norm_num)
      E5AV.c5 hinj w hR hH 4 hlev (-1) (Or.inr rfl) hs
    have q1 : (4 - 1 : ZMod 5) = 3 := by decide
    have q2 : (4 + 2 : ZMod 5) = 1 := by decide
    have q3 : (4 + 1 : ZMod 5) = 0 := by decide
    rw [q1, q2, q3, cp4, cp3, cp1, cp0, archP] at ext
    have h2 := (mul_nonneg_iff_of_pos_left hpos).1 ext
    exact contra (by linarith)

end Minimality.Cell1Lev
