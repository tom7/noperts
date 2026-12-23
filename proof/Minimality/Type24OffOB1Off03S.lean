module

public import Minimality.Type24OffOB1Off03R

/-!
# Type 24 off-`OB1`: the chord-`03` view on the tie rims T9 / T10 and with rim-only letters (job OFF03-T9T10)

nopert229 notes/R25BBL-SPEC.md, section 17 (a), (b).
* `Off03LetTie''` = `Off03LetTie'` or `Off03TieSep` (T9: tie `-+-+`, rim `0 3 2 6 1`, `σ = -1`; T10: tie `-++-`, rim `0 3 6 2 1`,
  `σ = +1`); both close through the depth-separated branch, whose det3 letters are explicit conjuncts (SAMPLED: they hold
  whenever the base letters do, 21 / 40 and 61 / 80 tie points); `off03_faceChordView_tie''`.
* `off03_slide_r`, `off03_far_r`: the slide with distinctness / far-vertex / `hoff` letters on rim indices only;
  `Off03Let''` = `Off03Let'` or `Off03Let61` (rim `0 3 6 1` without the `x2` letters); `off03_faceChordView''`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Topology
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Sym
open Minimality.RimFromSigns Minimality.T24.Q45

namespace Minimality.T24.OSpec
open Minimality.T24.Mer

variable {x : Fin 7 → ℝ³}

private theorem t9_ev_detprod {e y e2 u0 w : ℝ³} (h : det3 e y u0 * det3 e e2 u0 < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), det3 e y (u0 + t • w) * det3 e e2 (u0 + t • w) < 0 := by
  have hf : (fun t : ℝ => det3 e y (u0 + t • w) * det3 e e2 (u0 + t • w)) =
      fun t => (det3 e y u0 + t * det3 e y w) * (det3 e e2 u0 + t * det3 e e2 w) := by
    ext t; rw [det3_add_right, det3_smul_right, det3_add_right, det3_smul_right]
  have hc : ContinuousAt (fun t : ℝ => det3 e y (u0 + t • w) * det3 e e2 (u0 + t • w)) 0 := by
    rw [hf]
    exact ((continuous_const.add (continuous_id.mul continuous_const)).mul
      (continuous_const.add (continuous_id.mul continuous_const))).continuousAt
  have h0 : (fun t : ℝ => det3 e y (u0 + t • w) * det3 e e2 (u0 + t • w)) 0 < 0 := by
    simp only [zero_smul, add_zero]; exact h
  filter_upwards [(hc.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds] with t ht
  exact ht

private theorem t9_slide_inner (p q : Fin 7) (t σ : ℝ) :
    ⟪x p, off03_n x + t • (σ • (x 3 - x 0))⟫ - ⟪x q, off03_n x + t • (σ • (x 3 - x 0))⟫ =
      ⟪x p - x q, off03_n x⟫ + t * σ * ⟪x p - x q, x 3 - x 0⟫ := by
  rw [← inner_sub_left, inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring

private theorem t9_det_neg (a b c d : ℝ³) : det3 a (b - c) d = - det3 a (c - b) d := by
  simp only [det3_expand, PiLp.sub_apply]; ring

private theorem t9_det_add (a v d : ℝ³) : det3 a (a + v) d = det3 a v d := by
  simp only [det3_expand, PiLp.add_apply]; ring

/-- the four slide facts shared by T9 / T10: `x 1` strictly between `x 0` and `x 3` along `e` at the tie. -/
private theorem t9_tie_facts (hz30 : ⟪x 3, off03_n x⟫ = ⟪x 0, off03_n x⟫) (h10 : ⟪x 1, off03_n x⟫ = ⟪x 0, off03_n x⟫) :
    ⟪x 1 - x 3, off03_n x⟫ = 0 ∧ ⟪x 0 - x 3, off03_n x⟫ = 0 ∧
    ⟪x 1 - x 3, x 3 - x 0⟫ = ⟪x 1 - x 0, x 3 - x 0⟫ - ⟪x 3 - x 0, x 3 - x 0⟫ ∧
    ⟪x 0 - x 3, x 3 - x 0⟫ = - ⟪x 3 - x 0, x 3 - x 0⟫ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inner_sub_left, h10, hz30]; ring
  · rw [inner_sub_left, hz30]; ring
  · rw [show x 1 - x 3 = (x 1 - x 0) - (x 3 - x 0) by abel, inner_sub_left]
  · rw [show x 0 - x 3 = -(x 3 - x 0) by abel, inner_neg_left]

/-- **T9**: rim `0 3 2 6 1`, tie `z1 = z0` with `x 1` strictly between `x 0` and `x 3` along `e`, `z2 < z0`,
`σ = -1`; the rim is depth-separated (a = 2, c = 1: edge `2 6`, vertex `3`). -/
private theorem off03tb_fcv_2613 {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F) (hT : Off03Tie1 (x := x))
    (hd2 : ⟪x 1 - x 0, x 3 - x 0⟫ < ⟪x 3 - x 0, x 3 - x 0⟫)
    (h20 : ⟪x 2, off03_n x⟫ < ⟪x 0, off03_n x⟫)
    (hf26 : F.f 3 (x 2) < F.f 3 (x 6)) (hf21 : F.f 3 (x 2) < F.f 3 (x 1))
    (hN0 : ⟪F.N 0, off03_n x⟫ < 0) (hN1 : 0 < ⟪F.N 1, off03_n x⟫) (hN5 : ⟪F.N 5, off03_n x⟫ < 0)
    (hN7 : 0 < ⟪F.N 7, off03_n x⟫)
    (p0 : det3 (x 6 - x 2) (x 0 - x 3) (off03_n x) * det3 (x 6 - x 2) (x 3 - x 2) (off03_n x) < 0)
    (p1 : det3 (x 6 - x 2) (x 1 - x 3) (off03_n x) * det3 (x 6 - x 2) (x 3 - x 2) (off03_n x) < 0) :
    FaceChordView F 3 := by
  obtain ⟨h10, hd0, hdE⟩ := hT
  obtain ⟨f01, f10, f31, f13⟩ := off03tb_tie_facts (x := x) hd0 hdE
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  obtain ⟨l0, l1, l2, l3⟩ := off03_lt6 hC
  have z30 := hC.z30
  obtain ⟨n13, n03, e13, e03⟩ := t9_tie_facts (x := x) z30 h10
  have r0 : off03Rim261 0 = 0 := rfl
  have r1 : off03Rim261 1 = 3 := rfl
  have r2 : off03Rim261 2 = 2 := rfl
  have r3 : off03Rim261 3 = 6 := rfl
  have r4 : off03Rim261 4 = 1 := rfl
  have hB : det3 (x 6 - x 2) (x 3 - x 2) (off03_n x) ≠ 0 := right_ne_zero_of_mul p0.ne
  have hB2 : det3 (x 6 - x 2) (x 2 - x 3) (off03_n x) * det3 (x 6 - x 2) (x 3 - x 2) (off03_n x) < 0 := by
    rw [t9_det_neg _ (x 2) (x 3)]
    have := mul_self_pos.mpr hB
    linarith only [this]
  have hB6 : det3 (x 6 - x 2) (x 6 - x 3) (off03_n x) * det3 (x 6 - x 2) (x 3 - x 2) (off03_n x) < 0 := by
    rw [show x 6 - x 3 = (x 6 - x 2) + (x 2 - x 3) by abel, t9_det_add]; exact hB2
  refine off03tb_slide (k := 5) (by norm_num) hC (-1 : ℝ) (by norm_num) off03Rim261 off03Tn261 off03Tp261
    off03Sp261 off03_cert261 rfl (by decide) ?_ ?_ ?_ ?_
  · intro i hi
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hC.d6, hN7⟩
    · exact ⟨hN5, hN7⟩
    · exact ⟨hN5, hN1⟩
    · exact ⟨hN0, hN1⟩
  · intro i j hij hp
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;> rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd (by decide) hp
      | (simp only [r0, r1, r2, r3, r4]
         first | exact Or.inr f01 | exact Or.inr f10 | exact Or.inr f31 | exact Or.inr f13
               | exact Or.inl (by rw [inner_sub_left]; intro h; linarith only [h20, h, l0, z30, l3, h10]))
  · filter_upwards [self_mem_nhdsWithin,
      r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 0)) (show ⟪x 2, off03_n x⟫ < ⟪x 3, off03_n x⟫ by linarith),
      r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 0)) l3,
      t9_ev_detprod (w := (-1 : ℝ) • (x 3 - x 0)) p0, t9_ev_detprod (w := (-1 : ℝ) • (x 3 - x 0)) p1,
      t9_ev_detprod (w := (-1 : ℝ) • (x 3 - x 0)) hB2, t9_ev_detprod (w := (-1 : ℝ) • (x 3 - x 0)) hB6]
      with t ht c23 c36 q0 q1 q2 q6
    have s13 := t9_slide_inner (x := x) 1 3 t (-1)
    have s03 := t9_slide_inner (x := x) 0 3 t (-1)
    rw [n13, e13] at s13
    rw [n03, e03] at s03
    have h1 : 0 < t * (⟪x 3 - x 0, x 3 - x 0⟫ - ⟪x 1 - x 0, x 3 - x 0⟫) := mul_pos ht (sub_pos.mpr hd2)
    have h0 : 0 < t * ⟪x 3 - x 0, x 3 - x 0⟫ := mul_pos ht hee
    refine Or.inr ⟨2, 1, ?_, Or.inr ⟨?_, ?_⟩⟩
    · intro j hj
      rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl
      · simpa only [show (2 : ZMod 5) + 1 = 3 by decide, r0, r1, r2, r3] using q0
      · exact absurd rfl hj
      · simpa only [show (2 : ZMod 5) + 1 = 3 by decide, r1, r2, r3] using q2
      · simpa only [show (2 : ZMod 5) + 1 = 3 by decide, r1, r2, r3] using q6
      · simpa only [show (2 : ZMod 5) + 1 = 3 by decide, r1, r2, r3, r4] using q1
    · intro s hs hsle
      rw [show ((2 : ZMod 5) - 1).val = 1 by decide] at hsle
      interval_cases s
      simp only [show (1 : ZMod 5) + ((1 : ℕ) : ZMod 5) = 2 by decide, r1, r2]; linarith
    · intro s hs hs5
      rw [show ((2 : ZMod 5) - 1).val = 1 by decide] at hs
      interval_cases s
      · simp only [show (1 : ZMod 5) + ((2 : ℕ) : ZMod 5) = 3 by decide, r1, r3]; linarith
      · simp only [show (1 : ZMod 5) + ((3 : ℕ) : ZMod 5) = 4 by decide, r1, r4]; linarith
      · simp only [show (1 : ZMod 5) + ((4 : ℕ) : ZMod 5) = 0 by decide, r1, r0]; linarith
  · refine ⟨2, by decide, ?_, ?_⟩
    · intro m hm hmS
      rcases zmod5_cases m with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl hm
        | exact absurd (by decide) hmS
        | (simp only [r3, r4, r2]; first | exact hf26 | exact hf21)
    · rw [r2]; exact off03_hoff hC 2 h20.ne

/-- **T10**: rim `0 3 6 2 1`, tie `z1 = z0` with `x 1` strictly between, `z2 < z0`, `σ = +1`; depth-separated
(a = 2, c = 1: edge `6 2`, vertex `3`). -/
private theorem off03tb_fcv_6213 {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F) (hT : Off03Tie1 (x := x))
    (hd2 : ⟪x 1 - x 0, x 3 - x 0⟫ < ⟪x 3 - x 0, x 3 - x 0⟫)
    (h20 : ⟪x 2, off03_n x⟫ < ⟪x 0, off03_n x⟫)
    (hf62 : F.f 3 (x 6) < F.f 3 (x 2)) (hf61 : F.f 3 (x 6) < F.f 3 (x 1))
    (hN0 : ⟪F.N 0, off03_n x⟫ < 0) (hN1 : 0 < ⟪F.N 1, off03_n x⟫) (hN5 : 0 < ⟪F.N 5, off03_n x⟫)
    (hN7 : ⟪F.N 7, off03_n x⟫ < 0)
    (p0 : det3 (x 2 - x 6) (x 0 - x 3) (off03_n x) * det3 (x 2 - x 6) (x 3 - x 6) (off03_n x) < 0)
    (p1 : det3 (x 2 - x 6) (x 1 - x 3) (off03_n x) * det3 (x 2 - x 6) (x 3 - x 6) (off03_n x) < 0) :
    FaceChordView F 3 := by
  obtain ⟨h10, hd0, hdE⟩ := hT
  obtain ⟨f01, f10, f31, f13⟩ := off03tb_tie_facts (x := x) hd0 hdE
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  obtain ⟨l0, l1, l2, l3⟩ := off03_lt6 hC
  have z30 := hC.z30
  obtain ⟨n13, n03, e13, e03⟩ := t9_tie_facts (x := x) z30 h10
  have r0 : off03Rim621 0 = 0 := rfl
  have r1 : off03Rim621 1 = 3 := rfl
  have r2 : off03Rim621 2 = 6 := rfl
  have r3 : off03Rim621 3 = 2 := rfl
  have r4 : off03Rim621 4 = 1 := rfl
  have hB : det3 (x 2 - x 6) (x 3 - x 6) (off03_n x) ≠ 0 := right_ne_zero_of_mul p0.ne
  have hB2 : det3 (x 2 - x 6) (x 6 - x 3) (off03_n x) * det3 (x 2 - x 6) (x 3 - x 6) (off03_n x) < 0 := by
    rw [t9_det_neg _ (x 6) (x 3)]
    have := mul_self_pos.mpr hB
    linarith only [this]
  have hB6 : det3 (x 2 - x 6) (x 2 - x 3) (off03_n x) * det3 (x 2 - x 6) (x 3 - x 6) (off03_n x) < 0 := by
    rw [show x 2 - x 3 = (x 2 - x 6) + (x 6 - x 3) by abel, t9_det_add]; exact hB2
  refine off03tb_slide (k := 5) (by norm_num) hC (1 : ℝ) one_ne_zero off03Rim621 off03Tn621 off03Tp621
    off03Sp621 off03_cert621 rfl (by decide) ?_ ?_ ?_ ?_
  · intro i hi
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hN7, hC.d8⟩
    · exact ⟨hN7, hN5⟩
    · exact ⟨hN0, hN5⟩
    · exact ⟨hN0, hN1⟩
  · intro i j hij hp
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;> rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd (by decide) hp
      | (simp only [r0, r1, r2, r3, r4]
         first | exact Or.inr f01 | exact Or.inr f10 | exact Or.inr f31 | exact Or.inr f13
               | exact Or.inl (by rw [inner_sub_left]; intro h; linarith only [l0, h, h20, l3, z30, h10]))
  · filter_upwards [self_mem_nhdsWithin,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) (show ⟪x 2, off03_n x⟫ < ⟪x 3, off03_n x⟫ by linarith),
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) l3,
      t9_ev_detprod (w := (1 : ℝ) • (x 3 - x 0)) p0, t9_ev_detprod (w := (1 : ℝ) • (x 3 - x 0)) p1,
      t9_ev_detprod (w := (1 : ℝ) • (x 3 - x 0)) hB2, t9_ev_detprod (w := (1 : ℝ) • (x 3 - x 0)) hB6]
      with t ht c23 c36 q0 q1 q2 q6
    have s13 := t9_slide_inner (x := x) 1 3 t 1
    have s03 := t9_slide_inner (x := x) 0 3 t 1
    rw [n13, e13] at s13
    rw [n03, e03] at s03
    have h1 : 0 < t * (⟪x 3 - x 0, x 3 - x 0⟫ - ⟪x 1 - x 0, x 3 - x 0⟫) := mul_pos ht (sub_pos.mpr hd2)
    have h0 : 0 < t * ⟪x 3 - x 0, x 3 - x 0⟫ := mul_pos ht hee
    refine Or.inr ⟨2, 1, ?_, Or.inl ⟨?_, ?_⟩⟩
    · intro j hj
      rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl
      · simpa only [show (2 : ZMod 5) + 1 = 3 by decide, r0, r1, r2, r3] using q0
      · exact absurd rfl hj
      · simpa only [show (2 : ZMod 5) + 1 = 3 by decide, r1, r2, r3] using q2
      · simpa only [show (2 : ZMod 5) + 1 = 3 by decide, r1, r2, r3] using q6
      · simpa only [show (2 : ZMod 5) + 1 = 3 by decide, r1, r2, r3, r4] using q1
    · intro s hs hsle
      rw [show ((2 : ZMod 5) - 1).val = 1 by decide] at hsle
      interval_cases s
      simp only [show (1 : ZMod 5) + ((1 : ℕ) : ZMod 5) = 2 by decide, r1, r2]; linarith
    · intro s hs hs5
      rw [show ((2 : ZMod 5) - 1).val = 1 by decide] at hs
      interval_cases s
      · simp only [show (1 : ZMod 5) + ((2 : ℕ) : ZMod 5) = 3 by decide, r1, r3]; linarith
      · simp only [show (1 : ZMod 5) + ((3 : ℕ) : ZMod 5) = 4 by decide, r1, r4]; linarith
      · simp only [show (1 : ZMod 5) + ((4 : ℕ) : ZMod 5) = 0 by decide, r1, r0]; linarith
  · refine ⟨2, by decide, ?_, ?_⟩
    · intro m hm hmS
      rcases zmod5_cases m with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl hm
        | exact absurd (by decide) hmS
        | (simp only [r3, r4, r2]; first | exact hf62 | exact hf61)
    · rw [r2]; exact off03_hoff hC 6 l0.ne'

/-- `off03_far` with `f3`-distinctness and the determinant letter required on the rim only. -/
theorem off03_far_r {k : ℕ} [NeZero k] (F : S0xFac 9 s0x_S24 x) (r : ZMod k → Fin 7) (a : ZMod k)
    (hr0 : r a = 0) (hr1 : r (a + 1) = 3) (hex : ∃ i, r i ∉ s0x_S24 3)
    (hf : ∀ i j : ZMod k, i ≠ j → r i ∉ s0x_S24 3 → r j ∉ s0x_S24 3 → F.f 3 (x (r i)) ≠ F.f 3 (x (r j)))
    (hoff : ∀ i, r i ∉ s0x_S24 3 → ⟪F.N 3, cross (x 3 - x 0) (x (r i) - x 0)⟫ ≠ 0) :
    ∃ w, r w ∉ s0x_S24 3 ∧
      (∀ m, m ≠ w → r m ∉ s0x_S24 3 → F.f 3 (x (r w)) < F.f 3 (x (r m))) ∧
      (⟪F.N 3, cross (x (r (a + 1)) - x (r a)) (x (r w) - x (r a))⟫ ≠ 0 ∨
        ⟪x (r w) - x (r a), x (r (a + 1)) - x (r a)⟫ < 0 ∨
        ⟪x (r w) - x (r (a + 1)), x (r a) - x (r (a + 1))⟫ < 0) := by
  classical
  obtain ⟨i0, hi0⟩ := hex
  have hne : ((Finset.univ : Finset (ZMod k)).filter (fun i => r i ∉ s0x_S24 3)).Nonempty :=
    ⟨i0, by simp [hi0]⟩
  obtain ⟨w, hwS, hmin⟩ := Finset.exists_min_image _ (fun i => F.f 3 (x (r i))) hne
  have hw : r w ∉ s0x_S24 3 := (Finset.mem_filter.mp hwS).2
  refine ⟨w, hw, ?_, Or.inl ?_⟩
  · intro m hm hmT
    have hle := hmin m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmT⟩)
    exact lt_of_le_of_ne hle (hf w m (fun h => hm h.symm) hw hmT)
  · rw [hr0, hr1]; exact hoff w hw

/-- `off03_slide` with all distinctness letters on the rim only (`x 2` need not be distinct from anything when it is
not on the rim). -/
theorem off03_slide_r {k : ℕ} [NeZero k] (hk : 3 ≤ k) {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F)
    (σ : ℝ) (hσ : σ ≠ 0)
    (r : ZMod k → Fin 7) (tn tp sp : ZMod k → Fin 9) (hcert : Minimality.T24.Mer.RimCert 3 r 0 tn tp sp)
    (hr0 : r 0 = 0) (hr1 : r (0 + 1) = 3) (hex : ∃ i, r i ∉ s0x_S24 3)
    (hdist : ∀ i j : ZMod k, i ≠ j → ({i, j} : Finset (ZMod k)) ≠ {0, 0 + 1} →
      ⟪x (r i), off03_n x⟫ ≠ ⟪x (r j), off03_n x⟫)
    (hfr : ∀ i j : ZMod k, i ≠ j → r i ∉ s0x_S24 3 → r j ∉ s0x_S24 3 → F.f 3 (x (r i)) ≠ F.f 3 (x (r j)))
    (hoffr : ∀ i, r i ∉ s0x_S24 3 → ⟪F.N 3, cross (x 3 - x 0) (x (r i) - x 0)⟫ ≠ 0)
    (hsg : ∀ i, i ≠ 0 → ⟪F.N (tn i), off03_n x⟫ < 0 ∧ 0 < ⟪F.N (tp i), off03_n x⟫)
    (hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), UniOrSep (fun i => x (r i)) (off03_n x + t • (σ • (x 3 - x 0)))) :
    FaceChordView F 3 := by
  have hz' : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      UniOrSep (fun i => x (r i)) (off03_n x + t • (σ • (x (r (0 + 1)) - x (r 0)))) := by
    rw [hr1, hr0]; exact hz
  refine r25z_faceChordView_slide_cr hk F 3 (off03_n x) σ r 0 tn tp sp hcert hC.perp3 hsg ?_ ?_ hdist hσ hz' ?_
  · rw [hr1, hr0]
    exact r25z_cross_ne hC.n_ne (ViewGen.sub_ne_zero_of_ne F (by decide))
      (by rw [real_inner_comm]; exact hC.D0)
  · intro q hq hqr
    rw [hr1, hr0]
    exact off03_mid hC q hq (fun h => hqr 0 (by rw [hr0]; exact h)) (fun h => hqr (0 + 1) (by rw [hr1]; exact h))
  · exact off03_far_r F r 0 hr0 hr1 hex hfr hoffr

/-- **Rim `0 3 6 1`, generic, rim-only letters**: only `z1 ≠ z0` and `f3(1) ≠ f3(6)`; `x 2` is off the rim and is
not constrained (no `z2 ≠ z0`, `z1 ≠ z2`, `f3(1) ≠ f3(2)`, `f3(2) ≠ f3(6)`). -/
private theorem off03_fcv_61r
    {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F)
    (h10 : ⟪x 1, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫) (hf16 : F.f 3 (x 1) ≠ F.f 3 (x 6))
    (hN0 : ⟪F.N 0, off03_n x⟫ < 0) (hN1 : 0 < ⟪F.N 1, off03_n x⟫) (hN5 : ⟪F.N 5, off03_n x⟫ < 0)
    (hN7 : ⟪F.N 7, off03_n x⟫ < 0) : FaceChordView F 3 := by
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  obtain ⟨l0, l1, l2, l3⟩ := off03_lt6 hC
  have z30 := hC.z30
  have r0 : r25zRim6 0 = 0 := rfl
  have r1 : r25zRim6 1 = 3 := rfl
  have r2 : r25zRim6 2 = 6 := rfl
  have r3 : r25zRim6 3 = 1 := rfl
  refine off03_slide_r (k := 4) (by norm_num) hC (1 : ℝ) one_ne_zero r25zRim6 r25zTn6 r25zTp6 r25zSp6
    r25z_cert6 rfl (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · intro i j hij hp
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd (by decide) hp
      | (simp only [r0, r1, r2, r3]; intro h; first | linarith only [l0, h, l3, z30, l1] | exact h10 (by linarith only [l0, h, l3, z30, l1]))
  · intro i j hij hi hj
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | (exfalso; revert hi hj; simp only [r0, r1, r2, r3]; decide)
      | (simp only [r2, r3]; first | exact hf16 | exact hf16.symm)
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd (by simp only [r0]; decide) hi
    · exact absurd (by simp only [r1]; decide) hi
    · rw [r2]; exact off03_hoff hC 6 l0.ne'
    · rw [r3]; exact off03_hoff hC 1 h10
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hN7, hC.d8⟩
    · exact ⟨hN5, hN1⟩
    · exact ⟨hN0, hN1⟩
  · filter_upwards [self_mem_nhdsWithin,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) l3,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) l1,
      off03_ev_cmp _ ((1 : ℝ) • (x 3 - x 0)) _ _ h10]
      with t ht c0 c1 c2
    have hd := off03_dep hC t (1 : ℝ)
    have htp : 0 < t * ⟪x 3 - x 0, x 3 - x 0⟫ := mul_pos ht hee
    rcases c2 with ⟨-, c2⟩ | ⟨-, c2⟩ <;>
    refine Or.inl (off03_su4 _ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3] <;>
      (intro h; linarith only [hd, htp, h, c0, c2, c1])

/-- The tie letters T9 / T10 (rims `0 3 2 6 1`, `0 3 6 2 1`; the rim is depth-separated, so the separation letters
are explicit `det3` conjuncts).  `z2 ≠ z0` and `f3(2) ≠ f3(6)` of `Off03LetTie'` are implied. -/
def Off03TieSep {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  Off03Tie1 (x := x) ∧ ⟪x 1 - x 0, x 3 - x 0⟫ < ⟪x 3 - x 0, x 3 - x 0⟫ ∧
    ⟪x 2, off03_n x⟫ < ⟪x 0, off03_n x⟫ ∧
    ((⟪F.N 0, off03_n x⟫ < 0 ∧ 0 < ⟪F.N 1, off03_n x⟫ ∧ ⟪F.N 5, off03_n x⟫ < 0 ∧ 0 < ⟪F.N 7, off03_n x⟫ ∧
        F.f 3 (x 2) < F.f 3 (x 6) ∧ F.f 3 (x 2) < F.f 3 (x 1) ∧
        det3 (x 6 - x 2) (x 0 - x 3) (off03_n x) * det3 (x 6 - x 2) (x 3 - x 2) (off03_n x) < 0 ∧
        det3 (x 6 - x 2) (x 1 - x 3) (off03_n x) * det3 (x 6 - x 2) (x 3 - x 2) (off03_n x) < 0) ∨
     (⟪F.N 0, off03_n x⟫ < 0 ∧ 0 < ⟪F.N 1, off03_n x⟫ ∧ 0 < ⟪F.N 5, off03_n x⟫ ∧ ⟪F.N 7, off03_n x⟫ < 0 ∧
        F.f 3 (x 6) < F.f 3 (x 2) ∧ F.f 3 (x 6) < F.f 3 (x 1) ∧
        det3 (x 2 - x 6) (x 0 - x 3) (off03_n x) * det3 (x 2 - x 6) (x 3 - x 6) (off03_n x) < 0 ∧
        det3 (x 2 - x 6) (x 1 - x 3) (off03_n x) * det3 (x 2 - x 6) (x 3 - x 6) (off03_n x) < 0))

/-- `Off03LetTie'` plus T9 / T10. -/
def Off03LetTie'' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop := Off03LetTie' F ∨ Off03TieSep F

theorem off03_faceChordView_tie'' (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hv3 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) (hL : Off03LetTie'' F) : FaceChordView F 3 := by
  rcases hL with hL | ⟨hT, hd2, h20, ⟨a0, a1, a5, a7, hf26, hf21, p0, p1⟩ | ⟨a0, a1, a5, a7, hf62, hf61, p0, p1⟩⟩
  · exact off03_faceChordView_tie' F h4 h5 hra hv3 hL
  · exact off03tb_fcv_2613 (off03_core F h4 h5 hra hv3) hT hd2 h20 hf26 hf21 a0 a1 a5 a7 p0 p1
  · exact off03tb_fcv_6213 (off03_core F h4 h5 hra hv3) hT hd2 h20 hf62 hf61 a0 a1 a5 a7 p0 p1

/-- The generic rim `0 3 6 1` with rim-only letters. -/
def Off03Let61 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 1, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫ ∧ F.f 3 (x 1) ≠ F.f 3 (x 6) ∧
    ⟪F.N 0, off03_n x⟫ < 0 ∧ 0 < ⟪F.N 1, off03_n x⟫ ∧ ⟪F.N 5, off03_n x⟫ < 0 ∧ ⟪F.N 7, off03_n x⟫ < 0

/-- `Off03Let'` plus the rim `0 3 6 1` without the `x 2` letters (`g14_3206`, `g25_1880`). -/
def Off03Let'' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop := Off03Let' F ∨ Off03Let61 F

theorem off03_faceChordView'' (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hv3 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) (hL : Off03Let'' F) : FaceChordView F 3 := by
  rcases hL with hL | ⟨h10, hf16, a0, a1, a5, a7⟩
  · exact off03_faceChordView' F h4 h5 hra hv3 hL
  · exact off03_fcv_61r (off03_core F h4 h5 hra hv3) h10 hf16 a0 a1 a5 a7

end Minimality.T24.OSpec
