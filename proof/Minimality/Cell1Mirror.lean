import Minimality.Cell1E5T
import Minimality.Cell1E5T6
import Minimality.Cell1E5T6b
import Minimality.Cell1E9EP
import Minimality.TailMirror
import Minimality.Type24TwoCone
import Minimality.HeadMirrorMid
import Minimality.Type24Wlog

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
  Minimality.Cell1E5T Minimality.Cell1E5T6 Minimality.Cell1E5T6b Minimality.Cell1E9EP

namespace Minimality.Cell1Mirror

variable {x : Fin 7 → ℝ³}

/-! ## Part A: the four landed rules with `HoleLeaf` in place of `Hole24` (verbatim copies; the proofs use only
`h.1`, the `HoleLeaf` part). -/

set_option maxHeartbeats 1000000 in
/-- **E9'_EP failure rows.**  If none of the six rows holds, the rim `0-2-6-4` is strict at a view
`w(ε) = (1, o3 - z, z) + ε e1`, `z = (F1a + ε (G11 + h01)) / Dd`, with edge `0-2` level: contradiction
with `hole24_no_level4`. -/
theorem e9pep_failL (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hd3 : x 3 = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0))
    (hh01 : 0 ≤ h01 x) (h9pa : 0 ≤ F1a x) (hD : 0 < Dd x) :
    crow x 6 4 0 ≤ 0 ∨ crow x 0 2 4 ≤ 0 ∨ crow x 0 2 5 ≤ 0 ∨ crow x 4 0 5 ≤ 0 ∨
      crow x 6 4 5 ≤ 0 ∨ crow x 6 4 3 ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hcon
  have T := T24.M4.type24OfFac F
  have hC : T24.CbarIn x := h.1
  obtain ⟨a0, b0, c0, a1, b1, c1, a2, b2, c2, a6, b6, c6⟩ := obl_vals F
  have ho3 : 0 < omega3 x := hC.1
  have ho4 : 0 < omega4 x := hC.2.1
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hp3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hw : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by unfold omega3; field_simp
  have hw4 : omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1 := by
    unfold omega4; exact div_mul_cancel₀ _ hb.ne'
  have hw5 : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by
    have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
    unfold omega5; exact div_mul_cancel₀ _ hf.ne'
  have hac : 0 < oblX0 x 4 + oblX6 x 4 - 1 := by rw [← hw4]; exact mul_pos ho4 hb
  have h236 : oblX2 x 4 + oblX6 x 4 - 1 < oblX0 x 4 * omega3 x := by
    have ev := T24.M4.fac_eval F 7 4
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide), T24.Belt.f7_rel F] at ev
    have := F.neg 7 4 (by decide)
    have := F.neg 7 1 (by decide)
    have e : F.f 7 (x 4) = F.f 7 (x 1) * (1 + oblX0 x 4 * omega3 x - oblX2 x 4 - oblX6 x 4) := by
      rw [ev]; ring
    nlinarith
  have h236' : oblX2 x 5 + oblX6 x 5 - 1 < oblX0 x 5 * omega3 x := by
    have ev := T24.M4.fac_eval F 7 5
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide), T24.Belt.f7_rel F] at ev
    have := F.neg 7 5 (by decide)
    have := F.neg 7 1 (by decide)
    have e : F.f 7 (x 5) = F.f 7 (x 1) * (1 + oblX0 x 5 * omega3 x - oblX2 x 5 - oblX6 x 5) := by
      rw [ev]; ring
    nlinarith
  have hp : oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by
    rw [obl0_comb hd3, a0]; ring
  have hq : oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 := by
    rw [Type24.oblX2_comb hd3, b0]; ring
  have hr : oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
    rw [Type24.oblX6_comb hd3, c0]; ring
  have hG11 : 0 < G11 x := by
    have := pd_Q F 0 1 0 (by simp)
    simp only [Cell1Leaves.Q] at this
    linarith
  set Z := F1a x / Dd x with hZdef
  set κ := (G11 x + h01 x) / Dd x with hκdef
  have hZ0 : 0 ≤ Z := div_nonneg h9pa hD.le
  have hκ : 0 < κ := div_pos (by linarith) hD
  have c0pos := strict_c0 (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
    (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) (omega3 x) Z s t ho3 hs ht hp hq hr hac h236 h236' hb hZ0
    (row_pos hD _ _ _ r1) (row_pos hD _ _ _ r2) (row_pos hD _ _ _ r3) (row_pos hD _ _ _ r4)
    (row_pos hD _ _ _ r5) (row_pos hD _ _ _ r6)
  have Egen : ∀ A B m : Fin 7, (A, B, m) ∈ Ltr →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < cW (oblX0 x) (oblX2 x) (oblX6 x) (omega3 x) Z κ ε A B m := by
    intro A B m hm
    unfold cW
    simp only [crimF_obl F, cr_aff]
    by_cases hs1 : (A, B, m) = (0, 2, 1)
    · simp only [Prod.mk.injEq] at hs1
      obtain ⟨rfl, rfl, rfl⟩ := hs1
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : 0 < ε := hε
      rw [v021, v021d]; nlinarith [mul_pos hε' hκ]
    by_cases hs2 : (A, B, m) = (2, 6, 3)
    · simp only [Prod.mk.injEq] at hs2
      obtain ⟨rfl, rfl, rfl⟩ := hs2
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : 0 < ε := hε
      rw [v263, v263d]
      nlinarith [mul_pos hε' hp3]
    exact ev_pos_aff _ _ (c0pos A B m hm hs1 hs2)
  have hall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i : ZMod 4, ∀ m : Fin 7, m ≠ lab4 i → m ≠ lab4 (i + 1) →
      0 < cW (oblX0 x) (oblX2 x) (oblX6 x) (omega3 x) Z κ ε (lab4 i) (lab4 (i + 1)) m := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun m => ?_
    by_cases h1 : m = lab4 i
    · exact Filter.Eventually.of_forall fun ε hh => absurd h1 hh
    by_cases h2 : m = lab4 (i + 1)
    · exact Filter.Eventually.of_forall fun ε _ hh => absurd h2 hh
    exact (Egen _ _ _ (lab4_mem i m h1 h2)).mono fun ε hε _ _ => hε
  obtain ⟨ε, hstrict, hε⟩ := (hall.and self_mem_nhdsWithin).exists
  have hDne : det24 x ≠ 0 := T.det_ne
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, 0 < σ * det24 x := by
    rcases lt_or_gt_of_ne hDne with hn | hp'
    · exact ⟨-1, by linarith⟩
    · exact ⟨1, by linarith⟩
  have hR : Split.StrictRimN x (capView x (σ * (1 + ε * 0)) (σ * ((omega3 x - Z) + ε * (1 - κ)))
      (σ * (Z + ε * κ))) lab4 := by
    intro m i hm1 hm2
    rw [det_edge F]
    have e : det24 x * crimF (oblX0 x) (oblX2 x) (oblX6 x) (σ * (1 + ε * 0))
        (σ * ((omega3 x - Z) + ε * (1 - κ))) (σ * (Z + ε * κ)) (lab4 i) (lab4 (i + 1)) m =
        (σ * det24 x) * cW (oblX0 x) (oblX2 x) (oblX6 x) (omega3 x) Z κ ε (lab4 i) (lab4 (i + 1)) m := by
      unfold cW; simp only [crimF, cd3]; ring
    rw [e]; exact mul_pos hσ (hstrict i m hm1 hm2)
  have hZ' : Z * Dd x = F1a x := div_mul_cancel₀ _ hD.ne'
  have hκ' : κ * Dd x = G11 x + h01 x := div_mul_cancel₀ _ hD.ne'
  unfold F1a Dd at hZ' hκ'
  have hlev : ⟪x (lab4 (0 + 1)) - x (lab4 0), capView x (σ * (1 + ε * 0))
      (σ * ((omega3 x - Z) + ε * (1 - κ))) (σ * (Z + ε * κ))⟫ = 0 := by
    have l1 : lab4 (0 + 1) = 2 := by decide
    have l0 : lab4 0 = 0 := by decide
    rw [l1, l0, depth_of_coords (u0 := -1) (u1 := 1) (u2 := 0) (by module)]
    linear_combination (-σ) * hZ' + (-σ * ε) * hκ'
  exact T24.Atlas.holeLeaf_no_level4 h lab4 lab4_inj lab4_img _ hR 0 hlev


set_option maxHeartbeats 1000000 in
theorem e5t_failL (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hr : oblX6 x 3 < 1) (hf : oblX6 x 5 < 1)
    (hR53 : (oblX0 x 3 + oblX2 x 3) * (1 - oblX6 x 4) > (oblX0 x 4 + oblX2 x 4) * (1 - oblX6 x 3))
    (h0212 : h12 x ≤ h02 x) (h9pa : 0 ≤ omega3 x * (G11 x + h01 x) - (G00 x + h01 x)) :
    G11 x + h01 x + h12 x - h02 x ≤ 0 ∨
      oblX2 x 5 * (G11 x + h01 x) - oblX0 x 5 * (G00 x + h01 x) - (1 - oblX6 x 5) * (h02 x - h12 x) ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨row1, row2⟩ := hcon
  have T := T24.M4.type24OfFac F
  have hC : T24.CbarIn x := h.1
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hf0 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hX5 : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have hX3 : 0 < oblX0 x 3 := hp
  have hZ3 : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hw : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  have hG22 : 0 < G22 x := by
    have := pd_Q F 0 0 1 (by simp)
    simp only [Cell1Leaves.Q] at this
    linarith
  obtain ⟨o60, o66⟩ := obl6 F
  have hu2 : x 2 - x 1 = (0:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by module
  have hu6 : x 6 - x 1 = (0:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (1:ℝ) • (x 6 - x 1) := by module
  have hu3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [T.rep 3]; module
  have hu5 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; module
  have z6 : ∀ ε, ⟪x 6 - x 1, capView x (-1) 1 ε⟫ = ε * G22 x + (h02 x - h12 x) := fun ε => by
    rw [depthU hu6]; ring
  have sub6 : ∀ (v : Fin 7) (ε : ℝ), ⟪x v - x 6, capView x (-1) 1 ε⟫ =
      ⟪x v - x 1, capView x (-1) 1 ε⟫ - ⟪x 6 - x 1, capView x (-1) 1 ε⟫ := fun v ε => by
    rw [← inner_sub_left]; congr 1; abel
  have d2 : ∀ ε, ⟪x 2 - x 6, capView x (-1) 1 ε⟫ =
      (G11 x + h01 x + h12 x - h02 x) + ε * (-G22 x - h12 x) := fun ε => by
    rw [sub6, depthU hu2, z6]; ring
  have d5 : ∀ ε, ⟪x 5 - x 6, capView x (-1) 1 ε⟫ = 
      (oblX2 x 5 * (G11 x + h01 x) - oblX0 x 5 * (G00 x + h01 x) - (1 - oblX6 x 5) * (h02 x - h12 x)) +
        ε * (oblX6 x 5 * G22 x - oblX0 x 5 * h02 x - oblX2 x 5 * h12 x - G22 x) := fun ε => by
    rw [sub6, depthU hu5, z6]; ring
  have d3 : ⟪x 3 - x 6, capView x (-1) 1 0⟫ =
      (1 - oblX6 x 3) * (G11 x + h01 x + h12 x - h02 x) +
        oblX0 x 3 * (omega3 x * (G11 x + h01 x) - (G00 x + h01 x)) := by
    rw [sub6, depthU hu3, z6]
    linear_combination (-(G11 x + h01 x)) * hw
  have d3' : ∀ ε, ⟪x 3 - x 6, capView x (-1) 1 ε⟫ = ⟪x 3 - x 6, capView x (-1) 1 0⟫ +
      ε * ⟪x 3 - x 6, x 6 - x 1⟫ := inner_cv _
  -- facet values
  have fN := fN_cap F
  have hN0 : ∀ ε, 0 < ε → ⟪F.N 0, capView x (-1) 1 ε⟫ < 0 := fun ε hε => by
    rw [fN, F.zero 0 2 (by decide), F.zero 0 0 (by decide), F.zero 0 1 (by decide)]
    nlinarith [F.neg 0 6 (by decide)]
  have hN1 : ∀ ε, ⟪F.N 1, capView x (-1) 1 ε⟫ < 0 := fun ε => by
    rw [fN, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
    linarith [F.neg 1 2 (by decide)]
  have hN2 : ∀ ε, 0 < ε → ⟪F.N 2, capView x (-1) 1 ε⟫ < 0 := fun ε hε => by
    rw [fN, F.zero 2 2 (by decide), F.zero 2 0 (by decide), f2rel F]
    have := F.neg 2 1 (by decide)
    have := hC.2.2.1
    nlinarith [mul_pos this hε]
  have hN5 : ∀ ε, 0 < ⟪F.N 5, capView x (-1) 1 ε⟫ := fun ε => by
    rw [fN, F.zero 5 2 (by decide), F.zero 5 1 (by decide), F.zero 5 6 (by decide)]
    linarith [F.neg 5 0 (by decide)]
  have e3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ⟪F.N 3, capView x (-1) 1 ε⟫ < 0 :=
    ev_neg_inner _ (by rw [fN, F.zero 3 0 (by decide)]; linarith [F.neg 3 2 (by decide)])
  have e4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ⟪F.N 4, capView x (-1) 1 ε⟫ < 0 :=
    ev_neg_inner _ (by rw [fN, F.zero 4 0 (by decide)]; linarith [F.neg 4 2 (by decide)])
  have e6 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪F.N 6, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [fN, F.zero 6 2 (by decide)]; linarith [F.neg 6 0 (by decide)])
  have e7 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪F.N 7, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [fN, F.zero 7 2 (by decide)]; linarith [F.neg 7 0 (by decide)])
  have e8 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ⟪F.N 8, capView x (-1) 1 ε⟫ < 0 :=
    ev_neg_inner _ (by rw [fN]; linarith [f8_gap F hR53])
  have g2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪x 2 - x 6, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [d2]; linarith)
  have g5 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪x 5 - x 6, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [d5]; linarith)
  have g3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪x 3 - x 6, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [d3]; nlinarith [mul_pos (sub_pos.2 hr) row1, mul_nonneg hp.le h9pa])
  have h5 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < (1 - oblX6 x 5) + ε * (-oblX0 x 5) :=
    ev_pos_aff _ _ (by linarith)
  have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < (1 - oblX6 x 3) + ε * (-oblX0 x 3) :=
    ev_pos_aff _ _ (by linarith)
  have hall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ⟪F.N 3, capView x (-1) 1 ε⟫ < 0 ∧
      ⟪F.N 4, capView x (-1) 1 ε⟫ < 0 ∧ 0 < ⟪F.N 6, capView x (-1) 1 ε⟫ ∧
      0 < ⟪F.N 7, capView x (-1) 1 ε⟫ ∧ ⟪F.N 8, capView x (-1) 1 ε⟫ < 0 ∧
      0 < ⟪x 2 - x 6, capView x (-1) 1 ε⟫ ∧ 0 < ⟪x 5 - x 6, capView x (-1) 1 ε⟫ ∧
      0 < ⟪x 3 - x 6, capView x (-1) 1 ε⟫ ∧ 0 < (1 - oblX6 x 5) + ε * (-oblX0 x 5) ∧
      0 < (1 - oblX6 x 3) + ε * (-oblX0 x 3) := by
    filter_upwards [self_mem_nhdsWithin, e3, e4, e6, e7, e8, g2, g5, g3, h5, h3] with ε a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  obtain ⟨ε, hε, n3, n4, n6, n7, n8, y2, y5, y3, k5, k3⟩ := hall.exists
  obtain ⟨c0, c1, c2, c3, c4, c01⟩ := c5_vals
  have hcell : CellAt F ({5, 6, 7} : Finset (Fin 9)) ({0, 1, 2, 3, 4, 8} : Finset (Fin 9))
      (capView x (-1) 1 ε) := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact hN5 ε
      · exact n6
      · exact n7
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hN0 ε hε
      · exact hN1 ε
      · exact hN2 ε hε
      · exact n3
      · exact n4
      · exact n8
  have hcyc : S0xCycUD s0x_S24 E5AV.c5 ({5, 6, 7} : Finset (Fin 9)) ({0, 1, 2, 3, 4, 8} : Finset (Fin 9)) := by
    decide
  have hcov : ∀ t : Fin 9, t ∈ ({5, 6, 7} : Finset (Fin 9)) ∨ t ∈ ({0, 1, 2, 3, 4, 8} : Finset (Fin 9)) := by
    decide
  have key1 : ∀ j : ZMod 5, j ≠ 0 → j ≠ 0 + 1 → j ≠ 4 → j = 2 ∨ j = 3 := by decide
  have key2 : ∀ j : ZMod 5, (j - 0 - 1).val < ((4 : ZMod 5) - 0 - 1).val → j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have key3 : ∀ j : ZMod 5, ((4 : ZMod 5) - 0 - 1).val < (j - 0 - 1).val → j = 0 := by decide
  have hHh : ∀ v : Fin 7, |Split.det3 (x v - x 1) (x 2 - x 1) (capView x (-1) 1 ε)| =
      |det24 x| * |oblX0 x v * ε + oblX6 x v * 1| := fun v => by
    rw [Split.det3_eq_minimality, T24.SF.det3_height F 1 ε v, abs_mul]; rfl
  refine T24.SF.holeLeaf_not_oc_cell F h (k := 5) (by norm_num) E5AV.c5 E5AV.c5_inj hcov hcyc hcell
    (a := 0) (cc := 4) (by decide) (by decide) ?_ ⟨-1, Or.inr rfl, ?_, ?_⟩
  · intro j hj0 hj1 hj4
    have hd : 0 < |det24 x| := abs_pos.2 T.det_ne
    rw [c0, c01, c4]
    rcases key1 j hj0 hj1 hj4 with rfl | rfl
    · rw [c2, hHh 5, hHh 6, o60, o66]
      refine mul_lt_mul_of_pos_left ?_ hd
      rw [abs_of_pos (by nlinarith [mul_pos hX5 hε]), abs_of_pos (by norm_num)]
      linarith
    · rw [c3, hHh 3, hHh 6, o60, o66]
      refine mul_lt_mul_of_pos_left ?_ hd
      rw [abs_of_pos (by nlinarith [mul_pos hX3 hε]), abs_of_pos (by norm_num)]
      linarith
  · intro j hj
    have hd : ∀ v : Fin 7, ⟪x v, capView x (-1) 1 ε⟫ - ⟪x 6, capView x (-1) 1 ε⟫ =
        ⟪x v - x 6, capView x (-1) 1 ε⟫ := fun v => (inner_sub_left _ _ _).symm
    rw [c4]
    rcases key2 j hj with rfl | rfl | rfl
    · rw [c1, hd]; linarith
    · rw [c2, hd]; linarith
    · rw [c3, hd]; linarith
  · intro j hj
    have hd : ∀ v : Fin 7, ⟪x v, capView x (-1) 1 ε⟫ - ⟪x 6, capView x (-1) 1 ε⟫ =
        ⟪x v - x 6, capView x (-1) 1 ε⟫ := fun v => (inner_sub_left _ _ _).symm
    rw [c4]
    rw [key3 j hj, c0, hd, sub6, z6]
    have : ⟪x 1 - x 1, capView x (-1) 1 ε⟫ = 0 := by simp
    nlinarith


set_option maxHeartbeats 1000000 in
theorem e5t6_failL (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hr : oblX6 x 3 < 1) (hf : oblX6 x 5 < 1)
    (hc : oblX6 x 4 < 1)
    (hnR : (oblX0 x 3 + oblX2 x 3) * (1 - oblX6 x 4) < (oblX0 x 4 + oblX2 x 4) * (1 - oblX6 x 3))
    (h0212 : h12 x ≤ h02 x) (h9pa : 0 ≤ omega3 x * (G11 x + h01 x) - (G00 x + h01 x)) :
    G11 x + h01 x + h12 x - h02 x ≤ 0 ∨
      oblX2 x 5 * (G11 x + h01 x) - oblX0 x 5 * (G00 x + h01 x) - (1 - oblX6 x 5) * (h02 x - h12 x) ≤ 0 ∨
      oblX2 x 4 * (G11 x + h01 x) - oblX0 x 4 * (G00 x + h01 x) - (1 - oblX6 x 4) * (h02 x - h12 x) ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨row1, row2, row4⟩ := hcon
  have T := T24.M4.type24OfFac F
  have hC : T24.CbarIn x := h.1
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hf0 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hX5 : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have hZ4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hX4 : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hX3 : 0 < oblX0 x 3 := hp
  have hZ3 : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hw : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  have hG22 : 0 < G22 x := by
    have := pd_Q F 0 0 1 (by simp)
    simp only [Cell1Leaves.Q] at this
    linarith
  obtain ⟨o60, o66⟩ := obl6 F
  have hu2 : x 2 - x 1 = (0:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by module
  have hu6 : x 6 - x 1 = (0:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (1:ℝ) • (x 6 - x 1) := by module
  have hu3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [T.rep 3]; module
  have hu4 : x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [T.rep 4]; module
  have hu5 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; module
  have z6 : ∀ ε, ⟪x 6 - x 1, capView x (-1) 1 ε⟫ = ε * G22 x + (h02 x - h12 x) := fun ε => by
    rw [depthU hu6]; ring
  have sub6 : ∀ (v : Fin 7) (ε : ℝ), ⟪x v - x 6, capView x (-1) 1 ε⟫ =
      ⟪x v - x 1, capView x (-1) 1 ε⟫ - ⟪x 6 - x 1, capView x (-1) 1 ε⟫ := fun v ε => by
    rw [← inner_sub_left]; congr 1; abel
  have d2 : ∀ ε, ⟪x 2 - x 6, capView x (-1) 1 ε⟫ =
      (G11 x + h01 x + h12 x - h02 x) + ε * (-G22 x - h12 x) := fun ε => by
    rw [sub6, depthU hu2, z6]; ring
  have d5 : ∀ ε, ⟪x 5 - x 6, capView x (-1) 1 ε⟫ = 
      (oblX2 x 5 * (G11 x + h01 x) - oblX0 x 5 * (G00 x + h01 x) - (1 - oblX6 x 5) * (h02 x - h12 x)) +
        ε * (oblX6 x 5 * G22 x - oblX0 x 5 * h02 x - oblX2 x 5 * h12 x - G22 x) := fun ε => by
    rw [sub6, depthU hu5, z6]; ring
  have d4 : ∀ ε, ⟪x 4 - x 6, capView x (-1) 1 ε⟫ =
      (oblX2 x 4 * (G11 x + h01 x) - oblX0 x 4 * (G00 x + h01 x) - (1 - oblX6 x 4) * (h02 x - h12 x)) +
        ε * (oblX6 x 4 * G22 x - oblX0 x 4 * h02 x - oblX2 x 4 * h12 x - G22 x) := fun ε => by
    rw [sub6, depthU hu4, z6]; ring
  have d3 : ⟪x 3 - x 6, capView x (-1) 1 0⟫ =
      (1 - oblX6 x 3) * (G11 x + h01 x + h12 x - h02 x) +
        oblX0 x 3 * (omega3 x * (G11 x + h01 x) - (G00 x + h01 x)) := by
    rw [sub6, depthU hu3, z6]
    linear_combination (-(G11 x + h01 x)) * hw
  have d3' : ∀ ε, ⟪x 3 - x 6, capView x (-1) 1 ε⟫ = ⟪x 3 - x 6, capView x (-1) 1 0⟫ +
      ε * ⟪x 3 - x 6, x 6 - x 1⟫ := inner_cv _
  -- facet values
  have fN := fN_cap F
  have hN0 : ∀ ε, 0 < ε → ⟪F.N 0, capView x (-1) 1 ε⟫ < 0 := fun ε hε => by
    rw [fN, F.zero 0 2 (by decide), F.zero 0 0 (by decide), F.zero 0 1 (by decide)]
    nlinarith [F.neg 0 6 (by decide)]
  have hN1 : ∀ ε, ⟪F.N 1, capView x (-1) 1 ε⟫ < 0 := fun ε => by
    rw [fN, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
    linarith [F.neg 1 2 (by decide)]
  have hN2 : ∀ ε, 0 < ε → ⟪F.N 2, capView x (-1) 1 ε⟫ < 0 := fun ε hε => by
    rw [fN, F.zero 2 2 (by decide), F.zero 2 0 (by decide), f2rel F]
    have := F.neg 2 1 (by decide)
    have := hC.2.2.1
    nlinarith [mul_pos this hε]
  have hN5 : ∀ ε, 0 < ⟪F.N 5, capView x (-1) 1 ε⟫ := fun ε => by
    rw [fN, F.zero 5 2 (by decide), F.zero 5 1 (by decide), F.zero 5 6 (by decide)]
    linarith [F.neg 5 0 (by decide)]
  have e3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ⟪F.N 3, capView x (-1) 1 ε⟫ < 0 :=
    ev_neg_inner _ (by rw [fN, F.zero 3 0 (by decide)]; linarith [F.neg 3 2 (by decide)])
  have e4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ⟪F.N 4, capView x (-1) 1 ε⟫ < 0 :=
    ev_neg_inner _ (by rw [fN, F.zero 4 0 (by decide)]; linarith [F.neg 4 2 (by decide)])
  have e6 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪F.N 6, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [fN, F.zero 6 2 (by decide)]; linarith [F.neg 6 0 (by decide)])
  have e7 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪F.N 7, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [fN, F.zero 7 2 (by decide)]; linarith [F.neg 7 0 (by decide)])
  have e8 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪F.N 8, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [fN]; linarith [f8_gap' F hnR])
  have g4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪x 4 - x 6, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [d4]; linarith)
  have h4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < (1 - oblX6 x 4) + ε * (-oblX0 x 4) :=
    ev_pos_aff _ _ (by linarith)
  have g2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪x 2 - x 6, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [d2]; linarith)
  have g5 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪x 5 - x 6, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [d5]; linarith)
  have g3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪x 3 - x 6, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [d3]; nlinarith [mul_pos (sub_pos.2 hr) row1, mul_nonneg hp.le h9pa])
  have h5 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < (1 - oblX6 x 5) + ε * (-oblX0 x 5) :=
    ev_pos_aff _ _ (by linarith)
  have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < (1 - oblX6 x 3) + ε * (-oblX0 x 3) :=
    ev_pos_aff _ _ (by linarith)
  have hall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ⟪F.N 3, capView x (-1) 1 ε⟫ < 0 ∧
      ⟪F.N 4, capView x (-1) 1 ε⟫ < 0 ∧ 0 < ⟪F.N 6, capView x (-1) 1 ε⟫ ∧
      0 < ⟪F.N 7, capView x (-1) 1 ε⟫ ∧ 0 < ⟪F.N 8, capView x (-1) 1 ε⟫ ∧
      0 < ⟪x 4 - x 6, capView x (-1) 1 ε⟫ ∧ 0 < (1 - oblX6 x 4) + ε * (-oblX0 x 4) ∧
      0 < ⟪x 2 - x 6, capView x (-1) 1 ε⟫ ∧ 0 < ⟪x 5 - x 6, capView x (-1) 1 ε⟫ ∧
      0 < ⟪x 3 - x 6, capView x (-1) 1 ε⟫ ∧ 0 < (1 - oblX6 x 5) + ε * (-oblX0 x 5) ∧
      0 < (1 - oblX6 x 3) + ε * (-oblX0 x 3) := by
    filter_upwards [self_mem_nhdsWithin, e3, e4, e6, e7, e8, g4, h4, g2, g5, g3, h5, h3] with ε a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩
  obtain ⟨ε, hε, n3, n4, n6, n7, n8, y4, k4, y2, y5, y3, k5, k3⟩ := hall.exists
  
  obtain ⟨c0, c1, c2, c3, c4, c5', c01⟩ := c6_vals
  have hcell : CellAt F ({5, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 3, 4} : Finset (Fin 9))
      (capView x (-1) 1 ε) := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact hN5 ε
      · exact n6
      · exact n7
      · exact n8
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact hN0 ε hε
      · exact hN1 ε
      · exact hN2 ε hε
      · exact n3
      · exact n4
  have hcyc : S0xCycUD s0x_S24 c6 ({5, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 3, 4} : Finset (Fin 9)) := by
    decide
  have hcov : ∀ t : Fin 9, t ∈ ({5, 6, 7, 8} : Finset (Fin 9)) ∨ t ∈ ({0, 1, 2, 3, 4} : Finset (Fin 9)) := by
    decide
  have key1 : ∀ j : ZMod 6, j ≠ 0 → j ≠ 0 + 1 → j ≠ 5 → j = 2 ∨ j = 3 ∨ j = 4 := by decide
  have key2 : ∀ j : ZMod 6, (j - 0 - 1).val < ((5 : ZMod 6) - 0 - 1).val → j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
  have key3 : ∀ j : ZMod 6, ((5 : ZMod 6) - 0 - 1).val < (j - 0 - 1).val → j = 0 := by decide
  have hHh : ∀ v : Fin 7, |Split.det3 (x v - x 1) (x 2 - x 1) (capView x (-1) 1 ε)| =
      |det24 x| * |oblX0 x v * ε + oblX6 x v * 1| := fun v => by
    rw [Split.det3_eq_minimality, T24.SF.det3_height F 1 ε v, abs_mul]; rfl
  refine T24.SF.holeLeaf_not_oc_cell F h (k := 6) (by norm_num) c6 c6_inj hcov hcyc hcell
    (a := 0) (cc := 5) (by decide) (by decide) ?_ ⟨-1, Or.inr rfl, ?_, ?_⟩
  · intro j hj0 hj1 hj4
    have hd : 0 < |det24 x| := abs_pos.2 T.det_ne
    rw [c0, c01, c5']
    rcases key1 j hj0 hj1 hj4 with rfl | rfl | rfl
    · rw [c2, hHh 5, hHh 6, o60, o66]
      refine mul_lt_mul_of_pos_left ?_ hd
      rw [abs_of_pos (by nlinarith [mul_pos hX5 hε]), abs_of_pos (by norm_num)]
      linarith
    · rw [c3, hHh 3, hHh 6, o60, o66]
      refine mul_lt_mul_of_pos_left ?_ hd
      rw [abs_of_pos (by nlinarith [mul_pos hX3 hε]), abs_of_pos (by norm_num)]
      linarith
    · rw [c4, hHh 4, hHh 6, o60, o66]
      refine mul_lt_mul_of_pos_left ?_ hd
      rw [abs_of_pos (by nlinarith [mul_pos hX4 hε]), abs_of_pos (by norm_num)]
      linarith
  · intro j hj
    have hd : ∀ v : Fin 7, ⟪x v, capView x (-1) 1 ε⟫ - ⟪x 6, capView x (-1) 1 ε⟫ =
        ⟪x v - x 6, capView x (-1) 1 ε⟫ := fun v => (inner_sub_left _ _ _).symm
    rw [c5']
    rcases key2 j hj with rfl | rfl | rfl | rfl
    · rw [c1, hd]; linarith
    · rw [c2, hd]; linarith
    · rw [c3, hd]; linarith
    · rw [c4, hd]; linarith
  · intro j hj
    have hd : ∀ v : Fin 7, ⟪x v, capView x (-1) 1 ε⟫ - ⟪x 6, capView x (-1) 1 ε⟫ =
        ⟪x v - x 6, capView x (-1) 1 ε⟫ := fun v => (inner_sub_left _ _ _).symm
    rw [c5']
    rw [key3 j hj, c0, hd, sub6, z6]
    have : ⟪x 1 - x 1, capView x (-1) 1 ε⟫ = 0 := by simp
    nlinarith


set_option maxHeartbeats 1000000 in
theorem e5t6_fail_c1L (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hr : oblX6 x 3 < 1) (hf : oblX6 x 5 < 1)
    (hc : 1 ≤ oblX6 x 4)
    (hnR : (oblX0 x 3 + oblX2 x 3) * (1 - oblX6 x 4) < (oblX0 x 4 + oblX2 x 4) * (1 - oblX6 x 3))
    (h0212 : h12 x ≤ h02 x) :
    oblX2 x 4 * (G11 x + h01 x) - oblX0 x 4 * (G00 x + h01 x) - (1 - oblX6 x 4) * (h02 x - h12 x) ≤ 0 ∨
    (1 - oblX2 x 4) * (G11 x + h01 x) + oblX0 x 4 * (G00 x + h01 x) - oblX6 x 4 * (h02 x - h12 x) ≤ 0 ∨
    (oblX2 x 3 - oblX2 x 4) * (G11 x + h01 x) - (oblX0 x 3 - oblX0 x 4) * (G00 x + h01 x)
      + (oblX6 x 3 - oblX6 x 4) * (h02 x - h12 x) ≤ 0 ∨
    (oblX2 x 5 - oblX2 x 4) * (G11 x + h01 x) - (oblX0 x 5 - oblX0 x 4) * (G00 x + h01 x)
      + (oblX6 x 5 - oblX6 x 4) * (h02 x - h12 x) ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨row4, row2, row3, row5⟩ := hcon
  have T := T24.M4.type24OfFac F
  have hC : T24.CbarIn x := h.1
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hf0 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hX5 : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have hZ4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hX4 : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hX3 : 0 < oblX0 x 3 := hp
  have hZ3 : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hw : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  have hG22 : 0 < G22 x := by
    have := pd_Q F 0 0 1 (by simp)
    simp only [Cell1Leaves.Q] at this
    linarith
  obtain ⟨o60, o66⟩ := obl6 F
  have hZ4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hX4 : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hX3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hX5 : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have hZ3 : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hZ5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hu2 : x 2 - x 1 = (0:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by module
  have hu6 : x 6 - x 1 = (0:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (1:ℝ) • (x 6 - x 1) := by module
  have hu3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [T.rep 3]; module
  have hu4 : x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [T.rep 4]; module
  have hu5 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; module
  have z6 : ∀ ε, ⟪x 6 - x 1, capView x (-1) 1 ε⟫ = ε * G22 x + (h02 x - h12 x) := fun ε => by
    rw [depthU hu6]; ring
  have subb : ∀ (u v : Fin 7) (ε : ℝ), ⟪x v - x u, capView x (-1) 1 ε⟫ =
      ⟪x v - x 1, capView x (-1) 1 ε⟫ - ⟪x u - x 1, capView x (-1) 1 ε⟫ := fun u v ε => by
    rw [← inner_sub_left]; congr 1; abel
  have d4 : ⟪x 4 - x 6, capView x (-1) 1 0⟫ =
      oblX2 x 4 * (G11 x + h01 x) - oblX0 x 4 * (G00 x + h01 x) - (1 - oblX6 x 4) * (h02 x - h12 x) := by
    rw [subb, depthU hu4, z6]; ring
  have d2 : ⟪x 2 - x 4, capView x (-1) 1 0⟫ =
      (1 - oblX2 x 4) * (G11 x + h01 x) + oblX0 x 4 * (G00 x + h01 x) - oblX6 x 4 * (h02 x - h12 x) := by
    rw [subb, depthU hu2, depthU hu4]; ring
  have d3 : ⟪x 3 - x 4, capView x (-1) 1 0⟫ =
      (oblX2 x 3 - oblX2 x 4) * (G11 x + h01 x) - (oblX0 x 3 - oblX0 x 4) * (G00 x + h01 x)
      + (oblX6 x 3 - oblX6 x 4) * (h02 x - h12 x) := by
    rw [subb, depthU hu3, depthU hu4]; ring
  have d5 : ⟪x 5 - x 4, capView x (-1) 1 0⟫ =
      (oblX2 x 5 - oblX2 x 4) * (G11 x + h01 x) - (oblX0 x 5 - oblX0 x 4) * (G00 x + h01 x)
      + (oblX6 x 5 - oblX6 x 4) * (h02 x - h12 x) := by
    rw [subb, depthU hu5, depthU hu4]; ring
  have fN := fN_cap F
  have hN0 : ∀ ε, 0 < ε → ⟪F.N 0, capView x (-1) 1 ε⟫ < 0 := fun ε hε => by
    rw [fN, F.zero 0 2 (by decide), F.zero 0 0 (by decide), F.zero 0 1 (by decide)]
    nlinarith [F.neg 0 6 (by decide)]
  have hN1 : ∀ ε, ⟪F.N 1, capView x (-1) 1 ε⟫ < 0 := fun ε => by
    rw [fN, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
    linarith [F.neg 1 2 (by decide)]
  have hN2 : ∀ ε, 0 < ε → ⟪F.N 2, capView x (-1) 1 ε⟫ < 0 := fun ε hε => by
    rw [fN, F.zero 2 2 (by decide), F.zero 2 0 (by decide), f2rel F]
    have := F.neg 2 1 (by decide)
    have := hC.2.2.1
    nlinarith [mul_pos this hε]
  have hN5 : ∀ ε, 0 < ⟪F.N 5, capView x (-1) 1 ε⟫ := fun ε => by
    rw [fN, F.zero 5 2 (by decide), F.zero 5 1 (by decide), F.zero 5 6 (by decide)]
    linarith [F.neg 5 0 (by decide)]
  have e3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ⟪F.N 3, capView x (-1) 1 ε⟫ < 0 :=
    ev_neg_inner _ (by rw [fN, F.zero 3 0 (by decide)]; linarith [F.neg 3 2 (by decide)])
  have e4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ⟪F.N 4, capView x (-1) 1 ε⟫ < 0 :=
    ev_neg_inner _ (by rw [fN, F.zero 4 0 (by decide)]; linarith [F.neg 4 2 (by decide)])
  have e6 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪F.N 6, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [fN, F.zero 6 2 (by decide)]; linarith [F.neg 6 0 (by decide)])
  have e7 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪F.N 7, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [fN, F.zero 7 2 (by decide)]; linarith [F.neg 7 0 (by decide)])
  have e8 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪F.N 8, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [fN]; linarith [f8_gap' F hnR])
  have g4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪x 4 - x 6, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [d4]; linarith)
  have g2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪x 2 - x 4, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [d2]; linarith)
  have g3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪x 3 - x 4, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [d3]; linarith)
  have g5 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪x 5 - x 4, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [d5]; linarith)
  have k5 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < (oblX6 x 4 - oblX6 x 5) + ε * (oblX0 x 4 - oblX0 x 5) :=
    ev_pos_aff _ _ (by linarith)
  have k3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < (oblX6 x 4 - oblX6 x 3) + ε * (oblX0 x 4 - oblX0 x 3) :=
    ev_pos_aff _ _ (by linarith)
  have hall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ⟪F.N 3, capView x (-1) 1 ε⟫ < 0 ∧
      ⟪F.N 4, capView x (-1) 1 ε⟫ < 0 ∧ 0 < ⟪F.N 6, capView x (-1) 1 ε⟫ ∧
      0 < ⟪F.N 7, capView x (-1) 1 ε⟫ ∧ 0 < ⟪F.N 8, capView x (-1) 1 ε⟫ ∧
      0 < ⟪x 4 - x 6, capView x (-1) 1 ε⟫ ∧ 0 < ⟪x 2 - x 4, capView x (-1) 1 ε⟫ ∧
      0 < ⟪x 3 - x 4, capView x (-1) 1 ε⟫ ∧ 0 < ⟪x 5 - x 4, capView x (-1) 1 ε⟫ ∧
      0 < (oblX6 x 4 - oblX6 x 5) + ε * (oblX0 x 4 - oblX0 x 5) ∧
      0 < (oblX6 x 4 - oblX6 x 3) + ε * (oblX0 x 4 - oblX0 x 3) := by
    filter_upwards [self_mem_nhdsWithin, e3, e4, e6, e7, e8, g4, g2, g3, g5, k5, k3] with ε a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
  obtain ⟨ε, hε, n3, n4, n6, n7, n8, y4, y2, y3, y5, k5, k3⟩ := hall.exists
  obtain ⟨c0, c1, c2, c3, c4, c5', c01⟩ := c6_vals
  have hcell : CellAt F ({5, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 3, 4} : Finset (Fin 9))
      (capView x (-1) 1 ε) := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact hN5 ε
      · exact n6
      · exact n7
      · exact n8
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact hN0 ε hε
      · exact hN1 ε
      · exact hN2 ε hε
      · exact n3
      · exact n4
  have hcyc : S0xCycUD s0x_S24 c6 ({5, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 3, 4} : Finset (Fin 9)) := by
    decide
  have hcov : ∀ t : Fin 9, t ∈ ({5, 6, 7, 8} : Finset (Fin 9)) ∨ t ∈ ({0, 1, 2, 3, 4} : Finset (Fin 9)) := by
    decide
  have key1 : ∀ j : ZMod 6, j ≠ 0 → j ≠ 0 + 1 → j ≠ 4 → j = 2 ∨ j = 3 ∨ j = 5 := by decide
  have key2 : ∀ j : ZMod 6, (j - 0 - 1).val < ((4 : ZMod 6) - 0 - 1).val → j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have key3 : ∀ j : ZMod 6, ((4 : ZMod 6) - 0 - 1).val < (j - 0 - 1).val → j = 0 ∨ j = 5 := by decide
  have hHh : ∀ v : Fin 7, |Split.det3 (x v - x 1) (x 2 - x 1) (capView x (-1) 1 ε)| =
      |det24 x| * |oblX0 x v * ε + oblX6 x v * 1| := fun v => by
    rw [Split.det3_eq_minimality, T24.SF.det3_height F 1 ε v, abs_mul]; rfl
  have hd0 : 0 < |det24 x| := abs_pos.2 T.det_ne
  refine T24.SF.holeLeaf_not_oc_cell F h (k := 6) (by norm_num) c6 c6_inj hcov hcyc hcell
    (a := 0) (cc := 4) (by decide) (by decide) ?_ ⟨-1, Or.inr rfl, ?_, ?_⟩
  · intro j hj0 hj1 hj4
    rw [c0, c01, c4]
    rcases key1 j hj0 hj1 hj4 with rfl | rfl | rfl
    · rw [c2, hHh 5, hHh 4]
      refine mul_lt_mul_of_pos_left ?_ hd0
      rw [abs_of_pos (by nlinarith [mul_pos hX5 hε]), abs_of_pos (by nlinarith [mul_pos hX4 hε])]
      linarith
    · rw [c3, hHh 3, hHh 4]
      refine mul_lt_mul_of_pos_left ?_ hd0
      rw [abs_of_pos (by nlinarith [mul_pos hX3 hε]), abs_of_pos (by nlinarith [mul_pos hX4 hε])]
      linarith
    · rw [c5', hHh 6, hHh 4, o60, o66]
      refine mul_lt_mul_of_pos_left ?_ hd0
      rw [abs_of_pos (by norm_num), abs_of_pos (by linarith [mul_pos hX4 hε])]
      linarith [mul_pos hX4 hε]
  · intro j hj
    have hd : ∀ v : Fin 7, ⟪x v, capView x (-1) 1 ε⟫ - ⟪x 4, capView x (-1) 1 ε⟫ =
        ⟪x v - x 4, capView x (-1) 1 ε⟫ := fun v => (inner_sub_left _ _ _).symm
    rw [c4]
    rcases key2 j hj with rfl | rfl | rfl
    · rw [c1, hd]; linarith
    · rw [c2, hd]; linarith
    · rw [c3, hd]; linarith
  · intro j hj
    have hd : ∀ v : Fin 7, ⟪x v, capView x (-1) 1 ε⟫ - ⟪x 4, capView x (-1) 1 ε⟫ =
        ⟪x v - x 4, capView x (-1) 1 ε⟫ := fun v => (inner_sub_left _ _ _).symm
    rw [c4]
    have h46 := subb 4 6 ε
    have h41 : ⟪x 1 - x 4, capView x (-1) 1 ε⟫ = - ⟪x 4 - x 1, capView x (-1) 1 ε⟫ := by
      rw [← inner_neg_left]; congr 1; abel
    rcases key3 j hj with rfl | rfl
    · rw [c0, hd, h41]
      have h6 := z6 ε
      have h4 := subb 6 4 ε
      have hG22 : 0 < G22 x := by
        have := pd_Q F 0 0 1 (by simp)
        simp only [Cell1Leaves.Q] at this
        linarith
      have hm := mul_pos hε hG22
      linarith
    · rw [c5', hd]
      have := subb 6 4 ε
      have e : ⟪x 6 - x 4, capView x (-1) 1 ε⟫ = -⟪x 4 - x 6, capView x (-1) 1 ε⟫ := by
        rw [← inner_neg_left]; congr 1; abel
      linarith


/-! ## Part B: `HoleLeaf` is invariant under `pi24` -/

theorem holeLeaf_pi24 {F : S0xFac 9 s0x_S24 x} (h : HoleLeaf x F) :
    HoleLeaf (x ∘ Sym.pi24) (Sym.sym24 F) := by
  obtain ⟨hC, hFC, hA, hL, hS, hB, hE⟩ := h
  refine ⟨(Sym.cbarIn_comp_pi24 x).2 hC, Minimality.TailMirror.not_facetCellF_sym F hFC,
    fun ha => hA (Reg.anyFaceChord_of_sym F ha), fun hl => hL (Sym.lexAny_sym F hl),
    fun hs => hS (Sym.splitAny24_sym F hs), ?_, fun he => hE (TwoCone.edgePlaneAny_of_comp_pi24 x he)⟩
  rw [Minimality.HeadMirrorMid.image_comp_pi24]; exact hB


/-! ## Part C: dictionary `x ↦ x ∘ pi24` -/

section dict
open Minimality.T24.Sym

theorem G00_pi24 (x : Fin 7 → ℝ³) : G00 (x ∘ pi24) = G00 x := by
  simp [G00, Function.comp_apply]
theorem G11_pi24 (x : Fin 7 → ℝ³) : G11 (x ∘ pi24) = G22 x := by
  simp [G11, G22, Function.comp_apply]
theorem G22_pi24 (x : Fin 7 → ℝ³) : G22 (x ∘ pi24) = G11 x := by
  simp [G11, G22, Function.comp_apply]
theorem h01_pi24 (x : Fin 7 → ℝ³) : h01 (x ∘ pi24) = h02 x := by
  simp [h01, h02, Function.comp_apply]
theorem h02_pi24 (x : Fin 7 → ℝ³) : h02 (x ∘ pi24) = h01 x := by
  simp [h01, h02, Function.comp_apply]
theorem h12_pi24 (x : Fin 7 → ℝ³) : h12 (x ∘ pi24) = h12 x := by
  simp [h12, Function.comp_apply, pi24_1, pi24_2, pi24_6, real_inner_comm]

end dict

/-! ## Part D: the mirrors -/

open Minimality.T24.Sym in
theorem e5t_fail' (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hr : oblX2 x 3 < 1) (hf : oblX2 x 4 < 1)
    (hR53 : (oblX0 x 3 + oblX6 x 3) * (1 - oblX2 x 5) > (oblX0 x 5 + oblX6 x 5) * (1 - oblX2 x 3))
    (h0212 : h12 x ≤ h01 x) (h9pa : 0 ≤ omega3 x * (G22 x + h02 x) - (G00 x + h02 x)) :
    G22 x + h02 x + h12 x - h01 x ≤ 0 ∨
      oblX6 x 4 * (G22 x + h02 x) - oblX0 x 4 * (G00 x + h02 x) - (1 - oblX2 x 4) * (h01 x - h12 x) ≤ 0 := by
  have := e5t_failL (sym24 F) (holeLeaf_pi24 h)
    (by simpa only [oblX6_comp_pi24, pi24_3] using hr) (by simpa only [oblX6_comp_pi24, pi24_5] using hf)
    (by simpa only [oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_3, pi24_4, pi24_5] using hR53)
    (by simpa only [h12_pi24, h02_pi24] using h0212)
    (by simpa only [omega3_comp_pi24, G11_pi24, G00_pi24, h01_pi24] using h9pa)
  simpa only [oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_3, pi24_4, pi24_5, G11_pi24, G00_pi24,
    h01_pi24, h02_pi24, h12_pi24] using this

open Minimality.T24.Sym in
theorem e5t6_fail' (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hr : oblX2 x 3 < 1) (hf : oblX2 x 4 < 1)
    (hc : oblX2 x 5 < 1)
    (hnR : (oblX0 x 3 + oblX6 x 3) * (1 - oblX2 x 5) < (oblX0 x 5 + oblX6 x 5) * (1 - oblX2 x 3))
    (h0212 : h12 x ≤ h01 x) (h9pa : 0 ≤ omega3 x * (G22 x + h02 x) - (G00 x + h02 x)) :
    G22 x + h02 x + h12 x - h01 x ≤ 0 ∨
      oblX6 x 4 * (G22 x + h02 x) - oblX0 x 4 * (G00 x + h02 x) - (1 - oblX2 x 4) * (h01 x - h12 x) ≤ 0 ∨
      oblX6 x 5 * (G22 x + h02 x) - oblX0 x 5 * (G00 x + h02 x) - (1 - oblX2 x 5) * (h01 x - h12 x) ≤ 0 := by
  have := e5t6_failL (sym24 F) (holeLeaf_pi24 h)
    (by simpa only [oblX6_comp_pi24, pi24_3] using hr) (by simpa only [oblX6_comp_pi24, pi24_5] using hf)
    (by simpa only [oblX6_comp_pi24, pi24_4] using hc)
    (by simpa only [oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_3, pi24_4, pi24_5] using hnR)
    (by simpa only [h12_pi24, h02_pi24] using h0212)
    (by simpa only [omega3_comp_pi24, G11_pi24, G00_pi24, h01_pi24] using h9pa)
  simpa only [oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_3, pi24_4, pi24_5, G11_pi24, G00_pi24,
    h01_pi24, h02_pi24, h12_pi24] using this

open Minimality.T24.Sym in
theorem e5t6_fail_c1' (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hr : oblX2 x 3 < 1) (hf : oblX2 x 4 < 1)
    (hc : 1 ≤ oblX2 x 5)
    (hnR : (oblX0 x 3 + oblX6 x 3) * (1 - oblX2 x 5) < (oblX0 x 5 + oblX6 x 5) * (1 - oblX2 x 3))
    (h0212 : h12 x ≤ h01 x) :
    oblX6 x 5 * (G22 x + h02 x) - oblX0 x 5 * (G00 x + h02 x) - (1 - oblX2 x 5) * (h01 x - h12 x) ≤ 0 ∨
    (1 - oblX6 x 5) * (G22 x + h02 x) + oblX0 x 5 * (G00 x + h02 x) - oblX2 x 5 * (h01 x - h12 x) ≤ 0 ∨
    (oblX6 x 3 - oblX6 x 5) * (G22 x + h02 x) - (oblX0 x 3 - oblX0 x 5) * (G00 x + h02 x)
      + (oblX2 x 3 - oblX2 x 5) * (h01 x - h12 x) ≤ 0 ∨
    (oblX6 x 4 - oblX6 x 5) * (G22 x + h02 x) - (oblX0 x 4 - oblX0 x 5) * (G00 x + h02 x)
      + (oblX2 x 4 - oblX2 x 5) * (h01 x - h12 x) ≤ 0 := by
  have := e5t6_fail_c1L (sym24 F) (holeLeaf_pi24 h)
    (by simpa only [oblX6_comp_pi24, pi24_3] using hr) (by simpa only [oblX6_comp_pi24, pi24_5] using hf)
    (by simpa only [oblX6_comp_pi24, pi24_4] using hc)
    (by simpa only [oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_3, pi24_4, pi24_5] using hnR)
    (by simpa only [h12_pi24, h02_pi24] using h0212)
  simpa only [oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_3, pi24_4, pi24_5, G11_pi24, G00_pi24,
    h01_pi24, h02_pi24, h12_pi24] using this

/-- the mirrored rows of `e9pep_fail`: `F1a`, `Dd` with `G11 ↔ G22`, `h01 ↔ h02`. -/
noncomputable def F1aM (x : Fin 7 → ℝ³) : ℝ := -G00 x + omega3 x * G22 x + (omega3 x - 1) * h02 x
noncomputable def DdM (x : Fin 7 → ℝ³) : ℝ := G22 x + h02 x - h01 x + h12 x

/-- `cr` at the mirrored frame coordinates (`x3 ↦ (p, r, q)`, `x4 ↦ x5`'s `(a, f, e)`, `x5 ↦ x4`'s). -/
noncomputable def cMr (x : Fin 7 → ℝ³) (w0 w1 w2 : ℝ) (A B m : Fin 7) : ℝ :=
  cr (oblX0 x 3) (oblX6 x 3) (oblX2 x 3) (oblX0 x 5) (oblX6 x 5) (oblX2 x 5)
    (oblX0 x 4) (oblX6 x 4) (oblX2 x 4) w0 w1 w2 A B m

/-- mirrored row `crow (x ∘ pi24) A B m` (vertex labels `A B m` are those of the mirrored frame `x ∘ pi24`,
i.e. `2 ↔ 6`, `4 ↔ 5` relative to `x`). -/
noncomputable def crowM (x : Fin 7 → ℝ³) (A B m : Fin 7) : ℝ :=
  cMr x 1 (omega3 x) 0 A B m * DdM x + cMr x 0 (-1) 1 A B m * F1aM x

open Minimality.T24.Sym in
theorem crow_pi24 (x : Fin 7 → ℝ³) (A B m : Fin 7) : crow (x ∘ pi24) A B m = crowM x A B m := by
  simp only [crow, F1a, Dd, crowM, cMr, F1aM, DdM, oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_3,
    pi24_4, pi24_5, G11_pi24, G00_pi24, h01_pi24, h02_pi24, h12_pi24, omega3_comp_pi24]

theorem crowM_V2 (x : Fin 7 → ℝ³) : crowM x 6 4 0 =
    (omega3 x * (oblX0 x 5 + oblX2 x 5 - 1) - oblX6 x 5) * DdM x
      - (oblX0 x 5 + oblX6 x 5 + oblX2 x 5 - 1) * F1aM x := by
  simp [crowM, cMr, cr, crimF, cd3, xi0, xi1, xi2]; ring

theorem crowM_T4 (x : Fin 7 → ℝ³) : crowM x 0 2 4 =
    oblX2 x 5 * (1 + omega3 x) * DdM x - (oblX0 x 5 + oblX6 x 5 + oblX2 x 5 - 1) * F1aM x := by
  simp [crowM, cMr, cr, crimF, cd3, xi0, xi1, xi2]; ring

theorem crowM_T5 (x : Fin 7 → ℝ³) : crowM x 0 2 5 =
    oblX2 x 4 * (1 + omega3 x) * DdM x - (oblX0 x 4 + oblX6 x 4 + oblX2 x 4 - 1) * F1aM x := by
  simp [crowM, cMr, cr, crimF, cd3, xi0, xi1, xi2]; ring

open Minimality.T24.Sym in
/-- **E9'_EP failure rows, mirror** (`pi24`: `x2 ↔ x6`, `x4 ↔ x5`). -/
theorem e9pep_fail' (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hd3 : x 3 = x 0 + s • (x 5 - x 0) + t • (x 4 - x 0))
    (hh02 : 0 ≤ h02 x) (h9pa : 0 ≤ F1aM x) (hD : 0 < DdM x) :
    crowM x 6 4 0 ≤ 0 ∨ crowM x 0 2 4 ≤ 0 ∨ crowM x 0 2 5 ≤ 0 ∨ crowM x 4 0 5 ≤ 0 ∨
      crowM x 6 4 5 ≤ 0 ∨ crowM x 6 4 3 ≤ 0 := by
  have := e9pep_failL (sym24 F) (holeLeaf_pi24 h) hs ht
    (by simpa only [Function.comp_apply, pi24_0, pi24_3, pi24_4, pi24_5] using hd3)
    (by simpa only [h01_pi24] using hh02)
    (by simpa only [F1a, F1aM, omega3_comp_pi24, G11_pi24, G00_pi24, h01_pi24] using h9pa)
    (by simpa only [Dd, DdM, G11_pi24, h01_pi24, h02_pi24, h12_pi24] using hD)
  simpa only [crow_pi24] using this

end Minimality.Cell1Mirror
