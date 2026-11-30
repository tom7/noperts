module

public import Minimality.Type24OffOB1Off03

/-!
# Type 24 off-`OB1`: the Off03 face-chord view without the x1 letters (job OFF03TIE)

nopert229 notes/R25BBL-SPEC.md, section 11.  On rims that avoid vertex 1 (032, 036, 0326, 0362) the Off03 slide needs no
letter about `x 1`, so it works on the tie strata of `Off03Let` (e.g. `x 1` in the vertical plane through `x 0`, `x 3`).
* `off03t_far`, `off03t_slide`: `off03_far` / `off03_slide` with hypotheses only on rim vertices;
* `off03t_fcv_36`, `off03t_fcv_32`, `off03t_fcv_26`, `off03t_fcv_62`; `Off03LetTie` (four sign patterns of
  `⟪F.N S, off03_n x⟫`), `off03_faceChordView_tie`.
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

/-- `off03_far` with the `f3` letters and the offsets asked only along the rim. -/
theorem off03t_far {k : ℕ} [NeZero k] (F : S0xFac 9 s0x_S24 x) (r : ZMod k → Fin 7) (a : ZMod k)
    (hr0 : r a = 0) (hr1 : r (a + 1) = 3)
    (hex : ∃ i, r i ∉ s0x_S24 3)
    (hf : ∀ i j, i ≠ j → r i ∉ s0x_S24 3 → r j ∉ s0x_S24 3 → F.f 3 (x (r i)) ≠ F.f 3 (x (r j)))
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
    exact lt_of_le_of_ne hle (hf _ _ (Ne.symm hm) hw hmT)
  · rw [hr0, hr1]; exact hoff _ hw

/-- `off03_slide` with every non-`0345` rim vertex needing its own letters only: the vertices `1`
(or `2`) off the rim impose nothing. -/
theorem off03t_slide {k : ℕ} [NeZero k] (hk : 3 ≤ k) {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F)
    (σ : ℝ) (hσ : σ ≠ 0)
    (r : ZMod k → Fin 7) (tn tp sp : ZMod k → Fin 9) (hcert : Minimality.T24.Mer.RimCert 3 r 0 tn tp sp)
    (hr0 : r 0 = 0) (hr1 : r (0 + 1) = 3) (hex : ∃ i, r i ∉ s0x_S24 3)
    (hz6 : ∀ i, r i ∉ s0x_S24 3 → ⟪x (r i), off03_n x⟫ ≠ ⟪x 0, off03_n x⟫)
    (hdist : ∀ i j : ZMod k, i ≠ j → ({i, j} : Finset (ZMod k)) ≠ {0, 0 + 1} →
      ⟪x (r i), off03_n x⟫ ≠ ⟪x (r j), off03_n x⟫)
    (hf : ∀ i j, i ≠ j → r i ∉ s0x_S24 3 → r j ∉ s0x_S24 3 → F.f 3 (x (r i)) ≠ F.f 3 (x (r j)))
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
  · exact off03t_far F r 0 hr0 hr1 hex hf (fun i hi => off03_hoff hC _ (hz6 i hi))

/-- Rim `0 3 6`, `σ = 1`: `016` down, `236` down (`x 1`, `x 2` not used). -/
theorem off03t_fcv_36 {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F)
    (hN7 : ⟪F.N 7, off03_n x⟫ < 0) (hN1 : ⟪F.N 1, off03_n x⟫ < 0) : FaceChordView F 3 := by
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  obtain ⟨l0, l1, l2, l3⟩ := off03_lt6 hC
  have z30 := hC.z30
  have r0 : r25zRim36 0 = 0 := rfl
  have r1 : r25zRim36 1 = 3 := rfl
  have r2 : r25zRim36 2 = 6 := rfl
  refine off03t_slide (k := 3) (by norm_num) hC (1 : ℝ) one_ne_zero r25zRim36 r25zTn36 r25zTp36 r25zSp36
    r25z_cert36 rfl (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rcases r25z_zmod3 i with rfl | rfl | rfl
    · exact absurd (by decide) hi
    · exact absurd (by decide) hi
    · exact l0.ne'
  · intro i j hij hp
    rcases r25z_zmod3 i with rfl | rfl | rfl <;> rcases r25z_zmod3 j with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd (by decide) hp
      | (simp only [r0, r1, r2]; intro h; linarith)
  · intro i j hij hi hj
    rcases r25z_zmod3 i with rfl | rfl | rfl <;> rcases r25z_zmod3 j with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd (by decide) hi
      | exact absurd (by decide) hj
  · intro i hi
    rcases r25z_zmod3 i with rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hN7, hC.d8⟩
    · exact ⟨hN1, hC.d4⟩
  · filter_upwards [self_mem_nhdsWithin,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) l3,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) l0]
      with t ht c0 c1
    have hd := off03_dep hC t (1 : ℝ)
    have htp : 0 < t * ⟪x 3 - x 0, x 3 - x 0⟫ := mul_pos ht hee
    refine Or.inl (r25z_strictUnimodal_three _ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2] <;>
      (intro h; linarith)


/-- Rim `0 3 2`, `σ = 1`: `012` up, `236` up (`x 1`, `x 6` not used). -/
theorem off03t_fcv_32 {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F)
    (h20 : ⟪x 2, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫)
    (hN0 : 0 < ⟪F.N 0, off03_n x⟫) (hN7 : 0 < ⟪F.N 7, off03_n x⟫) : FaceChordView F 3 := by
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  obtain ⟨l0, l1, l2, l3⟩ := off03_lt6 hC
  have z30 := hC.z30
  have z3ne : ⟪x 3, off03_n x⟫ ≠ ⟪x 2, off03_n x⟫ := by rw [z30]; exact h20.symm
  have r0 : r25zRim32 0 = 0 := rfl
  have r1 : r25zRim32 1 = 3 := rfl
  have r2 : r25zRim32 2 = 2 := rfl
  refine off03t_slide (k := 3) (by norm_num) hC (1 : ℝ) one_ne_zero r25zRim32 r25zTn32 r25zTp32 r25zSp32
    r25z_cert32 rfl (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rcases r25z_zmod3 i with rfl | rfl | rfl
    · exact absurd (by decide) hi
    · exact absurd (by decide) hi
    · exact h20
  · intro i j hij hp
    rcases r25z_zmod3 i with rfl | rfl | rfl <;> rcases r25z_zmod3 j with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd (by decide) hp
      | (simp only [r0, r1, r2]; first | exact h20 | exact h20.symm | exact z3ne | exact z3ne.symm)
  · intro i j hij hi hj
    rcases r25z_zmod3 i with rfl | rfl | rfl <;> rcases r25z_zmod3 j with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd (by decide) hi
      | exact absurd (by decide) hj
  · intro i hi
    rcases r25z_zmod3 i with rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hC.d6, hN7⟩
    · exact ⟨hC.d2, hN0⟩
  · filter_upwards [self_mem_nhdsWithin,
      off03_ev_cmp _ ((1 : ℝ) • (x 3 - x 0)) _ _ z3ne,
      off03_ev_cmp _ ((1 : ℝ) • (x 3 - x 0)) _ _ h20]
      with t ht c0 c1
    have hd := off03_dep hC t (1 : ℝ)
    have htp : 0 < t * ⟪x 3 - x 0, x 3 - x 0⟫ := mul_pos ht hee
    rcases c0 with ⟨-, c0⟩ | ⟨-, c0⟩ <;>
    rcases c1 with ⟨-, c1⟩ | ⟨-, c1⟩ <;>
    refine Or.inl (r25z_strictUnimodal_three _ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2] <;>
      (intro h; linarith)

set_option maxHeartbeats 1600000 in
/-- Rim `0 3 2 6`, `σ = -1`: `016` down, `126` down, `236` up (`x 1` not used). -/
theorem off03t_fcv_26 {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F)
    (h20 : ⟪x 2, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫) (hf26 : F.f 3 (x 2) ≠ F.f 3 (x 6))
    (hN1 : ⟪F.N 1, off03_n x⟫ < 0) (hN5 : ⟪F.N 5, off03_n x⟫ < 0) (hN7 : 0 < ⟪F.N 7, off03_n x⟫) :
    FaceChordView F 3 := by
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  obtain ⟨l0, l1, l2, l3⟩ := off03_lt6 hC
  have z30 := hC.z30
  have z3ne : ⟪x 3, off03_n x⟫ ≠ ⟪x 2, off03_n x⟫ := by rw [z30]; exact h20.symm
  have r0 : off03Rim26 0 = 0 := rfl
  have r1 : off03Rim26 1 = 3 := rfl
  have r2 : off03Rim26 2 = 2 := rfl
  have r3 : off03Rim26 3 = 6 := rfl
  refine off03t_slide (k := 4) (by norm_num) hC (-1 : ℝ) (by norm_num) off03Rim26 off03Tn26 off03Tp26 off03Sp26
    off03_cert26 rfl (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd (by decide) hi
    · exact absurd (by decide) hi
    · exact h20
    · exact l0.ne'
  · intro i j hij hp
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd (by decide) hp
      | (simp only [r0, r1, r2, r3]
         first | exact h20 | exact h20.symm | exact z3ne | exact z3ne.symm | exact l2.ne | exact l2.ne'
               | exact l0.ne | exact l0.ne' | exact l3.ne | exact l3.ne')
  · intro i j hij hi hj
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd (by decide) hi
      | exact absurd (by decide) hj
      | exact hf26
      | exact hf26.symm
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hC.d6, hN7⟩
    · exact ⟨hN5, hN7⟩
    · exact ⟨hN1, hC.d4⟩
  · filter_upwards [self_mem_nhdsWithin,
      off03_ev_cmp _ ((-1 : ℝ) • (x 3 - x 0)) _ _ z3ne,
      r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 0)) l2,
      r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 0)) l0]
      with t ht c0 c1 c2
    have hd := off03_dep hC t (-1 : ℝ)
    have htp : 0 < t * ⟪x 3 - x 0, x 3 - x 0⟫ := mul_pos ht hee
    rcases c0 with ⟨-, c0⟩ | ⟨-, c0⟩ <;>
    refine Or.inl (off03_su4 _ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3] <;>
      (intro h; linarith)

set_option maxHeartbeats 1600000 in
/-- Rim `0 3 6 2`, `σ = 1`: `012` up, `126` up, `236` down (`x 1` not used). -/
theorem off03t_fcv_62 {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F)
    (h20 : ⟪x 2, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫) (hf26 : F.f 3 (x 2) ≠ F.f 3 (x 6))
    (hN0 : 0 < ⟪F.N 0, off03_n x⟫) (hN5 : 0 < ⟪F.N 5, off03_n x⟫) (hN7 : ⟪F.N 7, off03_n x⟫ < 0) :
    FaceChordView F 3 := by
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  obtain ⟨l0, l1, l2, l3⟩ := off03_lt6 hC
  have z30 := hC.z30
  have z3ne : ⟪x 3, off03_n x⟫ ≠ ⟪x 2, off03_n x⟫ := by rw [z30]; exact h20.symm
  have r0 : off03Rim62 0 = 0 := rfl
  have r1 : off03Rim62 1 = 3 := rfl
  have r2 : off03Rim62 2 = 6 := rfl
  have r3 : off03Rim62 3 = 2 := rfl
  refine off03t_slide (k := 4) (by norm_num) hC (1 : ℝ) one_ne_zero off03Rim62 off03Tn62 off03Tp62 off03Sp62
    off03_cert62 rfl (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd (by decide) hi
    · exact absurd (by decide) hi
    · exact l0.ne'
    · exact h20
  · intro i j hij hp
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd (by decide) hp
      | (simp only [r0, r1, r2, r3]
         first | exact h20 | exact h20.symm | exact z3ne | exact z3ne.symm | exact l2.ne | exact l2.ne'
               | exact l0.ne | exact l0.ne' | exact l3.ne | exact l3.ne')
  · intro i j hij hi hj
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd (by decide) hi
      | exact absurd (by decide) hj
      | exact hf26
      | exact hf26.symm
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hN7, hC.d8⟩
    · exact ⟨hN7, hN5⟩
    · exact ⟨hC.d2, hN0⟩
  · filter_upwards [self_mem_nhdsWithin,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) l3,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) l2,
      off03_ev_cmp _ ((1 : ℝ) • (x 3 - x 0)) _ _ h20]
      with t ht c0 c1 c2
    have hd := off03_dep hC t (1 : ℝ)
    have htp : 0 < t * ⟪x 3 - x 0, x 3 - x 0⟫ := mul_pos ht hee
    rcases c2 with ⟨-, c2⟩ | ⟨-, c2⟩ <;>
    refine Or.inl (off03_su4 _ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3] <;>
      (intro h; linarith)

/-- The letters of the tie lemma: only vertex `2`'s offset and the `f3` letter of `2`, `6` (nothing about
`x 1`, so the lemma holds on every stratum, in particular `Y1 = 0`, `z1 = z2`), and one of the four
rim patterns `032`, `036`, `0326`, `0362` (disjuncts 3, 4, 7, 8 of the spec). -/
def Off03LetTie {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 2, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫ ∧ F.f 3 (x 2) ≠ F.f 3 (x 6) ∧
    ((0 < ⟪F.N 0, off03_n x⟫ ∧ 0 < ⟪F.N 7, off03_n x⟫) ∨
      (⟪F.N 1, off03_n x⟫ < 0 ∧ ⟪F.N 7, off03_n x⟫ < 0) ∨
      (⟪F.N 5, off03_n x⟫ < 0 ∧ 0 < ⟪F.N 7, off03_n x⟫ ∧ ⟪F.N 1, off03_n x⟫ < 0) ∨
      (0 < ⟪F.N 5, off03_n x⟫ ∧ ⟪F.N 7, off03_n x⟫ < 0 ∧ 0 < ⟪F.N 0, off03_n x⟫))

theorem off03_faceChordView_tie (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hv3 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) (hL : Off03LetTie F) : FaceChordView F 3 := by
  have hC := off03_core F h4 h5 hra hv3
  obtain ⟨h20, hf, hR⟩ := hL
  rcases hR with ⟨a0, a7⟩ | ⟨a1, a7⟩ | ⟨a5, a7, a1⟩ | ⟨a5, a7, a0⟩
  · exact off03t_fcv_32 hC h20 a0 a7
  · exact off03t_fcv_36 hC a7 a1
  · exact off03t_fcv_26 hC h20 hf a1 a5 a7
  · exact off03t_fcv_62 hC h20 hf a0 a5 a7

end Minimality.T24.OSpec
