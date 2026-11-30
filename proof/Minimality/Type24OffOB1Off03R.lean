module

public import Minimality.Type24OffOB1Off03Tie
public import Minimality.Type24OffOB1TieBrk

/-!
# Type 24 off-`OB1`: more rims for the chord-`03` lex view (job OFF03-RIMS)

nopert229 notes/R25BBL-SPEC.md, section 16.3.  `Off03LetTie'` adds the tie rims `0361`, `0321`, `0 3 6 1 2` to
`Off03LetTie` (engine `off03tb_slide`, tie-tolerant: distinctness at level 1 or 2 along `x3 - x0`); `Off03Let'` adds the
generic rim `0 2 1 6 3` (`off03_cert2163`) to `Off03Let`.  Letters beyond the spec's facet signs (`Off03Tie1`: `z1 = z0`,
`d ≠ 0, |e|²`; far-vertex depth letters; `z2 < z0` / `z2 < z1`) are part of the disjuncts.
* `off03_faceChordView_tie'`, `off03_faceChordView'`, `off03Let_of_let'`.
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

/-- Tie-breaking slide at the view `off03_n x`, rim through the chord `0 3`: facet signs strict at `n`,
distinct depths in the germ form (level 1 or level 2 along `x 3 - x 0`), far vertex with `z ≠ z0`. -/
theorem off03tb_slide {k : ℕ} [NeZero k] (hk : 3 ≤ k) {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F)
    (σ : ℝ) (hσ : σ ≠ 0)
    (r : ZMod k → Fin 7) (tn tp sp : ZMod k → Fin 9) (hcert : Minimality.T24.Mer.RimCert 3 r 0 tn tp sp)
    (hr0 : r 0 = 0) (hr1 : r (0 + 1) = 3)
    (hsg : ∀ i, i ≠ 0 → ⟪F.N (tn i), off03_n x⟫ < 0 ∧ 0 < ⟪F.N (tp i), off03_n x⟫)
    (hinj : ∀ i j : ZMod k, i ≠ j → ({i, j} : Finset (ZMod k)) ≠ {0, 0 + 1} →
      ⟪x (r i) - x (r j), off03_n x⟫ ≠ 0 ∨ ⟪x (r i) - x (r j), x 3 - x 0⟫ ≠ 0)
    (hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), UniOrSep (fun i => x (r i)) (off03_n x + t • (σ • (x 3 - x 0))))
    (hfar : ∃ w, r w ∉ s0x_S24 3 ∧
      (∀ m, m ≠ w → r m ∉ s0x_S24 3 → F.f 3 (x (r w)) < F.f 3 (x (r m))) ∧
      ⟪F.N 3, cross (x 3 - x 0) (x (r w) - x 0)⟫ ≠ 0) :
    FaceChordView F 3 := by
  have hz' : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      UniOrSep (fun i => x (r i)) (off03_n x + t • (σ • (x (r (0 + 1)) - x (r 0)))) := by
    rw [hr1, hr0]; exact hz
  refine tieb_faceChordView_slide_cr hk F 3 (off03_n x) σ r 0 tn tp sp hcert hC.perp3
    (fun i hi => ⟨Or.inl (hsg i hi).1, Or.inl (hsg i hi).2⟩) ?_ ?_ ?_ hσ hz' ?_
  · rw [hr1, hr0]
    exact r25z_cross_ne hC.n_ne (ViewGen.sub_ne_zero_of_ne F (by decide))
      (by rw [real_inner_comm]; exact hC.D0)
  · intro q hq hqr
    rw [hr1, hr0]
    obtain ⟨s, δ, hs0, hs1, hδ, hx⟩ :=
      off03_mid hC q hq (fun h => hqr 0 (by rw [hr0]; exact h)) (fun h => hqr (0 + 1) (by rw [hr1]; exact h))
    exact ⟨s, δ, hδ, Or.inl ⟨hs0, hs1⟩, hx⟩
  · intro i j hij hp
    rw [hr1, hr0]; exact hinj i j hij hp
  · obtain ⟨w, hw, hmin, hh⟩ := hfar
    refine ⟨w, hw, hmin, Or.inl ?_⟩
    rw [hr0, hr1]; exact hh

theorem off03tb_tie_facts (hd0 : ⟪x 1 - x 0, x 3 - x 0⟫ ≠ 0)
    (hdE : ⟪x 1 - x 0, x 3 - x 0⟫ ≠ ⟪x 3 - x 0, x 3 - x 0⟫) :
    ⟪x 0 - x 1, x 3 - x 0⟫ ≠ 0 ∧ ⟪x 1 - x 0, x 3 - x 0⟫ ≠ 0 ∧
      ⟪x 3 - x 1, x 3 - x 0⟫ ≠ 0 ∧ ⟪x 1 - x 3, x 3 - x 0⟫ ≠ 0 := by
  have a1 : ⟪x 0 - x 1, x 3 - x 0⟫ = -⟪x 1 - x 0, x 3 - x 0⟫ := by
    rw [← inner_neg_left]; congr 1; abel
  have a2 : ⟪x 3 - x 1, x 3 - x 0⟫ = ⟪x 3 - x 0, x 3 - x 0⟫ - ⟪x 1 - x 0, x 3 - x 0⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have a3 : ⟪x 1 - x 3, x 3 - x 0⟫ = -⟪x 3 - x 1, x 3 - x 0⟫ := by
    rw [← inner_neg_left]; congr 1; abel
  refine ⟨?_, hd0, ?_, ?_⟩
  · rw [a1]; exact neg_ne_zero.mpr hd0
  · rw [a2]; exact sub_ne_zero.mpr (Ne.symm hdE)
  · rw [a3, a2]; exact neg_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hdE))

/-- the tie letters of vertex `1`: level 1 tie with `x 0` (hence with `x 3`), and level 2 against `x 0`, `x 3`. -/
def Off03Tie1 {x : Fin 7 → ℝ³} : Prop :=
  ⟪x 1, off03_n x⟫ = ⟪x 0, off03_n x⟫ ∧ ⟪x 1 - x 0, x 3 - x 0⟫ ≠ 0 ∧
    ⟪x 1 - x 0, x 3 - x 0⟫ ≠ ⟪x 3 - x 0, x 3 - x 0⟫

/-- Rim `0 3 6 1`, tie `z1 = z0`, `σ = 1`: `016` up, `126` down, `236` down, `012` down (`x 2` not used). -/
theorem off03tb_fcv_61 {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F) (hT : Off03Tie1 (x := x))
    (hf16 : F.f 3 (x 6) < F.f 3 (x 1))
    (hN0 : ⟪F.N 0, off03_n x⟫ < 0) (hN1 : 0 < ⟪F.N 1, off03_n x⟫) (hN5 : ⟪F.N 5, off03_n x⟫ < 0)
    (hN7 : ⟪F.N 7, off03_n x⟫ < 0) : FaceChordView F 3 := by
  obtain ⟨h10, hd0, hdE⟩ := hT
  obtain ⟨f01, f10, f31, f13⟩ := off03tb_tie_facts (x := x) hd0 hdE
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  obtain ⟨l0, l1, l2, l3⟩ := off03_lt6 hC
  have z30 := hC.z30
  have r0 : r25zRim6 0 = 0 := rfl
  have r1 : r25zRim6 1 = 3 := rfl
  have r2 : r25zRim6 2 = 6 := rfl
  have r3 : r25zRim6 3 = 1 := rfl
  refine off03tb_slide (k := 4) (by norm_num) hC (1 : ℝ) one_ne_zero r25zRim6 r25zTn6 r25zTp6 r25zSp6
    r25z_cert6 rfl (by decide) ?_ ?_ ?_ ?_
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hN7, hC.d8⟩
    · exact ⟨hN5, hN1⟩
    · exact ⟨hN0, hN1⟩
  · intro i j hij hp
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd (by decide) hp
      | (simp only [r0, r1, r2, r3]
         first | exact Or.inr f01 | exact Or.inr f10 | exact Or.inr f31 | exact Or.inr f13
               | exact Or.inl (by rw [inner_sub_left]; intro h; linarith))
  · filter_upwards [self_mem_nhdsWithin,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) l3,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) l1,
      tieb_germNe (v := x 0 - x 1) (u0 := off03_n x) (e := x 3 - x 0) (σ := (1 : ℝ)) one_ne_zero (Or.inr f01)]
      with t ht c0 c1 c2
    have hd := off03_dep hC t (1 : ℝ)
    have htp : 0 < t * ⟪x 3 - x 0, x 3 - x 0⟫ := mul_pos ht hee
    rw [inner_sub_left] at c2
    rcases lt_or_gt_of_ne (sub_ne_zero.mp c2) with c2 | c2 <;>
    refine Or.inl (off03_su4 _ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3] <;>
      (intro h; linarith)
  · refine ⟨2, by decide, ?_, ?_⟩
    · intro m hm hmS
      rcases zmod4_cases m with rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl hm
        | exact absurd (by decide) hmS
        | (simp only [r2, r3]; exact hf16)
    · rw [r2]; exact off03_hoff hC 6 l0.ne'

/-- Rim `0 3 2 1`, tie `z1 = z0`, `z0 < z2`, `σ = 1`: `236` up, `012` down, `126` up, `016` up (`x 6` not used). -/
theorem off03tb_fcv_21p {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F) (hT : Off03Tie1 (x := x))
    (h02 : ⟪x 0, off03_n x⟫ < ⟪x 2, off03_n x⟫) (hf21 : F.f 3 (x 2) < F.f 3 (x 1))
    (hN0 : ⟪F.N 0, off03_n x⟫ < 0) (hN1 : 0 < ⟪F.N 1, off03_n x⟫) (hN5 : 0 < ⟪F.N 5, off03_n x⟫)
    (hN7 : 0 < ⟪F.N 7, off03_n x⟫) : FaceChordView F 3 := by
  obtain ⟨h10, hd0, hdE⟩ := hT
  obtain ⟨f01, f10, f31, f13⟩ := off03tb_tie_facts (x := x) hd0 hdE
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have z30 := hC.z30
  have r0 : r25zRim2 0 = 0 := rfl
  have r1 : r25zRim2 1 = 3 := rfl
  have r2 : r25zRim2 2 = 2 := rfl
  have r3 : r25zRim2 3 = 1 := rfl
  refine off03tb_slide (k := 4) (by norm_num) hC (1 : ℝ) one_ne_zero r25zRim2 r25zTn2 r25zTp2 r25zSp2
    r25z_cert2 rfl (by decide) ?_ ?_ ?_ ?_
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hC.d6, hN7⟩
    · exact ⟨hN0, hN5⟩
    · exact ⟨hN0, hN1⟩
  · intro i j hij hp
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd (by decide) hp
      | (simp only [r0, r1, r2, r3]
         first | exact Or.inr f01 | exact Or.inr f10 | exact Or.inr f31 | exact Or.inr f13
               | exact Or.inl (by rw [inner_sub_left]; intro h; linarith))
  · filter_upwards [self_mem_nhdsWithin,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) (show ⟪x 3, off03_n x⟫ < ⟪x 2, off03_n x⟫ by linarith),
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) (show ⟪x 1, off03_n x⟫ < ⟪x 2, off03_n x⟫ by linarith),
      tieb_germNe (v := x 0 - x 1) (u0 := off03_n x) (e := x 3 - x 0) (σ := (1 : ℝ)) one_ne_zero (Or.inr f01)]
      with t ht c0 c1 c2
    have hd := off03_dep hC t (1 : ℝ)
    have htp : 0 < t * ⟪x 3 - x 0, x 3 - x 0⟫ := mul_pos ht hee
    rw [inner_sub_left] at c2
    rcases lt_or_gt_of_ne (sub_ne_zero.mp c2) with c2 | c2 <;>
    refine Or.inl (off03_su4 _ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3] <;>
      (intro h; linarith)
  · refine ⟨2, by decide, ?_, ?_⟩
    · intro m hm hmS
      rcases zmod4_cases m with rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl hm
        | exact absurd (by decide) hmS
        | (simp only [r2, r3]; exact hf21)
    · rw [r2]; exact off03_hoff hC 2 h02.ne'

/-- Rim `0 3 2 1`, tie `z1 = z0`, `z2 < z0`, `σ = -1`. -/
theorem off03tb_fcv_21m {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F) (hT : Off03Tie1 (x := x))
    (h20 : ⟪x 2, off03_n x⟫ < ⟪x 0, off03_n x⟫) (hf21 : F.f 3 (x 2) < F.f 3 (x 1))
    (hN0 : ⟪F.N 0, off03_n x⟫ < 0) (hN1 : 0 < ⟪F.N 1, off03_n x⟫) (hN5 : 0 < ⟪F.N 5, off03_n x⟫)
    (hN7 : 0 < ⟪F.N 7, off03_n x⟫) : FaceChordView F 3 := by
  obtain ⟨h10, hd0, hdE⟩ := hT
  obtain ⟨f01, f10, f31, f13⟩ := off03tb_tie_facts (x := x) hd0 hdE
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have z30 := hC.z30
  have r0 : r25zRim2 0 = 0 := rfl
  have r1 : r25zRim2 1 = 3 := rfl
  have r2 : r25zRim2 2 = 2 := rfl
  have r3 : r25zRim2 3 = 1 := rfl
  refine off03tb_slide (k := 4) (by norm_num) hC (-1 : ℝ) (by norm_num) r25zRim2 r25zTn2 r25zTp2 r25zSp2
    r25z_cert2 rfl (by decide) ?_ ?_ ?_ ?_
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hC.d6, hN7⟩
    · exact ⟨hN0, hN5⟩
    · exact ⟨hN0, hN1⟩
  · intro i j hij hp
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd (by decide) hp
      | (simp only [r0, r1, r2, r3]
         first | exact Or.inr f01 | exact Or.inr f10 | exact Or.inr f31 | exact Or.inr f13
               | exact Or.inl (by rw [inner_sub_left]; intro h; linarith))
  · filter_upwards [self_mem_nhdsWithin,
      r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 0)) (show ⟪x 2, off03_n x⟫ < ⟪x 3, off03_n x⟫ by linarith),
      r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 0)) (show ⟪x 2, off03_n x⟫ < ⟪x 1, off03_n x⟫ by linarith),
      tieb_germNe (v := x 0 - x 1) (u0 := off03_n x) (e := x 3 - x 0) (σ := (-1 : ℝ)) (by norm_num) (Or.inr f01)]
      with t ht c0 c1 c2
    have hd := off03_dep hC t (-1 : ℝ)
    have htp : 0 < t * ⟪x 3 - x 0, x 3 - x 0⟫ := mul_pos ht hee
    rw [inner_sub_left] at c2
    rcases lt_or_gt_of_ne (sub_ne_zero.mp c2) with c2 | c2 <;>
    refine Or.inl (off03_su4 _ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3] <;>
      (intro h; linarith)
  · refine ⟨2, by decide, ?_, ?_⟩
    · intro m hm hmS
      rcases zmod4_cases m with rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl hm
        | exact absurd (by decide) hmS
        | (simp only [r2, r3]; exact hf21)
    · rw [r2]; exact off03_hoff hC 2 h20.ne

/-! ## Rim `0 3 6 1 2` (the cycle `0 2 1 6 3` read backwards) -/

def off03Rim2163 : ZMod 5 → Fin 7 := ![0, 3, 6, 1, 2]
def off03Tn2163 : ZMod 5 → Fin 9 := ![3, 7, 5, 5, 2]
def off03Tp2163 : ZMod 5 → Fin 9 := ![3, 8, 1, 0, 0]
def off03Sp2163 : ZMod 5 → Fin 9 := ![0, 6, 4, 1, 5]

set_option synthInstance.maxSize 1024 in
theorem off03_cert2163 : Minimality.T24.Mer.RimCert 3 off03Rim2163 0 off03Tn2163 off03Tp2163 off03Sp2163 := by
  decide

/-- **Rim `0 3 6 1 2`, generic** (`236`, `126` down, `016`, `012` up, `z2 < z1`): slide `σ = 1`. -/
theorem off03_fcv_2163
    {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F)
    (h10 : ⟪x 1, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫) (h20 : ⟪x 2, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫)
    (h12 : ⟪x 1, off03_n x⟫ ≠ ⟪x 2, off03_n x⟫) (hf : Off03F3 F)
    (hN0 : 0 < ⟪F.N 0, off03_n x⟫) (hN1 : 0 < ⟪F.N 1, off03_n x⟫) (hN5 : ⟪F.N 5, off03_n x⟫ < 0)
    (hN7 : ⟪F.N 7, off03_n x⟫ < 0) (h21 : ⟪x 2, off03_n x⟫ < ⟪x 1, off03_n x⟫) : FaceChordView F 3 := by
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  obtain ⟨l0, l1, l2, l3⟩ := off03_lt6 hC
  have z30 := hC.z30
  have r0 : off03Rim2163 0 = 0 := rfl
  have r1 : off03Rim2163 1 = 3 := rfl
  have r2 : off03Rim2163 2 = 6 := rfl
  have r3 : off03Rim2163 3 = 1 := rfl
  have r4 : off03Rim2163 4 = 2 := rfl
  refine off03_slide (k := 5) (by norm_num) hC h10 h20 h12 hf (1 : ℝ) one_ne_zero off03Rim2163 off03Tn2163
    off03Tp2163 off03Sp2163 off03_cert2163 rfl (by decide) (by decide) (by decide) ?_ ?_
  · intro i hi
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hN7, hC.d8⟩
    · exact ⟨hN5, hN1⟩
    · exact ⟨hN5, hN0⟩
    · exact ⟨hC.d2, hN0⟩
  · filter_upwards [self_mem_nhdsWithin,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) l3,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) l1,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) h21,
      off03_ev_cmp _ ((1 : ℝ) • (x 3 - x 0)) _ _ h20]
      with t ht c0 c1 c2 c3
    have hd := off03_dep hC t (1 : ℝ)
    have htp : 0 < t * ⟪x 3 - x 0, x 3 - x 0⟫ := mul_pos ht hee
    rcases c3 with ⟨-, c3⟩ | ⟨-, c3⟩ <;>
    refine Or.inl (off03_su5 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3, r4] <;>
      (intro h; linarith)

/-- **Rim `0 3 6 1 2`, tie `z1 = z0`, `z2 < z0`**, `σ = 1`. -/
theorem off03tb_fcv_2163 {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F) (hT : Off03Tie1 (x := x))
    (h20 : ⟪x 2, off03_n x⟫ < ⟪x 0, off03_n x⟫)
    (hf1 : F.f 3 (x 6) < F.f 3 (x 1) ∨ F.f 3 (x 2) < F.f 3 (x 1)) (hf26 : F.f 3 (x 2) ≠ F.f 3 (x 6))
    (hN0 : 0 < ⟪F.N 0, off03_n x⟫) (hN1 : 0 < ⟪F.N 1, off03_n x⟫) (hN5 : ⟪F.N 5, off03_n x⟫ < 0)
    (hN7 : ⟪F.N 7, off03_n x⟫ < 0) : FaceChordView F 3 := by
  obtain ⟨h10, hd0, hdE⟩ := hT
  obtain ⟨f01, f10, f31, f13⟩ := off03tb_tie_facts (x := x) hd0 hdE
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  obtain ⟨l0, l1, l2, l3⟩ := off03_lt6 hC
  have z30 := hC.z30
  have r0 : off03Rim2163 0 = 0 := rfl
  have r1 : off03Rim2163 1 = 3 := rfl
  have r2 : off03Rim2163 2 = 6 := rfl
  have r3 : off03Rim2163 3 = 1 := rfl
  have r4 : off03Rim2163 4 = 2 := rfl
  refine off03tb_slide (k := 5) (by norm_num) hC (1 : ℝ) one_ne_zero off03Rim2163 off03Tn2163
    off03Tp2163 off03Sp2163 off03_cert2163 rfl (by decide) ?_ ?_ ?_ ?_
  · intro i hi
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hN7, hC.d8⟩
    · exact ⟨hN5, hN1⟩
    · exact ⟨hN5, hN0⟩
    · exact ⟨hC.d2, hN0⟩
  · intro i j hij hp
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;> rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd (by decide) hp
      | (simp only [r0, r1, r2, r3, r4]
         first | exact Or.inr f01 | exact Or.inr f10 | exact Or.inr f31 | exact Or.inr f13
               | exact Or.inl (by rw [inner_sub_left]; intro h; linarith))
  · filter_upwards [self_mem_nhdsWithin,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) l3,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) l1,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) (show ⟪x 2, off03_n x⟫ < ⟪x 1, off03_n x⟫ by linarith),
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) h20]
      with t ht c0 c1 c2 c3
    have hd := off03_dep hC t (1 : ℝ)
    have htp : 0 < t * ⟪x 3 - x 0, x 3 - x 0⟫ := mul_pos ht hee
    refine Or.inl (off03_su5 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3, r4] <;>
      (intro h; linarith)
  · rcases lt_or_gt_of_ne hf26 with h26 | h26
    · have hf21 : F.f 3 (x 2) < F.f 3 (x 1) := by rcases hf1 with h | h <;> linarith
      refine ⟨4, by decide, ?_, ?_⟩
      · intro m hm hmS
        rcases zmod5_cases m with rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact absurd rfl hm
          | exact absurd (by decide) hmS
          | (simp only [r2, r3, r4]; first | exact h26 | exact hf21)
      · rw [r4]; exact off03_hoff hC 2 h20.ne
    · have hf61 : F.f 3 (x 6) < F.f 3 (x 1) := by rcases hf1 with h | h <;> linarith
      refine ⟨2, by decide, ?_, ?_⟩
      · intro m hm hmS
        rcases zmod5_cases m with rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact absurd rfl hm
          | exact absurd (by decide) hmS
          | (simp only [r2, r3, r4]; first | exact h26 | exact hf61)
      · rw [r2]; exact off03_hoff hC 6 l0.ne'

/-! ## The letters -/

/-- `Off03LetTie` plus the tie rims `0 3 6 1` (`-+--`), `0 3 2 1` (`-+++`) and `0 3 6 1 2` = `0 2 1 6 3` (`++--`):
vertex `1` is on the tie (`z1 = z0`, `Off03Tie1`), far vertex of the rim below `x 1` in `f3`
(`x 1` itself cannot be the far vertex: `x 1 - x 0` is orthogonal to `N3 × (x 3 - x 0)` at the tie). -/
def Off03LetTie' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 2, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫ ∧ F.f 3 (x 2) ≠ F.f 3 (x 6) ∧
    ((0 < ⟪F.N 0, off03_n x⟫ ∧ 0 < ⟪F.N 7, off03_n x⟫) ∨
      (⟪F.N 1, off03_n x⟫ < 0 ∧ ⟪F.N 7, off03_n x⟫ < 0) ∨
      (⟪F.N 5, off03_n x⟫ < 0 ∧ 0 < ⟪F.N 7, off03_n x⟫ ∧ ⟪F.N 1, off03_n x⟫ < 0) ∨
      (0 < ⟪F.N 5, off03_n x⟫ ∧ ⟪F.N 7, off03_n x⟫ < 0 ∧ 0 < ⟪F.N 0, off03_n x⟫) ∨
      -- rim 0 3 6 1
      (0 < ⟪F.N 1, off03_n x⟫ ∧ ⟪F.N 7, off03_n x⟫ < 0 ∧ ⟪F.N 5, off03_n x⟫ < 0 ∧ ⟪F.N 0, off03_n x⟫ < 0 ∧
        Off03Tie1 (x := x) ∧ F.f 3 (x 6) < F.f 3 (x 1)) ∨
      -- rim 0 3 2 1
      (⟪F.N 0, off03_n x⟫ < 0 ∧ 0 < ⟪F.N 1, off03_n x⟫ ∧ 0 < ⟪F.N 5, off03_n x⟫ ∧ 0 < ⟪F.N 7, off03_n x⟫ ∧
        Off03Tie1 (x := x) ∧ F.f 3 (x 2) < F.f 3 (x 1)) ∨
      -- rim 0 3 6 1 2
      (0 < ⟪F.N 0, off03_n x⟫ ∧ 0 < ⟪F.N 1, off03_n x⟫ ∧ ⟪F.N 5, off03_n x⟫ < 0 ∧ ⟪F.N 7, off03_n x⟫ < 0 ∧
        Off03Tie1 (x := x) ∧ ⟪x 2, off03_n x⟫ < ⟪x 0, off03_n x⟫ ∧
        (F.f 3 (x 6) < F.f 3 (x 1) ∨ F.f 3 (x 2) < F.f 3 (x 1))))

theorem off03_faceChordView_tie' (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hv3 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) (hL : Off03LetTie' F) : FaceChordView F 3 := by
  have hC := off03_core F h4 h5 hra hv3
  obtain ⟨h20, hf, hR⟩ := hL
  rcases hR with ⟨a0, a7⟩ | ⟨a1, a7⟩ | ⟨a5, a7, a1⟩ | ⟨a5, a7, a0⟩ | ⟨a1, a7, a5, a0, hT, hf61⟩ |
    ⟨a0, a1, a5, a7, hT, hf21⟩ | ⟨a0, a1, a5, a7, hT, h20', hf1⟩
  · exact off03t_fcv_32 hC h20 a0 a7
  · exact off03t_fcv_36 hC a7 a1
  · exact off03t_fcv_26 hC h20 hf a1 a5 a7
  · exact off03t_fcv_62 hC h20 hf a0 a5 a7
  · exact off03tb_fcv_61 hC hT hf61 a0 a1 a5 a7
  · rcases lt_or_gt_of_ne h20 with h | h
    · exact off03tb_fcv_21m hC hT h hf21 a0 a1 a5 a7
    · exact off03tb_fcv_21p hC hT h hf21 a0 a1 a5 a7
  · exact off03tb_fcv_2163 hC hT h20' hf1 hf a0 a1 a5 a7

/-- `Off03Let` plus the generic rim `0 3 6 1 2` (`0 2 1 6 3`, `++--`, far vertex `6`, `σ = +1`), with `z2 < z1`. -/
def Off03Let' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  (⟪x 1, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫ ∧ ⟪x 2, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫ ∧
      ⟪x 1, off03_n x⟫ ≠ ⟪x 2, off03_n x⟫ ∧ Off03F3 F) ∧
    ((0 < ⟪F.N 5, off03_n x⟫ ∧ 0 < ⟪F.N 7, off03_n x⟫ ∧ ⟪F.N 0, off03_n x⟫ < 0 ∧
        0 < ⟪F.N 1, off03_n x⟫) ∨
      (⟪F.N 5, off03_n x⟫ < 0 ∧ ⟪F.N 7, off03_n x⟫ < 0 ∧ ⟪F.N 0, off03_n x⟫ < 0 ∧
        0 < ⟪F.N 1, off03_n x⟫) ∨
      (0 < ⟪F.N 0, off03_n x⟫ ∧ 0 < ⟪F.N 7, off03_n x⟫) ∨
      (⟪F.N 1, off03_n x⟫ < 0 ∧ ⟪F.N 7, off03_n x⟫ < 0) ∨
      (⟪F.N 5, off03_n x⟫ < 0 ∧ 0 < ⟪F.N 7, off03_n x⟫ ∧ ⟪F.N 0, off03_n x⟫ < 0 ∧
        0 < ⟪F.N 1, off03_n x⟫ ∧ ⟪x 0, off03_n x⟫ < ⟪x 1, off03_n x⟫) ∨
      (0 < ⟪F.N 5, off03_n x⟫ ∧ ⟪F.N 7, off03_n x⟫ < 0 ∧ ⟪F.N 0, off03_n x⟫ < 0 ∧
        0 < ⟪F.N 1, off03_n x⟫ ∧ ⟪x 1, off03_n x⟫ < ⟪x 0, off03_n x⟫) ∨
      (⟪F.N 5, off03_n x⟫ < 0 ∧ 0 < ⟪F.N 7, off03_n x⟫ ∧ ⟪F.N 1, off03_n x⟫ < 0) ∨
      (0 < ⟪F.N 5, off03_n x⟫ ∧ ⟪F.N 7, off03_n x⟫ < 0 ∧ 0 < ⟪F.N 0, off03_n x⟫) ∨
      (0 < ⟪F.N 0, off03_n x⟫ ∧ 0 < ⟪F.N 1, off03_n x⟫ ∧ ⟪F.N 5, off03_n x⟫ < 0 ∧ ⟪F.N 7, off03_n x⟫ < 0 ∧
        ⟪x 2, off03_n x⟫ < ⟪x 1, off03_n x⟫))

theorem off03Let_of_let' {F : S0xFac 9 s0x_S24 x} (h : Off03Let F) : Off03Let' F := by
  obtain ⟨hp, hR⟩ := h
  refine ⟨hp, ?_⟩
  rcases hR with h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))

theorem off03_faceChordView' (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hv3 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) (hL : Off03Let' F) : FaceChordView F 3 := by
  have hC := off03_core F h4 h5 hra hv3
  obtain ⟨⟨h10, h20, h12, hf⟩, hR⟩ := hL
  rcases hR with ⟨a5, a7, a0, a1⟩ | ⟨a5, a7, a0, a1⟩ | ⟨a0, a7⟩ | ⟨a1, a7⟩ |
    ⟨a5, a7, a0, a1, a01⟩ | ⟨a5, a7, a0, a1, a10⟩ | ⟨a5, a7, a1⟩ | ⟨a5, a7, a0⟩ |
    ⟨a0, a1, a5, a7, a21⟩
  · exact off03_fcv_21 hC h10 h20 h12 hf a0 a1 a5 a7
  · exact off03_fcv_61 hC h10 h20 h12 hf a0 a1 a5 a7
  · exact off03_fcv_32 hC h10 h20 h12 hf a0 a7
  · exact off03_fcv_36 hC h10 h20 h12 hf a1 a7
  · exact off03_fcv_261 hC h10 h20 h12 hf a0 a1 a5 a7 a01
  · exact off03_fcv_621 hC h10 h20 h12 hf a0 a1 a5 a7 a10
  · exact off03_fcv_26 hC h10 h20 h12 hf a1 a5 a7
  · exact off03_fcv_62 hC h10 h20 h12 hf a0 a5 a7
  · exact off03_fcv_2163 hC h10 h20 h12 hf a0 a1 a5 a7 a21

end Minimality.T24.OSpec
