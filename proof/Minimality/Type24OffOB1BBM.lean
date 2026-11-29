module

public import Minimality.Type24OffOB1M025

/-!
# Type 24 off-`OB1`: R25bb ∩ M by facet-chord slides at fixed base views (job OFFBBM)

nopert229 notes/RESMAP-OFFOB1.md, section OFFBBM.

For a triangle facet `T` with chord `A B` and third vertex `M` the base view is the in-plane perpendicular of the
chord pointing to `M`: `bbm_n x A B M = |B - A|^2 (M - A) - <M - A, B - A> (B - A)`.  Letters (facet signs, depth
orders at this view) are metric, but a split by their signs is exhaustive by trichotomy.  Six branches (rim, signs,
order chain) cover about 87 % of the `R25bb ∩ M` census points; the rest stays an explicit residue.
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

/-- The base view of the chord `A B` of a triangle facet with third vertex `M`. -/
noncomputable def bbm_n (x : Fin 7 → ℝ³) (A B M : Fin 7) : ℝ³ :=
  ⟪x B - x A, x B - x A⟫ • (x M - x A) - ⟪x M - x A, x B - x A⟫ • (x B - x A)

structure BBMCore {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (T : Fin 9) (A B M : Fin 7) : Prop where
  perp : ⟪F.N T, bbm_n x A B M⟫ = 0
  D0 : ⟪x B - x A, bbm_n x A B M⟫ = 0
  n_ne : bbm_n x A B M ≠ 0
  mid : ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧ x M = x A + s • (x B - x A) + δ • bbm_n x A B M
  hBA : B ≠ A
  hAT : A ∈ s0x_S24 T
  hBT : B ∈ s0x_S24 T
  T3 : ∀ q ∈ s0x_S24 T, q = A ∨ q = B ∨ q = M

/-- The core: `M` lies over the chord (`FA`, `FB` letters of one sign), `n` is level and perpendicular. -/
theorem bbm_core (F : S0xFac 9 s0x_S24 x) {T FA FB : Fin 9} {A B M : Fin 7}
    (hmem : A ∈ s0x_S24 T ∧ B ∈ s0x_S24 T ∧ M ∈ s0x_S24 T ∧ A ∈ s0x_S24 FA ∧ M ∈ s0x_S24 FA ∧
      B ∉ s0x_S24 FA ∧ B ∈ s0x_S24 FB ∧ M ∈ s0x_S24 FB ∧ A ∉ s0x_S24 FB ∧ B ≠ A ∧
      ∀ q ∈ s0x_S24 T, q = A ∨ q = B ∨ q = M)
    (dp : 0 < ⟪F.N FA, bbm_n x A B M⟫ * ⟪F.N FB, bbm_n x A B M⟫) : BBMCore F T A B M := by
  obtain ⟨hAT, hBT, hMT, hAA, hMA, hBA', hBB, hMB, hAB, hBA, hT3⟩ := hmem
  have perp : ⟪F.N T, bbm_n x A B M⟫ = 0 := by
    have h2 : ⟪F.N T, x B - x A⟫ = 0 := by
      rw [F.inner_sub, F.zero T B hBT, F.zero T A hAT, sub_self]
    have h5 : ⟪F.N T, x M - x A⟫ = 0 := by
      rw [F.inner_sub, F.zero T M hMT, F.zero T A hAT, sub_self]
    unfold bbm_n
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, h2, h5]; ring
  have D0 : ⟪x B - x A, bbm_n x A B M⟫ = 0 := by
    unfold bbm_n
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (x M - x A) (x B - x A)]
    ring
  refine ⟨perp, D0, ?_, ?_, hBA, hAT, hBT, hT3⟩
  · intro h0
    simp [h0] at dp
  · exact (chord_middle_iff_facet_signs F (bbm_n x A B M) T FA FB A B M hAT hBT hMT hAA hMA hBA' hBB hMB hAB
      perp).2 dp

theorem bbm_dep {F : S0xFac 9 s0x_S24 x} {T : Fin 9} {A B M : Fin 7} (hC : BBMCore F T A B M) (t σ : ℝ) :
    ⟪x B, bbm_n x A B M + t • (σ • (x B - x A))⟫ - ⟪x A, bbm_n x A B M + t • (σ • (x B - x A))⟫ =
      t * σ * ⟪x B - x A, x B - x A⟫ := by
  rw [← inner_sub_left, inner_add_right, hC.D0, real_inner_smul_right, real_inner_smul_right]; ring

theorem bbm_zBA {F : S0xFac 9 s0x_S24 x} {T : Fin 9} {A B M : Fin 7} (hC : BBMCore F T A B M) :
    ⟪x B, bbm_n x A B M⟫ = ⟪x A, bbm_n x A B M⟫ := by
  have := hC.D0
  rw [inner_sub_left] at this; linarith

/-- The far vertex of a rim off the facet `T`: the one of least `f T`. -/
theorem bbm_far {k : ℕ} [NeZero k] (F : S0xFac 9 s0x_S24 x) (T : Fin 9) (r : ZMod k → Fin 7) (a : ZMod k)
    (hex : ∃ i, r i ∉ s0x_S24 T)
    (hf : ∀ i j : ZMod k, i ≠ j → r i ∉ s0x_S24 T → r j ∉ s0x_S24 T → F.f T (x (r i)) ≠ F.f T (x (r j)))
    (hoff : ∀ i, r i ∉ s0x_S24 T → ⟪F.N T, cross (x (r (a + 1)) - x (r a)) (x (r i) - x (r a))⟫ ≠ 0) :
    ∃ w, r w ∉ s0x_S24 T ∧
      (∀ m, m ≠ w → r m ∉ s0x_S24 T → F.f T (x (r w)) < F.f T (x (r m))) ∧
      (⟪F.N T, cross (x (r (a + 1)) - x (r a)) (x (r w) - x (r a))⟫ ≠ 0 ∨
        ⟪x (r w) - x (r a), x (r (a + 1)) - x (r a)⟫ < 0 ∨
        ⟪x (r w) - x (r (a + 1)), x (r a) - x (r (a + 1))⟫ < 0) := by
  classical
  obtain ⟨i0, hi0⟩ := hex
  have hne : ((Finset.univ : Finset (ZMod k)).filter (fun i => r i ∉ s0x_S24 T)).Nonempty :=
    ⟨i0, by simp [hi0]⟩
  obtain ⟨w, hwS, hmin⟩ := Finset.exists_min_image _ (fun i => F.f T (x (r i))) hne
  have hw : r w ∉ s0x_S24 T := (Finset.mem_filter.mp hwS).2
  refine ⟨w, hw, ?_, Or.inl ?_⟩
  · intro m hm hmT
    have hle := hmin m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmT⟩)
    exact lt_of_le_of_ne hle (hf _ _ (fun h => hm h.symm) hw hmT)
  · exact hoff _ hw

/-- **The slide engine for the chord `A B` of the triangle facet `T` at the base view.** -/
theorem bbm_slide {k : ℕ} [NeZero k] (hk : 3 ≤ k) {F : S0xFac 9 s0x_S24 x} {T : Fin 9} {A B M : Fin 7}
    (hC : BBMCore F T A B M)
    (σ : ℝ) (hσ : σ ≠ 0) (r : ZMod k → Fin 7) (tn tp sp : ZMod k → Fin 9)
    (hcert : Minimality.T24.Mer.RimCert T r 0 tn tp sp)
    (hr0 : r 0 = A) (hr1 : r (0 + 1) = B) (hex : ∃ i, r i ∉ s0x_S24 T)
    (hinj : ∀ i j : ZMod k, i ≠ j → ({i, j} : Finset (ZMod k)) ≠ {0, 0 + 1} →
      ⟪x (r i), bbm_n x A B M⟫ ≠ ⟪x (r j), bbm_n x A B M⟫)
    (hf : ∀ i j : ZMod k, i ≠ j → r i ∉ s0x_S24 T → r j ∉ s0x_S24 T → F.f T (x (r i)) ≠ F.f T (x (r j)))
    (hsg : ∀ i, i ≠ 0 → ⟪F.N (tn i), bbm_n x A B M⟫ < 0 ∧ 0 < ⟪F.N (tp i), bbm_n x A B M⟫)
    (hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), UniOrSep (fun i => x (r i)) (bbm_n x A B M + t • (σ • (x B - x A)))) :
    FaceChordView F T := by
  have hz' : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      UniOrSep (fun i => x (r i)) (bbm_n x A B M + t • (σ • (x (r (0 + 1)) - x (r 0)))) := by
    rw [hr1, hr0]; exact hz
  refine r25z_faceChordView_slide_cr hk F T (bbm_n x A B M) σ r 0 tn tp sp hcert hC.perp hsg ?_ ?_ hinj hσ hz' ?_
  · rw [hr1, hr0]
    exact r25z_cross_ne hC.n_ne (ViewGen.sub_ne_zero_of_ne F hC.hBA)
      (by rw [real_inner_comm]; exact hC.D0)
  · intro q hq hqr
    rw [hr1, hr0]
    rcases hC.T3 q hq with h | h | h
    · exact absurd (by rw [hr0]; exact h) (hqr 0)
    · exact absurd (by rw [hr1]; exact h) (hqr (0 + 1))
    · subst h; exact hC.mid
  · refine bbm_far F T r 0 hex hf ?_
    intro i hi
    rw [hr1, hr0]
    refine r25z_det_ne (ViewGen.N_ne_zero F T) (ViewGen.sub_ne_zero_of_ne F hC.hBA) hC.n_ne
      (by rw [F.inner_sub, F.zero T B hC.hBT, F.zero T A hC.hAT, sub_self]) hC.perp ?_ ?_
    · exact hC.D0
    · have hi0 : i ≠ 0 := fun h => hi (by rw [h, hr0]; exact hC.hAT)
      have hi1 : i ≠ 0 + 1 := fun h => hi (by rw [h, hr1]; exact hC.hBT)
      have := hinj i 0 hi0 (by
        intro hp
        have : i ∈ ({0, 0 + 1} : Finset (ZMod k)) := by rw [← hp]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · exact hi0 h
        · exact hi1 h)
      rw [hr0] at this
      rw [real_inner_comm, inner_sub_left]
      exact sub_ne_zero.mpr this

/-! ## Branch b1: facet 0, chord 02, rim 0 2 6 4 -/

def bbmRim_b1 : ZMod 4 → Fin 7 := ![0, 2, 6, 4]

def bbmTn_b1 : ZMod 4 → Fin 9 := ![2, 7, 8, 3]

def bbmTp_b1 : ZMod 4 → Fin 9 := ![2, 5, 4, 4]

def bbmSp_b1 : ZMod 4 → Fin 9 := ![3, 0, 1, 8]

set_option synthInstance.maxSize 1024 in
theorem bbm_cert_b1 : Minimality.T24.Mer.RimCert 0 bbmRim_b1 0 bbmTn_b1 bbmTp_b1 bbmSp_b1 := by decide

/-- Branch `b1`. -/
theorem bbm_fcv_b1 {F : S0xFac 9 s0x_S24 x}
    (hdp : 0 < ⟪F.N 1, bbm_n x 0 2 1⟫ * ⟪F.N 5, bbm_n x 0 2 1⟫)
    (hn1 : ⟪F.N 7, bbm_n x 0 2 1⟫ < 0)
    (hp1 : 0 < ⟪F.N 5, bbm_n x 0 2 1⟫)
    (hn2 : ⟪F.N 8, bbm_n x 0 2 1⟫ < 0)
    (hp2 : 0 < ⟪F.N 4, bbm_n x 0 2 1⟫)
    (hn3 : ⟪F.N 3, bbm_n x 0 2 1⟫ < 0)
    (hp3 : 0 < ⟪F.N 4, bbm_n x 0 2 1⟫)
    (hl0 : ⟪x 4, bbm_n x 0 2 1⟫ < ⟪x 0, bbm_n x 0 2 1⟫)
    (he0 : ⟪x 6, bbm_n x 0 2 1⟫ ≠ ⟪x 0, bbm_n x 0 2 1⟫)
    (he1 : ⟪x 6, bbm_n x 0 2 1⟫ ≠ ⟪x 4, bbm_n x 0 2 1⟫)
    (hf0 : F.f 0 (x 6) ≠ F.f 0 (x 4)) :
    FaceChordView F 0 := by
  have hC := bbm_core F (T := 0) (FA := 1) (FB := 5) (A := 0) (B := 2) (M := 1) (by decide) hdp
  have hee : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have zBA := bbm_zBA hC
  have r0 : bbmRim_b1 0 = 0 := rfl
  have r1 : bbmRim_b1 1 = 2 := rfl
  have r2 : bbmRim_b1 2 = 6 := rfl
  have r3 : bbmRim_b1 3 = 4 := rfl
  refine bbm_slide (k := 4) (by norm_num) hC (1 : ℝ) (by norm_num) bbmRim_b1 bbmTn_b1 bbmTp_b1 bbmSp_b1
    bbm_cert_b1 r0 r1 ⟨2, by decide⟩ ?_ ?_ ?_ ?_
  · intro i j hij hp
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hij | exact absurd (by decide) hp | (simp only [r0, r1, r2, r3, zBA]; first | exact hl0.ne | exact hl0.ne' | exact he0 | exact he0.symm | exact he1 | exact he1.symm)
  · intro i j hij hi hj
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | (exfalso; revert hi hj; simp only [r0, r1, r2, r3]; decide)
      | (simp only [r2, r3]; first | exact hf0 | exact hf0.symm)
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hn1, hp1⟩
    · exact ⟨hn2, hp2⟩
    · exact ⟨hn3, hp3⟩
  · have hneB : ⟪x 6, bbm_n x 0 2 1⟫ ≠ ⟪x 2, bbm_n x 0 2 1⟫ := by rw [zBA]; exact he0
    filter_upwards [self_mem_nhdsWithin,
      off03_ev_cmp _ ((1 : ℝ) • (x 2 - x 0)) _ _ hneB,
      off03_ev_cmp _ ((1 : ℝ) • (x 2 - x 0)) _ _ he1,
      r25z_ev_lt (w := (1 : ℝ) • (x 2 - x 0)) hl0]
      with t ht c0 c1 c2
    have hd := bbm_dep hC t (1 : ℝ)
    have htp : 0 < t * ⟪x 2 - x 0, x 2 - x 0⟫ := mul_pos ht hee
    refine Or.inl (off03_su4 _ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3] <;>
      first
      | (intro h; linarith)
      | (rcases c0 with ⟨-, c0⟩ | ⟨-, c0⟩ <;> rcases c1 with ⟨-, c1⟩ | ⟨-, c1⟩ <;> (intro h; linarith))
/-- The letters of branch `b1` (facet 0, chord 02, rim 0264, slide sign 1). -/
def BBMLet_b1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
    0 < ⟪F.N 1, bbm_n x 0 2 1⟫ * ⟪F.N 5, bbm_n x 0 2 1⟫ ∧
    ⟪F.N 7, bbm_n x 0 2 1⟫ < 0 ∧
    0 < ⟪F.N 5, bbm_n x 0 2 1⟫ ∧
    ⟪F.N 8, bbm_n x 0 2 1⟫ < 0 ∧
    0 < ⟪F.N 4, bbm_n x 0 2 1⟫ ∧
    ⟪F.N 3, bbm_n x 0 2 1⟫ < 0 ∧
    0 < ⟪F.N 4, bbm_n x 0 2 1⟫ ∧
    ⟪x 4, bbm_n x 0 2 1⟫ < ⟪x 0, bbm_n x 0 2 1⟫ ∧
    ⟪x 6, bbm_n x 0 2 1⟫ ≠ ⟪x 0, bbm_n x 0 2 1⟫ ∧
    ⟪x 6, bbm_n x 0 2 1⟫ ≠ ⟪x 4, bbm_n x 0 2 1⟫ ∧
    F.f 0 (x 6) ≠ F.f 0 (x 4)

theorem bbm_fcv_of_let_b1 (F : S0xFac 9 s0x_S24 x) (hL : BBMLet_b1 F) : FaceChordView F 0 := by
  obtain ⟨hdp, hn1, hp1, hn2, hp2, hn3, hp3, hl0, he0, he1, hf0⟩ := hL
  exact bbm_fcv_b1 hdp hn1 hp1 hn2 hp2 hn3 hp3 hl0 he0 he1 hf0


/-! ## Branch b2: facet 1, chord 06, rim 0 6 2 5 -/

def bbmRim_b2 : ZMod 4 → Fin 7 := ![0, 6, 2, 5]

def bbmTn_b2 : ZMod 4 → Fin 9 := ![4, 7, 6, 3]

def bbmTp_b2 : ZMod 4 → Fin 9 := ![4, 5, 2, 2]

def bbmSp_b2 : ZMod 4 → Fin 9 := ![2, 4, 0, 6]

set_option synthInstance.maxSize 1024 in
theorem bbm_cert_b2 : Minimality.T24.Mer.RimCert 1 bbmRim_b2 0 bbmTn_b2 bbmTp_b2 bbmSp_b2 := by decide

/-- Branch `b2`. -/
theorem bbm_fcv_b2 {F : S0xFac 9 s0x_S24 x}
    (hdp : 0 < ⟪F.N 0, bbm_n x 0 6 1⟫ * ⟪F.N 5, bbm_n x 0 6 1⟫)
    (hn1 : ⟪F.N 7, bbm_n x 0 6 1⟫ < 0)
    (hp1 : 0 < ⟪F.N 5, bbm_n x 0 6 1⟫)
    (hn2 : ⟪F.N 6, bbm_n x 0 6 1⟫ < 0)
    (hp2 : 0 < ⟪F.N 2, bbm_n x 0 6 1⟫)
    (hn3 : ⟪F.N 3, bbm_n x 0 6 1⟫ < 0)
    (hp3 : 0 < ⟪F.N 2, bbm_n x 0 6 1⟫)
    (hl0 : ⟪x 5, bbm_n x 0 6 1⟫ < ⟪x 0, bbm_n x 0 6 1⟫)
    (he0 : ⟪x 2, bbm_n x 0 6 1⟫ ≠ ⟪x 0, bbm_n x 0 6 1⟫)
    (he1 : ⟪x 2, bbm_n x 0 6 1⟫ ≠ ⟪x 5, bbm_n x 0 6 1⟫)
    (hf0 : F.f 1 (x 2) ≠ F.f 1 (x 5)) :
    FaceChordView F 1 := by
  have hC := bbm_core F (T := 1) (FA := 0) (FB := 5) (A := 0) (B := 6) (M := 1) (by decide) hdp
  have hee : 0 < ⟪x 6 - x 0, x 6 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have zBA := bbm_zBA hC
  have r0 : bbmRim_b2 0 = 0 := rfl
  have r1 : bbmRim_b2 1 = 6 := rfl
  have r2 : bbmRim_b2 2 = 2 := rfl
  have r3 : bbmRim_b2 3 = 5 := rfl
  refine bbm_slide (k := 4) (by norm_num) hC (1 : ℝ) (by norm_num) bbmRim_b2 bbmTn_b2 bbmTp_b2 bbmSp_b2
    bbm_cert_b2 r0 r1 ⟨2, by decide⟩ ?_ ?_ ?_ ?_
  · intro i j hij hp
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hij | exact absurd (by decide) hp | (simp only [r0, r1, r2, r3, zBA]; first | exact hl0.ne | exact hl0.ne' | exact he0 | exact he0.symm | exact he1 | exact he1.symm)
  · intro i j hij hi hj
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | (exfalso; revert hi hj; simp only [r0, r1, r2, r3]; decide)
      | (simp only [r2, r3]; first | exact hf0 | exact hf0.symm)
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hn1, hp1⟩
    · exact ⟨hn2, hp2⟩
    · exact ⟨hn3, hp3⟩
  · have hneB : ⟪x 2, bbm_n x 0 6 1⟫ ≠ ⟪x 6, bbm_n x 0 6 1⟫ := by rw [zBA]; exact he0
    filter_upwards [self_mem_nhdsWithin,
      off03_ev_cmp _ ((1 : ℝ) • (x 6 - x 0)) _ _ hneB,
      off03_ev_cmp _ ((1 : ℝ) • (x 6 - x 0)) _ _ he1,
      r25z_ev_lt (w := (1 : ℝ) • (x 6 - x 0)) hl0]
      with t ht c0 c1 c2
    have hd := bbm_dep hC t (1 : ℝ)
    have htp : 0 < t * ⟪x 6 - x 0, x 6 - x 0⟫ := mul_pos ht hee
    refine Or.inl (off03_su4 _ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3] <;>
      first
      | (intro h; linarith)
      | (rcases c0 with ⟨-, c0⟩ | ⟨-, c0⟩ <;> rcases c1 with ⟨-, c1⟩ | ⟨-, c1⟩ <;> (intro h; linarith))
/-- The letters of branch `b2` (facet 1, chord 06, rim 0625, slide sign 1). -/
def BBMLet_b2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
    0 < ⟪F.N 0, bbm_n x 0 6 1⟫ * ⟪F.N 5, bbm_n x 0 6 1⟫ ∧
    ⟪F.N 7, bbm_n x 0 6 1⟫ < 0 ∧
    0 < ⟪F.N 5, bbm_n x 0 6 1⟫ ∧
    ⟪F.N 6, bbm_n x 0 6 1⟫ < 0 ∧
    0 < ⟪F.N 2, bbm_n x 0 6 1⟫ ∧
    ⟪F.N 3, bbm_n x 0 6 1⟫ < 0 ∧
    0 < ⟪F.N 2, bbm_n x 0 6 1⟫ ∧
    ⟪x 5, bbm_n x 0 6 1⟫ < ⟪x 0, bbm_n x 0 6 1⟫ ∧
    ⟪x 2, bbm_n x 0 6 1⟫ ≠ ⟪x 0, bbm_n x 0 6 1⟫ ∧
    ⟪x 2, bbm_n x 0 6 1⟫ ≠ ⟪x 5, bbm_n x 0 6 1⟫ ∧
    F.f 1 (x 2) ≠ F.f 1 (x 5)

theorem bbm_fcv_of_let_b2 (F : S0xFac 9 s0x_S24 x) (hL : BBMLet_b2 F) : FaceChordView F 1 := by
  obtain ⟨hdp, hn1, hp1, hn2, hp2, hn3, hp3, hl0, he0, he1, hf0⟩ := hL
  exact bbm_fcv_b2 hdp hn1 hp1 hn2 hp2 hn3 hp3 hl0 he0 he1 hf0


/-! ## Branch b3: facet 0, chord 02, rim 0 2 3 4 -/

def bbmRim_b3 : ZMod 4 → Fin 7 := ![0, 2, 3, 4]

def bbmTn_b3 : ZMod 4 → Fin 9 := ![2, 6, 3, 3]

def bbmTp_b3 : ZMod 4 → Fin 9 := ![2, 7, 8, 4]

def bbmSp_b3 : ZMod 4 → Fin 9 := ![3, 0, 6, 8]

set_option synthInstance.maxSize 1024 in
theorem bbm_cert_b3 : Minimality.T24.Mer.RimCert 0 bbmRim_b3 0 bbmTn_b3 bbmTp_b3 bbmSp_b3 := by decide

/-- Branch `b3`. -/
theorem bbm_fcv_b3 {F : S0xFac 9 s0x_S24 x}
    (hdp : 0 < ⟪F.N 1, bbm_n x 0 2 1⟫ * ⟪F.N 5, bbm_n x 0 2 1⟫)
    (hn1 : ⟪F.N 6, bbm_n x 0 2 1⟫ < 0)
    (hp1 : 0 < ⟪F.N 7, bbm_n x 0 2 1⟫)
    (hn2 : ⟪F.N 3, bbm_n x 0 2 1⟫ < 0)
    (hp2 : 0 < ⟪F.N 8, bbm_n x 0 2 1⟫)
    (hn3 : ⟪F.N 3, bbm_n x 0 2 1⟫ < 0)
    (hp3 : 0 < ⟪F.N 4, bbm_n x 0 2 1⟫)
    (hl0 : ⟪x 0, bbm_n x 0 2 1⟫ < ⟪x 4, bbm_n x 0 2 1⟫)
    (he0 : ⟪x 3, bbm_n x 0 2 1⟫ ≠ ⟪x 0, bbm_n x 0 2 1⟫)
    (he1 : ⟪x 3, bbm_n x 0 2 1⟫ ≠ ⟪x 4, bbm_n x 0 2 1⟫)
    (hf0 : F.f 0 (x 3) ≠ F.f 0 (x 4)) :
    FaceChordView F 0 := by
  have hC := bbm_core F (T := 0) (FA := 1) (FB := 5) (A := 0) (B := 2) (M := 1) (by decide) hdp
  have hee : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have zBA := bbm_zBA hC
  have r0 : bbmRim_b3 0 = 0 := rfl
  have r1 : bbmRim_b3 1 = 2 := rfl
  have r2 : bbmRim_b3 2 = 3 := rfl
  have r3 : bbmRim_b3 3 = 4 := rfl
  refine bbm_slide (k := 4) (by norm_num) hC (-1 : ℝ) (by norm_num) bbmRim_b3 bbmTn_b3 bbmTp_b3 bbmSp_b3
    bbm_cert_b3 r0 r1 ⟨2, by decide⟩ ?_ ?_ ?_ ?_
  · intro i j hij hp
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hij | exact absurd (by decide) hp | (simp only [r0, r1, r2, r3, zBA]; first | exact hl0.ne | exact hl0.ne' | exact he0 | exact he0.symm | exact he1 | exact he1.symm)
  · intro i j hij hi hj
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | (exfalso; revert hi hj; simp only [r0, r1, r2, r3]; decide)
      | (simp only [r2, r3]; first | exact hf0 | exact hf0.symm)
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hn1, hp1⟩
    · exact ⟨hn2, hp2⟩
    · exact ⟨hn3, hp3⟩
  · have hneB : ⟪x 3, bbm_n x 0 2 1⟫ ≠ ⟪x 2, bbm_n x 0 2 1⟫ := by rw [zBA]; exact he0
    filter_upwards [self_mem_nhdsWithin,
      off03_ev_cmp _ ((-1 : ℝ) • (x 2 - x 0)) _ _ hneB,
      off03_ev_cmp _ ((-1 : ℝ) • (x 2 - x 0)) _ _ he1,
      r25z_ev_lt (w := (-1 : ℝ) • (x 2 - x 0)) hl0]
      with t ht c0 c1 c2
    have hd := bbm_dep hC t (-1 : ℝ)
    have htp : 0 < t * ⟪x 2 - x 0, x 2 - x 0⟫ := mul_pos ht hee
    refine Or.inl (off03_su4 _ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3] <;>
      first
      | (intro h; linarith)
      | (rcases c0 with ⟨-, c0⟩ | ⟨-, c0⟩ <;> rcases c1 with ⟨-, c1⟩ | ⟨-, c1⟩ <;> (intro h; linarith))
/-- The letters of branch `b3` (facet 0, chord 02, rim 0234, slide sign -1). -/
def BBMLet_b3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
    0 < ⟪F.N 1, bbm_n x 0 2 1⟫ * ⟪F.N 5, bbm_n x 0 2 1⟫ ∧
    ⟪F.N 6, bbm_n x 0 2 1⟫ < 0 ∧
    0 < ⟪F.N 7, bbm_n x 0 2 1⟫ ∧
    ⟪F.N 3, bbm_n x 0 2 1⟫ < 0 ∧
    0 < ⟪F.N 8, bbm_n x 0 2 1⟫ ∧
    ⟪F.N 3, bbm_n x 0 2 1⟫ < 0 ∧
    0 < ⟪F.N 4, bbm_n x 0 2 1⟫ ∧
    ⟪x 0, bbm_n x 0 2 1⟫ < ⟪x 4, bbm_n x 0 2 1⟫ ∧
    ⟪x 3, bbm_n x 0 2 1⟫ ≠ ⟪x 0, bbm_n x 0 2 1⟫ ∧
    ⟪x 3, bbm_n x 0 2 1⟫ ≠ ⟪x 4, bbm_n x 0 2 1⟫ ∧
    F.f 0 (x 3) ≠ F.f 0 (x 4)

theorem bbm_fcv_of_let_b3 (F : S0xFac 9 s0x_S24 x) (hL : BBMLet_b3 F) : FaceChordView F 0 := by
  obtain ⟨hdp, hn1, hp1, hn2, hp2, hn3, hp3, hl0, he0, he1, hf0⟩ := hL
  exact bbm_fcv_b3 hdp hn1 hp1 hn2 hp2 hn3 hp3 hl0 he0 he1 hf0


/-! ## Branch b4: facet 5, chord 16, rim 1 6 3 5 0 -/

def bbmRim_b4 : ZMod 5 → Fin 7 := ![1, 6, 3, 5, 0]

def bbmTn_b4 : ZMod 5 → Fin 9 := ![1, 8, 3, 3, 1]

def bbmTp_b4 : ZMod 5 → Fin 9 := ![1, 7, 6, 2, 0]

def bbmSp_b4 : ZMod 5 → Fin 9 := ![0, 1, 8, 6, 3]

set_option synthInstance.maxSize 1024 in
theorem bbm_cert_b4 : Minimality.T24.Mer.RimCert 5 bbmRim_b4 0 bbmTn_b4 bbmTp_b4 bbmSp_b4 := by decide

/-- Branch `b4`. -/
theorem bbm_fcv_b4 {F : S0xFac 9 s0x_S24 x}
    (hdp : 0 < ⟪F.N 0, bbm_n x 1 6 2⟫ * ⟪F.N 7, bbm_n x 1 6 2⟫)
    (hn1 : ⟪F.N 8, bbm_n x 1 6 2⟫ < 0)
    (hp1 : 0 < ⟪F.N 7, bbm_n x 1 6 2⟫)
    (hn2 : ⟪F.N 3, bbm_n x 1 6 2⟫ < 0)
    (hp2 : 0 < ⟪F.N 6, bbm_n x 1 6 2⟫)
    (hn3 : ⟪F.N 3, bbm_n x 1 6 2⟫ < 0)
    (hp3 : 0 < ⟪F.N 2, bbm_n x 1 6 2⟫)
    (hn4 : ⟪F.N 1, bbm_n x 1 6 2⟫ < 0)
    (hp4 : 0 < ⟪F.N 0, bbm_n x 1 6 2⟫)
    (hc0 : ⟪x 0, bbm_n x 1 6 2⟫ < ⟪x 1, bbm_n x 1 6 2⟫)
    (hc1 : ⟪x 1, bbm_n x 1 6 2⟫ < ⟪x 3, bbm_n x 1 6 2⟫)
    (hc2 : ⟪x 3, bbm_n x 1 6 2⟫ < ⟪x 5, bbm_n x 1 6 2⟫)
    (hf0 : F.f 5 (x 3) ≠ F.f 5 (x 5))
    (hf1 : F.f 5 (x 3) ≠ F.f 5 (x 0))
    (hf2 : F.f 5 (x 5) ≠ F.f 5 (x 0)) :
    FaceChordView F 5 := by
  have hC := bbm_core F (T := 5) (FA := 0) (FB := 7) (A := 1) (B := 6) (M := 2) (by decide) hdp
  have hee : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have zBA := bbm_zBA hC
  have r0 : bbmRim_b4 0 = 1 := rfl
  have r1 : bbmRim_b4 1 = 6 := rfl
  have r2 : bbmRim_b4 2 = 3 := rfl
  have r3 : bbmRim_b4 3 = 5 := rfl
  have r4 : bbmRim_b4 4 = 0 := rfl
  have hp_0 : ⟪x 0, bbm_n x 1 6 2⟫ < ⟪x 1, bbm_n x 1 6 2⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_1 : ⟪x 0, bbm_n x 1 6 2⟫ < ⟪x 6, bbm_n x 1 6 2⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_2 : ⟪x 0, bbm_n x 1 6 2⟫ < ⟪x 3, bbm_n x 1 6 2⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_3 : ⟪x 0, bbm_n x 1 6 2⟫ < ⟪x 5, bbm_n x 1 6 2⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_4 : ⟪x 1, bbm_n x 1 6 2⟫ < ⟪x 3, bbm_n x 1 6 2⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_5 : ⟪x 6, bbm_n x 1 6 2⟫ < ⟪x 3, bbm_n x 1 6 2⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_6 : ⟪x 1, bbm_n x 1 6 2⟫ < ⟪x 5, bbm_n x 1 6 2⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_7 : ⟪x 6, bbm_n x 1 6 2⟫ < ⟪x 5, bbm_n x 1 6 2⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_8 : ⟪x 3, bbm_n x 1 6 2⟫ < ⟪x 5, bbm_n x 1 6 2⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  refine bbm_slide (k := 5) (by norm_num) hC (1 : ℝ) (by norm_num) bbmRim_b4 bbmTn_b4 bbmTp_b4 bbmSp_b4
    bbm_cert_b4 r0 r1 ⟨2, by decide⟩ ?_ ?_ ?_ ?_
  · intro i j hij hp
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;> rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hij | exact absurd (by decide) hp | (simp only [r0, r1, r2, r3, r4]; intro h; linarith)
  · intro i j hij hi hj
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;> rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | (exfalso; revert hi hj; simp only [r0, r1, r2, r3, r4]; decide)
      | (simp only [r2, r3, r4]; first | exact hf0 | exact hf0.symm | exact hf1 | exact hf1.symm | exact hf2 | exact hf2.symm)
  · intro i hi
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hn1, hp1⟩
    · exact ⟨hn2, hp2⟩
    · exact ⟨hn3, hp3⟩
    · exact ⟨hn4, hp4⟩
  · filter_upwards [self_mem_nhdsWithin,
      r25z_ev_lt (w := (1 : ℝ) • (x 6 - x 1)) hp_0,
      r25z_ev_lt (w := (1 : ℝ) • (x 6 - x 1)) hp_1,
      r25z_ev_lt (w := (1 : ℝ) • (x 6 - x 1)) hp_2,
      r25z_ev_lt (w := (1 : ℝ) • (x 6 - x 1)) hp_3,
      r25z_ev_lt (w := (1 : ℝ) • (x 6 - x 1)) hp_4,
      r25z_ev_lt (w := (1 : ℝ) • (x 6 - x 1)) hp_5,
      r25z_ev_lt (w := (1 : ℝ) • (x 6 - x 1)) hp_6,
      r25z_ev_lt (w := (1 : ℝ) • (x 6 - x 1)) hp_7,
      r25z_ev_lt (w := (1 : ℝ) • (x 6 - x 1)) hp_8]
      with t ht c0 c1 c2 c3 c4 c5 c6 c7 c8
    have hd := bbm_dep hC t (1 : ℝ)
    have htp : 0 < t * ⟪x 6 - x 1, x 6 - x 1⟫ := mul_pos ht hee
    refine Or.inl (off03_su5 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3, r4] <;>
      (intro h; linarith)
/-- The letters of branch `b4` (facet 5, chord 16, rim 16350, slide sign 1). -/
def BBMLet_b4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
    0 < ⟪F.N 0, bbm_n x 1 6 2⟫ * ⟪F.N 7, bbm_n x 1 6 2⟫ ∧
    ⟪F.N 8, bbm_n x 1 6 2⟫ < 0 ∧
    0 < ⟪F.N 7, bbm_n x 1 6 2⟫ ∧
    ⟪F.N 3, bbm_n x 1 6 2⟫ < 0 ∧
    0 < ⟪F.N 6, bbm_n x 1 6 2⟫ ∧
    ⟪F.N 3, bbm_n x 1 6 2⟫ < 0 ∧
    0 < ⟪F.N 2, bbm_n x 1 6 2⟫ ∧
    ⟪F.N 1, bbm_n x 1 6 2⟫ < 0 ∧
    0 < ⟪F.N 0, bbm_n x 1 6 2⟫ ∧
    ⟪x 0, bbm_n x 1 6 2⟫ < ⟪x 1, bbm_n x 1 6 2⟫ ∧
    ⟪x 1, bbm_n x 1 6 2⟫ < ⟪x 3, bbm_n x 1 6 2⟫ ∧
    ⟪x 3, bbm_n x 1 6 2⟫ < ⟪x 5, bbm_n x 1 6 2⟫ ∧
    F.f 5 (x 3) ≠ F.f 5 (x 5) ∧
    F.f 5 (x 3) ≠ F.f 5 (x 0) ∧
    F.f 5 (x 5) ≠ F.f 5 (x 0)

theorem bbm_fcv_of_let_b4 (F : S0xFac 9 s0x_S24 x) (hL : BBMLet_b4 F) : FaceChordView F 5 := by
  obtain ⟨hdp, hn1, hp1, hn2, hp2, hn3, hp3, hn4, hp4, hc0, hc1, hc2, hf0, hf1, hf2⟩ := hL
  exact bbm_fcv_b4 hdp hn1 hp1 hn2 hp2 hn3 hp3 hn4 hp4 hc0 hc1 hc2 hf0 hf1 hf2


/-! ## Branch b5: facet 5, chord 12, rim 1 2 3 4 0 -/

def bbmRim_b5 : ZMod 5 → Fin 7 := ![1, 2, 3, 4, 0]

def bbmTn_b5 : ZMod 5 → Fin 9 := ![0, 6, 3, 3, 0]

def bbmTp_b5 : ZMod 5 → Fin 9 := ![0, 7, 8, 4, 1]

def bbmSp_b5 : ZMod 5 → Fin 9 := ![1, 0, 6, 8, 2]

set_option synthInstance.maxSize 1024 in
theorem bbm_cert_b5 : Minimality.T24.Mer.RimCert 5 bbmRim_b5 0 bbmTn_b5 bbmTp_b5 bbmSp_b5 := by decide

/-- Branch `b5`. -/
theorem bbm_fcv_b5 {F : S0xFac 9 s0x_S24 x}
    (hdp : 0 < ⟪F.N 1, bbm_n x 1 2 6⟫ * ⟪F.N 7, bbm_n x 1 2 6⟫)
    (hn1 : ⟪F.N 6, bbm_n x 1 2 6⟫ < 0)
    (hp1 : 0 < ⟪F.N 7, bbm_n x 1 2 6⟫)
    (hn2 : ⟪F.N 3, bbm_n x 1 2 6⟫ < 0)
    (hp2 : 0 < ⟪F.N 8, bbm_n x 1 2 6⟫)
    (hn3 : ⟪F.N 3, bbm_n x 1 2 6⟫ < 0)
    (hp3 : 0 < ⟪F.N 4, bbm_n x 1 2 6⟫)
    (hn4 : ⟪F.N 0, bbm_n x 1 2 6⟫ < 0)
    (hp4 : 0 < ⟪F.N 1, bbm_n x 1 2 6⟫)
    (hc0 : ⟪x 0, bbm_n x 1 2 6⟫ < ⟪x 1, bbm_n x 1 2 6⟫)
    (hc1 : ⟪x 1, bbm_n x 1 2 6⟫ < ⟪x 3, bbm_n x 1 2 6⟫)
    (hc2 : ⟪x 3, bbm_n x 1 2 6⟫ < ⟪x 4, bbm_n x 1 2 6⟫)
    (hf0 : F.f 5 (x 3) ≠ F.f 5 (x 4))
    (hf1 : F.f 5 (x 3) ≠ F.f 5 (x 0))
    (hf2 : F.f 5 (x 4) ≠ F.f 5 (x 0)) :
    FaceChordView F 5 := by
  have hC := bbm_core F (T := 5) (FA := 1) (FB := 7) (A := 1) (B := 2) (M := 6) (by decide) hdp
  have hee : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have zBA := bbm_zBA hC
  have r0 : bbmRim_b5 0 = 1 := rfl
  have r1 : bbmRim_b5 1 = 2 := rfl
  have r2 : bbmRim_b5 2 = 3 := rfl
  have r3 : bbmRim_b5 3 = 4 := rfl
  have r4 : bbmRim_b5 4 = 0 := rfl
  have hp_0 : ⟪x 0, bbm_n x 1 2 6⟫ < ⟪x 1, bbm_n x 1 2 6⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_1 : ⟪x 0, bbm_n x 1 2 6⟫ < ⟪x 2, bbm_n x 1 2 6⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_2 : ⟪x 0, bbm_n x 1 2 6⟫ < ⟪x 3, bbm_n x 1 2 6⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_3 : ⟪x 0, bbm_n x 1 2 6⟫ < ⟪x 4, bbm_n x 1 2 6⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_4 : ⟪x 1, bbm_n x 1 2 6⟫ < ⟪x 3, bbm_n x 1 2 6⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_5 : ⟪x 2, bbm_n x 1 2 6⟫ < ⟪x 3, bbm_n x 1 2 6⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_6 : ⟪x 1, bbm_n x 1 2 6⟫ < ⟪x 4, bbm_n x 1 2 6⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_7 : ⟪x 2, bbm_n x 1 2 6⟫ < ⟪x 4, bbm_n x 1 2 6⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_8 : ⟪x 3, bbm_n x 1 2 6⟫ < ⟪x 4, bbm_n x 1 2 6⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  refine bbm_slide (k := 5) (by norm_num) hC (1 : ℝ) (by norm_num) bbmRim_b5 bbmTn_b5 bbmTp_b5 bbmSp_b5
    bbm_cert_b5 r0 r1 ⟨2, by decide⟩ ?_ ?_ ?_ ?_
  · intro i j hij hp
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;> rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hij | exact absurd (by decide) hp | (simp only [r0, r1, r2, r3, r4]; intro h; linarith)
  · intro i j hij hi hj
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;> rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | (exfalso; revert hi hj; simp only [r0, r1, r2, r3, r4]; decide)
      | (simp only [r2, r3, r4]; first | exact hf0 | exact hf0.symm | exact hf1 | exact hf1.symm | exact hf2 | exact hf2.symm)
  · intro i hi
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hn1, hp1⟩
    · exact ⟨hn2, hp2⟩
    · exact ⟨hn3, hp3⟩
    · exact ⟨hn4, hp4⟩
  · filter_upwards [self_mem_nhdsWithin,
      r25z_ev_lt (w := (1 : ℝ) • (x 2 - x 1)) hp_0,
      r25z_ev_lt (w := (1 : ℝ) • (x 2 - x 1)) hp_1,
      r25z_ev_lt (w := (1 : ℝ) • (x 2 - x 1)) hp_2,
      r25z_ev_lt (w := (1 : ℝ) • (x 2 - x 1)) hp_3,
      r25z_ev_lt (w := (1 : ℝ) • (x 2 - x 1)) hp_4,
      r25z_ev_lt (w := (1 : ℝ) • (x 2 - x 1)) hp_5,
      r25z_ev_lt (w := (1 : ℝ) • (x 2 - x 1)) hp_6,
      r25z_ev_lt (w := (1 : ℝ) • (x 2 - x 1)) hp_7,
      r25z_ev_lt (w := (1 : ℝ) • (x 2 - x 1)) hp_8]
      with t ht c0 c1 c2 c3 c4 c5 c6 c7 c8
    have hd := bbm_dep hC t (1 : ℝ)
    have htp : 0 < t * ⟪x 2 - x 1, x 2 - x 1⟫ := mul_pos ht hee
    refine Or.inl (off03_su5 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3, r4] <;>
      (intro h; linarith)
/-- The letters of branch `b5` (facet 5, chord 12, rim 12340, slide sign 1). -/
def BBMLet_b5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
    0 < ⟪F.N 1, bbm_n x 1 2 6⟫ * ⟪F.N 7, bbm_n x 1 2 6⟫ ∧
    ⟪F.N 6, bbm_n x 1 2 6⟫ < 0 ∧
    0 < ⟪F.N 7, bbm_n x 1 2 6⟫ ∧
    ⟪F.N 3, bbm_n x 1 2 6⟫ < 0 ∧
    0 < ⟪F.N 8, bbm_n x 1 2 6⟫ ∧
    ⟪F.N 3, bbm_n x 1 2 6⟫ < 0 ∧
    0 < ⟪F.N 4, bbm_n x 1 2 6⟫ ∧
    ⟪F.N 0, bbm_n x 1 2 6⟫ < 0 ∧
    0 < ⟪F.N 1, bbm_n x 1 2 6⟫ ∧
    ⟪x 0, bbm_n x 1 2 6⟫ < ⟪x 1, bbm_n x 1 2 6⟫ ∧
    ⟪x 1, bbm_n x 1 2 6⟫ < ⟪x 3, bbm_n x 1 2 6⟫ ∧
    ⟪x 3, bbm_n x 1 2 6⟫ < ⟪x 4, bbm_n x 1 2 6⟫ ∧
    F.f 5 (x 3) ≠ F.f 5 (x 4) ∧
    F.f 5 (x 3) ≠ F.f 5 (x 0) ∧
    F.f 5 (x 4) ≠ F.f 5 (x 0)

theorem bbm_fcv_of_let_b5 (F : S0xFac 9 s0x_S24 x) (hL : BBMLet_b5 F) : FaceChordView F 5 := by
  obtain ⟨hdp, hn1, hp1, hn2, hp2, hn3, hp3, hn4, hp4, hc0, hc1, hc2, hf0, hf1, hf2⟩ := hL
  exact bbm_fcv_b5 hdp hn1 hp1 hn2 hp2 hn3 hp3 hn4 hp4 hc0 hc1 hc2 hf0 hf1 hf2


/-! ## Branch b6: facet 6, chord 23, rim 2 3 4 0 1 -/

def bbmRim_b6 : ZMod 5 → Fin 7 := ![2, 3, 4, 0, 1]

def bbmTn_b6 : ZMod 5 → Fin 9 := ![7, 8, 4, 1, 5]

def bbmTp_b6 : ZMod 5 → Fin 9 := ![7, 3, 3, 0, 0]

def bbmSp_b6 : ZMod 5 → Fin 9 := ![0, 6, 8, 2, 1]

set_option synthInstance.maxSize 1024 in
theorem bbm_cert_b6 : Minimality.T24.Mer.RimCert 6 bbmRim_b6 0 bbmTn_b6 bbmTp_b6 bbmSp_b6 := by decide

/-- Branch `b6`. -/
theorem bbm_fcv_b6 {F : S0xFac 9 s0x_S24 x}
    (hdp : 0 < ⟪F.N 2, bbm_n x 2 3 5⟫ * ⟪F.N 3, bbm_n x 2 3 5⟫)
    (hn1 : ⟪F.N 8, bbm_n x 2 3 5⟫ < 0)
    (hp1 : 0 < ⟪F.N 3, bbm_n x 2 3 5⟫)
    (hn2 : ⟪F.N 4, bbm_n x 2 3 5⟫ < 0)
    (hp2 : 0 < ⟪F.N 3, bbm_n x 2 3 5⟫)
    (hn3 : ⟪F.N 1, bbm_n x 2 3 5⟫ < 0)
    (hp3 : 0 < ⟪F.N 0, bbm_n x 2 3 5⟫)
    (hn4 : ⟪F.N 5, bbm_n x 2 3 5⟫ < 0)
    (hp4 : 0 < ⟪F.N 0, bbm_n x 2 3 5⟫)
    (hc0 : ⟪x 4, bbm_n x 2 3 5⟫ < ⟪x 2, bbm_n x 2 3 5⟫)
    (hc1 : ⟪x 2, bbm_n x 2 3 5⟫ < ⟪x 1, bbm_n x 2 3 5⟫)
    (hc2 : ⟪x 1, bbm_n x 2 3 5⟫ < ⟪x 0, bbm_n x 2 3 5⟫)
    (hf0 : F.f 6 (x 4) ≠ F.f 6 (x 0))
    (hf1 : F.f 6 (x 4) ≠ F.f 6 (x 1))
    (hf2 : F.f 6 (x 0) ≠ F.f 6 (x 1)) :
    FaceChordView F 6 := by
  have hC := bbm_core F (T := 6) (FA := 2) (FB := 3) (A := 2) (B := 3) (M := 5) (by decide) hdp
  have hee : 0 < ⟪x 3 - x 2, x 3 - x 2⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have zBA := bbm_zBA hC
  have r0 : bbmRim_b6 0 = 2 := rfl
  have r1 : bbmRim_b6 1 = 3 := rfl
  have r2 : bbmRim_b6 2 = 4 := rfl
  have r3 : bbmRim_b6 3 = 0 := rfl
  have r4 : bbmRim_b6 4 = 1 := rfl
  have hp_0 : ⟪x 4, bbm_n x 2 3 5⟫ < ⟪x 2, bbm_n x 2 3 5⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_1 : ⟪x 4, bbm_n x 2 3 5⟫ < ⟪x 3, bbm_n x 2 3 5⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_2 : ⟪x 4, bbm_n x 2 3 5⟫ < ⟪x 1, bbm_n x 2 3 5⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_3 : ⟪x 4, bbm_n x 2 3 5⟫ < ⟪x 0, bbm_n x 2 3 5⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_4 : ⟪x 2, bbm_n x 2 3 5⟫ < ⟪x 1, bbm_n x 2 3 5⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_5 : ⟪x 3, bbm_n x 2 3 5⟫ < ⟪x 1, bbm_n x 2 3 5⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_6 : ⟪x 2, bbm_n x 2 3 5⟫ < ⟪x 0, bbm_n x 2 3 5⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_7 : ⟪x 3, bbm_n x 2 3 5⟫ < ⟪x 0, bbm_n x 2 3 5⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  have hp_8 : ⟪x 1, bbm_n x 2 3 5⟫ < ⟪x 0, bbm_n x 2 3 5⟫ := by have := zBA; linarith [hc0, hc1, hc2]
  refine bbm_slide (k := 5) (by norm_num) hC (-1 : ℝ) (by norm_num) bbmRim_b6 bbmTn_b6 bbmTp_b6 bbmSp_b6
    bbm_cert_b6 r0 r1 ⟨2, by decide⟩ ?_ ?_ ?_ ?_
  · intro i j hij hp
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;> rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hij | exact absurd (by decide) hp | (simp only [r0, r1, r2, r3, r4]; intro h; linarith)
  · intro i j hij hi hj
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;> rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | (exfalso; revert hi hj; simp only [r0, r1, r2, r3, r4]; decide)
      | (simp only [r2, r3, r4]; first | exact hf0 | exact hf0.symm | exact hf1 | exact hf1.symm | exact hf2 | exact hf2.symm)
  · intro i hi
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hn1, hp1⟩
    · exact ⟨hn2, hp2⟩
    · exact ⟨hn3, hp3⟩
    · exact ⟨hn4, hp4⟩
  · filter_upwards [self_mem_nhdsWithin,
      r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 2)) hp_0,
      r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 2)) hp_1,
      r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 2)) hp_2,
      r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 2)) hp_3,
      r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 2)) hp_4,
      r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 2)) hp_5,
      r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 2)) hp_6,
      r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 2)) hp_7,
      r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 2)) hp_8]
      with t ht c0 c1 c2 c3 c4 c5 c6 c7 c8
    have hd := bbm_dep hC t (-1 : ℝ)
    have htp : 0 < t * ⟪x 3 - x 2, x 3 - x 2⟫ := mul_pos ht hee
    refine Or.inl (off03_su5 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3, r4] <;>
      (intro h; linarith)
/-- The letters of branch `b6` (facet 6, chord 23, rim 23401, slide sign -1). -/
def BBMLet_b6 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
    0 < ⟪F.N 2, bbm_n x 2 3 5⟫ * ⟪F.N 3, bbm_n x 2 3 5⟫ ∧
    ⟪F.N 8, bbm_n x 2 3 5⟫ < 0 ∧
    0 < ⟪F.N 3, bbm_n x 2 3 5⟫ ∧
    ⟪F.N 4, bbm_n x 2 3 5⟫ < 0 ∧
    0 < ⟪F.N 3, bbm_n x 2 3 5⟫ ∧
    ⟪F.N 1, bbm_n x 2 3 5⟫ < 0 ∧
    0 < ⟪F.N 0, bbm_n x 2 3 5⟫ ∧
    ⟪F.N 5, bbm_n x 2 3 5⟫ < 0 ∧
    0 < ⟪F.N 0, bbm_n x 2 3 5⟫ ∧
    ⟪x 4, bbm_n x 2 3 5⟫ < ⟪x 2, bbm_n x 2 3 5⟫ ∧
    ⟪x 2, bbm_n x 2 3 5⟫ < ⟪x 1, bbm_n x 2 3 5⟫ ∧
    ⟪x 1, bbm_n x 2 3 5⟫ < ⟪x 0, bbm_n x 2 3 5⟫ ∧
    F.f 6 (x 4) ≠ F.f 6 (x 0) ∧
    F.f 6 (x 4) ≠ F.f 6 (x 1) ∧
    F.f 6 (x 0) ≠ F.f 6 (x 1)

theorem bbm_fcv_of_let_b6 (F : S0xFac 9 s0x_S24 x) (hL : BBMLet_b6 F) : FaceChordView F 6 := by
  obtain ⟨hdp, hn1, hp1, hn2, hp2, hn3, hp3, hn4, hp4, hc0, hc1, hc2, hf0, hf1, hf2⟩ := hL
  exact bbm_fcv_b6 hdp hn1 hp1 hn2 hp2 hn3 hp3 hn4 hp4 hc0 hc1 hc2 hf0 hf1 hf2

/-! ## The union, the cut -/

/-- The union of the six branch letters (R25bb ∩ M, job OFFBBM). -/
def BBMLet {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
    BBMLet_b1 F ∨
    BBMLet_b2 F ∨
    BBMLet_b3 F ∨
    BBMLet_b4 F ∨
    BBMLet_b5 F ∨
    BBMLet_b6 F

/-- [PROVED] `BBMLet` gives a face chord. -/
theorem bbm_anyFaceChord (F : S0xFac 9 s0x_S24 x) (hL : BBMLet F) : Gen.AnyFaceChord F := by
  rcases hL with hL | hL | hL | hL | hL | hL
  · exact ⟨0, bbm_fcv_of_let_b1 F hL⟩
  · exact ⟨1, bbm_fcv_of_let_b2 F hL⟩
  · exact ⟨0, bbm_fcv_of_let_b3 F hL⟩
  · exact ⟨5, bbm_fcv_of_let_b4 F hL⟩
  · exact ⟨5, bbm_fcv_of_let_b5 F hL⟩
  · exact ⟨6, bbm_fcv_of_let_b6 F hL⟩

/-- **`BBMCut`**: the six branch letters fail. -/
def BBMCut {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop := ¬ BBMLet F

/-- [PROVED] **On the hole, `BBMCut` holds on both sides** (`F` and `sym24 F`). -/
theorem bbmCut_of_hole {F : S0xFac 9 s0x_S24 x} (hF : Minimality.T24.Stmt.HoleFull x F) :
    BBMCut F ∧ BBMCut (Sym.sym24 F) := by
  have hA : ¬ Gen.AnyFaceChord F := hF.1.2.2.1
  refine ⟨fun hL => hA (bbm_anyFaceChord F hL), ?_⟩
  intro hL
  obtain ⟨T, hT⟩ := bbm_anyFaceChord _ hL
  exact hA ⟨_, faceChordView_sym F hT⟩
end Minimality.T24.OSpec
