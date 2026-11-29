module

public import Minimality.Type24OffOB1Off03

/-!
# Type 24 off-`OB1`: the chord-`02` slide of `025` (job OFFM025B)

nopert229 notes/RESMAP-OFFOB1.md, sections OFFM025 and OFFM025B.

The base view `n02 = |x2 - x0|^2 (x5 - x0) - <x5 - x0, x2 - x0> (x2 - x0)` is the in-plane perpendicular of the
chord `02` of the triangle `025`, pointing to `5`.  The split is by the signs of the facet letters at `n02`
(trichotomy, so a legitimate case split although the letters are metric).  Derived here: `025` level, `z2 = z0`,
`n02 != 0`, and `5` over the chord (from the two letters `0345`, `235` up).  Two rims are certified:
`0 2 6 4` (`126`, `046` down, `236`, `346` up) and `0 2 3 6` (`236`, `016` down, `235`, `346`, `046` up).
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

/-- The base view: the in-plane perpendicular of the chord `02` of `025`, pointing to `5`. -/
noncomputable def m025_n (x : Fin 7 → ℝ³) : ℝ³ :=
  ⟪x 2 - x 0, x 2 - x 0⟫ • (x 5 - x 0) - ⟪x 5 - x 0, x 2 - x 0⟫ • (x 2 - x 0)

structure M025Core {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop where
  perp2 : ⟪F.N 2, m025_n x⟫ = 0
  D0 : ⟪x 2 - x 0, m025_n x⟫ = 0
  n_ne : m025_n x ≠ 0
  d3 : 0 < ⟪F.N 3, m025_n x⟫
  d6 : 0 < ⟪F.N 6, m025_n x⟫

theorem m025_core (F : S0xFac 9 s0x_S24 x) (d3 : 0 < ⟪F.N 3, m025_n x⟫) (d6 : 0 < ⟪F.N 6, m025_n x⟫) :
    M025Core F := by
  refine ⟨?_, ?_, ?_, d3, d6⟩
  · have h2 : ⟪F.N 2, x 2 - x 0⟫ = 0 := by
      rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide), sub_self]
    have h5 : ⟪F.N 2, x 5 - x 0⟫ = 0 := by
      rw [F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide), sub_self]
    unfold m025_n
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, h2, h5]; ring
  · unfold m025_n
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (x 5 - x 0) (x 2 - x 0)]
    ring
  · intro h0
    rw [h0, inner_zero_right] at d3
    exact lt_irrefl _ d3

theorem m025_dep {F : S0xFac 9 s0x_S24 x} (hC : M025Core F) (t σ : ℝ) :
    ⟪x 2, m025_n x + t • (σ • (x 2 - x 0))⟫ - ⟪x 0, m025_n x + t • (σ • (x 2 - x 0))⟫ =
      t * σ * ⟪x 2 - x 0, x 2 - x 0⟫ := by
  rw [← inner_sub_left, inner_add_right, hC.D0, real_inner_smul_right, real_inner_smul_right]; ring

theorem m025_z20 {F : S0xFac 9 s0x_S24 x} (hC : M025Core F) : ⟪x 2, m025_n x⟫ = ⟪x 0, m025_n x⟫ := by
  have := hC.D0
  rw [inner_sub_left] at this; linarith

/-- `5` lies over the chord `02` (`0345`, `235` up at the view). -/
theorem m025_mid {F : S0xFac 9 s0x_S24 x} (hC : M025Core F) (q : Fin 7) (hq : q ∈ s0x_S24 2)
    (hq0 : q ≠ 0) (hq2 : q ≠ 2) :
    ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧ x q = x 0 + s • (x 2 - x 0) + δ • m025_n x := by
  have hq' : q = 5 := by revert q; decide
  subst hq'
  exact (chord_middle_iff_facet_signs F (m025_n x) 2 3 6 0 2 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hC.perp2).2
    (mul_pos hC.d3 hC.d6)

/-- The far vertex of a rim off `025`: the one of least `f2`, from pairwise distinct `f2` letters. -/
theorem m025_far {k : ℕ} [NeZero k] (F : S0xFac 9 s0x_S24 x) (r : ZMod k → Fin 7) (a : ZMod k)
    (hr0 : r a = 0) (hr1 : r (a + 1) = 2)
    (hex : ∃ i, r i ∉ s0x_S24 2)
    (hf : ∀ i j : ZMod k, i ≠ j → r i ∉ s0x_S24 2 → r j ∉ s0x_S24 2 → F.f 2 (x (r i)) ≠ F.f 2 (x (r j)))
    (hoff : ∀ i, r i ∉ s0x_S24 2 → ⟪F.N 2, cross (x 2 - x 0) (x (r i) - x 0)⟫ ≠ 0) :
    ∃ w, r w ∉ s0x_S24 2 ∧
      (∀ m, m ≠ w → r m ∉ s0x_S24 2 → F.f 2 (x (r w)) < F.f 2 (x (r m))) ∧
      (⟪F.N 2, cross (x (r (a + 1)) - x (r a)) (x (r w) - x (r a))⟫ ≠ 0 ∨
        ⟪x (r w) - x (r a), x (r (a + 1)) - x (r a)⟫ < 0 ∨
        ⟪x (r w) - x (r (a + 1)), x (r a) - x (r (a + 1))⟫ < 0) := by
  classical
  obtain ⟨i0, hi0⟩ := hex
  have hne : ((Finset.univ : Finset (ZMod k)).filter (fun i => r i ∉ s0x_S24 2)).Nonempty :=
    ⟨i0, by simp [hi0]⟩
  obtain ⟨w, hwS, hmin⟩ := Finset.exists_min_image _ (fun i => F.f 2 (x (r i))) hne
  have hw : r w ∉ s0x_S24 2 := (Finset.mem_filter.mp hwS).2
  refine ⟨w, hw, ?_, Or.inl ?_⟩
  · intro m hm hmT
    have hle := hmin m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmT⟩)
    exact lt_of_le_of_ne hle (hf _ _ (fun h => hm h.symm) hw hmT)
  · rw [hr0, hr1]; exact hoff _ hw

/-- **The slide engine for the chord `02` at the base view.** -/
theorem m025_slide {k : ℕ} [NeZero k] (hk : 3 ≤ k) {F : S0xFac 9 s0x_S24 x} (hC : M025Core F)
    (σ : ℝ) (hσ : σ ≠ 0) (r : ZMod k → Fin 7) (tn tp sp : ZMod k → Fin 9)
    (hcert : Minimality.T24.Mer.RimCert 2 r 0 tn tp sp)
    (hr0 : r 0 = 0) (hr1 : r (0 + 1) = 2) (hex : ∃ i, r i ∉ s0x_S24 2)
    (hinj : ∀ i j : ZMod k, i ≠ j → ({i, j} : Finset (ZMod k)) ≠ {0, 0 + 1} →
      ⟪x (r i), m025_n x⟫ ≠ ⟪x (r j), m025_n x⟫)
    (hf : ∀ i j : ZMod k, i ≠ j → r i ∉ s0x_S24 2 → r j ∉ s0x_S24 2 → F.f 2 (x (r i)) ≠ F.f 2 (x (r j)))
    (hsg : ∀ i, i ≠ 0 → ⟪F.N (tn i), m025_n x⟫ < 0 ∧ 0 < ⟪F.N (tp i), m025_n x⟫)
    (hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), UniOrSep (fun i => x (r i)) (m025_n x + t • (σ • (x 2 - x 0)))) :
    FaceChordView F 2 := by
  have hz' : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      UniOrSep (fun i => x (r i)) (m025_n x + t • (σ • (x (r (0 + 1)) - x (r 0)))) := by
    rw [hr1, hr0]; exact hz
  refine r25z_faceChordView_slide_cr hk F 2 (m025_n x) σ r 0 tn tp sp hcert hC.perp2 hsg ?_ ?_ hinj hσ hz' ?_
  · rw [hr1, hr0]
    exact r25z_cross_ne hC.n_ne (ViewGen.sub_ne_zero_of_ne F (by decide))
      (by rw [real_inner_comm]; exact hC.D0)
  · intro q hq hqr
    rw [hr1, hr0]
    exact m025_mid hC q hq (fun h => hqr 0 (by rw [hr0]; exact h)) (fun h => hqr (0 + 1) (by rw [hr1]; exact h))
  · refine m025_far F r 0 hr0 hr1 hex hf ?_
    intro i hi
    refine r25z_det_ne (ViewGen.N_ne_zero F 2) (ViewGen.sub_ne_zero_of_ne F (by decide)) hC.n_ne
      (by rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide), sub_self]) hC.perp2 ?_ ?_
    · exact hC.D0
    · have hi0 : i ≠ 0 := fun h => hi (by rw [h, hr0]; decide)
      have hi1 : i ≠ 0 + 1 := fun h => hi (by rw [h, hr1]; decide)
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

/-! ## Rim `0 2 6 4` -/

def m025Rim264 : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
def m025Tn264 : ZMod 4 → Fin 9 := ![2, 5, 4, 4]
def m025Tp264 : ZMod 4 → Fin 9 := ![2, 7, 8, 3]
def m025Sp264 : ZMod 4 → Fin 9 := ![3, 0, 1, 8]

set_option synthInstance.maxSize 1024 in
theorem m025_cert264 : Minimality.T24.Mer.RimCert 2 m025Rim264 0 m025Tn264 m025Tp264 m025Sp264 := by decide

/-- **Rim `0 2 6 4`** (`126`, `046` down, `236`, `346` up, `0345` up): slide `σ = -1`. -/
theorem m025_fcv_264 {F : S0xFac 9 s0x_S24 x} (hC : M025Core F)
    (hN5 : ⟪F.N 5, m025_n x⟫ < 0) (hN7 : 0 < ⟪F.N 7, m025_n x⟫) (hN4 : ⟪F.N 4, m025_n x⟫ < 0)
    (hN8 : 0 < ⟪F.N 8, m025_n x⟫) (h04 : ⟪x 0, m025_n x⟫ < ⟪x 4, m025_n x⟫)
    (h60 : ⟪x 6, m025_n x⟫ ≠ ⟪x 0, m025_n x⟫) (h64 : ⟪x 6, m025_n x⟫ ≠ ⟪x 4, m025_n x⟫)
    (hf64 : F.f 2 (x 6) ≠ F.f 2 (x 4)) : FaceChordView F 2 := by
  have hee : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have z20 := m025_z20 hC
  have h62 : ⟪x 6, m025_n x⟫ ≠ ⟪x 2, m025_n x⟫ := by rw [z20]; exact h60
  have r0 : m025Rim264 0 = 0 := rfl
  have r1 : m025Rim264 1 = 2 := rfl
  have r2 : m025Rim264 2 = 6 := rfl
  have r3 : m025Rim264 3 = 4 := rfl
  refine m025_slide (k := 4) (by norm_num) hC (-1 : ℝ) (by norm_num) m025Rim264 m025Tn264 m025Tp264 m025Sp264
    m025_cert264 r0 r1 ⟨2, by decide⟩ ?_ ?_ ?_ ?_
  · intro i j hij hp
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd (by decide) hp
      | (simp only [r0, r1, r2, r3, z20]; first | exact h60 | exact h60.symm | exact h64 | exact h64.symm | exact h04.ne | exact h04.ne')
  · intro i j hij hi hj
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | (exfalso; revert hi hj; simp only [r0, r1, r2, r3]; decide)
      | (simp only [r2, r3]; first | exact hf64 | exact hf64.symm)
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hN5, hN7⟩
    · exact ⟨hN4, hN8⟩
    · exact ⟨hN4, hC.d3⟩
  · filter_upwards [self_mem_nhdsWithin,
      off03_ev_cmp _ ((-1 : ℝ) • (x 2 - x 0)) _ _ h62,
      off03_ev_cmp _ ((-1 : ℝ) • (x 2 - x 0)) _ _ h64,
      r25z_ev_lt (w := (-1 : ℝ) • (x 2 - x 0)) h04]
      with t ht c0 c1 c2
    have hd := m025_dep hC t (-1 : ℝ)
    have htp : 0 < t * ⟪x 2 - x 0, x 2 - x 0⟫ := mul_pos ht hee
    refine Or.inl (off03_su4 _ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3] <;>
      first
      | (intro h; linarith)
      | (rcases c0 with ⟨-, c0⟩ | ⟨-, c0⟩ <;> rcases c1 with ⟨-, c1⟩ | ⟨-, c1⟩ <;> (intro h; linarith))

/-! ## Rim `0 2 3 6` -/

def m025Rim236 : ZMod 4 → Fin 7 := ![0, 2, 3, 6]
def m025Tn236 : ZMod 4 → Fin 9 := ![2, 7, 7, 1]
def m025Tp236 : ZMod 4 → Fin 9 := ![2, 6, 8, 4]
def m025Sp236 : ZMod 4 → Fin 9 := ![3, 0, 3, 5]

set_option synthInstance.maxSize 1024 in
theorem m025_cert236 : Minimality.T24.Mer.RimCert 2 m025Rim236 0 m025Tn236 m025Tp236 m025Sp236 := by decide

/-- **Rim `0 2 3 6`** (`236`, `016` down, `235`, `346`, `046` up): slide `σ = -1`. -/
theorem m025_fcv_236 {F : S0xFac 9 s0x_S24 x} (hC : M025Core F)
    (hN7 : ⟪F.N 7, m025_n x⟫ < 0) (hN8 : 0 < ⟪F.N 8, m025_n x⟫) (hN1 : ⟪F.N 1, m025_n x⟫ < 0)
    (hN4 : 0 < ⟪F.N 4, m025_n x⟫) (h06 : ⟪x 0, m025_n x⟫ < ⟪x 6, m025_n x⟫)
    (h30 : ⟪x 3, m025_n x⟫ ≠ ⟪x 0, m025_n x⟫) (h36 : ⟪x 3, m025_n x⟫ ≠ ⟪x 6, m025_n x⟫)
    (hf36 : F.f 2 (x 3) ≠ F.f 2 (x 6)) : FaceChordView F 2 := by
  have hee : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have z20 := m025_z20 hC
  have h32 : ⟪x 3, m025_n x⟫ ≠ ⟪x 2, m025_n x⟫ := by rw [z20]; exact h30
  have r0 : m025Rim236 0 = 0 := rfl
  have r1 : m025Rim236 1 = 2 := rfl
  have r2 : m025Rim236 2 = 3 := rfl
  have r3 : m025Rim236 3 = 6 := rfl
  refine m025_slide (k := 4) (by norm_num) hC (-1 : ℝ) (by norm_num) m025Rim236 m025Tn236 m025Tp236 m025Sp236
    m025_cert236 r0 r1 ⟨2, by decide⟩ ?_ ?_ ?_ ?_
  · intro i j hij hp
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd (by decide) hp
      | (simp only [r0, r1, r2, r3, z20]; first | exact h30 | exact h30.symm | exact h36 | exact h36.symm | exact h06.ne | exact h06.ne')
  · intro i j hij hi hj
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | (exfalso; revert hi hj; simp only [r0, r1, r2, r3]; decide)
      | (simp only [r2, r3]; first | exact hf36 | exact hf36.symm)
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hN7, hC.d6⟩
    · exact ⟨hN7, hN8⟩
    · exact ⟨hN1, hN4⟩
  · filter_upwards [self_mem_nhdsWithin,
      off03_ev_cmp _ ((-1 : ℝ) • (x 2 - x 0)) _ _ h32,
      off03_ev_cmp _ ((-1 : ℝ) • (x 2 - x 0)) _ _ h36,
      r25z_ev_lt (w := (-1 : ℝ) • (x 2 - x 0)) h06]
      with t ht c0 c1 c2
    have hd := m025_dep hC t (-1 : ℝ)
    have htp : 0 < t * ⟪x 2 - x 0, x 2 - x 0⟫ := mul_pos ht hee
    refine Or.inl (off03_su4 _ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3] <;>
      first
      | (intro h; linarith)
      | (rcases c0 with ⟨-, c0⟩ | ⟨-, c0⟩ <;> rcases c1 with ⟨-, c1⟩ | ⟨-, c1⟩ <;> (intro h; linarith))

/-! ## The Let Prop, the region theorem, the cut -/

/-- The letters of the chord-`02` slide of `025` on the `J64` `5`-valley (`M`, `GLw`): the two acute-angle letters
`0345`, `235` up at `n02` and per rim the further facet signs and depth letters.  Rim `0 2 6 4`: `126`, `046`
down, `236`, `346` up, `z0 < z4`, distinct `z6`, `f2` letters.  Rim `0 2 3 6`: `236`, `016` down, `346`, `046`
up, `z0 < z6`.  Not covered (explicit residue, see RESMAP-OFFOB1 OFFM025B): `346` down, and `236` down with
`z4` not above (rims `0 2 3 6 4`, `0 2 6 3 4`, `0 2 3 4`, `0 2 3 6 1`). -/
def M025Let {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  (0 < ⟪F.N 3, m025_n x⟫ ∧ 0 < ⟪F.N 6, m025_n x⟫) ∧
    ((⟪F.N 5, m025_n x⟫ < 0 ∧ 0 < ⟪F.N 7, m025_n x⟫ ∧ ⟪F.N 4, m025_n x⟫ < 0 ∧ 0 < ⟪F.N 8, m025_n x⟫ ∧
        ⟪x 0, m025_n x⟫ < ⟪x 4, m025_n x⟫ ∧ ⟪x 6, m025_n x⟫ ≠ ⟪x 0, m025_n x⟫ ∧
        ⟪x 6, m025_n x⟫ ≠ ⟪x 4, m025_n x⟫ ∧ F.f 2 (x 6) ≠ F.f 2 (x 4)) ∨
      (⟪F.N 7, m025_n x⟫ < 0 ∧ 0 < ⟪F.N 8, m025_n x⟫ ∧ ⟪F.N 1, m025_n x⟫ < 0 ∧ 0 < ⟪F.N 4, m025_n x⟫ ∧
        ⟪x 0, m025_n x⟫ < ⟪x 6, m025_n x⟫ ∧ ⟪x 3, m025_n x⟫ ≠ ⟪x 0, m025_n x⟫ ∧
        ⟪x 3, m025_n x⟫ ≠ ⟪x 6, m025_n x⟫ ∧ F.f 2 (x 3) ≠ F.f 2 (x 6)))

/-- [PROVED] **`OFFM025B`: the letters `M025Let` give `FaceChordView F 2`** (the chord-`02` slide of `025` at
`n02`; two rims).  No valley premise is used. -/
theorem m025_faceChordView (F : S0xFac 9 s0x_S24 x) (hL : M025Let F) : FaceChordView F 2 := by
  obtain ⟨⟨d3, d6⟩, hR⟩ := hL
  have hC := m025_core F d3 d6
  rcases hR with ⟨a5, a7, a4, a8, h04, h60, h64, hf⟩ | ⟨a7, a8, a1, a4, h06, h30, h36, hf⟩
  · exact m025_fcv_264 hC a5 a7 a4 a8 h04 h60 h64 hf
  · exact m025_fcv_236 hC a7 a8 a1 a4 h06 h30 h36 hf

/-- [PROVED] Off a face chord, `M025Let` fails. -/
theorem m025_not_let (F : S0xFac 9 s0x_S24 x) (hA : ¬ Gen.AnyFaceChord F) : ¬ M025Let F :=
  fun hL => hA ⟨2, m025_faceChordView F hL⟩

/-- **`M025Cut`**: the chord-`02` slide letters fail. -/
def M025Cut {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop := ¬ M025Let F

/-- [PROVED] **On the hole, `M025Cut` holds on both sides** (`F` and, through `π24`, `sym24 F`). -/
theorem m025Cut_of_hole {F : S0xFac 9 s0x_S24 x} (hF : Minimality.T24.Stmt.HoleFull x F) :
    M025Cut F ∧ M025Cut (Sym.sym24 F) := by
  have hA : ¬ Gen.AnyFaceChord F := hF.1.2.2.1
  refine ⟨m025_not_let F hA, ?_⟩
  intro hL
  exact hA ⟨_, faceChordView_sym F (m025_faceChordView (Sym.sym24 F) hL)⟩

end Minimality.T24.OSpec
