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

/-! ## Rim `0 2 3 6 1` -/

def m025Rim2361 : ZMod 5 → Fin 7 := ![0, 2, 3, 6, 1]
def m025Tn2361 : ZMod 5 → Fin 9 := ![2, 7, 7, 5, 0]
def m025Tp2361 : ZMod 5 → Fin 9 := ![2, 6, 8, 1, 1]
def m025Sp2361 : ZMod 5 → Fin 9 := ![3, 5, 3, 4, 5]

set_option synthInstance.maxSize 1024 in
theorem m025_cert2361 : Minimality.T24.Mer.RimCert 2 m025Rim2361 0 m025Tn2361 m025Tp2361 m025Sp2361 := by decide

/-- **Rim `0 2 3 6 1`** (`012`, `126`, `236` down, `016`, `346` up, `0345`, `235` up; `z0 < z3`, `z1 < z6`):
slide `σ = 1`. -/
theorem m025_fcv_2361 {F : S0xFac 9 s0x_S24 x} (hC : M025Core F)
    (hN0 : ⟪F.N 0, m025_n x⟫ < 0) (hN1 : 0 < ⟪F.N 1, m025_n x⟫) (hN5 : ⟪F.N 5, m025_n x⟫ < 0)
    (hN7 : ⟪F.N 7, m025_n x⟫ < 0) (hN8 : 0 < ⟪F.N 8, m025_n x⟫)
    (h03 : ⟪x 0, m025_n x⟫ < ⟪x 3, m025_n x⟫) (h16 : ⟪x 1, m025_n x⟫ < ⟪x 6, m025_n x⟫)
    (h60 : ⟪x 6, m025_n x⟫ ≠ ⟪x 0, m025_n x⟫) (h10 : ⟪x 1, m025_n x⟫ ≠ ⟪x 0, m025_n x⟫)
    (h13 : ⟪x 1, m025_n x⟫ ≠ ⟪x 3, m025_n x⟫) (h36 : ⟪x 3, m025_n x⟫ ≠ ⟪x 6, m025_n x⟫)
    (hf36 : F.f 2 (x 3) ≠ F.f 2 (x 6)) (hf31 : F.f 2 (x 3) ≠ F.f 2 (x 1))
    (hf61 : F.f 2 (x 6) ≠ F.f 2 (x 1)) : FaceChordView F 2 := by
  have hee : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have z20 := m025_z20 hC
  have h23 : ⟪x 2, m025_n x⟫ < ⟪x 3, m025_n x⟫ := by rw [z20]; exact h03
  have r0 : m025Rim2361 0 = 0 := rfl
  have r1 : m025Rim2361 1 = 2 := rfl
  have r2 : m025Rim2361 2 = 3 := rfl
  have r3 : m025Rim2361 3 = 6 := rfl
  have r4 : m025Rim2361 4 = 1 := rfl
  refine m025_slide (k := 5) (by norm_num) hC (1 : ℝ) (by norm_num) m025Rim2361 m025Tn2361 m025Tp2361 m025Sp2361
    m025_cert2361 r0 r1 ⟨2, by decide⟩ ?_ ?_ ?_ ?_
  · intro i j hij hp
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;> rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd (by decide) hp
      | (simp only [r0, r1, r2, r3, r4, z20]
         first | exact h03.ne | exact h03.ne' | exact h60 | exact h60.symm | exact h10 | exact h10.symm
               | exact h13 | exact h13.symm | exact h36 | exact h36.symm | exact h16.ne | exact h16.ne')
  · intro i j hij hi hj
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;> rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | (exfalso; revert hi hj; simp only [r0, r1, r2, r3, r4]; decide)
      | (simp only [r2, r3, r4]
         first | exact hf36 | exact hf36.symm | exact hf31 | exact hf31.symm | exact hf61 | exact hf61.symm)
  · intro i hi
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hN7, hC.d6⟩
    · exact ⟨hN7, hN8⟩
    · exact ⟨hN5, hN1⟩
    · exact ⟨hN0, hN1⟩
  · filter_upwards [self_mem_nhdsWithin,
      off03_ev_cmp _ ((1 : ℝ) • (x 2 - x 0)) _ _ h36,
      off03_ev_cmp _ ((1 : ℝ) • (x 2 - x 0)) _ _ h10,
      r25z_ev_lt (w := (1 : ℝ) • (x 2 - x 0)) h23,
      r25z_ev_lt (w := (1 : ℝ) • (x 2 - x 0)) h16]
      with t ht c0 c1 c2 c3
    have hd := m025_dep hC t (1 : ℝ)
    have htp : 0 < t * ⟪x 2 - x 0, x 2 - x 0⟫ := mul_pos ht hee
    rcases c0 with ⟨-, c0⟩ | ⟨-, c0⟩ <;> rcases c1 with ⟨-, c1⟩ | ⟨-, c1⟩ <;>
    refine Or.inl (off03_su5 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3, r4] <;>
      (intro h; linarith)

/-! ## Rim `0 2 3 4` -/

def m025Rim234 : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
def m025Tn234 : ZMod 4 → Fin 9 := ![2, 7, 8, 4]
def m025Tp234 : ZMod 4 → Fin 9 := ![2, 6, 3, 3]
def m025Sp234 : ZMod 4 → Fin 9 := ![3, 5, 7, 8]

set_option synthInstance.maxSize 1024 in
theorem m025_cert234 : Minimality.T24.Mer.RimCert 2 m025Rim234 0 m025Tn234 m025Tp234 m025Sp234 := by decide

/-- **Rim `0 2 3 4`** (`236`, `346`, `046` down, `0345`, `235` up; `z4 < z0 < z3`): slide `σ = 1`. -/
theorem m025_fcv_234 {F : S0xFac 9 s0x_S24 x} (hC : M025Core F)
    (hN7 : ⟪F.N 7, m025_n x⟫ < 0) (hN8 : ⟪F.N 8, m025_n x⟫ < 0) (hN4 : ⟪F.N 4, m025_n x⟫ < 0)
    (h03 : ⟪x 0, m025_n x⟫ < ⟪x 3, m025_n x⟫) (h40 : ⟪x 4, m025_n x⟫ < ⟪x 0, m025_n x⟫)
    (hf34 : F.f 2 (x 3) ≠ F.f 2 (x 4)) : FaceChordView F 2 := by
  have hee : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have z20 := m025_z20 hC
  have h23 : ⟪x 2, m025_n x⟫ < ⟪x 3, m025_n x⟫ := by rw [z20]; exact h03
  have r0 : m025Rim234 0 = 0 := rfl
  have r1 : m025Rim234 1 = 2 := rfl
  have r2 : m025Rim234 2 = 3 := rfl
  have r3 : m025Rim234 3 = 4 := rfl
  have h43 : ⟪x 4, m025_n x⟫ < ⟪x 3, m025_n x⟫ := h40.trans h03
  refine m025_slide (k := 4) (by norm_num) hC (1 : ℝ) (by norm_num) m025Rim234 m025Tn234 m025Tp234 m025Sp234
    m025_cert234 r0 r1 ⟨2, by decide⟩ ?_ ?_ ?_ ?_
  · intro i j hij hp
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd (by decide) hp
      | (simp only [r0, r1, r2, r3, z20]
         first | exact h03.ne | exact h03.ne' | exact h40.ne | exact h40.ne' | exact h43.ne | exact h43.ne')
  · intro i j hij hi hj
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | (exfalso; revert hi hj; simp only [r0, r1, r2, r3]; decide)
      | (simp only [r2, r3]; first | exact hf34 | exact hf34.symm)
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hN7, hC.d6⟩
    · exact ⟨hN8, hC.d3⟩
    · exact ⟨hN4, hC.d3⟩
  · filter_upwards [self_mem_nhdsWithin,
      r25z_ev_lt (w := (1 : ℝ) • (x 2 - x 0)) h23,
      r25z_ev_lt (w := (1 : ℝ) • (x 2 - x 0)) h40]
      with t ht c0 c1
    have hd := m025_dep hC t (1 : ℝ)
    have htp : 0 < t * ⟪x 2 - x 0, x 2 - x 0⟫ := mul_pos ht hee
    refine Or.inl (off03_su4 _ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3] <;>
      (intro h; linarith)

/-! ## Rim `0 2 3 6 4` with a depth-separated pair (vertex `2` against the edge `4 0`) -/

/-- The sign of a `det3` product persists along a slide for small `t > 0`. -/
theorem m025_ev_detprod {e y e2 u0 w : ℝ³} (h : det3 e y u0 * det3 e e2 u0 < 0) :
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

def m025Rim23640 : ZMod 5 → Fin 7 := ![0, 2, 3, 6, 4]
def m025Tn23640 : ZMod 5 → Fin 9 := ![2, 7, 7, 4, 4]
def m025Tp23640 : ZMod 5 → Fin 9 := ![2, 6, 8, 8, 3]
def m025Sp23640 : ZMod 5 → Fin 9 := ![3, 5, 3, 7, 8]

set_option synthInstance.maxSize 1024 in
theorem m025_cert23640 : Minimality.T24.Mer.RimCert 2 m025Rim23640 0 m025Tn23640 m025Tp23640 m025Sp23640 := by decide

/-- **Rim `0 2 3 6 4`, depth-separated** (`236`, `046` down, `346` up, `z0 < z6 < z4 < z3`, vertex `2` the
far vertex of the edge `4 0`): slide `σ = 1`, `DepthSepAt` with `a = 4`, `c = 2` (the parallel-pair letters
are the four `det3` letters at the base view). -/
theorem m025_fcv_23640 {F : S0xFac 9 s0x_S24 x} (hC : M025Core F)
    (hN7 : ⟪F.N 7, m025_n x⟫ < 0) (hN8 : 0 < ⟪F.N 8, m025_n x⟫) (hN4 : ⟪F.N 4, m025_n x⟫ < 0)
    (h06 : ⟪x 0, m025_n x⟫ < ⟪x 6, m025_n x⟫) (h64 : ⟪x 6, m025_n x⟫ < ⟪x 4, m025_n x⟫)
    (h43 : ⟪x 4, m025_n x⟫ < ⟪x 3, m025_n x⟫)
    (hf36 : F.f 2 (x 3) ≠ F.f 2 (x 6)) (hf34 : F.f 2 (x 3) ≠ F.f 2 (x 4)) (hf64 : F.f 2 (x 6) ≠ F.f 2 (x 4))
    (p0 : det3 (x 0 - x 4) (x 0 - x 2) (m025_n x) * det3 (x 0 - x 4) (x 2 - x 4) (m025_n x) < 0)
    (p3 : det3 (x 0 - x 4) (x 3 - x 2) (m025_n x) * det3 (x 0 - x 4) (x 2 - x 4) (m025_n x) < 0)
    (p6 : det3 (x 0 - x 4) (x 6 - x 2) (m025_n x) * det3 (x 0 - x 4) (x 2 - x 4) (m025_n x) < 0)
    (p4 : det3 (x 0 - x 4) (x 4 - x 2) (m025_n x) * det3 (x 0 - x 4) (x 2 - x 4) (m025_n x) < 0) :
    FaceChordView F 2 := by
  have hee : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have z20 := m025_z20 hC
  have h03 : ⟪x 0, m025_n x⟫ < ⟪x 3, m025_n x⟫ := h06.trans (h64.trans h43)
  have h04 : ⟪x 0, m025_n x⟫ < ⟪x 4, m025_n x⟫ := h06.trans h64
  have h23 : ⟪x 2, m025_n x⟫ < ⟪x 3, m025_n x⟫ := by rw [z20]; exact h03
  have h26 : ⟪x 2, m025_n x⟫ < ⟪x 6, m025_n x⟫ := by rw [z20]; exact h06
  have h24 : ⟪x 2, m025_n x⟫ < ⟪x 4, m025_n x⟫ := by rw [z20]; exact h04
  have r0 : m025Rim23640 0 = 0 := rfl
  have r1 : m025Rim23640 1 = 2 := rfl
  have r2 : m025Rim23640 2 = 3 := rfl
  have r3 : m025Rim23640 3 = 6 := rfl
  have r4 : m025Rim23640 4 = 4 := rfl
  have h36 : ⟪x 6, m025_n x⟫ < ⟪x 3, m025_n x⟫ := h64.trans h43
  have h63 : ⟪x 6, m025_n x⟫ ≠ ⟪x 3, m025_n x⟫ := h36.ne
  refine m025_slide (k := 5) (by norm_num) hC (1 : ℝ) (by norm_num) m025Rim23640 m025Tn23640 m025Tp23640
    m025Sp23640 m025_cert23640 r0 r1 ⟨2, by decide⟩ ?_ ?_ ?_ ?_
  · intro i j hij hp
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;> rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd (by decide) hp
      | (simp only [r0, r1, r2, r3, r4, z20]
         first | exact h03.ne | exact h03.ne' | exact h06.ne | exact h06.ne' | exact h04.ne | exact h04.ne'
               | exact h36.ne | exact h36.ne' | exact h64.ne | exact h64.ne' | exact h43.ne | exact h43.ne')
  · intro i j hij hi hj
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;> rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | (exfalso; revert hi hj; simp only [r0, r1, r2, r3, r4]; decide)
      | (simp only [r2, r3, r4]
         first | exact hf36 | exact hf36.symm | exact hf34 | exact hf34.symm | exact hf64 | exact hf64.symm)
  · intro i hi
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hN7, hC.d6⟩
    · exact ⟨hN7, hN8⟩
    · exact ⟨hN4, hN8⟩
    · exact ⟨hN4, hC.d3⟩
  · filter_upwards [self_mem_nhdsWithin,
      r25z_ev_lt (w := (1 : ℝ) • (x 2 - x 0)) h23,
      r25z_ev_lt (w := (1 : ℝ) • (x 2 - x 0)) h26,
      r25z_ev_lt (w := (1 : ℝ) • (x 2 - x 0)) h24,
      m025_ev_detprod (w := (1 : ℝ) • (x 2 - x 0)) p0, m025_ev_detprod (w := (1 : ℝ) • (x 2 - x 0)) p3,
      m025_ev_detprod (w := (1 : ℝ) • (x 2 - x 0)) p6, m025_ev_detprod (w := (1 : ℝ) • (x 2 - x 0)) p4]
      with t ht c3 c6 c4 q0 q3 q6 q4
    have hd := m025_dep hC t (1 : ℝ)
    have htp : 0 < t * ⟪x 2 - x 0, x 2 - x 0⟫ := mul_pos ht hee
    refine Or.inr ⟨4, 1, ?_, Or.inl ⟨?_, ?_⟩⟩
    · intro j hj
      rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl
      · simpa only [show (4 : ZMod 5) + 1 = 0 by decide, r0, r1, r4] using q0
      · exact absurd rfl hj
      · simpa only [show (4 : ZMod 5) + 1 = 0 by decide, r0, r1, r2, r4] using q3
      · simpa only [show (4 : ZMod 5) + 1 = 0 by decide, r0, r1, r3, r4] using q6
      · simpa only [show (4 : ZMod 5) + 1 = 0 by decide, r0, r1, r4] using q4
    · intro s hs hsle
      rw [show ((4 : ZMod 5) - 1).val = 3 by decide] at hsle
      interval_cases s
      · simp only [show (1 : ZMod 5) + ((1 : ℕ) : ZMod 5) = 2 by decide, r1, r2]; linarith
      · simp only [show (1 : ZMod 5) + ((2 : ℕ) : ZMod 5) = 3 by decide, r1, r3]; linarith
      · simp only [show (1 : ZMod 5) + ((3 : ℕ) : ZMod 5) = 4 by decide, r1, r4]; linarith
    · intro s hs hs5
      rw [show ((4 : ZMod 5) - 1).val = 3 by decide] at hs
      interval_cases s
      simp only [show (1 : ZMod 5) + ((4 : ℕ) : ZMod 5) = 0 by decide, r1, r0]; linarith

/-! ## The strengthened Let `M025Let2` -/

/-- `M025Let` plus the rims `0 2 3 6 1` and `0 2 3 4` (job OFFM025C). -/
def M025Let2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  M025Let F ∨
  ((0 < ⟪F.N 3, m025_n x⟫ ∧ 0 < ⟪F.N 6, m025_n x⟫) ∧
    ((⟪F.N 0, m025_n x⟫ < 0 ∧ 0 < ⟪F.N 1, m025_n x⟫ ∧ ⟪F.N 5, m025_n x⟫ < 0 ∧ ⟪F.N 7, m025_n x⟫ < 0 ∧
        0 < ⟪F.N 8, m025_n x⟫ ∧ ⟪x 0, m025_n x⟫ < ⟪x 3, m025_n x⟫ ∧ ⟪x 1, m025_n x⟫ < ⟪x 6, m025_n x⟫ ∧
        ⟪x 6, m025_n x⟫ ≠ ⟪x 0, m025_n x⟫ ∧ ⟪x 1, m025_n x⟫ ≠ ⟪x 0, m025_n x⟫ ∧
        ⟪x 1, m025_n x⟫ ≠ ⟪x 3, m025_n x⟫ ∧ ⟪x 3, m025_n x⟫ ≠ ⟪x 6, m025_n x⟫ ∧
        F.f 2 (x 3) ≠ F.f 2 (x 6) ∧ F.f 2 (x 3) ≠ F.f 2 (x 1) ∧ F.f 2 (x 6) ≠ F.f 2 (x 1)) ∨
      (⟪F.N 7, m025_n x⟫ < 0 ∧ ⟪F.N 8, m025_n x⟫ < 0 ∧ ⟪F.N 4, m025_n x⟫ < 0 ∧
        ⟪x 0, m025_n x⟫ < ⟪x 3, m025_n x⟫ ∧ ⟪x 4, m025_n x⟫ < ⟪x 0, m025_n x⟫ ∧ F.f 2 (x 3) ≠ F.f 2 (x 4))))

/-- [PROVED] `M025Let2` gives `FaceChordView F 2`. -/
theorem m025_faceChordView2 (F : S0xFac 9 s0x_S24 x) (hL : M025Let2 F) : FaceChordView F 2 := by
  rcases hL with hL | ⟨⟨d3, d6⟩, hR⟩
  · exact m025_faceChordView F hL
  · have hC := m025_core F d3 d6
    rcases hR with ⟨a0, a1, a5, a7, a8, h03, h16, h60, h10, h13, h36, f36, f31, f61⟩ |
        ⟨a7, a8, a4, h03, h40, f34⟩
    · exact m025_fcv_2361 hC a0 a1 a5 a7 a8 h03 h16 h60 h10 h13 h36 f36 f31 f61
    · exact m025_fcv_234 hC a7 a8 a4 h03 h40 f34

/-- [PROVED] Off a face chord, `M025Let2` fails. -/
theorem m025_not_let2 (F : S0xFac 9 s0x_S24 x) (hA : ¬ Gen.AnyFaceChord F) : ¬ M025Let2 F :=
  fun hL => hA ⟨2, m025_faceChordView2 F hL⟩

/-- **`M025Cut2`**: the strengthened chord-`02` slide letters fail. -/
def M025Cut2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop := ¬ M025Let2 F

/-- [PROVED] **On the hole, `M025Cut2` holds on both sides** (`F` and `sym24 F`). -/
theorem m025Cut2_of_hole {F : S0xFac 9 s0x_S24 x} (hF : Minimality.T24.Stmt.HoleFull x F) :
    M025Cut2 F ∧ M025Cut2 (Sym.sym24 F) := by
  have hA : ¬ Gen.AnyFaceChord F := hF.1.2.2.1
  refine ⟨m025_not_let2 F hA, ?_⟩
  intro hL
  exact hA ⟨_, faceChordView_sym F (m025_faceChordView2 (Sym.sym24 F) hL)⟩

/-! ## The chord-`23` slide of `235` (rim `2 3 4 6`; branch `0 2 6 3 4` of the `025` view) -/

/-- The base view of the chord `23` of `235`: the in-plane perpendicular pointing to `5`. -/
noncomputable def m235_n (x : Fin 7 → ℝ³) : ℝ³ :=
  ⟪x 3 - x 2, x 3 - x 2⟫ • (x 5 - x 2) - ⟪x 5 - x 2, x 3 - x 2⟫ • (x 3 - x 2)

structure M235Core {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop where
  perp6 : ⟪F.N 6, m235_n x⟫ = 0
  D0 : ⟪x 3 - x 2, m235_n x⟫ = 0
  n_ne : m235_n x ≠ 0
  d2 : 0 < ⟪F.N 2, m235_n x⟫
  d3 : 0 < ⟪F.N 3, m235_n x⟫

theorem m235_core (F : S0xFac 9 s0x_S24 x) (d2 : 0 < ⟪F.N 2, m235_n x⟫) (d3 : 0 < ⟪F.N 3, m235_n x⟫) :
    M235Core F := by
  refine ⟨?_, ?_, ?_, d2, d3⟩
  · have h2 : ⟪F.N 6, x 3 - x 2⟫ = 0 := by
      rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 2 (by decide), sub_self]
    have h5 : ⟪F.N 6, x 5 - x 2⟫ = 0 := by
      rw [F.inner_sub, F.zero 6 5 (by decide), F.zero 6 2 (by decide), sub_self]
    unfold m235_n
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, h2, h5]; ring
  · unfold m235_n
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (x 5 - x 2) (x 3 - x 2)]
    ring
  · intro h0
    rw [h0, inner_zero_right] at d2
    exact lt_irrefl _ d2

theorem m235_dep {F : S0xFac 9 s0x_S24 x} (hC : M235Core F) (t σ : ℝ) :
    ⟪x 3, m235_n x + t • (σ • (x 3 - x 2))⟫ - ⟪x 2, m235_n x + t • (σ • (x 3 - x 2))⟫ =
      t * σ * ⟪x 3 - x 2, x 3 - x 2⟫ := by
  rw [← inner_sub_left, inner_add_right, hC.D0, real_inner_smul_right, real_inner_smul_right]; ring

theorem m235_z32 {F : S0xFac 9 s0x_S24 x} (hC : M235Core F) : ⟪x 3, m235_n x⟫ = ⟪x 2, m235_n x⟫ := by
  have := hC.D0
  rw [inner_sub_left] at this; linarith

/-- `5` lies over the chord `23` (`025`, `0345` up at the view). -/
theorem m235_mid {F : S0xFac 9 s0x_S24 x} (hC : M235Core F) (q : Fin 7) (hq : q ∈ s0x_S24 6)
    (hq0 : q ≠ 2) (hq2 : q ≠ 3) :
    ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧ x q = x 2 + s • (x 3 - x 2) + δ • m235_n x := by
  have hq' : q = 5 := by revert q; decide
  subst hq'
  exact (chord_middle_iff_facet_signs F (m235_n x) 6 2 3 2 3 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hC.perp6).2
    (mul_pos hC.d2 hC.d3)

/-- The far vertex of a rim off `235`: the one of least `f2`, from pairwise distinct `f2` letters. -/
theorem m235_far {k : ℕ} [NeZero k] (F : S0xFac 9 s0x_S24 x) (r : ZMod k → Fin 7) (a : ZMod k)
    (hr0 : r a = 2) (hr1 : r (a + 1) = 3)
    (hex : ∃ i, r i ∉ s0x_S24 6)
    (hf : ∀ i j : ZMod k, i ≠ j → r i ∉ s0x_S24 6 → r j ∉ s0x_S24 6 → F.f 6 (x (r i)) ≠ F.f 6 (x (r j)))
    (hoff : ∀ i, r i ∉ s0x_S24 6 → ⟪F.N 6, cross (x 3 - x 2) (x (r i) - x 2)⟫ ≠ 0) :
    ∃ w, r w ∉ s0x_S24 6 ∧
      (∀ m, m ≠ w → r m ∉ s0x_S24 6 → F.f 6 (x (r w)) < F.f 6 (x (r m))) ∧
      (⟪F.N 6, cross (x (r (a + 1)) - x (r a)) (x (r w) - x (r a))⟫ ≠ 0 ∨
        ⟪x (r w) - x (r a), x (r (a + 1)) - x (r a)⟫ < 0 ∨
        ⟪x (r w) - x (r (a + 1)), x (r a) - x (r (a + 1))⟫ < 0) := by
  classical
  obtain ⟨i0, hi0⟩ := hex
  have hne : ((Finset.univ : Finset (ZMod k)).filter (fun i => r i ∉ s0x_S24 6)).Nonempty :=
    ⟨i0, by simp [hi0]⟩
  obtain ⟨w, hwS, hmin⟩ := Finset.exists_min_image _ (fun i => F.f 6 (x (r i))) hne
  have hw : r w ∉ s0x_S24 6 := (Finset.mem_filter.mp hwS).2
  refine ⟨w, hw, ?_, Or.inl ?_⟩
  · intro m hm hmT
    have hle := hmin m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmT⟩)
    exact lt_of_le_of_ne hle (hf _ _ (fun h => hm h.symm) hw hmT)
  · rw [hr0, hr1]; exact hoff _ hw

/-- **The slide engine for the chord `23` at the base view of `235`.** -/
theorem m235_slide {k : ℕ} [NeZero k] (hk : 3 ≤ k) {F : S0xFac 9 s0x_S24 x} (hC : M235Core F)
    (σ : ℝ) (hσ : σ ≠ 0) (r : ZMod k → Fin 7) (tn tp sp : ZMod k → Fin 9)
    (hcert : Minimality.T24.Mer.RimCert 6 r 0 tn tp sp)
    (hr0 : r 0 = 2) (hr1 : r (0 + 1) = 3) (hex : ∃ i, r i ∉ s0x_S24 6)
    (hinj : ∀ i j : ZMod k, i ≠ j → ({i, j} : Finset (ZMod k)) ≠ {0, 0 + 1} →
      ⟪x (r i), m235_n x⟫ ≠ ⟪x (r j), m235_n x⟫)
    (hf : ∀ i j : ZMod k, i ≠ j → r i ∉ s0x_S24 6 → r j ∉ s0x_S24 6 → F.f 6 (x (r i)) ≠ F.f 6 (x (r j)))
    (hsg : ∀ i, i ≠ 0 → ⟪F.N (tn i), m235_n x⟫ < 0 ∧ 0 < ⟪F.N (tp i), m235_n x⟫)
    (hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), UniOrSep (fun i => x (r i)) (m235_n x + t • (σ • (x 3 - x 2)))) :
    FaceChordView F 6 := by
  have hz' : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      UniOrSep (fun i => x (r i)) (m235_n x + t • (σ • (x (r (0 + 1)) - x (r 0)))) := by
    rw [hr1, hr0]; exact hz
  refine r25z_faceChordView_slide_cr hk F 6 (m235_n x) σ r 0 tn tp sp hcert hC.perp6 hsg ?_ ?_ hinj hσ hz' ?_
  · rw [hr1, hr0]
    exact r25z_cross_ne hC.n_ne (ViewGen.sub_ne_zero_of_ne F (by decide))
      (by rw [real_inner_comm]; exact hC.D0)
  · intro q hq hqr
    rw [hr1, hr0]
    exact m235_mid hC q hq (fun h => hqr 0 (by rw [hr0]; exact h)) (fun h => hqr (0 + 1) (by rw [hr1]; exact h))
  · refine m235_far F r 0 hr0 hr1 hex hf ?_
    intro i hi
    refine r25z_det_ne (ViewGen.N_ne_zero F 6) (ViewGen.sub_ne_zero_of_ne F (by decide)) hC.n_ne
      (by rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 2 (by decide), sub_self]) hC.perp6 ?_ ?_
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

def m235Rim2346 : ZMod 4 → Fin 7 := ![2, 3, 4, 6]
def m235Tn2346 : ZMod 4 → Fin 9 := ![6, 8, 8, 7]
def m235Tp2346 : ZMod 4 → Fin 9 := ![6, 3, 4, 5]
def m235Sp2346 : ZMod 4 → Fin 9 := ![2, 7, 3, 8]

set_option synthInstance.maxSize 1024 in
theorem m235_cert2346 : Minimality.T24.Mer.RimCert 6 m235Rim2346 0 m235Tn2346 m235Tp2346 m235Sp2346 := by decide

/-- **Rim `2 3 4 6` at the view of `235`** (`346`, `236` down, `046`, `126` up, `025`, `0345` up; `z2 < z4`,
`z6 < z4`): slide `σ = 1`. -/
theorem m235_fcv_2346 {F : S0xFac 9 s0x_S24 x} (hC : M235Core F)
    (hN8 : ⟪F.N 8, m235_n x⟫ < 0) (hN4 : 0 < ⟪F.N 4, m235_n x⟫) (hN7 : ⟪F.N 7, m235_n x⟫ < 0)
    (hN5 : 0 < ⟪F.N 5, m235_n x⟫) (h24 : ⟪x 2, m235_n x⟫ < ⟪x 4, m235_n x⟫)
    (h64 : ⟪x 6, m235_n x⟫ < ⟪x 4, m235_n x⟫) (h62 : ⟪x 6, m235_n x⟫ ≠ ⟪x 2, m235_n x⟫)
    (hf46 : F.f 6 (x 4) ≠ F.f 6 (x 6)) : FaceChordView F 6 := by
  have hee : 0 < ⟪x 3 - x 2, x 3 - x 2⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have z32 := m235_z32 hC
  have h34 : ⟪x 3, m235_n x⟫ < ⟪x 4, m235_n x⟫ := by rw [z32]; exact h24
  have r0 : m235Rim2346 0 = 2 := rfl
  have r1 : m235Rim2346 1 = 3 := rfl
  have r2 : m235Rim2346 2 = 4 := rfl
  have r3 : m235Rim2346 3 = 6 := rfl
  refine m235_slide (k := 4) (by norm_num) hC (1 : ℝ) (by norm_num) m235Rim2346 m235Tn2346 m235Tp2346 m235Sp2346
    m235_cert2346 r0 r1 ⟨2, by decide⟩ ?_ ?_ ?_ ?_
  · intro i j hij hp
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd (by decide) hp
      | (simp only [r0, r1, r2, r3, z32]
         first | exact h24.ne | exact h24.ne' | exact h64.ne | exact h64.ne' | exact h62 | exact h62.symm)
  · intro i j hij hi hj
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | (exfalso; revert hi hj; simp only [r0, r1, r2, r3]; decide)
      | (simp only [r2, r3]; first | exact hf46 | exact hf46.symm)
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hN8, hC.d3⟩
    · exact ⟨hN8, hN4⟩
    · exact ⟨hN7, hN5⟩
  · filter_upwards [self_mem_nhdsWithin,
      off03_ev_cmp _ ((1 : ℝ) • (x 3 - x 2)) _ _ h62,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 2)) h34,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 2)) h64]
      with t ht c0 c1 c2
    have hd := m235_dep hC t (1 : ℝ)
    have htp : 0 < t * ⟪x 3 - x 2, x 3 - x 2⟫ := mul_pos ht hee
    rcases c0 with ⟨-, c0⟩ | ⟨-, c0⟩ <;>
    refine Or.inl (off03_su4 _ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3] <;>
      (intro h; linarith)

/-- The letters of the chord-`23` slide of `235` at its own base view (rim `2 3 4 6`). -/
def M235Let {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  (0 < ⟪F.N 2, m235_n x⟫ ∧ 0 < ⟪F.N 3, m235_n x⟫) ∧ ⟪F.N 8, m235_n x⟫ < 0 ∧ 0 < ⟪F.N 4, m235_n x⟫ ∧
    ⟪F.N 7, m235_n x⟫ < 0 ∧ 0 < ⟪F.N 5, m235_n x⟫ ∧ ⟪x 2, m235_n x⟫ < ⟪x 4, m235_n x⟫ ∧
    ⟪x 6, m235_n x⟫ < ⟪x 4, m235_n x⟫ ∧ ⟪x 6, m235_n x⟫ ≠ ⟪x 2, m235_n x⟫ ∧ F.f 6 (x 4) ≠ F.f 6 (x 6)

/-- [PROVED] `M235Let` gives `FaceChordView F 6`. -/
theorem m235_faceChordView (F : S0xFac 9 s0x_S24 x) (hL : M235Let F) : FaceChordView F 6 := by
  obtain ⟨⟨d2, d3⟩, a8, a4, a7, a5, h24, h64, h62, hf⟩ := hL
  exact m235_fcv_2346 (m235_core F d2 d3) a8 a4 a7 a5 h24 h64 h62 hf

/-- The letters of the depth-separated slide on rim `0 2 3 6 4` (`z0 < z6 < z4 < z3`, vertex `2` far from the
edge `4 0`). -/
def M025LetDS {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  (0 < ⟪F.N 3, m025_n x⟫ ∧ 0 < ⟪F.N 6, m025_n x⟫) ∧ ⟪F.N 7, m025_n x⟫ < 0 ∧ 0 < ⟪F.N 8, m025_n x⟫ ∧
    ⟪F.N 4, m025_n x⟫ < 0 ∧ ⟪x 0, m025_n x⟫ < ⟪x 6, m025_n x⟫ ∧ ⟪x 6, m025_n x⟫ < ⟪x 4, m025_n x⟫ ∧
    ⟪x 4, m025_n x⟫ < ⟪x 3, m025_n x⟫ ∧ F.f 2 (x 3) ≠ F.f 2 (x 6) ∧ F.f 2 (x 3) ≠ F.f 2 (x 4) ∧
    F.f 2 (x 6) ≠ F.f 2 (x 4) ∧
    det3 (x 0 - x 4) (x 0 - x 2) (m025_n x) * det3 (x 0 - x 4) (x 2 - x 4) (m025_n x) < 0 ∧
    det3 (x 0 - x 4) (x 3 - x 2) (m025_n x) * det3 (x 0 - x 4) (x 2 - x 4) (m025_n x) < 0 ∧
    det3 (x 0 - x 4) (x 6 - x 2) (m025_n x) * det3 (x 0 - x 4) (x 2 - x 4) (m025_n x) < 0 ∧
    det3 (x 0 - x 4) (x 4 - x 2) (m025_n x) * det3 (x 0 - x 4) (x 2 - x 4) (m025_n x) < 0

/-- [PROVED] `M025LetDS` gives `FaceChordView F 2`. -/
theorem m025_faceChordViewDS (F : S0xFac 9 s0x_S24 x) (hL : M025LetDS F) : FaceChordView F 2 := by
  obtain ⟨⟨d3, d6⟩, a7, a8, a4, h06, h64, h43, f36, f34, f64, p0, p3, p6, p4⟩ := hL
  exact m025_fcv_23640 (m025_core F d3 d6) a7 a8 a4 h06 h64 h43 f36 f34 f64 p0 p3 p6 p4

/-- `M025Let2`, `M235Let` or `M025LetDS`: the strengthened letters of job OFFM025C. -/
def M025Let3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop := M025Let2 F ∨ M235Let F ∨ M025LetDS F

/-- [PROVED] `M025Let3` gives a face chord. -/
theorem m025_anyFaceChord3 (F : S0xFac 9 s0x_S24 x) (hL : M025Let3 F) : Gen.AnyFaceChord F := by
  rcases hL with hL | hL | hL
  · exact ⟨2, m025_faceChordView2 F hL⟩
  · exact ⟨6, m235_faceChordView F hL⟩
  · exact ⟨2, m025_faceChordViewDS F hL⟩

/-- **`M025Cut3`**: the strengthened letters fail. -/
def M025Cut3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop := ¬ M025Let3 F

/-- [PROVED] **On the hole, `M025Cut3` holds on both sides** (`F` and `sym24 F`). -/
theorem m025Cut3_of_hole {F : S0xFac 9 s0x_S24 x} (hF : Minimality.T24.Stmt.HoleFull x F) :
    M025Cut3 F ∧ M025Cut3 (Sym.sym24 F) := by
  have hA : ¬ Gen.AnyFaceChord F := hF.1.2.2.1
  refine ⟨fun hL => hA (m025_anyFaceChord3 F hL), ?_⟩
  intro hL
  obtain ⟨T, hT⟩ := m025_anyFaceChord3 _ hL
  exact hA ⟨_, faceChordView_sym F hT⟩

end Minimality.T24.OSpec
