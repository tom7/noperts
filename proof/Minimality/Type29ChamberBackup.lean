module

public import Minimality.Type29ChamberCover

@[expose] public section

/-! The 015 × 234 backup for the four-rim chamber. -/

set_option autoImplicit false
open Finset
open scoped RealInnerProductSpace
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S
open Minimality.LexCell

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- The 015 × 234 direction facing the same four-rim cell as the first view. -/
noncomputable def chamberBackupView (N : NF29 x) : ℝ³ :=
  (1 - N.h2 - N.a2) • (x 0 - x 1) - (N.DG4 + N.b2) • (x 5 - x 1)

private def backupRim : ZMod 4 → Fin 7 := ![0, 1, 4, 2]

/-- Shape conditions for rim 0142 at the 015 × 234 pencil. -/
def ChamberBackupCell (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let u := chamberBackupView N
  0 < 1 - N.h2 - N.a2 ∧
    (∀ i ∈ ({0, 4} : Finset (Fin 9)), 0 < ⟪F.N i, u⟫) ∧
    (∀ i ∈ ({2, 3, 5, 7, 8} : Finset (Fin 9)), ⟪F.N i, u⟫ < 0) ∧
    FrontOf (x 1) (x 2) (x 0) (x 4) u

theorem chamberBackup_rows_of_not_lexAny (N : NF29 x) (hc : ChamberBackupCell N)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    let u := chamberBackupView N
    ⟪x 0, u⟫ ≤ ⟪x 1, u⟫ ∧ ⟪x 0, u⟫ ≤ ⟪x 2, u⟫ ∧
      ⟪x 4, u⟫ ≤ ⟪x 1, u⟫ ∧ ⟪x 4, u⟫ ≤ ⟪x 2, u⟫ := by
  let F := s0x_fac29 N.facets
  let u := chamberBackupView N
  let w := x 5 - x 1
  let k := (⟪F.N 6, x 4 - x 0⟫ + 1) / -⟪F.N 6, w⟫
  let tilt := x 4 - x 0 + k • w
  have h1w : ⟪F.N 1, w⟫ = 0 := by
    rw [← F.hN 1, F.zero 1 5 (by decide), F.zero 1 1 (by decide), sub_self]
  have h1d : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
    rw [← F.hN 1, F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_self]
  have h6w : ⟪F.N 6, w⟫ = (N.a2 + N.h2 - 1) * N.D ^ 2 := by
    rw [← F.hN 6]
    change N.f234.f (x 5) - N.f234.f (x 1) = _
    dsimp only [NF29.f234, Face16.ofPoly]
    nf29_simp N
    simp only [det3c, NF29.D]
    ring
  have h6d : ⟪F.N 6, x 0 - x 1⟫ = -(N.DG4 + N.b2) * N.D ^ 2 := by
    rw [← F.hN 6]
    change N.f234.f (x 0) - N.f234.f (x 1) = _
    dsimp only [NF29.f234, Face16.ofPoly, NF29.DG4, NF29.D02, NF29.dG4]
    nf29_simp N
    simp only [det3c, NF29.D]
    ring
  have hz1 : ⟪F.N 1, u⟫ = 0 := by
    dsimp only [u, chamberBackupView]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, h1d, h1w]
    ring
  have hz6 : ⟪F.N 6, u⟫ = 0 := by
    dsimp only [u, chamberBackupView]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, h6d, h6w]
    ring
  have ht1 : ⟪F.N 1, tilt⟫ < 0 := by
    dsimp only [tilt]
    rw [inner_add_right, real_inner_smul_right, h1w, mul_zero, add_zero, ← F.hN 1,
      F.zero 1 0 (by decide), sub_zero]
    exact F.neg 1 4 (by decide)
  have ht6 : ⟪F.N 6, tilt⟫ < 0 := by
    have hne : ⟪F.N 6, w⟫ ≠ 0 := by
      rw [h6w]
      exact mul_ne_zero (by linarith [hc.1]) (pow_ne_zero _ N.hD)
    dsimp only [tilt, k]
    rw [inner_add_right, real_inner_smul_right]
    rw [div_mul_eq_mul_div, div_neg, mul_div_assoc, div_self hne, mul_one]
    linarith
  have hu : u ≠ 0 := by
    intro he
    have hpos : 0 < ⟪F.N 0, u⟫ := hc.2.1 0 (by decide)
    rw [he, inner_zero_right] at hpos
    exact (lt_irrefl 0) hpos
  by_contra hm
  apply hn
  refine lexAny_of_clauses F (le_refl 4) (c := backupRim) (by decide)
    (U := {0, 4}) (Dn := {1, 2, 3, 5, 6, 7, 8}) (by decide) u tilt 0 ?_ ?_ ?_
  · intro i hi
    exact Or.inl (hc.2.1 i hi)
  · intro i hi
    by_cases h : i = 1 ∨ i = 6
    · rcases h with rfl | rfl
      · exact Or.inr ⟨by rw [hz1, neg_zero], Or.inl (neg_pos.mpr ht1)⟩
      · exact Or.inr ⟨by rw [hz6, neg_zero], Or.inl (neg_pos.mpr ht6)⟩
    · have hi' : i ∈ ({2, 3, 5, 7, 8} : Finset (Fin 9)) := by
        simp only [mem_insert, mem_singleton] at hi ⊢
        tauto
      exact Or.inl (neg_pos.mpr (hc.2.2.1 i hi'))
  · exact clauses_four (p := fun i => x (backupRim i))
      (lexClause_of_frontOf hu hc.2.2.2) (lexClause_of_notM hm)


/-- Scale the backup depth rows to the same axial slopes as the first view. -/
noncomputable def chamberBackupOffset (N : NF29 x) (i : Fin 4) : ℝ :=
  (-N.dG / (1 - N.h2 - N.a2)) *
    gramDepthOffset (x 3 - x 6) (![x 1 - x 0, x 2 - x 0, x 1 - x 4, x 2 - x 4] i)
      (chamberBackupView N) (![-N.h0, N.h2 - N.h0, 0, N.h2] i) (N.h0 * (1 - N.h2 - N.a2))

/-- The common first and backup rows have the lower of the two normalized offsets. -/
noncomputable def chamberJointOffset (N : NF29 x) (i : Fin 4) : ℝ :=
  min (offset015023 N i) (chamberBackupOffset N i)

private theorem chamberBackup_affine (N : NF29 x) (hc : GramCutoffCell N)
    (hb : ChamberBackupCell N) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    ∀ i, 0 ≤ slope015023 N i * ⟪x 3 - x 6, x 3 - x 6⟫ + chamberBackupOffset N i := by
  obtain ⟨h01, h02, h41, h42⟩ := chamberBackup_rows_of_not_lexAny N hb hn
  let k := 1 - N.h2 - N.a2
  let l := -N.dG / k
  have hk : 0 < k := hb.1
  have hl : 0 < l := div_pos (neg_pos.mpr hc.1) hk
  have hlk : l * k = -N.dG := div_mul_cancel₀ _ hk.ne'
  intro i
  let e := ![-N.h0, N.h2 - N.h0, 0, N.h2] i
  let d := ![x 1 - x 0, x 2 - x 0, x 1 - x 4, x 2 - x 4] i
  let a := x 3 - x 6
  let u := chamberBackupView N
  have hd : 0 ≤ ⟪d, u⟫ := by
    fin_cases i
    · change 0 ≤ ⟪x 1 - x 0, u⟫
      rw [inner_sub_left, sub_nonneg]
      exact h01
    · change 0 ≤ ⟪x 2 - x 0, u⟫
      rw [inner_sub_left, sub_nonneg]
      exact h02
    · change 0 ≤ ⟪x 1 - x 4, u⟫
      rw [inner_sub_left, sub_nonneg]
      exact h41
    · change 0 ≤ ⟪x 2 - x 4, u⟫
      rw [inner_sub_left, sub_nonneg]
      exact h42
  have hgram := gramDepth_eq a d u e (N.h0 * k)
  have hpos := mul_nonneg hl.le hd
  rw [hgram, mul_add] at hpos
  change 0 ≤ e * (-(N.h0 * N.dG)) * ⟪a, a⟫ +
    l * gramDepthOffset a d u e (N.h0 * k)
  rwa [show e * (-(N.h0 * N.dG)) * ⟪a, a⟫ =
    l * (e * (N.h0 * k) * ⟪a, a⟫) by
      calc
        _ = e * N.h0 * (-N.dG) * ⟪a, a⟫ := by ring
        _ = _ := by rw [← hlk]; ring, add_comm]

/-- Joint failures on the front-diagonal chamber remain in this interval.
The offsets depend only on the five fixed Gram entries. -/
def ChamberJointBand (N : NF29 x) : Prop :=
  let floor := gramSchurFloor (x 3 - x 6) (x 4 - x 6) (x 5 - x 6)
  let t := ⟪x 3 - x 6, x 3 - x 6⟫
  affineConeLower floor (slope015023 N) (chamberJointOffset N) ≤ t ∧
    t ≤ affineConeUpper (gramCutoff015023 N) (slope015023 N) (chamberJointOffset N) ∧
    ∀ i, slope015023 N i = 0 → 0 ≤ chamberJointOffset N i

theorem chamberJointBand_of_not_lexAny (N : NF29 x) (hc : GramCutoffCell N)
    (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (hb : ChamberBackupCell N) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    ChamberJointBand N := by
  have hfirst := failureRows015023_of_not_lexAny N hc hf hn
  have hbackup := chamberBackup_affine N hc hb hn
  have hr i : 0 ≤ slope015023 N i * ⟪x 3 - x 6, x 3 - x 6⟫ + chamberJointOffset N i := by
    rw [chamberJointOffset, ← min_add_add_left, le_min_iff]
    exact ⟨hfirst i, hbackup i⟩
  have hu : ⟪x 3 - x 6, x 3 - x 6⟫ ≤ gramCutoff015023 N :=
    le_of_not_gt fun h => hn (lexAny_of_gramCutoff015023 N hc h)
  exact ((affineCone_iff _ _ _ _ _).1 ⟨gramSchurFloor_lt_nf29 N, hu, hr⟩).2


/-- The first and backup failure intervals overlap above the Schur floor. -/
def ChamberJointProjectedFailure (N : NF29 x) : Prop :=
  let floor := gramSchurFloor (x 3 - x 6) (x 4 - x 6) (x 5 - x 6)
  let lower := affineConeLower floor (slope015023 N) (chamberJointOffset N)
  let upper := affineConeUpper (gramCutoff015023 N) (slope015023 N) (chamberJointOffset N)
  floor < upper ∧ lower ≤ upper ∧ ∀ i, slope015023 N i = 0 → 0 ≤ chamberJointOffset N i

/-- Exact overlap criterion at fixed entries, including zero-slope rows. -/
theorem exists_chamberJointRows_iff (N : NF29 x) :
    (∃ t, gramSchurFloor (x 3 - x 6) (x 4 - x 6) (x 5 - x 6) < t ∧
      t ≤ gramCutoff015023 N ∧
      (∀ i, 0 ≤ slope015023 N i * t + offset015023 N i) ∧
      (∀ i, 0 ≤ slope015023 N i * t + chamberBackupOffset N i)) ↔
    ChamberJointProjectedFailure N := by
  let floor := gramSchurFloor (x 3 - x 6) (x 4 - x 6) (x 5 - x 6)
  let lower := affineConeLower floor (slope015023 N) (chamberJointOffset N)
  let upper := affineConeUpper (gramCutoff015023 N) (slope015023 N) (chamberJointOffset N)
  have hr (i : Fin 4) (t : ℝ) : 0 ≤ slope015023 N i * t + chamberJointOffset N i ↔
      0 ≤ slope015023 N i * t + offset015023 N i ∧
      0 ≤ slope015023 N i * t + chamberBackupOffset N i := by
    rw [chamberJointOffset, ← min_add_add_left, le_min_iff]
  constructor
  · rintro ⟨t, ht, hu, h₁, h₂⟩
    obtain ⟨hf, hl, htu, h0⟩ := (affineCone_iff floor _ t _ _).1
      ⟨ht, hu, fun i => (hr i t).2 ⟨h₁ i, h₂ i⟩⟩
    exact ⟨hf.trans_le htu, hl.trans htu, h0⟩
  · rintro ⟨hf, hl, h0⟩
    obtain ⟨hu, hcut, hrows⟩ :=
      (affineCone_iff floor _ upper _ _).2 ⟨hf, hl, le_rfl, h0⟩
    exact ⟨upper, hu, hcut, fun i => ((hr i upper).1 (hrows i)).1,
      fun i => ((hr i upper).1 (hrows i)).2⟩

theorem chamberJointProjectedFailure_of_band (N : NF29 x) (h : ChamberJointBand N) :
    ChamberJointProjectedFailure N :=
  ⟨(gramSchurFloor_lt_nf29 N).trans_le h.2.1, h.1.trans h.2.1, h.2.2⟩

end Minimality.H29
