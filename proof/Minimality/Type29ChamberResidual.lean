module

public import Minimality.Type29ChamberFiveCover
public import Minimality.RimOrder
public import Minimality.Type29WallCertificate
public import Minimality.Type29ChamberSingletonCover
public import Minimality.Type29ChamberTriangle
public import Minimality.Type29ChamberTriangle015
public import Minimality.Type29Chamber234Cover
public import Minimality.Type29ChamberPencilPair
public import Minimality.Type29ChamberFifthBand
public import Minimality.Type29ChamberFifthCollar
public import Minimality.Type29ChamberFifthRayFormula
public import Minimality.Type29ChamberFifthPentagon
public import Minimality.GenericAffineFeas
public import Minimality.Type29CellII41

@[expose] public section

/-! Residual metric bounds on the complementary type 29 shape regions. -/

set_option autoImplicit false
open Finset Filter
open scoped RealInnerProductSpace Topology
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S

namespace Minimality.H29

export Minimality.GenericAffineFeas (PositiveAffineInterval positiveAffineInterval_iff StrictAffinePlane
  strictAffinePlane_iff affine_pos_of_weak_lower)

variable {x : Fin 7 → ℝ³}

/-- The crossed bound excludes a leading-depth tie of all four vertices
of the common quartet. -/
theorem chamberQuartet_not_all_tied (N : NF29 x) (hOB : OB6 x)
    (hc : GramCutoffCell N) (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (hs : ChamberAxialSigns N) (h4 : chamberQAxis4 N ≤ 0) (h5 : 0 < chamberQAxis5 N)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    ¬ (⟪x 2, chamberQView N⟫ = ⟪x 6, chamberQView N⟫ ∧
      ⟪x 2, chamberQView N⟫ = ⟪x 1, chamberQView N⟫ ∧
      ⟪x 2, chamberQView N⟫ = ⟪x 3, chamberQView N⟫) := by
  rintro ⟨h26, h21, h23⟩
  have h56 := chamberQ_depth5_pos_of_mixed N hOB h4 h5
  have hqne : chamberQView N ≠ 0 := by
    intro he
    rw [he, inner_zero_left] at h56
    exact (lt_irrefl 0) h56
  have hu : ⟪chamberQView N, N.u015_023 x⟫ ≤ 0 := by
    have hproj := (exists_failure015023_iff N hc).1 ⟨_, gramSchurFloor_lt_nf29 N,
      failureRows015023_of_not_lexAny N hc hf hn⟩
    rw [chamberQView, inner_neg_left, neg_nonpos, crossingDirection015023 N]
    exact crossed015023_nonneg N hproj hs.1
  apply chamber_axial_contradiction N hs hqne hu
  · rw [← real_inner_comm, inner_sub_left, h23, sub_self]
  · rw [← real_inner_comm, inner_sub_left, ← h21, h26]
    rw [← real_inner_comm, inner_sub_left] at h56
    exact h56.le
  · rw [← real_inner_comm, inner_sub_left, ← h23, h26, sub_self]

/-- The residual uses the mixed-ray depth bounds, the nonnegative-axis
axial cover, and the common interval of the first and backup views. -/
def Hole29R21 (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  Hole29R20 x N ∧ (GramCutoffCell N → FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x) →
    (ChamberQFiveCell N ∧ ChamberQOtherCell N ∨
      N.a2 < 0 ∧ N.h0 < N.h2 ∧ chamberQAxis4 N < 0) →
    ChamberAxialSigns N → chamberQAxis4 N ≤ 0 → 0 < chamberQAxis5 N →
      0 ≤ ⟪chamberQView N, x 3 - x 6⟫ ∧ ⟪chamberQView N, x 2 - x 1⟫ ≤ 0 ∧
        (chamberQAxis4 N < 0 → ¬ (ChamberEdge21Strict N ∨ ChamberLowEdge21 N) ∧
          (N.s * N.b2 ≠ N.t * N.a2 → ¬ ChamberEdge21Signs N))) ∧
  (GramCutoffCell N → FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x) →
    N.a2 < 0 → N.h0 < N.h2 → ChamberAxialSigns N → chamberQAxis4 N < 0) ∧
  (GramCutoffCell N → FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x) →
    ChamberBackupCell N → ChamberJointBand N)

theorem type29_rupert_or_holeR21 (N : NF29 x) (hK1 : K1_29 N) (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨ Hole29R21 x N :=
  (type29_rupert_or_holeR20 N hK1 hZ hOB).imp id fun h => by
    have hn := (hole29_of_hole29R7 h.1.1.1.1.1.1.1.1.1.1).2.2.2.2.2.1
    refine ⟨h, fun hc hf hcell hs h4 h5 => ?_, fun hc hf ha h02 hs => ?_, fun hc hf hb => ?_⟩
    · obtain ⟨hq, hq'⟩ : ChamberQFiveCell N ∧ ChamberQOtherCell N := by
        rcases hcell with hcell | ⟨ha, h02, h4'⟩
        · exact hcell
        by_cases hcross : N.s * N.b2 = N.t * N.a2
        · exact chamberQFiveCells_of_coplanar N ha h02 h4' h5 hcross
            (chamberQuartet_not_all_tied N hOB hc hf hs h4 h5 hn)
        · exact chamberQFiveCells_of_shape N ha h02 h4' h5 hcross
      obtain ⟨h36, h21⟩ := chamberFive_depths_of_not_lexAny N hOB hc hf hq hq' hs h4 h5 hn
      refine ⟨h36, h21, fun h4' => ?_⟩
      have hstrict : ¬ ChamberEdge21Strict N := fun he =>
        h.2 hc hf ⟨hq, hq', hs, h4, h5, he.1, he.2.imp (fun he4 => ⟨he4, h4'⟩) id⟩
      refine ⟨fun he => he.elim hstrict (fun hlow =>
        hn (lexAny_of_chamberLowEdge21 N hOB hq' h4' h5.le hlow h36 h21)), fun hcross he => ?_⟩
      exact hstrict (chamberEdge21Strict_of_noncoplanar N hcross he)
    · exact lt_of_not_ge fun h4 => hn (lexAny_of_chamber_nonneg_axis4 N hOB hc hf ha h02 hs h4)
    · exact chamberJointBand_of_not_lexAny N hc hf hb hn

/-- The 1456 × 234 branch supplies its five-cone obstruction and constant
Gram row, and excludes the common three-view certificate region. -/
def Hole29R22 (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  Hole29R21 x N ∧ (Chamber234Cell N → Chamber234Failure N ∧
    0 ≤ chamber234Axis4 N * ⟪x 4 - x 6, x 4 - x 6⟫ +
      N.D234 * ⟪x 4 - x 6, x 5 - x 6⟫) ∧
  (GramCutoffCell N → FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x) →
    ChamberBackupCell N → Chamber234Cell N → ¬ Chamber234Cover N)

theorem type29_rupert_or_holeR22 (N : NF29 x) (hK1 : K1_29 N) (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨ Hole29R22 x N :=
  (type29_rupert_or_holeR21 N hK1 hZ hOB).imp id fun h => by
    have hn := (hole29_of_hole29R7 h.1.1.1.1.1.1.1.1.1.1.1).2.2.2.2.2.1
    exact ⟨h, (fun hc => ⟨chamber234_failure_of_not_lexAny N hc hn,
      chamber234_gram_bound_of_not_lexAny N hc hn⟩),
      fun hc hf hb h234 hcert => hn (lexAny_of_chamber234Cover N hOB hc hf hb h234 hcert)⟩

/-- On the height wall the facet 234 polynomial is strictly negative
by the normal-form orientation inequality for edge 24. -/
theorem chamberQ_projected24_of_height_eq (N : NF29 x) (he : N.h0 = N.h2) :
    N.b2 * N.P4 + (N.a2 + N.h2 - 1) * N.P5 < 0 := by
  have hid : N.b2 * N.P4 + (N.a2 + N.h2 - 1) * N.P5 =
      -(N.h2 * (N.a0 * N.b2 + (1 - N.h2 - N.a2) * N.b0 - N.b2 * (1 - N.h0))) := by
    unfold NF29.P4 NF29.P5
    rw [he]
    ring
  rw [hid]
  exact neg_neg_of_pos (mul_pos N.hh2 N.hE24)

/-- In the weakly lower-height chamber, the Q facing of facet 234 is nonpositive
on every remaining shape. Positive facing gives a triangular silhouette. -/
def Hole29R23 (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  Hole29R22 x N ∧ (N.h0 ≤ N.h2 → N.b2 * N.P4 + (N.a2 + N.h2 - 1) * N.P5 ≤ 0)

theorem type29_rupert_or_holeR23 (N : NF29 x) (hK1 : K1_29 N) (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨ Hole29R23 x N := by
  by_cases hR : IsRupert (univ.image x)
  · exact Or.inl hR
  rcases type29_rupert_or_holeR22 N hK1 hZ hOB with h | h
  · exact (hR h).elim
  refine Or.inr ⟨h, fun h02 => ?_⟩
  rcases h02.eq_or_lt with he | h02
  · exact (chamberQ_projected24_of_height_eq N he).le
  apply le_of_not_gt
  intro hp
  have h5 : chamberQAxis5 N < 0 :=
    lt_of_not_ge fun h5 => (not_lt_of_ge hp.le) (chamberQ_projected24 N h5)
  exact hR (isRupert_of_chamber_negative_axis5_triangle N h02 h5 hp)

private theorem sigma_V (N : NF29 x) : N.sigma.V = -N.V := by
  unfold NF29.V
  change N.h2 * (1 - N.b0 - N.a0) - N.h0 * (1 - N.b2 - N.a2) = _
  ring

private theorem sigma_not_Z (hZ : ¬ Z29 x) : ¬ Z29 (x ∘ sigma29) := by
  rintro ⟨h35, h34, h54⟩
  exact hZ ⟨h34, h35, (real_inner_comm _ _).trans h54⟩

private theorem sigma_OB (hOB : OB6 x) : OB6 (x ∘ sigma29) :=
  ⟨hOB.2.1, hOB.1, (real_inner_comm _ _).le.trans hOB.2.2⟩

/-- The remaining solid must satisfy the chamber restrictions in both
labelings of the obtuse corner. -/
def Hole29R24 (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  Hole29R23 x N ∧ Hole29R23 (x ∘ sigma29) N.sigma

theorem type29_rupert_or_holeR24 (N : NF29 x) (hK1 : K1_29 N) (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨ Hole29R24 x N := by
  rcases type29_rupert_or_holeR23 N hK1 hZ hOB with h | h
  · exact Or.inl h
  have hk' : K1_29 N.sigma := by
    unfold K1_29
    rw [sigma_V]
    rcases hK1 with ⟨ha, hb, hv⟩ | ⟨ha, hb, hv⟩
    · exact Or.inr ⟨hb, ha, neg_pos.mpr hv⟩
    · exact Or.inl ⟨hb, ha, neg_neg_of_pos hv⟩
  rcases type29_rupert_or_holeR23 N.sigma hk' (sigma_not_Z hZ) (sigma_OB hOB) with h' | h'
  · exact Or.inl (by simpa only [image_sigma29] using h')
  · exact Or.inr ⟨h, h'⟩

/-- The negative second-axis residual is a single weak depth cone.
The fourth depth is negative. When t < 1 the fifth depth is positive. -/
def ChamberNegativeResidual (N : NF29 x) : Prop :=
  N.h0 < N.h2 → chamberQAxis5 N < 0 →
    ChamberNegativeFailure N ∧ ⟪chamberQView N, x 4 - x 6⟫ < 0 ∧
      (N.t < 1 → 0 < ⟪chamberQView N, x 5 - x 6⟫)

/-- Apply the negative second-axis reduction in both labelings. -/
def Hole29R25 (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  Hole29R24 x N ∧ ChamberNegativeResidual N ∧ ChamberNegativeResidual N.sigma

private theorem notLex_of_holeR23 (N : NF29 x) (h : Hole29R23 x N) :
    ¬ LexAny29 (s0x_fac29 N.facets) :=
  (hole29_of_hole29R7 h.1.1.1.1.1.1.1.1.1.1.1.1.1).2.2.2.2.2.1

private theorem negativeResidual_of_holeR23 (N : NF29 x) (h : Hole29R23 x N) :
    ChamberNegativeResidual N := by
  intro h02 h5
  have hfail := chamberNegative_failure_of_not_lexAny N h02 h5 (h.2 h02.le)
    (notLex_of_holeR23 N h)
  exact ⟨hfail, hfail.transverse N h5.le⟩

theorem type29_rupert_or_holeR25 (N : NF29 x) (hK1 : K1_29 N) (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨ Hole29R25 x N :=
  (type29_rupert_or_holeR24 N hK1 hZ hOB).imp id fun h =>
    ⟨h, negativeResidual_of_holeR23 N h.1, negativeResidual_of_holeR23 N.sigma h.2⟩

/-- The axis wall has a metric obstruction and a two-view shape exclusion. -/
def ChamberAxis5WallResidual (N : NF29 x) : Prop :=
  N.h0 < N.h2 → chamberQAxis5 N = 0 → N.P5 < N.D02 →
    ChamberNegativeFailure N ∧
    ((1 - N.t) * ⟪x 4 - x 6, x 4 - x 6⟫ + N.t * ⟪x 4 - x 6, x 5 - x 6⟫ ≤ 0) ∧
    (GramCutoffCell N → FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x) →
      0 ≤ chamberFirst5 N → (1 - N.t) * chamberFirst5 N ≤ N.t * chamberFirst4 N)

def Hole29R26 (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  Hole29R25 x N ∧ ChamberAxis5WallResidual N ∧ ChamberAxis5WallResidual N.sigma

private theorem axis5WallResidual_of_holeR23 (N : NF29 x) (h : Hole29R23 x N) (hOB : OB6 x) :
    ChamberAxis5WallResidual N := by
  intro h02 h5 ht
  have hn := notLex_of_holeR23 N h
  have hfail := chamberNegative_failure_of_axis5_eq N h02 h5 ht hn
  refine ⟨hfail, hfail.axis5_gram N h5, fun hc hf hu => le_of_not_gt fun hcmp => ?_⟩
  exact hn (lexAny_of_chamberAxis5WallCover N hOB hc hf h02 h5 ht hu hcmp)

theorem type29_rupert_or_holeR26 (N : NF29 x) (hK1 : K1_29 N) (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨ Hole29R26 x N :=
  (type29_rupert_or_holeR25 N hK1 hZ hOB).imp id fun h =>
    ⟨h, axis5WallResidual_of_holeR23 N h.1.1 hOB,
      axis5WallResidual_of_holeR23 N.sigma h.1.2 (sigma_OB hOB)⟩

/-- The triangular 023 sector is excluded in both corner labelings. -/
def Hole29R27 (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  Hole29R26 x N ∧ ¬ Chamber023Triangle N ∧ ¬ Chamber023Triangle N.sigma

theorem type29_rupert_or_holeR27 (N : NF29 x) (hK1 : K1_29 N) (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨ Hole29R27 x N := by
  by_cases hR : IsRupert (univ.image x)
  · exact Or.inl hR
  rcases type29_rupert_or_holeR26 N hK1 hZ hOB with h | h
  · exact (hR h).elim
  refine Or.inr ⟨h, fun ht => hR (isRupert_of_chamber023Triangle N ht), fun ht => hR ?_⟩
  simpa only [image_sigma29] using isRupert_of_chamber023Triangle N.sigma ht

/-- Failure on the fifth-edge quadrilateral forces both depth rows.
The four-view certificate can then rule out all five 02465 cones. -/
def ChamberCapFiveResidual (N : NF29 x) : Prop :=
  ((1 < N.t ∧ (1 - N.t) * N.P4 < N.s * N.P5 ∧
      (1 - N.t) * N.dG < N.s * N.dG4 ∧ N.D234 ≤ N.del2) ∨
    (N.t = 1 ∧ 0 < N.dG4 ∧ (N.b2 + N.h2 < 0 ∨ (N.a2 < 0 ∧ N.b2 + N.h2 < 1)))) →
    (⟪x 3, x 5 - x 6⟫ ≤ ⟪x 2, x 5 - x 6⟫ ∧
      ⟪x 4, x 5 - x 6⟫ ≤ ⟪x 2, x 5 - x 6⟫) ∧
    (GramCutoffCell N → FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x) →
      ChamberBackupCell N → Chamber234Cell N → ¬ Chamber234CapFiveCover N)

def Hole29R28 (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  Hole29R27 x N ∧ ¬ Chamber015023Triangle N ∧ ¬ Chamber015023Triangle N.sigma ∧
    ChamberCapFiveResidual N ∧ ChamberCapFiveResidual N.sigma

private theorem capFiveResidual_of_holeR23 (N : NF29 x) (h : Hole29R23 x N) (hOB : OB6 x) :
    ChamberCapFiveResidual N := by
  intro hsector
  have hdepth (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
      ⟪x 3, x 5 - x 6⟫ ≤ ⟪x 2, x 5 - x 6⟫ ∧
      ⟪x 4, x 5 - x 6⟫ ≤ ⟪x 2, x 5 - x 6⟫ := by
    rcases hsector with h | ⟨ht, hdG, hb⟩
    · exact chamberCapFive_depths_of_not_lexAny N
        (ChamberCapFiveQuad.toTilt N ((chamberCapFiveQuad_iff N).mpr h)) hn
    · by_cases hneg : N.b2 + N.h2 < 0
      · exact chamberCapFive_depths_of_not_lexAny N (chamberCapFiveTilt_at_t_one N ht hdG hneg) hn
      · obtain ⟨ha, hlt⟩ := hb.resolve_left hneg
        exact fifthEdge_mixed_wall_depths N ht ha hdG (le_of_not_gt hneg) hlt hOB hn
  have hn := notLex_of_holeR23 N h
  exact ⟨hdepth hn, fun hc hf hb h234 hs =>
    hn (lexAny_of_chamber234CapFiveCover N hOB hc hf hb h234 (fun hn => (hdepth hn).2) hs)⟩

theorem type29_rupert_or_holeR28 (N : NF29 x) (hK1 : K1_29 N) (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨ Hole29R28 x N := by
  by_cases hR : IsRupert (univ.image x)
  · exact Or.inl hR
  rcases type29_rupert_or_holeR27 N hK1 hZ hOB with h | h
  · exact (hR h).elim
  refine Or.inr ⟨h, fun ht => hR (isRupert_of_chamber015023Triangle N ht), ?_,
    capFiveResidual_of_holeR23 N h.1.1.1.1 hOB,
    capFiveResidual_of_holeR23 N.sigma h.1.1.1.2 (sigma_OB hOB)⟩
  intro ht
  apply hR
  simpa only [image_sigma29] using isRupert_of_chamber015023Triangle N.sigma ht

/-- The negative-axis quadrilateral bounds the height on the open
negative half of the pencil and on the wall where that rim persists. -/
def ChamberQHeightResidual (N : NF29 x) : Prop :=
  N.h0 < N.h2 →
    (chamberQAxis5 N < 0 ∨ (chamberQAxis5 N = 0 ∧ N.P5 < N.D02)) →
    N.b2 + N.t * (N.h2 - 1) ≤ 0 ∧
      (N.t ≤ N.D234 → N.b2 + N.t * N.h2 ≤ 0)

private theorem qHeightResidual_of_obstructions (N : NF29 x) (hOB : OB6 x)
    (hn : ChamberNegativeResidual N) (hw : ChamberAxis5WallResidual N) :
    ChamberQHeightResidual N := by
  intro h02 ha
  rcases ha with h5 | ⟨h5, hp⟩
  · exact (hn h02 h5).1.height_bound N hOB h5.le
  · exact (hw h02 h5 hp).1.height_bound N hOB h5.le

/-- The open fifth-edge region and the portion of its tangent wall
where the same 1235 tilt can be obtained. -/
def ChamberFifth1235Sector (N : NF29 x) : Prop :=
  (N.t < 1 ∧ (1 - N.t) * N.P4 ≤ N.s * N.P5 ∧ (1 - N.t) * N.dG ≤ N.s * N.dG4) ∨
  (N.t = 1 ∧ 0 < N.dG4 ∧ N.b2 + N.h2 < 0)

private theorem fifth1235Sector_tilt (N : NF29 x) (h : ChamberFifth1235Sector N) :
    N.t ≤ 1 ∧ ChamberFifth1235LexTilt N := by
  rcases h with h | ⟨ht, hdG, hb⟩
  · exact ⟨h.1.le, chamberFifth1235LexTilt_of_t_lt_one N h.1 h.2.1 h.2.2⟩
  · exact ⟨ht.le, ChamberFifth1235Tilt.toLexTilt N (chamberFifth1235Tilt_at_t_one N ht hdG hb)⟩

/-- Failure of the 1235 comparison and its backup certificates. -/
def ChamberFifth1235Residual (N : NF29 x) : Prop :=
  N.a2 < 0 → ChamberFifth1235Sector N →
    ¬ ChamberFifth1235Comparison N ∧ ¬ ChamberFifthPentagonCover N

/-- On this part of the tangent wall, a remaining shape has
`D234 ≥ 1` and an upper bound on `s`. -/
theorem ChamberFifth1235Residual.wall_bounds (N : NF29 x)
    (h : ChamberFifth1235Residual N) (ha : N.a2 < 0) (ht : N.t = 1)
    (hdG : 0 < N.dG4) (hb : N.b2 + N.h2 < 0) :
    1 ≤ N.D234 ∧ N.s ≤ -N.a2 / N.h2 := by
  have hc := (h ha (Or.inr ⟨ht, hdG, hb⟩)).1
  have hp : N.s ≤ NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t := by
    dsimp only [NF29.P2_sp]
    rw [ht]
    nlinarith only [mul_neg_of_pos_of_neg N.hs hb]
  have hD : 1 ≤ N.D234 := le_of_not_gt fun hD =>
    hc (Or.inl ⟨hp, Or.inl (ht ▸ hD)⟩)
  have hs : N.s * N.h2 ≤ -N.a2 := by
    by_contra! hh
    exact hc (Or.inl ⟨hp, Or.inr (by linarith only [hh])⟩)
  exact ⟨hD, (le_div_iff₀ N.hh2).2 hs⟩

/-- The depth constraints imposed by the double-negative facing sector. -/
def ChamberFifth0153Residual (N : NF29 x) : Prop :=
  N.a2 < 0 → ChamberFifth0153 N →
    let v := x 5 - x 6
    (⟪x 1, v⟫ ≤ ⟪x 0, v⟫ ∧ ⟪x 3, v⟫ ≤ ⟪x 0, v⟫ ∧ ⟪x 1, v⟫ ≤ ⟪x 5, v⟫) ∧
      ¬ ChamberFifth0153Cover N

/-- The two angle cases still possible in a singleton cap interval. -/
def FifthEdgeSingletonResidual (N : NF29 x) : Prop :=
  N.t < 1 →
    let D := fifthEdgeCapDistances N ((1 - N.t) / N.s)
    sInf D = sSup D →
      ⟪x 3-x 6,x 4-x 6⟫ = 0 ∧
        ((⟪x 3-x 6,x 5-x 6⟫ = 0 ∧ ⟪x 4-x 6,x 5-x 6⟫ < 0 ∧
            ¬ ChamberQuadCoverWithGramZeros N {3,4}) ∨
         (⟪x 3-x 6,x 5-x 6⟫ < 0 ∧ ⟪x 4-x 6,x 5-x 6⟫ = 0 ∧
            ¬ ChamberQuadCoverWithGramZeros N {3,5}))

open Chamber234Cert in
theorem fifthEdge_singleton_residual (N : NF29 x) (hZ : ¬ Z29 x) (hOB : OB6 x)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) : FifthEdgeSingletonResidual N := by
  intro ht
  dsimp only
  intro he
  obtain ⟨h34, h35 | h45⟩ := (fifthEdge_singleton_iff N ht hOB).1 he
  · refine ⟨h34, Or.inl ⟨h35, lt_of_le_of_ne hOB.2.2 (fun hz => hZ ⟨h34,h35,hz⟩), ?_⟩⟩
    intro hc
    apply hn (lexAny_of_chamberQuadCoverWithGramZeros N hOB {3,4} ?_ hc)
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact h34
    · exact h35
  · refine ⟨h34, Or.inr ⟨lt_of_le_of_ne hOB.2.1 (fun hz => hZ ⟨h34,hz,h45⟩), h45, ?_⟩⟩
    intro hc
    apply hn (lexAny_of_chamberQuadCoverWithGramZeros N hOB {3,5} ?_ hc)
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact h34
    · exact h45

/-- The fourth-edge 1234 obstruction, including a strip about the 465 wall. -/
def ChamberFourth1234Residual (N : NF29 x) : Prop :=
  ChamberFourth1234Depth N → ¬ ChamberFourth1234 N

/-- The chamber in the canonical K1a labeling. The established restrictions
apply in both corner frames, including the negative-pencil height cut and
the edge 14 / facet 346 cover and the fifth-edge 1235 comparison. -/
def Chamber29Remaining (N : NF29 x) : Prop :=
  (N.a2 < 0 ∧ 0 < N.b0 ∧ N.V < 0) ∧ Hole29R28 x N ∧
    ChamberQHeightResidual N ∧ ChamberQHeightResidual N.sigma ∧
    ¬ ChamberPencilPair N ∧ ¬ ChamberPencilPair N.sigma ∧
    ChamberFifth1235Residual N ∧ ChamberFifth1235Residual N.sigma ∧
    ¬ ChamberPentagonCover N ∧ ¬ ChamberPentagonCover N.sigma ∧
    ¬ ChamberFifth1435 N ∧ ¬ ChamberFifth1435 N.sigma ∧
    ChamberFifth0153Residual N ∧ ChamberFifth0153Residual N.sigma ∧
    (N.t < 1 → ¬ FifthEdgeIntervalFit N) ∧
    (N.sigma.t < 1 → ¬ FifthEdgeIntervalFit N.sigma) ∧
    ¬ FifthEdgeBaseCapFit x ∧
    (N.t < 1 → ¬ FifthEdgeIntervalBandCover N) ∧
    (N.sigma.t < 1 → ¬ FifthEdgeIntervalBandCover N.sigma) ∧
    FifthEdgeSingletonResidual N ∧ FifthEdgeSingletonResidual N.sigma ∧
    ChamberFourth1234Residual N ∧ ChamberFourth1234Residual N.sigma ∧
    ¬ ChamberFourth0143 N ∧ ¬ ChamberFourth0143 N.sigma

/-- A neighborhood of the whole six-vertex hull is uniformly covered.
Every remaining cap is a positive distance from that hull. -/
theorem Chamber29Remaining.fifthEdge_cap_separation (N : NF29 x)
    (h : Chamber29Remaining N) :
    ∃ ε > 0, (∀ p ∈ fifthEdgeBaseHull x, ε ≤ dist (x 6) p) ∧
      ∀ y : ℝ³, (∃ p ∈ fifthEdgeBaseHull x, dist y p < ε) →
        IsRupertPair (convexHull ℝ (Set.range (Function.update x 6 y))) (fifthEdgeBaseHull x) := by
  obtain ⟨ε, hε, hcollar⟩ := fifthEdge_base_cap_collar N
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfit, _⟩ := h
  refine ⟨ε, hε, fun p hp => le_of_not_gt fun hlt => hfit ?_, hcollar⟩
  simpa only [FifthEdgeBaseCapFit, Function.update_eq_self] using hcollar (x 6) ⟨p, hp, hlt⟩

/-- Below the wall the unresolved interval fits have only two possible
outer endpoints. When the cap collapses, the six fixed vertices give the
outer hull. Otherwise the outer cap has a right angle at 6. -/
theorem Chamber29Remaining.fifthEdge_near_endpoint (N : NF29 x)
    (h : Chamber29Remaining N) (ht : N.t < 1) (hOB : OB6 x) :
    let r := (1 - N.t) / N.s
    let w := (x 1 - x 4) + r • (x 5 - x 1)
    let a := sInf (fifthEdgeCapDistances N r)
    let C := ⟪x 3 - x 5, x 4 - x 5⟫
    (C ≤ 0 ∧ ¬ FifthEdgeEndpointFit N) ∨
      (0 < C ∧ 0 < a ∧ ⟪x 3 - (x 5 - a • w), x 4 - (x 5 - a • w)⟫ = 0 ∧
        ¬ FifthEdgeIntervalFit N) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hfit, _⟩ := h
  rcases Minimality.H29.fifthEdge_near_endpoint N ⟨N.s, mem_fifthEdgeCapDistances N ht hOB⟩ with
    ⟨ha, hC⟩ | ⟨ha, hC, he⟩
  · refine Or.inl ⟨hC, fun hf => hfit ht ?_⟩
    unfold FifthEdgeIntervalFit
    dsimp only
    rw [ha, fifthRayHull_zero]
    exact hf
  · exact Or.inr ⟨hC, ha, he, hfit ht⟩

/-- In the remaining chamber below the wall, the far cap is on
an active boundary and its inner shadow still has to be fitted. -/
theorem Chamber29Remaining.fifthEdge_far_endpoint (N : NF29 x)
    (h : Chamber29Remaining N) (ht : N.t < 1) (hOB : OB6 x) :
    FifthEdgeFarWall N ∧ ¬ FifthEdgeIntervalFit N := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hfit, _⟩ := h
  exact ⟨fifthEdge_far_wall N ht hOB, hfit ht⟩

/-- The unresolved fit below the wall can be posed entirely with
the explicit endpoint formulas. -/
theorem Chamber29Remaining.fifthEdge_explicit_fit (N : NF29 x)
    (h : Chamber29Remaining N) (ht : N.t < 1) (hOB : OB6 x) :
    ¬ FifthEdgeExplicitIntervalFit N := by
  intro hf
  exact (Chamber29Remaining.fifthEdge_far_endpoint N h ht hOB).2
    ((fifthEdge_explicitIntervalFit_iff N ht hOB).1 hf)

/-- The two upper vertices obey coupled height bounds at every
canonical K1a point, including below the 124 wall. -/
theorem Chamber29Remaining.cap_height_bounds (N : NF29 x) (h : Chamber29Remaining N) :
    N.b0 + N.h0 < 1 + (1-N.t)/N.s * (-N.a0) ∧
    N.b2 + N.h2 < 1 + (1-N.t)/N.s * (-N.a2) := by
  let r := (1-N.t)/N.s
  have hr : N.s*r = 1-N.t := by dsimp [r]; field_simp [N.hs.ne']
  have h0 : 0 < 1-N.b0-N.h0-r*N.a0 := by
    apply pos_of_mul_pos_right _ N.hs.le
    have he := congrArg (fun z : ℝ => z*N.a0) hr
    nlinarith only [N.d035,he]
  have hDG : 0 < -N.a0*(1-N.b2-N.h2) + N.a2*(1-N.b0-N.h0) := by
    nlinarith only [N.hDG5]
  have h2 : 0 < 1-N.b2-N.h2-r*N.a2 := by
    apply pos_of_mul_pos_right _ (neg_nonneg.mpr N.ha0.le)
    have hp := mul_neg_of_neg_of_pos h.1.1 h0
    nlinarith only [hDG,hp]
  exact ⟨by linarith only [h0],by linarith only [h2]⟩

/-- On and above the 124 wall both lateral-height sums are below one. -/
theorem Chamber29Remaining.height_sums_lt_one (N : NF29 x)
    (h : Chamber29Remaining N) (ht : 1 ≤ N.t) :
    N.b0 + N.h0 < 1 ∧ N.b2 + N.h2 < 1 := by
  have hr := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) N.hs.le
  obtain ⟨h0,h2⟩ := Chamber29Remaining.cap_height_bounds N h
  exact ⟨h0.trans_le (by linarith only [mul_nonpos_of_nonpos_of_nonneg hr (neg_nonneg.mpr N.ha0.le)]),
    h2.trans_le (by linarith only [mul_nonpos_of_nonpos_of_nonneg hr (neg_nonneg.mpr h.1.1.le)])⟩

/-- The 023 coefficient is strictly positive on and above the 124 wall.
The quantitative slope bound also applies below the wall. -/
theorem Chamber29Remaining.dG4_slope_lower_bound (N : NF29 x)
    (h : Chamber29Remaining N) : (N.t-1)/N.s * N.D02 < N.dG4 := by
  let r := (1-N.t)/N.s
  obtain ⟨h0,h2⟩ := Chamber29Remaining.cap_height_bounds N h
  have h₀ : 0 < 1-N.b0-N.h0-r*N.a0 := by
    change N.b0 + N.h0 < 1 + r * (-N.a0) at h0
    linarith only [h0]
  have h₂ : 0 < 1-N.b2-N.h2-r*N.a2 := by
    change N.b2 + N.h2 < 1 + r * (-N.a2) at h2
    linarith only [h2]
  have he : N.dG4 + r*N.D02 =
      N.b0*(1-N.b2-N.h2-r*N.a2) - N.b2*(1-N.b0-N.h0-r*N.a0) := by
    dsimp only [NF29.dG4,NF29.D02]
    ring
  have hp := sub_pos.mpr ((mul_neg_of_neg_of_pos N.hb2 h₀).trans (mul_pos h.1.2.1 h₂))
  have hr : (N.t-1)/N.s = -r := by dsimp [r]; rw [← neg_div]; congr 1; ring
  rw [hr]
  nlinarith only [he,hp]

theorem Chamber29Remaining.dG4_pos_of_t_ge_one (N : NF29 x)
    (h : Chamber29Remaining N) (ht : 1 ≤ N.t) : 0 < N.dG4 :=
  (mul_nonneg (div_nonneg (sub_nonneg.mpr ht) N.hs.le) N.hDD.le).trans_lt
    (Chamber29Remaining.dG4_slope_lower_bound N h)

/-- The cap excess contributes a strictly negative lateral term to D234. -/
theorem D234_lt_t_del2 (N : NF29 x) : N.D234 < N.t*N.del2 := by
  dsimp only [NF29.D234,NF29.del2]
  nlinarith only [mul_neg_of_neg_of_pos N.hb2 (sub_pos.mpr N.hst)]

theorem D234_lt_del2_below_wall (N : NF29 x) (ht : N.t < 1) : N.D234 < N.del2 := by
  have hd : 0 < N.del2 := by dsimp [NF29.del2]; linarith only [N.t345_2]
  exact (D234_lt_t_del2 N).trans (by simpa only [one_mul] using mul_lt_mul_of_pos_right ht hd)

/-- Height reversal orders the two base determinants and tightens
the upper bound on the cap determinant at 234. -/
theorem Chamber29Remaining.height_reversal_determinants (N : NF29 x)
    (h : Chamber29Remaining N) (he : N.h2 ≤ N.h0) :
    N.del2 < N.del0 ∧ N.P5 < N.P4 ∧ N.D234 < N.t*N.del0 ∧
      N.D234 < NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t := by
  have hd : 0 < N.del2 := by dsimp [NF29.del2]; linarith [N.t345_2]
  have hV : N.V = N.h0*N.del2 - N.h2*N.del0 := by
    dsimp [NF29.V, NF29.del0, NF29.del2]
    ring
  have hdel : N.del2 < N.del0 := by
    apply lt_of_mul_lt_mul_left _ N.hh2.le
    nlinarith only [hV, h.1.2.2, mul_le_mul_of_nonneg_right he hd.le]
  have hP : N.V = (N.h0-N.h2) + N.P5-N.P4 := by
    dsimp [NF29.V, NF29.P4, NF29.P5]
    ring
  have hD' := (D234_lt_t_del2 N).trans (mul_lt_mul_of_pos_left hdel N.ht)
  have hP0 : N.t*N.del0 < NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t := by
    dsimp [NF29.del0,NF29.P0_sp]
    nlinarith only [mul_pos h.1.2.1 (sub_pos.mpr N.hst)]
  exact ⟨hdel,by linarith only [hP,h.1.2.2,he],hD',hD'.trans hP0⟩

/-- The two backward fifth-edge facings give an upper bound on the
cap coordinate and order the main determinants of the 0153 sector. -/
theorem Chamber29Remaining.double_negative_shape_bounds (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) :
    N.s < (1-N.t)*(N.a2-N.a0)/(N.b0-N.b2) ∧
    -N.a2 + N.b0-N.b2 < -N.a0 ∧ N.P5 < N.P4 ∧
    N.del2 < N.del0 ∧
    N.D234 < NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t ∧
    NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.del0 ∧ N.dG4 < N.DG5 := by
  obtain ⟨ht,h012,h023⟩ := hc
  have ha := h.1.1
  have hb := h.1.2.1
  let r := (1-N.t)/N.s
  have hr : 0 < r := div_pos (sub_pos.mpr ht) N.hs
  have hr' : r < 1 := (div_lt_one N.hs).2 (by linarith [N.hst])
  have hsr : N.s*r = 1-N.t := by dsimp [r]; field_simp [N.hs.ne']
  have h012' : N.P5 < r*N.P4 := by
    apply lt_of_mul_lt_mul_left _ N.hs.le
    nlinarith only [h012,congrArg (fun z : ℝ => z*N.P4) hsr]
  have h023' : N.dG4 < r*N.dG := by
    apply lt_of_mul_lt_mul_left _ N.hs.le
    nlinarith only [h023,congrArg (fun z : ℝ => z*N.dG) hsr]
  have hp : 0 < N.P4 := by simpa [NF29.P4,mul_comm] using N.hF5
  have hP : N.P5 < N.P4 := h012'.trans (by nlinarith only [mul_pos (sub_pos.mpr hr') hp])
  let B := N.b0+r*N.a0
  let C := N.b2+r*N.a2
  have hf : N.P5-r*N.P4 = N.h2*B-N.h0*C := by
    dsimp [NF29.P4,NF29.P5,B,C]
    ring
  have hg : N.dG4-r*N.dG = (1-N.h2)*B-(1-N.h0)*C := by
    dsimp [NF29.dG,NF29.dG4,B,C]
    ring
  have hBC : B < C := by
    linarith only [hf,hg,h012',h023']
  have hC : C < 0 := add_neg N.hb2 (mul_neg_of_pos_of_neg hr ha)
  have hB := hBC.trans hC
  have hgap : N.b0-N.b2 < r*(N.a2-N.a0) := by
    dsimp [B,C] at hBC
    nlinarith only [hBC]
  have hlat : 0 < N.b0-N.b2 := sub_pos.mpr (N.hb2.trans hb)
  have haGap : 0 < N.a2-N.a0 := pos_of_mul_pos_right (hlat.trans hgap) hr.le
  have hcoords : -N.a2+N.b0-N.b2 < -N.a0 := by
    nlinarith only [hgap,mul_pos (sub_pos.mpr hr') haGap]
  have hs : N.s < (1-N.t)*(N.a2-N.a0)/(N.b0-N.b2) := by
    apply (lt_div_iff₀ hlat).2
    nlinarith only [mul_lt_mul_of_pos_left hgap N.hs,
      congrArg (fun z : ℝ => z*(N.a2-N.a0)) hsr]
  have hdel : N.del2 < N.del0 := by
    by_cases he : N.h2 ≤ N.h0
    · exact (Chamber29Remaining.height_reversal_determinants N h he).1
    · dsimp [NF29.del0,NF29.del2]
      linarith only [lt_of_not_ge he,hcoords]
  let S := N.s+N.t-1
  have hS : 0 < S := sub_pos.mpr N.hst
  have hp0 : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.t*N.del0 + N.b0*S := by
    dsimp [NF29.P0_sp,NF29.del0,S]
    ring
  have hd234 : N.D234 = N.t*N.del2+N.b2*S := by
    dsimp [NF29.D234,NF29.del2,S]
    ring
  have hDP : N.D234 < NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t := by
    linarith only [hp0,hd234,mul_lt_mul_of_pos_left hdel N.ht,
      mul_pos hlat hS]
  have hPdel : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.del0 := by
    have h0 := (Chamber29Remaining.cap_height_bounds N h).1
    have he : S = N.s*(1-r) := by dsimp [S]; nlinarith only [hsr]
    have hneg : N.b0 < r*(-N.a0) := by dsimp [B] at hB; nlinarith only [hB]
    have hmargin : (1-r)*(-N.a0) < N.del0 := by
      dsimp [NF29.del0]
      change N.b0+N.h0 < 1+r*(-N.a0) at h0
      nlinarith only [h0]
    have hx := mul_lt_mul_of_pos_right hneg hS
    have hy := mul_lt_mul_of_pos_left hmargin (sub_pos.mpr ht)
    nlinarith only [hp0,hx,hy,congrArg (fun z : ℝ => r*(-N.a0)*z) he,
      congrArg (fun z : ℝ => (1-r)*(-N.a0)*z) hsr]
  have hG : N.dG4 < N.DG5 := by
    have he : N.DG5-r*N.dG = r*N.D02+(1-r)*N.DG5 := by dsimp [NF29.DG5]; ring
    have hp : 0 < r*N.D02+(1-r)*N.DG5 :=
      add_pos (mul_pos hr N.hDD) (mul_pos (sub_pos.mpr hr') N.hDG5)
    linarith only [he,hp,h023']
  exact ⟨hs,hcoords,hP,hdel,hDP,hPdel,hG⟩

/-- The second height is at most one on the reversed-height
sector with nonnegative 023 coefficient. Equality fixes both heights. -/
theorem Chamber29Remaining.h2_le_one_of_height_reversal (N : NF29 x)
    (h : Chamber29Remaining N) (he : N.h2 ≤ N.h0) (hd : 0 ≤ N.dG4) :
    N.h2 ≤ 1 ∧ (N.h2 = 1 → N.h0 = 1) := by
  have h₀ (h1 : 1 ≤ N.h2) : 0 ≤ N.b2 * (1-N.h0) :=
    mul_nonneg_of_nonpos_of_nonpos N.hb2.le (sub_nonpos.mpr (h1.trans he))
  constructor
  · by_contra! hh
    have hn := mul_neg_of_pos_of_neg h.1.2.1 (sub_neg.mpr hh)
    dsimp only [NF29.dG4] at hd
    linarith only [hd,hn,h₀ hh.le]
  · intro hh
    apply le_antisymm _ (hh ▸ he)
    by_contra! hgt
    have hp := mul_pos_of_neg_of_neg N.hb2 (sub_neg.mpr hgt)
    dsimp only [NF29.dG4] at hd
    rw [hh,sub_self,mul_zero] at hd
    linarith only [hd,hp]

/-- Above the 124 wall the fourth corner coordinate of vertex 0
is strictly below that of vertex 4. -/
theorem Chamber29Remaining.d035_lt_corner_scale (N : NF29 x)
    (h : Chamber29Remaining N) (ht : 1 ≤ N.t) :
    NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t < N.s+N.t-1 := by
  have h0 := mul_pos N.hs (add_pos h.1.2.1 N.hh0)
  have h1 := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (N.ha0.le.trans zero_le_one))
  dsimp [NF29.D035_sp]
  nlinarith only [h0,h1]

/-- Below the 015 wall the two fourth-edge facing forms cannot be
simultaneously forward in a remaining canonical shape. -/
theorem Chamber29Remaining.fourthEdge_023_negative (N : NF29 x)
    (h : Chamber29Remaining N) (hs : N.s < 1)
    (h012 : (1-N.s)*N.P5 < N.t*N.P4) :
    N.t*N.dG < (1-N.s)*N.dG4 := by
  by_contra! h023
  obtain ⟨hk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h0143, _⟩ := h
  exact h0143 (chamberFourth0143_of_both_forward N hk.1 hk.2.1 hs h012 h023)

private theorem fourthEdge_012_forward_of_0153 (N : NF29 x)
    (hc : ChamberFifth0153 N) (hs : N.s < 1) :
    (1-N.s)*N.P5 < N.t*N.P4 := by
  have hprod : (1-N.s)*(1-N.t) < N.s*N.t := by nlinarith only [N.hst]
  have hp : 0 < N.P4 := by simpa [NF29.P4,mul_comm] using N.hF5
  apply lt_of_mul_lt_mul_left _ N.hs.le
  nlinarith only [mul_lt_mul_of_pos_left hc.2.1 (sub_pos.mpr hs),
    mul_lt_mul_of_pos_right hprod hp]

open LexCell in
/-- In the double-negative sector below both cap walls, the fourth-edge
ray with tilt toward vertex 2 has the 01432 facing pattern. -/
theorem Chamber29Remaining.fourth01432_facings (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1) :
    let F := s0x_fac29 N.facets
    let v := x 4 - x 6
    let d := x 2 - x 6
    (∀ i ∈ FifthPentagon.rim01432.up, 0 < ⟪F.N i,v⟫) ∧
    (∀ i ∈ FifthPentagon.rim01432.upᶜ, LexPos3 (-⟪F.N i,v⟫) (-⟪F.N i,d⟫) 0) := by
  let F := s0x_fac29 N.facets
  let v := x 4 - x 6
  let d := x 2 - x 6
  have hv : v = -(x 6 - x 4) := by dsimp [v]; abel
  have hfour := fourthEdge_012_forward_of_0153 N hc hs
  have hneg := Chamber29Remaining.fourthEdge_023_negative N h hs hfour
  obtain ⟨h01,_,h00,h02⟩ := fourthEdge_reverse_facing_values N
  have hD := sq_pos_of_ne_zero N.hD
  have h0 : 0 < ⟪F.N 0,v⟫ := by
    rw [hv,inner_neg_right,neg_pos,h00]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hfour) hD
  have h1 : 0 < -⟪F.N 1,v⟫ := by
    rw [hv,inner_neg_right,neg_neg,h01]
    exact mul_pos (mul_pos (sub_pos.mpr hs) N.hh0) hD
  have h2 : 0 < -⟪F.N 2,v⟫ := by
    rw [hv,inner_neg_right,neg_neg,h02]
    exact mul_pos (sub_pos.mpr hneg) hD
  have h3 : 0 < -⟪F.N 3,v⟫ := by
    rw [hv,inner_neg_right,neg_neg]
    exact fourthEdge_035_back N hs
  have hf (i : Fin 9) (h4 : 4 ∈ s0x_S29 i) (h6 : 6 ∉ s0x_S29 i) :
      0 < ⟪F.N i,v⟫ := by
    dsimp only [v]
    rw [← F.hN,F.zero i 4 h4,zero_sub,neg_pos]
    exact F.neg i 6 h6
  have ht (i : Fin 9) (h4 : 4 ∈ s0x_S29 i) (h6 : 6 ∈ s0x_S29 i)
      (h2' : 2 ∉ s0x_S29 i) : LexPos3 (-⟪F.N i,v⟫) (-⟪F.N i,d⟫) 0 := by
    refine Or.inr ⟨?_,Or.inl ?_⟩
    · dsimp only [v]
      rw [← F.hN,F.zero i 4 h4,F.zero i 6 h6,sub_zero,neg_zero]
    · dsimp only [d]
      rw [← F.hN,F.zero i 6 h6,sub_zero,neg_pos]
      exact F.neg i 2 h2'
  have h8 : 0 < -⟪F.N 8,v⟫ := by
    dsimp only [v]
    rw [← F.hN,F.zero 8 6 (by decide),sub_zero,neg_pos]
    exact F.neg 8 4 (by decide)
  change (∀ i ∈ ({0,4,6} : Finset (Fin 9)), 0 < ⟪F.N i,v⟫) ∧ _
  have he : FifthPentagon.rim01432.upᶜ = ({1,2,3,5,7,8} : Finset (Fin 9)) := by decide
  refine ⟨?_,?_⟩
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [h0,hf 4 (by decide) (by decide),hf 6 (by decide) (by decide)]
  · intro i hi
    rw [he] at hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Or.inl h1,Or.inl h2,Or.inl h3,ht 5 (by decide) (by decide) (by decide),
      ht 7 (by decide) (by decide) (by decide),Or.inl h8]

open LexCell in
/-- The fourth-edge ray is a limit of strict views with rim 01432. -/
theorem Chamber29Remaining.fourth01432_cell_closure (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1) :
    let F := s0x_fac29 N.facets
    let U := FifthPentagon.rim01432.up
    x 4 - x 6 ∈ closure {u | CellAt F U Uᶜ u} := by
  let F := s0x_fac29 N.facets
  let U := FifthPentagon.rim01432.up
  let v := x 4 - x 6
  let d := x 2 - x 6
  obtain ⟨hu,hd⟩ := Chamber29Remaining.fourth01432_facings N h hc hs
  have ht : Tendsto (fun e : ℝ => v + e • d) (𝓝[>] 0) (𝓝 v) := by
    have hc' : Continuous fun e : ℝ => v + e • d := by fun_prop
    simpa using (hc'.tendsto 0).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  refine (Filter.eventually_all_finset U |>.2 fun i hi => ?_).and
    (Filter.eventually_all_finset Uᶜ |>.2 fun i hi => ?_)
  · have hp : LexPos3 ⟪F.N i,v⟫ ⟪F.N i,d⟫ 0 := Or.inl (hu i hi)
    filter_upwards [ev_lexPos3 hp] with e he
    simpa only [inner_add_right,real_inner_smul_right,mul_zero,add_zero] using he
  · filter_upwards [ev_lexPos3 (hd i hi)] with e he
    rw [inner_add_right,real_inner_smul_right]
    linarith only [he]

/-- Robustly unimodal depths on the fourth-edge pentagon give a Rupert view
throughout the part of the double-negative chamber below both cap walls. -/
theorem Chamber29Remaining.rupert_of_fourth01432_depths (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hz : RobUni (fun i => ⟪x (FifthPentagon.rim01432.cycle i),x 4 - x 6⟫)) :
    IsRupert (univ.image x) := by
  let F := s0x_fac29 N.facets
  let U := FifthPentagon.rim01432.up
  let v := x 4 - x 6
  have hv := Chamber29Remaining.fourth01432_cell_closure N h hc hs
  change v ∈ closure {u | CellAt F U Uᶜ u} at hv
  obtain ⟨a,ha⟩ := closure_nonempty_iff.mp ⟨v,hv⟩
  obtain ⟨hu,hd⟩ := Chamber29Remaining.fourth01432_facings N h hc hs
  have hw : CellLe F U Uᶜ v := by
    refine ⟨fun i hi => (hu i hi).le,fun i hi => ?_⟩
    rcases hd i hi with hi' | ⟨hi',_⟩
    · exact (neg_pos.mp hi').le
    · exact le_of_eq (neg_eq_zero.mp hi')
  exact isRupert_of_closedCell (by decide) F N.inj (by decide) (by decide) ha hw hz

/-- Below both cap walls the 0153 sector can remain only when
both 023 coefficients are negative. At least one height exceeds one. -/
theorem Chamber29Remaining.double_negative_both_below (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1) :
    N.dG < 0 ∧ N.dG4 < 0 ∧ (1 < N.h0 ∨ 1 < N.h2) := by
  have ht := hc.1
  have h023 := hc.2.2
  have hprod : (1-N.s)*(1-N.t) < N.s*N.t := by nlinarith only [N.hst]
  have hneg := Chamber29Remaining.fourthEdge_023_negative N h hs
    (fourthEdge_012_forward_of_0153 N hc hs)
  have hG : N.dG < 0 := by
    by_contra! hG
    have hmul := mul_le_mul_of_nonneg_right hprod.le hG
    nlinarith only [hmul,mul_lt_mul_of_pos_left hneg N.hs,
      mul_lt_mul_of_pos_left h023 (sub_pos.mpr hs)]
  have hG4 : N.dG4 < 0 := by
    apply neg_of_mul_neg_right _ N.hs.le
    exact h023.trans (mul_neg_of_pos_of_neg (sub_pos.mpr ht) hG)
  refine ⟨hG,hG4,?_⟩
  by_contra! hh
  dsimp only [NF29.dG4] at hG4
  nlinarith only [hG4,mul_nonneg h.1.2.1.le (sub_nonneg.mpr hh.2),
    mul_nonpos_of_nonpos_of_nonneg N.hb2.le (sub_nonneg.mpr hh.1)]

/-- Above unit second height, the two backward fifth-edge facings
force the first height strictly above the second. -/
theorem Chamber29Remaining.height_order_of_double_negative (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hh : 1 ≤ N.h2) :
    N.h2 < N.h0 := by
  let r := (1-N.t)/N.s
  let B := N.b0+r*N.a0
  let C := N.b2+r*N.a2
  have hr : 0 < r := div_pos (sub_pos.mpr hc.1) N.hs
  have he : N.s*r = 1-N.t := by dsimp [r]; field_simp [N.hs.ne']
  have hlat : 0 < N.b0-N.b2 := sub_pos.mpr (N.hb2.trans h.1.2.1)
  have hgap := (lt_div_iff₀ hlat).1 (Chamber29Remaining.double_negative_shape_bounds N h hc).1
  have hBC : B < C := by
    apply lt_of_mul_lt_mul_left _ N.hs.le
    dsimp [B,C]
    nlinarith only [hgap,congrArg (fun z : ℝ => z*(N.a2-N.a0)) he]
  have hC : C < 0 := add_neg N.hb2 (mul_neg_of_pos_of_neg hr h.1.1)
  have h023 : N.dG4 < r*N.dG := by
    apply lt_of_mul_lt_mul_left _ N.hs.le
    nlinarith only [hc.2.2,congrArg (fun z : ℝ => z*N.dG) he]
  have hf : N.dG4-r*N.dG = (N.h2-1)*(C-B)+(N.h2-N.h0)*(-C) := by
    dsimp [NF29.dG4,NF29.dG,B,C]
    ring
  by_contra! hn
  have hp := mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hBC.le)
  have hq := mul_nonneg (sub_nonneg.mpr hn) (neg_nonneg.mpr hC.le)
  linarith only [hf,h023,hp,hq]

/-- Below both cap walls, the remaining double-negative shapes
have both heights greater than one, in strict decreasing order. -/
theorem Chamber29Remaining.double_negative_unit_height_cut (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1) :
    1 < N.h2 ∧ N.h2 < N.h0 := by
  obtain ⟨hG,_,hhigh⟩ := Chamber29Remaining.double_negative_both_below N h hc hs
  have h2 : 1 < N.h2 := by
    by_contra! hn
    have h0 : 1 < N.h0 := hhigh.resolve_right (not_lt_of_ge hn)
    dsimp only [NF29.dG] at hG
    nlinarith only [hG,mul_pos_of_neg_of_neg h.1.1 (sub_neg.mpr h0),
      mul_nonpos_of_nonpos_of_nonneg N.ha0.le (sub_nonneg.mpr hn)]
  exact ⟨h2,Chamber29Remaining.height_order_of_double_negative N h hc h2.le⟩

/-- In the forward 012 sector below the 015 wall, a nonnegative
023 coefficient forces the first height strictly below the second. -/
theorem Chamber29Remaining.height_order_of_fourthEdge (N : NF29 x)
    (h : Chamber29Remaining N) (hs : N.s < 1) (hG : 0 ≤ N.dG4)
    (h012 : (1-N.s)*N.P5 < N.t*N.P4) : N.h0 < N.h2 := by
  have h023 := Chamber29Remaining.fourthEdge_023_negative N h hs h012
  have hbal : N.P5*(N.t*N.dG-(1-N.s)*N.dG4) -
      N.dG4*(N.t*N.P4-(1-N.s)*N.P5) = N.t*N.D02*(N.h0-N.h2) := by
    dsimp only [NF29.P4,NF29.P5,NF29.dG,NF29.dG4,NF29.D02]
    ring
  have hp : 0 < N.P5 := by simpa [NF29.P5, mul_comm] using N.hF4
  have hd : 0 < N.D02 := N.hDD
  have hneg := mul_neg_of_pos_of_neg hp (sub_neg.mpr h023)
  have hn := mul_nonneg hG (sub_nonneg.mpr h012.le)
  exact sub_neg.mp (neg_of_mul_neg_left (by linarith only [hbal,hneg,hn]) (mul_pos N.ht hd).le)

/-- When the first height is at least the second, the forward
012 region bounds the cap coordinate away from the 015 wall. -/
theorem Chamber29Remaining.s_le_of_height_order (N : NF29 x)
    (h : Chamber29Remaining N) (hs : N.s < 1) (hG : 0 ≤ N.dG4)
    (he : N.h2 ≤ N.h0) : N.s ≤ 1 - N.t*N.P4/N.P5 := by
  have hp : 0 < N.P5 := by simpa [NF29.P5, mul_comm] using N.hF4
  have h012 : N.t*N.P4 ≤ (1-N.s)*N.P5 :=
    le_of_not_gt fun hf => (not_lt_of_ge he) (Chamber29Remaining.height_order_of_fourthEdge N h hs hG hf)
  linarith only [(div_le_iff₀ hp).2 h012]

/-- In the canonical labeling, a positive 023 facing coefficient
bounds the second height relative to its lateral coordinate. -/
theorem Chamber29Remaining.b2_add_h2_lt_one (N : NF29 x)
    (h : Chamber29Remaining N) (hdG : 0 < N.dG4) : N.b2 + N.h2 < 1 := by
  by_contra! hb
  have hA : 0 < 1 - N.b0 - N.h0 := by
    by_contra! ha
    dsimp only [NF29.dG4] at hdG
    have h₁ := mul_nonneg h.1.2.1.le (sub_nonneg.mpr hb)
    have h₂ := mul_nonneg (neg_nonneg.mpr N.hb2.le) (neg_nonneg.mpr ha)
    nlinarith only [hdG, h₁, h₂]
  exact (not_lt_of_ge hb) (NF29.t1l2_c234 N.a0 N.a2 N.b2 N.h2 N.b0 N.h0
    N.ha0 h.1.1 N.hDG5 hA)

/-- The 02465 comparison applies on the entire positive-facing part
of the canonical tangent wall, including the mixed 14235 rim. -/
theorem Chamber29Remaining.capFive_wall (N : NF29 x) (h : Chamber29Remaining N)
    (ht : N.t = 1) (hdG : 0 < N.dG4) :
    (⟪x 3, x 5 - x 6⟫ ≤ ⟪x 2, x 5 - x 6⟫ ∧
      ⟪x 4, x 5 - x 6⟫ ≤ ⟪x 2, x 5 - x 6⟫) ∧
    (GramCutoffCell N → FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x) →
      ChamberBackupCell N → Chamber234Cell N → ¬ Chamber234CapFiveCover N) :=
  h.2.1.2.2.2.1 (Or.inr ⟨ht, hdG, Or.inr ⟨h.1.1, Chamber29Remaining.b2_add_h2_lt_one N h hdG⟩⟩)

/-- The first fifth-edge comparison forces a height cut on its
negative-height portion of the tangent wall. -/
theorem Chamber29Remaining.h2_bound_on_negative_wall (N : NF29 x)
    (h : Chamber29Remaining N) (ht : N.t = 1) (hb : N.b2 + N.h2 < 0) :
    N.h2 ≤ -N.a2 + N.b2*(N.s-1) ∧ N.s ≤ -N.a2/N.h2 := by
  have hdG := Chamber29Remaining.dG4_pos_of_t_ge_one N h ht.ge
  obtain ⟨hk, _, _, _, _, _, h1235, _⟩ := h
  obtain ⟨hD, hs⟩ := ChamberFifth1235Residual.wall_bounds N h1235 hk.1 ht hdG hb
  refine ⟨?_,hs⟩
  dsimp only [NF29.D234] at hD
  rw [ht,mul_one] at hD
  nlinarith only [hD]

/-- A uniform quadrilateral and pentagon cover on canonical K1a
suffices for both K1 labelings. -/
theorem type29_k1_of_uniform_pentagonCover (N : NF29 x) (hk : K1_29 N) (hOB : OB6 x)
    (cover : ∀ {y : Fin 7 → ℝ³} (M : NF29 y), M.a2 < 0 → 0 < M.b0 → M.V < 0 →
      ChamberPentagonCover M) : IsRupert (univ.image x) := by
  rcases hk with ⟨ha, hb, hV⟩ | ⟨ha, hb, hV⟩
  · exact Gen.lexAny_isRupert _ N.inj (lexAny_of_chamberPentagonCover N hOB (cover N ha hb hV))
  have hV' : N.sigma.V < 0 := (sigma_V N).symm ▸ neg_neg_of_pos hV
  simpa only [image_sigma29] using Gen.lexAny_isRupert _ N.sigma.inj
    (lexAny_of_chamberPentagonCover N.sigma (sigma_OB hOB) (cover N.sigma hb ha hV'))

/-- In canonical K1a, the entire part of the remainder above the
124 wall lies strictly below the 234 facing wall. The 2364 comparison
is therefore available everywhere on that side. -/
theorem Chamber29Remaining.fifthEdge_above_one (N : NF29 x)
    (h : Chamber29Remaining N) (ht : 1 < N.t) :
    N.D234 < N.del2 ∧ ChamberCapFiveQuad N := by
  obtain ⟨⟨ha, hb, _⟩, _, _, _, _, _, _, _, _, _, h1435, _⟩ := h
  have h023 := fifthEdge_023_pos_of_t_gt_one N ha hb ht
  have hD : N.D234 < N.del2 := lt_of_not_ge fun hD => h1435 ⟨ht, h023, hD⟩
  have hP4 : 0 < N.P4 := by simpa [NF29.P4, mul_comm] using N.hF5
  have hP5 : 0 < N.P5 := by simpa [NF29.P5, mul_comm] using N.hF4
  have h012 := (mul_neg_of_neg_of_pos (sub_neg.mpr ht) hP4).trans (mul_pos N.hs hP5)
  exact ⟨hD, (chamberCapFiveQuad_iff N).mpr ⟨ht, h012, h023, hD.le⟩⟩

private theorem rupert_or_chamber29Remaining (N : NF29 x)
    (hk : N.a2 < 0 ∧ 0 < N.b0 ∧ N.V < 0) (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨ Chamber29Remaining N := by
  by_cases hR : IsRupert (univ.image x)
  · exact Or.inl hR
  rcases type29_rupert_or_holeR28 N (Or.inl hk) hZ hOB with h | h
  · exact (hR h).elim
  have hwall := h.1.1
  have hneg := hwall.1
  refine Or.inr ⟨hk, h,
    qHeightResidual_of_obstructions N hOB hneg.2.1 hwall.2.1,
    qHeightResidual_of_obstructions N.sigma (sigma_OB hOB) hneg.2.2 hwall.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun hc => hR (Gen.lexAny_isRupert _ N.inj (lexAny_of_chamberPencilPair N hOB hc))
  · intro hc
    apply hR
    simpa only [image_sigma29] using
      Gen.lexAny_isRupert _ N.sigma.inj (lexAny_of_chamberPencilPair N.sigma (sigma_OB hOB) hc)
  · intro ha hsector
    obtain ⟨ht, hc⟩ := fifth1235Sector_tilt N hsector
    have hp := (fifth1235_front_bound N ha ht).le
    exact ⟨fun hcmp => hR (Gen.lexAny_isRupert _ N.inj
        (lexAny_of_chamberFifth1235 N hOB ha hc hp hcmp)),
      fun hb => hR (Gen.lexAny_isRupert _ N.inj
        (lexAny_of_chamberFifthPentagonCover N hOB ha hc hp hb))⟩
  · intro ha hsector
    obtain ⟨ht, hc⟩ := fifth1235Sector_tilt N.sigma hsector
    have hp := (fifth1235_front_bound N.sigma ha ht).le
    refine ⟨?_, ?_⟩
    · intro hcmp
      apply hR
      simpa only [image_sigma29] using
        Gen.lexAny_isRupert _ N.sigma.inj
          (lexAny_of_chamberFifth1235 N.sigma (sigma_OB hOB) ha hc hp hcmp)
    · intro hb
      apply hR
      simpa only [image_sigma29] using
        Gen.lexAny_isRupert _ N.sigma.inj
          (lexAny_of_chamberFifthPentagonCover N.sigma (sigma_OB hOB) ha hc hp hb)

  · intro hc
    exact hR (Gen.lexAny_isRupert _ N.inj (lexAny_of_chamberPentagonCover N hOB hc))
  · intro hc
    apply hR
    simpa only [image_sigma29] using Gen.lexAny_isRupert _ N.sigma.inj
      (lexAny_of_chamberPentagonCover N.sigma (sigma_OB hOB) hc)

  · intro hc
    exact hR (Gen.lexAny_isRupert _ N.inj (lexAny_of_chamberFifth1435 N hOB hc))
  · intro hc
    apply hR
    simpa only [image_sigma29] using Gen.lexAny_isRupert _ N.sigma.inj
      (lexAny_of_chamberFifth1435 N.sigma (sigma_OB hOB) hc)

  · intro ha hc
    have hn : ¬ LexAny29 (s0x_fac29 N.facets) := fun h => hR (Gen.lexAny_isRupert _ N.inj h)
    exact ⟨fifth0153_failure N ha hc hn, fun hb => hn (lexAny_of_chamberFifth0153Cover N hOB ha hc hb)⟩
  · intro ha hc
    have hn : ¬ LexAny29 (s0x_fac29 N.sigma.facets) := by
      intro h
      apply hR
      simpa only [image_sigma29] using Gen.lexAny_isRupert _ N.sigma.inj h
    exact ⟨fifth0153_failure N.sigma ha hc hn,
      fun hb => hn (lexAny_of_chamberFifth0153Cover N.sigma (sigma_OB hOB) ha hc hb)⟩

  · intro ht hfit
    exact hR (rupert_of_fifthEdge_interval N ht hOB hfit)
  · intro ht hfit
    apply hR
    simpa only [image_sigma29] using rupert_of_fifthEdge_interval N.sigma ht (sigma_OB hOB) hfit

  · intro hfit
    exact hR (rupert_of_fifthEdge_base_cap_fit hfit)

  · intro ht hfit
    exact hR (rupert_of_fifthEdge_interval_band_cover N ht hOB hfit)
  · intro ht hfit
    apply hR
    simpa only [image_sigma29] using
      rupert_of_fifthEdge_interval_band_cover N.sigma ht (sigma_OB hOB) hfit

  · apply fifthEdge_singleton_residual N hZ hOB
    exact fun h => hR (Gen.lexAny_isRupert _ N.inj h)
  · apply fifthEdge_singleton_residual N.sigma (sigma_not_Z hZ) (sigma_OB hOB)
    intro h
    apply hR
    simpa only [image_sigma29] using Gen.lexAny_isRupert _ N.sigma.inj h

  · intro hd hc
    exact hR (Gen.lexAny_isRupert _ N.inj (lexAny_of_chamberFourth1234 N hd hc))
  · intro hd hc
    apply hR
    simpa only [image_sigma29] using
      Gen.lexAny_isRupert _ N.sigma.inj (lexAny_of_chamberFourth1234 N.sigma hd hc)

  · intro hc
    exact hR (Gen.lexAny_isRupert _ N.inj (lexAny_of_chamberFourth0143 N hOB hc))
  · intro hc
    apply hR
    simpa only [image_sigma29] using
      Gen.lexAny_isRupert _ N.sigma.inj (lexAny_of_chamberFourth0143 N.sigma (sigma_OB hOB) hc)

/-- Every unresolved K1 instance has a canonical K1a representative. -/
theorem type29_rupert_or_canonical (N : NF29 x) (hk : K1_29 N)
    (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨
      ∃ (y : Fin 7 → ℝ³) (M : NF29 y), univ.image y = univ.image x ∧ Chamber29Remaining M ∧
        (y = x ∨ y = x ∘ sigma29) := by
  rcases hk with hk | ⟨ha, hb, hv⟩
  · exact (rupert_or_chamber29Remaining N hk hZ hOB).imp id (fun h => ⟨x, N, rfl, h, Or.inl rfl⟩)
  have hk' : N.sigma.a2 < 0 ∧ 0 < N.sigma.b0 ∧ N.sigma.V < 0 :=
    ⟨hb, ha, (sigma_V N).symm ▸ neg_neg_of_pos hv⟩
  exact (rupert_or_chamber29Remaining N.sigma hk' (sigma_not_Z hZ) (sigma_OB hOB)).imp
    (fun h => image_sigma29 x ▸ h) (fun h => ⟨x ∘ sigma29, N.sigma, image_sigma29 x, h, Or.inr rfl⟩)

theorem type29_rupert_or_remaining (N : NF29 x) (hk : K1_29 N)
    (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨
      ∃ (y : Fin 7 → ℝ³) (M : NF29 y), univ.image y = univ.image x ∧ Chamber29Remaining M :=
  (type29_rupert_or_canonical N hk hZ hOB).imp id
    (fun ⟨y,M,hy,hch,_⟩ => ⟨y,M,hy,hch⟩)

/-- The two weak alternating depth orders of a cyclic quartet. -/
def FifthAlternates (z : ZMod 5 → ℝ) (i : Fin 5) (flip : Bool) : Prop :=
  let q := fifthPentagonQuartet i
  let a := z (q (if flip then 1 else 0))
  let b := z (q (if flip then 0 else 1))
  let c := z (q (if flip then 3 else 2))
  let d := z (q (if flip then 2 else 3))
  b ≤ a ∧ b ≤ c ∧ d ≤ a ∧ d ≤ c

private theorem robUni_of_no_fifthAlternates (z : ZMod 5 → ℝ)
    (h : ∀ i flip, ¬ FifthAlternates z i flip) : RobUni z := by
  intro B b c d hb hbc hcd hd H
  have hb' : b ≤ 2 := by omega
  have hc' : c ≤ 3 := by omega
  have hd' : d ≤ 4 := by omega
  fin_cases B <;> interval_cases b <;> interval_cases c <;> interval_cases d
  · exact h 0 false ⟨H.1,H.2.1,H.2.2.1,H.2.2.2⟩
  · exact h 1 false ⟨H.1,H.2.1,H.2.2.1,H.2.2.2⟩
  · exact h 2 false ⟨H.1,H.2.1,H.2.2.1,H.2.2.2⟩
  · exact h 3 false ⟨H.1,H.2.1,H.2.2.1,H.2.2.2⟩
  · exact h 4 false ⟨H.1,H.2.1,H.2.2.1,H.2.2.2⟩
  · exact h 0 true ⟨H.2.2.1,H.2.2.2,H.1,H.2.1⟩
  · exact h 1 true ⟨H.2.2.1,H.2.2.2,H.1,H.2.1⟩
  · exact h 2 true ⟨H.2.2.1,H.2.2.2,H.1,H.2.1⟩
  · exact h 3 true ⟨H.2.2.1,H.2.2.2,H.1,H.2.1⟩
  · exact h 4 true ⟨H.2.2.1,H.2.2.2,H.1,H.2.1⟩
  · exact h 0 false ⟨H.2.2.2,H.2.2.1,H.2.1,H.1⟩
  · exact h 1 false ⟨H.2.2.2,H.2.2.1,H.2.1,H.1⟩
  · exact h 2 false ⟨H.2.2.2,H.2.2.1,H.2.1,H.1⟩
  · exact h 3 false ⟨H.2.2.2,H.2.2.1,H.2.1,H.1⟩
  · exact h 4 false ⟨H.2.2.2,H.2.2.1,H.2.1,H.1⟩
  · exact h 0 true ⟨H.2.1,H.1,H.2.2.2,H.2.2.1⟩
  · exact h 1 true ⟨H.2.1,H.1,H.2.2.2,H.2.2.1⟩
  · exact h 2 true ⟨H.2.1,H.1,H.2.2.2,H.2.2.1⟩
  · exact h 3 true ⟨H.2.1,H.1,H.2.2.2,H.2.2.1⟩
  · exact h 4 true ⟨H.2.1,H.1,H.2.2.2,H.2.2.1⟩

/-- When vertex 4 is at least as deep as 1 on the fourth edge, the
fifth-edge depth comparison forces 0 strictly below 1 on the fourth edge. -/
theorem fourthEdge_depth01_of_depth14 (N : NF29 x) (hOB : OB6 x)
    (hb : 0 < N.b0)
    (h05 : ⟪x 1,x 5 - x 6⟫ ≤ ⟪x 0,x 5 - x 6⟫)
    (h14 : ⟪x 1,x 4 - x 6⟫ ≤ ⟪x 4,x 4 - x 6⟫) :
    ⟪x 0,x 4 - x 6⟫ < ⟪x 1,x 4 - x 6⟫ := by
  let v := x 4 - x 6
  let w := x 5 - x 6
  let u := x 3 - x 6
  let S := N.s + N.t - 1
  let m := (N.t-1)*N.a0 - N.s*(N.b0+N.h0)
  let n := (N.s-1)*N.b0 - N.t*(N.a0+N.h0)
  let B := ⟪v,v⟫
  let C := ⟪w,w⟫
  let W := ⟪v,w⟫
  have hS : 0 < S := sub_pos.mpr N.hst
  have hB : 0 < B := real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
  have hC : 0 < C := real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
  have hW : W ≤ 0 := hOB.2.2
  have hvw : ⟪w,v⟫ = W := real_inner_comm _ _
  have hvect : S • (x 0 - x 1) = (S*N.h0) • u + m • v + n • w := by
    dsimp [S,m,n,u,v,w]
    nf29_vec N
  have he14 : S • (x 4-x 1) = (N.t-1) • v - N.t • w := by
    dsimp [S,v,w]
    nf29_vec N
  have he := congrArg (fun q : ℝ³ => ⟪q,v⟫) he14
  simp only [inner_sub_left,real_inner_smul_left,hvw] at he
  have hcut : (1-N.t)*B ≤ N.t*(-W) := by
    change S * (⟪x 4,v⟫ - ⟪x 1,v⟫) = (N.t-1)*B-N.t*W at he
    linarith only [he,mul_nonneg hS.le (sub_nonneg.mpr h14)]
  have hv0 := congrArg (fun q : ℝ³ => ⟪q,v⟫) hvect
  have hw0 := congrArg (fun q : ℝ³ => ⟪q,w⟫) hvect
  simp only [inner_sub_left,inner_add_left,real_inner_smul_left,hvw] at hv0 hw0
  change S * (⟪x 0,v⟫ - ⟪x 1,v⟫) = S*N.h0*⟪u,v⟫+m*B+n*W at hv0
  change S * (⟪x 0,w⟫ - ⟪x 1,w⟫) = S*N.h0*⟪u,w⟫+m*W+n*C at hw0
  have hn4 := mul_nonpos_of_nonneg_of_nonpos (mul_pos hS N.hh0).le hOB.1
  have hn5 := mul_nonpos_of_nonneg_of_nonpos (mul_pos hS N.hh0).le hOB.2.1
  have hp : 0 ≤ m*W+n*C := by
    linarith only [hw0,hn5,mul_nonneg hS.le (sub_nonneg.mpr h05)]
  have hm : m*B+n*W < 0 := by
    by_cases hn : 0 ≤ n
    · have hid : N.t*m-(1-N.t)*n = -S*(N.b0+N.t*N.h0) := by
        dsimp [m,n,S]
        ring
      have hcoef : N.t*m-(1-N.t)*n < 0 := hid ▸
        mul_neg_of_neg_of_pos (neg_neg_of_pos hS) (add_pos hb (mul_pos N.ht N.hh0))
      apply neg_of_mul_neg_left _ N.ht.le
      nlinarith only [mul_neg_of_neg_of_pos hcoef hB,mul_le_mul_of_nonneg_left hcut hn]
    · have hm : m < 0 := by
        by_contra! hm
        linarith only [hp,mul_nonpos_of_nonneg_of_nonpos hm hW,
          mul_neg_of_neg_of_pos (lt_of_not_ge hn) hC]
      let q := C • v - W • w
      let F := s0x_fac29 N.facets
      have hnq : q ≠ 0 := by
        have hfv : ⟪F.N 8,v⟫ < 0 := by
          rw [← F.hN,F.zero 8 6 (by decide),sub_zero]
          exact F.neg 8 4 (by decide)
        have hfw : ⟪F.N 8,w⟫ = 0 := by
          rw [← F.hN,F.zero 8 5 (by decide),F.zero 8 6 (by decide),sub_self]
        intro hq
        have hz := congrArg (fun z : ℝ³ => ⟪F.N 8,z⟫) hq
        simp only [q,inner_sub_right,real_inner_smul_right,inner_zero_right,hfw,mul_zero,sub_zero] at hz
        exact (mul_neg_of_pos_of_neg hC hfv).ne hz
      have hsq : ⟪q,q⟫ = C*(C*B-W*W) := by
        simp only [q,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hvw]
        dsimp only [B,C,W]
        ring
      have hdet : 0 < C*B-W*W := pos_of_mul_pos_right (hsq ▸ real_inner_self_pos.mpr hnq) hC.le
      apply neg_of_mul_neg_right _ hC.le
      nlinarith only [mul_neg_of_neg_of_pos hm hdet,mul_nonpos_of_nonneg_of_nonpos hp hW]
  apply sub_neg.mp (neg_of_mul_neg_left _ hS.le)
  linarith only [hv0,hn4,hm]

/-- The two maximal alternating depth cases on the fourth-edge ray.
The two lower vertices are 0 and 3 in both cases. -/
def Fourth01432DepthFailure (x : Fin 7 → ℝ³) : Prop :=
  let z := fun i => ⟪x i,x 4 - x 6⟫
  z 0 ≤ z 2 ∧ z 3 ≤ z 2 ∧
    ((z 0 ≤ z 1 ∧ z 3 ≤ z 1) ∨ (z 0 ≤ z 4 ∧ z 3 ≤ z 4))

/-- Of the ten weak alternating orientations, six are impossible,
and two others imply one of the two displayed depth cases. -/
theorem fourth01432_depth_failure (N : NF29 x) (hOB : OB6 x)
    (hb : 0 < N.b0)
    (h05 : ⟪x 1,x 5 - x 6⟫ ≤ ⟪x 0,x 5 - x 6⟫)
    (h : ¬ RobUni (fun i => ⟪x (FifthPentagon.rim01432.cycle i),x 4 - x 6⟫)) :
    Fourth01432DepthFailure x := by
  let v := x 4 - x 6
  let z : Fin 7 → ℝ := fun i => ⟪x i,v⟫
  have h43 : z 3 < z 4 := by
    have hp : 0 < ⟪v,v⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
    have hn := hOB.1
    rw [inner_sub_left] at hn
    rw [show ⟪v,v⟫ = ⟪x 4,v⟫ - ⟪x 6,v⟫ by exact inner_sub_left ..] at hp
    change ⟪x 3,v⟫ < ⟪x 4,v⟫
    linarith only [hn,hp]
  have h01 (h14 : z 1 ≤ z 4) : z 0 < z 1 := fourthEdge_depth01_of_depth14 N hOB hb h05 h14
  by_contra hn
  apply h (robUni_of_no_fifthAlternates _ ?_)
  intro i flip hi
  apply hn
  fin_cases i <;> cases flip
  · exact False.elim (not_le_of_gt (h01 hi.2.1) hi.1)
  · exact False.elim (not_le_of_gt h43 hi.2.2.2)
  · exact False.elim (not_le_of_gt (h01 hi.2.1) hi.1)
  · exact ⟨hi.2.1,h43.le.trans hi.2.2.2,Or.inl ⟨hi.1,h43.le.trans hi.2.2.1⟩⟩
  · exact False.elim (not_le_of_gt (h01 (hi.2.1.trans h43.le)) hi.1)
  · exact ⟨hi.2.1,hi.2.2.2,Or.inl ⟨hi.1,hi.2.2.1⟩⟩
  · exact False.elim (not_le_of_gt h43 hi.2.1)
  · exact ⟨hi.2.1,hi.2.2.2,Or.inr ⟨hi.1,hi.2.2.1⟩⟩
  · exact False.elim (not_le_of_gt h43 hi.2.1)
  · exact ⟨(h01 hi.1).le.trans hi.2.1,hi.2.2.2,Or.inr ⟨(h01 hi.1).le.trans hi.1,hi.2.2.1⟩⟩

/-- The two alternating depth cases exhaust the below-wall 0153
remainder after the fourth-edge test. -/
theorem Chamber29Remaining.fourth01432_depth_failure (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hn : ¬ IsRupert (univ.image x)) : Fourth01432DepthFailure x := by
  have h23 : Hole29R23 x N := h.2.1.1.1.1.1.1
  have hOB := (hole29_of_hole29R7 h23.1.1.1.1.1.1.1.1.1.1.1.1.1).2.2.1
  have hf := Chamber29Remaining.rupert_of_fourth01432_depths N h hc hs
  obtain ⟨hk,_,_,_,_,_,_,_,_,_,_,_,h0153,_⟩ := h
  exact Minimality.H29.fourth01432_depth_failure N hOB hk.2.1
    (h0153 hk.1 hc).1.1 (fun hz => hn (hf hz))

/-- Depths on the fourth edge expressed using the 14 comparison.
The same metric coordinates control both comparisons with vertex 2. -/
theorem fourthEdge_depth_coordinates (N : NF29 x) :
    let z := fun i => ⟪x i,x 4 - x 6⟫
    let B := ⟪x 4 - x 6,x 4 - x 6⟫
    let A := ⟪x 3 - x 6,x 4 - x 6⟫
    let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    N.t*(z 2-z 3) = N.t*(N.h2-1)*A - (N.b2+N.t*(N.h2-1))*B + N.D234*(z 1-z 4) ∧
    N.t*(z 2-z 0) = N.t*(N.h2-N.h0)*A +
      (N.b0-N.b2+N.t*(N.h0-N.h2))*B - (p-N.D234)*(z 1-z 4) := by
  let u := x 3 - x 6
  let v := x 4 - x 6
  let r := x 1 - x 4
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  have he23 : N.t • (x 2 - x 3) =
      (N.t*(N.h2-1)) • u - (N.b2+N.t*(N.h2-1)) • v + N.D234 • r := by
    dsimp [u,v,r,NF29.D234]
    nf29_vec N
  have he20 : N.t • (x 2 - x 0) =
      (N.t*(N.h2-N.h0)) • u + (N.b0-N.b2+N.t*(N.h0-N.h2)) • v - (p-N.D234) • r := by
    dsimp [u,v,r,p,NF29.D234,NF29.P0_sp]
    nf29_vec N
  constructor
  · simpa only [u,v,r,inner_sub_left,inner_add_left,real_inner_smul_left] using
      congrArg (fun y : ℝ³ => ⟪y,v⟫) he23
  · simpa only [u,v,r,inner_sub_left,inner_add_left,real_inner_smul_left] using
      congrArg (fun y : ℝ³ => ⟪y,v⟫) he20

/-- Below both cap walls the remaining metric is confined to a strip in the
fourth-edge depth coordinates. The nonpositive 14 side also has a shape cut
and a rigid boundary when the shape cut is tight. -/
def Fourth01432MetricStrip (N : NF29 x) : Prop :=
  let z := fun i => ⟪x i,x 4 - x 6⟫
  let B := ⟪x 4 - x 6,x 4 - x 6⟫
  let A := ⟪x 3 - x 6,x 4 - x 6⟫
  let k := N.b2+N.t*(N.h2-1)
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  N.s*(N.b2+N.h2-1) < (N.t-1)*N.a2 ∧
    k*B - N.t*(N.h2-1)*A ≤ N.D234*(z 1-z 4) ∧
    (p-N.D234)*(z 1-z 4) ≤ (N.b0-N.b2+N.t*(N.h0-N.h2))*B + N.t*(N.h2-N.h0)*A ∧
    (z 1 ≤ z 4 → k ≤ 0 ∧ (k = 0 → z 1 = z 4 ∧ z 2 = z 3 ∧ A = 0))

theorem Chamber29Remaining.fourth01432_metric_strip (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hd : Fourth01432DepthFailure x) : Fourth01432MetricStrip N := by
  let v := x 4 - x 6
  let w := x 5 - x 6
  let A := ⟪x 3 - x 6,v⟫
  let B := ⟪v,v⟫
  let C := ⟪w,w⟫
  let W := ⟪v,w⟫
  let z : Fin 7 → ℝ := fun i => ⟪x i,v⟫
  let k := N.b2+N.t*(N.h2-1)
  let S := N.s+N.t-1
  let m := (N.t-1)*N.a2 - N.s*(N.b2+N.h2-1)
  have hS : 0 < S := sub_pos.mpr N.hst
  have hB : 0 < B := real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
  have hC : 0 < C := real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
  have h2 := (Chamber29Remaining.double_negative_unit_height_cut N h hc hs).1
  have h23 : Hole29R23 x N := h.2.1.1.1.1.1.1
  have hOB := (hole29_of_hole29R7 h23.1.1.1.1.1.1.1.1.1.1.1.1.1).2.2.1
  have hA : A ≤ 0 := hOB.1
  have hf : ⟪x 1,w⟫ ≤ ⟪x 5,w⟫ := by
    obtain ⟨hk,_,_,_,_,_,_,_,_,_,_,_,h0153,_⟩ := h
    exact (h0153 hk.1 hc).1.2.2
  have he51 : S • (x 5-x 1) = (N.s-1) • w - N.s • v := by
    dsimp [S,w,v]
    nf29_vec N
  have h51 := congrArg (fun y : ℝ³ => ⟪y,w⟫) he51
  simp only [inner_sub_left,real_inner_smul_left] at h51
  change S*(⟪x 5,w⟫-⟪x 1,w⟫) = (N.s-1)*C-N.s*W at h51
  have hW : W < 0 := by
    by_contra! hw
    linarith only [h51,mul_nonneg hS.le (sub_nonneg.mpr hf),
      mul_neg_of_neg_of_pos (sub_neg.mpr hs) hC,mul_nonneg N.hs.le hw]
  have he23 : S • (x 2-x 3) = (S*(N.h2-1)) • (x 3-x 6) + m • v + N.D234 • w := by
    dsimp [S,m,v,w,NF29.D234]
    nf29_vec N
  have h23' : S*(z 2-z 3) = S*(N.h2-1)*A + m*B + N.D234*W := by
    simpa only [z,A,B,inner_sub_left,inner_add_left,real_inner_smul_left,
      show ⟪w,v⟫ = W from real_inner_comm ..] using congrArg (fun y : ℝ³ => ⟪y,v⟫) he23
  have hd23 : 0 ≤ z 2-z 3 := sub_nonneg.mpr hd.2.1
  have hm : 0 < m := by
    by_contra! hm
    have hSA : S*(N.h2-1)*A ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hS.le (sub_nonneg.mpr h2.le)) hA
    have hR := add_neg_of_nonpos_of_neg
      (add_nonpos hSA (mul_nonpos_of_nonpos_of_nonneg hm hB.le))
      (mul_neg_of_pos_of_neg N.d234 hW)
    exact hR.not_ge (h23' ▸ mul_nonneg hS.le hd23)
  obtain ⟨hl,hu⟩ := fourthEdge_depth_coordinates N
  have htA : N.t*(N.h2-1)*A ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg N.ht.le (sub_nonneg.mpr h2.le)) hA
  refine ⟨by dsimp [m] at hm; linarith only [hm],?_,?_,?_⟩
  · linarith only [hl,mul_nonneg N.ht.le hd23]
  · linarith only [hu,mul_nonneg N.ht.le (sub_nonneg.mpr hd.1)]
  · intro h14
    have hd14 : N.D234*(z 1-z 4) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos N.d234.le (sub_nonpos.mpr h14)
    refine ⟨?_,?_⟩
    · apply nonpos_of_mul_nonpos_left _ hB
      change k*B ≤ 0
      linarith only [hl,htA,hd14,mul_nonneg N.ht.le hd23]
    · intro hk
      change k = 0 at hk
      change N.t*(z 2-z 3) = N.t*(N.h2-1)*A-k*B+N.D234*(z 1-z 4) at hl
      rw [hk,zero_mul,sub_zero] at hl
      have hzA : N.t*(N.h2-1)*A = 0 := by
        linarith only [hl,htA,hd14,mul_nonneg N.ht.le hd23]
      have hz14 : N.D234*(z 1-z 4) = 0 := by
        linarith only [hl,hzA,hd14,mul_nonneg N.ht.le hd23]
      have hz23 : N.t*(z 2-z 3) = 0 := by linarith only [hl,hzA,hz14]
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hz14).resolve_left N.d234.ne'),
        sub_eq_zero.mp ((mul_eq_zero.mp hz23).resolve_left N.ht.ne'),
        (mul_eq_zero.mp hzA).resolve_left (mul_pos N.ht (sub_pos.mpr h2)).ne'⟩

/-- The opposite fourth-edge ray rotated toward the opposite third
edge until it reaches facet 023. It stays tangent to facet 346. -/
noncomputable def fourth0143WallRay (N : NF29 x) : ℝ³ :=
  let F := s0x_fac29 N.facets
  let u := x 3-x 6
  let v := x 4-x 6
  (-⟪F.N 2,-v⟫) • u - ⟪F.N 2,u⟫ • v

/-- The two facet walls containing the 023/346 view ray. -/
theorem fourth0143WallRay_tangent (N : NF29 x) :
    let F := s0x_fac29 N.facets
    ⟪F.N 2,fourth0143WallRay N⟫ = 0 ∧ ⟪F.N 7,fourth0143WallRay N⟫ = 0 := by
  let F := s0x_fac29 N.facets
  let u := x 3-x 6
  let v := x 4-x 6
  have hu : ⟪F.N 7,u⟫ = 0 := by
    rw [← F.hN,F.zero 7 3 (by decide),F.zero 7 6 (by decide),sub_self]
  have hv : ⟪F.N 7,v⟫ = 0 := by
    rw [← F.hN,F.zero 7 4 (by decide),F.zero 7 6 (by decide),sub_self]
  constructor
  · change ⟪F.N 2,(-⟪F.N 2,-v⟫) • u - ⟪F.N 2,u⟫ • v⟫ = 0
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,inner_neg_right,neg_neg,
      mul_comm,sub_self]
  · change ⟪F.N 7,(-⟪F.N 2,-v⟫) • u - ⟪F.N 2,u⟫ • v⟫ = 0
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,hu,hv,mul_zero,mul_zero,sub_zero]

open LexCell in
private theorem fourth0143_mem_closure_of_facings (N : NF29 x) (q : ℝ³) (σ : ℝ)
    (hq2 : ⟪(s0x_fac29 N.facets).N 2,q⟫ ≤ 0)
    (hq7 : ⟪(s0x_fac29 N.facets).N 7,q⟫ = 0)
    (hσ : σ = 1 ∨ σ = -1)
    (hvol : σ * Split.det3 (x 0-x 4) (x 1-x 3) (x 3-x 4) < 0)
    (hu : ∀ i ∈ ({1,3,5} : Finset (Fin 9)),
      0 < ⟪(s0x_fac29 N.facets).N i,q⟫)
    (hd : ∀ i ∈ ({0,4,6} : Finset (Fin 9)),
      ⟪(s0x_fac29 N.facets).N i,q⟫ < 0)
    (hf : ∀ i, 0 < σ * fifthBackupFrontForms x .rim0143 (q) i) :
    q ∈ closure (fifthBackupViews N .rim0143) := by
  let F := s0x_fac29 N.facets
  let r := FifthBackupRim.rim0143
  let u := x 3-x 6
  let w := x 5-x 6
  let b := ⟪F.N 2,u⟫
  let c := ⟪F.N 2,w⟫
  let d := (-(|c|+1)/b) • u - w
  have hb : 0 < b := by
    change 0 < ⟪F.N 2,x 3-x 6⟫
    rw [← F.hN,F.zero 2 3 (by decide),zero_sub,neg_pos]
    exact F.neg 2 6 (by decide)
  have hd2 : ⟪F.N 2,d⟫ < 0 := by
    change ⟪F.N 2, (-(|c|+1)/b) • u-w⟫ < 0
    rw [inner_sub_right,real_inner_smul_right]
    change (-(|c|+1)/b)*b-c < 0
    rw [div_mul_cancel₀ _ hb.ne']
    linarith only [neg_abs_le c]
  have hu7 : ⟪F.N 7,d⟫ > 0 := by
    have h7u : ⟪F.N 7,u⟫ = 0 := by
      rw [← F.hN,F.zero 7 3 (by decide),F.zero 7 6 (by decide),sub_self]
    have h7w : ⟪F.N 7,w⟫ < 0 := by
      rw [← F.hN,F.zero 7 6 (by decide),sub_zero]
      exact F.neg 7 5 (by decide)
    change 0 < ⟪F.N 7, (-(|c|+1)/b) • u-w⟫
    rw [inner_sub_right,real_inner_smul_right,h7u,mul_zero,zero_sub,neg_pos]
    exact h7w
  have hU (i : Fin 9) (hi : i ∈ r.up) : LexPos3 ⟪F.N i,q⟫ ⟪F.N i,d⟫ 0 := by
    by_cases he : i = 7
    · subst i
      exact Or.inr ⟨hq7,Or.inl hu7⟩
    · have hmem : i ∈ ({1,3,5} : Finset (Fin 9)) := by
        change i ∈ ({1,3,5,7} : Finset (Fin 9)) at hi
        simpa [he] using hi
      exact Or.inl (hu i hmem)
  have hD (i : Fin 9) (hi : i ∈ r.down) : LexPos3 (-⟪F.N i,q⟫) (-⟪F.N i,d⟫) 0 := by
    by_cases he : i = 2
    · subst i
      rcases hq2.lt_or_eq with ht | ht
      · exact Or.inl (neg_pos.mpr ht)
      · exact Or.inr ⟨neg_eq_zero.mpr ht,Or.inl (neg_pos.mpr hd2)⟩
    · have hmem : i ∈ ({0,4,6} : Finset (Fin 9)) := by
        change i ∈ ({0,2,4,6} : Finset (Fin 9)) at hi
        simpa [he] using hi
      exact Or.inl (neg_pos.mpr (hd i hmem))
  have ht : Tendsto (fun e : ℝ => q + e • d) (𝓝[>] 0) (𝓝 q) := by
    have hc : Continuous fun e : ℝ => q + e • d := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  have hUp := Filter.eventually_all_finset r.up |>.2 fun i hi => ev_lexPos3 (hU i hi)
  have hDn := Filter.eventually_all_finset r.down |>.2 fun i hi => ev_lexPos3 (hD i hi)
  have hF := eventually_all.2 fun i : Fin 5 => ev_lexPos3 (Or.inl (hf i) :
    LexPos3 (σ * fifthBackupFrontForms x r q i) (σ * fifthBackupFrontForms x r d i) 0)
  filter_upwards [hUp,hDn,hF] with e hUp hDn hF
  refine ⟨⟨?_,?_⟩,front_of_quadForms hσ hvol ?_⟩
  · intro i hi
    simpa only [inner_add_right,real_inner_smul_right,mul_zero,add_zero] using hUp i hi
  · intro i hi
    rw [inner_add_right,real_inner_smul_right]
    linarith only [hDn i hi]
  · intro i
    have hh := hF i
    change 0 < σ * fifthBackupFrontForms x r (q+e • d) i
    unfold fifthBackupFrontForms
    rw [quadFrontForms_add,mul_add,mul_left_comm σ e]
    simpa only [fifthBackupFrontForms,mul_zero,add_zero] using hh

open LexCell in
/-- Strict nontangent facings and front comparisons suffice at the
023/346 ray. A single tilt resolves the two tangent facets. -/
theorem fourth0143WallRay_mem_closure (N : NF29 x) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hvol : σ * Split.det3 (x 0-x 4) (x 1-x 3) (x 3-x 4) < 0)
    (hu : ∀ i ∈ ({1,3,5} : Finset (Fin 9)),
      0 < ⟪(s0x_fac29 N.facets).N i,fourth0143WallRay N⟫)
    (hd : ∀ i ∈ ({0,4,6} : Finset (Fin 9)),
      ⟪(s0x_fac29 N.facets).N i,fourth0143WallRay N⟫ < 0)
    (hf : ∀ i, 0 < σ * fifthBackupFrontForms x .rim0143 (fourth0143WallRay N) i) :
    fourth0143WallRay N ∈ closure (fifthBackupViews N .rim0143) := by
  obtain ⟨hq2,hq7⟩ := fourth0143WallRay_tangent N
  exact fourth0143_mem_closure_of_facings N _ σ hq2.le hq7 hσ hvol hu hd hf

private theorem split_det_eq (a b c : ℝ³) : Split.det3 a b c = det3 a b c := by
  simp only [Split.det3,det3_expand]

private theorem fourth0143_slope_forms (N : NF29 x) (r : ℝ) :
    let q := -r • (x 3-x 6)-(x 4-x 6)
    let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let W := (1+r)*(p+N.t*N.h0)+r*N.b0
    (∀ i, fifthBackupFrontForms x .rim0143 q i =
      (![W,N.t*(1+r),W-N.t*(1+r),p*(1+r),W-p*(1+r)] : Fin 5 → ℝ) i * N.D) ∧
    Split.det3 (x 0-x 4) (x 1-x 3) (x 3-x 4) = -N.b0*N.D := by
  let q := -r • (x 3-x 6)-(x 4-x 6)
  have hq : q = nfV N.E₁ N.E₂ N.E₃ (N.s-1+r*N.s) ((1+r)*N.t) r := by
    dsimp [q]
    nf29_vec N
  change (∀ i, fifthBackupFrontForms x .rim0143 q i = _) ∧ _
  constructor
  · intro i
    rw [hq]
    fin_cases i <;>
      simp [fifthBackupFrontForms,FifthBackupRim.cycle,quadFrontForms,split_det_eq,
        Matrix.cons_val]
    all_goals
      nf29_simp N
      simp only [NF29.D,NF29.P0_sp,det3c]
      ring
  · rw [split_det_eq]
    nf29_simp N
    simp only [NF29.D,det3c]
    ring

/-- The axial family in the plane of facet 346. -/
noncomputable def fourth0143Slope (x : Fin 7 → ℝ³) (r : ℝ) : ℝ³ :=
  -r • (x 3-x 6)-(x 4-x 6)

private theorem fourth0143_015_axial_facing (N : NF29 x) :
    ⟪(s0x_fac29 N.facets).N 1,x 3-x 6⟫ = (N.a0+N.s*N.h0)*N.D^2 := by
  rw [← (s0x_fac29 N.facets).hN]
  change N.f015.f (x 3)-N.f015.f (x 6) = _
  dsimp only [NF29.f015,Face16.ofPoly]
  nf29_simp N
  simp only [det3c,NF29.D]
  ring

private theorem fourth0143_035_axial_facing (N : NF29 x) :
    ⟪(s0x_fac29 N.facets).N 3,x 3-x 6⟫ = (NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t)*N.D^2 := by
  rw [← (s0x_fac29 N.facets).hN]
  change N.f035.f (x 3)-N.f035.f (x 6) = _
  dsimp only [NF29.f035,Face16.ofPoly,NF29.D035_sp]
  nf29_simp N
  simp only [det3c,NF29.D]
  ring

private theorem fourth0143_124_axial_facing (N : NF29 x) :
    ⟪(s0x_fac29 N.facets).N 4,x 3-x 6⟫ = (N.b2+N.t*N.h2)*N.D^2 := by
  rw [← (s0x_fac29 N.facets).hN]
  change N.f124.f (x 3)-N.f124.f (x 6) = _
  dsimp only [NF29.f124,Face16.ofPoly]
  nf29_simp N
  simp only [det3c,NF29.D]
  ring

private theorem fourth0143_124_edge_facing (N : NF29 x) :
    ⟪(s0x_fac29 N.facets).N 4,x 4-x 6⟫ = (N.t*N.h2)*N.D^2 := by
  rw [← (s0x_fac29 N.facets).hN]
  change N.f124.f (x 4)-N.f124.f (x 6) = _
  dsimp only [NF29.f124,Face16.ofPoly]
  nf29_simp N
  simp only [det3c,NF29.D]
  ring

private theorem fourth0143Slope_015_of_P0_ge_t (N : NF29 x) (r : ℝ)
    (hr : 0 < r) (hs : N.s < 1) (hb : 0 < N.b0)
    (hp : N.t ≤ NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t) :
    0 < ⟪(s0x_fac29 N.facets).N 1,fourth0143Slope x r⟫ := by
  let F := s0x_fac29 N.facets
  let u := x 3-x 6
  let v := x 4-x 6
  have hD := sq_pos_of_ne_zero N.hD
  have hu1 : ⟪F.N 1,u⟫ = (N.a0+N.s*N.h0)*N.D^2 :=
    fourth0143_015_axial_facing N
  have hv1 : ⟪F.N 1,v⟫ < 0 := by
    obtain ⟨h1,_,_,_⟩ := fourthEdge_reverse_facing_values N
    have he : v = -(x 6-x 4) := by dsimp [v]; abel
    rw [he,inner_neg_right,h1,neg_lt_zero]
    exact mul_pos (mul_pos (sub_pos.mpr hs) N.hh0) hD
  have ha : N.a0+N.h0 < 0 := by
    have hp0 := hp
    dsimp [NF29.P0_sp] at hp0
    by_contra! hn
    nlinarith only [hp0,mul_nonneg N.ht.le hn,mul_neg_of_neg_of_pos (sub_neg.mpr hs) hb]
  have ha' : N.a0+N.s*N.h0 < 0 := by
    nlinarith only [ha,mul_neg_of_neg_of_pos (sub_neg.mpr hs) N.hh0]
  change 0 < ⟪F.N 1,-r • u-v⟫
  rw [inner_sub_right,real_inner_smul_right,hu1]
  exact sub_pos.mpr (hv1.trans (mul_pos_of_neg_of_neg (neg_neg_of_pos hr)
    (mul_neg_of_neg_of_pos ha' hD)))

private theorem fourth0143Slope_mem_closure_of_front_conditions (N : NF29 x) (r : ℝ)
    (hr : 0 < r) (hb : 0 < N.b0)
    (hp' : 0 < NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (hCross : 0 < NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t + N.t*(N.h0-1))
    (h1 : 0 < ⟪(s0x_fac29 N.facets).N 1,fourth0143Slope x r⟫)
    (h0 : ⟪(s0x_fac29 N.facets).N 0,fourth0143Slope x r⟫ < 0)
    (h2 : ⟪(s0x_fac29 N.facets).N 2,fourth0143Slope x r⟫ ≤ 0)
    (h3 : 0 < ⟪(s0x_fac29 N.facets).N 3,fourth0143Slope x r⟫)
    (h4 : ⟪(s0x_fac29 N.facets).N 4,fourth0143Slope x r⟫ < 0) :
    fourth0143Slope x r ∈ closure (fifthBackupViews N .rim0143) := by
  let F := s0x_fac29 N.facets
  let u := x 3-x 6
  let v := x 4-x 6
  let q := fourth0143Slope x r
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let W := (1+r)*(p+N.t*N.h0)+r*N.b0
  have hcomp (i : Fin 9) : ⟪F.N i,q⟫ = -r*⟪F.N i,u⟫-⟪F.N i,v⟫ := by
    change ⟪F.N i,-r • u-v⟫ = _
    rw [inner_sub_right,real_inner_smul_right]
  have h5 : 0 < ⟪F.N 5,q⟫ := by
    have h5u : ⟪F.N 5,u⟫ < 0 := by
      rw [← F.hN,F.zero 5 6 (by decide),sub_zero]
      exact F.neg 5 3 (by decide)
    have h5v : ⟪F.N 5,v⟫ = 0 := by
      rw [← F.hN,F.zero 5 4 (by decide),F.zero 5 6 (by decide),sub_self]
    rw [hcomp,h5v,sub_zero]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hr) h5u
  have h6 : ⟪F.N 6,q⟫ < 0 := by
    have h6u : 0 < ⟪F.N 6,u⟫ := by
      rw [← F.hN,F.zero 6 3 (by decide),zero_sub,neg_pos]
      exact F.neg 6 6 (by decide)
    have h6v : 0 < ⟪F.N 6,v⟫ := by
      rw [← F.hN,F.zero 6 4 (by decide),zero_sub,neg_pos]
      exact F.neg 6 6 (by decide)
    rw [hcomp]
    exact sub_neg.mpr ((mul_neg_of_neg_of_pos (neg_neg_of_pos hr) h6u).trans h6v)
  have h7 : ⟪F.N 7,q⟫ = 0 := by
    have h7u : ⟪F.N 7,u⟫ = 0 := by
      rw [← F.hN,F.zero 7 3 (by decide),F.zero 7 6 (by decide),sub_self]
    have h7v : ⟪F.N 7,v⟫ = 0 := by
      rw [← F.hN,F.zero 7 4 (by decide),F.zero 7 6 (by decide),sub_self]
    rw [hcomp,h7u,h7v,mul_zero,sub_zero]
  obtain ⟨σ,hσ,hσD⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ*N.D := by
    have hdne : N.D ≠ 0 := N.hD
    rcases lt_or_gt_of_ne hdne with h | h
    · exact ⟨-1,Or.inr rfl,by rw [neg_one_mul]; exact neg_pos.mpr h⟩
    · exact ⟨1,Or.inl rfl,by rw [one_mul]; exact h⟩
  obtain ⟨hforms,hvol⟩ := fourth0143_slope_forms N r
  have hw : 0 < W-p*(1+r) := by
    dsimp [W]
    nlinarith only [mul_pos (add_pos zero_lt_one hr) (mul_pos N.ht N.hh0),mul_pos hr hb]
  have hwp : 0 < W-N.t*(1+r) := by
    dsimp [W]
    nlinarith only [mul_pos (add_pos zero_lt_one hr) hCross,mul_pos hr hb]
  have hW : 0 < W := by nlinarith only [hwp,mul_pos N.ht (add_pos zero_lt_one hr)]
  apply fourth0143_mem_closure_of_facings N _ σ h2 h7 hσ
  · rw [hvol]
    calc
      _ = -(N.b0*(σ*N.D)) := by ring
      _ < 0 := neg_lt_zero.mpr (mul_pos hb hσD)
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [h1,h3,h5]
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [h0,h4,h6]
  · intro i
    rw [fourth0143Slope,hforms i]
    have hi : 0 < (![W,N.t*(1+r),W-N.t*(1+r),p*(1+r),W-p*(1+r)] : Fin 5 → ℝ) i := by
      fin_cases i
      exacts [hW,mul_pos N.ht (add_pos zero_lt_one hr),hwp,mul_pos hp' (add_pos zero_lt_one hr),hw]
    rw [mul_left_comm σ]
    exact mul_pos hi hσD

/-- Only facets 012, 035, and 124 need strict tests in this axial family.
The other nontangent signs and all front comparisons follow from the
normal form and the scalar bounds on the family. -/
theorem fourth0143Slope_mem_closure (N : NF29 x) (r : ℝ)
    (hr : 0 < r) (hs : N.s < 1) (hb : 0 < N.b0)
    (hp : N.t ≤ NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (h0 : ⟪(s0x_fac29 N.facets).N 0,fourth0143Slope x r⟫ < 0)
    (h2 : ⟪(s0x_fac29 N.facets).N 2,fourth0143Slope x r⟫ ≤ 0)
    (h3 : 0 < ⟪(s0x_fac29 N.facets).N 3,fourth0143Slope x r⟫)
    (h4 : ⟪(s0x_fac29 N.facets).N 4,fourth0143Slope x r⟫ < 0) :
    fourth0143Slope x r ∈ closure (fifthBackupViews N .rim0143) := by
  have hCross : 0 < NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t + N.t*(N.h0-1) := by
    nlinarith only [hp,mul_pos N.ht N.hh0]
  exact fourth0143Slope_mem_closure_of_front_conditions N r hr hb (N.ht.trans_le hp) hCross
    (fourth0143Slope_015_of_P0_ge_t N r hr hs hb hp) h0 h2 h3 h4

private theorem fourth0143_axial_depth (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hv : -a • (x 3-x 6)-b • (x 4-x 6) ∈ closure (fifthBackupViews N .rim0143)) :
    let z := fun i => ⟪x i,x 4-x 6⟫;
    -a*⟪x 3-x 6,x 1-x 4⟫ ≤ b*(z 1-z 4) ∧
      z 4 ≤ z 1 ∧ (z 1 = z 4 → ⟪x 3-x 6,x 4-x 6⟫ = 0 ∧ ⟪x 3-x 6,x 5-x 6⟫ = 0) := by
  let u := x 3-x 6
  let v := x 4-x 6
  let w := x 5-x 6
  let S := N.s+N.t-1
  have hS : 0 < S := sub_pos.mpr N.hst
  have h23 : Hole29R23 x N := h.2.1.1.1.1.1.1
  have hOB := (hole29_of_hole29R7 h23.1.1.1.1.1.1.1.1.1.1.1.1.1).2.2.1
  have hn := notLex_of_holeR23 N h23
  have he : S • (x 1-x 4) = (1-N.t) • v + N.t • w := by
    dsimp [S,v,w]
    nf29_vec N
  have hed := congrArg (fun y : ℝ³ => ⟪u,y⟫) he
  simp only [inner_add_right,real_inner_smul_right] at hed
  have h3v : (1-N.t)*⟪u,v⟫ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hc.1).le hOB.1
  have h3w : N.t*⟪u,w⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos N.ht.le hOB.2.1
  have hu : ⟪u,x 1-x 4⟫ ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hS
    rw [hed]
    exact add_nonpos h3v h3w
  have hr := fifthBackupRows_of_not_lexAny N .rim0143 hn hv (2 : Fin 4)
  change 0 ≤ ⟪x 4-x 1, -a • u-b • v⟫ at hr
  have hr' : 0 ≤ a*⟪u,x 1-x 4⟫ + b*(⟪x 1,v⟫-⟪x 4,v⟫) := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right] at hr
    have hrev : x 4-x 1 = -(x 1-x 4) := by abel
    rw [hrev,inner_neg_left,inner_neg_left,← real_inner_comm (x 1-x 4) u,
      inner_sub_left (x 1) (x 4) v] at hr
    linarith only [hr]
  have hd : 0 ≤ b*(⟪x 1,v⟫-⟪x 4,v⟫) := by
    linarith only [hr',mul_nonpos_of_nonneg_of_nonpos ha.le hu]
  refine ⟨by linarith only [hr'],sub_nonneg.mp (nonneg_of_mul_nonneg_right hd hb),?_⟩
  intro heq
  change ⟪x 1,v⟫ = ⟪x 4,v⟫ at heq
  rw [heq,sub_self,mul_zero,add_zero] at hr'
  have huz : ⟪u,x 1-x 4⟫ = 0 :=
    le_antisymm hu (nonneg_of_mul_nonneg_right hr' ha)
  rw [huz,mul_zero] at hed
  have hvz : (1-N.t)*⟪u,v⟫ = 0 := by linarith only [hed,h3v,h3w]
  have hwz : N.t*⟪u,w⟫ = 0 := by linarith only [hed,hvz]
  exact ⟨(mul_eq_zero.mp hvz).resolve_left (sub_pos.mpr hc.1).ne',
    (mul_eq_zero.mp hwz).resolve_left N.ht.ne'⟩


/-- If the 023/346 ray belongs to the closed 0143 view cone, its
14 depth row excludes the negative side of the fourth-edge strip.
Equality on that side requires both third-edge Gram entries to vanish. -/
theorem Chamber29Remaining.fourth0143_wall_depth (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hv : fourth0143WallRay N ∈ closure (fifthBackupViews N .rim0143)) :
    let z := fun i => ⟪x i,x 4-x 6⟫
    z 4 ≤ z 1 ∧ (z 1 = z 4 → ⟪x 3-x 6,x 4-x 6⟫ = 0 ∧ ⟪x 3-x 6,x 5-x 6⟫ = 0) := by
  let F := s0x_fac29 N.facets
  let u := x 3-x 6
  let v := x 4-x 6
  let a := ⟪F.N 2,-v⟫
  let b := ⟪F.N 2,u⟫
  have ha : 0 < a := by
    obtain ⟨_,_,_,h02⟩ := fourthEdge_reverse_facing_values N
    have he : -v = x 6-x 4 := by dsimp [v]; abel
    have hneg := Chamber29Remaining.fourthEdge_023_negative N h hs (fourthEdge_012_forward_of_0153 N hc hs)
    change 0 < ⟪F.N 2,-v⟫
    rw [he,h02]
    exact mul_pos (sub_pos.mpr hneg) (sq_pos_of_ne_zero N.hD)
  have hb : 0 < b := by
    change 0 < ⟪F.N 2,x 3-x 6⟫
    rw [← F.hN,F.zero 2 3 (by decide),zero_sub,neg_pos]
    exact F.neg 2 6 (by decide)
  exact (fourth0143_axial_depth N h hc a b ha hb hv).2

/-- Two sufficiently separated slopes of the closed 0143 cone on the
opposite side of facet 346 give a metric-independent cover. -/
def Chamber0143WidePair (N : NF29 x) : Prop :=
  N.t ≤ NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t ∧
    ∃ l r : ℝ, 0 < l ∧ N.b0*l < N.t*N.h0*(r-l) ∧
      (-l • (x 3-x 6)-(x 4-x 6)) ∈ closure (fifthBackupViews N .rim0143) ∧
      (-r • (x 3-x 6)-(x 4-x 6)) ∈ closure (fifthBackupViews N .rim0143)

private theorem lexAny_of_fourth0143SeparatedSlopes (N : NF29 x)
    (hOB : OB6 x) (hb0 : 0 < N.b0) (i : Fin 7) (j : Fin 4)
    (hj : fifthBackupPair .rim0143 j = (0,i)) (k c l r : ℝ)
    (hk : 0 < k) (hc : 0 ≤ c) (hl : 0 < l) (hGap : N.b0*l < k*(r-l))
    (heq : N.t • (x 0-x i) =
      k • ((x 3-x 6)-(x 4-x 6))-N.b0 • (x 4-x 6)+c • (x 1-x 4))
    (hL : fourth0143Slope x l ∈ closure (fifthBackupViews N .rim0143))
    (hR : fourth0143Slope x r ∈ closure (fifthBackupViews N .rim0143)) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  let u := x 3-x 6
  let v := x 4-x 6
  let w := x 1-x 4
  let A := ⟪u,v⟫
  let B := ⟪v,v⟫
  let K := ⟪u-v,u⟫
  have hA : A ≤ 0 := hOB.1
  have hB : 0 < B := real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
  have hrl : 0 < r-l := by
    apply pos_of_mul_pos_right _ hk.le
    exact (mul_pos hb0 hl).trans hGap
  have hr : 0 < r := by linarith only [hrl,hl]
  have hL' := fifthBackupRows_of_not_lexAny N .rim0143 hn hL (3 : Fin 4)
  have hR0 := fifthBackupRows_of_not_lexAny N .rim0143 hn hR j
  have hR2 := fifthBackupRows_of_not_lexAny N .rim0143 hn hR (2 : Fin 4)
  change 0 ≤ ⟪x 4-x 3,-l • u-v⟫ at hL'
  rw [hj] at hR0
  change 0 ≤ ⟪x 4-x 1,-r • u-v⟫ at hR2
  have h43 : x 4-x 3 = -(u-v) := by dsimp [u,v]; abel
  have he := heq
  change N.t • (x 0-x i) = k • (u-v)-N.b0 • v+c • w at he
  have hlow : B-A ≤ l*K := by
    rw [h43,inner_neg_left,inner_sub_right,real_inner_smul_right,
      inner_sub_left u v v] at hL'
    change 0 ≤ -(-l*K-(A-B)) at hL'
    linarith only [hL']
  let q := -r • u-v
  have hw : ⟪w,q⟫ ≤ 0 := by
    rw [show x 4-x 1 = -w by dsimp [w]; abel,inner_neg_left] at hR2
    exact neg_nonneg.mp hR2
  have hqp := congrArg (fun z : ℝ³ => ⟪z,q⟫) he
  simp only [inner_add_left,inner_sub_left ((k) • (u-v)) (N.b0 • v) q,
    real_inner_smul_left] at hqp
  have hq1 : ⟪u-v,q⟫ = -(r*K+A-B) := by
    dsimp only [q]
    rw [inner_sub_right,real_inner_smul_right,inner_sub_left u v v]
    change -r*K-(A-B) = _
    ring
  have hq2 : ⟪v,q⟫ = -(r*A+B) := by
    dsimp only [q]
    rw [inner_sub_right,real_inner_smul_right,← real_inner_comm v u]
    change -r*A-B = _
    ring
  rw [hq1,hq2] at hqp
  have hhigh : k*(r*K+A-B) ≤ N.b0*B := by
    have hpw : c*⟪w,q⟫ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc hw
    have hq0 : 0 ≤ N.t*⟪x 0-x i,q⟫ := mul_nonneg N.ht.le hR0
    nlinarith only [hqp,hpw,hq0,mul_nonpos_of_nonneg_of_nonpos (mul_pos hb0 hr).le hA]
  have h1 := mul_le_mul_of_nonneg_left hlow (mul_pos hk hr).le
  have h2 := mul_le_mul_of_nonneg_left hhigh hl.le
  have h3 := mul_lt_mul_of_pos_right hGap hB
  have h4 : k*(r-l)*A ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos hk hrl).le hA
  nlinarith only [h1,h2,h3,h4]

theorem lexAny_of_chamber0143WidePair (N : NF29 x) (hOB : OB6 x)
    (hb0 : 0 < N.b0) (h : Chamber0143WidePair N) : LexAny29 (s0x_fac29 N.facets) := by
  obtain ⟨hp,l,r,hl,hGap,hL,hR⟩ := h
  apply lexAny_of_fourth0143SeparatedSlopes N hOB hb0 1 0 (by decide)
    (N.t*N.h0) (NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t-N.t) l r
    (mul_pos N.ht N.hh0) (sub_nonneg.mpr hp) hl hGap _ hL hR
  dsimp [NF29.P0_sp]
  nf29_vec N

/-- The geometric two-ray cover leaves no point of the canonical slice. -/
theorem Chamber29Remaining.not_chamber0143WidePair (N : NF29 x)
    (h : Chamber29Remaining N) : ¬ Chamber0143WidePair N := by
  have h23 : Hole29R23 x N := h.2.1.1.1.1.1.1
  have hOB := (hole29_of_hole29R7 h23.1.1.1.1.1.1.1.1.1.1.1.1.1).2.2.1
  exact fun hc => notLex_of_holeR23 N h23 (lexAny_of_chamber0143WidePair N hOB h.1.2.1 hc)

/-- The first slope at which the axial view turns facet 023 down. -/
noncomputable def fourth0143LowerSlope (N : NF29 x) : ℝ :=
  let F := s0x_fac29 N.facets
  ⟪F.N 2,x 6-x 4⟫ / ⟪F.N 2,x 3-x 6⟫

/-- The critical upper slope for the metric contradiction. -/
noncomputable def fourth0143CriticalSlope (N : NF29 x) : ℝ :=
  fourth0143LowerSlope N * (1 + N.b0/(N.t*N.h0))

/-- The axial cover can be tested with three strict facings at a
single explicit direction and one scalar comparison. -/
def Chamber0143CriticalFacings (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let q := fourth0143Slope x (fourth0143CriticalSlope N)
  N.t ≤ NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t ∧
    ⟪F.N 0,q⟫ < 0 ∧ 0 < ⟪F.N 3,q⟫ ∧ ⟪F.N 4,q⟫ < 0

private theorem fourth0143_012_axial_facing (N : NF29 x) :
    ⟪(s0x_fac29 N.facets).N 0,x 3-x 6⟫ =
      (-N.D02+N.t*N.P4+N.s*N.P5)*N.D^2 := by
  rw [← (s0x_fac29 N.facets).hN]
  change N.f012.f (x 3)-N.f012.f (x 6) = _
  dsimp only [NF29.f012,Face16.ofPoly,NF29.D02,NF29.P4,NF29.P5]
  nf29_simp N
  simp only [det3c,NF29.D]
  ring

/-- After clearing positive denominators, the critical-slope test uses
only normal-form parameters. -/
theorem chamber0143CriticalFacings_iff (N : NF29 x) :
    let d := N.D023*(N.t*N.h0)
    let m := ((1-N.s)*N.dG4-N.t*N.dG)*(N.t*N.h0+N.b0)
    Chamber0143CriticalFacings N ↔
      N.t ≤ NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t ∧
      0 < d*(N.t*N.P4-(1-N.s)*N.P5)+m*(-N.D02+N.t*N.P4+N.s*N.P5) ∧
      0 < d*((1-N.s)*(1-N.b0-N.h0)-N.t*N.a0) -
        m*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t ∧
      0 < d*(N.t*N.h2)+m*(N.b2+N.t*N.h2) := by
  let F := s0x_fac29 N.facets
  let u := x 3-x 6
  let v := x 4-x 6
  let a := (1-N.s)*N.dG4-N.t*N.dG
  let d := N.D023*(N.t*N.h0)
  let m := a*(N.t*N.h0+N.b0)
  let r := fourth0143CriticalSlope N
  have hD : 0 < N.D^2 := sq_pos_of_ne_zero N.hD
  have hd : 0 < N.D023 := N.d023
  have ht0 := mul_pos N.ht N.hh0
  have hd' : 0 < d := mul_pos hd ht0
  obtain ⟨_,h3v,h0v,h2v⟩ := fourthEdge_reverse_facing_values N
  have h2u : ⟪F.N 2,u⟫ = N.D023*N.D^2 := by
    rw [← F.hN]
    change N.f023.f (x 3)-N.f023.f (x 6) = _
    dsimp only [NF29.f023,Face16.ofPoly,NF29.D023,NF29.D02,NF29.dG,NF29.dG4]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  have h0u : ⟪F.N 0,u⟫ = (-N.D02+N.t*N.P4+N.s*N.P5)*N.D^2 :=
    fourth0143_012_axial_facing N
  have h3u : ⟪F.N 3,u⟫ = (NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t)*N.D^2 :=
    fourth0143_035_axial_facing N
  have h4u : ⟪F.N 4,u⟫ = (N.b2+N.t*N.h2)*N.D^2 :=
    fourth0143_124_axial_facing N
  have h4v : ⟪F.N 4,v⟫ = (N.t*N.h2)*N.D^2 :=
    fourth0143_124_edge_facing N
  have hr : d*r = m := by
    dsimp only [d,r,fourth0143CriticalSlope,fourth0143LowerSlope,m]
    rw [h2u,h2v]
    change N.D023*(N.t*N.h0)*(a*N.D^2/(N.D023*N.D^2)*(1+N.b0/(N.t*N.h0))) = _
    rw [mul_div_mul_right _ _ (ne_of_gt hD)]
    field_simp [hd.ne',N.ht.ne',N.hh0.ne']
  have hrev (i : Fin 9) : ⟪F.N i,x 6-x 4⟫ = -⟪F.N i,v⟫ := by
    rw [← inner_neg_right,show -v = x 6-x 4 by dsimp [v]; abel]
  rw [hrev] at h0v h3v
  have hq (i : Fin 9) : d*⟪F.N i,fourth0143Slope x r⟫ =
      -m*⟪F.N i,u⟫-d*⟪F.N i,v⟫ := by
    rw [fourth0143Slope,inner_sub_right,real_inner_smul_right]
    change d*(-r*⟪F.N i,u⟫-⟪F.N i,v⟫) = _
    linear_combination -⟪F.N i,u⟫*hr
  have hpoly0 : -(d*⟪F.N 0,fourth0143Slope x r⟫) =
      (d*(N.t*N.P4-(1-N.s)*N.P5)+m*(-N.D02+N.t*N.P4+N.s*N.P5))*N.D^2 := by
    rw [hq,h0u]
    linear_combination -d*h0v
  have hpoly3 : d*⟪F.N 3,fourth0143Slope x r⟫ =
      (d*((1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)-m*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t)*N.D^2 := by
    rw [hq,h3u]
    linear_combination d*h3v
  have hpoly4 : -(d*⟪F.N 4,fourth0143Slope x r⟫) =
      (d*(N.t*N.h2)+m*(N.b2+N.t*N.h2))*N.D^2 := by
    rw [hq,h4u,h4v]
    ring
  dsimp only [Chamber0143CriticalFacings]
  constructor
  · rintro ⟨hp,h0,h3,h4⟩
    exact ⟨hp,pos_of_mul_pos_left (hpoly0 ▸ neg_pos.mpr (mul_neg_of_pos_of_neg hd' h0)) hD.le,
      pos_of_mul_pos_left (hpoly3 ▸ mul_pos hd' h3) hD.le,
      pos_of_mul_pos_left (hpoly4 ▸ neg_pos.mpr (mul_neg_of_pos_of_neg hd' h4)) hD.le⟩
  · rintro ⟨hp,h0,h3,h4⟩
    exact ⟨hp,neg_of_mul_neg_right (neg_pos.mp (hpoly0.symm ▸ mul_pos h0 hD)) hd'.le,
      pos_of_mul_pos_right (hpoly3.symm ▸ mul_pos h3 hD) hd'.le,
      neg_of_mul_neg_right (neg_pos.mp (hpoly4.symm ▸ mul_pos h4 hD)) hd'.le⟩

private theorem fourth0143Pair_of_criticalFacings (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : 0 < NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (hCross : 0 < NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t + N.t*(N.h0-1))
    (k : ℝ) (hh : 0 < k)
    (h0r : ⟪(s0x_fac29 N.facets).N 0,fourth0143Slope x
      (fourth0143LowerSlope N*(1+N.b0/k))⟫ < 0)
    (h1r : 0 < ⟪(s0x_fac29 N.facets).N 1,fourth0143Slope x
      (fourth0143LowerSlope N*(1+N.b0/k))⟫)
    (h3r : 0 < ⟪(s0x_fac29 N.facets).N 3,fourth0143Slope x
      (fourth0143LowerSlope N*(1+N.b0/k))⟫)
    (h4r : ⟪(s0x_fac29 N.facets).N 4,fourth0143Slope x
      (fourth0143LowerSlope N*(1+N.b0/k))⟫ < 0) :
    ∃ l r : ℝ, 0 < l ∧ N.b0*l < k*(r-l) ∧
      fourth0143Slope x l ∈ closure (fifthBackupViews N .rim0143) ∧
      fourth0143Slope x r ∈ closure (fifthBackupViews N .rim0143) := by
  let F := s0x_fac29 N.facets
  let u := x 3-x 6
  let v := x 4-x 6
  let l := fourth0143LowerSlope N
  let r := l*(1+N.b0/k)
  have hb : 0 < N.b0 := h.1.2.1
  have hp2 : 0 < ⟪F.N 2,u⟫ := by
    rw [← F.hN,F.zero 2 3 (by decide),zero_sub,neg_pos]
    exact F.neg 2 6 (by decide)
  have hvrev : -v = x 6-x 4 := by dsimp [v]; abel
  have hfour := fourthEdge_012_forward_of_0153 N hc hs
  have hneg := Chamber29Remaining.fourthEdge_023_negative N h hs hfour
  obtain ⟨_,_,h0v,h2v⟩ := fourthEdge_reverse_facing_values N
  have hpos2 : 0 < ⟪F.N 2,x 6-x 4⟫ := by
    rw [h2v]
    exact mul_pos (sub_pos.mpr hneg) (sq_pos_of_ne_zero N.hD)
  have hl : 0 < l := div_pos hpos2 hp2
  have hrl : k*(r-l) = N.b0*l := by
    dsimp only [r]
    calc
      _ = l*((N.b0/k)*k) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hh.ne',mul_comm]
  have hlr : l < r := by
    apply sub_pos.mp (pos_of_mul_pos_right _ hh.le)
    rw [hrl]
    exact mul_pos hb hl
  have hlin (i : Fin 9) (a : ℝ) : ⟪F.N i,fourth0143Slope x a⟫ = -a*⟪F.N i,u⟫-⟪F.N i,v⟫ := by
    rw [fourth0143Slope,inner_sub_right,real_inner_smul_right]
  have h2zero : ⟪F.N 2,fourth0143Slope x l⟫ = 0 := by
    rw [hlin]
    have he : l*⟪F.N 2,u⟫ = -⟪F.N 2,v⟫ := by
      change (⟪F.N 2,x 6-x 4⟫/⟪F.N 2,u⟫)*⟪F.N 2,u⟫ = _
      rw [div_mul_cancel₀ _ hp2.ne',← hvrev,inner_neg_right]
    linarith only [he]
  have h2nonpos (z : ℝ) (hz : l ≤ z) : ⟪F.N 2,fourth0143Slope x z⟫ ≤ 0 := by
    rw [hlin] at h2zero ⊢
    linarith only [h2zero,mul_le_mul_of_nonneg_right hz hp2.le]
  have h0base : 0 < ⟪F.N 0,v⟫ := by
    rw [show v = -(x 6-x 4) by dsimp [v]; abel,inner_neg_right,neg_pos,h0v]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hfour) (sq_pos_of_ne_zero N.hD)
  have h3base : 0 < -⟪F.N 3,v⟫ := by
    rw [← inner_neg_right,hvrev]
    exact fourthEdge_035_back N hs
  have h4base : 0 < ⟪F.N 4,v⟫ := by
    rw [← F.hN,F.zero 4 4 (by decide),zero_sub,neg_pos]
    exact F.neg 4 6 (by decide)
  have lower (a b : ℝ) (hb' : 0 < b) (hr' : 0 < r*a+b) : 0 < l*a+b := by
    by_cases ha : 0 ≤ a
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hl.le ha) hb'
    · exact hr'.trans_le (add_le_add (mul_le_mul_of_nonpos_right hlr.le (le_of_not_ge ha)) (le_refl b))
  have h0l : ⟪F.N 0,fourth0143Slope x l⟫ < 0 := by
    have hh := lower ⟪F.N 0,u⟫ ⟪F.N 0,v⟫ h0base (by rw [hlin] at h0r; linarith only [h0r])
    rw [hlin]
    linarith only [hh]
  have h3l : 0 < ⟪F.N 3,fourth0143Slope x l⟫ := by
    have hh := lower (-⟪F.N 3,u⟫) (-⟪F.N 3,v⟫) h3base (by rw [hlin] at h3r; linarith only [h3r])
    rw [hlin]
    linarith only [hh]
  have h4l : ⟪F.N 4,fourth0143Slope x l⟫ < 0 := by
    have hh := lower ⟪F.N 4,u⟫ ⟪F.N 4,v⟫ h4base (by rw [hlin] at h4r; linarith only [h4r])
    rw [hlin]
    linarith only [hh]
  have h1base : 0 < -⟪F.N 1,v⟫ := by
    obtain ⟨he,_,_,_⟩ := fourthEdge_reverse_facing_values N
    rw [← inner_neg_right,hvrev,he]
    exact mul_pos (mul_pos (sub_pos.mpr hs) N.hh0) (sq_pos_of_ne_zero N.hD)
  have h1l : 0 < ⟪F.N 1,fourth0143Slope x l⟫ := by
    have he := lower (-⟪F.N 1,u⟫) (-⟪F.N 1,v⟫) h1base
      (by rw [hlin] at h1r; linarith only [h1r])
    rw [hlin]
    linarith only [he]
  have hcontinuous (i : Fin 9) : Continuous fun z : ℝ => ⟪F.N i,fourth0143Slope x z⟫ := by
    simp only [fourth0143Slope]
    fun_prop
  have hOpen : IsOpen {z : ℝ | ⟪F.N 0,fourth0143Slope x z⟫ < 0 ∧
      0 < ⟪F.N 1,fourth0143Slope x z⟫ ∧ 0 < ⟪F.N 3,fourth0143Slope x z⟫ ∧ ⟪F.N 4,fourth0143Slope x z⟫ < 0} :=
    (isOpen_lt (hcontinuous 0) continuous_const).inter
      ((isOpen_lt continuous_const (hcontinuous 1)).inter
        ((isOpen_lt continuous_const (hcontinuous 3)).inter (isOpen_lt (hcontinuous 4) continuous_const)))
  have hnear₀ : ∀ᶠ z in 𝓝 r, ⟪F.N 0,fourth0143Slope x z⟫ < 0 ∧
      0 < ⟪F.N 1,fourth0143Slope x z⟫ ∧ 0 < ⟪F.N 3,fourth0143Slope x z⟫ ∧ ⟪F.N 4,fourth0143Slope x z⟫ < 0 :=
    hOpen.mem_nhds ⟨h0r,h1r,h3r,h4r⟩
  have hnear := hnear₀.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi r))
  have hright : ∀ᶠ z in 𝓝[>] r, z ∈ Set.Ioi r := eventually_mem_nhdsWithin
  obtain ⟨z,⟨h0z,h1z,h3z,h4z⟩,hrz⟩ := (hnear.and hright).exists
  have hrz' : r < z := hrz
  have hgap : N.b0*l < k*(z-l) := by
    rw [← hrl]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right hrz' l) hh
  exact ⟨l,z,hl,hgap,
    fourth0143Slope_mem_closure_of_front_conditions N l hl hb hp hCross h1l h0l h2zero.le h3l h4l,
    fourth0143Slope_mem_closure_of_front_conditions N z (hl.trans (hlr.trans hrz')) hb hp hCross
      h1z h0z (h2nonpos z (hlr.trans hrz').le) h3z h4z⟩

/-- Three strict facings suffice to put both sides of the critical
interval within the axial 0143 view cone. -/
theorem Chamber29Remaining.chamber0143WidePair_of_criticalFacings (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hg : Chamber0143CriticalFacings N) : Chamber0143WidePair N := by
  obtain ⟨hp,h0,h3,h4⟩ := hg
  have hCross : 0 < NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t + N.t*(N.h0-1) := by
    nlinarith only [hp,mul_pos N.ht N.hh0]
  have ht0 := mul_pos N.ht N.hh0
  have hL : 0 < fourth0143LowerSlope N := by
    have hf := fourthEdge_012_forward_of_0153 N hc hs
    have hn := Chamber29Remaining.fourthEdge_023_negative N h hs hf
    obtain ⟨_,_,_,he⟩ := fourthEdge_reverse_facing_values N
    dsimp only [fourth0143LowerSlope]
    rw [he]
    apply div_pos (mul_pos (sub_pos.mpr hn) (sq_pos_of_ne_zero N.hD))
    rw [← (s0x_fac29 N.facets).hN, (s0x_fac29 N.facets).zero 2 3 (by decide),zero_sub,neg_pos]
    exact (s0x_fac29 N.facets).neg 2 6 (by decide)
  have hr : 0 < fourth0143CriticalSlope N :=
    mul_pos hL (add_pos zero_lt_one (div_pos h.1.2.1 ht0))
  exact ⟨hp, fourth0143Pair_of_criticalFacings N h hc hs (N.ht.trans_le hp) hCross
    _ ht0 h0 (fourth0143Slope_015_of_P0_ge_t N _ hr hs h.1.2.1 hp) h3 h4⟩

/-- The normal-form coefficient of the fifth edge in vertex 0
is positive throughout the canonical chamber. -/
theorem fourth0143_P0_pos (N : NF29 x) (hb : 0 < N.b0) :
    0 < NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t := by
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let a := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  have ha : 0 < a := N.d035
  have hS := sub_pos.mpr N.hst
  have hdiff : 0 < N.b0*N.s-N.a0*N.t :=
    sub_pos.mpr ((mul_neg_of_neg_of_pos N.ha0 N.ht).trans (mul_pos hb N.hs))
  have he : N.s*p-N.t*a = (N.s+N.t-1)*(N.b0*N.s-N.a0*N.t) := by
    dsimp [p,a,NF29.P0_sp,NF29.D035_sp]
    ring
  apply pos_of_mul_pos_right _ N.hs.le
  linarith only [he,mul_pos hS hdiff,mul_pos N.ht ha]

/-- The 03 depth row gives a wider required gap with a weaker scalar
hypothesis. Use it when the 01 certificate cannot use its 14 row. -/
def Chamber0143ThirdCriticalFacings (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let q := fourth0143Slope x (fourth0143LowerSlope N*(1+N.b0/(N.t*(N.h0-1))))
  ⟪F.N 0,q⟫ < 0 ∧ 0 < ⟪F.N 1,q⟫ ∧ 0 < ⟪F.N 3,q⟫ ∧ ⟪F.N 4,q⟫ < 0

theorem Chamber29Remaining.not_chamber0143ThirdCriticalFacings (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1) :
    ¬ Chamber0143ThirdCriticalFacings N := by
  rintro ⟨h0,h1,h3,h4⟩
  have hp := fourth0143_P0_pos N h.1.2.1
  obtain ⟨h2,h20⟩ := Chamber29Remaining.double_negative_unit_height_cut N h hc hs
  have hh := h2.trans h20
  have hk := mul_pos N.ht (sub_pos.mpr hh)
  obtain ⟨l,r,hl,hgap,hL,hR⟩ := fourth0143Pair_of_criticalFacings N h hc hs hp
    (add_pos hp hk) _ hk h0 h1 h3 h4
  have h23 : Hole29R23 x N := h.2.1.1.1.1.1.1
  have hOB := (hole29_of_hole29R7 h23.1.1.1.1.1.1.1.1.1.1.1.1.1).2.2.1
  apply notLex_of_holeR23 N h23
  apply lexAny_of_fourth0143SeparatedSlopes N hOB h.1.2.1 3 1 (by decide)
    (N.t*(N.h0-1)) (NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t) l r hk hp.le hl hgap _ hL hR
  dsimp [NF29.P0_sp]
  nf29_vec N

/-- The pentagonal rim joined to 0143 across the 012 wall. -/
def fourth02143Cycle : ZMod 5 → Fin 7 := ![0,2,1,4,3]

private theorem robUni_fourth02143 (z : Fin 7 → ℝ)
    (h0 : z 0 < z 3) (h2 : z 2 < z 3) (h3 : z 3 < z 4)
    (hlo : z 2 < z 0 ∨ z 2 < z 1) :
    RobUni (fun i => z (fourth02143Cycle i)) := by
  apply robUni_of_no_fifthAlternates
  intro i flip hi
  fin_cases i <;> cases flip <;>
    simp [FifthAlternates,fifthPentagonQuartet,fourth02143Cycle,Matrix.cons_val] at hi <;>
    obtain ⟨ha,hb,hc,hd⟩ := hi <;> rcases hlo with hh | hh <;>
    linarith only [h0,h2,h3,hh,ha,hb,hc,hd]

open LexCell in
/-- The axial ray on the 012-forward side has the 02143 pentagon.
Facet 346 is turned forward by a tilt opposite the fifth edge. -/
theorem fourth02143_slope_cell (N : NF29 x) (r : ℝ) (hr : 0 < r)
    (h0 : 0 < ⟪(s0x_fac29 N.facets).N 0,fourth0143Slope x r⟫)
    (h1 : 0 < ⟪(s0x_fac29 N.facets).N 1,fourth0143Slope x r⟫)
    (h2 : ⟪(s0x_fac29 N.facets).N 2,fourth0143Slope x r⟫ < 0)
    (h3 : 0 < ⟪(s0x_fac29 N.facets).N 3,fourth0143Slope x r⟫)
    (h4 : ⟪(s0x_fac29 N.facets).N 4,fourth0143Slope x r⟫ < 0) :
    let F := s0x_fac29 N.facets
    let U : Finset (Fin 9) := {0,1,3,5,7,8}
    let Dn : Finset (Fin 9) := {2,4,6}
    CellLe F U Dn (fourth0143Slope x r) ∧ ∃ a, CellAt F U Dn a := by
  let F := s0x_fac29 N.facets
  let q := fourth0143Slope x r
  let u := x 3-x 6
  let v := x 4-x 6
  let d := x 6-x 5
  let U : Finset (Fin 9) := {0,1,3,5,7,8}
  let Dn : Finset (Fin 9) := {2,4,6}
  have hcomp (i : Fin 9) : ⟪F.N i,q⟫ = -r*⟪F.N i,u⟫-⟪F.N i,v⟫ := by
    change ⟪F.N i,-r • u-v⟫ = _
    rw [inner_sub_right,real_inner_smul_right]
  have hpos (i : Fin 9) (h3 : 3 ∈ s0x_S29 i) (h6 : 6 ∉ s0x_S29 i) :
      0 < ⟪F.N i,u⟫ := by
    rw [← F.hN,F.zero i 3 h3,zero_sub,neg_pos]
    exact F.neg i 6 h6
  have hzU (i : Fin 9) (h3 : 3 ∈ s0x_S29 i) (h6 : 6 ∈ s0x_S29 i) :
      ⟪F.N i,u⟫ = 0 := by
    rw [← F.hN,F.zero i 3 h3,F.zero i 6 h6,sub_self]
  have hzV (i : Fin 9) (h4 : 4 ∈ s0x_S29 i) (h6 : 6 ∈ s0x_S29 i) :
      ⟪F.N i,v⟫ = 0 := by
    rw [← F.hN,F.zero i 4 h4,F.zero i 6 h6,sub_self]
  have h5 : 0 < ⟪F.N 5,q⟫ := by
    rw [hcomp,hzV 5 (by decide) (by decide),sub_zero]
    apply mul_pos_of_neg_of_neg (neg_neg_of_pos hr)
    rw [← F.hN,F.zero 5 6 (by decide),sub_zero]
    exact F.neg 5 3 (by decide)
  have h6 : ⟪F.N 6,q⟫ < 0 := by
    have hv : 0 < ⟪F.N 6,v⟫ := by
      rw [← F.hN,F.zero 6 4 (by decide),zero_sub,neg_pos]
      exact F.neg 6 6 (by decide)
    rw [hcomp]
    exact sub_neg.mpr ((mul_neg_of_neg_of_pos (neg_neg_of_pos hr)
      (hpos 6 (by decide) (by decide))).trans hv)
  have h7 : ⟪F.N 7,q⟫ = 0 := by
    rw [hcomp,hzU 7 (by decide) (by decide),hzV 7 (by decide) (by decide),mul_zero,sub_zero]
  have h7d : 0 < ⟪F.N 7,d⟫ := by
    rw [← F.hN,F.zero 7 6 (by decide),zero_sub,neg_pos]
    exact F.neg 7 5 (by decide)
  have h8 : 0 < ⟪F.N 8,q⟫ := by
    rw [hcomp,hzU 8 (by decide) (by decide),mul_zero,zero_sub,neg_pos,
      ← F.hN,F.zero 8 6 (by decide),sub_zero]
    exact F.neg 8 4 (by decide)
  have hu (i : Fin 9) (hi : i ∈ U) : LexPos3 ⟪F.N i,q⟫ ⟪F.N i,d⟫ 0 := by
    change i ∈ ({0,1,3,5,7,8} : Finset (Fin 9)) at hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Or.inl h0,Or.inl h1,Or.inl h3,Or.inl h5,Or.inr ⟨h7,Or.inl h7d⟩,Or.inl h8]
  have hd (i : Fin 9) (hi : i ∈ Dn) : ⟪F.N i,q⟫ < 0 := by
    change i ∈ ({2,4,6} : Finset (Fin 9)) at hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [h2,h4,h6]
  have hcell : ∀ᶠ e in 𝓝[>] (0 : ℝ), CellAt F U Dn (q+e • d) := by
    refine (Filter.eventually_all_finset U |>.2 fun i hi => ?_).and
      (Filter.eventually_all_finset Dn |>.2 fun i hi => ?_)
    · filter_upwards [ev_lexPos3 (hu i hi)] with e he
      simpa only [inner_add_right,real_inner_smul_right,mul_zero,add_zero] using he
    · filter_upwards [ev_lexPos3 (Or.inl (neg_pos.mpr (hd i hi)) :
        LexPos3 (-⟪F.N i,q⟫) (-⟪F.N i,d⟫) 0)] with e he
      rw [inner_add_right,real_inner_smul_right]
      linarith only [he]
  obtain ⟨e,he⟩ := hcell.exists
  refine ⟨⟨?_,fun i hi => (hd i hi).le⟩,q+e • d,he⟩
  intro i hi
  rcases hu i hi with hh | ⟨hh,_⟩
  · exact hh.le
  · exact hh.ge

/-- A positive second-height margin imposes the stricter cap cut on
del2, and therefore implies the D234 cut used at the upper view. -/
theorem secondHeight_margin_cap_cut (N : NF29 x) (ht : N.t < 1)
    (hm : 0 < (1-N.t)*(N.a2+N.h2)+N.s*N.b2) :
    N.del2 < 1 ∧ N.D234 < N.t := by
  have hdel : N.del2 < 1 := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr ht).le
    dsimp only [NF29.del2]
    nlinarith only [hm, mul_neg_of_neg_of_pos N.hb2 (sub_pos.mpr N.hst)]
  exact ⟨hdel, (D234_lt_t_del2 N).trans
    (by simpa only [mul_one] using mul_lt_mul_of_pos_left hdel N.ht)⟩

/-- The axial view beyond the 03 critical slope with the 02143 facings. -/
def Chamber02143UpperRay (N : NF29 x) (r : ℝ) : Prop :=
  let F := s0x_fac29 N.facets
  let l := fourth0143LowerSlope N
  let q := fourth0143Slope x r
  0 < l ∧ fourth0143Slope x l ∈ closure (fifthBackupViews N .rim0143) ∧
    N.b0*l < N.t*(N.h0-1)*(r-l) ∧
    0 < ⟪F.N 0,q⟫ ∧ 0 < ⟪F.N 1,q⟫ ∧ ⟪F.N 2,q⟫ < 0 ∧
    0 < ⟪F.N 3,q⟫ ∧ ⟪F.N 4,q⟫ < 0

private theorem Chamber29Remaining.chamber02143_axial_comparisons (N : NF29 x)
    (h : Chamber29Remaining N) (r : ℝ) (hg : Chamber02143UpperRay N r)
    (hk : 0 < N.t*(N.h0-1)) :
    let q := fourth0143Slope x r
    let l := fourth0143LowerSlope N
    let k := N.t*(N.h0-1)
    let v := x 4-x 6
    let w := x 1-x 4
    0 < r ∧ 0 < ⟪x 4-x 3,q⟫ ∧
      (k*(r-l)-N.b0*l)*⟪v,v⟫ ≤ l*(k*⟪x 4-x 3,q⟫+N.b0*⟪v,q⟫) ∧
      ⟪w,q⟫ ≤ (r-l)*(-⟪w,x 3-x 6⟫) := by
  let l := fourth0143LowerSlope N
  obtain ⟨hl,hL,hgap,_⟩ := hg
  let q := fourth0143Slope x r
  let qL := fourth0143Slope x l
  let u := x 3-x 6
  let v := x 4-x 6
  let w := x 1-x 4
  let A := ⟪u,v⟫
  let B := ⟪v,v⟫
  let K := ⟪u-v,u⟫
  let k := N.t*(N.h0-1)
  have hb := h.1.2.1
  have h23 : Hole29R23 x N := h.2.1.1.1.1.1.1
  have hOB := (hole29_of_hole29R7 h23.1.1.1.1.1.1.1.1.1.1.1.1.1).2.2.1
  have hn := notLex_of_holeR23 N h23
  have hA : A ≤ 0 := hOB.1
  have hB : 0 < B := real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
  have hrl : 0 < r-l := pos_of_mul_pos_right ((mul_pos hb hl).trans hgap) hk.le
  have hr : 0 < r := by linarith only [hl,hrl]
  have hcol (a : ℝ) : ⟪x 4-x 3,fourth0143Slope x a⟫ = a*K + A-B := by
    change ⟪x 4-x 3,-a • u-v⟫ = _
    rw [show x 4-x 3 = -(u-v) by dsimp [u,v]; abel,inner_neg_left,
      inner_sub_right,real_inner_smul_right,inner_sub_left u v v]
    change -(-a*K-(A-B)) = _
    ring
  have hlow := fifthBackupRows_of_not_lexAny N .rim0143 hn hL (3 : Fin 4)
  change 0 ≤ ⟪x 4-x 3,qL⟫ at hlow
  rw [hcol] at hlow
  have hlow' : B-A ≤ l*K := by linarith only [hlow]
  have h43 : 0 < ⟪x 4-x 3,q⟫ := by
    rw [hcol]
    apply pos_of_mul_pos_right _ hl.le
    nlinarith only [mul_le_mul_of_nonneg_left hlow' hr.le,
      mul_pos hrl hB,mul_nonpos_of_nonneg_of_nonpos hrl.le hA]
  have hvq : ⟪v,q⟫ = -(r*A+B) := by
    change ⟪v,-r • u-v⟫ = _
    rw [inner_sub_right,real_inner_smul_right,← real_inner_comm v u]
    change -r*A-B = _
    ring
  have hmargin : (k*(r-l)-N.b0*l)*B ≤ l*(k*⟪x 4-x 3,q⟫+N.b0*⟪v,q⟫) := by
    rw [hcol,hvq]
    have h1 := mul_le_mul_of_nonneg_left hlow' (mul_pos hk hr).le
    have h2 : 0 ≤ (k*(r-l)+N.b0*l*r)*(-A) := by
      exact mul_nonneg (add_nonneg (mul_nonneg hk.le hrl.le)
        (mul_nonneg (mul_nonneg hb.le hl.le) hr.le)) (neg_nonneg.mpr hA)
    nlinarith only [h1,h2]
  have hw := fifthBackupRows_of_not_lexAny N .rim0143 hn hL (2 : Fin 4)
  change 0 ≤ ⟪x 4-x 1,qL⟫ at hw
  rw [show x 4-x 1 = -w by dsimp [w]; abel,inner_neg_left,neg_nonneg] at hw
  have hwq : ⟪w,q⟫ = ⟪w,qL⟫+(r-l)*(-⟪w,u⟫) := by
    change ⟪w,-r • u-v⟫ = ⟪w,-l • u-v⟫+_
    simp only [inner_sub_right,real_inner_smul_right]
    ring
  exact ⟨hr,h43,hmargin,by rw [hwq]; linarith only [hw]⟩

/-- On the 41 side of the upper pentagon, robust unimodality leaves
a single alternating depth order, with 2 above 0 and 1. -/
theorem Chamber29Remaining.chamber02143_upper_cases (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (r : ℝ) (hg : Chamber02143UpperRay N r)
    (h14 : ⟪x 1,fourth0143Slope x r⟫ ≤ ⟪x 4,fourth0143Slope x r⟫) :
    IsRupert (univ.image x) ∨
      let z := fun i => ⟪x i,fourth0143Slope x r⟫
      z 0 ≤ z 2 ∧ z 1 ≤ z 2 ∧ z 2 < z 3 ∧ z 3 < z 4 ∧
        0 < (1-N.t)*(N.a2+N.h2)+N.s*N.b2 := by
  let l := fourth0143LowerSlope N
  have hfacts := hg
  obtain ⟨hl,_,hgap,h0,h1,h2,h3,h4⟩ := hfacts
  let q := fourth0143Slope x r
  let u := x 3-x 6
  let v := x 4-x 6
  let w := x 1-x 4
  let e := x 5-x 6
  let B := ⟪v,v⟫
  let z : Fin 7 → ℝ := fun i => ⟪x i,q⟫
  let k := N.t*(N.h0-1)
  let S := N.s+N.t-1
  have hS : 0 < S := sub_pos.mpr N.hst
  have hb := h.1.2.1
  have h23 : Hole29R23 x N := h.2.1.1.1.1.1.1
  have hOB := (hole29_of_hole29R7 h23.1.1.1.1.1.1.1.1.1.1.1.1.1).2.2.1
  have hB : 0 < B := real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
  obtain ⟨h2h,h20⟩ := Chamber29Remaining.double_negative_unit_height_cut N h hc hs
  have hk : 0 < k := mul_pos N.ht (sub_pos.mpr (h2h.trans h20))
  obtain ⟨hr,hpos43,hmargin,_⟩ := Chamber29Remaining.chamber02143_axial_comparisons N h r hg hk
  have h43neg : ⟪u-v,q⟫ < 0 := by
    rw [show u-v = -(x 4-x 3) by dsimp [u,v]; abel,inner_neg_left,neg_lt_zero]
    exact hpos43
  have hw : ⟪w,q⟫ ≤ 0 := by
    rw [inner_sub_left]
    exact sub_nonpos.mpr h14
  have heq : 0 ≤ ⟪e,q⟫ := by
    change 0 ≤ ⟪e,-r • u-v⟫
    rw [inner_sub_right,real_inner_smul_right,← real_inner_comm e u,← real_inner_comm e v]
    exact sub_nonneg.mpr (hOB.2.2.trans (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hr.le) hOB.2.1))
  have hvec : S • w = (1-N.t) • v + N.t • e := by
    dsimp [S,w,v,e]
    nf29_vec N
  have hinner := congrArg (fun y : ℝ³ => ⟪y,q⟫) hvec
  simp only [inner_add_left,real_inner_smul_left] at hinner
  have hvnonpos : ⟪v,q⟫ ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr hc.1)
    linarith only [hinner,mul_nonneg N.ht.le heq,mul_nonpos_of_nonneg_of_nonpos hS.le hw]
  have hv20 : N.t • (x 0-x 3) =
      k • (u-v)-N.b0 • v+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t • w := by
    dsimp [k,u,v,w,NF29.P0_sp]
    nf29_vec N
  have hv23 : N.t • (x 2-x 3) =
      (N.t*(N.h2-1)) • (u-v)-N.b2 • v+N.D234 • w := by
    dsimp [u,v,w,NF29.D234]
    nf29_vec N
  have h03 : z 0 < z 3 := by
    have he := congrArg (fun y : ℝ³ => ⟪y,q⟫) hv20
    simp only [inner_add_left,inner_sub_left,real_inner_smul_left] at he
    have hbound : k*⟪u-v,q⟫-N.b0*⟪v,q⟫ < 0 := by
      have hgapB := mul_pos (sub_pos.mpr hgap) hB
      have hh := pos_of_mul_pos_right (hgapB.trans_le hmargin) hl.le
      rw [show u-v = -(x 4-x 3) by dsimp [u,v]; abel,inner_neg_left]
      linarith only [hh]
    have hval : N.t*(z 0-z 3) = k*⟪u-v,q⟫-N.b0*⟪v,q⟫+
        NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t*⟪w,q⟫ := by
      simpa only [z,inner_sub_left] using he
    apply sub_neg.mp (neg_of_mul_neg_right _ N.ht.le)
    rw [hval]
    exact add_neg_of_neg_of_nonpos hbound
      (mul_nonpos_of_nonneg_of_nonpos (fourth0143_P0_pos N hb).le hw)
  have h23' : z 2 < z 3 := by
    have he := congrArg (fun y : ℝ³ => ⟪y,q⟫) hv23
    simp only [inner_add_left,inner_sub_left,real_inner_smul_left] at he
    have hval : N.t*(z 2-z 3) = N.t*(N.h2-1)*⟪u-v,q⟫-N.b2*⟪v,q⟫+
        N.D234*⟪w,q⟫ := by
      simpa only [z,inner_sub_left] using he
    apply sub_neg.mp (neg_of_mul_neg_right _ N.ht.le)
    rw [hval]
    exact add_neg_of_neg_of_nonpos
       (sub_neg.mpr ((mul_neg_of_pos_of_neg (mul_pos N.ht (sub_pos.mpr h2h)) h43neg).trans_le
         (mul_nonneg_of_nonpos_of_nonpos N.hb2.le hvnonpos)))
       (mul_nonpos_of_nonneg_of_nonpos N.d234.le hw)
  have h34 : z 3 < z 4 := by
    apply sub_neg.mp
    rw [← inner_sub_left, show x 3-x 4 = u-v by dsimp [u,v]; abel]
    exact h43neg
  by_cases hlo : z 2 < z 0 ∨ z 2 < z 1
  · left
    obtain ⟨hweak,_,hstrict⟩ := fourth02143_slope_cell N r hr h0 h1 h2 h3 h4
    exact isRupert_of_closedCell (k := 5) (by decide) (s0x_fac29 N.facets) N.inj
      (c := fourth02143Cycle) (by decide) (by decide) hstrict hweak
      (robUni_fourth02143 z h03 h23' h34 hlo)
  · have h02 : z 0 ≤ z 2 := le_of_not_gt (fun hh => hlo (Or.inl hh))
    have h12 : z 1 ≤ z 2 := le_of_not_gt (fun hh => hlo (Or.inr hh))
    have h21 : 0 ≤ z 2-z 1 := sub_nonneg.mpr h12
    have hsmall : N.D234 < N.t := by
      by_contra! hD
      have hv21 : N.t • (x 2-x 1) =
          (N.t*N.h2) • (u-v)-N.b2 • v+(N.D234-N.t) • w := by
        dsimp [u,v,w,NF29.D234]
        nf29_vec N
      have he := congrArg (fun y : ℝ³ => ⟪y,q⟫) hv21
      simp only [inner_add_left,inner_sub_left,real_inner_smul_left] at he
      have hval : N.t*(z 2-z 1) = N.t*N.h2*⟪u-v,q⟫-N.b2*⟪v,q⟫+
          (N.D234-N.t)*⟪w,q⟫ := by simpa only [z,inner_sub_left] using he
      have hnR := add_neg_of_neg_of_nonpos
        (sub_neg.mpr ((mul_neg_of_pos_of_neg (mul_pos N.ht N.hh2) h43neg).trans_le
          (mul_nonneg_of_nonpos_of_nonpos N.hb2.le hvnonpos)))
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hD) hw)
      exact hnR.not_ge (hval ▸ mul_nonneg N.ht.le h21)
    let c := (1-N.t)*(N.a2+N.h2)+N.s*N.b2
    have hcpos : 0 < c := by
      by_contra! hbad
      have hv21 : S • (x 2-x 1) =
          (S*N.h2) • (u-v)-c • v+(N.D234-N.t) • e := by
        dsimp [S,c,u,v,e,NF29.D234]
        nf29_vec N
      have he := congrArg (fun y : ℝ³ => ⟪y,q⟫) hv21
      simp only [inner_add_left,inner_sub_left,real_inner_smul_left] at he
      have hval : S*(z 2-z 1) = S*N.h2*⟪u-v,q⟫-c*⟪v,q⟫+
          (N.D234-N.t)*⟪e,q⟫ := by simpa only [z,inner_sub_left] using he
      have hnR := add_neg_of_neg_of_nonpos
        (sub_neg.mpr ((mul_neg_of_pos_of_neg (mul_pos hS N.hh2) h43neg).trans_le
          (mul_nonneg_of_nonpos_of_nonpos hbad hvnonpos)))
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsmall.le) heq)
      exact hnR.not_ge (hval ▸ mul_nonneg hS.le h21)
    exact Or.inr ⟨h02,h12,h23',h34,hcpos⟩

private theorem robUni_fourth02143_of_14 (z : Fin 7 → ℝ)
    (h34 : z 3 < z 4) (h41 : z 4 < z 1)
    (hno : ¬ (z 3 ≤ z 0 ∧ z 2 ≤ z 0 ∧ z 2 ≤ z 1)) :
    RobUni (fun i => z (fourth02143Cycle i)) := by
  apply robUni_of_no_fifthAlternates
  intro i flip hi
  fin_cases i <;> cases flip <;>
    simp [FifthAlternates,fifthPentagonQuartet,fourth02143Cycle,Matrix.cons_val] at hi <;>
    obtain ⟨ha,hb,hc,hd⟩ := hi
  all_goals
    first
    | linarith only [h34,h41,ha,hb,hc,hd]
    | apply hno
      exact ⟨by linarith only [h34,h41,ha,hb,hc,hd],
        by linarith only [h34,h41,ha,hb,hc,hd],
        by linarith only [h34,h41,ha,hb,hc,hd]⟩

/-- On the opposite metric side of the upper pentagon, the remaining
depth order requires a quantitatively nonzero third-edge coupling. -/
def Chamber02143OppositeDepthFailure (N : NF29 x) (r : ℝ) : Prop :=
  let v := x 4-x 6
  let q := fourth0143Slope x r
  let z := fun i => ⟪x i,q⟫
  let l := fourth0143LowerSlope N
  let k := N.t*(N.h0-1)
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  z 3 ≤ z 0 ∧ z 2 ≤ z 0 ∧ z 2 ≤ z 1 ∧
    (k*(r-l)-N.b0*l)*⟪v,v⟫ ≤ l*p*(r-l)*(-⟪x 1-x 4,x 3-x 6⟫)

theorem Chamber29Remaining.chamber02143_opposite_cases (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (r : ℝ) (hg : Chamber02143UpperRay N r)
    (h41 : ⟪x 4,fourth0143Slope x r⟫ < ⟪x 1,fourth0143Slope x r⟫) :
    IsRupert (univ.image x) ∨ Chamber02143OppositeDepthFailure N r := by
  let l := fourth0143LowerSlope N
  let q := fourth0143Slope x r
  let z : Fin 7 → ℝ := fun i => ⟪x i,q⟫
  let u := x 3-x 6
  let v := x 4-x 6
  let w := x 1-x 4
  let k := N.t*(N.h0-1)
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  have hfacts := hg
  obtain ⟨hl,_,_,h0,h1,h2,h3,h4⟩ := hfacts
  obtain ⟨hh2,hh20⟩ := Chamber29Remaining.double_negative_unit_height_cut N h hc hs
  have hk : 0 < k := mul_pos N.ht (sub_pos.mpr (hh2.trans hh20))
  have hp : 0 < p := fourth0143_P0_pos N h.1.2.1
  obtain ⟨hr,hpos43,hmargin,hw⟩ := Chamber29Remaining.chamber02143_axial_comparisons N h r hg hk
  have h34 : z 3 < z 4 := by
    apply sub_pos.mp
    rw [← inner_sub_left]
    exact hpos43
  by_cases hz : z 3 ≤ z 0 ∧ z 2 ≤ z 0 ∧ z 2 ≤ z 1
  · right
    have hv03 : N.t • (x 0-x 3) =
        k • (u-v)-N.b0 • v+p • w := by
      dsimp [k,u,v,w,p,NF29.P0_sp]
      nf29_vec N
    have he := congrArg (fun y : ℝ³ => ⟪y,q⟫) hv03
    rw [show u-v = -(x 4-x 3) by dsimp [u,v]; abel] at he
    simp only [inner_add_left,inner_sub_left (x 0) (x 3) q,
      inner_sub_left (k • -(x 4-x 3)) (N.b0 • v) q,real_inner_smul_left,inner_neg_left] at he
    have hval : N.t*(z 0-z 3) =
        -(k*⟪x 4-x 3,q⟫+N.b0*⟪v,q⟫)+p*⟪w,q⟫ := by
      dsimp only [z]
      linarith only [he]
    have hW : k*⟪x 4-x 3,q⟫+N.b0*⟪v,q⟫ ≤ p*⟪w,q⟫ := by
      linarith only [hval,mul_nonneg N.ht.le (sub_nonneg.mpr hz.1)]
    refine ⟨hz.1,hz.2.1,hz.2.2,?_⟩
    calc
      _ ≤ l*(k*⟪x 4-x 3,q⟫+N.b0*⟪v,q⟫) := hmargin
      _ ≤ l*(p*⟪w,q⟫) := mul_le_mul_of_nonneg_left hW hl.le
      _ ≤ l*(p*((r-l)*(-⟪w,u⟫))) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hw hp.le) hl.le
      _ = _ := by ring
  · left
    obtain ⟨hweak,_,hstrict⟩ := fourth02143_slope_cell N r hr h0 h1 h2 h3 h4
    exact isRupert_of_closedCell (k := 5) (by decide) (s0x_fac29 N.facets) N.inj
      (c := fourth02143Cycle) (by decide) (by decide) hstrict hweak
      (robUni_fourth02143_of_14 z h34 h41 hz)

/-- The full upper view closes when a shape test removes its 41 side
and the metric lies below the explicit third-edge coupling margin. -/
theorem Chamber29Remaining.rupert_of_upper02143_metric_gap (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (r : ℝ) (hg : Chamber02143UpperRay N r)
    (hshape : (1-N.t)*(N.a2+N.h2)+N.s*N.b2 ≤ 0)
    (hm : let l := fourth0143LowerSlope N
          let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
          l*p*(r-l)*(-⟪x 1-x 4,x 3-x 6⟫) <
            (N.t*(N.h0-1)*(r-l)-N.b0*l)*⟪x 4-x 6,x 4-x 6⟫) :
    IsRupert (univ.image x) := by
  by_cases h14 : ⟪x 1,fourth0143Slope x r⟫ ≤ ⟪x 4,fourth0143Slope x r⟫
  · refine (h.chamber02143_upper_cases N hc hs r hg h14).resolve_right ?_
    rintro ⟨_,_,_,_,hC⟩
    exact hC.not_ge hshape
  · refine (h.chamber02143_opposite_cases N hc hs r hg (lt_of_not_ge h14)).resolve_right ?_
    intro hf
    exact (not_le_of_gt hm) hf.2.2.2

/-- In particular a third edge orthogonal to both cap edges lies
strictly inside the covered metric region of the upper view. -/
theorem Chamber29Remaining.rupert_of_upper02143_right_third (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (r : ℝ) (hg : Chamber02143UpperRay N r)
    (hshape : (1-N.t)*(N.a2+N.h2)+N.s*N.b2 ≤ 0)
    (h34 : ⟪x 3-x 6,x 4-x 6⟫ = 0) (h35 : ⟪x 3-x 6,x 5-x 6⟫ = 0) :
    IsRupert (univ.image x) := by
  apply h.rupert_of_upper02143_metric_gap N hc hs r hg hshape
  let l := fourth0143LowerSlope N
  let S := N.s+N.t-1
  let u := x 3-x 6
  have he : S • (x 1-x 4) =
      (1-N.t) • (x 4-x 6) + N.t • (x 5-x 6) := by
    dsimp [S]
    nf29_vec N
  have hdot := congrArg (fun y : ℝ³ => ⟪u,y⟫) he
  simp only [u,inner_add_right,real_inner_smul_right,h34,h35,mul_zero,add_zero] at hdot
  have hz : ⟪x 1-x 4,u⟫ = 0 := by
    rw [← real_inner_comm]
    exact (mul_eq_zero.mp hdot).resolve_left (sub_pos.mpr N.hst).ne'
  change l*NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t*(r-l)*(-⟪x 1-x 4,u⟫) < _
  rw [hz,neg_zero,mul_zero]
  exact mul_pos (sub_pos.mpr hg.2.2.1)
    (real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide))))

/-- The weighted difference of the cap determinants has an exact
height-determinant term and a lateral saving. -/
theorem D234_height_weighted_eq (N : NF29 x) :
    N.h0*N.D234 + (N.s+N.t-1)*N.P5 =
      N.h2*NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t + N.t*N.V := by
  dsimp [NF29.D234,NF29.P5,NF29.P0_sp,NF29.V]
  ring

/-- The low-P0 branch has a height-weighted upper bound on D234,
including both determinant savings. -/
theorem lowP0_D234_bound (N : NF29 x)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) :
    N.h0*N.D234 + (N.s+N.t-1)*N.P5 < N.t*(N.h2+N.V) := by
  rw [D234_height_weighted_eq]
  nlinarith only [mul_lt_mul_of_pos_left hp N.hh2]

/-- In the low-P0 branch, V is strictly above the negative second height. -/
theorem lowP0_V_lower (N : NF29 x)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) : -N.h2 < N.V := by
  have hpos : 0 < N.h0*N.D234 + (N.s+N.t-1)*N.P5 :=
    add_pos (mul_pos N.hh0 N.d234)
      (mul_pos (sub_pos.mpr N.hst) (by simpa [NF29.P5,mul_comm] using N.hF4))
  have hsum := pos_of_mul_pos_right (hpos.trans (lowP0_D234_bound N hp)) N.ht.le
  linarith only [hsum]

/-- A sufficient shape test for the mined 7/9 bound, retaining
both determinant savings from the weighted bound. -/
theorem D234_lt_seven_ninths_of_lowP0 (N : NF29 x)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t)
    (hg : N.t*(9*(N.h2+N.V)-7*N.h0) ≤ 9*(N.s+N.t-1)*N.P5) :
    (9:ℝ)/7*N.D234 < N.t := by
  apply lt_of_mul_lt_mul_left _ N.hh0.le
  have hb := lowP0_D234_bound N hp
  nlinarith only [hb,hg]

/-- Three sparse comparisons from the solver shortlist follow on
the entire sector below both cap walls. -/
theorem Chamber29Remaining.below_walls_sparse_bounds (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1) :
    NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t-N.t < (-N.a0)*N.t ∧
      N.b2+N.t*(N.h2-1) < (-N.a0)*N.t ∧
      N.D234 < (-N.a0)*N.t := by
  obtain ⟨hh2,h20⟩ := h.double_negative_unit_height_cut N hc hs
  have hh0 := hh2.trans h20
  have hb := h.1.2.1
  have hdel : N.del0 < -N.a0 := by
    dsimp [NF29.del0]
    linarith only [hh0,hb]
  have hD := (h.height_reversal_determinants N h20.le).2.2.1
  refine ⟨?_,?_,?_⟩
  · dsimp [NF29.P0_sp]
    nlinarith only [mul_neg_of_neg_of_pos (sub_neg.mpr hs) hb,
      mul_pos N.ht N.hh0]
  · have hineq : N.h2-1 < -N.a0 := by linarith only [N.t345_0,h20,hb]
    nlinarith only [mul_lt_mul_of_pos_right hineq N.ht,N.hb2]
  · simpa only [mul_comm N.t (-N.a0)] using hD.trans (mul_lt_mul_of_pos_left hdel N.ht)

/-- The two edge directions bound the first height between explicit
linear functions of the second. The fourth and fifth 023 facings
bound the width by a multiple of the cap excess s+t-1. -/
def FourthFifthHeightBand (N : NF29 x) : Prop :=
    let X5 := (1-N.t)*(-N.a0)-N.s*N.b0
    let Y5 := (1-N.t)*(-N.a2)-N.s*N.b2
    let X4 := N.t*(-N.a0)-(1-N.s)*N.b0
    let Y4 := N.t*(-N.a2)-(1-N.s)*N.b2
    0 < Y5 ∧ 0 < Y4 ∧ N.h0*Y5 < N.h2*X5 ∧
      (N.h2-1)*X5 < (N.h0-1)*Y5 ∧ (N.h0-1)*Y4 < (N.h2-1)*X4

theorem Chamber29Remaining.double_negative_height_band (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1) :
    FourthFifthHeightBand N := by
  let X5 := (1-N.t)*(-N.a0)-N.s*N.b0
  let Y5 := (1-N.t)*(-N.a2)-N.s*N.b2
  let X4 := N.t*(-N.a0)-(1-N.s)*N.b0
  let Y4 := N.t*(-N.a2)-(1-N.s)*N.b2
  have hY5 : 0 < Y5 :=
    sub_pos.mpr ((mul_neg_of_pos_of_neg N.hs N.hb2).trans
      (mul_pos (sub_pos.mpr hc.1) (neg_pos.mpr h.1.1)))
  have hY4 : 0 < Y4 :=
    sub_pos.mpr ((mul_neg_of_pos_of_neg (sub_pos.mpr hs) N.hb2).trans
      (mul_pos N.ht (neg_pos.mpr h.1.1)))
  have h012 : N.h0*Y5-N.h2*X5 = N.s*N.P5-(1-N.t)*N.P4 := by
    dsimp [X5,Y5,NF29.P4,NF29.P5]
    ring
  have h023 : (N.h2-1)*X5-(N.h0-1)*Y5 = N.s*N.dG4-(1-N.t)*N.dG := by
    dsimp [X5,Y5,NF29.dG,NF29.dG4]
    ring
  have h023' : (N.h2-1)*X4-(N.h0-1)*Y4 = (1-N.s)*N.dG4-N.t*N.dG := by
    dsimp [X4,Y4,NF29.dG,NF29.dG4]
    ring
  have hfour := fourthEdge_012_forward_of_0153 N hc hs
  have hback := Chamber29Remaining.fourthEdge_023_negative N h hs hfour
  have hsub : (N.h0-1)*Y4 < (N.h2-1)*X4 := by
    linarith only [h023',sub_pos.mpr hback]
  exact ⟨hY5,hY4,by linarith only [h012,sub_neg.mpr hc.2.1],
    by linarith only [h023,sub_neg.mpr hc.2.2],hsub⟩

/-- The determinant of the two edge directions bounds the slack above
the lower endpoint of the height interval. -/
theorem FourthFifthHeightBand.slack_lt (N : NF29 x) (h : FourthFifthHeightBand N) :
    let X5 := (1-N.t)*(-N.a0)-N.s*N.b0
    let Y5 := (1-N.t)*(-N.a2)-N.s*N.b2
    let Y4 := N.t*(-N.a2)-(1-N.s)*N.b2
    ((N.h0-1)*Y5-(N.h2-1)*X5)*Y4 <
      (N.s+N.t-1)*N.D02*(N.h2-1) := by
  let X5 := (1-N.t)*(-N.a0)-N.s*N.b0
  let Y5 := (1-N.t)*(-N.a2)-N.s*N.b2
  let X4 := N.t*(-N.a0)-(1-N.s)*N.b0
  let Y4 := N.t*(-N.a2)-(1-N.s)*N.b2
  obtain ⟨hY5,_,_,_,hsub⟩ := h
  change 0 < Y5 at hY5
  change (N.h0-1)*Y4 < (N.h2-1)*X4 at hsub
  have hdet : X4*Y5-X5*Y4 = (N.s+N.t-1)*N.D02 := by
    dsimp [X4,Y4,X5,Y5,NF29.D02]
    ring
  change ((N.h0-1)*Y5-(N.h2-1)*X5)*Y4 <
    (N.s+N.t-1)*N.D02*(N.h2-1)
  nlinarith only [mul_lt_mul_of_pos_right hsub hY5,
    congrArg (fun z : ℝ => z*(N.h2-1)) hdet]

/-- After fixing the second height above 1, the first-height interval
is feasible exactly when both upper bounds exceed the lower bound.
These two tests involve only the slopes of the two cap edge directions. -/
theorem firstHeight_exists_iff (r4 r5 h2 : ℝ) (hh : 1 < h2) :
    (∃ h0 : ℝ, 1+r5*(h2-1) < h0 ∧ h0 < r5*h2 ∧ h0 < 1+r4*(h2-1)) ↔
      1 < r5 ∧ r5 < r4 := by
  constructor
  · rintro ⟨h0, hl, hu5, hu4⟩
    refine ⟨by nlinarith only [hl.trans hu5], ?_⟩
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hh).le
    linarith only [hl.trans hu4]
  · rintro ⟨hr5, hr45⟩
    let L := 1+r5*(h2-1)
    let U := min (r5*h2) (1+r4*(h2-1))
    have hu5 : L < r5*h2 := by dsimp [L]; nlinarith only [hr5]
    have hu4 : L < 1+r4*(h2-1) := by
      dsimp [L]
      linarith only [mul_lt_mul_of_pos_right hr45 (sub_pos.mpr hh)]
    have hLU : L < U := lt_min hu5 hu4
    refine ⟨(L+U)/2, by change L < (L+U)/2; linarith only [hLU], ?_, ?_⟩
    · have hU : U ≤ r5*h2 := min_le_left _ _
      linarith only [hLU,hU]
    · have hU : U ≤ 1+r4*(h2-1) := min_le_right _ _
      linarith only [hLU,hU]

/-- The margin enforced by the low-P0 wall and fifth 012 facing. -/
def LowP0SecondHeightMargin (N : NF29 x) : Prop :=
  let X5 := (1-N.t)*(-N.a0)-N.s*N.b0
  let Y5 := (1-N.t)*(-N.a2)-N.s*N.b2
  let M := (1-N.t)*(N.a2+N.h2)+N.s*N.b2
  0 < M ∧ (N.s+N.t-1)*N.b0*Y5 < N.t*X5*M

/-- Below the low-P0 wall, the fifth 012 facing transports the cap
excess from the first height to a positive margin on the second. -/
theorem FourthFifthHeightBand.lowP0_secondHeight (N : NF29 x)
    (h : FourthFifthHeightBand N) (hb : 0 < N.b0) (ht : N.t < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) :
    LowP0SecondHeightMargin N := by
  let X5 := (1-N.t)*(-N.a0)-N.s*N.b0
  let Y5 := (1-N.t)*(-N.a2)-N.s*N.b2
  let M := (1-N.t)*(N.a2+N.h2)+N.s*N.b2
  obtain ⟨hY5,_,hf,_,_⟩ := h
  change 0 < Y5 at hY5
  change N.h0*Y5 < N.h2*X5 at hf
  have hX5 : 0 < X5 :=
    pos_of_mul_pos_right ((mul_pos N.hh0 hY5).trans hf) N.hh2.le
  have hp' := sub_pos.mpr hp
  dsimp only [NF29.P0_sp] at hp'
  have hcap : (N.s+N.t-1)*N.b0 < N.t*((1-N.t)*N.h0-X5) := by
    dsimp [X5]
    nlinarith only [mul_pos (sub_pos.mpr ht) hp']
  have htransport : ((1-N.t)*N.h0-X5)*Y5 < X5*M := by
    have hm : M = (1-N.t)*N.h2-Y5 := by dsimp [M,Y5]; ring
    nlinarith only [mul_lt_mul_of_pos_left hf (sub_pos.mpr ht),
      congrArg (fun z : ℝ => X5*z) hm]
  have hbound : (N.s+N.t-1)*N.b0*Y5 < N.t*X5*M := by
    nlinarith only [mul_lt_mul_of_pos_right hcap hY5,
      mul_lt_mul_of_pos_left htransport N.ht]
  have hS : 0 < N.s+N.t-1 := sub_pos.mpr N.hst
  exact ⟨pos_of_mul_pos_right ((mul_pos (mul_pos hS hb) hY5).trans hbound)
    (mul_pos N.ht hX5).le, hbound⟩

/-- In the low-P0 branch both height-plus-horizontal coordinates lie
above the fourth-edge slope. Their weighted sum compares D02 with P5. -/
theorem FourthFifthHeightBand.lowP0_cap_determinants (N : NF29 x)
    (h : FourthFifthHeightBand N) (hb : 0 < N.b0) (ht : N.t < 1)
    (hdG : N.dG < 0) (hh : 1 < N.h2)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) :
    N.DG5 < N.D02 ∧ N.D02 < N.P5 ∧ N.P5 < N.h2*N.P5 := by
  have hm := (lowP0_secondHeight N h hb ht hp).1
  have h0 : 0 < N.t*(N.a0+N.h0)+(1-N.s)*N.b0 := by
    dsimp only [NF29.P0_sp] at hp
    linarith only [hp]
  have h2 : 0 < N.t*(N.a2+N.h2)+(1-N.s)*N.b2 := by
    apply pos_of_mul_pos_right _ (sub_pos.mpr ht).le
    nlinarith only [mul_pos N.ht hm,
      mul_pos (sub_pos.mpr N.hst) (neg_pos.mpr N.hb2)]
  have hcomp : 0 < N.t*(N.P5-N.D02) := by
    dsimp only [NF29.P5,NF29.D02]
    nlinarith only [mul_pos hb h2, mul_pos (neg_pos.mpr N.hb2) h0]
  have hp5 : 0 < N.P5 := by simpa [NF29.P5,mul_comm] using N.hF4
  refine ⟨by simpa [NF29.DG5] using add_lt_add_left hdG N.D02,
    sub_pos.mp (pos_of_mul_pos_right hcomp N.ht.le), ?_⟩
  simpa only [one_mul] using mul_lt_mul_of_pos_right hh hp5

/-- The 023 facing gap is controlled by both the base determinant and
the 012 determinant. The two bounds share the negative fourth coefficient. -/
theorem Chamber29Remaining.below_walls_gap_bounds (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1) :
    let g := (1-N.s)*N.dG4-N.t*N.dG
    g < N.t*N.P4 ∧ g < N.t*N.D02 := by
  have hg4 := (h.double_negative_both_below N hc hs).2.1
  have hgap := (h.double_negative_shape_bounds N hc).2.1
  have hp : -N.dG < N.P4 := by
    dsimp only [NF29.dG,NF29.P4]
    linarith only [hgap,h.1.2.1,N.hb2]
  have hd : -N.dG < N.D02 := by
    have hp := N.hDG5
    dsimp only [NF29.dG,NF29.D02]
    linarith only [hp]
  constructor
  · nlinarith only [mul_lt_mul_of_pos_left hp N.ht,
      mul_neg_of_pos_of_neg (sub_pos.mpr hs) hg4]
  · nlinarith only [mul_lt_mul_of_pos_left hd N.ht,
      mul_neg_of_pos_of_neg (sub_pos.mpr hs) hg4]

/-- The low-P0 branch compares the cap determinants, the 023 facing
gap, and the normalized 234 determinant. -/
theorem Chamber29Remaining.lowP0_ranked_comparisons (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) :
    N.D02 < N.P4 ∧ N.D02 < N.h0*N.P5 ∧ N.DG5 < N.h0*N.P5 ∧
      (1-N.s)*N.dG4-N.t*N.dG < N.t*N.P5 ∧
      N.D234 < N.h2*N.t ∧ N.D234 < N.h0*N.t := by
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hh0 := hh2.trans hh20
  have hband := h.double_negative_height_band N hc hs
  obtain ⟨hg,hd,_⟩ := FourthFifthHeightBand.lowP0_cap_determinants N hband
    h.1.2.1 hc.1 (h.double_negative_both_below N hc hs).1 hh2 hp
  have hp5 : 0 < N.P5 := by simpa [NF29.P5,mul_comm] using N.hF4
  have hd0 : N.D02 < N.h0*N.P5 := hd.trans (by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hh0 hp5)
  have hm := (FourthFifthHeightBand.lowP0_secondHeight N hband h.1.2.1 hc.1 hp).1
  have hd234 := (secondHeight_margin_cap_cut N hc.1 hm).2
  exact ⟨hd.trans (h.double_negative_shape_bounds N hc).2.2.1, hd0, hg.trans hd0,
    (h.below_walls_gap_bounds N hc hs).2.trans (mul_lt_mul_of_pos_left hd N.ht),
    hd234.trans (by simpa only [one_mul] using mul_lt_mul_of_pos_right hh2 N.ht),
    hd234.trans (by simpa only [one_mul] using mul_lt_mul_of_pos_right hh0 N.ht)⟩

/-- On the upper axial ray, the 012 facing must have reversed from
its sign at the fourth edge. A nonnegative axial coefficient makes
this impossible at any positive slope. -/
theorem Chamber29Remaining.upper02143_cap_cut (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (r : ℝ) (hg : Chamber02143UpperRay N r) :
    N.t*N.P4+N.s*N.P5 < N.D02 ∧
      N.t ≤ NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t := by
  let F := s0x_fac29 N.facets
  let u := x 3-x 6
  let v := x 4-x 6
  have hfour := fourthEdge_012_forward_of_0153 N hc hs
  have hD := sq_pos_of_ne_zero N.hD
  obtain ⟨_,_,h0v,_⟩ := fourthEdge_reverse_facing_values N
  change ⟪F.N 0,x 6-x 4⟫ =
    ((1-N.s)*N.P5-N.t*N.P4)*N.D^2 at h0v
  have hv : 0 < ⟪F.N 0,v⟫ := by
    rw [show v = -(x 6-x 4) by dsimp [v]; abel,inner_neg_right,h0v,neg_pos]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hfour) hD
  have hu : ⟪F.N 0,u⟫ = (-N.D02+N.t*N.P4+N.s*N.P5)*N.D^2 :=
    fourth0143_012_axial_facing N
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hk : 0 < N.t*(N.h0-1) := mul_pos N.ht (sub_pos.mpr (hh2.trans hh20))
  obtain ⟨hr,_,_,_⟩ := h.chamber02143_axial_comparisons N r hg hk
  have hcut : N.t*N.P4+N.s*N.P5 < N.D02 := by
    by_contra! hn
    have hupos : 0 ≤ ⟪F.N 0,u⟫ := by
      rw [hu]
      exact mul_nonneg (by linarith only [hn]) hD.le
    have hz := hg.2.2.2.1
    change 0 < ⟪F.N 0,-r • u-v⟫ at hz
    rw [inner_sub_right,real_inner_smul_right] at hz
    linarith only [hz,hv,mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hupos]
  refine ⟨hcut,?_⟩
  by_contra! hp
  have hband := h.double_negative_height_band N hc hs
  have hd := (FourthFifthHeightBand.lowP0_cap_determinants N hband h.1.2.1 hc.1
    (h.double_negative_both_below N hc hs).1 hh2 hp).2.1
  linarith only [hcut,hfour,hd]

/-- The two cap determinants have opposite lateral contributions.
Below the P0 wall this bounds the 035 axial coefficient by s. -/
theorem lowP0_D035_bounds (N : NF29 x) (hb : 0 < N.b0) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) :
    NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t < N.s ∧
      NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t < 1 := by
  have hd : N.del0 < 1 := by
    apply lt_of_mul_lt_mul_left _ N.ht.le
    dsimp only [NF29.P0_sp] at hp
    dsimp only [NF29.del0]
    nlinarith only [hp,mul_pos hb (sub_pos.mpr N.hst)]
  have hD : NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t < N.s := by
    have hmul := mul_lt_mul_of_pos_left hd N.hs
    dsimp only [NF29.del0] at hmul
    dsimp only [NF29.D035_sp]
    nlinarith only [hmul,mul_neg_of_neg_of_pos N.ha0 (sub_pos.mpr N.hst)]
  exact ⟨hD,hD.trans hs⟩

/-- Up to the slope of the 124 coordinate wall, only the 015 facing
can obstruct the low-P0 critical view. -/
theorem Chamber29Remaining.lowP0_thirdCritical_facing_cut (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) :
    let r := fourth0143LowerSlope N*(1+N.b0/(N.t*(N.h0-1)))
    N.t < r*(1-N.t) ∨ (r*(1-N.t) ≤ N.t ∧ (1-N.s)*N.h0 ≤ r*(N.a0+N.s*N.h0)) := by
  let F := s0x_fac29 N.facets
  let r := fourth0143LowerSlope N*(1+N.b0/(N.t*(N.h0-1)))
  have hfour := fourthEdge_012_forward_of_0153 N hc hs
  have hback := h.fourthEdge_023_negative N hs hfour
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hk := mul_pos N.ht (sub_pos.mpr (hh2.trans hh20))
  have hD := sq_pos_of_ne_zero N.hD
  have hb := h.1.2.1
  obtain ⟨hv1,hv3,hv0,hv2⟩ := fourthEdge_reverse_facing_values N
  have hu2 : 0 < ⟪F.N 2,x 3-x 6⟫ := by
    rw [← F.hN,F.zero 2 3 (by decide),zero_sub,neg_pos]
    exact F.neg 2 6 (by decide)
  have hl : 0 < fourth0143LowerSlope N := by
    apply div_pos _ hu2
    rw [hv2]
    exact mul_pos (sub_pos.mpr hback) hD
  have hr : 0 < r := mul_pos hl (add_pos zero_lt_one (div_pos hb hk))
  change N.t < r*(1-N.t) ∨ (r*(1-N.t) ≤ N.t ∧ (1-N.s)*N.h0 ≤ r*(N.a0+N.s*N.h0))
  by_cases hlong : N.t < r*(1-N.t)
  · exact Or.inl hlong
  have hrt := le_of_not_gt hlong
  refine Or.inr ⟨hrt,?_⟩
  by_contra! hr1
  have hband := h.double_negative_height_band N hc hs
  have hd := (FourthFifthHeightBand.lowP0_cap_determinants N hband hb hc.1
    (h.double_negative_both_below N hc hs).1 hh2 hp).2.1
  have hm := (FourthFifthHeightBand.lowP0_secondHeight N hband hb hc.1 hp).1
  have hb2 : 0 < N.b2+N.h2 := by
    apply pos_of_mul_pos_right _ (sub_pos.mpr hc.1).le
    nlinarith only [hm, mul_neg_of_pos_of_neg (sub_pos.mpr hc.1) h.1.1,
      mul_neg_of_neg_of_pos N.hb2 (sub_pos.mpr N.hst)]
  have hp0 : 0 < -N.D02+N.t*N.P4+N.s*N.P5 := by linarith only [hd,hfour]
  have hp1 := sub_pos.mpr hr1
  have h035 : 0 < NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t := N.d035
  have hp3 : 0 < (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0-
      r*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t := by
    apply pos_of_mul_pos_left _ (sub_pos.mpr hc.1).le
    have hcoef := mul_le_mul_of_nonneg_right hrt h035.le
    dsimp only [NF29.D035_sp] at hcoef ⊢
    nlinarith only [hcoef, mul_pos (sub_pos.mpr N.hst)
      (by linarith only [hh2.trans hh20,hb] : 0 < N.b0+N.h0-1)]
  have hp4 : 0 < N.t*N.h2+r*(N.b2+N.t*N.h2) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hrt) N.hh2.le, mul_pos hr hb2]
  have hfacing (i : Fin 9) : ⟪F.N i,fourth0143Slope x r⟫ =
      ⟪F.N i,x 6-x 4⟫-r*⟪F.N i,x 3-x 6⟫ := by
    rw [fourth0143Slope,inner_sub_right,real_inner_smul_right,
      show x 6-x 4 = -(x 4-x 6) by abel,inner_neg_right]
    ring
  apply h.not_chamber0143ThirdCriticalFacings N hc hs
  change ⟪F.N 0,fourth0143Slope x r⟫ < 0 ∧
    0 < ⟪F.N 1,fourth0143Slope x r⟫ ∧
    0 < ⟪F.N 3,fourth0143Slope x r⟫ ∧ ⟪F.N 4,fourth0143Slope x r⟫ < 0
  refine ⟨?_,?_,?_,?_⟩
  · rw [hfacing,hv0,fourth0143_012_axial_facing N]
    exact sub_neg.mpr ((mul_neg_of_neg_of_pos (sub_neg.mpr hfour) hD).trans
      (mul_pos hr (mul_pos hp0 hD)))
  · rw [hfacing,hv1,fourth0143_015_axial_facing N,← mul_assoc,← sub_mul]
    exact mul_pos hp1 hD
  · rw [hfacing,hv3,fourth0143_035_axial_facing N,← mul_assoc,← sub_mul]
    exact mul_pos hp3 hD
  · have hv4 : ⟪F.N 4,x 6-x 4⟫ = -(N.t*N.h2*N.D^2) := by
      rw [show x 6-x 4 = -(x 4-x 6) by abel,inner_neg_right,
        fourth0143_124_edge_facing N]
    rw [hfacing,hv4,fourth0143_124_axial_facing N]
    calc
      _ = -((N.t*N.h2+r*(N.b2+N.t*N.h2))*N.D^2) := by ring
      _ < 0 := neg_neg_of_pos (mul_pos hp4 hD)

/-- A shorter scalar consequence of the critical-facing cut. -/
theorem Chamber29Remaining.lowP0_thirdCritical_slope_cut (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) :
    let r := fourth0143LowerSlope N*(1+N.b0/(N.t*(N.h0-1)))
    1-N.s < N.s*r := by
  let r := fourth0143LowerSlope N*(1+N.b0/(N.t*(N.h0-1)))
  have hr0 : 0 < N.s+N.t-1 := sub_pos.mpr N.hst
  change 1-N.s < N.s*r
  by_contra! hsr
  rcases h.lowP0_thirdCritical_facing_cut N hc hs hp with hrt | ⟨_,hf⟩
  · change N.t < r*(1-N.t) at hrt
    have hr : 0 < r := pos_of_mul_pos_left (N.ht.trans hrt) (sub_pos.mpr hc.1).le
    nlinarith only [mul_pos hr hr0,hsr,hrt,N.hst]
  · change (1-N.s)*N.h0 ≤ r*(N.a0+N.s*N.h0) at hf
    have hr : 0 < r := by
      -- A nonpositive slope is excluded directly by the positive 023 gap.
      have he := (fourthEdge_reverse_facing_values N).2.2.2
      have hgap := h.fourthEdge_023_negative N hs (fourthEdge_012_forward_of_0153 N hc hs)
      have hu : 0 < ⟪(s0x_fac29 N.facets).N 2,x 3-x 6⟫ := by
        rw [← (s0x_fac29 N.facets).hN,(s0x_fac29 N.facets).zero 2 3 (by decide),zero_sub,neg_pos]
        exact (s0x_fac29 N.facets).neg 2 6 (by decide)
      have hl : 0 < fourth0143LowerSlope N := by
        apply div_pos _ hu
        rw [he]
        exact mul_pos (sub_pos.mpr hgap) (sq_pos_of_ne_zero N.hD)
      have hh := h.double_negative_unit_height_cut N hc hs
      exact mul_pos hl (add_pos zero_lt_one (div_pos h.1.2.1
        (mul_pos N.ht (sub_pos.mpr (hh.1.trans hh.2)))))
    nlinarith only [hf,mul_nonneg (sub_nonneg.mpr hsr) N.hh0.le,
      mul_neg_of_pos_of_neg hr N.ha0]

/-- A failed 015 facing in the short-slope window forces the first
cap coordinate below its unit cut. The stronger weighted bound comes
from combining failure at the endpoint with the strict 035 determinant. -/
theorem shortSlope_015_failure_bounds (N : NF29 x) (r : ℝ)
    (hr : 0 < r) (hs : N.s < 1) (ht : N.t < 1)
    (hrw : r*(1-N.t) ≤ N.t)
    (hf : (1-N.s)*N.h0 ≤ r*(N.a0+N.s*N.h0)) :
    N.t*(-N.a0) ≤ (N.s+N.t-1)*N.h0 ∧
      N.s*N.t*(N.b0+N.h0-1) < (1-N.t)*(N.s+N.t-1)*N.h0 ∧
      N.b0+N.t*N.h0 < 1 := by
  have hplus : 0 < N.a0+N.s*N.h0 := pos_of_mul_pos_right
    ((mul_pos (sub_pos.mpr hs) N.hh0).trans_le hf) hr.le
  have hc : N.t*(-N.a0) ≤ (N.s+N.t-1)*N.h0 := by
    nlinarith only [mul_le_mul_of_nonneg_left hf (sub_pos.mpr ht).le,
      mul_le_mul_of_nonneg_right hrw hplus.le]
  have hcap : N.s*N.t*(N.b0+N.h0-1) < (1-N.t)*(N.s+N.t-1)*N.h0 := by
    have hd : 0 < NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t := N.d035
    dsimp only [NF29.D035_sp] at hd
    nlinarith only [mul_pos N.ht hd, mul_le_mul_of_nonneg_left hc (sub_pos.mpr ht).le]
  have hprod : N.s+N.t-1 < N.s*N.t := by
    nlinarith only [mul_pos (sub_pos.mpr hs) (sub_pos.mpr ht)]
  have hscaled : N.s*N.t*(N.b0+N.t*N.h0-1) < 0 := by
    nlinarith only [hcap, mul_lt_mul_of_pos_left hprod (mul_pos (sub_pos.mpr ht) N.hh0)]
  have hneg := neg_of_mul_neg_right hscaled (mul_pos N.hs N.ht).le
  exact ⟨hc,hcap,by linarith only [hneg]⟩

/-- The short-slope branch now needs both 015 failure and the cap cut. -/
theorem Chamber29Remaining.lowP0_thirdCritical_cap_partition (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) :
    let r := fourth0143LowerSlope N*(1+N.b0/(N.t*(N.h0-1)))
    N.t < r*(1-N.t) ∨
      (r*(1-N.t) ≤ N.t ∧ (1-N.s)*N.h0 ≤ r*(N.a0+N.s*N.h0) ∧
        N.b0+N.t*N.h0 < 1) := by
  let r := fourth0143LowerSlope N*(1+N.b0/(N.t*(N.h0-1)))
  have hrs : 1-N.s < N.s*r := h.lowP0_thirdCritical_slope_cut N hc hs hp
  have hr := pos_of_mul_pos_right ((sub_pos.mpr hs).trans hrs) N.hs.le
  rcases h.lowP0_thirdCritical_facing_cut N hc hs hp with hlong | ⟨hw,hfail⟩
  · exact Or.inl hlong
  · exact Or.inr ⟨hw,hfail,(shortSlope_015_failure_bounds N r hr hs hc.1 hw hfail).2.2⟩

/-- In low P0, 012 cannot block the axial cover. Any failure of 124
also forces the cap parameter below the explicit threshold. -/
theorem Chamber29Remaining.lowP0_thirdCritical_obstructions (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) :
    let r := fourth0143LowerSlope N*(1+N.b0/(N.t*(N.h0-1)))
    (1-N.s)*N.h0 ≤ r*(N.a0+N.s*N.h0) ∨
      (N.s+N.t-1)*(N.b0+N.h0-1) ≤
        (r*(1-N.t)-N.t)*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t ∨
      (N.t*(1+N.s) < 1 ∧ N.t*N.h2 ≤ -r*(N.b2+N.t*N.h2)) := by
  let F := s0x_fac29 N.facets
  let r := fourth0143LowerSlope N*(1+N.b0/(N.t*(N.h0-1)))
  have hrs : 1-N.s < N.s*r := h.lowP0_thirdCritical_slope_cut N hc hs hp
  have hr := pos_of_mul_pos_right ((sub_pos.mpr hs).trans hrs) N.hs.le
  have hd := sq_pos_of_ne_zero N.hD
  have hband := h.double_negative_height_band N hc hs
  have hcap := (FourthFifthHeightBand.lowP0_cap_determinants N hband h.1.2.1 hc.1
    (h.double_negative_both_below N hc hs).1
    (h.double_negative_unit_height_cut N hc hs).1 hp).2.1
  have hfour := fourthEdge_012_forward_of_0153 N hc hs
  have h0 : 0 < -N.D02+N.t*N.P4+N.s*N.P5 := by linarith only [hcap,hfour]
  change (1-N.s)*N.h0 ≤ r*(N.a0+N.s*N.h0) ∨
    (N.s+N.t-1)*(N.b0+N.h0-1) ≤
      (r*(1-N.t)-N.t)*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t ∨ _
  by_cases h1 : (1-N.s)*N.h0 ≤ r*(N.a0+N.s*N.h0)
  · exact Or.inl h1
  right
  by_cases h3 : (N.s+N.t-1)*(N.b0+N.h0-1) ≤
      (r*(1-N.t)-N.t)*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  · exact Or.inl h3
  right
  have hp3 : 0 < (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0-
      r*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t := by
    apply pos_of_mul_pos_left _ (sub_pos.mpr hc.1).le
    have hp3 := lt_of_not_ge h3
    dsimp only [NF29.D035_sp] at hp3 ⊢
    nlinarith only [hp3]
  have hp4 : N.t*N.h2 ≤ -r*(N.b2+N.t*N.h2) := by
    by_contra! hn
    have hp4 : 0 < N.t*N.h2+r*(N.b2+N.t*N.h2) := by linarith only [hn]
    obtain ⟨hv1,hv3,hv0,_⟩ := fourthEdge_reverse_facing_values N
    have hfacing (i : Fin 9) : ⟪F.N i,fourth0143Slope x r⟫ =
        ⟪F.N i,x 6-x 4⟫-r*⟪F.N i,x 3-x 6⟫ := by
      rw [fourth0143Slope,inner_sub_right,real_inner_smul_right,
        show x 6-x 4 = -(x 4-x 6) by abel,inner_neg_right]
      ring
    apply h.not_chamber0143ThirdCriticalFacings N hc hs
    change ⟪F.N 0,fourth0143Slope x r⟫ < 0 ∧
      0 < ⟪F.N 1,fourth0143Slope x r⟫ ∧
      0 < ⟪F.N 3,fourth0143Slope x r⟫ ∧ ⟪F.N 4,fourth0143Slope x r⟫ < 0
    refine ⟨?_,?_,?_,?_⟩
    · rw [hfacing,hv0,fourth0143_012_axial_facing N]
      exact sub_neg.mpr ((mul_neg_of_neg_of_pos (sub_neg.mpr hfour) hd).trans
        (mul_pos hr (mul_pos h0 hd)))
    · rw [hfacing,hv1,fourth0143_015_axial_facing N,← mul_assoc,← sub_mul]
      exact mul_pos (sub_pos.mpr (lt_of_not_ge h1)) hd
    · rw [hfacing,hv3,fourth0143_035_axial_facing N,← mul_assoc,← sub_mul]
      exact mul_pos hp3 hd
    · rw [hfacing,show ⟪F.N 4,x 6-x 4⟫ = -(N.t*N.h2*N.D^2) by
          rw [show x 6-x 4 = -(x 4-x 6) by abel,inner_neg_right,fourth0143_124_edge_facing N],
        fourth0143_124_axial_facing N]
      calc
        _ = -((N.t*N.h2+r*(N.b2+N.t*N.h2))*N.D^2) := by ring
        _ < 0 := neg_neg_of_pos (mul_pos hp4 hd)
  have hk4 : N.b2+N.t*N.h2 < 0 := by
    apply neg_of_mul_neg_right _ hr.le
    nlinarith only [hp4,mul_pos N.ht N.hh2]
  have hm := (FourthFifthHeightBand.lowP0_secondHeight N hband h.1.2.1 hc.1 hp).1
  have ht4 : N.t*(1+N.s) < 1 := by
    apply lt_of_mul_lt_mul_right _ N.hh2.le
    nlinarith only [hm,mul_neg_of_pos_of_neg (sub_pos.mpr hc.1) h.1.1,
      mul_neg_of_pos_of_neg N.hs hk4]
  exact ⟨ht4,hp4⟩

private theorem Chamber29Remaining.lowP0_axialSlope_view (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t)
    (r : ℝ) (hlr : fourth0143LowerSlope N ≤ r)
    (h1 : r*(N.a0+N.s*N.h0) < (1-N.s)*N.h0)
    (h3 : r*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t < (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (h4 : r*(-(N.b2+N.t*N.h2)) < N.t*N.h2) :
    0 < r ∧ fourth0143Slope x r ∈ closure (fifthBackupViews N .rim0143) := by
  let F := s0x_fac29 N.facets
  let l := fourth0143LowerSlope N
  have hfour := fourthEdge_012_forward_of_0153 N hc hs
  have hback := h.fourthEdge_023_negative N hs hfour
  have hd := sq_pos_of_ne_zero N.hD
  obtain ⟨hv1,hv3,hv0,hv2⟩ := fourthEdge_reverse_facing_values N
  have hu2 : 0 < ⟪F.N 2,x 3-x 6⟫ := by
    rw [← F.hN,F.zero 2 3 (by decide),zero_sub,neg_pos]
    exact F.neg 2 6 (by decide)
  have hl : 0 < l := by
    apply div_pos _ hu2
    rw [hv2]
    exact mul_pos (sub_pos.mpr hback) hd
  have hr := hl.trans_le hlr
  have hb := h.1.2.1
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hband := h.double_negative_height_band N hc hs
  have hcap := (FourthFifthHeightBand.lowP0_cap_determinants N hband hb hc.1
    (h.double_negative_both_below N hc hs).1 hh2 hp).2.1
  have h0 : 0 < -N.D02+N.t*N.P4+N.s*N.P5 := by linarith only [hcap,hfour]
  have hp3 := sub_pos.mpr h3
  have hp4 : 0 < N.t*N.h2+r*(N.b2+N.t*N.h2) := by nlinarith only [h4]
  have hfacing (i : Fin 9) : ⟪F.N i,fourth0143Slope x r⟫ =
      ⟪F.N i,x 6-x 4⟫-r*⟪F.N i,x 3-x 6⟫ := by
    rw [fourth0143Slope,inner_sub_right,real_inner_smul_right,
      show x 6-x 4 = -(x 4-x 6) by abel,inner_neg_right]
    ring
  have hp0 := fourth0143_P0_pos N hb
  refine ⟨hr,?_⟩
  apply fourth0143Slope_mem_closure_of_front_conditions N r hr hb hp0
    (add_pos hp0 (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20))))
  · rw [hfacing,hv1,fourth0143_015_axial_facing N,← mul_assoc,← sub_mul]
    exact mul_pos (sub_pos.mpr h1) hd
  · rw [hfacing,hv0,fourth0143_012_axial_facing N]
    exact sub_neg.mpr ((mul_neg_of_neg_of_pos (sub_neg.mpr hfour) hd).trans
      (mul_pos hr (mul_pos h0 hd)))
  · rw [hfacing]
    apply sub_nonpos.mpr
    have hb := mul_le_mul_of_nonneg_right hlr hu2.le
    change (⟪F.N 2,x 6-x 4⟫/⟪F.N 2,x 3-x 6⟫)*⟪F.N 2,x 3-x 6⟫ ≤ _ at hb
    rwa [div_mul_cancel₀ _ hu2.ne'] at hb
  · rw [hfacing,hv3,fourth0143_035_axial_facing N,← mul_assoc,← sub_mul]
    exact mul_pos hp3 hd
  · rw [hfacing,show ⟪F.N 4,x 6-x 4⟫ = -(N.t*N.h2*N.D^2) by
        rw [show x 6-x 4 = -(x 4-x 6) by abel,inner_neg_right,
          fourth0143_124_edge_facing N], fourth0143_124_axial_facing N]
    calc
      _ = -((N.t*N.h2+r*(N.b2+N.t*N.h2))*N.D^2) := by ring
      _ < 0 := neg_neg_of_pos (mul_pos hp4 hd)

/-- The three strict facing tests at the start of the low-P0 axial interval. -/
def Fourth0143LowerFacings (N : NF29 x) : Prop :=
  let l := fourth0143LowerSlope N
  l*(N.a0+N.s*N.h0) < (1-N.s)*N.h0 ∧
    l*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t < (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0 ∧
    l*(-(N.b2+N.t*N.h2)) < N.t*N.h2

/-- A facing that is strict at the lower slope can bound the upper
endpoint only when its slope coefficient is positive. -/
noncomputable def fourth0143FacingCap (r a b : ℝ) : ℝ :=
  if 0 < a then min r (b/a) else r

private theorem le_fourth0143FacingCap_iff {l r a b y : ℝ}
    (hl : l*a < b) (hy : l ≤ y) :
    y ≤ fourth0143FacingCap r a b ↔ y ≤ r ∧ y*a ≤ b := by
  by_cases ha : 0 < a
  · simp [fourth0143FacingCap,ha,le_min_iff,le_div_iff₀ ha]
  · simp only [fourth0143FacingCap,ha,ite_false]
    exact ⟨fun h => ⟨h,((mul_le_mul_of_nonpos_right hy (le_of_not_gt ha))).trans hl.le⟩,
      fun h => h.1⟩

/-- The upper endpoint of the closed low-P0 0143 facing interval.
The 035 facing gives a finite bound in every normal form. -/
noncomputable def fourth0143UpperSlope (N : NF29 x) : ℝ :=
  let r035 := ((1-N.s)*(1-N.b0-N.h0)-N.t*N.a0) /
    NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  fourth0143FacingCap (fourth0143FacingCap r035 (N.a0+N.s*N.h0) ((1-N.s)*N.h0))
    (-(N.b2+N.t*N.h2)) (N.t*N.h2)

theorem fourth0143_le_upperSlope_iff (N : NF29 x) (hf : Fourth0143LowerFacings N)
    (r : ℝ) (hl : fourth0143LowerSlope N ≤ r) :
    r ≤ fourth0143UpperSlope N ↔
      r*(N.a0+N.s*N.h0) ≤ (1-N.s)*N.h0 ∧
      r*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t ≤ (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0 ∧
      r*(-(N.b2+N.t*N.h2)) ≤ N.t*N.h2 := by
  unfold fourth0143UpperSlope
  rw [le_fourth0143FacingCap_iff hf.2.2 hl,le_fourth0143FacingCap_iff hf.1 hl,
    le_div_iff₀ (show 0 < NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t from N.d035)]
  exact ⟨fun h => ⟨h.1.2,h.1.1,h.2⟩,fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩⟩

theorem fourth0143_lowerSlope_lt_upperSlope (N : NF29 x)
    (hf : Fourth0143LowerFacings N) :
    fourth0143LowerSlope N < fourth0143UpperSlope N := by
  have aux {l r a b : ℝ} (hr : l < r) (hab : l*a < b) :
      l < fourth0143FacingCap r a b := by
    by_cases ha : 0 < a
    · simpa [fourth0143FacingCap,ha,lt_min_iff,lt_div_iff₀ ha] using And.intro hr hab
    · simpa [fourth0143FacingCap,ha] using hr
  exact aux (aux ((lt_div_iff₀ N.d035).mpr hf.2.1) hf.1) hf.2.2

/-- Any facing equality within the interval occurs at its upper
endpoint. This also covers intersections of the facing walls. -/
theorem fourth0143_eq_upperSlope_of_wall (N : NF29 x) (hf : Fourth0143LowerFacings N)
    (r : ℝ) (hr : r ∈ Set.Icc (fourth0143LowerSlope N) (fourth0143UpperSlope N))
    (hw : r*(N.a0+N.s*N.h0) = (1-N.s)*N.h0 ∨
      r*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t = (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0 ∨
      r*(-(N.b2+N.t*N.h2)) = N.t*N.h2) :
    r = fourth0143UpperSlope N := by
  have hU := (fourth0143_le_upperSlope_iff N hf _ (hr.1.trans hr.2)).mp le_rfl
  have aux {a b : ℝ} (hlo : fourth0143LowerSlope N*a < b)
      (he : r*a = b) (hhi : fourth0143UpperSlope N*a ≤ b) :
      fourth0143UpperSlope N ≤ r := by
    have ha : 0 < a := by
      by_contra! h
      apply (not_le_of_gt hlo)
      rw [← he]
      exact mul_le_mul_of_nonpos_right hr.1 h
    exact le_of_mul_le_mul_right (hhi.trans_eq he.symm) ha
  apply le_antisymm hr.2
  rcases hw with hw | hw | hw
  · exact aux hf.1 hw hU.1
  · exact aux hf.2.1 hw hU.2.1
  · exact aux hf.2.2 hw hU.2.2

private theorem Chamber29Remaining.lowP0_lowerSlope_view (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N) :
    0 < fourth0143LowerSlope N ∧
      fourth0143Slope x (fourth0143LowerSlope N) ∈ closure (fifthBackupViews N .rim0143) :=
  h.lowP0_axialSlope_view N hc hs hp _ le_rfl hf.1 hf.2.1 hf.2.2

/-- The three strict lower-ray facings give the fourth-edge depth cut in low P0. -/
theorem Chamber29Remaining.lowP0_lowerSlope_depth (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t)
    (hf : Fourth0143LowerFacings N) :
    let z := fun i => ⟪x i,x 4-x 6⟫;
    -fourth0143LowerSlope N*⟪x 3-x 6,x 1-x 4⟫ ≤ z 1-z 4 ∧
      z 4 ≤ z 1 ∧ (z 1 = z 4 → ⟪x 3-x 6,x 4-x 6⟫ = 0 ∧ ⟪x 3-x 6,x 5-x 6⟫ = 0) := by
  obtain ⟨hl,hv⟩ := h.lowP0_lowerSlope_view N hc hs hp hf
  have hview : -fourth0143LowerSlope N • (x 3-x 6)- (1 : ℝ) • (x 4-x 6) ∈
      closure (fifthBackupViews N .rim0143) := by
    simpa only [fourth0143Slope,one_smul] using hv
  simpa only [one_mul] using fourth0143_axial_depth N h hc _ 1 hl zero_lt_one hview

/-- The metric bound obtained by eliminating the fourth-edge depth difference. -/
def Fourth0143CouplingBound (N : NF29 x) : Prop :=
  let l := fourth0143LowerSlope N
  let S := N.s+N.t-1
  let K := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t-N.D234
  let u := x 3-x 6
  let v := x 4-x 6
  let w := x 5-x 6
  K*l*N.t*(-⟪u,w⟫) ≤ S*(N.b0-N.b2+N.t*(N.h0-N.h2))*⟪v,v⟫ +
    (S*N.t*(N.h0-N.h2)-K*l*(1-N.t))*(-⟪u,v⟫)

/-- Eliminate the fourth-edge depth difference between the lower 0143
ray and the 01432 metric strip. The result bounds the third/fifth
coupling relative to the squared fourth edge. -/
theorem Chamber29Remaining.lowP0_lowerSlope_metric_bound (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hstrip : Fourth01432MetricStrip N)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t)
    (hf : Fourth0143LowerFacings N) :
    Fourth0143CouplingBound N := by
  let l := fourth0143LowerSlope N
  let S := N.s+N.t-1
  let K := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t-N.D234
  let u := x 3-x 6
  let v := x 4-x 6
  let w := x 5-x 6
  have hK : 0 < K := sub_pos.mpr (h.double_negative_shape_bounds N hc).2.2.2.2.1
  have hS : 0 < S := sub_pos.mpr N.hst
  have hlo := (h.lowP0_lowerSlope_depth N hc hs hp hf).1
  have hhi := hstrip.2.2.1
  change -l*⟪u,x 1-x 4⟫ ≤ ⟪x 1,v⟫-⟪x 4,v⟫ at hlo
  change K*(⟪x 1,v⟫-⟪x 4,v⟫) ≤
    (N.b0-N.b2+N.t*(N.h0-N.h2))*⟪v,v⟫+N.t*(N.h2-N.h0)*⟪u,v⟫ at hhi
  have hcouple := (mul_le_mul_of_nonneg_left hlo hK.le).trans hhi
  have hvec : S • (x 1-x 4) = (1-N.t) • v+N.t • w := by
    dsimp [S,v,w]
    nf29_vec N
  have he := congrArg (fun y : ℝ³ => ⟪u,y⟫) hvec
  simp only [inner_add_right,real_inner_smul_right] at he
  change K*l*N.t*(-⟪u,w⟫) ≤ S*(N.b0-N.b2+N.t*(N.h0-N.h2))*⟪v,v⟫ +
    (S*N.t*(N.h0-N.h2)-K*l*(1-N.t))*(-⟪u,v⟫)
  nlinarith only [mul_le_mul_of_nonneg_left hcouple hS.le,
    congrArg (fun y : ℝ => K*l*y) he]

/-- An axial 0143 ray confines the third-edge Gram entry to a band.
The lower bound uses 43. Combining 03 and 01 gives the upper bound. -/
def Fourth0143AxialGramBand (N : NF29 x) (r : ℝ) : Prop :=
  let u := x 3-x 6
  let v := x 4-x 6
  let A := ⟪u,v⟫
  let B := ⟪v,v⟫
  let U := ⟪u,u⟫
  B-A ≤ r*(U-A) ∧
    (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*(r*(U-A)-(B-A)) ≤ N.b0*(B+r*A) ∧
    0 < B+r*A

/-- The separate 01 and 03 rows bound the axial 14 depth on both sides. -/
def Fourth0143AxialDepthBand (N : NF29 x) (r : ℝ) : Prop :=
  let u := x 3-x 6
  let v := x 4-x 6
  let w := x 1-x 4
  let A := ⟪u,v⟫
  let B := ⟪v,v⟫
  let H := r*(⟪u,u⟫-A)-(B-A)
  let D := ⟪w,v⟫+r*⟪u,w⟫
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let k := N.t*(N.h0-1)
  (k+N.t)*H-N.b0*(B+r*A) ≤ (N.t-p)*D ∧
    p*D ≤ N.b0*(B+r*A)-k*H

private theorem Chamber29Remaining.fourth0143_gram_band_of_view (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (r : ℝ) (hr : 0 < r)
    (hq : fourth0143Slope x r ∈ closure (fifthBackupViews N .rim0143)) :
    Fourth0143AxialGramBand N r ∧ Fourth0143AxialDepthBand N r := by
  let F := s0x_fac29 N.facets
  let u := x 3-x 6
  let v := x 4-x 6
  let q := fourth0143Slope x r
  let k := N.t*(N.h0-1)
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let A := ⟪u,v⟫
  let B := ⟪v,v⟫
  let U := ⟪u,u⟫
  have h23 : Hole29R23 x N := h.2.1.1.1.1.1.1
  have hn := notLex_of_holeR23 N h23
  have h43 := fifthBackupRows_of_not_lexAny N .rim0143 hn hq (3 : Fin 4)
  have h03 := fifthBackupRows_of_not_lexAny N .rim0143 hn hq (1 : Fin 4)
  have h01 := fifthBackupRows_of_not_lexAny N .rim0143 hn hq (0 : Fin 4)
  change 0 ≤ ⟪x 4-x 3,q⟫ at h43
  change 0 ≤ ⟪x 0-x 3,q⟫ at h03
  change 0 ≤ ⟪x 0-x 1,q⟫ at h01
  have hq1 : ⟪u-v,q⟫ = B-A-r*(U-A) := by
    dsimp only [q,fourth0143Slope,A,B,U]
    rw [inner_sub_right,real_inner_smul_right,inner_sub_left u v u,inner_sub_left u v v,
      real_inner_comm v u]
    ring
  have hq2 : ⟪v,q⟫ = -(B+r*A) := by
    dsimp only [q,fourth0143Slope,A,B]
    rw [inner_sub_right,real_inner_smul_right,real_inner_comm v u]
    ring
  have hlo : B-A ≤ r*(U-A) := by
    rw [show x 4-x 3 = -(u-v) by dsimp [u,v]; abel,inner_neg_left,hq1] at h43
    linarith only [h43]
  have hvec : (N.t-p) • (x 0-x 3)+p • (x 0-x 1) =
      (k+p) • (u-v)-N.b0 • v := by
    dsimp [k,p,u,v,NF29.P0_sp]
    nf29_vec N
  have he := congrArg (fun y : ℝ³ => ⟪y,q⟫) hvec
  simp only [inner_add_left,inner_sub_left ((k+p) • (u-v)),real_inner_smul_left,hq1,hq2] at he
  have hp0 := fourth0143_P0_pos N h.1.2.1
  have hhi : (k+p)*(r*(U-A)-(B-A)) ≤ N.b0*(B+r*A) := by
    nlinarith only [he,mul_nonneg (sub_nonneg.mpr hp.le) h03,mul_nonneg hp0.le h01]
  have hdepth : Fourth0143AxialDepthBand N r := by
    let w := x 1-x 4
    let D := ⟪w,v⟫+r*⟪u,w⟫
    have hwq : ⟪w,q⟫ = -D := by
      dsimp only [q,fourth0143Slope,D]
      rw [inner_sub_right,real_inner_smul_right,real_inner_comm w u]
      ring
    have hv03 : N.t • (x 0-x 3) = k • (u-v)-N.b0 • v+p • w := by
      dsimp [k,p,u,v,w,NF29.P0_sp]
      nf29_vec N
    have hv01 : N.t • (x 0-x 1) = (k+N.t) • (u-v)-N.b0 • v+(p-N.t) • w := by
      dsimp [k,p,u,v,w,NF29.P0_sp]
      nf29_vec N
    have he03 := congrArg (fun y : ℝ³ => ⟪y,q⟫) hv03
    have he01 := congrArg (fun y : ℝ³ => ⟪y,q⟫) hv01
    simp only [inner_add_left,inner_sub_left (k • (u-v)),
      real_inner_smul_left,hq1,hq2,hwq] at he03
    simp only [inner_add_left,inner_sub_left ((k+N.t) • (u-v)),
      real_inner_smul_left,hq1,hq2,hwq] at he01
    change (k+N.t)*(r*(U-A)-(B-A))-N.b0*(B+r*A) ≤ (N.t-p)*D ∧
      p*D ≤ N.b0*(B+r*A)-k*(r*(U-A)-(B-A))
    exact ⟨by nlinarith only [he01,mul_nonneg N.ht.le h01],
      by nlinarith only [he03,mul_nonneg N.ht.le h03]⟩
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hk : 0 < k+p := add_pos (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20))) hp0
  refine ⟨⟨hlo,hhi,?_⟩,hdepth⟩
  by_contra! hbad
  have hnon : 0 ≤ (k+p)*(r*(U-A)-(B-A)) := mul_nonneg hk.le (sub_nonneg.mpr hlo)
  have hz : (k+p)*(r*(U-A)-(B-A)) = 0 := le_antisymm
    (hhi.trans (mul_nonpos_of_nonneg_of_nonpos h.1.2.1.le hbad)) hnon
  have hz' := (mul_eq_zero.mp hz).resolve_left hk.ne'
  have hB : B+r*A = 0 := le_antisymm hbad
    (nonneg_of_mul_nonneg_right (hz ▸ hhi) h.1.2.1)
  have hqu : ⟪u,q⟫ = 0 := by
    change ⟪u,-r • u-v⟫ = 0
    rw [inner_sub_right,real_inner_smul_right]
    change -r*U-A = 0
    nlinarith only [hz',hB]
  have hqv : ⟪v,q⟫ = 0 := by rw [hq2,hB,neg_zero]
  have hqq : ⟪q,q⟫ = 0 := by
    change ⟪-r • u-v,q⟫ = 0
    rw [inner_sub_left,real_inner_smul_left,hqu,hqv,mul_zero,sub_zero]
  have hqzero := inner_self_eq_zero.mp hqq
  have h5u : ⟪F.N 5,u⟫ < 0 := by
    rw [← F.hN,F.zero 5 6 (by decide),sub_zero]
    exact F.neg 5 3 (by decide)
  have h5v : ⟪F.N 5,v⟫ = 0 := by
    rw [← F.hN,F.zero 5 4 (by decide),F.zero 5 6 (by decide),sub_self]
  have hpos : 0 < ⟪F.N 5,q⟫ := by
    change 0 < ⟪F.N 5,-r • u-v⟫
    rw [inner_sub_right,real_inner_smul_right,h5v,sub_zero]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hr) h5u
  simp only [hqzero,inner_zero_right,lt_self_iff_false] at hpos

/-- The facing endpoint is admitted by taking limits within the axial interval. -/
private theorem Chamber29Remaining.lowP0_axialClosed_view (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t)
    (hf : Fourth0143LowerFacings N)
    (r : ℝ) (hlr : fourth0143LowerSlope N ≤ r)
    (h1 : r*(N.a0+N.s*N.h0) ≤ (1-N.s)*N.h0)
    (h3 : r*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t ≤ (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (h4 : r*(-(N.b2+N.t*N.h2)) ≤ N.t*N.h2) :
    0 < r ∧ fourth0143Slope x r ∈ closure (fifthBackupViews N .rim0143) := by
  let l := fourth0143LowerSlope N
  obtain ⟨hl,hlview⟩ := h.lowP0_lowerSlope_view N hc hs hp hf
  refine ⟨hl.trans_le hlr,?_⟩
  rcases hlr.eq_or_lt with he | ht
  · exact he ▸ hlview
  have hcont : Continuous (fourth0143Slope x) := by
    unfold fourth0143Slope
    fun_prop
  have hclosed : IsClosed ((fourth0143Slope x) ⁻¹' closure (fifthBackupViews N .rim0143)) :=
    isClosed_closure.preimage hcont
  have hsub : Set.Ico l r ⊆ (fourth0143Slope x) ⁻¹' closure (fifthBackupViews N .rim0143) := by
    intro y hy
    obtain ⟨hly,hyr⟩ := hy
    have strict (m c : ℝ) (hm₁ : l*m < c) (hm₂ : r*m ≤ c) : y*m < c := by
      by_cases hm : 0 < m
      · exact (mul_lt_mul_of_pos_right hyr hm).trans_le hm₂
      · exact (mul_le_mul_of_nonpos_right hly (le_of_not_gt hm)).trans_lt hm₁
    exact (h.lowP0_axialSlope_view N hc hs hp y hly
      (strict _ _ hf.1 h1) (strict _ _ hf.2.1 h3) (strict _ _ hf.2.2 h4)).2
  apply closure_minimal hsub hclosed
  rw [closure_Ico ht.ne]
  exact ⟨ht.le,le_rfl⟩

/-- Eliminating the third-edge squared length between the lower and upper
Gram rows bounds the fourth-edge coupling by the unused slope separation. -/
def Fourth0143AxialSkewBound (N : NF29 x) (r : ℝ) : Prop :=
  let l := fourth0143LowerSlope N
  let k := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let A := ⟪x 3-x 6,x 4-x 6⟫
  let B := ⟪x 4-x 6,x 4-x 6⟫
  (k*(r-l)+l*N.b0*r)*(-A) ≤ (l*N.b0-k*(r-l))*B

theorem Chamber29Remaining.lowP0_axialClosed_gram_bounds (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t)
    (hf : Fourth0143LowerFacings N)
    (r : ℝ) (hlr : fourth0143LowerSlope N ≤ r)
    (h1 : r*(N.a0+N.s*N.h0) ≤ (1-N.s)*N.h0)
    (h3 : r*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t ≤ (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (h4 : r*(-(N.b2+N.t*N.h2)) ≤ N.t*N.h2) :
    Fourth0143AxialGramBand N r ∧ Fourth0143AxialDepthBand N r ∧ Fourth0143AxialSkewBound N r ∧
      (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
        (r-fourth0143LowerSlope N) ≤ fourth0143LowerSlope N*N.b0 ∧
      (⟪x 1,x 4-x 6⟫ = ⟪x 4,x 4-x 6⟫ →
        N.t*N.h0*(r-fourth0143LowerSlope N) ≤ fourth0143LowerSlope N*N.b0) := by
  let l := fourth0143LowerSlope N
  let k := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let A := ⟪x 3-x 6,x 4-x 6⟫
  let B := ⟪x 4-x 6,x 4-x 6⟫
  let U := ⟪x 3-x 6,x 3-x 6⟫
  obtain ⟨hr,hview⟩ := h.lowP0_axialClosed_view N hc hs hp hf r hlr h1 h3 h4
  obtain ⟨hband,hdepth⟩ := h.fourth0143_gram_band_of_view N hc hs hp r hr hview
  obtain ⟨hl,hlview⟩ := h.lowP0_lowerSlope_view N hc hs hp hf
  have hlo := (h.fourth0143_gram_band_of_view N hc hs hp l hl hlview).1.1
  have hhi := hband.2.1
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hk : 0 < k := add_pos (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20)))
    (fourth0143_P0_pos N h.1.2.1)
  change B-A ≤ l*(U-A) at hlo
  change k*(r*(U-A)-(B-A)) ≤ N.b0*(B+r*A) at hhi
  have hskew : (k*(r-l)+l*N.b0*r)*(-A) ≤ (l*N.b0-k*(r-l))*B := by
    nlinarith only [mul_le_mul_of_nonneg_left hlo (mul_pos hk hr).le,
      mul_le_mul_of_nonneg_left hhi hl.le]
  refine ⟨hband,hdepth,hskew,?_,?_⟩
  · have h23 : Hole29R23 x N := h.2.1.1.1.1.1.1
    have hOB := (hole29_of_hole29R7 h23.1.1.1.1.1.1.1.1.1.1.1.1.1).2.2.1
    have hA : A ≤ 0 := hOB.1
    have hB : 0 < B := real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
    have hcoef : 0 ≤ k*(r-l)+l*N.b0*r :=
      add_nonneg (mul_nonneg hk.le (sub_nonneg.mpr hlr))
        (mul_nonneg (mul_nonneg hl.le h.1.2.1.le) hr.le)
    have hslack := nonneg_of_mul_nonneg_left
      ((mul_nonneg hcoef (neg_nonneg.mpr hA)).trans hskew) hB
    exact sub_nonneg.mp hslack

  · intro htie
    obtain ⟨hA,hC⟩ := (h.lowP0_lowerSlope_depth N hc hs hp hf).2.2 htie
    let u := x 3-x 6
    let v := x 4-x 6
    let w := x 1-x 4
    let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    have hwv : ⟪w,v⟫ = 0 := by rw [inner_sub_left,htie,sub_self]
    have hvec : (N.s+N.t-1) • w = (1-N.t) • v+N.t • (x 5-x 6) := by
      dsimp [v,w]
      nf29_vec N
    have he := congrArg (fun y : ℝ³ => ⟪u,y⟫) hvec
    simp only [inner_add_right,real_inner_smul_right,show ⟪u,v⟫ = 0 from hA,
      show ⟪u,x 5-x 6⟫ = 0 from hC,mul_zero,add_zero] at he
    have huw := (mul_eq_zero.mp he).resolve_left (sub_pos.mpr N.hst).ne'
    have hrow := hdepth.1
    change (N.t*(N.h0-1)+N.t)*(r*(U-A)-(B-A))-N.b0*(B+r*A) ≤
      (N.t-p)*(⟪w,v⟫+r*⟪u,w⟫) at hrow
    simp only [show A = 0 from hA,hwv,huw,mul_zero,add_zero,sub_zero] at hrow
    change A = 0 at hA
    simp only [hA,sub_zero] at hlo
    have hkt : 0 < N.t*N.h0 := mul_pos N.ht N.hh0
    have hB : 0 < B := real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
    change N.t*N.h0*(r-l) ≤ l*N.b0
    apply le_of_mul_le_mul_right _ hB
    nlinarith only [mul_le_mul_of_nonneg_left hrow hl.le,
      mul_le_mul_of_nonneg_left hlo (mul_pos hkt hr).le]

/-- Saturating the shape-only slope cut forces the third and fourth
edges to be orthogonal and both upper depth comparisons to be tight. -/
theorem Chamber29Remaining.lowP0_axial_saturation (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t)
    (hf : Fourth0143LowerFacings N)
    (r : ℝ) (hlr : fourth0143LowerSlope N ≤ r)
    (h1 : r*(N.a0+N.s*N.h0) ≤ (1-N.s)*N.h0)
    (h3 : r*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t ≤ (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (h4 : r*(-(N.b2+N.t*N.h2)) ≤ N.t*N.h2)
    (heq : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
        (r-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0) :
    let u := x 3-x 6
    let v := x 4-x 6
    let w := x 1-x 4
    ⟪u,v⟫ = 0 ∧ ⟪v,v⟫ = fourth0143LowerSlope N*⟪u,u⟫ ∧
      ⟪w,v⟫+r*⟪u,w⟫ = r*⟪u,u⟫-⟪v,v⟫ ∧
      (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
        (⟪x 5-x 6,v⟫+r*⟪u,x 5-x 6⟫) =
        -((1-N.t)*(-N.a0)-N.s*N.b0)*⟪v,v⟫ ∧
      ((1-N.t)*(-N.a0)-N.s*N.b0)^2*⟪v,v⟫^2 <
        (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)^2*
          ⟪x 5-x 6,x 5-x 6⟫*(⟪v,v⟫+r^2*⟪u,u⟫) ∧
      (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
        (1-N.s)*⟪x 5-x 6,x 5-x 6⟫ ≤ N.s*((1-N.t)*(-N.a0)-N.s*N.b0)*⟪v,v⟫ ∧
      (0 ≤ -⟪u,x 5-x 6⟫ ∧ 0 < ⟪x 5-x 6,x 5-x 6⟫ ∧
        (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
          (N.s*r*(-⟪u,x 5-x 6⟫)+(1-N.s)*⟪x 5-x 6,x 5-x 6⟫) ≤
          N.s*((1-N.t)*(-N.a0)-N.s*N.b0)*⟪v,v⟫) := by
  let l := fourth0143LowerSlope N
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let k := N.t*(N.h0-1)
  let u := x 3-x 6
  let v := x 4-x 6
  let w := x 1-x 4
  let A := ⟪u,v⟫
  let B := ⟪v,v⟫
  let U := ⟪u,u⟫
  let D := ⟪w,v⟫+r*⟪u,w⟫
  let f := x 5-x 6
  let X5 := (1-N.t)*(-N.a0)-N.s*N.b0
  let g := N.s+N.t-1
  change A = 0 ∧ B = l*U ∧ D = r*U-B ∧
    (k+p)*(⟪f,v⟫+r*⟪u,f⟫) = -X5*B ∧
    X5^2*B^2 < (k+p)^2*⟪f,f⟫*(B+r^2*U) ∧
    (k+p)*(1-N.s)*⟪f,f⟫ ≤ N.s*X5*B ∧
    (0 ≤ -⟪u,f⟫ ∧ 0 < ⟪f,f⟫ ∧
      (k+p)*(N.s*r*(-⟪u,f⟫)+(1-N.s)*⟪f,f⟫) ≤ N.s*X5*B)
  change (k+p)*(r-l) = l*N.b0 at heq
  obtain ⟨hl,hlview⟩ := h.lowP0_lowerSlope_view N hc hs hp hf
  have hr := hl.trans_le hlr
  have hlo := (h.fourth0143_gram_band_of_view N hc hs hp l hl hlview).1.1
  obtain ⟨hb,hd,hskew,-⟩ := h.lowP0_axialClosed_gram_bounds N hc hs hp hf r hlr h1 h3 h4
  change ( (k+p)*(r-l)+l*N.b0*r)*(-A) ≤ (l*N.b0-(k+p)*(r-l))*B at hskew
  rw [heq,sub_self,zero_mul] at hskew
  have hcoef : 0 < l*N.b0+l*N.b0*r :=
    add_pos (mul_pos hl h.1.2.1) (mul_pos (mul_pos hl h.1.2.1) hr)
  have h23 : Hole29R23 x N := h.2.1.1.1.1.1.1
  have hOB := (hole29_of_hole29R7 h23.1.1.1.1.1.1.1.1.1.1.1.1.1).2.2.1
  have hA : A = 0 := le_antisymm hOB.1 (by
    by_contra! hn
    exact (not_lt_of_ge hskew) (mul_pos hcoef (neg_pos.mpr hn)))
  have hh := hb.2.1
  change (k+p)*(r*(U-A)-(B-A)) ≤ N.b0*(B+r*A) at hh
  change B-A ≤ l*(U-A) at hlo
  simp only [hA,sub_zero,mul_zero,add_zero] at hh hlo
  have hp0 : 0 < p := fourth0143_P0_pos N h.1.2.1
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hkp : 0 < k+p := add_pos (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20))) hp0
  have hB : B = l*U := by
    apply le_antisymm hlo
    apply le_of_mul_le_mul_left _ (mul_pos hkp hr)
    nlinarith only [mul_le_mul_of_nonneg_left hh hl.le, congrArg (fun y : ℝ => y*B) heq]
  have hH : (k+p)*(r*U-B) = N.b0*B := by
    rw [hB]
    nlinarith only [congrArg (fun y : ℝ => y*U) heq]
  obtain ⟨hd1,hd2⟩ := hd
  change (k+N.t)*(r*(U-A)-(B-A))-N.b0*(B+r*A) ≤ (N.t-p)*D at hd1
  change p*D ≤ N.b0*(B+r*A)-k*(r*(U-A)-(B-A)) at hd2
  simp only [hA,sub_zero,mul_zero,add_zero] at hd1 hd2
  have hD : D = r*U-B := by
    apply le_antisymm (le_of_mul_le_mul_left ?_ hp0)
      (le_of_mul_le_mul_left ?_ (sub_pos.mpr hp))
    · linarith only [hd2,hH]
    · linarith only [hd1,hH]
  have hvw : g • w = (1-N.t) • v+N.t • f := by
    dsimp [g,w,v,f]
    nf29_vec N
  have e1 := congrArg (fun y : ℝ³ => ⟪y,v⟫) hvw
  have e2 := congrArg (fun y : ℝ³ => ⟪u,y⟫) hvw
  simp only [inner_add_left,real_inner_smul_left] at e1
  simp only [inner_add_right,real_inner_smul_right,show ⟪u,v⟫ = 0 from hA,mul_zero,zero_add] at e2
  have ew : g*D = (1-N.t)*B+N.t*(⟪f,v⟫+r*⟪u,f⟫) := by
    dsimp only [D,B]
    nlinarith only [e1, congrArg (fun y : ℝ => r*y) e2]
  have es : g*N.b0-(1-N.t)*(k+p) = -N.t*X5 := by
    dsimp [g,k,p,X5,NF29.P0_sp]
    ring
  have hFifth : (k+p)*(⟪f,v⟫+r*⟪u,f⟫) = -X5*B := by
    apply mul_left_cancel₀ N.ht.ne'
    nlinarith only [congrArg (fun y : ℝ => (k+p)*y) ew,
      congrArg (fun y : ℝ => g*y) (show (k+p)*D = N.b0*B by rw [hD]; exact hH),
      congrArg (fun y : ℝ => y*B) es]
  refine ⟨hA,hB,hD,hFifth,?_,?_⟩
  · let q := v+r • u
    let F := s0x_fac29 N.facets
    have hnu : ⟪F.N 7,u⟫ = 0 := by
      dsimp [u]
      rw [← F.hN,F.zero 7 3 (by decide),F.zero 7 6 (by decide),sub_self]
    have hnv : ⟪F.N 7,v⟫ = 0 := by
      dsimp [v]
      rw [← F.hN,F.zero 7 4 (by decide),F.zero 7 6 (by decide),sub_self]
    have hnf : ⟪F.N 7,f⟫ < 0 := by
      dsimp [f]
      rw [← F.hN,F.zero 7 6 (by decide),sub_zero]
      exact F.neg 7 5 (by decide)
    have hnq : ⟪F.N 7,q⟫ = 0 := by
      simp [q,inner_add_right,real_inner_smul_right,hnu,hnv]
    have hq : q ≠ 0 := by
      intro hz
      have hqv : ⟪q,v⟫ = B := by
        simp [q,inner_add_left,real_inner_smul_left,show ⟪u,v⟫ = 0 from hA,B]
      rw [hz,inner_zero_left] at hqv
      exact (real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide))) :
        0 < B).ne' hqv.symm
    have hprod : |⟪f,q⟫| < ‖f‖*‖q‖ := by
      have hne (a : ℝ) (ha : a ≠ 0) : a • f ≠ ‖f‖ • q := by
        intro hh
        have e := congrArg (fun y : ℝ³ => ⟪F.N 7,y⟫) hh
        simp only [real_inner_smul_right,hnq,mul_zero] at e
        exact (mul_ne_zero ha hnf.ne) e
      apply abs_lt.mpr
      constructor
      · have hlt := (inner_lt_norm_mul_iff_real (x := -f) (y := q)).mpr (by
          intro hh
          apply hne (-‖q‖) (neg_ne_zero.mpr (norm_ne_zero_iff.mpr hq))
          simpa only [smul_neg,neg_smul,norm_neg] using hh)
        rw [inner_neg_left,norm_neg] at hlt
        linarith only [hlt]
      · exact (inner_lt_norm_mul_iff_real (x := f) (y := q)).mpr
          (hne ‖q‖ (norm_ne_zero_iff.mpr hq))
    have hsq := (sq_lt_sq.mpr (by
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg f) (norm_nonneg q))]
      exact hprod) : ⟪f,q⟫ ^ 2 < (‖f‖*‖q‖)^2)
    have hq2 : ‖q‖^2 = B+r^2*U := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [q,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        show ⟪v,u⟫ = 0 by rw [real_inner_comm]; exact hA,
        show ⟪u,v⟫ = 0 from hA,mul_zero,zero_add,add_zero,B,U]
      ring
    have hfq : ⟪f,q⟫ = ⟪f,v⟫+r*⟪u,f⟫ := by
      rw [show q = v+r • u from rfl,inner_add_right,real_inner_smul_right,real_inner_comm f u]
    rw [mul_pow,hq2,← real_inner_self_eq_norm_sq,hfq] at hsq
    have he := congrArg (fun y : ℝ => y^2) hFifth
    nlinarith only [mul_lt_mul_of_pos_left hsq (pow_pos hkp 2),he]

  · have hW : (k+p)*(-⟪f,v⟫) ≤ X5*B := by
      nlinarith only [hFifth, mul_nonpos_of_nonneg_of_nonpos
        (mul_pos hkp hr).le (show ⟪u,f⟫ ≤ 0 from hOB.2.1)]
    obtain ⟨hk,_,_,_,_,_,_,_,_,_,_,_,h0153,_⟩ := h
    have h15 := (h0153 hk.1 hc).1.2.2
    have hvec15 : g • (x 5-x 1) = (N.s-1) • f-N.s • v := by
      dsimp [g,f,v]
      nf29_vec N
    have e15 := congrArg (fun y : ℝ³ => ⟪y,f⟫) hvec15
    simp only [inner_sub_left,real_inner_smul_left] at e15
    rw [← real_inner_comm v f] at e15
    change ⟪x 1,f⟫ ≤ ⟪x 5,f⟫ at h15
    have hcap : (1-N.s)*⟪f,f⟫ ≤ N.s*(-⟪f,v⟫) := by
      nlinarith only [e15,mul_nonneg (sub_pos.mpr N.hst).le (sub_nonneg.mpr h15)]
    refine ⟨?_,neg_nonneg.mpr hOB.2.1,
      real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide))),?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_left hW N.hs.le,
        mul_le_mul_of_nonneg_left hcap hkp.le]
    · nlinarith only [congrArg (fun z : ℝ => N.s*z) hFifth,
        mul_le_mul_of_nonneg_left hcap hkp.le]

/-- At the effective critical slope, at least one facing must already
have reached its wall. This states the shape-only cut without a slope quantifier. -/
theorem Chamber29Remaining.lowP0_effectiveCritical_obstruction (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N) :
    let k := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let r := fourth0143LowerSlope N*(1+N.b0/k)
    (1-N.s)*N.h0 ≤ r*(N.a0+N.s*N.h0) ∨
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0 ≤ r*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t ∨
      N.t*N.h2 ≤ r*(-(N.b2+N.t*N.h2)) := by
  let k := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let l := fourth0143LowerSlope N
  let r := l*(1+N.b0/k)
  let a := N.a0+N.s*N.h0
  let b := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let c := -(N.b2+N.t*N.h2)
  let A := (1-N.s)*N.h0
  let B := (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0
  let C := N.t*N.h2
  let W : Set ℝ := {y | y*a < A ∧ y*b < B ∧ y*c < C}
  change A ≤ r*a ∨ B ≤ r*b ∨ C ≤ r*c
  by_contra! hn
  have hW : IsOpen W :=
    (isOpen_lt (continuous_id.mul continuous_const) continuous_const).inter
      ((isOpen_lt (continuous_id.mul continuous_const) continuous_const).inter
        (isOpen_lt (continuous_id.mul continuous_const) continuous_const))
  obtain ⟨e,he,hw⟩ := Metric.isOpen_iff.mp hW r hn
  let y := r+e/2
  have hyr : r < y := by dsimp [y]; linarith only [he]
  have hy : y ∈ W := hw (by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hyr.le)]
    dsimp [y]
    linarith only [he])
  obtain ⟨hl,_⟩ := h.lowP0_lowerSlope_view N hc hs hp hf
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hk : 0 < k := add_pos (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20)))
    (fourth0143_P0_pos N h.1.2.1)
  have hrl : l < r := by
    dsimp only [r]
    nlinarith only [mul_pos hl (div_pos h.1.2.1 hk)]
  obtain ⟨hy1,hy3,hy4⟩ := hy
  have hcut := (h.lowP0_axialClosed_gram_bounds N hc hs hp hf y
    (hrl.trans hyr).le hy1.le hy3.le hy4.le).2.2.2.1
  change k*(y-l) ≤ l*N.b0 at hcut
  have heq : k*(r-l) = l*N.b0 := by
    dsimp only [r]
    calc
      _ = l*((N.b0/k)*k) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hk.ne']
  nlinarith only [hcut,heq,mul_pos hk (sub_pos.mpr hyr)]

/-- Saturation cannot occur in the open facing interval or on the
14 depth tie. At least one of the three upper facing walls is active. -/
theorem Chamber29Remaining.lowP0_axial_saturation_walls (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t)
    (hf : Fourth0143LowerFacings N)
    (r : ℝ) (hlr : fourth0143LowerSlope N ≤ r)
    (h1 : r*(N.a0+N.s*N.h0) ≤ (1-N.s)*N.h0)
    (h3 : r*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t ≤ (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (h4 : r*(-(N.b2+N.t*N.h2)) ≤ N.t*N.h2)
    (heq : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
        (r-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0) :
    ⟪x 4,x 4-x 6⟫ < ⟪x 1,x 4-x 6⟫ ∧
      (r*(N.a0+N.s*N.h0) = (1-N.s)*N.h0 ∨
        r*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t = (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0 ∨
        r*(-(N.b2+N.t*N.h2)) = N.t*N.h2) := by
  let l := fourth0143LowerSlope N
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let k := N.t*(N.h0-1)+p
  change k*(r-l) = l*N.b0 at heq
  obtain ⟨hl,_⟩ := h.lowP0_lowerSlope_view N hc hs hp hf
  have hb := h.1.2.1
  have hrl : l < r := by
    refine lt_of_le_of_ne hlr ?_
    intro he
    rw [← he,sub_self,mul_zero] at heq
    exact (mul_pos hl hb).ne' heq.symm
  have hpos : 0 < k := pos_of_mul_pos_left (heq ▸ mul_pos hl hb)
    (sub_nonneg.mpr hlr)
  constructor
  · have hle := (h.lowP0_lowerSlope_depth N hc hs hp hf).2.1
    refine lt_of_le_of_ne hle ?_
    intro htie
    have ht := (h.lowP0_axialClosed_gram_bounds N hc hs hp hf r hlr h1 h3 h4).2.2.2.2 htie.symm
    nlinarith only [ht,heq,mul_pos (sub_pos.mpr hp) (sub_pos.mpr hrl)]
  · have hr : r = l*(1+N.b0/k) := by
      apply mul_left_cancel₀ hpos.ne'
      have hd : k*(N.b0/k) = N.b0 := by rw [mul_comm,div_mul_cancel₀ _ hpos.ne']
      nlinarith only [heq,congrArg (fun z : ℝ => l*z) hd]
    have hwall := h.lowP0_effectiveCritical_obstruction N hc hs hp hf
    change (1-N.s)*N.h0 ≤ (l*(1+N.b0/k))*(N.a0+N.s*N.h0) ∨
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0 ≤ (l*(1+N.b0/k))*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t ∨
      N.t*N.h2 ≤ (l*(1+N.b0/k))*(-(N.b2+N.t*N.h2)) at hwall
    rw [← hr] at hwall
    rcases hwall with hw | hw | hw
    · exact Or.inl (le_antisymm h1 hw)
    · exact Or.inr (Or.inl (le_antisymm h3 hw))
    · exact Or.inr (Or.inr (le_antisymm h4 hw))

/-- At saturation the fourth-edge depth strip yields shape-only
restrictions by bounding the 14 gap in both directions. -/
theorem Chamber29Remaining.lowP0_axial_saturation_strip (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t)
    (hf : Fourth0143LowerFacings N) (hstrip : Fourth01432MetricStrip N)
    (r : ℝ) (hlr : fourth0143LowerSlope N ≤ r)
    (h1 : r*(N.a0+N.s*N.h0) ≤ (1-N.s)*N.h0)
    (h3 : r*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t ≤ (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (h4 : r*(-(N.b2+N.t*N.h2)) ≤ N.t*N.h2)
    (heq : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
        (r-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0) :
    let g := N.s+N.t-1
    let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    g*(N.b2+N.t*(N.h2-1)) < N.D234*(1-N.t) ∧
      (N.D234 ≤ p →
        (p-N.D234)*N.b0 ≤ (N.t*(N.h0-1)+p)*(N.b0-N.b2+N.t*(N.h0-N.h2))) := by
  let l := fourth0143LowerSlope N
  let g := N.s+N.t-1
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let u := x 3-x 6
  let v := x 4-x 6
  let f := x 5-x 6
  let e := x 1-x 4
  let B := ⟪v,v⟫
  let Z := ⟪e,v⟫
  have hB : 0 < B := real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
  have hg : 0 < g := sub_pos.mpr N.hst
  obtain ⟨hl,_⟩ := h.lowP0_lowerSlope_view N hc hs hp hf
  have hr := hl.trans_le hlr
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hK : 0 < K := add_pos (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20)))
    (fourth0143_P0_pos N h.1.2.1)
  obtain ⟨hA,hBU,hD,_,_,_⟩ := h.lowP0_axial_saturation N hc hs hp hf r hlr h1 h3 h4 heq
  change B = l*⟪u,u⟫ at hBU
  change Z+r*⟪u,e⟫ = r*⟪u,u⟫-B at hD
  change K*(r-l) = l*N.b0 at heq
  have h23 : Hole29R23 x N := h.2.1.1.1.1.1.1
  have hOB := (hole29_of_hole29R7 h23.1.1.1.1.1.1.1.1.1.1.1.1.1).2.2.1
  have he : g • e = (1-N.t) • v+N.t • f := by
    dsimp [g,e,v,f]
    nf29_vec N
  have hZe := congrArg (fun y : ℝ³ => ⟪y,v⟫) he
  have hUe := congrArg (fun y : ℝ³ => ⟪u,y⟫) he
  simp only [inner_add_left,real_inner_smul_left] at hZe
  simp only [inner_add_right,real_inner_smul_right,show ⟪u,v⟫ = 0 from hA,mul_zero,zero_add] at hUe
  have hu : ⟪u,e⟫ ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ hg
    rw [mul_comm,hUe]
    exact mul_nonpos_of_nonneg_of_nonpos N.ht.le hOB.2.1
  obtain ⟨hk,_,_,_,_,_,_,_,_,_,_,_,h0153,_⟩ := h
  have h15 := (h0153 hk.1 hc).1.2.2
  change ⟪x 1,f⟫ ≤ ⟪x 5,f⟫ at h15
  have hvec15 : g • (x 5-x 1) = (N.s-1) • f-N.s • v := by
    dsimp [g,f,v]
    nf29_vec N
  have e15 := congrArg (fun y : ℝ³ => ⟪y,f⟫) hvec15
  simp only [inner_sub_left,real_inner_smul_left] at e15
  rw [← real_inner_comm v f] at e15
  have hff : 0 < ⟪f,f⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
  have hw : ⟪f,v⟫ < 0 := by
    by_contra! hn
    nlinarith only [e15,mul_nonneg hg.le (sub_nonneg.mpr h15),
      mul_neg_of_neg_of_pos (sub_neg.mpr hs) hff,mul_nonneg N.hs.le hn]
  have hZhi : g*Z < (1-N.t)*B := by
    change g*⟪e,v⟫ < (1-N.t)*⟪v,v⟫
    rw [hZe]
    linarith only [mul_neg_of_pos_of_neg N.ht hw]
  have hZlo : N.b0*B ≤ K*Z := by
    have e := congrArg (fun y : ℝ => y*⟪u,u⟫) heq
    have hd := congrArg (fun y : ℝ => K*y) hD
    nlinarith only [hd,e,congrArg (fun y : ℝ => N.b0*y) hBU,
      congrArg (fun y : ℝ => K*y) hBU,mul_nonpos_of_nonneg_of_nonpos (mul_pos hK hr).le hu]
  have hslo := hstrip.2.1
  have hshi := hstrip.2.2.1
  change (N.b2+N.t*(N.h2-1))*B-N.t*(N.h2-1)*⟪u,v⟫ ≤
    N.D234*(⟪x 1,v⟫-⟪x 4,v⟫) at hslo
  change (p-N.D234)*(⟪x 1,v⟫-⟪x 4,v⟫) ≤
    (N.b0-N.b2+N.t*(N.h0-N.h2))*B+N.t*(N.h2-N.h0)*⟪u,v⟫ at hshi
  rw [← inner_sub_left,show ⟪u,v⟫ = 0 from hA,mul_zero,sub_zero] at hslo
  rw [← inner_sub_left,show ⟪u,v⟫ = 0 from hA,mul_zero,add_zero] at hshi
  change (N.b2+N.t*(N.h2-1))*B ≤ N.D234*Z at hslo
  change (p-N.D234)*Z ≤ (N.b0-N.b2+N.t*(N.h0-N.h2))*B at hshi
  change g*(N.b2+N.t*(N.h2-1)) < N.D234*(1-N.t) ∧
    (N.D234 ≤ p → (p-N.D234)*N.b0 ≤ K*(N.b0-N.b2+N.t*(N.h0-N.h2)))
  refine ⟨lt_of_mul_lt_mul_right ?_ hB.le,fun hDp => le_of_mul_le_mul_right ?_ hB⟩
  · calc
      _ = g*((N.b2+N.t*(N.h2-1))*B) := by ring
      _ ≤ g*(N.D234*Z) := mul_le_mul_of_nonneg_left hslo hg.le
      _ = N.D234*(g*Z) := by ring
      _ < N.D234*((1-N.t)*B) := mul_lt_mul_of_pos_left hZhi N.d234
      _ = _ := by ring
  · nlinarith only [mul_le_mul_of_nonneg_left hshi hK.le,
      mul_le_mul_of_nonneg_left hZlo (sub_nonneg.mpr hDp)]

/-- On the 14 depth tie the relative fifth-edge length is confined by
positive definiteness and the two fifth-edge depth comparisons. -/
def Fourth0143TieFifthBand (N : NF29 x) : Prop :=
  let v := x 4-x 6
  let w := x 5-x 6
  let B := ⟪v,v⟫
  let C := ⟪w,w⟫
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let S := N.s+N.t-1
  N.t*⟪v,w⟫ = -(1-N.t)*B ∧
    (1-N.t)^2*B < N.t^2*C ∧
    (1-N.s)*N.t*C ≤ N.s*(1-N.t)*B ∧
    N.t^2*(N.t-p)*C ≤ (1-N.t)*((1-N.t)*(N.t-p)+S*(N.t*N.h0+N.b0))*B

theorem Chamber29Remaining.lowP0_tie_fifth_band (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t)
    (hf : Fourth0143LowerFacings N)
    (htie : ⟪x 1,x 4-x 6⟫ = ⟪x 4,x 4-x 6⟫) :
    Fourth0143TieFifthBand N := by
  let u := x 3-x 6
  let v := x 4-x 6
  let w := x 5-x 6
  let e := x 1-x 4
  let B := ⟪v,v⟫
  let C := ⟪w,w⟫
  let W := ⟪v,w⟫
  let S := N.s+N.t-1
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  have hS : 0 < S := sub_pos.mpr N.hst
  have hev : ⟪e,v⟫ = 0 := by rw [inner_sub_left,htie,sub_self]
  have hvec : S • e = (1-N.t) • v+N.t • w := by
    dsimp [S,e,v,w]
    nf29_vec N
  have hv := congrArg (fun y : ℝ³ => ⟪v,y⟫) hvec
  have hve : ⟪v,e⟫ = 0 := by rw [real_inner_comm,hev]
  simp only [inner_add_right,real_inner_smul_right,hve,mul_zero] at hv
  change 0 = (1-N.t)*B+N.t*W at hv
  have hW : N.t*W = -(1-N.t)*B := by linarith only [hv]
  have hw := congrArg (fun y : ℝ³ => ⟪y,w⟫) hvec
  simp only [inner_add_left,real_inner_smul_left] at hw
  change S*⟪e,w⟫ = (1-N.t)*W+N.t*C at hw
  have he := congrArg (fun y : ℝ³ => ⟪e,y⟫) hvec
  simp only [inner_add_right,real_inner_smul_right,hev,mul_zero,zero_add] at he
  have hen : 0 < ⟪e,e⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
  have hpd : (1-N.t)^2*B < N.t^2*C := by
    have hpos := mul_pos hS (mul_pos hS hen)
    nlinarith only [hpos,congrArg (fun z : ℝ => N.t*z) hw,
      congrArg (fun z : ℝ => S*z) he,congrArg (fun z : ℝ => (1-N.t)*z) hW]
  have hu := (h.lowP0_lowerSlope_depth N hc hs hp hf).2.2 htie
  obtain ⟨hk,_,_,_,_,_,_,_,_,_,_,_,h0153,_⟩ := h
  have h01 := (h0153 hk.1 hc).1.1
  have h15 := (h0153 hk.1 hc).1.2.2
  have hvec15 : S • (x 5-x 1) = (N.s-1) • w-N.s • v := by
    dsimp [S,w,v]
    nf29_vec N
  have he15 := congrArg (fun y : ℝ³ => ⟪y,w⟫) hvec15
  simp only [inner_sub_left,real_inner_smul_left] at he15
  have hup : (1-N.s)*N.t*C ≤ N.s*(1-N.t)*B := by
    nlinarith only [mul_nonneg (mul_pos N.ht hS).le (sub_nonneg.mpr h15),
      congrArg (fun z : ℝ => N.t*z) he15,congrArg (fun z : ℝ => N.s*z) hW]
  have hvec01 : N.t • (x 0-x 1) =
      (N.t*N.h0) • (u-v)-N.b0 • v+(p-N.t) • e := by
    dsimp [p,u,v,e,NF29.P0_sp]
    nf29_vec N
  have he01 := congrArg (fun y : ℝ³ => ⟪y,w⟫) hvec01
  simp only [inner_add_left,inner_sub_left,real_inner_smul_left,
    show ⟪u,w⟫ = 0 from hu.2,zero_sub] at he01
  have hrow : 0 ≤ -(N.t*N.h0+N.b0)*W+(p-N.t)*⟪e,w⟫ := by
    nlinarith only [he01,mul_nonneg N.ht.le (sub_nonneg.mpr h01)]
  refine ⟨hW,hpd,hup,?_⟩
  nlinarith only [mul_nonneg (mul_pos N.ht hS).le hrow,
    congrArg (fun z : ℝ => N.t*(p-N.t)*z) hw,
    congrArg (fun z : ℝ => (S*(N.t*N.h0+N.b0)-(p-N.t)*(1-N.t))*z) hW]

/-- The second exact affine witness for short-slope 015 failure. -/
def ShortSlopeWitness29 (N : NF29 x) : Prop :=
  N.a0 = -7/4 ∧ N.b0 = 1/2 ∧ N.h0 = 2 ∧ N.a2 = -103/512 ∧
    N.b2 = -1/32 ∧ N.h2 = 9/8 ∧ N.s = 127/128 ∧ N.t = 1/8

private def fourth023465Cycle : ZMod 6 → Fin 7 := ![0,2,3,4,6,5]

private theorem fourth023465_robUni (z : Fin 7 → ℝ)
    (h02 : z 2 < z 0) (h23 : z 3 < z 2) (h34 : z 4 < z 3)
    (h46 : z 4 < z 6) (h65 : z 6 < z 5) (h50 : z 5 < z 0) :
    RobUni (fun i => z (fourth023465Cycle i)) := by
  apply Minimality.GenRev.robUni_of_noAlt ({3} : Finset (ZMod 6)) ({0} : Finset (ZMod 6))
  · intro i hi
    fin_cases i
    · exact Or.inl h50
    · exact Or.inr h23
    · exact Or.inr h34
    · exact False.elim (hi (Finset.mem_singleton_self _))
    · exact Or.inl h46
    · exact Or.inl h65
  · intro i hi
    fin_cases i
    · exact False.elim (hi (Finset.mem_singleton_self _))
    · exact Or.inl h02
    · exact Or.inl h23
    · exact Or.inl h34
    · exact Or.inr h65
    · exact Or.inr h50
  · intro B b c d hb hbc hcd hd ⟨hB,_,hBc,_⟩
    simp only [Finset.mem_singleton] at hB hBc
    subst B
    rw [zero_add] at hBc
    have hc₁ : 1 ≤ c := by omega
    have hc₅ : c ≤ 5 := by omega
    interval_cases c <;> exact (by decide : (_ : ZMod 6) ≠ 0) hBc

private theorem shortSlopeWitness_lowerSlope (N : NF29 x) (hw : ShortSlopeWitness29 N) :
    fourth0143LowerSlope N = 1/41 := by
  obtain ⟨ha,hb,hh,hc,hd,hk,hs,ht⟩ := hw
  let F := s0x_fac29 N.facets
  have hu : ⟪F.N 2,x 3-x 6⟫ = N.D023*N.D^2 := by
    rw [← F.hN]
    change N.f023.f (x 3)-N.f023.f (x 6) = _
    dsimp only [NF29.f023,Face16.ofPoly,NF29.D023,NF29.D02,NF29.dG,NF29.dG4]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  change ⟪F.N 2,x 6-x 4⟫/⟪F.N 2,x 3-x 6⟫ = (1:ℝ)/41
  rw [(fourthEdge_reverse_facing_values N).2.2.2,hu]
  calc
    _ = ((1-N.s)*N.dG4-N.t*N.dG)/N.D023 :=
      mul_div_mul_right _ _ (show N.D^2 ≠ 0 from (sq_pos_of_ne_zero N.hD).ne')
    _ = _ := by norm_num [NF29.D023,NF29.D02,NF29.dG4,NF29.dG,ha,hb,hh,hc,hd,hk,hs,ht]

private theorem shortSlopeWitness_hex_facings (N : NF29 x) (hw : ShortSlopeWitness29 N) :
    CellAt (s0x_fac29 N.facets) {2,3,7,8} {0,1,4,5,6}
      (nfV N.E₁ N.E₂ N.E₃ (-10) 5 (-12)) := by
  obtain ⟨ha,hb,hh,hc,hd,hk,hs,ht⟩ := hw
  let F := s0x_fac29 N.facets
  let q := nfV N.E₁ N.E₂ N.E₃ (-10) 5 (-12)
  have hq : q = (-10 : ℝ) • (x 4-x 1)+(5 : ℝ) • (x 5-x 1)+(12 : ℝ) • (x 3-x 1) := by
    dsimp only [q]
    nf29_vec N
  have hf (i : Fin 9) : ⟪F.N i,q⟫ =
      -10*(F.f i (x 4)-F.f i (x 1))+5*(F.f i (x 5)-F.f i (x 1))+
        12*(F.f i (x 3)-F.f i (x 1)) := by
    simp only [hq,inner_add_right,real_inner_smul_right,← F.hN]
  have hsquare : 0 < N.D^2 := sq_pos_of_ne_zero N.hD
  constructor <;> intro i hi
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rw [hf]
    all_goals
      dsimp only [F,s0x_fac29,NF29.facets,Matrix.cons_val,Fin.isValue,Fin.zero_eta,Fin.reduceFinMk,
        NF29.f023,NF29.f035,NF29.f346,NF29.f356,Face16.ofPoly]
      nf29_simp N
      norm_num [ha,hb,hh,hc,hd,hk,hs,ht,det3c,NF29.D]
      dsimp only [NF29.D] at hsquare
      nlinarith only [hsquare]
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> rw [hf]
    all_goals
      dsimp only [F,s0x_fac29,NF29.facets,Matrix.cons_val,Fin.isValue,Fin.zero_eta,Fin.reduceFinMk,
        NF29.f012,NF29.f015,NF29.f124,NF29.f1456,NF29.f234,Face16.ofPoly]
      nf29_simp N
      norm_num [ha,hb,hh,hc,hd,hk,hs,ht,det3c,NF29.D]
      dsimp only [NF29.D] at hsquare
      nlinarith only [hsquare]

open Chamber234Cert in
noncomputable def hex023465Ray : Fin 3 → ℝ := ![12,-1039/15,-37/15]

def hex023465Pair (i : Fin 6) : Fin 7 × Fin 7 :=
  ![(0,2),(2,3),(3,4),(6,4),(5,6),(0,5)] i

def hex023465Left (i : Fin 6) : Fin 5 → Fin 7 :=
  ![4,0,0,0,(hex023465Pair i).2]

def hex023465Right (i : Fin 6) : Fin 5 → Fin 7 :=
  ![3,3,1,1,(hex023465Pair i).1]

noncomputable def hex023465Rays (N : NF29 x) (r : ℝ) (q : Fin 3 → ℝ) : Fin 5 → Fin 3 → ℝ :=
  ![![-fourth0143LowerSlope N,-1,0], ![-r,-1,0], ![-r,-1,0], ![0,0,1],q]

noncomputable def hex023465Weights (i : Fin 6) : Fin 5 → ℝ :=
  ![![0,0,0,57/10,1], ![717/10,3/10,28/10,1,1], ![239/10,2/10,115/10,1/10,1],
    ![239/10,2/10,115/10,1/10,1], ![2/10,1/10,0,83/10,1], ![4401/10,1/10,512/10,0,1]] i

open Chamber234Cert in
noncomputable def hex023465Combination (N : NF29 x) (r : ℝ) (q : Fin 3 → ℝ)
    (weights : Fin 6 → Fin 5 → ℝ) (i : Fin 6) : Fin 6 → ℝ :=
  ∑ j : Fin 5, weights i j • chamberGramRow
    (scaledEdge N (hex023465Left i j) (hex023465Right i j)) (hex023465Rays N r q j)

open Chamber234Cert in
/-- A uniform 023465 cover. The four depth rows and six signed dual
certificates work for every obtuse metric of a shape passing the guard. -/
def Chamber023465Cover (N : NF29 x) : Prop :=
  NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t ∧ Fourth0143LowerFacings N ∧
    ∃ (r : ℝ) (q : Fin 3 → ℝ) (weights : Fin 6 → Fin 5 → ℝ),
      fourth0143LowerSlope N < r ∧
      r*(N.a0+N.s*N.h0) ≤ (1-N.s)*N.h0 ∧
      r*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t ≤ (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0 ∧
      r*(-(N.b2+N.t*N.h2)) ≤ N.t*N.h2 ∧
      CellAt (s0x_fac29 N.facets) {2,3,7,8} {0,1,4,5,6} (chamberCornerVector x q) ∧
      (∀ i j, 0 ≤ weights i j) ∧ (∀ i, 0 < weights i 4) ∧
      ∀ i, StrictGramSigns (hex023465Combination N r q weights i)

open Chamber234Cert in
theorem Chamber29Remaining.rupert_of_chamber023465Cover (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hg : Chamber023465Cover N) : IsRupert (univ.image x) := by
  obtain ⟨hp,hf,r,qcoeff,weights,hlr,h1,h3,h4,hface,hw,_,hcert⟩ := hg
  have h23 : Hole29R23 x N := h.2.1.1.1.1.1.1
  have hOB := (hole29_of_hole29R7 h23.1.1.1.1.1.1.1.1.1.1.1.1.1).2.2.1
  have hn := notLex_of_holeR23 N h23
  obtain ⟨_,hlview⟩ := h.lowP0_lowerSlope_view N hc hs hp hf
  obtain ⟨_,hrview⟩ := h.lowP0_axialClosed_view N hc hs hp hf r hlr.le h1 h3 h4
  have hrow0 := fifthBackupRows_of_not_lexAny N .rim0143 hn hlview (3 : Fin 4)
  have hrow1 := fifthBackupRows_of_not_lexAny N .rim0143 hn hrview (1 : Fin 4)
  have hrow2 := fifthBackupRows_of_not_lexAny N .rim0143 hn hrview (0 : Fin 4)
  obtain ⟨hk,_,_,_,_,_,_,_,_,_,_,_,h0153,_⟩ := h
  have hrow3 : 0 ≤ ⟪x 0-x 1,x 5-x 6⟫ := by
    rw [inner_sub_left]
    exact sub_nonneg.mpr (h0153 hk.1 hc).1.1
  have hAx (r : ℝ) : chamberCornerVector x ![-r,-1,0] = fourth0143Slope x r := by
    simp [chamberCornerVector,fourth0143Slope,sub_eq_add_neg]; module
  let q := chamberCornerVector x qcoeff
  have hpos (i : Fin 6) : 0 < ⟪x (hex023465Pair i).1-x (hex023465Pair i).2,q⟫ := by
    by_contra! hn
    apply gramRows_false N hOB (hex023465Left i) (hex023465Right i)
      (hex023465Rays N r qcoeff) (weights i) (hw i) (hcert i)
    intro j
    fin_cases j
    · change 0 ≤ ⟪x 4-x 3,chamberCornerVector x ![-fourth0143LowerSlope N,-1,0]⟫
      rw [hAx]
      exact hrow0
    · change 0 ≤ ⟪x 0-x 3,chamberCornerVector x ![-r,-1,0]⟫
      rw [hAx]
      exact hrow1
    · change 0 ≤ ⟪x 0-x 1,chamberCornerVector x ![-r,-1,0]⟫
      rw [hAx]
      exact hrow2
    · simpa [hex023465Left,hex023465Right,hex023465Rays,chamberCornerVector] using hrow3
    · change 0 ≤ ⟪x (hex023465Pair i).2-x (hex023465Pair i).1,q⟫
      rw [show x (hex023465Pair i).2-x (hex023465Pair i).1 =
        -(x (hex023465Pair i).1-x (hex023465Pair i).2) by abel,inner_neg_left]
      exact neg_nonneg.mpr hn
  have hrob : RobUni (fun i => ⟪x (fourth023465Cycle i),q⟫) := by
    apply fourth023465_robUni (fun i => ⟪x i,q⟫)
    all_goals first
      | exact sub_pos.mp (by simpa only [hex023465Pair,Matrix.cons_val,inner_sub_left] using hpos 0)
      | exact sub_pos.mp (by simpa only [hex023465Pair,Matrix.cons_val,inner_sub_left] using hpos 1)
      | exact sub_pos.mp (by simpa only [hex023465Pair,Matrix.cons_val,inner_sub_left] using hpos 2)
      | exact sub_pos.mp (by simpa only [hex023465Pair,Matrix.cons_val,inner_sub_left] using hpos 3)
      | exact sub_pos.mp (by simpa only [hex023465Pair,Matrix.cons_val,inner_sub_left] using hpos 4)
      | exact sub_pos.mp (by simpa only [hex023465Pair,Matrix.cons_val,inner_sub_left] using hpos 5)
  exact isRupert_of_closedCell (by decide) (s0x_fac29 N.facets) N.inj
    (c := fourth023465Cycle) (by decide) (by decide) hface
    ⟨fun i hi => (hface.1 i hi).le,fun i hi => (hface.2 i hi).le⟩ hrob

open Chamber234Cert in
set_option maxHeartbeats 800000 in
theorem shortSlopeWitness_chamber023465Cover (N : NF29 x) (hw : ShortSlopeWitness29 N) :
    Chamber023465Cover N := by
  have hl := shortSlopeWitness_lowerSlope N hw
  have hface := shortSlopeWitness_hex_facings N hw
  obtain ⟨ha,hb,hh,hc,hd,hk,hs,ht⟩ := hw
  have hq : chamberCornerVector x hex023465Ray = nfV N.E₁ N.E₂ N.E₃ (-10) 5 (-12) := by
    dsimp [chamberCornerVector,hex023465Ray]
    nf29_simp N
    simp only [hs,ht]
    ext
    simp only [nfV,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  refine ⟨?_,?_,1/16,hex023465Ray,hex023465Weights,?_,?_,?_,?_,
    by simpa only [hq] using hface,?_,?_,?_⟩
  · norm_num [NF29.P0_sp,ha,hb,hh,hs,ht]
  · norm_num [Fourth0143LowerFacings,NF29.D035_sp,hl,ha,hb,hh,hd,hk,hs,ht]
  · norm_num [hl]
  · norm_num [ha,hh,hs]
  · norm_num [NF29.D035_sp,ha,hb,hh,hs,ht]
  · norm_num [hd,hk,ht]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [hex023465Weights,Matrix.cons_val]
  · intro i
    fin_cases i <;> norm_num [hex023465Weights,Matrix.cons_val]
  · intro i
    have hsign (j : Fin 6) :
        if j.val < 3 then hex023465Combination N (1/16) hex023465Ray hex023465Weights i j < 0
        else 0 < hex023465Combination N (1/16) hex023465Ray hex023465Weights i j := by
      fin_cases i <;> fin_cases j <;>
        norm_num [hex023465Combination,hex023465Weights,hex023465Rays,hex023465Ray,
        hex023465Left,hex023465Right,hex023465Pair,scaledEdge,scaledVertex,chamberGramRow,
        Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
        NF29.S_sp,NF29.D035_sp,NF29.P0_sp,NF29.D234,NF29.P2_sp,ha,hb,hh,hc,hd,hk,hs,ht,hl]
    have hdiag (j : Fin 6) (hj : j.val < 3) :
        hex023465Combination N (1/16) hex023465Ray hex023465Weights i j < 0 := by
      simpa only [ite_eq_left hj] using hsign j
    have hmix (j : Fin 6) (hj : ¬ j.val < 3) :
        0 ≤ hex023465Combination N (1/16) hex023465Ray hex023465Weights i j := by
      have hh := hsign j
      rw [ite_eq_right hj] at hh
      exact hh.le
    refine ⟨?_,⟨0,by decide,hdiag 0 (by decide)⟩,hmix 3 (by decide),hmix 4 (by decide),hmix 5 (by decide)⟩
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    exacts [(hdiag 0 (by decide)).le,(hdiag 1 (by decide)).le,(hdiag 2 (by decide)).le]

theorem Chamber29Remaining.rupert_of_shortSlopeWitness (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hw : ShortSlopeWitness29 N) : IsRupert (univ.image x) :=
  h.rupert_of_chamber023465Cover N hc hs (shortSlopeWitness_chamber023465Cover N hw)

/-- Shape restrictions in the low-P0 0153 sector. The 03 critical
slope splits into a long-slope case and a short-slope 015 failure. -/
def LowP0ShapeResidual29 (N : NF29 x) : Prop :=
  N.h0*N.D234+(N.s+N.t-1)*N.P5 < N.t*(N.h2+N.V) ∧
  LowP0SecondHeightMargin N ∧ N.D02 < N.P5 ∧
  (let r := fourth0143LowerSlope N*(1+N.b0/(N.t*(N.h0-1)))
   1-N.s < N.s*r ∧
     (N.t < r*(1-N.t) ∨
       (r*(1-N.t) ≤ N.t ∧ (1-N.s)*N.h0 ≤ r*(N.a0+N.s*N.h0) ∧ N.b0+N.t*N.h0 < 1)) ∧
     ((1-N.s)*N.h0 ≤ r*(N.a0+N.s*N.h0) ∨
       (N.s+N.t-1)*(N.b0+N.h0-1) ≤
         (r*(1-N.t)-N.t)*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t ∨
       (N.t*(1+N.s) < 1 ∧ N.t*N.h2 ≤ -r*(N.b2+N.t*N.h2))))

/-- The upper 02143 ray occurs only on the high-P0 side. Its two
depth orders have different metric obstructions. -/
def Upper02143Residual29 (N : NF29 x) : Prop :=
  (∀ r, Chamber02143UpperRay N r →
    N.t*N.P4+N.s*N.P5 < N.D02 ∧
      N.t ≤ NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t) ∧
  (∀ r, Chamber02143UpperRay N r →
    let z := fun i => ⟪x i,fourth0143Slope x r⟫
    z 1 ≤ z 4 → z 0 ≤ z 2 ∧ z 1 ≤ z 2 ∧ z 2 < z 3 ∧ z 3 < z 4 ∧
      0 < (1-N.t)*(N.a2+N.h2)+N.s*N.b2) ∧
  (∀ r, Chamber02143UpperRay N r →
    ⟪x 4,fourth0143Slope x r⟫ < ⟪x 1,fourth0143Slope x r⟫ →
    Chamber02143OppositeDepthFailure N r)

/-- Metric restrictions from the fourth-edge pentagon and the 0143 wall. -/
def FourthEdgeResidual29 (N : NF29 x) : Prop :=
  Fourth01432DepthFailure x ∧ Fourth01432MetricStrip N ∧
  (fourth0143WallRay N ∈ closure (fifthBackupViews N .rim0143) →
    let z := fun i => ⟪x i,x 4-x 6⟫
    z 4 ≤ z 1 ∧ (z 1 = z 4 → ⟪x 3-x 6,x 4-x 6⟫ = 0 ∧ ⟪x 3-x 6,x 5-x 6⟫ = 0)) ∧
  ¬ Chamber023465Cover N

/-- The affine metric tests at a single axial slope. -/
def Fourth0143AxialChecks (N : NF29 x) (r : ℝ) : Prop :=
  Fourth0143AxialGramBand N r ∧ Fourth0143AxialDepthBand N r ∧ Fourth0143AxialSkewBound N r ∧
  (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
    (r-fourth0143LowerSlope N) ≤ fourth0143LowerSlope N*N.b0 ∧
  (⟪x 1,x 4-x 6⟫ = ⟪x 4,x 4-x 6⟫ →
    N.t*N.h0*(r-fourth0143LowerSlope N) ≤ fourth0143LowerSlope N*N.b0)

private theorem axial_affine_nonneg {l r y : ℝ} (hy : y ∈ Set.Icc l r) (hlr : l < r)
    (f : ℝ → ℝ)
    (he : (r-l)*f y = (r-y)*f l+(y-l)*f r)
    (hl : 0 ≤ f l) (hr : 0 ≤ f r) : 0 ≤ f y := by
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hlr)
  rw [he]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hy.2) hl) (mul_nonneg (sub_nonneg.mpr hy.1) hr)

private theorem axial_affine_pos {l r y : ℝ} (hy : y ∈ Set.Icc l r) (hlr : l < r)
    (f : ℝ → ℝ)
    (he : (r-l)*f y = (r-y)*f l+(y-l)*f r)
    (hl : 0 < f l) (hr : 0 < f r) : 0 < f y := by
  apply pos_of_mul_pos_right _ (sub_pos.mpr hlr).le
  rw [he]
  rcases eq_or_lt_of_le hy.1 with heq | hlt
  · rw [← heq,sub_self,zero_mul,add_zero]
    exact mul_pos (sub_pos.mpr hlr) hl
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hy.2) hl.le)
      (mul_pos (sub_pos.mpr hlt) hr)

/-- The metric checks throughout the axial interval are equivalent
to two endpoint checks, including the strict Gram comparison. -/
theorem fourth0143_axialChecks_iff_endpoints (N : NF29 x) (hf : Fourth0143LowerFacings N) :
    (∀ r ∈ Set.Icc (fourth0143LowerSlope N) (fourth0143UpperSlope N),
      Fourth0143AxialChecks N r) ↔
    Fourth0143AxialChecks N (fourth0143LowerSlope N) ∧
      Fourth0143AxialChecks N (fourth0143UpperSlope N) := by
  let l := fourth0143LowerSlope N
  let R := fourth0143UpperSlope N
  have hLR : l < R := fourth0143_lowerSlope_lt_upperSlope N hf
  constructor
  · intro h
    exact ⟨h l ⟨le_rfl,hLR.le⟩,h R ⟨hLR.le,le_rfl⟩⟩
  · intro ⟨hL,hR⟩ y hy
    let u := x 3-x 6
    let v := x 4-x 6
    let w := x 1-x 4
    let A := ⟪u,v⟫
    let B := ⟪v,v⟫
    let U := ⟪u,u⟫
    let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let k := N.t*(N.h0-1)
    let H := fun r => r*(U-A)-(B-A)
    let D := fun r => ⟪w,v⟫+r*⟪u,w⟫
    obtain ⟨⟨hL1,hL2,hL3⟩,⟨hL4,hL5⟩,hL6,hL7,hL8⟩ := hL
    obtain ⟨⟨hR1,hR2,hR3⟩,⟨hR4,hR5⟩,hR6,hR7,hR8⟩ := hR
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩
    · exact sub_nonneg.mp (axial_affine_nonneg hy hLR
        (fun r => H r) (by dsimp only [H]; ring) (sub_nonneg.mpr hL1) (sub_nonneg.mpr hR1))
    · exact sub_nonneg.mp (axial_affine_nonneg hy hLR
        (fun r => N.b0*(B+r*A)-(k+p)*H r) (by dsimp only [H]; ring)
        (sub_nonneg.mpr hL2) (sub_nonneg.mpr hR2))
    · exact axial_affine_pos hy hLR (fun r => B+r*A) (by ring) hL3 hR3
    · exact sub_nonneg.mp (axial_affine_nonneg hy hLR
        (fun r => (N.t-p)*D r-((k+N.t)*H r-N.b0*(B+r*A))) (by dsimp only [D,H]; ring)
        (sub_nonneg.mpr hL4) (sub_nonneg.mpr hR4))
    · exact sub_nonneg.mp (axial_affine_nonneg hy hLR
        (fun r => N.b0*(B+r*A)-k*H r-p*D r) (by dsimp only [D,H]; ring)
        (sub_nonneg.mpr hL5) (sub_nonneg.mpr hR5))
    · exact sub_nonneg.mp (axial_affine_nonneg hy hLR
        (fun r => (l*N.b0-(k+p)*(r-l))*B-((k+p)*(r-l)+l*N.b0*r)*(-A)) (by ring)
        (sub_nonneg.mpr hL6) (sub_nonneg.mpr hR6))
    · exact sub_nonneg.mp (axial_affine_nonneg hy hLR
        (fun r => l*N.b0-(k+p)*(r-l)) (by ring)
        (sub_nonneg.mpr hL7) (sub_nonneg.mpr hR7))
    · intro he
      exact sub_nonneg.mp (axial_affine_nonneg hy hLR
        (fun r => l*N.b0-N.t*N.h0*(r-l)) (by ring)
        (sub_nonneg.mpr (hL8 he)) (sub_nonneg.mpr (hR8 he)))

/-- The three scaled corner evaluations of a Gram row on the
low-P0 saturation triangle. All tests are polynomial in the row and
the supplied endpoint and shape parameters. -/
def SaturationTriangleRowPos (l r K X s : ℝ) (row : Fin 6 → ℝ) : Prop :=
  let c := K*row 0+K*l*row 1-l*X*row 5
  let a := K*l*(r*row 5-row 4)
  let b := K*l*row 2
  0 < c ∧ 0 < (K*s*r)*c+(s*X)*a ∧ 0 < (K*(1-s))*c+(s*X)*b

private theorem affine_pos_of_triangle_corners {α β m B E C a b c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hB : 0 < B)
    (hE : 0 ≤ E) (hC : 0 < C) (hcap : α*E+β*C ≤ m*B)
    (hc : 0 ≤ c) (ha : 0 ≤ α*c+m*a) (hb : 0 < β*c+m*b) :
    0 < c*B+a*E+b*C := by
  have hm : 0 < m := pos_of_mul_pos_left
    ((add_pos_of_nonneg_of_pos (mul_nonneg hα.le hE) (mul_pos hβ hC)).trans_le hcap) hB.le
  have hslack : 0 ≤ m*B-α*E-β*C := by linarith only [hcap]
  apply pos_of_mul_pos_right _ (mul_pos hm (mul_pos hα hβ)).le
  calc
    _ = (α*(β*c))*(m*B-α*E-β*C)+(β*(α*c+m*a))*(α*E)+(α*(β*c+m*b))*(β*C) := by ring
    _ > 0 := add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg (mul_nonneg hα.le (mul_nonneg hβ.le hc)) hslack)
        (mul_nonneg (mul_nonneg hβ.le ha) (mul_nonneg hα.le hE)))
      (mul_pos (mul_pos hα hb) (mul_pos hβ hC))

/-- Remove a horizontal strip below the strict fifth-edge length
bound before checking the three corners. Zero shift recovers the
original triangle with weak zero-length corner comparisons. -/
def SaturationTrimmedRowPos (l r K X s : ℝ) (row : Fin 6 → ℝ) : Prop :=
  ∃ shift : ℝ, K^2*(l+r^2)*shift ≤ l*X^2 ∧
    let c := K*row 0+K*l*row 1-l*X*row 5+K*l*row 2*shift
    let a := K*l*(r*row 5-row 4)
    let b := K*l*row 2
    let m := s*X-K*(1-s)*shift
    0 ≤ c ∧ 0 ≤ (K*s*r)*c+m*a ∧ 0 < (K*(1-s))*c+m*b

private theorem SaturationTriangleRowPos.trimmed {l r K X s : ℝ} {row : Fin 6 → ℝ}
    (hl : 0 ≤ l) (h : SaturationTriangleRowPos l r K X s row) :
    SaturationTrimmedRowPos l r K X s row := by
  refine ⟨0,by rw [mul_zero]; exact mul_nonneg hl (sq_nonneg _),?_⟩
  simpa only [mul_zero,add_zero,sub_zero] using
    And.intro h.1.le (And.intro h.2.1.le h.2.2)

def saturation0123Cycle : ZMod 4 → Fin 7 := ![0,1,2,3]
def saturation1235Cycle : ZMod 4 → Fin 7 := ![1,2,3,5]

open Chamber234Cert in
/-- A quadrilateral ray whose two opposing depth comparisons hold
at all three metric corners. -/
def ChamberQuadSaturationCover (N : NF29 x) (cycle : ZMod 4 → Fin 7)
    (up down : Finset (Fin 9)) : Prop :=
  let l := fourth0143LowerSlope N
  let r := fourth0143UpperSlope N
  let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let X := (1-N.t)*(-N.a0)-N.s*N.b0
  ∃ q : Fin 3 → ℝ,
    CellAt (s0x_fac29 N.facets) up down (chamberCornerVector x q) ∧
    SaturationTrimmedRowPos l r K X N.s (chamberGramRow (scaledEdge N (cycle 1) (cycle 0)) q) ∧
    SaturationTrimmedRowPos l r K X N.s (chamberGramRow (scaledEdge N (cycle 2) (cycle 3)) q)

def Chamber0123SaturationCover (N : NF29 x) : Prop :=
  ChamberQuadSaturationCover N saturation0123Cycle {0,2} {1,3,4,5,6,7,8}

def Chamber1235SaturationCover (N : NF29 x) : Prop :=
  ChamberQuadSaturationCover N saturation1235Cycle {0,1,2,3} {4,5,6,7,8}

open Chamber234Cert in
private theorem Chamber29Remaining.saturationTriangle_depth (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (q : Fin 3 → ℝ) (i j : Fin 7)
    (hrow' : SaturationTrimmedRowPos (fourth0143LowerSlope N) (fourth0143UpperSlope N)
      (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
      ((1-N.t)*(-N.a0)-N.s*N.b0) N.s (chamberGramRow (scaledEdge N i j) q)) :
    0 < ⟪x i-x j,chamberCornerVector x q⟫ := by
  let l := fourth0143LowerSlope N
  let r := fourth0143UpperSlope N
  let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let X := (1-N.t)*(-N.a0)-N.s*N.b0
  let u := x 3-x 6
  let v := x 4-x 6
  let f := x 5-x 6
  let B := ⟪v,v⟫
  let E := -⟪u,f⟫
  let C := ⟪f,f⟫
  obtain ⟨hl,_⟩ := h.lowP0_lowerSlope_view N hc hs hp hf
  have hlr := fourth0143_lowerSlope_lt_upperSlope N hf
  have hr := hl.trans hlr
  obtain ⟨h1,h3,h4⟩ := (fourth0143_le_upperSlope_iff N hf r hlr.le).mp le_rfl
  obtain ⟨horth,hBU,_,hW,hPD,_,hE,_,hcap⟩ :=
    h.lowP0_axial_saturation N hc hs hp hf r hlr.le h1 h3 h4 he
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hK : 0 < K := add_pos (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20)))
    (fourth0143_P0_pos N h.1.2.1)
  have hB : 0 < B := real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
  change B = l*⟪u,u⟫ at hBU
  change K*(⟪f,v⟫+r*⟪u,f⟫) = -X*B at hW
  have hbudget : (K*N.s*r)*E+(K*(1-N.s))*C ≤ (N.s*X)*B := by
    change K*(N.s*r*E+(1-N.s)*C) ≤ N.s*X*B at hcap
    convert hcap using 1
    ring
  have hrow (row : Fin 6 → ℝ) (hc : SaturationTrimmedRowPos l r K X N.s row) :
      0 < rowEval x row := by
    obtain ⟨shift,hshift,hc,ha,hb⟩ := hc
    change X^2*B^2 < K^2*C*(B+r^2*⟪u,u⟫) at hPD
    have hCshift : 0 < C-shift*B := by
      have hUpos : 0 < ⟪u,u⟫ :=
        real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
      have hlength : l*X^2*B < K^2*(l+r^2)*C := by
        rw [hBU] at hPD ⊢
        apply lt_of_mul_lt_mul_right _ hUpos.le
        nlinarith only [hPD]
      apply sub_pos.mpr
      apply lt_of_mul_lt_mul_left _ (mul_pos (pow_pos hK 2) (add_pos_of_pos_of_nonneg hl (sq_nonneg r))).le
      calc
        _ = (K^2*(l+r^2)*shift)*B := by ring
        _ ≤ (l*X^2)*B := mul_le_mul_of_nonneg_right hshift hB.le
        _ < _ := hlength
    have hbudget' : (K*N.s*r)*E+(K*(1-N.s))*(C-shift*B) ≤ (N.s*X-K*(1-N.s)*shift)*B := by
      nlinarith only [hbudget]
    have hp := affine_pos_of_triangle_corners (mul_pos (mul_pos hK N.hs) hr)
      (mul_pos hK (sub_pos.mpr hs)) hB hE hCshift hbudget' hc ha hb
    apply pos_of_mul_pos_right _ (mul_pos hK hl).le
    convert hp using 1
    simp only [rowEval, gram,Fin.sum_univ_succ,Fin.sum_univ_zero,
      Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero]
    change K*l*(row 0*⟪u,u⟫+(row 1*B+(row 2*C+(row 3*⟪u,v⟫+
      (row 4*⟪u,f⟫+row 5*⟪v,f⟫))))) =
      (K*row 0+K*l*row 1-l*X*row 5+K*l*row 2*shift)*B+K*l*(r*row 5-row 4)*E+K*l*row 2*(C-shift*B)
    have h0 : ⟪u,v⟫ = 0 := horth
    rw [h0,mul_zero,zero_add,← real_inner_comm v f]
    dsimp only [E]
    linear_combination -(K*row 0)*hBU+(l*row 5)*hW
  have hh := hrow _ hrow'
  rw [rowEval_gramRow,scaledEdge_vec,real_inner_smul_left] at hh
  exact pos_of_mul_pos_right hh (sub_pos.mpr N.hst).le

open Chamber234Cert in
private theorem Chamber29Remaining.rupert_of_quadSaturationCover (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (cycle : ZMod 4 → Fin 7) (up down : Finset (Fin 9))
    (hinj : Function.Injective cycle) (hcycle : S0xCycUD s0x_S29 cycle up down)
    (hcover : ChamberQuadSaturationCover N cycle up down) :
    IsRupert (univ.image x) := by
  obtain ⟨q,hface,h10,h23⟩ := hcover
  have hdepth := h.saturationTriangle_depth N hc hs hp hf he q
  have hrob : RobUni (fun i => ⟪x (cycle i),chamberCornerVector x q⟫) := by
    apply robUni_four_of_mixed
    · refine ⟨(0,1),by decide,?_⟩
      have hh := hdepth (cycle 1) (cycle 0) h10
      rw [inner_sub_left] at hh
      change ⟪x (cycle 0),chamberCornerVector x q⟫-⟪x (cycle 1),chamberCornerVector x q⟫ < 0
      linarith only [hh]
    · refine ⟨(2,3),by decide,?_⟩
      simpa only [inner_sub_left] using hdepth (cycle 2) (cycle 3) h23
  exact isRupert_of_closedCell (by decide) (s0x_fac29 N.facets) N.inj
    (c := cycle) hinj hcycle hface hface.cellLe hrob

theorem Chamber29Remaining.rupert_of_chamber0123SaturationCover (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (hcover : Chamber0123SaturationCover N) :
    IsRupert (univ.image x) :=
  h.rupert_of_quadSaturationCover N hc hs hp hf he saturation0123Cycle {0,2} {1,3,4,5,6,7,8}
    (by decide) (by decide) hcover

theorem Chamber29Remaining.rupert_of_chamber1235SaturationCover (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (hcover : Chamber1235SaturationCover N) :
    IsRupert (univ.image x) :=
  h.rupert_of_quadSaturationCover N hc hs hp hf he saturation1235Cycle {0,1,2,3} {4,5,6,7,8}
    (by decide) (by decide) hcover

/-- A rational 124-wall shape with a three-corner 0123 certificate. -/
def Saturation0123Witness (N : NF29 x) : Prop :=
  N.a0 = -41/16 ∧ N.b0 = 21/16 ∧ N.h0 = 7/4 ∧ N.a2 = -33935/209784 ∧
    N.b2 = -11/16 ∧ N.h2 = 25/16 ∧ N.s = 7/8 ∧ N.t = 3/16

private def saturation01463Cycle : ZMod 5 → Fin 7 := ![0,1,4,6,3]

private theorem saturation01463_robUni (z : Fin 7 → ℝ)
    (h01 : z 0 < z 1) (h14 : z 1 < z 4) (h46 : z 4 < z 6) (h34 : z 3 < z 4) :
    RobUni (fun i => z (saturation01463Cycle i)) := by
  apply robUni_of_no_fifthAlternates
  intro i flip hi
  fin_cases i <;> cases flip <;>
    simp [FifthAlternates,fifthPentagonQuartet,saturation01463Cycle,Matrix.cons_val] at hi <;>
    obtain ⟨ha,hb,hc,hd⟩ := hi <;> linarith only [h01,h14,h46,h34,ha,hb,hc,hd]

/-- Move off the upper axial ray with the specified third- and
fourth-edge tilt and unit fifth-edge component. -/
noncomputable def saturation01463Ray (N : NF29 x) (a b ε : ℝ) : Fin 3 → ℝ :=
  ![-fourth0143UpperSlope N+a*ε,-1+b*ε,ε]

open Chamber234Cert in
def Chamber01463SaturationCover (N : NF29 x) (a b : ℝ) : Prop :=
  let l := fourth0143LowerSlope N
  let r := fourth0143UpperSlope N
  let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let X := (1-N.t)*(-N.a0)-N.s*N.b0
  ∃ ε > 0,
    let q := saturation01463Ray N a b ε
    CellAt (s0x_fac29 N.facets) {1,3,5,8} {0,2,4,6,7} (chamberCornerVector x q) ∧
    SaturationTriangleRowPos l r K X N.s (chamberGramRow (scaledEdge N 1 0) q) ∧
    SaturationTriangleRowPos l r K X N.s (chamberGramRow (scaledEdge N 4 1) q) ∧
    SaturationTriangleRowPos l r K X N.s (chamberGramRow (scaledEdge N 6 4) q) ∧
    SaturationTriangleRowPos l r K X N.s (chamberGramRow (scaledEdge N 4 3) q)

open Chamber234Cert in
noncomputable def saturation01463RayScore (N : NF29 x) (q : Fin 3 → ℝ) (shift : Option ℝ := none) :
    Fin 9 ⊕ (Fin 4 × Fin 3) → ℝ :=
  let l := fourth0143LowerSlope N
  let r := fourth0143UpperSlope N
  let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let X := (1-N.t)*(-N.a0)-N.s*N.b0
  Sum.elim (fun i => if i ∈ ({1,3,5,8} : Finset (Fin 9))
    then ⟪(s0x_fac29 N.facets).N i,chamberCornerVector x q⟫
    else -⟪(s0x_fac29 N.facets).N i,chamberCornerVector x q⟫)
    (fun ij =>
      let p := (![ (1,0), (4,1), (6,4), (4,3)] : Fin 4 → Fin 7 × Fin 7) ij.1
      let row := chamberGramRow (scaledEdge N p.1 p.2) q
      let c0 := K*row 0+K*l*row 1-l*X*row 5
      let c := shift.elim c0 (fun d => c0+K*l*row 2*d)
      let m := shift.elim (N.s*X) (fun d => N.s*X-K*(1-N.s)*d)
      let a := K*l*(r*row 5-row 4)
      let b := K*l*row 2
      (![c,(K*N.s*r)*c+m*a,(K*(1-N.s))*c+m*b] : Fin 3 → ℝ) ij.2)

noncomputable def saturation01463Score (N : NF29 x) (a b e : ℝ) :
    Fin 9 ⊕ (Fin 4 × Fin 3) → ℝ :=
  saturation01463RayScore N (saturation01463Ray N a b e)

private theorem saturation01463Score_affine (N : NF29 x) (a b e : ℝ)
    (i : Fin 9 ⊕ (Fin 4 × Fin 3)) :
    saturation01463Score N a b e i = saturation01463Score N a b 0 i+
      e*(saturation01463Score N a b 1 i-saturation01463Score N a b 0 i) := by
  rcases i with i | ⟨i,j⟩
  · by_cases hi : i ∈ ({1,3,5,8} : Finset (Fin 9)) <;>
      simp only [saturation01463Score,saturation01463RayScore,Sum.elim_inl,hi,if_true,if_false,
        saturation01463Ray,chamberCornerVector,Matrix.cons_val,
        inner_add_right,real_inner_smul_right] <;> ring
  · fin_cases j <;>
      simp [saturation01463Score,saturation01463RayScore,chamberGramRow,saturation01463Ray,Matrix.cons_val] <;> ring

/-- A finite test for the near-axial ray family. At a fixed shape
it involves only facet facings and three-corner Gram evaluations. -/
def Chamber01463SaturationIntervals (N : NF29 x) (a b : ℝ) : Prop :=
  PositiveAffineInterval
    (fun i => saturation01463Score N a b 1 i-saturation01463Score N a b 0 i)
    (saturation01463Score N a b 0)

theorem chamber01463SaturationCover_iff_intervals (N : NF29 x) (a b : ℝ) :
    Chamber01463SaturationCover N a b ↔ Chamber01463SaturationIntervals N a b := by
  have hdown (i : Fin 9) : i ∈ ({0,2,4,6,7} : Finset (Fin 9)) ↔
      i ∉ ({1,3,5,8} : Finset (Fin 9)) := by fin_cases i <;> decide
  unfold Chamber01463SaturationIntervals
  rw [positiveAffineInterval_iff]
  simp_rw [← saturation01463Score_affine]
  constructor
  · rintro ⟨e,he,hface,h1,h2,h3,h4⟩
    refine ⟨e,he,fun i => ?_⟩
    rcases i with i | ⟨i,j⟩
    · by_cases hi : i ∈ ({1,3,5,8} : Finset (Fin 9))
      · simpa only [saturation01463Score,saturation01463RayScore,Sum.elim_inl,ite_eq_left hi] using hface.1 i hi
      · simpa only [saturation01463Score,saturation01463RayScore,Sum.elim_inl,ite_eq_right hi] using neg_pos.mpr (hface.2 i ((hdown i).mpr hi))
    · rcases h1 with ⟨h10,h11,h12⟩
      rcases h2 with ⟨h20,h21,h22⟩
      rcases h3 with ⟨h30,h31,h32⟩
      rcases h4 with ⟨h40,h41,h42⟩
      fin_cases i <;> fin_cases j <;> assumption
  · rintro ⟨e,he,h⟩
    refine ⟨e,he,⟨?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
    · intro i hi
      simpa only [saturation01463Score,saturation01463RayScore,Sum.elim_inl,ite_eq_left hi] using h (.inl i)
    · intro i hi
      have hh := h (.inl i)
      simp only [saturation01463Score,saturation01463RayScore,Sum.elim_inl,ite_eq_right ((hdown i).mp hi)] at hh
      exact neg_pos.mp hh
    all_goals first
      | exact h (.inr (0,0)) | exact h (.inr (0,1)) | exact h (.inr (0,2))
      | exact h (.inr (1,0)) | exact h (.inr (1,1)) | exact h (.inr (1,2))
      | exact h (.inr (2,0)) | exact h (.inr (2,1)) | exact h (.inr (2,2))
      | exact h (.inr (3,0)) | exact h (.inr (3,1)) | exact h (.inr (3,2))

/-- A 035-wall perturbation must have a positive normal component
given by its two tilt coefficients and the axial slope. -/
theorem chamber01463SaturationIntervals_false_of_035 (N : NF29 x) (a b : ℝ)
    (hdir : a+1-fourth0143UpperSlope N*b ≤ 0)
    (hw : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0) :
    ¬ Chamber01463SaturationIntervals N a b := by
  intro h
  obtain ⟨e,he,hface,_,_,_,_⟩ := (chamber01463SaturationCover_iff_intervals N a b).mpr h
  let F := s0x_fac29 N.facets
  let r := fourth0143UpperSlope N
  let u := x 3-x 6
  let v := x 4-x 6
  let f := x 5-x 6
  have hu := fourth0143_035_axial_facing N
  have hu' : 0 < ⟪F.N 3,u⟫ := by
    change 0 < ⟪(s0x_fac29 N.facets).N 3,x 3-x 6⟫
    rw [hu]
    exact mul_pos N.d035 (sq_pos_of_ne_zero N.hD)
  have hfu : ⟪F.N 3,f⟫ = ⟪F.N 3,u⟫ := by
    dsimp only [f,u]
    simp only [← F.hN,F.zero 3 5 (by decide),F.zero 3 3 (by decide)]
  have hv := (fourthEdge_reverse_facing_values N).2.1
  have hv' : ⟪F.N 3,v⟫ = -r*⟪F.N 3,u⟫ := by
    change ⟪F.N 3,x 4-x 6⟫ = -r*⟪(s0x_fac29 N.facets).N 3,x 3-x 6⟫
    rw [hu,show x 4-x 6 = -(x 6-x 4) by abel,inner_neg_right]
    change -⟪(s0x_fac29 N.facets).N 3,x 6-x 4⟫ = _
    rw [hv,← hw]
    ring
  have hneg : ⟪F.N 3,chamberCornerVector x (saturation01463Ray N a b e)⟫ ≤ 0 := by
    change ⟪F.N 3,(-r+a*e) • u+(-1+b*e) • v+e • f⟫ ≤ 0
    rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,hfu,hv']
    change a+1-r*b ≤ 0 at hdir
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (mul_pos he hu').le hdir]
  exact (not_lt_of_ge hneg) (hface.1 3 (by decide))

theorem Chamber29Remaining.rupert_of_chamber01463SaturationCover (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (a b : ℝ) (hcover : Chamber01463SaturationCover N a b) :
    IsRupert (univ.image x) := by
  obtain ⟨ε,_,hface,h01,h14,h46,h34⟩ := hcover
  let q := saturation01463Ray N a b ε
  have hd := h.saturationTriangle_depth N hc hs hp hf he q
  have hzero (row : Fin 6 → ℝ)
      (hh : SaturationTriangleRowPos (fourth0143LowerSlope N) (fourth0143UpperSlope N)
        (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
        ((1-N.t)*(-N.a0)-N.s*N.b0) N.s row) :
      SaturationTrimmedRowPos (fourth0143LowerSlope N) (fourth0143UpperSlope N)
        (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
        ((1-N.t)*(-N.a0)-N.s*N.b0) N.s row := by
    obtain ⟨hl,_⟩ := h.lowP0_lowerSlope_view N hc hs hp hf
    exact SaturationTriangleRowPos.trimmed hl.le hh
  have hr := saturation01463_robUni (fun i => ⟪x i,chamberCornerVector x q⟫)
    (sub_pos.mp (by rw [← inner_sub_left]; exact hd 1 0 (hzero _ h01)))
    (sub_pos.mp (by rw [← inner_sub_left]; exact hd 4 1 (hzero _ h14)))
    (sub_pos.mp (by rw [← inner_sub_left]; exact hd 6 4 (hzero _ h46)))
    (sub_pos.mp (by rw [← inner_sub_left]; exact hd 4 3 (hzero _ h34)))
  exact isRupert_of_closedCell (by decide) (s0x_fac29 N.facets) N.inj
    (c := saturation01463Cycle) (by decide) (by decide) hface hface.cellLe hr

/-- The tilt can vary with the shape. The positive step size has
already been removed by the exact interval comparison. -/
def Chamber01463SaturationTiltCover (N : NF29 x) : Prop :=
  ∃ a b : ℝ, Chamber01463SaturationIntervals N a b

private theorem saturation01463RayScore_smul (N : NF29 x) (q : Fin 3 → ℝ) (c : ℝ)
    (i : Fin 9 ⊕ (Fin 4 × Fin 3)) :
    saturation01463RayScore N (c • q) none i = c*saturation01463RayScore N q none i := by
  rcases i with i | ⟨i,j⟩
  · by_cases hi : i ∈ ({1,3,5,8} : Finset (Fin 9)) <;>
      simp only [saturation01463RayScore,Sum.elim_inl,hi,if_true,if_false,
        chamberCornerVector,Pi.smul_apply,smul_eq_mul,inner_add_right,real_inner_smul_right] <;> ring
  · fin_cases j <;>
      simp [saturation01463RayScore,chamberGramRow,Matrix.cons_val] <;> ring

private theorem saturation01463RayScore_plane (N : NF29 x) (a b : ℝ) (shift : Option ℝ)
    (i : Fin 9 ⊕ (Fin 4 × Fin 3)) :
    saturation01463RayScore N ![a,b,1] shift i = saturation01463RayScore N ![0,0,1] shift i+
      a*saturation01463RayScore N ![1,0,0] shift i+b*saturation01463RayScore N ![0,1,0] shift i := by
  cases shift <;> rcases i with i | ⟨i,j⟩
  all_goals first
  | by_cases hi : i ∈ ({1,3,5,8} : Finset (Fin 9)) <;>
      simp only [saturation01463RayScore,Sum.elim_inl,hi,if_true,if_false,
        chamberCornerVector,Matrix.cons_val,inner_add_right,real_inner_smul_right] <;> ring
  | fin_cases j <;> simp [saturation01463RayScore,chamberGramRow,Matrix.cons_val] <;> ring

/-- The complete finite test for the 01463 three-corner certificate
with a positive fifth-edge coefficient. -/
def Chamber01463SaturationPlane (N : NF29 x) : Prop :=
  StrictAffinePlane (saturation01463RayScore N ![1,0,0])
    (saturation01463RayScore N ![0,1,0]) (saturation01463RayScore N ![0,0,1])

theorem chamber01463SaturationTiltCover_iff_plane (N : NF29 x) :
    Chamber01463SaturationTiltCover N ↔ Chamber01463SaturationPlane N := by
  unfold Chamber01463SaturationTiltCover Chamber01463SaturationPlane Chamber01463SaturationIntervals
  simp_rw [positiveAffineInterval_iff,← saturation01463Score_affine]
  rw [strictAffinePlane_iff]
  simp_rw [← saturation01463RayScore_plane]
  constructor
  · rintro ⟨a,b,e,he,h⟩
    let q := saturation01463Ray N a b e
    refine ⟨q 0/e,q 1/e,fun i => ?_⟩
    have heq : ![q 0/e,q 1/e,1] = e⁻¹ • q := by
      funext j
      fin_cases j <;> simp [q,saturation01463Ray,Pi.smul_apply,div_eq_mul_inv,mul_comm,he.ne']
    rw [heq,saturation01463RayScore_smul]
    exact mul_pos (inv_pos.mpr he) (h i)
  · rintro ⟨a,b,h⟩
    refine ⟨a+fourth0143UpperSlope N,b+1,1,zero_lt_one,fun i => ?_⟩
    have heq : saturation01463Ray N (a+fourth0143UpperSlope N) (b+1) 1 = ![a,b,1] := by
      funext j
      fin_cases j <;> simp [saturation01463Ray] <;> ring
    simpa only [saturation01463Score,heq] using h i

theorem Chamber29Remaining.rupert_of_chamber01463SaturationTiltCover (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (hcover : Chamber01463SaturationTiltCover N) :
    IsRupert (univ.image x) := by
  obtain ⟨a,b,hab⟩ := hcover
  exact h.rupert_of_chamber01463SaturationCover N hc hs hp hf he a b
    ((chamber01463SaturationCover_iff_intervals N a b).mpr hab)

/-- The 01463 ray test on a horizontally trimmed metric triangle.
The outer choice is the metric cut. Both ray coordinates are
eliminated by the finite plane test. -/
def Chamber01463TrimmedPlane (N : NF29 x) : Prop :=
  let l := fourth0143LowerSlope N
  let r := fourth0143UpperSlope N
  let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let X := (1-N.t)*(-N.a0)-N.s*N.b0
  ∃ d : ℝ, K^2*(l+r^2)*d ≤ l*X^2 ∧
    StrictAffinePlane (saturation01463RayScore N ![1,0,0] (some d))
      (saturation01463RayScore N ![0,1,0] (some d))
      (saturation01463RayScore N ![0,0,1] (some d))

theorem chamber01463TrimmedPlane_of_plane (N : NF29 x)
    (hl : 0 ≤ fourth0143LowerSlope N) (h : Chamber01463SaturationPlane N) :
    Chamber01463TrimmedPlane N := by
  refine ⟨0,by rw [mul_zero]; exact mul_nonneg hl (sq_nonneg _),?_⟩
  simpa [Chamber01463SaturationPlane,saturation01463RayScore] using h

open Chamber234Cert in
theorem Chamber29Remaining.rupert_of_chamber01463TrimmedPlane (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (hplane : Chamber01463TrimmedPlane N) :
    IsRupert (univ.image x) := by
  obtain ⟨d,hd,hplane⟩ := hplane
  obtain ⟨a,b,hscore⟩ := (strictAffinePlane_iff _ _ _).mp hplane
  simp_rw [← saturation01463RayScore_plane] at hscore
  let q : Fin 3 → ℝ := ![a,b,1]
  have huv (i : Fin 9) : i ∈ ({0,2,4,6,7} : Finset (Fin 9)) ↔
      i ∉ ({1,3,5,8} : Finset (Fin 9)) := by fin_cases i <;> decide
  have hface : CellAt (s0x_fac29 N.facets) {1,3,5,8} {0,2,4,6,7}
      (chamberCornerVector x q) := by
    constructor <;> intro i hi
    · simpa only [saturation01463RayScore,Sum.elim_inl,ite_eq_left hi,q] using hscore (.inl i)
    · have hi' := hscore (.inl i)
      simp only [saturation01463RayScore,Sum.elim_inl,ite_eq_right ((huv i).mp hi)] at hi'
      exact neg_pos.mp hi'
  let pairs : Fin 4 → Fin 7 × Fin 7 := ![(1,0),(4,1),(6,4),(4,3)]
  have hrow (i : Fin 4) :
      SaturationTrimmedRowPos (fourth0143LowerSlope N) (fourth0143UpperSlope N)
        (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
        ((1-N.t)*(-N.a0)-N.s*N.b0) N.s
        (chamberGramRow (scaledEdge N (pairs i).1 (pairs i).2) q) := by
    exact ⟨d,hd,(hscore (.inr (i,0))).le,(hscore (.inr (i,1))).le,hscore (.inr (i,2))⟩
  have hdepth (i : Fin 4) := h.saturationTriangle_depth N hc hs hp hf he q
    (pairs i).1 (pairs i).2 (hrow i)
  have hrob := saturation01463_robUni (fun i => ⟪x i,chamberCornerVector x q⟫)
    (sub_pos.mp (by rw [← inner_sub_left]; exact hdepth 0))
    (sub_pos.mp (by rw [← inner_sub_left]; exact hdepth 1))
    (sub_pos.mp (by rw [← inner_sub_left]; exact hdepth 2))
    (sub_pos.mp (by rw [← inner_sub_left]; exact hdepth 3))
  exact isRupert_of_closedCell (by decide) (s0x_fac29 N.facets) N.inj
    (c := saturation01463Cycle) (by decide) (by decide) hface hface.cellLe hrob

private theorem fourth0143LowerSlope_shape (N : NF29 x) :
    fourth0143LowerSlope N = ((1-N.s)*N.dG4-N.t*N.dG)/N.D023 := by
  let F := s0x_fac29 N.facets
  have hu : ⟪F.N 2,x 3-x 6⟫ = N.D023*N.D^2 := by
    rw [← F.hN]
    change N.f023.f (x 3)-N.f023.f (x 6) = _
    dsimp only [NF29.f023,Face16.ofPoly,NF29.D023,NF29.D02,NF29.dG,NF29.dG4]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  change ⟪F.N 2,x 6-x 4⟫/⟪F.N 2,x 3-x 6⟫ = _
  rw [(fourthEdge_reverse_facing_values N).2.2.2,hu]
  exact mul_div_mul_right _ _ (sq_pos_of_ne_zero N.hD).ne'

private theorem saturation0123Witness_lowerSlope (N : NF29 x) (hw : Saturation0123Witness N) :
    fourth0143LowerSlope N = 2025/14039 := by
  obtain ⟨ha,hb,hh,hc,hd,hk,hs,ht⟩ := hw
  rw [fourth0143LowerSlope_shape]
  norm_num [NF29.D023,NF29.D02,NF29.dG4,NF29.dG,ha,hb,hh,hc,hd,hk,hs,ht]

private theorem saturation0123Witness_facings (N : NF29 x) (hw : Saturation0123Witness N) :
    CellAt (s0x_fac29 N.facets) {0,2} {1,3,4,5,6,7,8}
      (chamberCornerVector x ![1,5,1]) := by
  obtain ⟨ha,hb,hh,hc,hd,hk,hs,ht⟩ := hw
  let F := s0x_fac29 N.facets
  have hf (i : Fin 9) : ⟪F.N i,chamberCornerVector x ![1,5,1]⟫ =
      (F.f i (x 3)-F.f i (x 6))+5*(F.f i (x 4)-F.f i (x 6))+
        (F.f i (x 5)-F.f i (x 6)) := by
    simp only [chamberCornerVector,Matrix.cons_val,Fin.isValue,inner_add_right,
      real_inner_smul_right,one_mul,← F.hN]
  have hsquare : 0 < N.D^2 := sq_pos_of_ne_zero N.hD
  constructor <;> intro i hi
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> rw [hf]
    all_goals
      dsimp only [F,s0x_fac29,NF29.facets,Matrix.cons_val,Fin.isValue,Fin.zero_eta,Fin.reduceFinMk,
        NF29.f012,NF29.f023,Face16.ofPoly]
      nf29_simp N
      norm_num [ha,hb,hh,hc,hd,hk,hs,ht,det3c,NF29.D]
      dsimp only [NF29.D] at hsquare
      nlinarith only [hsquare]
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hf]
    all_goals
      dsimp only [F,s0x_fac29,NF29.facets,Matrix.cons_val,Fin.isValue,Fin.zero_eta,Fin.reduceFinMk,
        NF29.f015,NF29.f035,NF29.f124,NF29.f1456,NF29.f234,NF29.f346,NF29.f356,Face16.ofPoly]
      nf29_simp N
      norm_num [ha,hb,hh,hc,hd,hk,hs,ht,det3c,NF29.D]
      dsimp only [NF29.D] at hsquare
      nlinarith only [hsquare]

set_option maxHeartbeats 900000 in
open Chamber234Cert in
theorem saturation0123Witness_cover (N : NF29 x) (hw : Saturation0123Witness N) :
    Chamber0123SaturationCover N := by
  have hl := saturation0123Witness_lowerSlope N hw
  have hf := saturation0123Witness_facings N hw
  obtain ⟨ha,hb,hh,hc,hd,hk,hs,ht⟩ := hw
  have hr : fourth0143UpperSlope N = 75/101 := by
    norm_num [fourth0143UpperSlope,fourth0143FacingCap,NF29.D035_sp,
      ha,hb,hh,hc,hd,hk,hs,ht,min_def]
  refine ⟨![1,5,1],hf,?_,?_⟩
  all_goals
    refine ⟨0,?_,?_⟩ <;>
      norm_num [SaturationTriangleRowPos,scaledEdge,scaledVertex,chamberGramRow,Pi.sub_apply,
      NF29.S_sp,NF29.P0_sp,NF29.P2_sp,NF29.D035_sp,NF29.D234,saturation0123Cycle,ha,hb,hh,hc,hd,hk,hs,ht,hl,hr]

/-- A rational 035-wall shape with a three-corner 1235 certificate. -/
def Saturation1235Witness (N : NF29 x) : Prop :=
  N.a0 = -165/64 ∧ N.b0 = 105/64 ∧ N.h0 = 91/64 ∧ N.a2 = -317805/1053952 ∧
    N.b2 = -13/32 ∧ N.h2 = 21/16 ∧ N.s = 59/64 ∧ N.t = 3/32

private theorem saturation1235Witness_facings (N : NF29 x) (hw : Saturation1235Witness N) :
    CellAt (s0x_fac29 N.facets) {0,1,2,3} {4,5,6,7,8}
      (chamberCornerVector x ![3,1,3]) := by
  obtain ⟨ha,hb,hh,hc,hd,hk,hs,ht⟩ := hw
  let F := s0x_fac29 N.facets
  have hf (i : Fin 9) : ⟪F.N i,chamberCornerVector x ![3,1,3]⟫ =
      3*(F.f i (x 3)-F.f i (x 6))+(F.f i (x 4)-F.f i (x 6))+
        3*(F.f i (x 5)-F.f i (x 6)) := by
    simp only [chamberCornerVector,Matrix.cons_val,Fin.isValue,inner_add_right,
      real_inner_smul_right,one_mul,← F.hN]
  have hsquare : 0 < N.D^2 := sq_pos_of_ne_zero N.hD
  constructor <;> intro i hi
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rw [hf]
    all_goals
      dsimp only [F,s0x_fac29,NF29.facets,Matrix.cons_val,Fin.isValue,Fin.zero_eta,Fin.reduceFinMk,
        NF29.f012,NF29.f015,NF29.f023,NF29.f035,Face16.ofPoly]
      nf29_simp N
      norm_num [ha,hb,hh,hc,hd,hk,hs,ht,det3c,NF29.D]
      dsimp only [NF29.D] at hsquare
      nlinarith only [hsquare]
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> rw [hf]
    all_goals
      dsimp only [F,s0x_fac29,NF29.facets,Matrix.cons_val,Fin.isValue,Fin.zero_eta,Fin.reduceFinMk,
        NF29.f124,NF29.f1456,NF29.f234,NF29.f346,NF29.f356,Face16.ofPoly]
      nf29_simp N
      norm_num [ha,hb,hh,hc,hd,hk,hs,ht,det3c,NF29.D]
      dsimp only [NF29.D] at hsquare
      nlinarith only [hsquare]

set_option maxHeartbeats 900000 in
open Chamber234Cert in
theorem saturation1235Witness_cover (N : NF29 x) (hw : Saturation1235Witness N) :
    Chamber1235SaturationCover N := by
  have hf := saturation1235Witness_facings N hw
  obtain ⟨ha,hb,hh,hc,hd,hk,hs,ht⟩ := hw
  have hl : fourth0143LowerSlope N = 155/12933 := by
    rw [fourth0143LowerSlope_shape]
    norm_num [NF29.D023,NF29.D02,NF29.dG4,NF29.dG,ha,hb,hh,hc,hd,hk,hs,ht]
  have hr : fourth0143UpperSlope N = 5/27 := by
    norm_num [fourth0143UpperSlope,fourth0143FacingCap,NF29.D035_sp,
      ha,hb,hh,hc,hd,hk,hs,ht,min_def]
  refine ⟨![3,1,3],hf,?_,?_⟩
  all_goals
    refine ⟨0,?_,?_⟩ <;>
      norm_num [SaturationTriangleRowPos,scaledEdge,scaledVertex,chamberGramRow,Pi.sub_apply,
      NF29.S_sp,NF29.P0_sp,NF29.P2_sp,NF29.D035_sp,NF29.D234,saturation1235Cycle,ha,hb,hh,hc,hd,hk,hs,ht,hl,hr]

/-- A rational 015-wall shape with a three-corner 01463 certificate. -/
def Saturation01463Witness (N : NF29 x) : Prop :=
  N.a0 = -51/32 ∧ N.b0 = 7/32 ∧ N.h0 = 111/64 ∧ N.a2 = -13747391/29007936 ∧
    N.b2 = -17/64 ∧ N.h2 = 11/8 ∧ N.s = 31/32 ∧ N.t = 11/32

private theorem saturation01463Witness_facings (N : NF29 x) (hw : Saturation01463Witness N) :
    CellAt (s0x_fac29 N.facets) {1,3,5,8} {0,2,4,6,7}
      (chamberCornerVector x ![-((37:ℝ)/59)-1/256,-1+1/256,1/256]) := by
  obtain ⟨ha,hb,hh,hc,hd,hk,hs,ht⟩ := hw
  let F := s0x_fac29 N.facets
  have hf (i : Fin 9) : ⟪F.N i,chamberCornerVector x ![-((37:ℝ)/59)-1/256,-1+1/256,1/256]⟫ =
      (-((37:ℝ)/59)-1/256)*(F.f i (x 3)-F.f i (x 6))+
        (-1+1/256)*(F.f i (x 4)-F.f i (x 6))+(1/256)*(F.f i (x 5)-F.f i (x 6)) := by
    simp only [chamberCornerVector,Matrix.cons_val,Fin.isValue,inner_add_right,
      real_inner_smul_right,one_mul,← F.hN]
  have hsquare : 0 < N.D^2 := sq_pos_of_ne_zero N.hD
  constructor <;> intro i hi
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rw [hf]
    all_goals
      dsimp only [F,s0x_fac29,NF29.facets,Matrix.cons_val,Fin.isValue,Fin.zero_eta,Fin.reduceFinMk,
        NF29.f015,NF29.f035,NF29.f1456,NF29.f356,Face16.ofPoly]
      nf29_simp N
      norm_num [ha,hb,hh,hc,hd,hk,hs,ht,det3c,NF29.D]
      dsimp only [NF29.D] at hsquare
      nlinarith only [hsquare]
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> rw [hf]
    all_goals
      dsimp only [F,s0x_fac29,NF29.facets,Matrix.cons_val,Fin.isValue,Fin.zero_eta,Fin.reduceFinMk,
        NF29.f012,NF29.f023,NF29.f124,NF29.f234,NF29.f346,Face16.ofPoly]
      nf29_simp N
      norm_num [ha,hb,hh,hc,hd,hk,hs,ht,det3c,NF29.D]
      dsimp only [NF29.D] at hsquare
      nlinarith only [hsquare]

set_option maxHeartbeats 900000 in
open Chamber234Cert in
theorem saturation01463Witness_cover (N : NF29 x) (hw : Saturation01463Witness N) :
    Chamber01463SaturationCover N (-1) 1 := by
  have hf := saturation01463Witness_facings N hw
  obtain ⟨ha,hb,hh,hc,hd,hk,hs,ht⟩ := hw
  have hl : fourth0143LowerSlope N = 10249/22951 := by
    rw [fourth0143LowerSlope_shape]
    norm_num [NF29.D023,NF29.D02,NF29.dG4,NF29.dG,ha,hb,hh,hc,hd,hk,hs,ht]
  have hr : fourth0143UpperSlope N = 37/59 := by
    norm_num [fourth0143UpperSlope,fourth0143FacingCap,NF29.D035_sp,
      ha,hb,hh,hc,hd,hk,hs,ht,min_def]
  have hq : saturation01463Ray N (-1) 1 (1/256) = ![-((37:ℝ)/59)-1/256,-1+1/256,1/256] := by
    norm_num [saturation01463Ray,hr]
  refine ⟨1/256,by norm_num,?_,?_,?_,?_,?_⟩
  · rw [hq]
    exact hf
  all_goals
    norm_num [SaturationTriangleRowPos,scaledEdge,scaledVertex,chamberGramRow,Pi.sub_apply,
      NF29.S_sp,NF29.P0_sp,NF29.P2_sp,NF29.D035_sp,NF29.D234,hq,ha,hb,hh,hc,hd,hk,hs,ht,hl,hr]

/-- At fixed normalized 35 coupling, these are the corner coefficients
of the adjugate of the normalized Gram matrix applied to a covector,
up to a positive scalar. -/
noncomputable def saturationCovectorRay (l e W C : ℝ) (n : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![l*((C-W^2)*n 0-e*W*n 1+e*n 2),
    -l*e*W*n 0+(C-l*e^2)*n 1-W*n 2,l*e*n 0-W*n 1+n 2]

/-- On the singular Gram boundary the adjugate maps every
covector to a multiple of the same corner ray. -/
theorem saturationCovectorRay_singular (l e W : ℝ) (n : Fin 3 → ℝ) :
    saturationCovectorRay l e W (W^2+l*e^2) n =
      (l*e*n 0-W*n 1+n 2) • ![l*e,-W,1] := by
  funext j
  fin_cases j <;> simp [saturationCovectorRay] <;> ring

private theorem quadratic_pos_of_controls {a b y : ℝ} (hy : y ∈ Set.Icc a b)
    (f : ℝ → ℝ)
    (he : (b-a)^2*f y = (b-y)^2*f a+
      (b-y)*(y-a)*(4*f ((a+b)/2)-f a-f b)+(y-a)^2*f b)
    (ha : 0 < f a) (hb : 0 < f b) (hm : 0 ≤ 4*f ((a+b)/2)-f a-f b) :
    0 < f y := by
  rcases eq_or_lt_of_le hy.1 with h | h
  · simpa only [← h] using ha
  · apply pos_of_mul_pos_right _ (sq_nonneg (b-a))
    rw [he]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg (sq_nonneg _) ha.le)
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hy.1)) hm))
      (mul_pos (pow_pos (sub_pos.mpr h) 2) hb)

/-- The covector ray for a metric with normalized coupling e and
squared fifth-edge length C. -/
noncomputable def saturationCovectorView (N : NF29 x) (e C : ℝ) (n : Fin 3 → ℝ) : ℝ³ :=
  let l := fourth0143LowerSlope N
  let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  chamberCornerVector x (saturationCovectorRay l e (-d+fourth0143UpperSlope N*e) C n)

/-- The curvature correction to the middle Bernstein control is
parallel to the original upper axial ray. -/
theorem saturationCovector_control_eq (N : NF29 x) (a b C : ℝ) (n : Fin 3 → ℝ) :
    (4 : ℝ) • saturationCovectorView N ((a+b)/2) C n -
        saturationCovectorView N a C n-saturationCovectorView N b C n =
      saturationCovectorView N a C n+saturationCovectorView N b C n -
        ((b-a)^2*fourth0143LowerSlope N*(fourth0143UpperSlope N*n 0+n 1)) •
          fourth0143Slope x (fourth0143UpperSlope N) := by
  simp only [saturationCovectorView,saturationCovectorRay,chamberCornerVector,
    Matrix.cons_val,fourth0143Slope]
  module

/-- A quadratic length boundary in the normalized coupling. -/
def saturationLengthCurve (p : Fin 3 → ℝ) (e : ℝ) : ℝ :=
  p 0+p 1*e+p 2*e^2

private theorem saturationCovector_quadratic (N : NF29 x)
    (n p : Fin 3 → ℝ) (a b e : ℝ) (i : Fin 9) (sign : ℝ) :
    let f := fun y => sign*⟪(s0x_fac29 N.facets).N i,
      saturationCovectorView N y (saturationLengthCurve p y) n⟫
    (b-a)^2*f e = (b-e)^2*f a+
      (b-e)*(e-a)*(4*f ((a+b)/2)-f a-f b)+(e-a)^2*f b := by
  simp only [saturationLengthCurve,saturationCovectorView,saturationCovectorRay,
    chamberCornerVector,Matrix.cons_val,inner_add_right,real_inner_smul_right]
  ring

private theorem quadratic_nonneg_of_controls {a b y : ℝ} (hy : y ∈ Set.Icc a b)
    (f : ℝ → ℝ)
    (he : (b-a)^2*f y = (b-y)^2*f a+
      (b-y)*(y-a)*(4*f ((a+b)/2)-f a-f b)+(y-a)^2*f b)
    (ha : 0 ≤ f a) (hb : 0 ≤ f b) (hm : 0 ≤ 4*f ((a+b)/2)-f a-f b) :
    0 ≤ f y := by
  rcases eq_or_lt_of_le hy.1 with h | h
  · simpa only [← h] using ha
  · apply nonneg_of_mul_nonneg_right _ (pow_pos (sub_pos.mpr (h.trans_le hy.2)) 2)
    rw [he]
    exact add_nonneg
      (add_nonneg (mul_nonneg (sq_nonneg _) ha)
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hy.1)) hm))
      (mul_nonneg (sq_nonneg _) hb)

private theorem saturationCovector_facing_interval (N : NF29 x)
    (up down : Finset (Fin 9)) (n : Fin 3 → ℝ) (a b e : ℝ) (p : Fin 3 → ℝ) (he : e ∈ Set.Icc a b)
    (ha : CellAt (s0x_fac29 N.facets) up down (saturationCovectorView N a (saturationLengthCurve p a) n))
    (hb : CellAt (s0x_fac29 N.facets) up down (saturationCovectorView N b (saturationLengthCurve p b) n))
    (hm : CellLe (s0x_fac29 N.facets) up down
      ((4 : ℝ) • saturationCovectorView N ((a+b)/2) (saturationLengthCurve p ((a+b)/2)) n -
        saturationCovectorView N a (saturationLengthCurve p a) n-saturationCovectorView N b (saturationLengthCurve p b) n)) :
    CellAt (s0x_fac29 N.facets) up down (saturationCovectorView N e (saturationLengthCurve p e) n) := by
  let F := s0x_fac29 N.facets
  let v := fun y => saturationCovectorView N y (saturationLengthCurve p y) n
  have h := saturationCovector_quadratic N n p a b e
  constructor <;> intro i hi
  · have hm' := hm.1 i hi
    simp only [inner_sub_right,real_inner_smul_right] at hm'
    exact quadratic_pos_of_controls he (fun y => ⟪F.N i,v y⟫)
      (by simpa only [one_mul] using h i 1) (ha.1 i hi) (hb.1 i hi) hm'
  · have hm' := hm.2 i hi
    simp only [inner_sub_right,real_inner_smul_right] at hm'
    apply neg_pos.mp
    exact quadratic_pos_of_controls he (fun y => -⟪F.N i,v y⟫)
      (by simpa only [neg_one_mul] using h i (-1))
      (neg_pos.mpr (ha.2 i hi)) (neg_pos.mpr (hb.2 i hi)) (by linarith only [hm'])

private theorem saturationCovector_facing_closed_interval (N : NF29 x)
    (up down : Finset (Fin 9)) (n : Fin 3 → ℝ) (a b e : ℝ) (p : Fin 3 → ℝ) (he : e ∈ Set.Icc a b)
    (ha : CellLe (s0x_fac29 N.facets) up down (saturationCovectorView N a (saturationLengthCurve p a) n))
    (hb : CellLe (s0x_fac29 N.facets) up down (saturationCovectorView N b (saturationLengthCurve p b) n))
    (hm : CellLe (s0x_fac29 N.facets) up down
      ((4 : ℝ) • saturationCovectorView N ((a+b)/2) (saturationLengthCurve p ((a+b)/2)) n -
        saturationCovectorView N a (saturationLengthCurve p a) n-saturationCovectorView N b (saturationLengthCurve p b) n)) :
    CellLe (s0x_fac29 N.facets) up down (saturationCovectorView N e (saturationLengthCurve p e) n) := by
  let F := s0x_fac29 N.facets
  let v := fun y => saturationCovectorView N y (saturationLengthCurve p y) n
  have h := saturationCovector_quadratic N n p a b e
  constructor <;> intro i hi
  · have hm' := hm.1 i hi
    simp only [inner_sub_right,real_inner_smul_right] at hm'
    exact quadratic_nonneg_of_controls he (fun y => ⟪F.N i,v y⟫)
      (by simpa only [one_mul] using h i 1) (ha.1 i hi) (hb.1 i hi) hm'
  · have hm' := hm.2 i hi
    simp only [inner_sub_right,real_inner_smul_right] at hm'
    apply neg_nonneg.mp
    exact quadratic_nonneg_of_controls he (fun y => -⟪F.N i,v y⟫)
      (by simpa only [neg_one_mul] using h i (-1))
      (neg_nonneg.mpr (ha.2 i hi)) (neg_nonneg.mpr (hb.2 i hi)) (by linarith only [hm'])

open Chamber234Cert in
/-- Fixed covector depth tests on a pentagon, with silhouette
signs checked at the two length endpoints. -/
def ChamberSaturationCovector (N : NF29 x) (cycle : ZMod 5 → Fin 7)
    (up down : Finset (Fin 9)) (eLo eHi : ℝ) (a b : Fin 3 → ℝ) : Prop :=
  ∃ n : Fin 3 → ℝ,
    CellLe (s0x_fac29 N.facets) up down (saturationCovectorView N eLo (saturationLengthCurve a eLo) n) ∧
    CellLe (s0x_fac29 N.facets) up down (saturationCovectorView N eHi (saturationLengthCurve a eHi) n) ∧
    CellLe (s0x_fac29 N.facets) up down
      ((4 : ℝ) • saturationCovectorView N ((eLo+eHi)/2) (saturationLengthCurve a ((eLo+eHi)/2)) n -
        saturationCovectorView N eLo (saturationLengthCurve a eLo) n -
        saturationCovectorView N eHi (saturationLengthCurve a eHi) n) ∧
    CellAt (s0x_fac29 N.facets) up down (saturationCovectorView N eLo (saturationLengthCurve b eLo) n) ∧
    CellAt (s0x_fac29 N.facets) up down (saturationCovectorView N eHi (saturationLengthCurve b eHi) n) ∧
    CellLe (s0x_fac29 N.facets) up down
      ((4 : ℝ) • saturationCovectorView N ((eLo+eHi)/2) (saturationLengthCurve b ((eLo+eHi)/2)) n -
        saturationCovectorView N eLo (saturationLengthCurve b eLo) n -
        saturationCovectorView N eHi (saturationLengthCurve b eHi) n) ∧
      ∀ i flip, ¬ FifthAlternates (fun j => ∑ k, scaledEdge N (cycle j) 6 k*n k) i flip

def saturationCovector01465Cycle : ZMod 5 → Fin 7 := ![0,1,4,6,5]
def saturationCovector02465Cycle : ZMod 5 → Fin 7 := ![0,2,4,6,5]

/-- The coupling strip between two quadratic length boundaries. -/
def SaturationCovectorMetricBand (N : NF29 x) (eLo eHi : ℝ) (a b : Fin 3 → ℝ) : Prop :=
  let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  e ∈ Set.Icc eLo eHi ∧
    ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫ ∈
      Set.Ioc (saturationLengthCurve a e) (saturationLengthCurve b e)

def ChamberSaturationCovectorCover (N : NF29 x) : Prop :=
  ∃ (eLo eHi : ℝ) (a b : Fin 3 → ℝ), SaturationCovectorMetricBand N eLo eHi a b ∧
    (ChamberSaturationCovector N saturationCovector01465Cycle {0,2,3,4,6,7,8} {1,5} eLo eHi a b ∨
      ChamberSaturationCovector N saturationCovector02465Cycle {2,3,6,7,8} {0,1,4,5} eLo eHi a b)

/-- The component of edge 56 normal to facet 346 gives strictness
in the Schur complement of the orthogonal 34 block. -/
private theorem saturation_schur_pos (N : NF29 x) (l e W C : ℝ)
    (hA : ⟪x 3-x 6,x 4-x 6⟫ = 0)
    (hBU : ⟪x 4-x 6,x 4-x 6⟫ = l*⟪x 3-x 6,x 3-x 6⟫)
    (huf : ⟪x 3-x 6,x 5-x 6⟫ = -e*⟪x 4-x 6,x 4-x 6⟫)
    (hfv : ⟪x 5-x 6,x 4-x 6⟫ = W*⟪x 4-x 6,x 4-x 6⟫)
    (hCf : C*⟪x 4-x 6,x 4-x 6⟫ = ⟪x 5-x 6,x 5-x 6⟫) :
    W^2+l*e^2 < C := by
  let F := s0x_fac29 N.facets
  let u := x 3-x 6
  let v := x 4-x 6
  let f := x 5-x 6
  let B := ⟪v,v⟫
  let g := f+(l*e) • u-W • v
  have hnu : ⟪F.N 7,u⟫ = 0 := by
    dsimp [u]
    rw [← F.hN,F.zero 7 3 (by decide),F.zero 7 6 (by decide),sub_self]
  have hnv : ⟪F.N 7,v⟫ = 0 := by
    dsimp [v]
    rw [← F.hN,F.zero 7 4 (by decide),F.zero 7 6 (by decide),sub_self]
  have hnf : ⟪F.N 7,f⟫ < 0 := by
    dsimp [f]
    rw [← F.hN,F.zero 7 6 (by decide),sub_zero]
    exact F.neg 7 5 (by decide)
  have hg : g ≠ 0 := by
    intro hz
    have eq := congrArg (fun y : ℝ³ => ⟪F.N 7,y⟫) hz
    simp only [g,inner_sub_right,inner_add_right,real_inner_smul_right,
      hnu,hnv,mul_zero,add_zero,sub_zero,inner_zero_right] at eq
    exact hnf.ne eq
  have hpos := real_inner_self_pos.mpr hg
  change ⟪u,v⟫ = 0 at hA
  change B = l*⟪u,u⟫ at hBU
  change ⟪u,f⟫ = -e*B at huf
  change ⟪f,v⟫ = W*B at hfv
  change C*B = ⟪f,f⟫ at hCf
  have hvu : ⟪v,u⟫ = 0 := by rw [real_inner_comm]; exact hA
  have hfu : ⟪f,u⟫ = -e*B := by rw [real_inner_comm]; exact huf
  have hvf : ⟪v,f⟫ = W*B := by rw [real_inner_comm]; exact hfv
  have heq : ⟪g,g⟫ = (C-W^2-l*e^2)*B := by
    simp only [g,inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,hA,hvu,huf,hfu,hfv,hvf,← hCf,mul_zero,
      add_zero,sub_zero]
    change _ = (C-W^2-l*e^2)*B
    linear_combination -(l*e^2)*hBU
  have hB : 0 < B := real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
  rw [heq] at hpos
  have hh := pos_of_mul_pos_left hpos hB.le
  linarith only [hh]

/-- At fixed shape and mixed Gram entries, the three weak 0153 depth rows
leave a closed interval in the fifth diagonal. Its intersection with the
positive-definite half-line is decided by the two endpoints. -/
theorem fifth0153_joint_failure_iff (s t h S D p E W floor : ℝ)
    (hs : s < 1) (hp : 0 < p) (hpt : p < t) :
    let L := (-(S*(h-1)*E + D*W))/p
    let U := min ((S*h*E + (D-s)*W)/(t-p)) (-s*W/(1-s))
    (∃ C, floor < C ∧ 0 ≤ S*h*E + (D-s)*W + (p-t)*C ∧
      0 ≤ S*(h-1)*E + D*W + p*C ∧ 0 ≤ -s*W + (s-1)*C) ↔
    floor < U ∧ L ≤ U := by
  intro L U
  have h₁ (C : ℝ) : (0 ≤ S*h*E + (D-s)*W + (p-t)*C) ↔
      C ≤ (S*h*E + (D-s)*W)/(t-p) := by
    rw [le_div_iff₀ (sub_pos.mpr hpt)]
    constructor <;> intro H <;> linarith only [H]
  have h₂ (C : ℝ) : (0 ≤ S*(h-1)*E + D*W + p*C) ↔ L ≤ C := by
    dsimp only [L]
    rw [div_le_iff₀ hp]
    constructor <;> intro H <;> linarith only [H]
  have h₃ (C : ℝ) : (0 ≤ -s*W + (s-1)*C) ↔ C ≤ -s*W/(1-s) := by
    rw [le_div_iff₀ (sub_pos.mpr hs)]
    constructor <;> intro H <;> linarith only [H]
  constructor
  · rintro ⟨C, hf, h01, h03, h51⟩
    have hCU : C ≤ U := le_min ((h₁ C).mp h01) ((h₃ C).mp h51)
    exact ⟨hf.trans_le hCU, ((h₂ C).mp h03).trans hCU⟩
  · rintro ⟨hf, hLU⟩
    exact ⟨U, hf, (h₁ U).mpr (min_le_left _ _), (h₂ U).mpr hLU,
      (h₃ U).mpr (min_le_right _ _)⟩

/-- Factoring the endpoint comparison removes both denominators and the common
positive factor `s+t-1`. -/
theorem saturation_upper_51_le_upper_01_iff
    (a b h s t e W : ℝ) (hst : 1 < s+t) (hs : s < 1)
    (hp : NF29.P0_sp a b h s t < t) :
    let D := NF29.D035_sp a b h s t
    let p := NF29.P0_sp a b h s t
    (-s*W/(1-s)) ≤ (-(s+t-1)*h*e+(D-s)*W)/(t-p) ↔
      (1-s)*h*e ≤ ((a+s*h)*W) := by
  intro D p
  have hs' : 0 < 1-s := sub_pos.mpr hs
  have hp' : 0 < t-p := sub_pos.mpr hp
  rw [le_div_iff₀ hp']
  rw [div_mul_eq_mul_div, div_le_iff₀ hs']
  have hfactor :
      (-(s+t-1)*h*e+(D-s)*W)*(1-s)-(-s*W)*(t-p) =
        (s+t-1)*((a+s*h)*W-(1-s)*h*e) := by
    dsimp [D,p,NF29.D035_sp,NF29.P0_sp]
    ring
  rw [← sub_nonneg, hfactor, mul_nonneg_iff_of_pos_left (sub_pos.mpr hst), sub_nonneg]

/-- Eliminating the fifth diagonal from the 01 and 03 rows yields one
linear upper bound on coupling, independent of the edge scale. -/
theorem saturation_lower_03_le_upper_01_iff
    (a b h s t e W : ℝ) (hst : 1 < s+t)
    (hp0 : 0 < NF29.P0_sp a b h s t)
    (hp : NF29.P0_sp a b h s t < t) :
    let D := NF29.D035_sp a b h s t
    let p := NF29.P0_sp a b h s t
    ((s+t-1)*(h-1)*e-D*W)/p ≤ (-(s+t-1)*h*e+(D-s)*W)/(t-p) ↔
      (t*(h-1)+p)*e ≤ (s*b-t*a)*(-W) := by
  intro D p
  rw [le_div_iff₀ (sub_pos.mpr hp), div_mul_eq_mul_div, div_le_iff₀ hp0]
  have hfactor :
      (-(s+t-1)*h*e+(D-s)*W)*p-((s+t-1)*(h-1)*e-D*W)*(t-p) =
        (s+t-1)*((s*b-t*a)*(-W)-(t*(h-1)+p)*e) := by
    dsimp [D,p,NF29.D035_sp,NF29.P0_sp]
    ring
  rw [← sub_nonneg, hfactor, mul_nonneg_iff_of_pos_left (sub_pos.mpr hst), sub_nonneg]

/-- The 51 row and the 03 row yield the second linear coupling bound. -/
theorem saturation_lower_03_le_upper_51_iff
    (a b h s t e W : ℝ) (hst : 1 < s+t) (hs : s < 1)
    (hp0 : 0 < NF29.P0_sp a b h s t) :
    let D := NF29.D035_sp a b h s t
    let p := NF29.P0_sp a b h s t
    ((s+t-1)*(h-1)*e-D*W)/p ≤ -s*W/(1-s) ↔
      (1-s)*(h-1)*e ≤ (-a-s*(h-1))*(-W) := by
  intro D p
  rw [le_div_iff₀ (sub_pos.mpr hs), div_mul_eq_mul_div, div_le_iff₀ hp0]
  have hfactor :
      -s*W*p-((s+t-1)*(h-1)*e-D*W)*(1-s) =
        (s+t-1)*((-a-s*(h-1))*(-W)-(1-s)*(h-1)*e) := by
    dsimp [D,p,NF29.D035_sp,NF29.P0_sp]
    ring
  rw [← sub_nonneg, hfactor, mul_nonneg_iff_of_pos_left (sub_pos.mpr hst), sub_nonneg]

/-- The 01/51 roof switch lies strictly below the coupling cap from 01.
The cap from 51 is strictly weaker. Here coupling is measured as
`e / (-W)`, so both thresholds are shape quantities. -/
theorem saturation_coupling_threshold_order (a b h s t : ℝ)
    (ha : a < 0) (hh : 1 < h) (hs : s < 1)
    (hp0 : 0 < NF29.P0_sp a b h s t) (hp : NF29.P0_sp a b h s t < t)
    (ht : 0 < t) :
    let K := t*(h-1)+NF29.P0_sp a b h s t
    let F := s*b-t*a
    (-(a+s*h)/((1-s)*h)) < F/K ∧
      F/K < (-a-s*(h-1))/((1-s)*(h-1)) := by
  intro K F
  have hK : 0 < K := add_pos (mul_pos ht (sub_pos.mpr hh)) hp0
  have hh0 : 0 < h := zero_lt_one.trans hh
  have hs' := sub_pos.mpr hs
  constructor
  · rw [div_lt_div_iff₀ (mul_pos hs' hh0) hK]
    have he : F*((1-s)*h)-(-(a+s*h))*K = -a*(t-NF29.P0_sp a b h s t) := by
      dsimp [F,K,NF29.P0_sp]
      ring
    rw [← sub_pos, he]
    exact mul_pos (neg_pos.mpr ha) (sub_pos.mpr hp)
  · rw [div_lt_div_iff₀ hK (mul_pos hs' (sub_pos.mpr hh))]
    have he : (-a-s*(h-1))*K-F*((1-s)*(h-1)) = -a*NF29.P0_sp a b h s t := by
      dsimp [F,K,NF29.P0_sp]
      ring
    rw [← sub_pos, he]
    exact mul_pos (neg_pos.mpr ha) hp0

/-- One coupling cap suffices for the lower depth endpoint to lie below
both roofs. The strict Schur comparisons still apply. -/
theorem saturation_lower_le_joint_upper_iff (a b h s t e W : ℝ)
    (ha : a < 0) (hh : 1 < h) (hst : 1 < s+t) (hs : s < 1)
    (hp0 : 0 < NF29.P0_sp a b h s t) (hp : NF29.P0_sp a b h s t < t)
    (ht : 0 < t) (hW : W < 0) :
    let D := NF29.D035_sp a b h s t
    let p := NF29.P0_sp a b h s t
    ((s+t-1)*(h-1)*e-D*W)/p ≤
      min ((-(s+t-1)*h*e+(D-s)*W)/(t-p)) (-s*W/(1-s)) ↔
      (t*(h-1)+p)*e ≤ (s*b-t*a)*(-W) := by
  intro D p
  have h01 := saturation_lower_03_le_upper_01_iff a b h s t e W hst hp0 hp
  have h51 := saturation_lower_03_le_upper_51_iff a b h s t e W hst hs hp0
  dsimp only at h01 h51
  dsimp only [D,p]
  rw [le_min_iff, h01, h51]
  refine ⟨And.left, fun H => ⟨H, ?_⟩⟩
  have hK : 0 < t*(h-1)+p := add_pos (mul_pos ht (sub_pos.mpr hh)) hp0
  have hd : 0 < (1-s)*(h-1) := mul_pos (sub_pos.mpr hs) (sub_pos.mpr hh)
  have hz : e/(-W) ≤ (s*b-t*a)/(t*(h-1)+p) := by
    rw [div_le_div_iff₀ (neg_pos.mpr hW) hK]
    simpa only [mul_comm] using H
  have hlim := (saturation_coupling_threshold_order a b h s t ha hh hs hp0 hp ht).2
  have he := (div_le_div_iff₀ (neg_pos.mpr hW) hd).mp (hz.trans hlim.le)
  simpa only [mul_comm] using he

/-- At the linear coupling cap, the 01 upper endpoint equals the
Schur floor. The strict Schur condition therefore excludes the cap. -/
theorem saturation_strict_coupling_cap (a b h s t l r d e W : ℝ)
    (hK : 0 < t*(h-1)+NF29.P0_sp a b h s t)
    (hp : NF29.P0_sp a b h s t < t)
    (hKd : (t*(h-1)+NF29.P0_sp a b h s t)*d = (1-t)*(-a)-s*b)
    (hr : (t*(h-1)+NF29.P0_sp a b h s t)*(r-l) = l*b)
    (hW : W = -d+r*e)
    (hc : (t*(h-1)+NF29.P0_sp a b h s t)*e ≤ (s*b-t*a)*(-W))
    (hf : W^2+l*e^2 < (-(s+t-1)*h*e+(NF29.D035_sp a b h s t-s)*W)/
      (t-NF29.P0_sp a b h s t)) :
    (t*(h-1)+NF29.P0_sp a b h s t)*e < (s*b-t*a)*(-W) := by
  let p := NF29.P0_sp a b h s t
  let D := NF29.D035_sp a b h s t
  let K := t*(h-1)+p
  let F := s*b-t*a
  let X := (1-t)*(-a)-s*b
  let S := s+t-1
  change 0 < K at hK
  change p < t at hp
  change K*d = X at hKd
  change K*(r-l) = l*b at hr
  change K*e ≤ F*(-W) at hc
  change K*e < F*(-W)
  change W^2+l*e^2 < (-S*h*e+(D-s)*W)/(t-p) at hf
  rcases hc.lt_or_eq with hc | hc
  · exact hc
  have hF : F = K+b := by dsimp [F,K,p,NF29.P0_sp]; ring
  have hr' : K*r = l*F := by rw [hF]; linear_combination hr
  have hel : l*e = r*(-W) := by
    apply mul_left_cancel₀ hK.ne'
    linear_combination l*hc+W*hr'
  have hfloor : W^2+l*e^2 = (-W)*d := by
    linear_combination e*hel+W*hW
  have hid : (s-D)*K-S*h*F = (t-p)*X := by
    dsimp [S,D,K,F,X,p,NF29.D035_sp,NF29.P0_sp]
    ring
  have hroof : -S*h*e+(D-s)*W = (-W)*d*(t-p) := by
    apply mul_left_cancel₀ hK.ne'
    linear_combination -S*h*hc-W*hid+W*(t-p)*hKd
  rw [lt_div_iff₀ (sub_pos.mpr hp), hfloor, hroof] at hf
  exact (lt_irrefl _ hf).elim

/-- At saturation, the Schur floor and the three weak depth rows admit
a fifth diagonal exactly below the strict linear coupling cap. -/
theorem saturation_projected_coupling_iff (a b h s t l r d e W : ℝ)
    (ha : a < 0) (hb : 0 < b) (hh : 1 < h) (hs : s < 1) (ht : 0 < t)
    (hst : 1 < s+t) (hp0 : 0 < NF29.P0_sp a b h s t) (hp : NF29.P0_sp a b h s t < t)
    (hl : 0 ≤ l) (he : 0 ≤ e) (hWneg : W < 0)
    (hKd : (t*(h-1)+NF29.P0_sp a b h s t)*d = (1-t)*(-a)-s*b)
    (hr : (t*(h-1)+NF29.P0_sp a b h s t)*(r-l) = l*b)
    (hW : W = -d+r*e) :
    let p := NF29.P0_sp a b h s t
    let D := NF29.D035_sp a b h s t
    let L := ((s+t-1)*(h-1)*e-D*W)/p
    let U := min ((-(s+t-1)*h*e+(D-s)*W)/(t-p)) (-s*W/(1-s))
    (∃ C, W^2+l*e^2 < C ∧ L ≤ C ∧ C ≤ U) ↔
      (t*(h-1)+p)*e < (s*b-t*a)*(-W) := by
  intro p D L U
  let K := t*(h-1)+p
  let F := s*b-t*a
  let X := (1-t)*(-a)-s*b
  let S := s+t-1
  have hK : 0 < K := add_pos (mul_pos ht (sub_pos.mpr hh)) hp0
  have hS : 0 < S := sub_pos.mpr hst
  have hth : 0 < t-p := sub_pos.mpr hp
  have hs' : 0 < 1-s := sub_pos.mpr hs
  have hLU := saturation_lower_le_joint_upper_iff a b h s t e W ha hh hst hs hp0 hp ht hWneg
  change (L ≤ U) ↔ K*e ≤ F*(-W) at hLU
  constructor
  · rintro ⟨C,hfloor,hL,hU⟩
    exact saturation_strict_coupling_cap a b h s t l r d e W hK hp hKd hr hW
      (hLU.mp (hL.trans hU)) (hfloor.trans_le (hU.trans (min_le_left _ _)))
  · intro hcut
    change K*e < F*(-W) at hcut
    have hF : F = K+b := by dsimp [F,K,p,NF29.P0_sp]; ring
    have hr' : K*r = l*F := by rw [hF]; linear_combination hr
    have hel : l*e ≤ r*(-W) := by
      apply le_of_mul_le_mul_left _ hK
      nlinarith only [mul_le_mul_of_nonneg_left hcut.le hl, congrArg (fun y => y*W) hr']
    have he0 : W^2+l*e^2 ≤ (-W)*d := by
      nlinarith only [mul_le_mul_of_nonneg_left hel he, congrArg (fun y => y*W) hW]
    have hid : (s-D)*K-S*h*F = (t-p)*X := by
      dsimp [S,D,K,F,X,p,NF29.D035_sp,NF29.P0_sp]
      ring
    have h01 : (-W)*d < (-S*h*e+(D-s)*W)/(t-p) := by
      apply (lt_div_iff₀ hth).2
      apply lt_of_mul_lt_mul_left _ hK.le
      nlinarith only [mul_lt_mul_of_pos_left hcut (mul_pos hS (zero_lt_one.trans hh)),
        congrArg (fun y => y*W) hid, congrArg (fun y => y*(t-p)*W) hKd]
    have hdt : d < (1-t)/t := by
      apply (lt_div_iff₀ ht).2
      apply lt_of_mul_lt_mul_left _ hK.le
      have hid' : (1-t)*K-t*X = S*b := by
        dsimp [K,X,S,p,NF29.P0_sp]
        ring
      linarith only [hid', congrArg (t*·) hKd, mul_pos hS hb]
    have hds : d < s/(1-s) := hdt.trans
      ((div_lt_div_iff₀ ht hs').2 (by nlinarith only [hst]))
    have h51 : (-W)*d < -s*W/(1-s) := by
      apply (lt_div_iff₀ hs').2
      nlinarith only [mul_lt_mul_of_pos_left ((lt_div_iff₀ hs').mp hds) (neg_pos.mpr hWneg)]
    exact ⟨U, he0.trans_lt (lt_min h01 h51), hLU.mpr hcut.le, le_rfl⟩

/-- The depth endpoints and the Schur floor are displacements from the
same affine section. The unused coupling bounds all three displacements. -/
theorem saturation_length_section (a b h s t l r d e W : ℝ)
    (hK : t*(h-1)+NF29.P0_sp a b h s t ≠ 0)
    (hp : NF29.P0_sp a b h s t ≠ 0)
    (hpt : t-NF29.P0_sp a b h s t ≠ 0)
    (hKd : (t*(h-1)+NF29.P0_sp a b h s t)*d = (1-t)*(-a)-s*b)
    (hr : (t*(h-1)+NF29.P0_sp a b h s t)*(r-l) = l*b)
    (hW : W = -d+r*e) :
    let p := NF29.P0_sp a b h s t
    let D := NF29.D035_sp a b h s t
    let S := s+t-1
    let K := t*(h-1)+p
    let δ := (s*b-t*a)*(-W)/K-e
    W^2+l*e^2 = (-W)*d-l*e*δ ∧
    (S*(h-1)*e-D*W)/p = (-W)*d-(S*(h-1)/p)*δ ∧
    (-S*h*e+(D-s)*W)/(t-p) = (-W)*d+(S*h/(t-p))*δ := by
  intro p D S K δ
  let F := s*b-t*a
  let X := (1-t)*(-a)-s*b
  change K ≠ 0 at hK
  change p ≠ 0 at hp
  change t-p ≠ 0 at hpt
  change K*d = X at hKd
  change K*(r-l) = l*b at hr
  have hF : F = K+b := by dsimp [F,K,p,NF29.P0_sp]; ring
  have hr' : K*r = l*F := by rw [hF]; linear_combination hr
  have hδ : K*(δ+e) = F*(-W) := by
    dsimp only [δ,F]
    field_simp [hK]; ring
  have hid : (s-D)*K-S*h*F = (t-p)*X := by
    dsimp [S,D,K,F,X,p,NF29.D035_sp,NF29.P0_sp]
    ring
  have hid' : D*K+S*(h-1)*F = p*X := by
    dsimp [S,D,K,F,X,p,NF29.D035_sp,NF29.P0_sp]
    ring
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ hK
    linear_combination l*e*hδ+W*e*hr'+K*W*hW
  · apply (div_eq_iff hp).2
    have hm : S*(h-1)/p*p = S*(h-1) := div_mul_cancel₀ _ hp
    rw [sub_mul ((-W)*d) ((S*(h-1)/p)*δ) p, mul_right_comm (S*(h-1)/p) δ p, hm]
    apply mul_left_cancel₀ hK
    linear_combination S*(h-1)*hδ-W*hid'+W*p*hKd
  · apply (div_eq_iff hpt).2
    have hm : S*h/(t-p)*(t-p) = S*h := div_mul_cancel₀ _ hpt
    rw [add_mul, mul_right_comm (S*h/(t-p)) δ (t-p), hm]
    apply mul_left_cancel₀ hK
    linear_combination -S*h*hδ-W*hid+W*(t-p)*hKd

/-- The two endpoint selectors are independent scalar comparisons. Ties
choose the Schur floor on the lower side and the 51 line on the upper side. -/
theorem saturation_joint_endpoint_choices (a b h s t l r d e W : ℝ)
    (hK : 0 < t*(h-1)+NF29.P0_sp a b h s t)
    (hp : 0 < NF29.P0_sp a b h s t)
    (hpt : NF29.P0_sp a b h s t < t)
    (hst : 1 < s+t) (hs : s < 1)
    (hKd : (t*(h-1)+NF29.P0_sp a b h s t)*d = (1-t)*(-a)-s*b)
    (hr : (t*(h-1)+NF29.P0_sp a b h s t)*(r-l) = l*b)
    (hW : W = -d+r*e)
    (hcut : (t*(h-1)+NF29.P0_sp a b h s t)*e < (s*b-t*a)*(-W)) :
    let p := NF29.P0_sp a b h s t
    let D := NF29.D035_sp a b h s t
    let S := s+t-1
    let floor := W^2+l*e^2
    let lower := (S*(h-1)*e-D*W)/p
    let u01 := (-S*h*e+(D-s)*W)/(t-p)
    let u51 := -s*W/(1-s)
    (max floor lower, min u01 u51) =
      (if l*e ≤ S*(h-1)/p then floor else lower,
       if (1-s)*h*e ≤ (a+s*h)*W then u51 else u01) := by
  intro p D S floor lower u01 u51
  let δ := (s*b-t*a)*(-W)/(t*(h-1)+p)-e
  have hd : 0 < δ := sub_pos.mpr ((lt_div_iff₀ hK).2 (by simpa only [mul_comm] using hcut))
  obtain ⟨hf,hl,_⟩ := saturation_length_section a b h s t l r d e W hK.ne' hp.ne'
    (sub_pos.mpr hpt).ne' hKd hr hW
  change floor = (-W)*d-l*e*δ at hf
  change lower = (-W)*d-(S*(h-1)/p)*δ at hl
  have hlow : lower ≤ floor ↔ l*e ≤ S*(h-1)/p := by
    rw [hf,hl, sub_le_sub_iff_left, mul_le_mul_iff_of_pos_right hd]
  have hu : u51 ≤ u01 ↔ (1-s)*h*e ≤ (a+s*h)*W :=
    saturation_upper_51_le_upper_01_iff a b h s t e W hst hs hpt
  congr 1
  · split_ifs with h
    · exact max_eq_left (hlow.mpr h)
    · exact max_eq_right (le_of_not_ge (mt hlow.mp h))
  · split_ifs with h
    · exact min_eq_right (hu.mpr h)
    · exact min_eq_left (le_of_not_ge (mt hu.mp h))

/-- The normalized fifth-edge length lies between the strict
positive-definite parabola and the fifth-edge depth line. -/
def SaturationCovectorMetricDomain (N : NF29 x) : Prop :=
  let l := fourth0143LowerSlope N
  let r := fourth0143UpperSlope N
  let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let B := ⟪x 4-x 6,x 4-x 6⟫
  let e := -⟪x 3-x 6,x 5-x 6⟫/B
  let C := ⟪x 5-x 6,x 5-x 6⟫/B
  let W := -d+r*e
  let S := N.s+N.t-1
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let U := min ((-S*N.h0*e + (D-N.s)*W)/(N.t-p)) (-N.s*W/(1-N.s))
  0 ≤ e ∧ W^2+l*e^2 < C ∧ (1-N.s)*C ≤ N.s*(d-r*e) ∧
    r*e < d ∧
    K*e < (N.s*N.b0-N.t*N.a0)*(-W) ∧
    C ∈ Set.Icc ((S*(N.h0-1)*e-D*W)/p) U

theorem Chamber29Remaining.saturationCovector_metric_domain (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0) :
    SaturationCovectorMetricDomain N := by
  let l := fourth0143LowerSlope N
  let r := fourth0143UpperSlope N
  let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let X := (1-N.t)*(-N.a0)-N.s*N.b0
  let d := X/K
  let u := x 3-x 6
  let v := x 4-x 6
  let f := x 5-x 6
  let B := ⟪v,v⟫
  let e := -⟪u,f⟫/B
  let C := ⟪f,f⟫/B
  let W := -d+r*e
  have hlr := fourth0143_lowerSlope_lt_upperSlope N hf
  obtain ⟨h1,h3,h4⟩ := (fourth0143_le_upperSlope_iff N hf r hlr.le).mp le_rfl
  obtain ⟨hA,hBU,_,hW,_,_,hE,hF,hcap⟩ :=
    h.lowP0_axial_saturation N hc hs hp hf r hlr.le h1 h3 h4 he
  change K*(⟪f,v⟫+r*⟪u,f⟫) = -X*B at hW
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hK : 0 < K := add_pos (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20)))
    (fourth0143_P0_pos N h.1.2.1)
  have hB : 0 < B := real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
  have huf : ⟪u,f⟫ = -e*B := by
    dsimp only [e]
    field_simp [hB.ne']
  have hKd : K*d = X := by dsimp only [d]; field_simp [hK.ne']
  have hfv : ⟪f,v⟫ = W*B := by
    rw [huf] at hW
    apply mul_left_cancel₀ hK.ne'
    dsimp only [W]
    linear_combination hW+B*hKd
  have hCf : C*B = ⟪f,f⟫ := div_mul_cancel₀ _ hB.ne'
  have hlow := saturation_schur_pos N l e W C hA hBU huf hfv hCf
  change K*(N.s*r*(-⟪u,f⟫)+(1-N.s)*⟪f,f⟫) ≤ N.s*X*B at hcap
  rw [huf,← hCf,← hKd] at hcap
  have hupper : (1-N.s)*C ≤ N.s*(d-r*e) := by
    apply le_of_mul_le_mul_right _ (mul_pos hK hB)
    nlinarith only [hcap]
  have hCpos : 0 < C := div_pos hF hB
  have hde : r*e < d := by
    exact sub_pos.mp (pos_of_mul_pos_right
      ((mul_pos (sub_pos.mpr hs) hCpos).trans_le hupper) N.hs.le)
  let S := N.s+N.t-1
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  have hS : 0 < S := sub_pos.mpr N.hst
  obtain ⟨hk,_,_,_,_,_,_,_,_,_,_,_,h0153,_⟩ := h
  obtain ⟨h01,h03,h51⟩ := (h0153 hk.1 hc).1
  have v01 : S • (x 0-x 1) = (S*N.h0) • u+(D-N.s) • v+(p-N.t) • f := by
    dsimp [S,D,p,u,v,f,NF29.D035_sp,NF29.P0_sp]
    nf29_vec N
  have v03 : S • (x 0-x 3) = (S*(N.h0-1)) • u+D • v+p • f := by
    dsimp [S,D,p,u,v,f,NF29.D035_sp,NF29.P0_sp]
    nf29_vec N
  have e01 := congrArg (fun y : ℝ³ => ⟪y,f⟫) v01
  have e03 := congrArg (fun y : ℝ³ => ⟪y,f⟫) v03
  simp only [inner_sub_left,inner_add_left,real_inner_smul_left,
    show ⟪v,f⟫ = ⟪f,v⟫ from real_inner_comm _ _,huf,hfv,← hCf] at e01 e03
  have r01 : 0 ≤ S*N.h0*(-e)+(D-N.s)*W+(p-N.t)*C := by
    apply nonneg_of_mul_nonneg_right _ hB
    change S*(⟪x 0,f⟫-⟪x 1,f⟫) = _ at e01
    nlinarith only [e01,mul_nonneg hS.le (sub_nonneg.mpr h01)]
  have r03 : 0 ≤ S*(N.h0-1)*(-e)+D*W+p*C := by
    apply nonneg_of_mul_nonneg_right _ hB
    change S*(⟪x 0,f⟫-⟪x 3,f⟫) = _ at e03
    nlinarith only [e03,mul_nonneg hS.le (sub_nonneg.mpr h03)]
  have r51 : 0 ≤ -N.s*W+(N.s-1)*C := by
    dsimp only [W]
    linarith only [hupper]
  have hLC : (S*(N.h0-1)*e-D*W)/p ≤ C := by
    apply (div_le_iff₀ (fourth0143_P0_pos N hk.2.1)).mpr
    linarith only [r03]
  have hC01 : C ≤ (-S*N.h0*e+(D-N.s)*W)/(N.t-p) := by
    apply (le_div_iff₀ (sub_pos.mpr hp)).mpr
    linarith only [r01]
  have hC51 : C ≤ -N.s*W/(1-N.s) := by
    apply (le_div_iff₀ (sub_pos.mpr hs)).mpr
    linarith only [r51]
  have hWneg : W < 0 := by dsimp only [W]; linarith only [hde]
  have hl : 0 ≤ l := by
    apply nonneg_of_mul_nonneg_right _ (real_inner_self_pos.mpr
      (sub_ne_zero.mpr (N.inj.ne (show (3 : Fin 7) ≠ 6 by decide))))
    change B = l*⟪u,u⟫ at hBU
    change 0 ≤ ⟪u,u⟫*l
    rw [mul_comm]
    rw [← hBU]
    exact hB.le
  have he0 : 0 ≤ e := div_nonneg hE hB.le
  have hCU := le_min hC01 hC51
  have hcut := (saturation_projected_coupling_iff N.a0 N.b0 N.h0 N.s N.t l r d e W
    N.ha0 hk.2.1 (hh2.trans hh20) hs N.ht N.hst (fourth0143_P0_pos N hk.2.1) hp hl he0
    hWneg hKd he rfl).mp ⟨C,hlow,hLC,hCU⟩
  exact ⟨he0,hlow,hupper,hde,hcut,hLC,hCU⟩

open Chamber234Cert in
private theorem Chamber29Remaining.rupert_of_saturationCovector (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (eLo eHi : ℝ) (a b : Fin 3 → ℝ) (hm : SaturationCovectorMetricBand N eLo eHi a b)
    (cycle : ZMod 5 → Fin 7) (up down : Finset (Fin 9))
    (hinj : Function.Injective cycle) (hcycle : S0xCycUD s0x_S29 cycle up down)
    (hcover : ChamberSaturationCovector N cycle up down eLo eHi a b) :
    IsRupert (univ.image x) := by
  let l := fourth0143LowerSlope N
  let r := fourth0143UpperSlope N
  let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let X := (1-N.t)*(-N.a0)-N.s*N.b0
  let d := X/K
  let u := x 3-x 6
  let v := x 4-x 6
  let f := x 5-x 6
  let B := ⟪v,v⟫
  let e := -⟪u,f⟫/B
  let W := -d+r*e
  let C := ⟪f,f⟫/B
  obtain ⟨hE,hC⟩ := hm
  let alo := saturationLengthCurve a e
  let bhi := saturationLengthCurve b e
  change C ∈ Set.Ioc alo bhi at hC
  obtain ⟨n,haLo,haHi,haMid,hbLo,hbHi,hbMid,hrob⟩ := hcover
  have hfa := saturationCovector_facing_closed_interval N up down n eLo eHi e a hE
    haLo haHi haMid
  have hfb := saturationCovector_facing_interval N up down n eLo eHi e b hE
    hbLo hbHi hbMid
  have hlr := fourth0143_lowerSlope_lt_upperSlope N hf
  obtain ⟨h1,h3,h4⟩ := (fourth0143_le_upperSlope_iff N hf r hlr.le).mp le_rfl
  obtain ⟨hA,hBU,_,hW,_,_,_⟩ := h.lowP0_axial_saturation N hc hs hp hf r hlr.le h1 h3 h4 he
  change ⟪u,v⟫ = 0 at hA
  change B = l*⟪u,u⟫ at hBU
  change K*(⟪f,v⟫+r*⟪u,f⟫) = -X*B at hW
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hK : 0 < K := add_pos (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20)))
    (fourth0143_P0_pos N h.1.2.1)
  have hB : 0 < B := real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
  have huf : ⟪u,f⟫ = -e*B := by
    dsimp only [e]
    field_simp [hB.ne']
  have hfv : ⟪f,v⟫ = W*B := by
    rw [huf] at hW
    apply mul_left_cancel₀ hK.ne'
    have hKd : K*d = X := by dsimp only [d]; field_simp [hK.ne']
    dsimp only [W]
    linear_combination hW+B*hKd
  have hCf : C*B = ⟪f,f⟫ := div_mul_cancel₀ _ hB.ne'
  have hdC := saturation_schur_pos N l e W C hA hBU huf hfv hCf
  let q (c : ℝ) := chamberCornerVector x (saturationCovectorRay l e W c n)
  have qeq (c : ℝ) :
      q c = (l*((c-W^2)*n 0-e*W*n 1+e*n 2)) • u+
        (-l*e*W*n 0+(c-l*e^2)*n 1-W*n 2) • v+
        (l*e*n 0-W*n 1+n 2) • f := rfl
  let M := B*(C-W^2-l*e^2)
  have hqU : ⟪u,q C⟫ = M*n 0 := by
    rw [qeq]
    simp only [inner_add_right,real_inner_smul_right,hA,huf,mul_zero,add_zero]
    dsimp only [M]
    linear_combination -((C-W^2)*n 0-e*W*n 1+e*n 2)*hBU
  have hqV : ⟪v,q C⟫ = M*n 1 := by
    have hvu : ⟪v,u⟫ = 0 := by rw [real_inner_comm]; exact hA
    have hvf : ⟪v,f⟫ = W*B := by rw [real_inner_comm]; exact hfv
    rw [qeq]
    simp only [inner_add_right,real_inner_smul_right,hvu,hvf,mul_zero,zero_add]
    change (-l*e*W*n 0+(C-l*e^2)*n 1-W*n 2)*B+(l*e*n 0-W*n 1+n 2)*(W*B) = _
    dsimp only [M]
    ring
  have hqF : ⟪f,q C⟫ = M*n 2 := by
    have hfu : ⟪f,u⟫ = -e*B := by rw [real_inner_comm]; exact huf
    rw [qeq]
    simp only [inner_add_right,real_inner_smul_right,hfu,hfv,← hCf]
    dsimp only [M]
    ring
  have hdepth (i : Fin 7) :
      (N.s+N.t-1)*⟪x i-x 6,q C⟫ = M*(∑ j, scaledEdge N i 6 j*n j) := by
    rw [← real_inner_smul_left]
    change ⟪NF29.S_sp N.s N.t • (x i-x 6),q C⟫ = _
    rw [← scaledEdge_vec N i 6]
    simp only [chamberCornerVector,inner_add_left,real_inner_smul_left,
      show ⟪x 3-x 6,q C⟫ = M*n 0 from hqU,
      show ⟪x 4-x 6,q C⟫ = M*n 1 from hqV,
      show ⟪x 5-x 6,q C⟫ = M*n 2 from hqF,
      Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change _ = M*(scaledEdge N i 6 0*n 0+
      (scaledEdge N i 6 1*n 1+scaledEdge N i 6 2*n 2))
    ring
  have hfac : CellAt (s0x_fac29 N.facets) up down (q C) := by
    constructor <;> intro i hi
    · exact affine_pos_of_weak_lower hC (fun c => ⟪(s0x_fac29 N.facets).N i,q c⟫)
        (by simp only [qeq,inner_add_right,real_inner_smul_right]; ring)
        (hfa.1 i hi) (hfb.1 i hi)
    · apply neg_pos.mp
      exact affine_pos_of_weak_lower hC (fun c => -⟪(s0x_fac29 N.facets).N i,q c⟫)
        (by simp only [qeq,inner_add_right,real_inner_smul_right]; ring)
        (neg_nonneg.mpr (hfa.2 i hi)) (neg_pos.mpr (hfb.2 i hi))
  have hrow (i j : Fin 7) (hij : ⟪x i,q C⟫ ≤ ⟪x j,q C⟫) :
      (∑ k, scaledEdge N i 6 k*n k) ≤ ∑ k, scaledEdge N j 6 k*n k := by
    have hpos : 0 < M := mul_pos hB (by linarith only [hdC])
    apply le_of_mul_le_mul_left _ hpos
    rw [← hdepth i,← hdepth j,inner_sub_left,inner_sub_left]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hij _) (sub_pos.mpr N.hst).le
  have hr : RobUni (fun i => ⟪x (cycle i),q C⟫) := by
    apply robUni_of_no_fifthAlternates
    intro i flip hi
    exact hrob i flip ⟨hrow _ _ hi.1,hrow _ _ hi.2.1,hrow _ _ hi.2.2.1,hrow _ _ hi.2.2.2⟩
  exact isRupert_of_closedCell (by decide) (s0x_fac29 N.facets) N.inj
    (c := cycle) hinj hcycle hfac hfac.cellLe hr

theorem Chamber29Remaining.rupert_of_saturationCovectorCover (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (hcover : ChamberSaturationCovectorCover N) :
    IsRupert (univ.image x) := by
  obtain ⟨eLo,eHi,a,b,hm,h01465 | h02465⟩ := hcover
  · exact h.rupert_of_saturationCovector N hc hs hp hf he eLo eHi a b hm _ _ _ (by decide) (by decide) h01465
  · exact h.rupert_of_saturationCovector N hc hs hp hf he eLo eHi a b hm _ _ _ (by decide) (by decide) h02465

open Chamber234Cert in
/-- For a fixed ray the normalized depth of a scaled corner edge is affine
in the fifth diagonal. The other mixed entries are fixed by saturation. -/
noncomputable def saturationRayDepth (N : NF29 x) (e W C : ℝ)
    (q : Fin 3 → ℝ) (i : Fin 7) : ℝ :=
  let a := scaledEdge N i 6
  a 0 * (q 0 / fourth0143LowerSlope N - e*q 2) +
    a 1 * (q 1 + W*q 2) + a 2 * (-e*q 0 + W*q 1 + C*q 2)

open Chamber234Cert in
/-- A ray with fixed silhouette can cross the singular end of the metric
interval. For each alternating order, one comparison defeats it throughout
the interval if it is strict at both length endpoints. -/
def SaturationRayBand (N : NF29 x) (cycle : ZMod 5 → Fin 7)
    (up down : Finset (Fin 9)) (e W lo hi : ℝ) : Prop :=
  ∃ q : Fin 3 → ℝ, CellAt (s0x_fac29 N.facets) up down (chamberCornerVector x q) ∧
    ∀ i : Fin 5, ∀ flip : Bool,
      let a := fun j => cycle (fifthPentagonQuartet i (if flip then (![1,0,3,2] : Fin 4 → Fin 4) j else j))
      ∃ (front back : Fin 2), ∀ C ∈ ({lo, hi} : Set ℝ),
      saturationRayDepth N e W C q (a (if front = 0 then 0 else 2)) <
        saturationRayDepth N e W C q (a (if back = 0 then 1 else 3))

/-- The full fifth-diagonal interval at the actual coupling. The
active lower and upper endpoints each have a scalar selector. -/
noncomputable def saturationJointInterval (N : NF29 x) (e : ℝ) : ℝ × ℝ := by
  classical
  let l := fourth0143LowerSlope N
  let r := fourth0143UpperSlope N
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let S := N.s+N.t-1
  let W := -d+r*e
  exact (if l*e ≤ S*(N.h0-1)/p then W^2+l*e^2 else (S*(N.h0-1)*e-D*W)/p,
    if (1-N.s)*N.h0*e ≤ (N.a0+N.s*N.h0)*W then -N.s*W/(1-N.s)
      else (-S*N.h0*e+(D-N.s)*W)/(N.t-p))

/-- The affine midpoint between the common section and the 51 line.
A certificate at this cut can be checked using two fixed-ray bands. -/
noncomputable def saturationJointCut (N : NF29 x) (e : ℝ) : ℝ :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let W := -d+fourth0143UpperSlope N*e
  ((-W)*d-N.s*W/(1-N.s))/2

def SaturationRayMenu (N : NF29 x) (e W lo hi : ℝ) : Prop :=
  SaturationRayBand N saturationCovector01465Cycle {0,2,3,4,6,7,8} {1,5} e W lo hi ∨
    SaturationRayBand N saturationCovector02465Cycle {2,3,6,7,8} {0,1,4,5} e W lo hi

/-- A single ray band or two bands meeting at a shared cut cover the entire
joint length interval at this coupling. Each band can choose its own rim. -/
def ChamberSaturationRayCover (N : NF29 x) : Prop :=
  let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let W := -d+fourth0143UpperSlope N*e
  let I := saturationJointInterval N e
  SaturationRayMenu N e W I.1 I.2 ∨
    ∃ cut, SaturationRayMenu N e W I.1 cut ∧ SaturationRayMenu N e W cut I.2

/-- A cut that stays strictly on the safe side of the 234 facing threshold. -/
noncomputable def saturation234CutFactor (N : NF29 x) : ℝ :=
  let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let H := (1-N.t)*(1-N.a2-N.h2)-N.s*N.b2
  (d+min (N.s/(1-N.s)) (H/N.D234))/2

noncomputable def saturation234Cut (N : NF29 x) (e : ℝ) : ℝ :=
  let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  saturation234CutFactor N*(d-fourth0143UpperSlope N*e)

theorem ChamberSaturationRayCover.of_jointCut (N : NF29 x)
    (h : let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
      let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
      let W := -d+fourth0143UpperSlope N*e
      let I := saturationJointInterval N e
      let cut := max I.1 (min I.2 (saturationJointCut N e))
      SaturationRayMenu N e W I.1 cut ∧ SaturationRayMenu N e W cut I.2) :
    ChamberSaturationRayCover N := by
  exact Or.inr ⟨_,h⟩

open Chamber234Cert in
private theorem Chamber29Remaining.rupert_of_saturationRay (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (cycle : ZMod 5 → Fin 7) (up down : Finset (Fin 9))
    (hinj : Function.Injective cycle) (hcycle : S0xCycUD s0x_S29 cycle up down)
    (lo hi : ℝ)
    (hC : ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫ ∈ Set.Icc lo hi)
    (hcover : let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
      let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
      let W := -d+fourth0143UpperSlope N*e
      SaturationRayBand N cycle up down e W lo hi) :
    IsRupert (univ.image x) := by
  let l := fourth0143LowerSlope N
  let r := fourth0143UpperSlope N
  let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let X := (1-N.t)*(-N.a0)-N.s*N.b0
  let d := X/K
  let u := x 3-x 6
  let v := x 4-x 6
  let f := x 5-x 6
  let B := ⟪v,v⟫
  let e := -⟪u,f⟫/B
  let W := -d+r*e
  let C := ⟪f,f⟫/B
  change C ∈ Set.Icc lo hi at hC
  obtain ⟨q,hfac,hrob⟩ := hcover
  let view := chamberCornerVector x q
  have hlr := fourth0143_lowerSlope_lt_upperSlope N hf
  obtain ⟨h1,h3,h4⟩ := (fourth0143_le_upperSlope_iff N hf r hlr.le).mp le_rfl
  obtain ⟨hA,hBU,_,hW,_,_,_⟩ := h.lowP0_axial_saturation N hc hs hp hf r hlr.le h1 h3 h4 he
  change ⟪u,v⟫ = 0 at hA
  change B = l*⟪u,u⟫ at hBU
  change K*(⟪f,v⟫+r*⟪u,f⟫) = -X*B at hW
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hK : 0 < K := add_pos (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20)))
    (fourth0143_P0_pos N h.1.2.1)
  have hB : 0 < B := real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
  have hl : l ≠ 0 := by intro hz; simp [hz,hB.ne'] at hBU
  have huu : ⟪u,u⟫ = B/l := (eq_div_iff hl).2 (by linear_combination -hBU)
  have huf : ⟪u,f⟫ = -e*B := by
    dsimp only [e]
    field_simp [hB.ne']
  have hfv : ⟪f,v⟫ = W*B := by
    rw [huf] at hW
    apply mul_left_cancel₀ hK.ne'
    have hKd : K*d = X := by dsimp only [d]; field_simp [hK.ne']
    dsimp only [W]
    linear_combination hW+B*hKd
  have hCf : C*B = ⟪f,f⟫ := div_mul_cancel₀ _ hB.ne'
  have hdepth (i : Fin 7) :
      (N.s+N.t-1)*⟪x i-x 6,view⟫ = B*saturationRayDepth N e W C q i := by
    rw [← real_inner_smul_left]
    change ⟪NF29.S_sp N.s N.t • (x i-x 6),view⟫ = _
    rw [← scaledEdge_vec N i 6]
    simp only [view,chamberCornerVector,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,
      show ⟪x 3-x 6,x 3-x 6⟫ = B/l from huu,
      show ⟪x 3-x 6,x 4-x 6⟫ = 0 from hA,
      show ⟪x 4-x 6,x 3-x 6⟫ = 0 from (real_inner_comm _ _).trans hA,
      show ⟪x 3-x 6,x 5-x 6⟫ = -e*B from huf,
      show ⟪x 5-x 6,x 3-x 6⟫ = -e*B from (real_inner_comm _ _).trans huf,
      show ⟪x 5-x 6,x 4-x 6⟫ = W*B from hfv,
      show ⟪x 4-x 6,x 5-x 6⟫ = W*B from (real_inner_comm _ _).trans hfv,
      show ⟪x 5-x 6,x 5-x 6⟫ = C*B from hCf.symm,
      show ⟪x 4-x 6,x 4-x 6⟫ = B from rfl, mul_zero, zero_add, add_zero]
    change _ = B*((scaledEdge N i 6) 0*(q 0/l-e*q 2)+
      (scaledEdge N i 6) 1*(q 1+W*q 2)+(scaledEdge N i 6) 2*(-e*q 0+W*q 1+C*q 2))
    ring
  have hcompare (i j : Fin 7)
      (ha : saturationRayDepth N e W lo q i < saturationRayDepth N e W lo q j)
      (hb : saturationRayDepth N e W hi q i < saturationRayDepth N e W hi q j) :
      ⟪x i,view⟫ < ⟪x j,view⟫ := by
    have hc' : 0 < saturationRayDepth N e W C q j-saturationRayDepth N e W C q i := by
      rcases eq_or_lt_of_le hC.1 with hEq | hLt
      · rw [← hEq]
        exact sub_pos.mpr ha
      · exact affine_pos_of_weak_lower ⟨hLt,hC.2⟩
          (fun y => saturationRayDepth N e W y q j-saturationRayDepth N e W y q i)
          (by dsimp only [saturationRayDepth]; ring) (sub_nonneg.mpr ha.le) (sub_pos.mpr hb)
    have hS : 0 < N.s+N.t-1 := sub_pos.mpr N.hst
    apply lt_of_mul_lt_mul_left _ hS.le
    have hi := hdepth i
    have hj := hdepth j
    rw [inner_sub_left] at hi hj
    linarith only [hi,hj,mul_pos hB hc']
  have hr : RobUni (fun i => ⟪x (cycle i),view⟫) := by
    apply robUni_of_no_fifthAlternates
    intro i flip hAlt
    obtain ⟨front,back,hab⟩ := hrob i flip
    have ha : lo ∈ ({lo, hi} : Set ℝ) := Set.mem_insert lo _
    have hb : hi ∈ ({lo, hi} : Set ℝ) := Set.mem_insert_of_mem lo (Set.mem_singleton hi)
    have hc' := hcompare _ _ (hab lo ha) (hab hi hb)
    fin_cases front <;> fin_cases back <;> cases flip <;>
      (try simp only [Fin.isValue, Bool.false_eq_true, ↓reduceIte] at hc') <;>
      exact (not_lt_of_ge (by
        first | exact hAlt.1 | exact hAlt.2.1 | exact hAlt.2.2.1 | exact hAlt.2.2.2)) hc'
  exact isRupert_of_closedCell (by decide) (s0x_fac29 N.facets) N.inj
    (c := cycle) hinj hcycle hfac hfac.cellLe hr

/-- A quartet-order ray at the actual normalized metric. -/
def ChamberSaturationRayPoint (N : NF29 x) : Prop :=
  let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
  SaturationRayMenu N e (-d+fourth0143UpperSlope N*e) C C

private theorem SaturationRayBand.atPoint (N : NF29 x)
    {cycle : ZMod 5 → Fin 7} {up down : Finset (Fin 9)} {e W lo hi C : ℝ}
    (hr : SaturationRayBand N cycle up down e W lo hi) (hC : C ∈ Set.Icc lo hi) :
    SaturationRayBand N cycle up down e W C C := by
  obtain ⟨q,hfac,hrows⟩ := hr
  refine ⟨q,hfac,?_⟩
  intro i flip
  obtain ⟨a,b,hab⟩ := hrows i flip
  refine ⟨a,b,fun y hy => ?_⟩
  have hy' : y = C := by simpa using hy
  subst y
  have ha := hab lo (Set.mem_insert lo _)
  have hb := hab hi (Set.mem_insert_of_mem lo (Set.mem_singleton hi))
  rcases lt_or_eq_of_le hC.1 with hlt | heq
  · apply sub_pos.mp
    exact affine_pos_of_weak_lower ⟨hlt,hC.2⟩
      (fun c => saturationRayDepth N e W c q _ - saturationRayDepth N e W c q _)
      (by dsimp only [saturationRayDepth]; ring) (sub_pos.mpr ha).le (sub_pos.mpr hb)
  · exact heq ▸ ha

/-- A quartet-order ray certificate at the actual metric suffices,
even when the ray was chosen by a coupling subdivision. -/
theorem Chamber29Remaining.rupert_of_saturationRayPoint (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (hcover : ChamberSaturationRayPoint N) :
    IsRupert (univ.image x) := by
  rcases hcover with hr | hr
  · exact h.rupert_of_saturationRay N hc hs hp hf he _ _ _ (by decide) (by decide)
      _ _ ⟨le_rfl,le_rfl⟩ hr
  · exact h.rupert_of_saturationRay N hc hs hp hf he _ _ _ (by decide) (by decide)
      _ _ ⟨le_rfl,le_rfl⟩ hr

theorem Chamber29Remaining.saturationRayCover_toPoint (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (hcover : ChamberSaturationRayCover N) :
    ChamberSaturationRayPoint N := by
  let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let W := -d+fourth0143UpperSlope N*e
  let I := saturationJointInterval N e
  let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  have hm := h.saturationCovector_metric_domain N hc hs hp hf he
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hp0 : 0 < p := fourth0143_P0_pos N h.1.2.1
  have hK : 0 < N.t*(N.h0-1)+p :=
    add_pos (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20))) hp0
  have hKd : (N.t*(N.h0-1)+p)*d = (1-N.t)*(-N.a0)-N.s*N.b0 := by
    dsimp only [d]
    field_simp [hK.ne']
  have hI := saturation_joint_endpoint_choices N.a0 N.b0 N.h0 N.s N.t
    (fourth0143LowerSlope N) (fourth0143UpperSlope N) d e W hK hp0 hp N.hst hs hKd he rfl
    hm.2.2.2.2.1
  have hC : C ∈ Set.Icc I.1 I.2 := by
    rw [← show _ = I from hI]
    exact ⟨max_le hm.2.1.le hm.2.2.2.2.2.1,hm.2.2.2.2.2.2⟩
  have pass (lo hi : ℝ) (hmem : C ∈ Set.Icc lo hi) (hg : SaturationRayMenu N e W lo hi) :
      SaturationRayMenu N e W C C :=
    hg.elim (fun hr => Or.inl (hr.atPoint N hmem)) (fun hr => Or.inr (hr.atPoint N hmem))
  rcases hcover with hfull | ⟨cut,hleft,hright⟩
  · exact pass _ _ hC hfull
  · rcases le_total C cut with hlo | hhi
    · exact pass _ _ ⟨hC.1,hlo⟩ hleft
    · exact pass _ _ ⟨hhi,hC.2⟩ hright

theorem Chamber29Remaining.rupert_of_saturationRayCover (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (hcover : ChamberSaturationRayCover N) :
    IsRupert (univ.image x) :=
  h.rupert_of_saturationRayPoint N hc hs hp hf he
    (h.saturationRayCover_toPoint N hc hs hp hf he hcover)

/-- Rows are constant, coupling and length coefficients, in that order. -/
private def saturationPlaneEval (a : Fin 3 → ℝ) (e C : ℝ) : ℝ :=
  a 0+a 1*e+a 2*C

/-- A positive constant plus a nonnegative combination of the enclosing
half-plane rows suffices to verify a depth comparison throughout the piece. -/
def SaturationPlanePositive {m : ℕ} (rows : Fin m → Fin 3 → ℝ) (a : Fin 3 → ℝ) : Prop :=
  ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧
    (∑ i, w i*rows i 1) = a 1 ∧ (∑ i, w i*rows i 2) = a 2 ∧
    (∑ i, w i*rows i 0) < a 0

private theorem SaturationPlanePositive.eval_pos {m : ℕ} {rows : Fin m → Fin 3 → ℝ}
    {a : Fin 3 → ℝ} (h : SaturationPlanePositive rows a) (e C : ℝ)
    (hr : ∀ i, 0 ≤ saturationPlaneEval (rows i) e C) :
    0 < saturationPlaneEval a e C := by
  obtain ⟨w,hw,h1,h2,h0⟩ := h
  have hp : 0 ≤ ∑ i, w i*saturationPlaneEval (rows i) e C :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hr i)
  simp only [saturationPlaneEval,mul_add,← mul_assoc,Finset.sum_add_distrib,
    ← Finset.sum_mul,h1,h2] at hp
  dsimp only [saturationPlaneEval]
  linarith only [hp,h0]

/-- A depth row can be certified by scalar sign tests on at most two
enclosure rows. With two independent rows, exchanging them makes the
determinant positive. The one-row case uses a signed nonzero slope. -/
def SaturationPlaneFinitePositive {m : ℕ} (rows : Fin m → Fin 3 → ℝ)
    (a : Fin 3 → ℝ) : Prop :=
  (a 1 = 0 ∧ a 2 = 0 ∧ 0 < a 0) ∨
  (∃ i, ∃ k : Fin 2, ∃ flip : Bool,
    let j : Fin 3 := if k = 0 then 1 else 2
    let sign : ℝ := if flip then -1 else 1
    let d := sign*rows i j
    let u := sign*a j
    0 < d ∧ 0 ≤ u ∧ u*rows i 1 = d*a 1 ∧ u*rows i 2 = d*a 2 ∧
      u*rows i 0 < d*a 0) ∨
  (∃ i j,
    let d := rows i 1*rows j 2-rows i 2*rows j 1
    let u := a 1*rows j 2-a 2*rows j 1
    let v := rows i 1*a 2-rows i 2*a 1
    0 < d ∧ 0 ≤ u ∧ 0 ≤ v ∧ u*rows i 0+v*rows j 0 < d*a 0)

private theorem saturationPlanePositive_of_two {m : ℕ} (rows : Fin m → Fin 3 → ℝ)
    (a : Fin 3 → ℝ) (i j : Fin m) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : u*rows i 1+v*rows j 1 = a 1) (h2 : u*rows i 2+v*rows j 2 = a 2)
    (h0 : u*rows i 0+v*rows j 0 < a 0) :
    SaturationPlanePositive rows a := by
  classical
  let w (k : Fin m) := (if k = i then u else 0)+(if k = j then v else 0)
  have hw (z : Fin 3) : (∑ k, w k * rows k z) = u*rows i z+v*rows j z := by
    simp [w, add_mul, Finset.sum_add_distrib, ite_mul]
  refine ⟨w, fun k => add_nonneg ?_ ?_, (hw 1).trans h1, (hw 2).trans h2, ?_⟩
  · split_ifs <;> first | assumption | exact le_rfl
  · split_ifs <;> first | assumption | exact le_rfl
  · rwa [hw]

theorem SaturationPlaneFinitePositive.sound {m : ℕ} {rows : Fin m → Fin 3 → ℝ}
    {a : Fin 3 → ℝ} (h : SaturationPlaneFinitePositive rows a) :
    SaturationPlanePositive rows a := by
  rcases h with ⟨h1,h2,h0⟩ | ⟨i,k,f,hd,hu,h1,h2,h0⟩ | ⟨i,j,hd,hu,hv,h0⟩
  · refine ⟨fun _ => 0, fun _ => le_rfl, ?_, ?_, ?_⟩
    · simp [h1]
    · simp [h2]
    · simpa using h0
  · let z : Fin 3 := if k = 0 then 1 else 2
    let sign : ℝ := if f then -1 else 1
    let d := sign*rows i z
    let u := sign*a z
    change 0 < d at hd
    change 0 ≤ u at hu
    change u*rows i 1 = d*a 1 at h1
    change u*rows i 2 = d*a 2 at h2
    change u*rows i 0 < d*a 0 at h0
    refine saturationPlanePositive_of_two rows a i i (u/d) 0 (div_nonneg hu hd.le)
      le_rfl ?_ ?_ ?_
    · rw [zero_mul,add_zero,div_mul_eq_mul_div, div_eq_iff hd.ne']
      rw [mul_comm (a 1) d]
      exact h1
    · rw [zero_mul,add_zero,div_mul_eq_mul_div, div_eq_iff hd.ne']
      rw [mul_comm (a 2) d]
      exact h2
    · rw [zero_mul,add_zero,div_mul_eq_mul_div,div_lt_iff₀ hd]
      linarith only [h0]
  · let d := rows i 1*rows j 2-rows i 2*rows j 1
    let u := a 1*rows j 2-a 2*rows j 1
    let v := rows i 1*a 2-rows i 2*a 1
    change 0 < d at hd
    change 0 ≤ u at hu
    change 0 ≤ v at hv
    change u*rows i 0+v*rows j 0 < d*a 0 at h0
    refine saturationPlanePositive_of_two rows a i j (u/d) (v/d)
      (div_nonneg hu hd.le) (div_nonneg hv hd.le) ?_ ?_ ?_
    · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hd.ne']
      dsimp [u,v,d]
      ring
    · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hd.ne']
      dsimp [u,v,d]
      ring
    · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_lt_iff₀ hd]
      linarith only [h0]

/-- Metric-plane coefficients of a signed rim depth difference. -/
noncomputable def saturationPlaneComparison (N : NF29 x) (q : Fin 3 → ℝ)
    (i j : Fin 7) : Fin 3 → ℝ :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let r := fourth0143UpperSlope N
  let f := fun e C =>
    saturationRayDepth N e (-d+r*e) C q j-saturationRayDepth N e (-d+r*e) C q i
  ![f 0 0,f 1 0-f 0 0,f 0 1-f 0 0]

/-- The quadratic minimum of the lower 24 depth gap on the reference
boundary ray determines the additional Schur tangent. -/
noncomputable def saturationLower24TangentPoint (N : NF29 x) : ℝ :=
  let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let r := fourth0143UpperSlope N
  let H := (1-N.t)*(1-N.a2-N.h2)-N.s*N.b2
  let v := max ((1-N.s)/N.s) (N.D234/H)
  let a := saturationPlaneComparison N ![0,-1,-v] 2 4
  let Q := r^2+fourth0143LowerSlope N
  (2*d*r*a 2-a 1)/(2*(a 2*Q))

/-- An enclosing polygon for either side of the affine cut. Use both the
zero tangent and a shape-dependent Schur tangent on the lower piece. -/
noncomputable def saturationPlaneRows (N : NF29 x) (upper : Bool) : Fin 8 → Fin 3 → ℝ :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let r := fourth0143UpperSlope N
  let S := N.s+N.t-1
  let cut := saturation234Cut N
  let sign : ℝ := if upper then -1 else 1
  let Q := r^2+fourth0143LowerSlope N
  let z := saturationLower24TangentPoint N
  let extra : Fin 3 → ℝ := if upper then ![0,0,1] else ![-d^2+Q*z^2,2*d*r-2*Q*z,1]
  ![![0,1,0], ![d,-r,0], extra, ![-d^2,2*d*r,1],
    ![-D*d,D*r-S*(N.h0-1),p], ![(N.s-D)*d,(D-N.s)*r-S*N.h0,p-N.t],
    ![N.s*d,-N.s*r,N.s-1], ![sign*cut 0,sign*(cut 1-cut 0),-sign]]

private theorem saturationPlaneComparison_eval (N : NF29 x) (q : Fin 3 → ℝ)
    (i j : Fin 7) (e C : ℝ) :
    let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
    let W := -d+fourth0143UpperSlope N*e
    saturationPlaneEval (saturationPlaneComparison N q i j) e C =
      saturationRayDepth N e W C q j-saturationRayDepth N e W C q i := by
  simp only [saturationPlaneEval,saturationPlaneComparison,Matrix.cons_val,saturationRayDepth]
  ring

open Chamber234Cert in
/-- The same 46 comparison rules out three alternating orders on 02465.
Its certificate only uses nonnegative coupling. -/
theorem saturationPlane_46 (N : NF29 x) (q : Fin 3 → ℝ) (upper : Bool)
    (hr : 0 ≤ fourth0143UpperSlope N) (hq : q 2 ≤ 0)
    (hdepth : let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
      q 1 < d*q 2) :
    SaturationPlanePositive (saturationPlaneRows N upper)
      (saturationPlaneComparison N q 4 6) := by
  let S := N.s+N.t-1
  let r := fourth0143UpperSlope N
  let w : Fin 8 → ℝ := ![-S*r*q 2,0,0,0,0,0,0,0]
  have hS : 0 < S := sub_pos.mpr N.hst
  have hw : S*r*q 2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hS.le hr) hq
  refine ⟨w,?_ ,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [w,Matrix.cons_val,hw]
  all_goals
    simp [w,Fin.sum_univ_succ,saturationPlaneRows,saturationPlaneComparison,saturationRayDepth,
      scaledEdge,scaledVertex,NF29.S_sp,Pi.sub_apply,Matrix.cons_val]
  · ring
  · dsimp only at hdepth
    simp only [mul_neg] at hdepth
    have hn := mul_neg_of_pos_of_neg hS (sub_neg.mpr hdepth)
    simpa only [S,sub_eq_add_neg] using hn

open Chamber234Cert in
/-- One ray and ten finite linear certificates control an entire metric piece. -/
def SaturationRayPlane (N : NF29 x) (cycle : ZMod 5 → Fin 7)
    (up down : Finset (Fin 9)) (upper : Bool) : Prop :=
  ∃ q : Fin 3 → ℝ, CellAt (s0x_fac29 N.facets) up down (chamberCornerVector x q) ∧
    ∀ i : Fin 5, ∀ flip : Bool,
      let a := fun j => cycle (fifthPentagonQuartet i (if flip then (![1,0,3,2] : Fin 4 → Fin 4) j else j))
      ∃ (front back : Fin 2),
        let row := saturationPlaneComparison N q (a (if front = 0 then 0 else 2))
          (a (if back = 0 then 1 else 3))
        SaturationPlaneFinitePositive (saturationPlaneRows N upper) row ∨
          SaturationPlanePositive (saturationPlaneRows N upper) row

open Chamber234Cert in
/-- With a negative fifth coefficient and the 46 depth sign at zero
coupling, the lower rim only needs the seven other order certificates. -/
theorem saturationRayPlane_lower_of_46 (N : NF29 x) (q : Fin 3 → ℝ)
    (hr : 0 ≤ fourth0143UpperSlope N) (hq : q 2 ≤ 0)
    (hdepth : let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
      q 1 < d*q 2)
    (hcell : CellAt (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5}
      (chamberCornerVector x q))
    (hrows : ∀ (i : Fin 5) (flip : Bool),
      ¬ (((i = 3 ∨ i = 4) ∧ flip = true) ∨ (i = 0 ∧ flip = false)) →
      let a := fun j => saturationCovector02465Cycle
        (fifthPentagonQuartet i (if flip then (![1,0,3,2] : Fin 4 → Fin 4) j else j))
      ∃ (front back : Fin 2), SaturationPlanePositive (saturationPlaneRows N false)
        (saturationPlaneComparison N q (a (if front = 0 then 0 else 2))
          (a (if back = 0 then 1 else 3)))) :
    SaturationRayPlane N saturationCovector02465Cycle {2,3,6,7,8} {0,1,4,5} false := by
  refine ⟨q,hcell,fun i flip => ?_⟩
  have h46 := saturationPlane_46 N q false hr hq hdepth
  by_cases hi : ((i = 3 ∨ i = 4) ∧ flip = true) ∨ (i = 0 ∧ flip = false)
  · rcases hi with ⟨hi,rfl⟩ | ⟨rfl,rfl⟩
    · rcases hi with rfl | rfl
      · exact ⟨0,1,Or.inr h46⟩
      · exact ⟨0,1,Or.inr h46⟩
    · exact ⟨1,1,Or.inr h46⟩
  · obtain ⟨front,back,hrow⟩ := hrows i flip hi
    exact ⟨front,back,Or.inr hrow⟩

/-- Sufficient strict depth orders sampled on the lower saturation piece. -/
def SaturationLowerOrders (R : Fin 7 → Fin 7 → Prop) : Prop :=
  (R 0 5 ∧ R 2 4 ∧ R 4 6) ∨
  (R 2 4 ∧ R 4 6 ∧ R 6 5)

private theorem SaturationLowerOrders.blocks (R : Fin 7 → Fin 7 → Prop)
    (trans : ∀ {i j k}, R i j → R j k → R i k)
    (h : SaturationLowerOrders R) (i : Fin 5) (flip : Bool) :
    let a := fun j => saturationCovector02465Cycle
      (fifthPentagonQuartet i (if flip then (![1,0,3,2] : Fin 4 → Fin 4) j else j))
    ∃ (front back : Fin 2), R (a (if front = 0 then 0 else 2))
      (a (if back = 0 then 1 else 3)) := by
  rcases h with ⟨h05,h24,h46⟩ | ⟨h24,h46,h65⟩
  · fin_cases i <;> cases flip
    · exact ⟨1,1,h46⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,1,(trans h24 h46)⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,1,h46⟩
    · exact ⟨0,0,h24⟩
    · exact ⟨0,1,h46⟩
  · fin_cases i <;> cases flip
    · exact ⟨1,1,h46⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨1,1,(trans h46 h65)⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,1,(trans h24 h46)⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,1,h46⟩
    · exact ⟨0,0,h24⟩
    · exact ⟨0,1,h46⟩

/-- Sufficient strict depth orders sampled on the upper saturation piece. -/
def SaturationUpperOrders (R : Fin 7 → Fin 7 → Prop) : Prop :=
  (R 0 5 ∧ R 1 4 ∧ R 5 6) ∨
  (R 0 5 ∧ R 1 4 ∧ R 4 6)

private theorem SaturationUpperOrders.blocks (R : Fin 7 → Fin 7 → Prop)
    (trans : ∀ {i j k}, R i j → R j k → R i k)
    (h : SaturationUpperOrders R) (i : Fin 5) (flip : Bool) :
    let a := fun j => saturationCovector01465Cycle
      (fifthPentagonQuartet i (if flip then (![1,0,3,2] : Fin 4 → Fin 4) j else j))
    ∃ (front back : Fin 2), R (a (if front = 0 then 0 else 2))
      (a (if back = 0 then 1 else 3)) := by
  rcases h with ⟨h05,h14,h56⟩ | ⟨h05,h14,h46⟩
  · fin_cases i <;> cases flip
    · exact ⟨0,1,(trans h05 h56)⟩
    · exact ⟨0,1,h14⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,1,h14⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨1,1,h56⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨1,1,h56⟩
    · exact ⟨0,0,h14⟩
    · exact ⟨1,1,h56⟩
  · fin_cases i <;> cases flip
    · exact ⟨1,1,h46⟩
    · exact ⟨0,1,h14⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,1,h14⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,1,(trans h14 h46)⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,1,h46⟩
    · exact ⟨0,0,h14⟩
    · exact ⟨0,1,h46⟩

private theorem saturationPlaneComparison_trans (N : NF29 x) (q : Fin 3 → ℝ)
    (upper : Bool) {i j k : Fin 7}
    (hij : SaturationPlanePositive (saturationPlaneRows N upper) (saturationPlaneComparison N q i j))
    (hjk : SaturationPlanePositive (saturationPlaneRows N upper) (saturationPlaneComparison N q j k)) :
    SaturationPlanePositive (saturationPlaneRows N upper) (saturationPlaneComparison N q i k) := by
  let a := saturationPlaneComparison N q i j
  let b := saturationPlaneComparison N q j k
  let c := saturationPlaneComparison N q i k
  have hc : c = a+b := by
    ext z
    fin_cases z <;> norm_num [a,b,c,saturationPlaneComparison,Matrix.cons_val,Pi.add_apply] <;> ring
  obtain ⟨u,hu,hu1,hu2,hu0⟩ := hij
  obtain ⟨v,hv,hv1,hv2,hv0⟩ := hjk
  refine ⟨u+v, fun z => add_nonneg (hu z) (hv z), ?_, ?_, ?_⟩
  · change _ = c 1
    rw [hc]
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hu1 hv1
  · change _ = c 2
    rw [hc]
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hu2 hv2
  · change _ < c 0
    rw [hc]
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    exact add_lt_add hu0 hv0

open Chamber234Cert in
/-- Three certified comparisons can suffice for the entire lower piece. -/
theorem saturationRayPlane_lower_of_orders (N : NF29 x) (q : Fin 3 → ℝ)
    (hcell : CellAt (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5} (chamberCornerVector x q))
    (h : SaturationLowerOrders
      (fun i j => SaturationPlanePositive (saturationPlaneRows N false) (saturationPlaneComparison N q i j))) :
    SaturationRayPlane N saturationCovector02465Cycle {2,3,6,7,8} {0,1,4,5} false := by
  refine ⟨q,hcell,fun i flip => ?_⟩
  let R := fun i j => SaturationPlanePositive (saturationPlaneRows N false)
    (saturationPlaneComparison N q i j)
  change SaturationLowerOrders R at h
  obtain ⟨front,back,hrow⟩ := SaturationLowerOrders.blocks R
    (fun {_ _ _} a b => saturationPlaneComparison_trans N q false a b) h i flip
  exact ⟨front,back,Or.inr hrow⟩

open Chamber234Cert in
/-- Three certified comparisons can also suffice for the upper piece. -/
theorem saturationRayPlane_upper_of_orders (N : NF29 x) (q : Fin 3 → ℝ)
    (hcell : CellAt (s0x_fac29 N.facets) {0,2,3,4,6,7,8} {1,5} (chamberCornerVector x q))
    (h : SaturationUpperOrders
      (fun i j => SaturationPlanePositive (saturationPlaneRows N true) (saturationPlaneComparison N q i j))) :
    SaturationRayPlane N saturationCovector01465Cycle {0,2,3,4,6,7,8} {1,5} true := by
  refine ⟨q,hcell,fun i flip => ?_⟩
  let R := fun i j => SaturationPlanePositive (saturationPlaneRows N true)
    (saturationPlaneComparison N q i j)
  change SaturationUpperOrders R at h
  obtain ⟨front,back,hrow⟩ := SaturationUpperOrders.blocks R
    (fun {_ _ _} a b => saturationPlaneComparison_trans N q true a b) h i flip
  exact ⟨front,back,Or.inr hrow⟩

/-- A metric-uniform certificate for the two pieces at the adapted cut. -/
def ChamberSaturationPlaneCover (N : NF29 x) : Prop :=
  SaturationRayPlane N saturationCovector02465Cycle {2,3,6,7,8} {0,1,4,5} false ∧
  SaturationRayPlane N saturationCovector01465Cycle {0,2,3,4,6,7,8} {1,5} true

open Chamber234Cert in
/-- The two three-comparison certificates feed the saturation dispatcher. -/
theorem ChamberSaturationPlaneCover.of_orders (N : NF29 x) (lower upper : Fin 3 → ℝ)
    (hlo : CellAt (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5} (chamberCornerVector x lower))
    (hhi : CellAt (s0x_fac29 N.facets) {0,2,3,4,6,7,8} {1,5} (chamberCornerVector x upper))
    (hl : SaturationLowerOrders (fun i j =>
      SaturationPlanePositive (saturationPlaneRows N false) (saturationPlaneComparison N lower i j)))
    (hu : SaturationUpperOrders (fun i j =>
      SaturationPlanePositive (saturationPlaneRows N true) (saturationPlaneComparison N upper i j))) :
    ChamberSaturationPlaneCover N :=
  ⟨saturationRayPlane_lower_of_orders N lower hlo hl, saturationRayPlane_upper_of_orders N upper hhi hu⟩

private theorem SaturationPlanePositive.add_row {m : ℕ} {rows : Fin m → Fin 3 → ℝ}
    {a : Fin 3 → ℝ} (h : SaturationPlanePositive rows a) (i : Fin m) (u : ℝ) (hu : 0 ≤ u) :
    SaturationPlanePositive rows (a+u • rows i) := by
  classical
  obtain ⟨w,hw,h1,h2,h0⟩ := h
  let w' (j : Fin m) := w j + if j=i then u else 0
  have he (k : Fin 3) : ∑ j, w' j*rows j k = (∑ j, w j*rows j k)+u*rows i k := by
    simp [w',add_mul,Finset.sum_add_distrib,ite_mul]
  refine ⟨w',fun j => add_nonneg (hw j) (by split_ifs <;> first | exact hu | exact le_rfl),?_,?_,?_⟩
  · rw [he]; exact congrArg (·+u*rows i 1) h1
  · rw [he]; exact congrArg (·+u*rows i 2) h2
  · rw [he]; exact add_lt_add_left h0 _

/-- The coupling cap is a nonnegative combination of the two bounding
depth rows. These three coefficients are independent of the cut. -/
private theorem saturationPlaneRows_cap (N : NF29 x) (upper : Bool) :
    let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let K := N.t*(N.h0-1)+p
    let F := N.s*N.b0-N.t*N.a0
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
    let r := fourth0143UpperSlope N
    let S := N.s+N.t-1
    let R := saturationPlaneRows N upper
    p • R 5+(N.t-p) • R 4 = ![S*F*d,-S*(K+r*F),0] := by
  intro p K F d r S R
  ext i
  fin_cases i <;> norm_num [R,saturationPlaneRows,Matrix.cons_val,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  all_goals dsimp [S,F,K,p,r,d,NF29.D035_sp,NF29.P0_sp]; ring

/-- An affine comparison is positive throughout the polygon if its
length coefficient can be removed by a nonnegative multiple of one
enclosure row and the remaining affine function is positive at both
coupling endpoints. -/
theorem saturationPlanePositive_of_couplingEndpoints (N : NF29 x) (upper : Bool)
    (a : Fin 3 → ℝ) (j : Fin 8) (u : ℝ)
    (hp0 : 0 < NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t)
    (hh : 1 < N.h0) (hb : 0 < N.b0) (hr : 0 ≤ fourth0143UpperSlope N)
    (hu : 0 ≤ u)
    (h2 : a 2 = u*saturationPlaneRows N upper j 2)
    (h0 : 0 < a 0-u*saturationPlaneRows N upper j 0)
    (hend : let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let K := N.t*(N.h0-1)+p
      let F := N.s*N.b0-N.t*N.a0
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
      let r := fourth0143UpperSlope N
      let R := saturationPlaneRows N upper
      0 < a 0-u*R j 0+(a 1-u*R j 1)*(F*d/(K+r*F))) :
    SaturationPlanePositive (saturationPlaneRows N upper) a := by
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let F := N.s*N.b0-N.t*N.a0
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let r := fourth0143UpperSlope N
  let S := N.s+N.t-1
  let G := K+r*F
  let R := saturationPlaneRows N upper
  let b := a-u • R j
  have hK : 0 < K := add_pos (mul_pos N.ht (sub_pos.mpr hh)) hp0
  have hF : 0 < F := sub_pos.mpr ((mul_neg_of_pos_of_neg N.ht N.ha0).trans (mul_pos N.hs hb))
  have hSG : 0 < S*G := mul_pos (sub_pos.mpr N.hst)
    (add_pos_of_pos_of_nonneg hK (mul_nonneg hr hF.le))
  have he : b 2 = 0 := sub_eq_zero.mpr h2
  have hc : 0 < b 0 := h0
  have hE : 0 < b 0+b 1*(F*d/G) := hend
  have H : SaturationPlanePositive R b := by
    by_cases h : 0 ≤ b 1
    · refine saturationPlanePositive_of_two R b 0 0 (b 1) 0 h le_rfl ?_ ?_ ?_
      · change b 1*1+0*1 = b 1
        ring
      · change b 1*0+0*0 = b 2
        simp [he]
      · change b 1*0+0*0 < b 0
        simpa using hc
    · let v := -(b 1)/(S*G)
      have hv : 0 ≤ v := div_nonneg (neg_nonneg.mpr (le_of_not_ge h)) hSG.le
      have hvg : v*(S*G) = -(b 1) := div_mul_cancel₀ _ hSG.ne'
      have hhcap : p • R 5+(N.t-p) • R 4 = ![S*F*d,-S*G,0] :=
        saturationPlaneRows_cap N upper
      have hsum (i : Fin 3) : (v*p)*R 5 i+(v*(N.t-p))*R 4 i =
          v*(![S*F*d,-S*G,0] : Fin 3 → ℝ) i := by
        have hv' := congrFun hhcap i
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hv'
        linear_combination v*hv'
      refine saturationPlanePositive_of_two R b 5 4 _ _ (mul_nonneg hv hp0.le)
        (mul_nonneg hv (sub_nonneg.mpr hp.le)) ?_ ?_ ?_
      · rw [hsum]
        change v*(-S*G) = b 1
        linear_combination -hvg
      · rw [hsum]
        change v*0 = b 2
        simp [he]
      · rw [hsum]
        change v*(S*F*d) < b 0
        have hG : 0 < G := add_pos_of_pos_of_nonneg hK (mul_nonneg hr hF.le)
        have hid : v*(S*F*d) = -(b 1)*(F*d/G) := by
          apply mul_left_cancel₀ hG.ne'
          have hdiv : (F*d/G)*G = F*d := div_mul_cancel₀ _ hG.ne'
          linear_combination F*d*hvg+b 1*hdiv
        rw [hid]
        linarith only [hE]
  have hsum := H.add_row j u hu
  have heq : b+u • R j = a := sub_add_cancel _ _
  exact heq ▸ hsum

/-- Check a comparison at both coupling endpoints on one enclosing
length line. The ratio of length coefficients fixes its multiplier. -/
def SaturationPlaneEndpointPositive (N : NF29 x) (upper : Bool)
    (a : Fin 3 → ℝ) (j : Fin 8) : Prop :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let F := N.s*N.b0-N.t*N.a0
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let E := F*d/(K+fourth0143UpperSlope N*F)
  let row := saturationPlaneRows N upper j
  let u := a 2/row 2
  row 2 ≠ 0 ∧ 0 ≤ u ∧ 0 < a 0-u*row 0 ∧
    0 < a 0-u*row 0+(a 1-u*row 1)*E

theorem SaturationPlaneEndpointPositive.sound {N : NF29 x} {upper : Bool}
    {a : Fin 3 → ℝ} {j : Fin 8} (h : SaturationPlaneEndpointPositive N upper a j)
    (hp0 : 0 < NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t)
    (hh : 1 < N.h0) (hb : 0 < N.b0) (hr : 0 ≤ fourth0143UpperSlope N) :
    SaturationPlanePositive (saturationPlaneRows N upper) a := by
  obtain ⟨hn,hu,h0,hE⟩ := h
  exact saturationPlanePositive_of_couplingEndpoints N upper a j _ hp0 hp hh hb hr
    hu (div_mul_cancel₀ _ hn).symm h0 hE

open Chamber234Cert in
/-- The 56 comparison follows from a ray coefficient inequality on
either side of the cut. Above the cut use 56; below it use 65. -/
theorem saturationPlane_fifthEdge (N : NF29 x) (q : Fin 3 → ℝ) (upper : Bool)
    (hp0 : 0 < NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t)
    (hh : 1 < N.h0) (hb : 0 < N.b0)
    (hr : 0 ≤ fourth0143UpperSlope N)
    (hd : 0 < ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t))
    (hq0 : 0 ≤ q 0) (hq2 : q 2 ≤ 0)
    (hq : let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
      let M := saturation234CutFactor N
      if upper then M*q 2 < q 1 else q 1+(N.s*N.b0-N.t*N.a0)*q 0/K < M*q 2) :
    SaturationPlanePositive (saturationPlaneRows N upper)
      (saturationPlaneComparison N q (if upper then 5 else 6) (if upper then 6 else 5)) := by
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let F := N.s*N.b0-N.t*N.a0
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let r := fourth0143UpperSlope N
  let S := N.s+N.t-1
  let M := saturation234CutFactor N
  let sign : ℝ := if upper then 1 else -1
  let T := if upper then 0 else q 0/K
  let E := if upper then q 0 else 0
  let A := sign*(q 1-M*q 2)-T*F
  let G := K+r*F
  let B := A*r/G+T
  let m := S*A*K*d/G
  let R := saturationPlaneRows N upper
  let w : Fin 8 → ℝ := ![S*E,0,0,0,B*(N.t-p),B*p,0,-S*q 2]
  have hS : 0 < S := sub_pos.mpr N.hst
  have hK : 0 < K := add_pos (mul_pos N.ht (sub_pos.mpr hh)) hp0
  have hF : 0 < F := sub_pos.mpr ((mul_neg_of_pos_of_neg N.ht N.ha0).trans
    (mul_pos N.hs hb))
  have hG : 0 < G := add_pos_of_pos_of_nonneg hK (mul_nonneg hr hF.le)
  have hT : 0 ≤ T := by cases upper <;> simp [T,div_nonneg hq0 hK.le]
  have hE0 : 0 ≤ E := by cases upper <;> simp [E,hq0]
  have hE : sign*q 0 = E-T*K := by
    cases upper <;> simp [sign,E,T,div_mul_cancel₀ _ hK.ne']
  have hA : 0 < A := by
    change (if upper then M*q 2 < q 1 else q 1+F*q 0/K < M*q 2) at hq
    cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq
    · change 0 < -1*(q 1-M*q 2)-q 0/K*F
      rw [div_mul_eq_mul_div (q 0) K F,mul_comm (q 0) F]
      linarith only [hq]
    · simpa [A,sign,T] using sub_pos.mpr hq
  have hB : 0 ≤ B := add_nonneg (div_nonneg (mul_nonneg hA.le hr) hG.le) hT
  have hm : 0 < m := div_pos (mul_pos (mul_pos (mul_pos hS hA) hK) hd) hG
  have hrows : p • R 5 + (N.t-p) • R 4 = ![S*F*d,-S*G,0] :=
    saturationPlaneRows_cap N upper
  have h7 : R 7 = ![-sign*M*d,sign*M*r,sign] := by
    ext i
    cases upper <;> fin_cases i <;>
      norm_num [R,saturationPlaneRows,saturation234Cut,Matrix.cons_val,sign]
    all_goals dsimp [M,d,r,K,p]; ring
  have hgoal : saturationPlaneComparison N q (if upper then 5 else 6) (if upper then 6 else 5) =
      ![sign*S*d*q 1,sign*S*(q 0-r*q 1),-sign*S*q 2] := by
    ext i
    cases upper <;> fin_cases i <;> norm_num [saturationPlaneComparison,saturationRayDepth,scaledEdge,
      scaledVertex,NF29.S_sp,Pi.sub_apply,Matrix.cons_val,sign]
    all_goals dsimp [S,d,r,K,p]; ring
  have hcoef (i : Fin 3) :
      (∑ j, w j*R j i) = S*E*R 0 i+B*(![S*F*d,-S*G,0] : Fin 3 → ℝ) i-S*q 2*R 7 i := by
    have he := congrFun hrows i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
    simp [w,Fin.sum_univ_succ] at he ⊢
    linear_combination B*he
  have hBG : (B-T)*G = A*r := by
    rw [show B-T = A*r/G by dsimp only [B]; ring]
    exact div_mul_cancel₀ _ hG.ne'
  have hmargin : (B-T)*(S*F*d)+m = S*A*d := by
    apply mul_left_cancel₀ hG.ne'
    have hmg : m*G = S*A*K*d := div_mul_cancel₀ _ hG.ne'
    dsimp only [G] at *
    linear_combination S*F*d*hBG+hmg
  refine ⟨w,?_,?_,?_,?_⟩
  · intro i
    have hneg : S*q 2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hS.le hq2
    fin_cases i <;> norm_num [w,Matrix.cons_val]
    · exact mul_nonneg hS.le hE0
    · exact mul_nonneg hB (sub_nonneg.mpr hp.le)
    · exact mul_nonneg hB hp0.le
    · exact hneg
  · change (∑ j, w j*R j 1) = _
    rw [hcoef,h7,hgoal]
    simp [R,saturationPlaneRows]
    dsimp only [A,G] at hBG
    linear_combination -S*hBG-S*hE
  · change (∑ j, w j*R j 2) = _
    rw [hcoef,h7,hgoal]
    simp [R,saturationPlaneRows]
    ring
  · change (∑ j, w j*R j 0) < _
    rw [hcoef,h7,hgoal]
    simp [R,saturationPlaneRows]
    dsimp only [A] at hmargin
    nlinarith only [hmargin,hm]

open Chamber234Cert in
/-- The fifth-edge comparisons and the lower 46 comparison can be
supplied by ray coefficient bounds. One depth row remains below the
cut and two remain above it. -/
theorem ChamberSaturationPlaneCover.of_fifthEdge (N : NF29 x) (lower upper : Fin 3 → ℝ)
    (hp0 : 0 < NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t)
    (hh : 1 < N.h0) (hb : 0 < N.b0)
    (hr : 0 ≤ fourth0143UpperSlope N)
    (hd : 0 < ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t))
    (hlo : CellAt (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5} (chamberCornerVector x lower))
    (hhi : CellAt (s0x_fac29 N.facets) {0,2,3,4,6,7,8} {1,5} (chamberCornerVector x upper))
    (hlo0 : 0 ≤ lower 0) (hlo2 : lower 2 ≤ 0) (hhi0 : 0 ≤ upper 0) (hhi2 : upper 2 ≤ 0)
    (hsigns : let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
      let M := saturation234CutFactor N
      lower 1 < d*lower 2 ∧
        lower 1+(N.s*N.b0-N.t*N.a0)*lower 0/K < M*lower 2 ∧
        M*upper 2 < upper 1)
    (h24 : SaturationPlaneEndpointPositive N false (saturationPlaneComparison N lower 2 4) 3 ∨
      SaturationPlanePositive (saturationPlaneRows N false) (saturationPlaneComparison N lower 2 4))
    (h05 : (∃ j : Fin 8, SaturationPlaneEndpointPositive N true (saturationPlaneComparison N upper 0 5) j) ∨
      SaturationPlanePositive (saturationPlaneRows N true) (saturationPlaneComparison N upper 0 5))
    (h14 : SaturationPlaneEndpointPositive N true (saturationPlaneComparison N upper 1 4) 7 ∨
      SaturationPlanePositive (saturationPlaneRows N true) (saturationPlaneComparison N upper 1 4)) :
    ChamberSaturationPlaneCover N := by
  have hl := h24.elim (fun h => h.sound hp0 hp hh hb hr) id
  have hu14 := h14.elim (fun h => h.sound hp0 hp hh hb hr) id
  have hu05 := h05.elim (fun ⟨_, h⟩ => h.sound hp0 hp hh hb hr) id
  exact ChamberSaturationPlaneCover.of_orders N lower upper hlo hhi
    (Or.inr ⟨hl, saturationPlane_46 N lower false hr hlo2 hsigns.1,
      saturationPlane_fifthEdge N lower false hp0 hp hh hb hr hd hlo0 hlo2 hsigns.2.1⟩)
    (Or.inl ⟨hu05,hu14,saturationPlane_fifthEdge N upper true hp0 hp hh hb hr hd hhi0 hhi2 hsigns.2.2⟩)

/-- The three linear tests for one endpoint comparison: the sign of the
length multiplier and the two endpoint values. -/
noncomputable def saturationEndpointValues (N : NF29 x) (upper : Bool)
    (a : Fin 3 → ℝ) (j : Fin 8) : Fin 3 → ℝ :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let F := N.s*N.b0-N.t*N.a0
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let E := F*d/(K+fourth0143UpperSlope N*F)
  let row := saturationPlaneRows N upper j
  let u := a 2/row 2
  ![u,a 0-u*row 0,a 0-u*row 0+(a 1-u*row 1)*E]

private theorem saturationEndpointValues_sound (N : NF29 x) (upper : Bool)
    (a : Fin 3 → ℝ) (j : Fin 8) (hn : saturationPlaneRows N upper j 2 ≠ 0)
    (h0 : 0 < saturationEndpointValues N upper a j 0)
    (h1 : 0 < saturationEndpointValues N upper a j 1)
    (h2 : 0 < saturationEndpointValues N upper a j 2) :
    SaturationPlaneEndpointPositive N upper a j := ⟨hn,h0.le,h1,h2⟩

def saturationRayUp (upper : Bool) : Finset (Fin 9) :=
  if upper then {0,2,3,4,6,7,8} else {2,3,6,7,8}

noncomputable def saturationRayUpper05Line (N : NF29 x) : Fin 8 := by
  classical
  exact if N.s+N.t-1 ≤ NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t then 7 else 6

open Chamber234Cert in
/-- Signed facings, ray coefficient bounds, and depth endpoint tests
for the normalized ray on one side of the saturation cut. -/
noncomputable def saturationRayLinearValue (N : NF29 x) (upper : Bool)
    (q : Fin 3 → ℝ) : Fin 9 ⊕ Fin 9 → ℝ :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let F := N.s*N.b0-N.t*N.a0
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let M := saturation234CutFactor N
  Sum.elim (fun i =>
    (if i ∈ saturationRayUp upper then 1 else -1) *
      ⟪(s0x_fac29 N.facets).N i,chamberCornerVector x q⟫)
    (if upper then
      let a := saturationEndpointValues N true (saturationPlaneComparison N q 0 5) (saturationRayUpper05Line N)
      let b := saturationEndpointValues N true (saturationPlaneComparison N q 1 4) 7
      ![q 0,-q 2,q 1-M*q 2,a 0,a 1,a 2,b 0,b 1,b 2]
     else
      let a := saturationEndpointValues N false (saturationPlaneComparison N q 2 4) 3
      ![q 0,-q 2,d*q 2-q 1,M*q 2-q 1-F*q 0/K,a 0,a 1,a 2,1,1])

open Chamber234Cert in
private theorem saturationEndpointValues_rayAffine (N : NF29 x) (upper : Bool)
    (i j : Fin 7) (k : Fin 8) (z : Fin 3) (u v : ℝ) :
    let f := fun a b => saturationEndpointValues N upper
      (saturationPlaneComparison N ![a,-1,b] i j) k z
    f u v = f 0 0+u*(f 1 0-f 0 0)+v*(f 0 1-f 0 0) := by
  fin_cases z <;> norm_num [saturationEndpointValues,saturationPlaneComparison,
    saturationRayDepth,Matrix.cons_val] <;> ring

open Chamber234Cert in
private theorem saturationRayLinearValue_affine (N : NF29 x) (upper : Bool)
    (i : Fin 9 ⊕ Fin 9) (u v : ℝ) :
    let f := fun a b => saturationRayLinearValue N upper ![a,-1,b] i
    f u v = f 0 0+u*(f 1 0-f 0 0)+v*(f 0 1-f 0 0) := by
  rcases i with i | i
  · simp only [saturationRayLinearValue,Sum.elim_inl,chamberCornerVector,Matrix.cons_val,
      inner_add_right,real_inner_smul_right]
    ring
  · cases upper <;> fin_cases i <;>
      norm_num [saturationRayLinearValue,Matrix.cons_val] <;>
      first | exact saturationEndpointValues_rayAffine N _ _ _ _ _ u v | ring

/-- A finite test for a ray with corner coordinates `(u,-1,v)`.
The two-variable strict feasibility predicate contains only comparisons
of coefficients. -/
def SaturationRayAffineFeasible (N : NF29 x) (upper : Bool) : Prop :=
  let f := fun a b => saturationRayLinearValue N upper ![a,-1,b]
  StrictAffinePlane (fun i => f 1 0 i-f 0 0 i) (fun i => f 0 1 i-f 0 0 i) (f 0 0)

theorem saturationRayAffineFeasible_iff (N : NF29 x) (upper : Bool) :
    SaturationRayAffineFeasible N upper ↔
      ∃ u v : ℝ, ∀ i, 0 < saturationRayLinearValue N upper ![u,-1,v] i := by
  unfold SaturationRayAffineFeasible
  rw [strictAffinePlane_iff]
  constructor <;> rintro ⟨u,v,h⟩ <;> refine ⟨u,v,fun i => ?_⟩
  · have he := saturationRayLinearValue_affine N upper i u v
    dsimp only at he
    rw [he]
    exact h i
  · have he := saturationRayLinearValue_affine N upper i u v
    dsimp only at he
    exact he ▸ h i


/-- The lower ray can be found on the boundary `q 0 = 0` and
perturbed inward. Only identically vanishing rows with positive
inward derivative are removed in this one-variable test. -/
def SaturationRayLowerBoundary (N : NF29 x) : Prop :=
  let f := fun a b => saturationRayLinearValue N false ![a,-1,b]
  Minimality.GenericAffineFeas.PositiveAffineBoundary
    (fun i => f 1 0 i-f 0 0 i) (fun i => -(f 0 1 i-f 0 0 i)) (f 0 0)

theorem SaturationRayLowerBoundary.sound {N : NF29 x} (h : SaturationRayLowerBoundary N) :
    SaturationRayAffineFeasible N false := by
  obtain ⟨u,_,v,_,hv⟩ := Minimality.GenericAffineFeas.PositiveAffineBoundary.exists_pos h
  refine (saturationRayAffineFeasible_iff N false).2 ⟨u,-v,fun i => ?_⟩
  have he := saturationRayLinearValue_affine N false i u (-v)
  dsimp only at he
  rw [he]
  simpa only [mul_neg,neg_mul] using hv i


/-- The lower boundary ray has a nonempty interval satisfying the
015 and 124 facings and the 46 and 65 ray coefficient bounds. -/
theorem saturation_lower_boundary_window (N : NF29 x)
    (hs : N.s < 1) (ht : N.t < 1) (hb : 0 < N.b0)
    (hK : 0 < N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (hd : 0 < ((1-N.t)*(-N.a0)-N.s*N.b0)/
        (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)) :
    let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let K := N.t*(N.h0-1)+p
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
    let M := (d+N.s/(1-N.s))/2
    ∃ v : ℝ, 0 < v ∧ 1-N.s < N.s*v ∧ (1-N.t)*v < N.t ∧ d*v < 1 ∧ M*v < 1 := by
  intro p K d M
  let X := (1-N.t)*(-N.a0)-N.s*N.b0
  let S := N.s+N.t-1
  let V := N.s/(1-N.s)
  have hs' : 0 < 1-N.s := sub_pos.mpr hs
  have ht' : 0 < 1-N.t := sub_pos.mpr ht
  have hK' : 0 < K := hK
  have hKd : d*K = X := div_mul_cancel₀ _ hK'.ne'
  have hidentity : (1-N.t)*K-N.t*X = S*N.b0 := by
    dsimp [K,p,X,S,NF29.P0_sp]
    ring
  have hdV : d < V := by
    have hdt : d < (1-N.t)/N.t := by
      apply (lt_div_iff₀ N.ht).2
      apply lt_of_mul_lt_mul_right _ hK'.le
      nlinarith only [hidentity,congrArg (N.t*·) hKd,mul_pos (sub_pos.mpr N.hst) hb]
    exact hdt.trans ((div_lt_div_iff₀ N.ht hs').2 (by nlinarith only [N.hst]))
  have hM : 0 < M := half_pos (add_pos hd (div_pos N.hs hs'))
  have hdM : d ≤ M := by change d ≤ (d+V)/2; linarith only [hdV]
  have hMV : M < V := by change (d+V)/2 < V; linarith only [hdV]
  have hleft1 : (1-N.s)/N.s < 1/M := by
    apply (div_lt_div_iff₀ N.hs hM).2
    have hh := (lt_div_iff₀ hs').mp hMV
    linarith only [hh]
  have hleft2 : (1-N.s)/N.s < N.t/(1-N.t) := by
    exact (div_lt_div_iff₀ N.hs ht').2 (by nlinarith only [N.hst])
  obtain ⟨v,hlo,hhi⟩ := exists_between (lt_min hleft1 hleft2)
  have hv : 0 < v := (div_pos hs' N.hs).trans hlo
  have hm := (lt_div_iff₀ hM).mp (hhi.trans_le (min_le_left _ _))
  exact ⟨v,hv,by simpa [mul_comm] using (div_lt_iff₀ N.hs).mp hlo,
    by simpa [mul_comm] using (lt_div_iff₀ ht').mp (hhi.trans_le (min_le_right _ _)),
    (mul_le_mul_of_nonneg_right hdM hv.le).trans_lt (by simpa [mul_comm] using hm),
    by simpa [mul_comm] using hm⟩

open Chamber234Cert in
/-- The two base-plane facings and the two fifth-edge bounds have
a common lower boundary ray throughout this shape range. -/
theorem saturation_lower_boundary_base_rows (N : NF29 x)
    (hs : N.s < 1) (ht : N.t < 1) (hb : 0 < N.b0)
    (hK : 0 < N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (hd : 0 < ((1-N.t)*(-N.a0)-N.s*N.b0)/
        (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)) :
    ∃ v > 0, let q : Fin 3 → ℝ := ![0,-1,-v]
      0 < saturationRayLinearValue N false q (.inl 1) ∧
      0 < saturationRayLinearValue N false q (.inl 4) ∧
      0 < saturationRayLinearValue N false q (.inr 2) ∧
      0 < saturationRayLinearValue N false q (.inr 3) := by
  obtain ⟨v,hv,hlo,hhi,hdv,hMv⟩ := saturation_lower_boundary_window N hs ht hb hK hd
  let F := s0x_fac29 N.facets
  let q : Fin 3 → ℝ := ![0,-1,-v]
  have hD : 0 < N.D^2 := sq_pos_of_ne_zero N.hD
  have h1v : ⟪F.N 1,x 4-x 6⟫ = -((1-N.s)*N.h0*N.D^2) := by
    rw [show x 4-x 6 = -(x 6-x 4) by abel, inner_neg_right]
    rw [(fourthEdge_reverse_facing_values N).1]
  have h1f : ⟪F.N 1,x 5-x 6⟫ = N.s*N.h0*N.D^2 := by
    rw [← F.hN]
    change N.f015.f (x 5)-N.f015.f (x 6) = _
    dsimp only [NF29.f015,Face16.ofPoly]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  have h4f : ⟪F.N 4,x 5-x 6⟫ = (N.t-1)*N.h2*N.D^2 := by
    rw [← F.hN]
    change N.f124.f (x 5)-N.f124.f (x 6) = _
    dsimp only [NF29.f124,Face16.ofPoly]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  have h1 : ⟪F.N 1,chamberCornerVector x q⟫ < 0 := by
    simp only [q,chamberCornerVector,Matrix.cons_val,zero_smul,zero_add,
      inner_add_right,real_inner_smul_right,h1v,h1f]
    nlinarith only [mul_pos (sub_pos.mpr hlo) (mul_pos N.hh0 hD)]
  have h4v : ⟪F.N 4,x 4-x 6⟫ = N.t*N.h2*N.D^2 := fourth0143_124_edge_facing N
  have h4 : ⟪F.N 4,chamberCornerVector x q⟫ < 0 := by
    simp only [q,chamberCornerVector,Matrix.cons_val,zero_smul,zero_add,
      inner_add_right,real_inner_smul_right,h4v,h4f]
    nlinarith only [mul_pos (sub_pos.mpr hhi) (mul_pos N.hh2 hD)]
  refine ⟨v,hv,?_,?_,?_,?_⟩
  · simpa [saturationRayLinearValue,saturationRayUp,F] using h1
  · simpa [saturationRayLinearValue,saturationRayUp,F] using h4
  · norm_num [saturationRayLinearValue,Matrix.cons_val]
    norm_num at hdv
    linarith only [hdv]
  · have hM : saturation234CutFactor N ≤
        (((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)+
          N.s/(1-N.s))/2 := by
      unfold saturation234CutFactor
      linarith only [min_le_left (N.s/(1-N.s))
        (((1-N.t)*(1-N.a2-N.h2)-N.s*N.b2)/N.D234)]
    have hadapt := (mul_le_mul_of_nonneg_right hM hv.le).trans_lt hMv
    norm_num [saturationRayLinearValue,Matrix.cons_val]
    linarith only [hadapt]


/-- The 234-adapted cut feeds the same pair of length bands used
by the saturation dispatcher. -/
theorem ChamberSaturationRayCover.of_234Cut (N : NF29 x)
    (h : let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
      let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
      let W := -d+fourth0143UpperSlope N*e
      let I := saturationJointInterval N e
      let cut := max I.1 (min I.2 (saturation234Cut N e))
      SaturationRayMenu N e W I.1 cut ∧ SaturationRayMenu N e W cut I.2) :
    ChamberSaturationRayCover N := Or.inr ⟨_,h⟩

/-- The common section lies strictly below the cutoff imposed by the
234 facing, on either side of its horizontal shape sign. -/
theorem saturation_section_lt_234_ratio (N : NF29 x)
    (hs : N.s < 1) (hb0 : 0 < N.b0) (hb2 : N.b2 < 0)
    (hK : 0 < N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t) :
    let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
    let H := (1-N.t)*(1-N.a2-N.h2)-N.s*N.b2
    d < min (N.s/(1-N.s)) (H/N.D234) := by
  intro K d H
  let A := 1-N.a2-N.h2
  let B := -N.b2
  let m := -N.a0
  let S := N.s+N.t-1
  let X := (1-N.t)*m-N.s*N.b0
  have hS : 0 < S := sub_pos.mpr N.hst
  have hK' : 0 < K := hK
  have hs' : 0 < 1-N.s := sub_pos.mpr hs
  have hKd : d*K = X := div_mul_cancel₀ _ hK'.ne'
  have hds : d < N.s/(1-N.s) := by
    apply (lt_div_iff₀ hs').2
    apply lt_of_mul_lt_mul_right _ hK'.le
    have hid : N.s*K-(1-N.s)*X = S*m := by
      dsimp [K,X,m,S,NF29.P0_sp]
      ring
    nlinarith only [hid,congrArg ((1-N.s)*·) hKd,mul_pos hS (neg_pos.mpr N.ha0)]
  refine lt_min hds ((lt_div_iff₀ N.d234).2 ?_)
  by_cases ha : A ≤ 0
  · have hid : (1-N.s)*H-N.s*N.D234 = -S*A := by
      dsimp [H,S,A,NF29.D234]
      ring
    have hV : N.s/(1-N.s)*N.D234 ≤ H := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hs']
      nlinarith only [hid,mul_nonpos_of_nonneg_of_nonpos hS.le ha]
    exact (mul_lt_mul_of_pos_right hds N.d234).trans_le hV
  · apply lt_of_mul_lt_mul_right _ hK'.le
    change (d*N.D234)*K < H*K
    have hid : K*H-X*N.D234 = S*(m*B+N.b0*A) := by
      dsimp [H,K,X,m,B,A,S,NF29.D234,NF29.P0_sp]
      ring
    have hpos : 0 < m*B+N.b0*A := add_pos_of_pos_of_nonneg (mul_pos (neg_pos.mpr N.ha0) (neg_pos.mpr hb2))
      (mul_nonneg hb0.le (le_of_not_ge ha))
    nlinarith only [hid,congrArg (N.D234*·) hKd,mul_pos hS hpos]

/-- The adapted cut stays strictly above the common section and
strictly below both candidate upper bounds. -/
theorem saturation234CutFactor_bounds (N : NF29 x)
    (hs : N.s < 1) (hb0 : 0 < N.b0) (hb2 : N.b2 < 0)
    (hK : 0 < N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t) :
    let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
    let H := (1-N.t)*(1-N.a2-N.h2)-N.s*N.b2
    d < saturation234CutFactor N ∧
      saturation234CutFactor N < min (N.s/(1-N.s)) (H/N.D234) := by
  intro K d H
  have h := saturation_section_lt_234_ratio N hs hb0 hb2 hK
  change d < min (N.s/(1-N.s)) (H/N.D234) at h
  change d < (d+min (N.s/(1-N.s)) (H/N.D234))/2 ∧
    (d+min (N.s/(1-N.s)) (H/N.D234))/2 < min (N.s/(1-N.s)) (H/N.D234)
  constructor <;> linarith only [h]
/-- At the adapted cut, there is a common interval for the three
base-plane facet thresholds and the two lower depth bounds. -/
theorem saturation234_lower_boundary_window (N : NF29 x)
    (hs : N.s < 1) (ht : N.t < 1) (hb0 : 0 < N.b0) (hb2 : N.b2 < 0)
    (hK : 0 < N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (hd : 0 < ((1-N.t)*(-N.a0)-N.s*N.b0)/
        (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)) :
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    let H := (1-N.t)*(1-N.a2-N.h2)-N.s*N.b2
    ∃ v : ℝ, 0 < v ∧ 1-N.s < N.s*v ∧ (1-N.t)*v < N.t ∧ d*v < 1 ∧
      saturation234CutFactor N*v < 1 ∧ N.D234 < H*v := by
  intro d H
  let M := saturation234CutFactor N
  let A := 1-N.a2-N.h2
  let B := -N.b2
  let S := N.s+N.t-1
  have hS : 0 < S := sub_pos.mpr N.hst
  have hs' := sub_pos.mpr hs
  have ht' := sub_pos.mpr ht
  obtain ⟨hdM,hM⟩ := saturation234CutFactor_bounds N hs hb0 hb2 hK
  change d < M at hdM
  change M < min (N.s/(1-N.s)) (H/N.D234) at hM
  have hMpos : 0 < M := hd.trans hdM
  have hH : 0 < H := (mul_pos hMpos N.d234).trans
    ((lt_div_iff₀ N.d234).mp (hM.trans_le (min_le_right _ _)))
  have h234t : N.D234/H < N.t/(1-N.t) := by
    rw [div_lt_div_iff₀ hH ht']
    have he : N.t*H-N.D234*(1-N.t) = S*B := by dsimp [H,S,B,NF29.D234]; ring
    change N.D234*(1-N.t) < N.t*H
    linarith only [he,mul_pos hS (neg_pos.mpr hb2)]
  have h234M : N.D234/H < 1/M := by
    rw [div_lt_div_iff₀ hH hMpos,one_mul,mul_comm N.D234 M]
    exact (lt_div_iff₀ N.d234).mp (hM.trans_le (min_le_right _ _))
  have h015t : (1-N.s)/N.s < N.t/(1-N.t) :=
    (div_lt_div_iff₀ N.hs ht').mpr (by nlinarith only [N.hst])
  have h015M : (1-N.s)/N.s < 1/M := by
    rw [div_lt_div_iff₀ N.hs hMpos,one_mul,mul_comm (1-N.s) M]
    exact (lt_div_iff₀ hs').mp (hM.trans_le (min_le_left _ _))
  obtain ⟨v,hlo,hhi⟩ := exists_between
    (lt_min (max_lt h015t h234t) (max_lt h015M h234M))
  have hvlo := (le_max_left _ _).trans_lt hlo
  have hv : 0 < v := (div_pos hs' N.hs).trans hvlo
  have hM1 : M*v < 1 := by
    simpa only [mul_comm] using (lt_div_iff₀ hMpos).mp (hhi.trans_le (min_le_right _ _))
  exact ⟨v,hv,by simpa only [mul_comm] using (div_lt_iff₀ N.hs).mp hvlo,
    by simpa only [mul_comm] using (lt_div_iff₀ ht').mp (hhi.trans_le (min_le_left _ _)),
    (mul_le_mul_of_nonneg_right hdM.le hv.le).trans_lt hM1,hM1,
    by simpa only [mul_comm] using (div_lt_iff₀ hH).mp ((le_max_right _ _).trans_lt hlo)⟩

private theorem saturation_boundary_234_facings (N : NF29 x) :
    let F := s0x_fac29 N.facets
    ⟪F.N 6,x 4-x 6⟫ = N.D234*N.D^2 ∧
    ⟪F.N 6,x 5-x 6⟫ = ((N.t-1)*(1-N.a2-N.h2)+N.s*N.b2)*N.D^2 := by
  intro F
  constructor
  · rw [← F.hN]
    change N.f234.f (x 4)-N.f234.f (x 6) = _
    dsimp only [NF29.f234, Face16.ofPoly, NF29.D234]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  · rw [← F.hN]
    change N.f234.f (x 5)-N.f234.f (x 6) = _
    dsimp only [NF29.f234,Face16.ofPoly]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring

/-- If the horizontal 234 coefficient is nonpositive, the strict
234 lower threshold for the boundary ray lies below both the 124
upper threshold and the 65 depth threshold. -/
theorem saturation_lower_boundary_234_threshold (N : NF29 x)
    (hs : N.s < 1) (ht : N.t < 1) (hA : 1-N.a2-N.h2 ≤ 0) (hb2 : N.b2 < 0)
    (hd : 0 < ((1-N.t)*(-N.a0)-N.s*N.b0)/
        (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t))
    (hdV : ((1-N.t)*(-N.a0)-N.s*N.b0)/
        (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t) < N.s/(1-N.s)) :
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/
      (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    let M := (d+N.s/(1-N.s))/2
    let F := s0x_fac29 N.facets
    let w := -⟪F.N 6,x 5-x 6⟫
    0 < w ∧ ⟪F.N 6,x 4-x 6⟫/w < min (1/M) (N.t/(1-N.t)) := by
  intro d M F w
  let A := 1-N.a2-N.h2
  let B := -N.b2
  let S := N.s+N.t-1
  let V := N.s/(1-N.s)
  let H := (1-N.t)*A+N.s*B
  have hS : 0 < S := sub_pos.mpr N.hst
  have hs' := sub_pos.mpr hs
  have ht' := sub_pos.mpr ht
  have hD : 0 < N.D^2 := sq_pos_of_ne_zero N.hD
  have hM : 0 < M := half_pos (add_pos hd (div_pos N.hs hs'))
  have hMV : M < V := by change d < V at hdV; change (d+V)/2 < V; linarith only [hdV]
  have hD234 : N.D234 = N.t*A+(1-N.s)*B := by dsimp [NF29.D234,A,B]; ring
  have hV : V*N.D234 ≤ H := by
    dsimp only [V]
    rw [div_mul_eq_mul_div,div_le_iff₀ hs']
    nlinarith only [congrArg (N.s*·) hD234, mul_nonneg hS.le (neg_nonneg.mpr hA)]
  have hMH : M*N.D234 < H :=
    (mul_lt_mul_of_pos_right hMV N.d234).trans_le hV
  have hH : 0 < H := (mul_pos hM N.d234).trans hMH
  have hTH : (1-N.t)*N.D234 < N.t*H := by
    nlinarith only [congrArg ((1-N.t)*·) hD234,mul_pos hS (neg_pos.mpr hb2)]
  obtain ⟨hv,hf⟩ := saturation_boundary_234_facings N
  have hw : w = H*N.D^2 := by change -⟪F.N 6,x 5-x 6⟫ = _; rw [hf]; dsimp [H,A,B]; ring
  have hwpos : 0 < w := hw.symm ▸ mul_pos hH hD
  refine ⟨hwpos,lt_min ?_ ?_⟩
  · rw [div_lt_div_iff₀ hwpos hM, hw, hv]
    nlinarith only [mul_lt_mul_of_pos_right hMH hD]
  · rw [div_lt_div_iff₀ hwpos ht', hw, hv]
    nlinarith only [mul_lt_mul_of_pos_right hTH hD]

/-- The sign of the horizontal shape coefficient decides which of
015 and 234 gives the stronger lower threshold. -/
theorem saturation_lower_boundary_234_le_015_iff (N : NF29 x)
    (hw : 0 < -⟪(s0x_fac29 N.facets).N 6,x 5-x 6⟫) :
    ⟪(s0x_fac29 N.facets).N 6,x 4-x 6⟫/(-⟪(s0x_fac29 N.facets).N 6,x 5-x 6⟫)
      ≤ (1-N.s)/N.s ↔ 1-N.a2-N.h2 ≤ 0 := by
  let A := 1-N.a2-N.h2
  let S := N.s+N.t-1
  have hS : 0 < S := sub_pos.mpr N.hst
  have hD : 0 < N.D^2 := sq_pos_of_ne_zero N.hD
  obtain ⟨hv,hf⟩ := saturation_boundary_234_facings N
  rw [div_le_div_iff₀ hw N.hs, hv, hf]
  have he : (1-N.s)*(-(((N.t-1)*A+N.s*N.b2)*N.D^2)) -
      (N.D234*N.D^2)*N.s = (-(S*A))*N.D^2 := by
    dsimp [A,S,NF29.D234]
    ring
  change (N.D234*N.D^2)*N.s ≤ (1-N.s)*(-(((N.t-1)*A+N.s*N.b2)*N.D^2)) ↔ A ≤ 0
  rw [← sub_nonneg, he, mul_nonneg_iff_of_pos_right hD, neg_nonneg]
  calc
    S*A ≤ 0 ↔ S*A ≤ S*0 := by rw [mul_zero]
    _ ↔ A ≤ 0 := mul_le_mul_iff_of_pos_left hS

open Chamber234Cert in
/-- In the nonpositive shape sector, a base-plane ray beyond the 015
threshold already has the strict 234 facing. -/
theorem saturation_lower_boundary_234_of_015_threshold (N : NF29 x) (v : ℝ)
    (hw : 0 < -⟪(s0x_fac29 N.facets).N 6,x 5-x 6⟫)
    (hA : 1-N.a2-N.h2 ≤ 0) (hv : (1-N.s)/N.s < v) :
    0 < saturationRayLinearValue N false ![0,-1,-v] (.inl 6) := by
  have h := ((saturation_lower_boundary_234_le_015_iff N hw).2 hA).trans_lt hv
  have h' := (div_lt_iff₀ hw).mp h
  norm_num [saturationRayLinearValue,saturationRayUp,chamberCornerVector,Matrix.cons_val,
    inner_add_right,real_inner_smul_right]
  have hvrev : ⟪(s0x_fac29 N.facets).N 6,x 6-x 4⟫ =
      -⟪(s0x_fac29 N.facets).N 6,x 4-x 6⟫ := by
    rw [show x 6-x 4 = -(x 4-x 6) by abel,inner_neg_right]
  nlinarith only [h',hvrev]


/-- The nontrivial 234-to-65 threshold comparison reduces to one
polynomial inequality in the shape. -/
theorem saturation_lower_boundary_234_lt_65_iff (N : NF29 x)
    (hs : N.s < 1)
    (hK : 0 < N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (hw : 0 < -⟪(s0x_fac29 N.facets).N 6,x 5-x 6⟫)
    (hM : let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
      0 < (d+N.s/(1-N.s))/2) :
    let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
    let M := (d+N.s/(1-N.s))/2
    ⟪(s0x_fac29 N.facets).N 6,x 4-x 6⟫/(-⟪(s0x_fac29 N.facets).N 6,x 5-x 6⟫)
      < 1/M ↔ 2*K*(1-N.a2-N.h2) < (-N.a0)*N.D234 := by
  intro K d M
  let A := 1-N.a2-N.h2
  let B := -N.b2
  let S := N.s+N.t-1
  let X := (1-N.t)*(-N.a0)-N.s*N.b0
  let H := (1-N.t)*A+N.s*B
  let T := (1-N.s)*K*2
  have hK' : 0 < K := hK
  have hT : 0 < T := mul_pos (mul_pos (sub_pos.mpr hs) hK') (by norm_num)
  have hS : 0 < S := sub_pos.mpr N.hst
  have hD : 0 < N.D^2 := sq_pos_of_ne_zero N.hD
  have hKd : d*K = X := div_mul_cancel₀ _ hK'.ne'
  have hMT : M*T = (1-N.s)*X+N.s*K := by
    calc
      M*T = (1-N.s)*(d*K)+(N.s/(1-N.s)*(1-N.s))*K := by dsimp only [M,T]; ring
      _ = _ := by rw [hKd,div_mul_cancel₀ _ (sub_pos.mpr hs).ne']
  have hid : T*H-((1-N.s)*X+N.s*K)*N.D234 =
      S*((-N.a0)*N.D234-2*K*A) := by
    dsimp [T,H,K,S,X,A,B,NF29.D234,NF29.P0_sp]
    ring
  have hid' : T*(H-M*N.D234) = S*((-N.a0)*N.D234-2*K*A) := by
    linear_combination hid-N.D234*hMT
  obtain ⟨hv,hf⟩ := saturation_boundary_234_facings N
  have he : -⟪(s0x_fac29 N.facets).N 6,x 5-x 6⟫ = H*N.D^2 := by rw [hf]; dsimp [H,A,B]; ring
  rw [div_lt_div_iff₀ hw hM,hv,he,one_mul]
  have hfac : (N.D234*N.D^2)*M < H*N.D^2 ↔ 0 < H-M*N.D234 := by
    rw [show (N.D234*N.D^2)*M = (M*N.D234)*N.D^2 by ring,
      mul_lt_mul_iff_of_pos_right hD, sub_pos]
  have ht' : (0 < T*(H-M*N.D234)) ↔ 0 < H-M*N.D234 := mul_pos_iff_of_pos_left hT
  rw [hfac, ← ht',hid',mul_pos_iff_of_pos_left hS,sub_pos]

open Chamber234Cert in
/-- At zero coupling the lower 24 depth comparison factors on the
boundary ray. Its shape factor is independent of the ray slope. -/
theorem saturation_lower24_zero_factor (N : NF29 x) (v : ℝ)
    (hK : 0 < N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t) :
    let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
    let q : Fin 3 → ℝ := ![0,-1,-v]
    (N.t*K)*saturationRayLinearValue N false q (.inr 5) =
      (1-d*v)*(N.s+N.t-1)*(N.b0*N.D234-K*(N.b2+N.t*N.h2)) := by
  intro K d q
  let X := (1-N.t)*(-N.a0)-N.s*N.b0
  let J := NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t-(N.s+N.t-1)
  have hK' : 0 < K := hK
  have hKd : d*K = X := div_mul_cancel₀ _ hK'.ne'
  have hid : N.t*(K*J-X*N.D234) =
      (N.s+N.t-1)*(N.b0*N.D234-K*(N.b2+N.t*N.h2)) := by
    dsimp [K,J,X,NF29.D234,NF29.P0_sp,NF29.P2_sp]
    ring
  have hv : saturationRayLinearValue N false q (.inr 5) =
      (1-d*v)*(J-d*N.D234) := by
    norm_num [saturationRayLinearValue,saturationEndpointValues,saturationPlaneComparison,
      saturationPlaneRows,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,
      Matrix.cons_val,q,J,NF29.S_sp]
    dsimp only [d,K]
    ring
  rw [hv]
  linear_combination (1-d*v)*hid-(1-d*v)*N.t*N.D234*hKd

/-- On the lower boundary, the zero-coupling 24 row is equivalent to
a single polynomial comparison for every slope satisfying 46. -/
theorem saturation_lower24_zero_iff (N : NF29 x) (v : ℝ)
    (hK : 0 < N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (hv : let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      ((1-N.t)*(-N.a0)-N.s*N.b0)/K*v < 1) :
    0 < saturationRayLinearValue N false ![0,-1,-v] (.inr 5) ↔
      (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*(N.b2+N.t*N.h2) <
        N.b0*N.D234 := by
  have he := saturation_lower24_zero_factor N v hK
  dsimp only at he hv
  rw [← mul_pos_iff_of_pos_left (mul_pos N.ht hK),he,
    mul_pos_iff_of_pos_left (mul_pos (sub_pos.mpr hv) (sub_pos.mpr N.hst)),sub_pos]

/-- The 124 axial coefficient's nonpositive half-space satisfies
the zero-coupling comparison throughout the common boundary interval. -/
theorem saturation_lower24_zero_of_124_nonpos (N : NF29 x) (v : ℝ)
    (hb0 : 0 < N.b0) (h124 : N.b2+N.t*N.h2 ≤ 0)
    (hK : 0 < N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (hv : let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      ((1-N.t)*(-N.a0)-N.s*N.b0)/K*v < 1) :
    0 < saturationRayLinearValue N false ![0,-1,-v] (.inr 5) :=
  (saturation_lower24_zero_iff N v hK hv).2
    ((mul_nonpos_of_nonneg_of_nonpos hK.le h124).trans_lt (mul_pos hb0 N.d234))

open Chamber234Cert in
/-- At the far coupling endpoint on the zero tangent, the boundary
ray's depth gap is affine in its fifth-edge slope. -/
theorem saturation_lower24_far_value (N : NF29 x) (v : ℝ) :
    let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let F := N.s*N.b0-N.t*N.a0
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
    let r := fourth0143UpperSlope N
    let E := F*d/(K+r*F)
    let J := NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t-(N.s+N.t-1)
    saturationRayLinearValue N false ![0,-1,-v] (.inr 6) =
      (1-d*v)*(J-d*N.D234) +
        E*(r*N.D234+v*(r*(J-2*d*N.D234)-(N.s+N.t-1)*N.h2)) := by
  intro K F d r E J
  norm_num [saturationRayLinearValue,saturationEndpointValues,saturationPlaneComparison,
    saturationPlaneRows,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,
    Matrix.cons_val,NF29.S_sp]
  dsimp only [J,E,d,r,F,K]
  ring

private theorem exists_between_of_left_pos {a b : ℝ} (hab : a < b)
    (f : ℝ → ℝ) (hf : Continuous f) (ha : 0 < f a) :
    ∃ v, a < v ∧ v < b ∧ 0 < f v := by
  have ho : IsOpen {v | 0 < f v} := isOpen_lt continuous_const hf
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ho a ha
  obtain ⟨v,hav,hvb⟩ := exists_between (lt_min hab (lt_add_of_pos_right a hε))
  refine ⟨v,hav,hvb.trans_le (min_le_left _ _),he ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hav)]
  have h := hvb.trans_le (min_le_right b (a+ε))
  linarith only [h]

/-- With the zero-coupling shape margin, it suffices to check the
far 24 endpoint at the left edge of the common boundary interval. -/
theorem saturation_lower24_endpoint_window (N : NF29 x)
    (hs : N.s < 1) (ht : N.t < 1) (hb0 : 0 < N.b0) (hb2 : N.b2 < 0)
    (hK : 0 < N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (hd : 0 < ((1-N.t)*(-N.a0)-N.s*N.b0)/
        (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t))
    (hm : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*(N.b2+N.t*N.h2) <
      N.b0*N.D234)
    (hfar : let H := (1-N.t)*(1-N.a2-N.h2)-N.s*N.b2
      let v := max ((1-N.s)/N.s) (N.D234/H)
      0 < saturationRayLinearValue N false ![0,-1,-v] (.inr 6)) :
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    let H := (1-N.t)*(1-N.a2-N.h2)-N.s*N.b2
    ∃ v : ℝ, 0 < v ∧ 1-N.s < N.s*v ∧ (1-N.t)*v < N.t ∧ d*v < 1 ∧
      saturation234CutFactor N*v < 1 ∧ N.D234 < H*v ∧
      0 < saturationRayLinearValue N false ![0,-1,-v] (.inr 5) ∧
      0 < saturationRayLinearValue N false ![0,-1,-v] (.inr 6) := by
  intro d H
  let M := saturation234CutFactor N
  let a := max ((1-N.s)/N.s) (N.D234/H)
  let f := fun v : ℝ => saturationRayLinearValue N false ![0,-1,-v] (.inr 6)
  obtain ⟨w,hw,hsw,htw,hdw,hMw,hHw⟩ := saturation234_lower_boundary_window N hs ht hb0 hb2 hK hd
  change N.D234 < H*w at hHw
  have hH : 0 < H := pos_of_mul_pos_left (N.d234.trans hHw) hw.le
  have hw₁ : (1-N.s)/N.s < w := (div_lt_iff₀ N.hs).2 (by simpa only [mul_comm] using hsw)
  have hw₂ : N.D234/H < w := (div_lt_iff₀ hH).2 (by simpa only [mul_comm] using hHw)
  have hf : Continuous f := by
    dsimp only [f]
    simp_rw [saturation_lower24_far_value]
    fun_prop
  obtain ⟨v,hav,hvw,hfv⟩ := exists_between_of_left_pos (max_lt hw₁ hw₂) f hf hfar
  have hv₁ : (1-N.s)/N.s < v := (le_max_left _ _).trans_lt hav
  have hv₂ : N.D234/H < v := (le_max_right _ _).trans_lt hav
  have hv : 0 < v := (div_pos (sub_pos.mpr hs) N.hs).trans hv₁
  have hdv : d*v < 1 := (mul_le_mul_of_nonneg_left hvw.le hd.le).trans_lt hdw
  have hM : 0 < M := hd.trans (saturation234CutFactor_bounds N hs hb0 hb2 hK).1
  exact ⟨v,hv,by simpa only [mul_comm] using (div_lt_iff₀ N.hs).mp hv₁,
    (mul_le_mul_of_nonneg_left hvw.le (sub_nonneg.mpr ht.le)).trans_lt htw,
    hdv,(mul_le_mul_of_nonneg_left hvw.le hM.le).trans_lt hMw,
    by simpa only [mul_comm] using (div_lt_iff₀ hH).mp hv₂,
    (saturation_lower24_zero_iff N v hK hdv).2 hm,hfv⟩

/-- A lower ray can be constructed from the rows at the left edge
of its slope interval. A vanishing row must open either as the
slope enters the interval or under the subsequent inward perturbation. -/
theorem saturationRayAffineFeasible_lower_of_left (N : NF29 x) (a : ℝ)
    (h : ∀ i : Fin 9 ⊕ Fin 9,
      let f := fun u v => saturationRayLinearValue N false ![u,-1,-v] i
      let c := f 0 a
      let b := f 0 (a+1)-c
      0 < c ∨ (c = 0 ∧ (0 < b ∨ (b = 0 ∧ 0 < f 1 a-c)))) :
    SaturationRayAffineFeasible N false := by
  let f := fun u v i => saturationRayLinearValue N false ![u,-1,-v] i
  let c := f 0 a
  let b := fun i => f 0 (a+1) i-c i
  let m := fun i => f 1 a i-c i
  let opens := fun i => b i = 0 ∧ c i = 0 ∧ 0 < m i
  classical
  have hb : Minimality.GenericAffineFeas.PositiveAffineBoundary m b c := by
    apply Minimality.GenericAffineFeas.PositiveAffineInterval.of_boundary
    intro i
    change 0 < (if opens i then 1 else c i) ∨
      ((if opens i then 1 else c i) = 0 ∧ 0 < if opens i then 0 else b i)
    have hi := h i
    change 0 < c i ∨ (c i = 0 ∧ (0 < b i ∨ (b i = 0 ∧ 0 < m i))) at hi
    rcases hi with hc | ⟨hc,hs | ⟨hs,hm⟩⟩
    · by_cases hi : opens i
      · exact Or.inl (by simp [hi])
      · exact Or.inl (by simpa only [ite_eq_right hi] using hc)
    · by_cases hi : opens i
      · exact Or.inl (by simp [hi])
      · exact Or.inr (by simpa only [ite_eq_right hi] using And.intro hc hs)
    · have hi : opens i := ⟨hs,hc,hm⟩
      exact Or.inl (by simp [hi])
  obtain ⟨u,_,v,_,hv⟩ := Minimality.GenericAffineFeas.PositiveAffineBoundary.exists_pos hb
  refine (saturationRayAffineFeasible_iff N false).2 ⟨u,-(a+v),fun i => ?_⟩
  have he (u v : ℝ) :
      f u v i = f 0 0 i + u*(f 1 0 i-f 0 0 i)+v*(f 0 1 i-f 0 0 i) := by
    have he := saturationRayLinearValue_affine N false i u (-v)
    have he' : f u v i = f 0 0 i + u*(f 1 0 i-f 0 0 i)+(-v)*(f 0 (-1) i-f 0 0 i) := by
      simpa only [f,neg_neg,neg_zero] using he
    have he₂ := saturationRayLinearValue_affine N false i 0 (-1)
    have he₂' : f 0 1 i = f 0 0 i + 0*(f 1 0 i-f 0 0 i)+(-1)*(f 0 (-1) i-f 0 0 i) := by
      simpa only [f,neg_neg,neg_zero] using he₂
    linear_combination he'-v*he₂'
  have hi : f u (a+v) i = c i+u*m i+v*b i := by
    dsimp only [c,m,b]
    rw [he u (a+v),he 0 (a+1),he 0 a,he 1 a]
    ring
  change 0 < f u (a+v) i
  rw [hi]
  exact hv i

/-- The facets through the opposite edge give two strict signs and
one sign opened by the first ray coefficient. -/
theorem saturation_lower_edge_facings (N : NF29 x) (v : ℝ) (hv : 0 < v) :
    let f := fun u v i => saturationRayLinearValue N false ![u,-1,-v] i
    0 < f 0 v (.inl 7) ∧ 0 < f 0 v (.inl 8) ∧
      (∀ w, f 0 w (.inl 5) = 0) ∧ 0 < f 1 v (.inl 5) := by
  intro f
  let F := s0x_fac29 N.facets
  have h74 : ⟪F.N 7,x 4-x 6⟫ = 0 := by
    rw [← F.hN]
    change N.f346.f (x 4)-N.f346.f (x 6) = _
    rw [N.f346.zero 4 (by decide),N.f346.zero 6 (by decide),sub_zero]
  have h75 : ⟪F.N 7,x 5-x 6⟫ < 0 := by
    rw [← F.hN]
    change N.f346.f (x 5)-N.f346.f (x 6) < _
    rw [N.f346.zero 6 (by decide),sub_zero]
    exact N.f346.neg 5 (by decide)
  have h84 : ⟪F.N 8,x 4-x 6⟫ < 0 := by
    rw [← F.hN]
    change N.f356.f (x 4)-N.f356.f (x 6) < _
    rw [N.f356.zero 6 (by decide),sub_zero]
    exact N.f356.neg 4 (by decide)
  have h85 : ⟪F.N 8,x 5-x 6⟫ = 0 := by
    rw [← F.hN]
    change N.f356.f (x 5)-N.f356.f (x 6) = _
    rw [N.f356.zero 5 (by decide),N.f356.zero 6 (by decide),sub_zero]
  have h53 : ⟪F.N 5,x 3-x 6⟫ < 0 := by
    rw [← F.hN]
    change N.f1456.f (x 3)-N.f1456.f (x 6) < _
    rw [N.f1456.zero 6 (by decide),sub_zero]
    exact N.f1456.neg 3 (by decide)
  have h54 : ⟪F.N 5,x 4-x 6⟫ = 0 := by
    rw [← F.hN]
    change N.f1456.f (x 4)-N.f1456.f (x 6) = _
    rw [N.f1456.zero 4 (by decide),N.f1456.zero 6 (by decide),sub_zero]
  have h55 : ⟪F.N 5,x 5-x 6⟫ = 0 := by
    rw [← F.hN]
    change N.f1456.f (x 5)-N.f1456.f (x 6) = _
    rw [N.f1456.zero 5 (by decide),N.f1456.zero 6 (by decide),sub_zero]
  have hr : x 6-x 4 = -(x 4-x 6) := by abel
  refine ⟨?_,?_,fun w => ?_,?_⟩
  · norm_num [f,F,saturationRayLinearValue,saturationRayUp,chamberCornerVector,Matrix.cons_val,
      inner_add_right,real_inner_smul_right,h74,h75]
    rw [hr, inner_neg_right,h74,neg_zero]
    exact mul_neg_of_pos_of_neg hv h75
  · norm_num [f,F,saturationRayLinearValue,saturationRayUp,chamberCornerVector,Matrix.cons_val,
      inner_add_right,real_inner_smul_right,h84,h85]
    rw [hr,inner_neg_right]
    exact neg_pos.mpr h84
  · norm_num [f,F,saturationRayLinearValue,saturationRayUp,chamberCornerVector,Matrix.cons_val,
      inner_add_right,real_inner_smul_right,h54,h55]
    rw [hr,inner_neg_right,h54,neg_zero]
  · norm_num [f,F,saturationRayLinearValue,saturationRayUp,chamberCornerVector,Matrix.cons_val,
      inner_add_right,real_inner_smul_right,h53,h54,h55]
    rw [hr,inner_neg_right,h54,neg_zero,neg_zero]
    exact h53

private theorem saturation_lower_012_023_facings (N : NF29 x) (v : ℝ)
    (hlo : 1-N.s ≤ N.s*v) (hhi : (1-N.t)*v < N.t)
    (hG : N.dG < 0) (hG4 : N.dG4 ≤ 0) :
    0 < saturationRayLinearValue N false ![0,-1,-v] (.inl 0) ∧
    0 < saturationRayLinearValue N false ![0,-1,-v] (.inl 2) := by
  let F := s0x_fac29 N.facets
  obtain ⟨_,_,h0v,h2v⟩ := fourthEdge_reverse_facing_values N
  have h0f : ⟪F.N 0,x 5-x 6⟫ = (N.s*N.P5-(1-N.t)*N.P4)*N.D^2 := by
    rw [← F.hN]
    change N.f012.f (x 5)-N.f012.f (x 6) = _
    dsimp only [NF29.f012,Face16.ofPoly,NF29.P4,NF29.P5]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  have h2f : ⟪F.N 2,x 5-x 6⟫ = (N.s*N.dG4-(1-N.t)*N.dG)*N.D^2 := by
    rw [← F.hN]
    change N.f023.f (x 5)-N.f023.f (x 6) = _
    dsimp only [NF29.f023,Face16.ofPoly,NF29.dG4,NF29.dG]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  dsimp only [F] at h0f h2f
  have hP4 : 0 < N.P4 := by dsimp only [NF29.P4]; linarith only [N.hF5]
  have hP5 : 0 < N.P5 := by dsimp only [NF29.P5]; linarith only [N.hF4]
  have hD : 0 < N.D^2 := sq_pos_of_ne_zero N.hD
  have h0 : 0 < (N.s*v-(1-N.s))*N.P5 + (N.t-(1-N.t)*v)*N.P4 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hlo) hP5.le)
      (mul_pos (sub_pos.mpr hhi) hP4)
  have h2 : 0 < ((1-N.s)-N.s*v)*N.dG4+((1-N.t)*v-N.t)*N.dG :=
    add_pos_of_nonneg_of_pos (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlo) hG4)
      (mul_pos_of_neg_of_neg (sub_neg.mpr hhi) hG)
  constructor
  · norm_num [saturationRayLinearValue,saturationRayUp,chamberCornerVector,Matrix.cons_val,
      inner_add_right,real_inner_smul_right,h0v,h0f]
    nlinarith only [mul_pos h0 hD]
  · norm_num [saturationRayLinearValue,saturationRayUp,chamberCornerVector,Matrix.cons_val,
      inner_add_right,real_inner_smul_right,h2v,h2f]
    nlinarith only [mul_pos h2 hD]

private theorem saturation_lower_012_023_facings_closed (N : NF29 x) (v : ℝ)
    (hlo : 1-N.s ≤ N.s*v) (hhi : (1-N.t)*v ≤ N.t)
    (hG : N.dG < 0) (hG4 : N.dG4 ≤ 0) :
    0 ≤ saturationRayLinearValue N false ![0,-1,-v] (.inl 0) ∧
    0 ≤ saturationRayLinearValue N false ![0,-1,-v] (.inl 2) := by
  let F := s0x_fac29 N.facets
  obtain ⟨_,_,h0v,h2v⟩ := fourthEdge_reverse_facing_values N
  have h0f : ⟪F.N 0,x 5-x 6⟫ = (N.s*N.P5-(1-N.t)*N.P4)*N.D^2 := by
    rw [← F.hN]
    change N.f012.f (x 5)-N.f012.f (x 6) = _
    dsimp only [NF29.f012,Face16.ofPoly,NF29.P4,NF29.P5]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  have h2f : ⟪F.N 2,x 5-x 6⟫ = (N.s*N.dG4-(1-N.t)*N.dG)*N.D^2 := by
    rw [← F.hN]
    change N.f023.f (x 5)-N.f023.f (x 6) = _
    dsimp only [NF29.f023,Face16.ofPoly,NF29.dG4,NF29.dG]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  dsimp only [F] at h0f h2f
  have hP4 : 0 < N.P4 := by dsimp only [NF29.P4]; linarith only [N.hF5]
  have hP5 : 0 < N.P5 := by dsimp only [NF29.P5]; linarith only [N.hF4]
  have hD : 0 < N.D^2 := sq_pos_of_ne_zero N.hD
  have h0 : 0 ≤ (N.s*v-(1-N.s))*N.P5 + (N.t-(1-N.t)*v)*N.P4 :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hlo) hP5.le)
      (mul_nonneg (sub_nonneg.mpr hhi) hP4.le)
  have h2 : 0 ≤ ((1-N.s)-N.s*v)*N.dG4+((1-N.t)*v-N.t)*N.dG :=
    add_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlo) hG4)
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hhi) hG.le)
  constructor
  · norm_num [saturationRayLinearValue,saturationRayUp,chamberCornerVector,Matrix.cons_val,
      inner_add_right,real_inner_smul_right,h0v,h0f]
    nlinarith only [mul_nonneg h0 hD.le]
  · norm_num [saturationRayLinearValue,saturationRayUp,chamberCornerVector,Matrix.cons_val,
      inner_add_right,real_inner_smul_right,h2v,h2f]
    nlinarith only [mul_nonneg h2 hD.le]

private theorem saturation_lower_035_facing (N : NF29 x) (v : ℝ)
    (ht : N.t < 1) (hb0 : 0 < N.b0) (hh : 1 < N.h0)
    (hhi : (1-N.t)*v ≤ N.t) :
    0 < saturationRayLinearValue N false ![0,-1,-v] (.inl 3) := by
  let F := s0x_fac29 N.facets
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let A := (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0
  have hD : 0 < D := N.d035
  have h3v : ⟪F.N 3,x 6-x 4⟫ = A*N.D^2 :=
    (fourthEdge_reverse_facing_values N).2.1
  have h3f : ⟪F.N 3,x 5-x 6⟫ = D*N.D^2 := by
    rw [← (fourth0143_035_axial_facing N)]
    change ⟪F.N 3,x 5-x 6⟫ = ⟪F.N 3,x 3-x 6⟫
    simp only [← F.hN]
    change N.f035.f (x 5)-N.f035.f (x 6) =
      N.f035.f (x 3)-N.f035.f (x 6)
    rw [N.f035.zero 5 (by decide),N.f035.zero 3 (by decide)]
  have hid : (1-N.t)*A-N.t*D = (N.s+N.t-1)*(N.b0+N.h0-1) := by
    dsimp [A,D,NF29.D035_sp]
    ring
  have hp : 0 < A-v*D := by
    apply pos_of_mul_pos_left _ (sub_nonneg.mpr ht.le)
    nlinarith only [hid,mul_pos (sub_pos.mpr N.hst)
      (show 0 < N.b0+N.h0-1 by linarith only [hb0,hh]),
      mul_nonneg (sub_nonneg.mpr hhi) hD.le]
  dsimp only [F] at h3v h3f
  norm_num [saturationRayLinearValue,saturationRayUp,chamberCornerVector,Matrix.cons_val,
    inner_add_right,real_inner_smul_right,h3v,h3f]
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right (sub_pos.mp hp) (sq_pos_of_ne_zero N.hD)

private theorem saturation_lower_threshold_values (N : NF29 x) (v : ℝ) :
    let f := fun i => saturationRayLinearValue N false ![0,-1,-v] (.inl i)
    let H := (1-N.t)*(1-N.a2-N.h2)-N.s*N.b2
    f 1 = (N.s*v-(1-N.s))*(N.h0*N.D^2) ∧
    f 4 = (N.t-(1-N.t)*v)*(N.h2*N.D^2) ∧
    f 6 = (H*v-N.D234)*N.D^2 := by
  intro f H
  let F := s0x_fac29 N.facets
  have h1v : ⟪F.N 1,x 4-x 6⟫ = -((1-N.s)*N.h0*N.D^2) := by
    rw [show x 4-x 6 = -(x 6-x 4) by abel, inner_neg_right]
    rw [(fourthEdge_reverse_facing_values N).1]
  have h1f : ⟪F.N 1,x 5-x 6⟫ = N.s*N.h0*N.D^2 := by
    rw [← F.hN]
    change N.f015.f (x 5)-N.f015.f (x 6) = _
    dsimp only [NF29.f015,Face16.ofPoly]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  have h4f : ⟪F.N 4,x 5-x 6⟫ = (N.t-1)*N.h2*N.D^2 := by
    rw [← F.hN]
    change N.f124.f (x 5)-N.f124.f (x 6) = _
    dsimp only [NF29.f124,Face16.ofPoly]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  have h4v : ⟪F.N 4,x 4-x 6⟫ = N.t*N.h2*N.D^2 := fourth0143_124_edge_facing N
  obtain ⟨h6v,h6f⟩ := saturation_boundary_234_facings N
  dsimp only [F] at h1v h1f h4v h4f
  have hr : x 6-x 4 = -(x 4-x 6) := by abel
  refine ⟨?_,?_,?_⟩ <;>
    norm_num [f,saturationRayLinearValue,saturationRayUp,chamberCornerVector,Matrix.cons_val,
      inner_add_right,real_inner_smul_right,h1v,h1f,h4v,h4f,h6v,h6f,H] <;>
    simp only [hr,inner_neg_right,h1v,h4v,h6v] <;> ring

open Chamber234Cert in
private theorem saturation_lower24_length_value (N : NF29 x) (v : ℝ) :
    saturationRayLinearValue N false ![0,-1,-v] (.inr 4) = v*N.D234 := by
  norm_num [saturationRayLinearValue,saturationEndpointValues,saturationPlaneComparison,
    saturationPlaneRows,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val]
  ring

/-- On the common left edge all signed facings follow from the
shape signs and the interval. Only two depth comparisons remain. -/
theorem saturationRayAffineFeasible_lower_of_shape_rows (N : NF29 x)
    (hs : N.s < 1) (ht : N.t < 1) (hb0 : 0 < N.b0) (hb2 : N.b2 < 0)
    (hK : 0 < N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (hd : 0 < ((1-N.t)*(-N.a0)-N.s*N.b0)/
      (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t))
    (hh : 1 < N.h0) (hG : N.dG < 0) (hG4 : N.dG4 ≤ 0)
    (hm : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*(N.b2+N.t*N.h2) <
      N.b0*N.D234)
    (hrows : let H := (1-N.t)*(1-N.a2-N.h2)-N.s*N.b2
      let a := max ((1-N.s)/N.s) (N.D234/H)
      0 < saturationRayLinearValue N false ![0,-1,-a] (.inr 6)) :
    SaturationRayAffineFeasible N false := by
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
  let H := (1-N.t)*(1-N.a2-N.h2)-N.s*N.b2
  let a := max ((1-N.s)/N.s) (N.D234/H)
  let f := fun u v i => saturationRayLinearValue N false ![u,-1,-v] i
  have hfar := hrows
  obtain ⟨w,hw,hsw,htw,hdw,hMw,hHw⟩ := saturation234_lower_boundary_window N hs ht hb0 hb2 hK hd
  change N.D234 < H*w at hHw
  have hH : 0 < H := pos_of_mul_pos_left (N.d234.trans hHw) hw.le
  have haw : a < w := max_lt
    ((div_lt_iff₀ N.hs).2 (by simpa only [mul_comm] using hsw))
    ((div_lt_iff₀ hH).2 (by simpa only [mul_comm] using hHw))
  have ha : 0 < a := (div_pos (sub_pos.mpr hs) N.hs).trans_le (le_max_left _ _)
  have hsa : 1-N.s ≤ N.s*a := by
    simpa only [mul_comm] using (div_le_iff₀ N.hs).mp (le_max_left ((1-N.s)/N.s) (N.D234/H))
  have hHa : N.D234 ≤ H*a := by
    simpa only [mul_comm] using (div_le_iff₀ hH).mp (le_max_right ((1-N.s)/N.s) (N.D234/H))
  have hta : (1-N.t)*a < N.t :=
    (mul_le_mul_of_nonneg_left haw.le (sub_nonneg.mpr ht.le)).trans_lt htw
  obtain ⟨h012,h023⟩ := saturation_lower_012_023_facings N a hsa hta hG hG4
  have h035 := saturation_lower_035_facing N a ht hb0 hh hta.le
  have hda : d*a < 1 := (mul_le_mul_of_nonneg_left haw.le hd.le).trans_lt hdw
  have hM : 0 < saturation234CutFactor N :=
    hd.trans (saturation234CutFactor_bounds N hs hb0 hb2 hK).1
  have hMa : saturation234CutFactor N*a < 1 :=
    (mul_le_mul_of_nonneg_left haw.le hM.le).trans_lt hMw
  obtain ⟨h1,h4,h6⟩ := saturation_lower_threshold_values N a
  obtain ⟨h1',_,h6'⟩ := saturation_lower_threshold_values N (a+1)
  dsimp only at h1 h4 h6 h1' h6'
  obtain ⟨h7,h8,h5,h5'⟩ := saturation_lower_edge_facings N a ha
  change ∀ w, f 0 w (.inl 5) = 0 at h5
  have hD : 0 < N.D^2 := sq_pos_of_ne_zero N.hD
  have hc1 : 0 ≤ f 0 a (.inl 1) := by
    rw [show f 0 a (.inl 1) = _ from h1]
    exact mul_nonneg (sub_nonneg.mpr hsa) (mul_pos N.hh0 hD).le
  have hb1 : 0 < f 0 (a+1) (.inl 1)-f 0 a (.inl 1) := by
    change 0 < saturationRayLinearValue N false ![0,-1,-(a+1)] (.inl 1) -
      saturationRayLinearValue N false ![0,-1,-a] (.inl 1)
    rw [h1',h1]
    nlinarith only [mul_pos N.hs (mul_pos N.hh0 hD)]
  have hc6 : 0 ≤ f 0 a (.inl 6) := by
    rw [show f 0 a (.inl 6) = _ from h6]
    exact mul_nonneg (sub_nonneg.mpr hHa) hD.le
  have hb6 : 0 < f 0 (a+1) (.inl 6)-f 0 a (.inl 6) := by
    change 0 < saturationRayLinearValue N false ![0,-1,-(a+1)] (.inl 6) -
      saturationRayLinearValue N false ![0,-1,-a] (.inl 6)
    rw [h6',h6]
    nlinarith only [mul_pos hH hD]
  have hc4 : 0 < f 0 a (.inl 4) := by
    rw [show f 0 a (.inl 4) = _ from h4]
    exact mul_pos (sub_pos.mpr hta) (mul_pos N.hh2 hD)
  have h46 : 0 < f 0 a (.inr 2) := by
    norm_num [f,saturationRayLinearValue,Matrix.cons_val]
    simpa only [d,mul_neg] using hda
  have h65 : 0 < f 0 a (.inr 3) := by
    norm_num [f,saturationRayLinearValue,Matrix.cons_val]
    linarith only [hMa]
  have hlen : 0 < f 0 a (.inr 4) := by
    change 0 < saturationRayLinearValue N false ![0,-1,-a] (.inr 4)
    rw [saturation_lower24_length_value]
    exact mul_pos ha N.d234
  have hzero := (saturation_lower24_zero_iff N a hK hda).2 hm
  apply saturationRayAffineFeasible_lower_of_left N a
  rintro (i | i)
  · fin_cases i
    · exact Or.inl h012
    · exact hc1.lt_or_eq.elim Or.inl (fun he => Or.inr ⟨he.symm,Or.inl hb1⟩)
    · exact Or.inl h023
    · exact Or.inl h035
    · exact Or.inl hc4
    · exact Or.inr ⟨h5 a,Or.inr ⟨by
        change f 0 (a+1) (.inl 5)-f 0 a (.inl 5) = 0
        rw [h5 (a+1),h5 a,sub_zero],by
        change 0 < f 1 a (.inl 5)-f 0 a (.inl 5)
        rw [h5 a,sub_zero]
        exact h5'⟩⟩
    · exact hc6.lt_or_eq.elim Or.inl (fun he => Or.inr ⟨he.symm,Or.inl hb6⟩)
    · exact Or.inl h7
    · exact Or.inl h8
  · fin_cases i
    · exact Or.inr ⟨by norm_num [saturationRayLinearValue,Matrix.cons_val],
        Or.inr ⟨by norm_num [saturationRayLinearValue,Matrix.cons_val],by
          norm_num [saturationRayLinearValue,Matrix.cons_val]⟩⟩
    · exact Or.inl (by simpa [saturationRayLinearValue,Matrix.cons_val] using ha)
    · exact Or.inl h46
    · exact Or.inl h65
    · exact Or.inl hlen
    · exact Or.inl hzero
    · exact Or.inl hfar
    · exact Or.inl (by norm_num [saturationRayLinearValue,Matrix.cons_val])
    · exact Or.inl (by norm_num [saturationRayLinearValue,Matrix.cons_val])

/-- A positive discriminant margin for the Schur depth quadratic
supplies the entire lower 24 comparison at the reference slope. -/
theorem saturation_lower24_of_quadratic_margin (N : NF29 x)
    (hQ : 0 < fourth0143UpperSlope N^2+fourth0143LowerSlope N)
    (h : let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
      let r := fourth0143UpperSlope N
      let H := (1-N.t)*(1-N.a2-N.h2)-N.s*N.b2
      let v := max ((1-N.s)/N.s) (N.D234/H)
      let a := saturationPlaneComparison N ![0,-1,-v] 2 4
      let Q := r^2+fourth0143LowerSlope N
      0 < a 2 ∧ (a 1-2*d*r*a 2)^2 < 4*(a 2*Q)*(a 0+d^2*a 2)) :
    let H := (1-N.t)*(1-N.a2-N.h2)-N.s*N.b2
    let v := max ((1-N.s)/N.s) (N.D234/H)
    SaturationPlanePositive (saturationPlaneRows N false)
      (saturationPlaneComparison N ![0,-1,-v] 2 4) := by
  intro H v
  let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let r := fourth0143UpperSlope N
  let Q := r^2+fourth0143LowerSlope N
  let a := saturationPlaneComparison N ![0,-1,-v] 2 4
  let A := a 2*Q
  let B := a 1-2*d*r*a 2
  let M := a 0+d^2*a 2
  let z := saturationLower24TangentPoint N
  obtain ⟨hu,hm⟩ := h
  change 0 < a 2 at hu
  change B^2 < 4*A*M at hm
  have hA : 0 < A := mul_pos hu hQ
  have hz : z*(2*A) = -B := by
    change ((2*d*r*a 2-a 1)/(2*A))*(2*A) = -B
    rw [div_mul_cancel₀ _ (mul_pos (by norm_num) hA).ne']
    dsimp only [B]
    ring
  have hzsq : 4*A*(A*z^2) = B^2 := by
    linear_combination (z*(2*A)-B)*hz
  have hstrict : A*z^2 < M := by
    exact lt_of_mul_lt_mul_left (hzsq.symm ▸ hm) (mul_nonneg (by norm_num) hA.le)
  refine saturationPlanePositive_of_two _ a 2 2 (a 2) 0 hu.le le_rfl ?_ ?_ ?_
  · change a 2*(2*d*r-2*Q*z)+0*(2*d*r-2*Q*z) = a 1
    dsimp only [A,B] at hz
    linear_combination -hz
  · change a 2*1+0*1 = a 2
    ring
  · change a 2*(-d^2+Q*z^2)+0*(-d^2+Q*z^2) < a 0
    dsimp only [A,M] at hstrict
    linarith only [hstrict]

private theorem saturationRayAffineFeasible_of_lower_slice (N : NF29 x) (v : ℝ)
    (hrows : ∀ i : Fin 9 ⊕ Fin 9,
      let f := fun u => saturationRayLinearValue N false ![u,-1,-v] i
      0 < f 0 ∨ (f 0 = 0 ∧ 0 < f 1-f 0)) :
    SaturationRayAffineFeasible N false := by
  let f := fun u i => saturationRayLinearValue N false ![u,-1,-v] i
  change ∀ i, 0 < f 0 i ∨ (f 0 i = 0 ∧ 0 < f 1 i-f 0 i) at hrows
  have hi := Minimality.GenericAffineFeas.PositiveAffineInterval.of_boundary hrows
  obtain ⟨u,_,hu⟩ := (positiveAffineInterval_iff _ _).mp hi
  refine (saturationRayAffineFeasible_iff N false).2 ⟨u,-v,fun i => ?_⟩
  have h0 := saturationRayLinearValue_affine N false i 0 (-v)
  have h1 := saturationRayLinearValue_affine N false i 1 (-v)
  have h' := saturationRayLinearValue_affine N false i u (-v)
  dsimp only [f] at hu
  dsimp only at h0 h1 h'
  rw [h']
  nlinarith only [hu i, congrArg (u*·) h0,congrArg (u*·) h1,h0]

/-- A shape comparison and the lower 46 bound supply the zero-coupling
24 row in the inward-perturbation certificate. -/
theorem saturationRayAffineFeasible_lower_without_zero24 (N : NF29 x) (v : ℝ)
    (hK : 0 < N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (hv : let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      ((1-N.t)*(-N.a0)-N.s*N.b0)/K*v < 1)
    (hmargin : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*(N.b2+N.t*N.h2) <
      N.b0*N.D234)
    (h : ∀ i : Fin 9 ⊕ Fin 9, i ≠ .inr 5 →
      let f := fun u => saturationRayLinearValue N false ![u,-1,-v] i
      0 < f 0 ∨ (f 0 = 0 ∧ 0 < f 1-f 0)) :
    SaturationRayAffineFeasible N false := by
  apply saturationRayAffineFeasible_of_lower_slice N v
  intro i
  by_cases hi : i = .inr 5
  · subst i
    exact Or.inl ((saturation_lower24_zero_iff N v hK hv).2 hmargin)
  · exact h i hi

/-- After selecting a lower boundary ray beyond 015, the 234 row
can be omitted when its horizontal shape coefficient is nonpositive. -/
theorem saturationRayAffineFeasible_lower_without_234 (N : NF29 x) (v : ℝ)
    (hw : 0 < -⟪(s0x_fac29 N.facets).N 6,x 5-x 6⟫)
    (hA : 1-N.a2-N.h2 ≤ 0) (hv : (1-N.s)/N.s < v)
    (h : ∀ i : Fin 9 ⊕ Fin 9, i ≠ .inl 6 →
      let f := fun u => saturationRayLinearValue N false ![u,-1,-v] i
      0 < f 0 ∨ (f 0 = 0 ∧ 0 < f 1-f 0)) :
    SaturationRayAffineFeasible N false := by
  let f := fun u i => saturationRayLinearValue N false ![u,-1,-v] i
  have hrows (i : Fin 9 ⊕ Fin 9) : 0 < f 0 i ∨ (f 0 i = 0 ∧ 0 < f 1 i-f 0 i) := by
    by_cases hi : i = .inl 6
    · subst i
      exact Or.inl (saturation_lower_boundary_234_of_015_threshold N v hw hA hv)
    · exact h i hi
  exact saturationRayAffineFeasible_of_lower_slice N v hrows

open Chamber234Cert in
/-- Two finite scalar feasibility tests construct the dedicated rays
and feed the saturation dispatcher. -/
theorem ChamberSaturationPlaneCover.of_affineFeasible (N : NF29 x)
    (hs : N.s < 1)
    (hp0 : 0 < NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t)
    (hh : 1 < N.h0) (hb : 0 < N.b0)
    (hr : 0 ≤ fourth0143UpperSlope N)
    (hd : 0 < ((1-N.t)*(-N.a0)-N.s*N.b0)/
      (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t))
    (hlo : SaturationRayAffineFeasible N false) (hhi : SaturationRayAffineFeasible N true) :
    ChamberSaturationPlaneCover N := by
  obtain ⟨u,v,hl⟩ := (saturationRayAffineFeasible_iff N false).mp hlo
  obtain ⟨a,b,hh'⟩ := (saturationRayAffineFeasible_iff N true).mp hhi
  let q : Fin 3 → ℝ := ![u,-1,v]
  let q' : Fin 3 → ℝ := ![a,-1,b]
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let F := N.s*N.b0-N.t*N.a0
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let M := saturation234CutFactor N
  have hc (upper : Bool) (r : Fin 3 → ℝ)
      (h : ∀ i : Fin 9, 0 < saturationRayLinearValue N upper r (.inl i)) :
      CellAt (s0x_fac29 N.facets) (saturationRayUp upper) (saturationRayUp upper)ᶜ
        (chamberCornerVector x r) := by
    constructor
    · intro i hi
      simpa [saturationRayLinearValue,hi] using h i
    · intro i hi
      have hn : i ∉ saturationRayUp upper := Finset.mem_compl.mp hi
      simpa [saturationRayLinearValue,hn] using h i
  have hcl : CellAt (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5}
      (chamberCornerVector x q) := by
    have he : (saturationRayUp false)ᶜ = ({0,1,4,5} : Finset (Fin 9)) := by decide
    have ht := hc false q (fun i => hl (.inl i))
    rw [he] at ht
    exact ht
  have hcu : CellAt (s0x_fac29 N.facets) {0,2,3,4,6,7,8} {1,5}
      (chamberCornerVector x q') := by
    have he : (saturationRayUp true)ᶜ = ({1,5} : Finset (Fin 9)) := by decide
    have ht := hc true q' (fun i => hh' (.inl i))
    rw [he] at ht
    exact ht
  let row24 := saturationPlaneComparison N q 2 4
  let row05 := saturationPlaneComparison N q' 0 5
  let row14 := saturationPlaneComparison N q' 1 4
  let j := saturationRayUpper05Line N
  have hj : saturationPlaneRows N true j 2 ≠ 0 := by
    classical
    dsimp only [j,saturationRayUpper05Line]
    split_ifs
    · norm_num [saturationPlaneRows]
    · simpa [saturationPlaneRows] using sub_ne_zero.mpr hs.ne
  have hl0 : 0 < q 0 := hl (.inr 0)
  have hl2 : 0 < -q 2 := hl (.inr 1)
  have hu0 : 0 < q' 0 := hh' (.inr 0)
  have hu2 : 0 < -q' 2 := hh' (.inr 1)
  have hl46 : 0 < d*q 2-q 1 := hl (.inr 2)
  have hl65 : 0 < M*q 2-q 1-F*q 0/K := hl (.inr 3)
  have hu56 : 0 < q' 1-M*q' 2 := hh' (.inr 2)
  have hs65 : q 1+F*q 0/K < M*q 2 := by linarith only [hl65]
  have h24 := saturationEndpointValues_sound N false row24 3 (by norm_num [saturationPlaneRows])
    (hl (.inr 4)) (hl (.inr 5)) (hl (.inr 6))
  have h05 := saturationEndpointValues_sound N true row05 j hj
    (hh' (.inr 3)) (hh' (.inr 4)) (hh' (.inr 5))
  have h14 := saturationEndpointValues_sound N true row14 7 (by norm_num [saturationPlaneRows])
    (hh' (.inr 6)) (hh' (.inr 7)) (hh' (.inr 8))
  exact ChamberSaturationPlaneCover.of_fifthEdge N q q' hp0 hp hh hb hr hd hcl hcu
    hl0.le (neg_nonneg.mp hl2.le) hu0.le (neg_nonneg.mp hu2.le)
    ⟨sub_pos.mp hl46,hs65,sub_pos.mp hu56⟩
    (Or.inl h24) (Or.inl ⟨j,h05⟩) (Or.inl h14)

/-- A one-variable lower-boundary certificate can replace the
two-variable lower-ray test in the saturation dispatcher. -/
theorem ChamberSaturationPlaneCover.of_lowerBoundary (N : NF29 x)
    (hs : N.s < 1)
    (hp0 : 0 < NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t)
    (hh : 1 < N.h0) (hb : 0 < N.b0)
    (hr : 0 ≤ fourth0143UpperSlope N)
    (hd : 0 < ((1-N.t)*(-N.a0)-N.s*N.b0)/
      (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t))
    (hlo : SaturationRayLowerBoundary N) (hhi : SaturationRayAffineFeasible N true) :
    ChamberSaturationPlaneCover N :=
  ChamberSaturationPlaneCover.of_affineFeasible N hs hp0 hp hh hb hr hd hlo.sound hhi

/-- The lower strip of the saturation dispatcher is supplied by two
shape comparisons. The upper strip keeps its affine feasibility test. -/
theorem ChamberSaturationPlaneCover.of_lowerShapeRows (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (hd : 0 < ((1-N.t)*(-N.a0)-N.s*N.b0)/
      (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t))
    (hm : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*(N.b2+N.t*N.h2) <
      N.b0*N.D234)
    (hfar : let H := (1-N.t)*(1-N.a2-N.h2)-N.s*N.b2
      let a := max ((1-N.s)/N.s) (N.D234/H)
      0 < saturationRayLinearValue N false ![0,-1,-a] (.inr 6))
    (hhi : SaturationRayAffineFeasible N true) : ChamberSaturationPlaneCover N := by
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  obtain ⟨hG,hG4,_⟩ := h.double_negative_both_below N hc hs
  have hh := hh2.trans hh20
  have hb := h.1.2.1
  have hp0 := fourth0143_P0_pos N hb
  have hK := add_pos (mul_pos N.ht (sub_pos.mpr hh)) hp0
  have hr := (h.lowP0_lowerSlope_view N hc hs hp hf).1.trans
    (fourth0143_lowerSlope_lt_upperSlope N hf)
  exact ChamberSaturationPlaneCover.of_affineFeasible N hs hp0 hp hh hb hr.le hd
    (saturationRayAffineFeasible_lower_of_shape_rows N hs hc.1 hb N.hb2 hK hd hh hG hG4.le hm hfar) hhi

private theorem SaturationRayPlane.to_band (N : NF29 x) (cycle : ZMod 5 → Fin 7)
    (up down : Finset (Fin 9)) (upper : Bool) (e C : ℝ)
    (hr : ∀ i, 0 ≤ saturationPlaneEval (saturationPlaneRows N upper i) e C)
    (h : SaturationRayPlane N cycle up down upper) :
    let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
    let W := -d+fourth0143UpperSlope N*e
    SaturationRayBand N cycle up down e W C C := by
  obtain ⟨q,hfac,hrows⟩ := h
  refine ⟨q,hfac,?_⟩
  intro i flip
  obtain ⟨front,back,hrow⟩ := hrows i flip
  refine ⟨front,back,fun y hy => ?_⟩
  have hy' : y = C := by simpa using hy
  subst y
  have hpos := hrow.elim SaturationPlaneFinitePositive.sound id
  have hp := hpos.eval_pos e C hr
  rw [saturationPlaneComparison_eval] at hp
  exact sub_pos.mp hp

theorem Chamber29Remaining.saturationPlaneCover_toPoint (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (hcover : ChamberSaturationPlaneCover N) :
    ChamberSaturationRayPoint N := by
  let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let r := fourth0143UpperSlope N
  let l := fourth0143LowerSlope N
  let W := -d+r*e
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let S := N.s+N.t-1
  have hm := h.saturationCovector_metric_domain N hc hs hp hf he
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hp0 : 0 < p := fourth0143_P0_pos N h.1.2.1
  have hK : 0 < N.t*(N.h0-1)+p :=
    add_pos (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20))) hp0
  have hlr := fourth0143_lowerSlope_lt_upperSlope N hf
  have hl : 0 ≤ l := by
    have hn := mul_pos hK (sub_pos.mpr hlr)
    rw [he] at hn
    exact (pos_of_mul_pos_left hn h.1.2.1.le).le
  have hfloor : W^2+l*e^2 < C := hm.2.1
  have hC : 0 ≤ C := (add_nonneg (sq_nonneg W) (mul_nonneg hl (sq_nonneg e))).trans hfloor.le
  have htangent : d^2-2*d*r*e ≤ C := by
    dsimp only [W] at hfloor
    nlinarith only [hfloor,mul_nonneg hl (sq_nonneg e),sq_nonneg (r*e)]
  have hlower : S*(N.h0-1)*e-D*W ≤ C*p := (div_le_iff₀ hp0).mp hm.2.2.2.2.2.1
  have hu01 := (le_div_iff₀ (sub_pos.mpr hp)).mp
    (hm.2.2.2.2.2.2.trans (min_le_left _ _))
  have hu51 : (1-N.s)*C ≤ N.s*(d-r*e) := hm.2.2.1
  have hE : 0 ≤ e := hm.1
  have hW : r*e < d := hm.2.2.2.1
  have hcut (y : ℝ) : saturation234Cut N y =
      saturation234Cut N 0+(saturation234Cut N 1-saturation234Cut N 0)*y := by
    simp only [saturation234Cut]
    ring
  have check (upper : Bool) (hh : if upper then saturation234Cut N e ≤ C
      else C ≤ saturation234Cut N e) :
      ∀ i, 0 ≤ saturationPlaneEval (saturationPlaneRows N upper i) e C := by
    intro i
    fin_cases i <;> norm_num [saturationPlaneEval,saturationPlaneRows,Matrix.cons_val]
    · exact hE
    · simpa [d,r] using hW.le
    · cases upper
      · let z := saturationLower24TangentPoint N
        have hschur : 0 ≤ C-((d-r*e)^2+l*e^2) := by
          dsimp only [W] at hfloor
          nlinarith only [hfloor]
        have hq : 0 ≤ r^2+l := add_nonneg (sq_nonneg _) hl
        norm_num [Matrix.cons_val]
        have he : -((1-N.t)*N.a0)-N.s*N.b0 = (1-N.t)*(-N.a0)-N.s*N.b0 := by ring
        rw [he]
        change 0 ≤ -d^2+(r^2+l)*z^2+(2*d*r-2*(r^2+l)*z)*e+C
        nlinarith only [hschur,mul_nonneg hq (sq_nonneg (e-z))]
      · simpa using hC
    · norm_num [d,r] at htangent
      linarith only [htangent]
    · norm_num [W,d,r,D,S,p] at hlower
      nlinarith only [hlower]
    · change C*(N.t-p) ≤ -S*N.h0*e+(D-N.s)*W at hu01
      norm_num [W,d,r,D,S,p] at hu01
      nlinarith only [hu01]
    · norm_num [d,r] at hu51
      nlinarith only [hu51]
    · cases upper
      · change C ≤ saturation234Cut N e at hh
        norm_num at ⊢
        linarith only [hcut e,hh]
      · change saturation234Cut N e ≤ C at hh
        norm_num at ⊢
        linarith only [hcut e,hh]
  rcases le_total C (saturation234Cut N e) with ha | hb
  · exact Or.inr (hcover.1.to_band N _ _ _ false e C (check false ha))
  · exact Or.inl (hcover.2.to_band N _ _ _ true e C (check true hb))

theorem Chamber29Remaining.rupert_of_saturationPlaneCover (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (hcover : ChamberSaturationPlaneCover N) :
    IsRupert (univ.image x) :=
  h.rupert_of_saturationRayPoint N hc hs hp hf he
    (h.saturationPlaneCover_toPoint N hc hs hp hf he hcover)

open Chamber234Cert in
private theorem saturationCovectorBand_to_rayPoint (N : NF29 x)
    (hl : 0 < fourth0143LowerSlope N) (hm : SaturationCovectorMetricDomain N)
    (eLo eHi : ℝ) (a b : Fin 3 → ℝ) (hb : SaturationCovectorMetricBand N eLo eHi a b)
    (cycle : ZMod 5 → Fin 7) (up down : Finset (Fin 9))
    (hv : ChamberSaturationCovector N cycle up down eLo eHi a b) :
    let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
    let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    SaturationRayBand N cycle up down e (-d+fourth0143UpperSlope N*e) C C := by
  intro e C d
  let l := fourth0143LowerSlope N
  let W := -d+fourth0143UpperSlope N*e
  let m := C-W^2-l*e^2
  obtain ⟨hE,hC⟩ := hb
  obtain ⟨n,haLo,haHi,haMid,hbLo,hbHi,hbMid,hrob⟩ := hv
  let q := saturationCovectorRay l e W C n
  have hfa := saturationCovector_facing_closed_interval N up down n eLo eHi e a hE
    haLo haHi haMid
  have hfb := saturationCovector_facing_interval N up down n eLo eHi e b hE
    hbLo hbHi hbMid
  have hq (c : ℝ) : saturationCovectorView N e c n =
      chamberCornerVector x (saturationCovectorRay l e W c n) := rfl
  have hfac : CellAt (s0x_fac29 N.facets) up down (chamberCornerVector x q) := by
    constructor <;> intro i hi
    · exact affine_pos_of_weak_lower hC (fun c => ⟪(s0x_fac29 N.facets).N i,saturationCovectorView N e c n⟫)
        (by simp only [hq,chamberCornerVector,saturationCovectorRay,Matrix.cons_val,
          inner_add_right,real_inner_smul_right]; ring) (hfa.1 i hi) (hfb.1 i hi)
    · apply neg_pos.mp
      exact affine_pos_of_weak_lower hC
        (fun c => -⟪(s0x_fac29 N.facets).N i,saturationCovectorView N e c n⟫)
        (by simp only [hq,chamberCornerVector,saturationCovectorRay,Matrix.cons_val,
          inner_add_right,real_inner_smul_right]; ring)
        (neg_nonneg.mpr (hfa.2 i hi)) (neg_pos.mpr (hfb.2 i hi))
  let z := fun i => ∑ j, scaledEdge N (cycle i) 6 j*n j
  have hp : 0 < m := by
    have h := hm.2.1
    change W^2+l*e^2 < C at h
    dsimp only [m]
    linarith only [h]
  have hd (i : ZMod 5) : saturationRayDepth N e W C q (cycle i) = m*z i := by
    simp only [z,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change _ = m*(scaledEdge N (cycle i) 6 0*n 0+
      (scaledEdge N (cycle i) 6 1*n 1+scaledEdge N (cycle i) 6 2*n 2))
    simp only [saturationRayDepth,q,saturationCovectorRay,Matrix.cons_val,← show
      l = fourth0143LowerSlope N from rfl,m]
    have hl' : l ≠ 0 := hl.ne'
    field_simp
    ring
  refine ⟨q,hfac,fun i flip => ?_⟩
  let a := fun j => fifthPentagonQuartet i (if flip then (![1,0,3,2] : Fin 4 → Fin 4) j else j)
  have hchoose : ∃ u v : Fin 2, z (a (if u = 0 then 0 else 2)) <
      z (a (if v = 0 then 1 else 3)) := by
    by_contra! hnot
    apply hrob i flip
    cases flip <;>
      exact ⟨hnot 0 0,hnot 1 0,hnot 0 1,hnot 1 1⟩
  obtain ⟨u,v,hlt⟩ := hchoose
  refine ⟨u,v,fun y hy => ?_⟩
  have hy' : y = C := by simpa using hy
  subst y
  change saturationRayDepth N e W C q (cycle (a _)) <
    saturationRayDepth N e W C q (cycle (a _))
  rw [hd,hd]
  exact mul_lt_mul_of_pos_left hlt hp

theorem Chamber29Remaining.saturationCovectorCover_toPoint (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (hcover : ChamberSaturationCovectorCover N) : ChamberSaturationRayPoint N := by
  have hl := (h.lowP0_lowerSlope_view N hc hs hp hf).1
  have hm := h.saturationCovector_metric_domain N hc hs hp hf he
  obtain ⟨eLo,eHi,a,b,hband,h01465 | h02465⟩ := hcover
  · exact Or.inl (saturationCovectorBand_to_rayPoint N hl hm eLo eHi a b hband _ _ _ h01465)
  · exact Or.inr (saturationCovectorBand_to_rayPoint N hl hm eLo eHi a b hband _ _ _ h02465)

/-- One choice of comparison for each alternating order of each quartet. -/
abbrev SaturationQuartetChoices := Fin 5 → Bool → Fin 2 × Fin 2

/-- The signed facings and the ten selected depth gaps are linear in the ray. -/
noncomputable def saturationPointRow (N : NF29 x) (cycle : ZMod 5 → Fin 7)
    (up : Finset (Fin 9)) (e W C : ℝ) (pick : SaturationQuartetChoices)
    (q : Fin 3 → ℝ) : Fin 9 ⊕ (Fin 5 × Bool) → ℝ :=
  Sum.elim (fun i => (if i ∈ up then 1 else -1) *
      ⟪(s0x_fac29 N.facets).N i,chamberCornerVector x q⟫)
    (fun j =>
      let a := fun i => cycle (fifthPentagonQuartet j.1
        (if j.2 then (![1,0,3,2] : Fin 4 → Fin 4) i else i))
      let (u,v) := pick j.1 j.2
      saturationRayDepth N e W C q (a (if v = 0 then 1 else 3)) -
        saturationRayDepth N e W C q (a (if u = 0 then 0 else 2)))

private theorem saturationPointRow_linear (N : NF29 x) (cycle : ZMod 5 → Fin 7)
    (up : Finset (Fin 9)) (e W C : ℝ) (pick : SaturationQuartetChoices)
    (q : Fin 3 → ℝ) (i : Fin 9 ⊕ (Fin 5 × Bool)) :
    let f := fun q => saturationPointRow N cycle up e W C pick q i
    f q = q 0*f ![1,0,0]+q 1*f ![0,1,0]+q 2*f ![0,0,1] := by
  rcases i with i | i
  · simp only [saturationPointRow,Sum.elim_inl,chamberCornerVector,Matrix.cons_val,Fin.isValue,
      inner_add_right,real_inner_smul_right]
    ring
  · simp only [saturationPointRow,Sum.elim_inr,saturationRayDepth,Matrix.cons_val,Fin.isValue]
    ring

/-- Both saturation pentagons face down at 1456. Its supporting
plane fixes the sign of the first corner coefficient. -/
private theorem saturationPoint_q0_pos (N : NF29 x) (q : Fin 3 → ℝ)
    (h : ⟪(s0x_fac29 N.facets).N 5,chamberCornerVector x q⟫ < 0) : 0 < q 0 := by
  let F := s0x_fac29 N.facets
  have hval (i : Fin 7) : ⟪F.N 5,x i-x 6⟫ = N.f1456.f (x i) := by
    rw [← F.hN]
    change N.f1456.f (x i)-N.f1456.f (x 6) = _
    rw [N.f1456.zero 6 (by decide),sub_zero]
  change ⟪F.N 5,chamberCornerVector x q⟫ < 0 at h
  simp only [chamberCornerVector,inner_add_right,real_inner_smul_right,hval,
    N.f1456.zero 4 (by decide),N.f1456.zero 5 (by decide),mul_zero,add_zero] at h
  exact pos_of_mul_neg_left h (N.f1456.neg 3 (by decide)).le

/-- Finite coefficient feasibility for a rim at one metric. Facet
1456 allows the single normalization q₀=1 for both rims. -/
def SaturationPointAffine (N : NF29 x) (cycle : ZMod 5 → Fin 7)
    (up : Finset (Fin 9)) (e W C : ℝ) : Prop :=
  ∃ pick : SaturationQuartetChoices,
    let f := saturationPointRow N cycle up e W C pick
    Minimality.GenericAffineFeas.StrictAffinePlane (f ![0,1,0]) (f ![0,0,1]) (f ![1,0,0])

theorem saturationPointAffine_iff (N : NF29 x) (cycle : ZMod 5 → Fin 7)
    (up down : Finset (Fin 9)) (hdown : down = upᶜ) (h5 : (5 : Fin 9) ∈ down) (e W C : ℝ) :
    SaturationPointAffine N cycle up e W C ↔ SaturationRayBand N cycle up down e W C C := by
  classical
  have hcell (q : Fin 3 → ℝ) (pick : SaturationQuartetChoices) :
      (∀ i : Fin 9, 0 < saturationPointRow N cycle up e W C pick q (.inl i)) ↔
        CellAt (s0x_fac29 N.facets) up down (chamberCornerVector x q) := by
    constructor
    · intro hh
      constructor
      · intro i hi
        simpa [saturationPointRow,hi] using hh i
      · intro i hi
        have hu : i ∉ up := Finset.mem_compl.mp (hdown ▸ hi)
        simpa [saturationPointRow,hu] using hh i
    · intro hh i
      by_cases hi : i ∈ up
      · simpa [saturationPointRow,hi] using hh.1 i hi
      · have hd : i ∈ down := hdown.symm ▸ Finset.mem_compl.mpr hi
        simpa [saturationPointRow,hi] using hh.2 i hd
  constructor
  · rintro ⟨pick,h⟩
    let f := saturationPointRow N cycle up e W C pick
    obtain ⟨u,v,hv⟩ := (Minimality.GenericAffineFeas.strictAffinePlane_iff
      (f ![0,1,0]) (f ![0,0,1]) (f ![1,0,0])).mp h
    let q : Fin 3 → ℝ := ![1,u,v]
    have hq (i) : 0 < f q i := by
      have he := saturationPointRow_linear N cycle up e W C pick q i
      change f q i = _ at he
      rw [he]
      simpa [q,f,Matrix.cons_val] using hv i
    refine ⟨q,(hcell q pick).1 (fun i => hq (.inl i)),?_⟩
    intro i flip
    refine ⟨(pick i flip).1,(pick i flip).2,fun y hy => ?_⟩
    have hy' : y = C := by simpa using hy
    subst y
    apply sub_pos.mp
    simpa only [f,saturationPointRow,Sum.elim_inr,Prod.mk.eta] using hq (.inr (i,flip))
  · rintro ⟨q,hfac,hdepth⟩
    have hq : 0 < q 0 := saturationPoint_q0_pos N q (hfac.2 5 h5)
    have hdepth' (i : Fin 5) (flip : Bool) :
        ∃ a b : Fin 2,
          let v := fun j => cycle (fifthPentagonQuartet i
            (if flip then (![1,0,3,2] : Fin 4 → Fin 4) j else j))
          saturationRayDepth N e W C q (v (if a = 0 then 0 else 2)) <
            saturationRayDepth N e W C q (v (if b = 0 then 1 else 3)) := by
      obtain ⟨a,b,hab⟩ := hdepth i flip
      exact ⟨a,b,hab C (Set.mem_insert C _)⟩
    choose a b hab using hdepth'
    let pick : SaturationQuartetChoices := fun i flip => (a i flip,b i flip)
    let f := saturationPointRow N cycle up e W C pick
    have hstrict (i) : 0 < f q i := by
      rcases i with i | ⟨i,flip⟩
      · exact (hcell q pick).2 hfac i
      · exact sub_pos.mpr (hab i flip)
    refine ⟨pick,(Minimality.GenericAffineFeas.strictAffinePlane_iff
      (f ![0,1,0]) (f ![0,0,1]) (f ![1,0,0])).2 ⟨q 1/q 0,q 2/q 0,fun i => ?_⟩⟩
    have he := saturationPointRow_linear N cycle up e W C pick q i
    change f q i = _ at he
    have he' : (f ![1,0,0] i+q 1/q 0*f ![0,1,0] i+q 2/q 0*f ![0,0,1] i)*q 0 = f q i := by
      rw [he]
      field_simp [hq.ne']; ring
    exact pos_of_mul_pos_left (he'.symm ▸ hstrict i) hq.le

/-- The 01465 rim has a second order certificate independent of
vertex 0. The reverse chain blocks every alternating quartet. -/
theorem saturationRayBand_upper_of_reverse_chain (N : NF29 x) (e W C : ℝ)
    (q : Fin 3 → ℝ)
    (hcell : CellAt (s0x_fac29 N.facets) {0,2,3,4,6,7,8} {1,5} (chamberCornerVector x q))
    (h56 : saturationRayDepth N e W C q 5 < saturationRayDepth N e W C q 6)
    (h64 : saturationRayDepth N e W C q 6 < saturationRayDepth N e W C q 4)
    (h41 : saturationRayDepth N e W C q 4 < saturationRayDepth N e W C q 1) :
    SaturationRayBand N saturationCovector01465Cycle {0,2,3,4,6,7,8} {1,5} e W C C := by
  refine ⟨q,hcell,?_⟩
  intro i flip
  have atC {y : ℝ} (hy : y ∈ ({C,C} : Set ℝ)) : y = C := by simpa using hy
  fin_cases i <;> cases flip
  · exact ⟨1,0,fun _ hy => (atC hy).symm ▸ h41⟩
  · exact ⟨1,1,fun _ hy => (atC hy).symm ▸ h64⟩
  · exact ⟨1,0,fun _ hy => (atC hy).symm ▸ h41⟩
  · exact ⟨1,1,fun _ hy => (atC hy).symm ▸ h56.trans h64⟩
  · exact ⟨1,0,fun _ hy => (atC hy).symm ▸ h64.trans h41⟩
  · exact ⟨1,1,fun _ hy => (atC hy).symm ▸ h56⟩
  · exact ⟨1,0,fun _ hy => (atC hy).symm ▸ h64⟩
  · exact ⟨1,1,fun _ hy => (atC hy).symm ▸ h56⟩
  · exact ⟨1,0,fun _ hy => (atC hy).symm ▸ h64⟩
  · exact ⟨0,0,fun _ hy => (atC hy).symm ▸ h41⟩

/-- On either pentagon the up-facing facet 346 fixes the sign of
the fifth corner coefficient. -/
private theorem saturationPoint_q2_neg (N : NF29 x) (q : Fin 3 → ℝ)
    (h : 0 < ⟪(s0x_fac29 N.facets).N 7,chamberCornerVector x q⟫) : q 2 < 0 := by
  let F := s0x_fac29 N.facets
  have hval (i : Fin 7) : ⟪F.N 7,x i-x 6⟫ = N.f346.f (x i) := by
    rw [← F.hN]
    change N.f346.f (x i)-N.f346.f (x 6) = _
    rw [N.f346.zero 6 (by decide),sub_zero]
  change 0 < ⟪F.N 7,chamberCornerVector x q⟫ at h
  simp only [chamberCornerVector,inner_add_right,real_inner_smul_right,hval,
    N.f346.zero 3 (by decide),N.f346.zero 4 (by decide),mul_zero,zero_add] at h
  exact neg_of_mul_pos_left h (N.f346.neg 5 (by decide)).le

open Chamber234Cert in
/-- On 01465 the Schur gap makes the older fifth-edge choice
automatic. It also forces the entire reverse chain from 4<1. -/
theorem saturationRayBand_upper_of_depth_split (N : NF29 x) (e W C : ℝ)
    (he : 0 ≤ e) (hW : W ≤ 0) (hC : W^2 < C)
    (hcoef : 0 < (1-N.t)+N.t*W) (q : Fin 3 → ℝ)
    (hcell : CellAt (s0x_fac29 N.facets) {0,2,3,4,6,7,8} {1,5} (chamberCornerVector x q))
    (hdepth : let z := saturationRayDepth N e W C q
      z 4 < z 1 ∨ (z 1 < z 4 ∧ z 0 < z 5)) :
    SaturationRayBand N saturationCovector01465Cycle {0,2,3,4,6,7,8} {1,5} e W C C := by
  let z := saturationRayDepth N e W C q
  let S := N.s+N.t-1
  have hS : 0 < S := sub_pos.mpr N.hst
  have hq0 := saturationPoint_q0_pos N q (hcell.2 5 (by decide))
  have hq2 := saturationPoint_q2_neg N q (hcell.1 7 (by decide))
  have h6 : z 6 = 0 := by simp [z,saturationRayDepth,scaledEdge]
  have h5 : z 5-W*z 4 = S*(-e*q 0+(C-W^2)*q 2) := by
    norm_num [S,z,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,NF29.S_sp]
    ring
  have hgap : z 5-W*z 4 < 0 := by
    rw [h5]
    exact mul_neg_of_pos_of_neg hS (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) hq0.le)
      (mul_neg_of_pos_of_neg (sub_pos.mpr hC) hq2))
  have h5neg (hv : 0 ≤ z 4) : z 5 < z 6 := by
    rw [h6]
    exact (sub_neg.mp hgap).trans_le (mul_nonpos_of_nonpos_of_nonneg hW hv)
  have h14 : S*(z 1-z 4) = (1-N.t)*z 4+N.t*z 5 := by
    norm_num [S,z,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,NF29.S_sp]
    ring
  rcases hdepth with hd | ⟨h14lt,h05⟩
  · have h4 : 0 < z 4 := by
      apply pos_of_mul_pos_left _ hcoef.le
      nlinarith only [mul_pos hS (sub_pos.mpr hd),h14,mul_neg_of_pos_of_neg N.ht hgap]
    exact saturationRayBand_upper_of_reverse_chain N e W C q hcell
      (h5neg h4.le) (by change z 6 < z 4; rwa [h6]) hd
  · have horders : SaturationUpperOrders (fun i j => z i < z j) := by
      rcases lt_or_ge (z 4) 0 with h4 | h4
      · exact Or.inr ⟨h05,h14lt,by change z 4 < z 6; rwa [h6]⟩
      · exact Or.inl ⟨h05,h14lt,h5neg h4⟩
    refine ⟨q,hcell,fun i flip => ?_⟩
    obtain ⟨a,b,hab⟩ := SaturationUpperOrders.blocks (fun i j => z i < z j)
      (fun ha hb => ha.trans hb) horders i flip
    exact ⟨a,b,fun y hy => by
      have hy' : y = C := by simpa using hy
      subst y
      exact hab⟩

open Chamber234Cert in
/-- A tie of 1 and 4 in the open 01465 cell opens into the reverse
chain under a small increase of the fourth corner coefficient. -/
theorem saturationRayBand_upper_of_14_tie (N : NF29 x) (e W C : ℝ)
    (he : 0 ≤ e) (hW : W ≤ 0) (hC : W^2 < C)
    (hcoef : 0 < (1-N.t)+N.t*W) (q : Fin 3 → ℝ)
    (hcell : CellAt (s0x_fac29 N.facets) {0,2,3,4,6,7,8} {1,5} (chamberCornerVector x q))
    (htie : saturationRayDepth N e W C q 4 = saturationRayDepth N e W C q 1) :
    SaturationRayBand N saturationCovector01465Cycle {0,2,3,4,6,7,8} {1,5} e W C C := by
  let F := s0x_fac29 N.facets
  let up : Finset (Fin 9) := {0,2,3,4,6,7,8}
  let down : Finset (Fin 9) := {1,5}
  let ray := fun t : ℝ => ![q 0,q 1+t,q 2]
  let f := fun (i : Fin 9) (t : ℝ) => ⟪F.N i,chamberCornerVector x (ray t)⟫
  let U : Set ℝ := {t | CellAt F up down (chamberCornerVector x (ray t))}
  have cf (i) : Continuous (f i) := by
    simp only [f,ray,chamberCornerVector,Matrix.cons_val,inner_add_right,real_inner_smul_right]
    fun_prop
  have hU : IsOpen U := by
    have hEq : U = (⋂ i ∈ up, {t | 0 < f i t}) ∩ (⋂ i ∈ down, {t | f i t < 0}) := by
      ext t
      simp [U,CellAt,f]
    rw [hEq]
    exact (isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (cf i)).inter
      (isOpen_biInter_finset fun i _ => isOpen_lt (cf i) continuous_const)
  have hq : ray 0 = q := by
    funext i
    fin_cases i <;> simp [ray,Matrix.cons_val]
  have h0 : 0 ∈ U := by
    change CellAt F up down (chamberCornerVector x (ray 0))
    rw [hq]
    exact hcell
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  let t := ε/2
  have ht : 0 < t := half_pos hε
  have htu : t ∈ U := hball (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact half_lt_self hε)
  have h14 : ∀ t, saturationRayDepth N e W C (ray t) 1-saturationRayDepth N e W C (ray t) 4 =
      saturationRayDepth N e W C q 1-saturationRayDepth N e W C q 4+t*((1-N.t)+N.t*W) := by
    intro u
    norm_num [saturationRayDepth,ray,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,NF29.S_sp]
    ring
  apply saturationRayBand_upper_of_depth_split N e W C he hW hC hcoef (ray t) htu
  apply Or.inl
  apply sub_pos.mp
  rw [h14,htie,sub_self,zero_add]
  exact mul_pos ht hcoef

/-- On the upper rim it suffices to find either one of the two
depth comparisons, possibly on different rays. -/
theorem saturationRayBand_upper_of_two_comparisons (N : NF29 x) (e W C : ℝ)
    (he : 0 ≤ e) (hW : W ≤ 0) (hC : W^2 < C)
    (hcoef : 0 < (1-N.t)+N.t*W) (q : Fin 3 → ℝ)
    (hcell : CellAt (s0x_fac29 N.facets) {0,2,3,4,6,7,8} {1,5} (chamberCornerVector x q))
    (hdepth : let z := saturationRayDepth N e W C q; z 4 < z 1 ∨ z 0 < z 5) :
    SaturationRayBand N saturationCovector01465Cycle {0,2,3,4,6,7,8} {1,5} e W C C := by
  rcases hdepth with h41 | h05
  · exact saturationRayBand_upper_of_depth_split N e W C he hW hC hcoef q hcell (Or.inl h41)
  · rcases lt_trichotomy (saturationRayDepth N e W C q 4) (saturationRayDepth N e W C q 1)
      with h41 | htie | h14
    · exact saturationRayBand_upper_of_depth_split N e W C he hW hC hcoef q hcell (Or.inl h41)
    · exact saturationRayBand_upper_of_14_tie N e W C he hW hC hcoef q hcell htie
    · exact saturationRayBand_upper_of_depth_split N e W C he hW hC hcoef q hcell (Or.inr ⟨h14,h05⟩)

/-- The upper ray at the actual saturation metric needs just
one of the 41 and 05 comparisons. -/
theorem Chamber29Remaining.saturationRayPoint_of_upper_depth_split (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (q : Fin 3 → ℝ)
    (hcell : CellAt (s0x_fac29 N.facets) {0,2,3,4,6,7,8} {1,5} (chamberCornerVector x q))
    (hdepth : let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
      let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
      let z := saturationRayDepth N e (-d+fourth0143UpperSlope N*e) C q
      z 4 < z 1 ∨ z 0 < z 5) : ChamberSaturationRayPoint N := by
  unfold ChamberSaturationRayPoint
  intro e C d
  let r := fourth0143UpperSlope N
  let W := -d+r*e
  let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let X := (1-N.t)*(-N.a0)-N.s*N.b0
  have hb := h.1.2.1
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hK : 0 < K := add_pos (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20)))
    (fourth0143_P0_pos N hb)
  have hl := (h.lowP0_lowerSlope_view N hc hs hp hf).1
  have hr := hl.trans (fourth0143_lowerSlope_lt_upperSlope N hf)
  have hdK : d*K = X := div_mul_cancel₀ _ hK.ne'
  have hId : (1-N.t)*K-N.t*X = (N.s+N.t-1)*N.b0 := by
    dsimp [K,X,NF29.P0_sp]
    ring
  have hcoef : 0 < (1-N.t)+N.t*W := by
    apply pos_of_mul_pos_right _ hK.le
    dsimp only [W]
    nlinarith only [hId,congrArg (N.t*·) hdK,mul_pos (sub_pos.mpr N.hst) hb,
      mul_nonneg (mul_pos (mul_pos N.ht hr) hK).le (h.saturationCovector_metric_domain N hc hs hp hf he).1]
  have hm := h.saturationCovector_metric_domain N hc hs hp hf he
  have hW : W ≤ 0 := by
    have hh := hm.2.2.2.1
    change r*e < d at hh
    linarith only [hh]
  have hC : W^2 < C := (le_add_of_nonneg_right
    (mul_nonneg hl.le (sq_nonneg e))).trans_lt hm.2.1
  exact Or.inl (saturationRayBand_upper_of_two_comparisons N e W C hm.1 hW hC hcoef q hcell hdepth)

/-- The 35 edge direction is on the 035 and 356 walls of the
01465 cone. The reverse fourth edge opens both walls. -/
private theorem saturation_upper_35_facings (N : NF29 x)
    (hs : N.s < 1) (h012 : N.D02 < N.P4) (h124 : 0 < N.b2+N.h2) :
    let F := s0x_fac29 N.facets
    (∀ i ∈ ({0,2,4,6,7} : Finset (Fin 9)), 0 < ⟪F.N i,x 3-x 5⟫) ∧
    (∀ i ∈ ({1,5} : Finset (Fin 9)), ⟪F.N i,x 3-x 5⟫ < 0) ∧
    (∀ i ∈ ({3,8} : Finset (Fin 9)), ⟪F.N i,x 3-x 5⟫ = 0 ∧
      0 < ⟪F.N i,x 6-x 4⟫) := by
  intro F
  have hD : 0 < N.D^2 := sq_pos_of_ne_zero N.hD
  have h0 : ⟪F.N 0,x 3-x 5⟫ = (N.P4-N.D02)*N.D^2 := by
    rw [← F.hN]
    change N.f012.f (x 3)-N.f012.f (x 5) = _
    dsimp only [NF29.f012,Face16.ofPoly,NF29.P4,NF29.D02]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  have h4 : ⟪F.N 4,x 3-x 5⟫ = (N.b2+N.h2)*N.D^2 := by
    rw [← F.hN]
    change N.f124.f (x 3)-N.f124.f (x 5) = _
    dsimp only [NF29.f124,Face16.ofPoly]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  refine ⟨?_,?_,?_⟩
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · rw [h0]; exact mul_pos (sub_pos.mpr h012) hD
    · rw [← F.hN,F.zero 2 3 (by decide),zero_sub,neg_pos]; exact F.neg 2 5 (by decide)
    · rw [h4]; exact mul_pos h124 hD
    · rw [← F.hN,F.zero 6 3 (by decide),zero_sub,neg_pos]; exact F.neg 6 5 (by decide)
    · rw [← F.hN,F.zero 7 3 (by decide),zero_sub,neg_pos]; exact F.neg 7 5 (by decide)
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · rw [← F.hN,F.zero 1 5 (by decide),sub_zero]; exact F.neg 1 3 (by decide)
    · rw [← F.hN,F.zero 5 5 (by decide),sub_zero]; exact F.neg 5 3 (by decide)
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ⟨by rw [← F.hN,F.zero 3 3 (by decide),F.zero 3 5 (by decide),sub_self],
        fourthEdge_035_back N hs⟩
    · refine ⟨by rw [← F.hN,F.zero 8 3 (by decide),F.zero 8 5 (by decide),sub_self],?_⟩
      rw [← F.hN,F.zero 8 6 (by decide),zero_sub,neg_pos]
      exact F.neg 8 4 (by decide)

open Chamber234Cert in
private theorem saturation_upper_35_open (N : NF29 x) (e W C : ℝ)
    (hs : N.s < 1) (h012 : N.D02 < N.P4) (h124 : 0 < N.b2+N.h2)
    (i j : Fin 7)
    (hdepth : saturationRayDepth N e W C ![1,0,-1] i <
      saturationRayDepth N e W C ![1,0,-1] j) :
    ∃ q : Fin 3 → ℝ,
      CellAt (s0x_fac29 N.facets) {0,2,3,4,6,7,8} {1,5} (chamberCornerVector x q) ∧
      saturationRayDepth N e W C q i < saturationRayDepth N e W C q j := by
  let F := s0x_fac29 N.facets
  let up : Finset (Fin 9) := {0,2,3,4,6,7,8}
  let ray (t : ℝ) : Fin 3 → ℝ := ![1,-t,-1]
  let z (t : ℝ) := saturationRayDepth N e W C (ray t)
  let a : Fin 9 ⊕ Unit → ℝ := Sum.elim
    (fun k => (if k ∈ up then 1 else -1)*⟪F.N k,x 6-x 4⟫)
    (fun _ => z 1 j-z 1 i-(z 0 j-z 0 i))
  let b : Fin 9 ⊕ Unit → ℝ := Sum.elim
    (fun k => (if k ∈ up then 1 else -1)*⟪F.N k,x 3-x 5⟫)
    (fun _ => z 0 j-z 0 i)
  obtain ⟨hpos,hneg,hzero⟩ := saturation_upper_35_facings N hs h012 h124
  have hrows (k : Fin 9 ⊕ Unit) : 0 < b k ∨ (b k = 0 ∧ 0 < a k) := by
    rcases k with k | _
    · fin_cases k <;> norm_num [a,b,up,F]
      · exact Or.inl (hpos 0 (by decide))
      · exact Or.inl (hneg 1 (by decide))
      · exact Or.inl (hpos 2 (by decide))
      · exact Or.inr (hzero 3 (by decide))
      · exact Or.inl (hpos 4 (by decide))
      · exact Or.inl (hneg 5 (by decide))
      · exact Or.inl (hpos 6 (by decide))
      · exact Or.inl (hpos 7 (by decide))
      · exact Or.inr (hzero 8 (by decide))
    · exact Or.inl (sub_pos.mpr (by simpa [z,ray] using hdepth))
  obtain ⟨t,_,ht⟩ := (positiveAffineInterval_iff a b).mp
    (Minimality.GenericAffineFeas.PositiveAffineInterval.of_boundary hrows)
  have hvec : chamberCornerVector x (ray t) = (x 3-x 5)+t • (x 6-x 4) := by
    simp [chamberCornerVector,ray,Matrix.cons_val,neg_smul]
    module
  refine ⟨ray t,⟨?_,?_⟩,?_⟩
  · intro k hk
    have hk' : k ∈ up := hk
    have hh := ht (.inl k)
    simp only [a,b,Sum.elim_inl,hk',ite_true,one_mul] at hh
    rw [hvec,inner_add_right,real_inner_smul_right]
    linarith only [hh]
  · intro k hk
    have hn : k ∉ up := by
      have hEq : ({1,5} : Finset (Fin 9)) = upᶜ := by decide
      exact Finset.mem_compl.mp (hEq ▸ hk)
    have hh := ht (.inl k)
    simp only [a,b,Sum.elim_inl,hn,ite_false,neg_mul,one_mul] at hh
    rw [hvec,inner_add_right,real_inner_smul_right]
    linarith only [hh]
  · have hh := ht (.inr ())
    change 0 < _ at hh
    have hEq : z t j-z t i = b (.inr ())+t*a (.inr ()) := by
      norm_num [a,b,z,saturationRayDepth,ray,Matrix.cons_val]
      ring
    change z t i < z t j
    exact sub_pos.mp (hEq.symm ▸ (by linarith only [hh] : 0 < b (.inr ())+t*a (.inr ())))

open Chamber234Cert in
/-- The 35 edge supplies a uniform upper-rim cover whenever one of
its two depth gaps is positive. Its two edge-on facets are opened
by a small tilt along 46. -/
theorem Chamber29Remaining.saturationRayPoint_of_edge35 (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (hg : let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
      let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
      let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
      let W := -d+fourth0143UpperSlope N*e
      let S := N.s+N.t-1
      let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
      N.t*(e+C) < -(1-N.t)*W ∨
        S*N.h0*(1/fourth0143LowerSlope N+e) < (p-S)*(e+C)+D*W) :
    ChamberSaturationRayPoint N := by
  let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let W := -d+fourth0143UpperSlope N*e
  let S := N.s+N.t-1
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let z := saturationRayDepth N e W C ![1,0,-1]
  have h012 := (h.lowP0_ranked_comparisons N hc hs hp).1
  have hm := ((h.double_negative_height_band N hc hs).lowP0_secondHeight N h.1.2.1 hc.1 hp).1
  have h124 : 0 < N.b2+N.h2 := by
    apply pos_of_mul_pos_right _ (sub_pos.mpr hc.1).le
    nlinarith only [hm,mul_neg_of_pos_of_neg (sub_pos.mpr hc.1) h.1.1,
      mul_neg_of_neg_of_pos N.hb2 (sub_pos.mpr N.hst)]
  have h41 : z 1-z 4 = -(1-N.t)*W-N.t*(e+C) := by
    norm_num [z,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,NF29.S_sp]
    ring
  have h05 : z 5-z 0 = (p-S)*(e+C)+D*W-S*N.h0*(1/fourth0143LowerSlope N+e) := by
    norm_num [z,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,NF29.S_sp]
    dsimp only [S,p,D]
    ring
  rcases hg with hg | hg
  · have hl : z 4 < z 1 := sub_pos.mp (h41.symm ▸ sub_pos.mpr hg)
    obtain ⟨q,hcell,hq⟩ := saturation_upper_35_open N e W C hs h012 h124 4 1 hl
    exact h.saturationRayPoint_of_upper_depth_split N hc hs hp hf he q hcell (Or.inl hq)
  · have hl : z 0 < z 5 := sub_pos.mp (h05.symm ▸ sub_pos.mpr hg)
    obtain ⟨q,hcell,hq⟩ := saturation_upper_35_open N e W C hs h012 h124 0 5 hl
    exact h.saturationRayPoint_of_upper_depth_split N hc hs hp hf he q hcell (Or.inr hq)

/-- The low-P0 cap margin forces the 12 edge to face 035
strictly. The first cap bounds the positive height contribution. -/
theorem Chamber29Remaining.lowP0_edge12_035 (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) : N.DG5 < -N.a0 := by
  have hm := ((h.double_negative_height_band N hc hs).lowP0_secondHeight N h.1.2.1 hc.1 hp).1
  obtain ⟨hdel,_⟩ := secondHeight_margin_cap_cut N hc.1 hm
  have h₂ : -N.a2 < N.b2+N.h2 := by
    dsimp only [NF29.del2] at hdel
    linarith only [hdel]
  have h₀ : N.b0+N.h0-1 < -N.a0 := by
    have hD := N.d035
    apply lt_of_mul_lt_mul_left _ N.hs.le
    nlinarith only [hD, mul_pos (sub_pos.mpr N.hst) (neg_pos.mpr N.ha0)]
  have h₁ := mul_lt_mul_of_pos_right h₂ (neg_pos.mpr N.ha0)
  have h₃ := mul_lt_mul_of_pos_left h₀ (neg_pos.mpr h.1.1)
  dsimp only [NF29.DG5,NF29.D02,NF29.dG]
  nlinarith only [h₁,h₃]

/-- The 12 edge is incident to 012 and 124. Its seven other
facings are fixed throughout the low-P0 branch. -/
private theorem Chamber29Remaining.saturation_edge12_facings (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) :
    let F := s0x_fac29 N.facets
    (∀ i ∈ ({2,3,6,7,8} : Finset (Fin 9)), 0 < ⟪F.N i,x 2-x 1⟫) ∧
    (∀ i ∈ ({1,5} : Finset (Fin 9)), ⟪F.N i,x 2-x 1⟫ < 0) ∧
    (∀ i ∈ ({0,4} : Finset (Fin 9)), ⟪F.N i,x 2-x 1⟫ = 0) := by
  intro F
  have hD : 0 < N.D^2 := sq_pos_of_ne_zero N.hD
  have hm := ((h.double_negative_height_band N hc hs).lowP0_secondHeight N h.1.2.1 hc.1 hp).1
  have ⟨_,h234⟩ := secondHeight_margin_cap_cut N hc.1 hm
  have hP2 : NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t < N.s := by
    dsimp only [NF29.P2_sp]
    nlinarith only [hm,mul_pos (sub_pos.mpr N.hst) N.hh2]
  have h12 (i : Fin 9) : ⟪F.N i,x 2-x 1⟫ = F.f i (x 2)-F.f i (x 1) := by rw [← F.hN]
  have h03 := h.lowP0_edge12_035 N hc hs hp
  have hup (i : Fin 9) (hi : i ∈ ({2,3,6,7,8} : Finset (Fin 9))) :
      0 < ⟪F.N i,x 2-x 1⟫ := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> rw [h12]
    · change 0 < N.f023.f (x 2)-N.f023.f (x 1)
      rw [N.l41_v12_f023]; exact mul_pos N.hDD hD
    · change 0 < N.f035.f (x 2)-N.f035.f (x 1)
      rw [N.l41_v12_f035]; exact mul_pos (sub_pos.mpr h03) hD
    · change 0 < N.f234.f (x 2)-N.f234.f (x 1)
      rw [N.l41_v12_f234]; exact mul_pos (neg_pos.mpr N.hb2) hD
    · change 0 < N.f346.f (x 2)-N.f346.f (x 1)
      rw [N.l41_v12_f346]
      exact mul_pos (sub_pos.mpr h234) hD
    · change 0 < N.f356.f (x 2)-N.f356.f (x 1)
      rw [N.l41_v12_f356]; exact mul_pos (sub_pos.mpr hP2) hD
  have hdown (i : Fin 9) (hi : i ∈ ({1,5} : Finset (Fin 9))) :
      ⟪F.N i,x 2-x 1⟫ < 0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · rw [← F.hN,F.zero 1 1 (by decide),sub_zero]; exact F.neg 1 2 (by decide)
    · rw [← F.hN,F.zero 5 1 (by decide),sub_zero]; exact F.neg 5 2 (by decide)
  have hflat (i : Fin 9) (hi : i ∈ ({0,4} : Finset (Fin 9))) : ⟪F.N i,x 2-x 1⟫ = 0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · rw [← F.hN,F.zero 0 2 (by decide),F.zero 0 1 (by decide),sub_self]
    · rw [← F.hN,F.zero 4 2 (by decide),F.zero 4 1 (by decide),sub_self]
  exact ⟨hup,hdown,hflat⟩

open Chamber234Cert in
/-- The other sampled edge direction supplies 01465 whenever
its single 05 depth comparison is strict. -/
theorem Chamber29Remaining.saturationRayPoint_of_edge12 (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (hg : let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
      let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/
        (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
      let z := saturationRayDepth N e (-d+fourth0143UpperSlope N*e) C (scaledEdge N 2 1)
      z 0 < z 5) : ChamberSaturationRayPoint N := by
  let F := s0x_fac29 N.facets
  let S := N.s+N.t-1
  let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/
    (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
  let W := -d+fourth0143UpperSlope N*e
  let q := scaledEdge N 2 1
  let tilt : Fin 3 → ℝ := ![1,0,-1]
  let ray (a : ℝ) : Fin 3 → ℝ := fun k => q k+a*tilt k
  let z (a : ℝ) := saturationRayDepth N e W C (ray a)
  let gap (a : ℝ) := z a 5-z a 0
  have hS : 0 < S := sub_pos.mpr N.hst
  have hm := ((h.double_negative_height_band N hc hs).lowP0_secondHeight N h.1.2.1 hc.1 hp).1
  have ⟨hdel,_⟩ := secondHeight_margin_cap_cut N hc.1 hm
  have h124 : 0 < N.b2+N.h2 := by
    dsimp only [NF29.del2] at hdel
    linarith only [hdel,h.1.1]
  obtain ⟨hpos,hneg,hzero⟩ := saturation_upper_35_facings N hs
    (h.lowP0_ranked_comparisons N hc hs hp).1 h124
  obtain ⟨hup,hdown,hflat⟩ := h.saturation_edge12_facings N hc hs hp
  have hvec (a : ℝ) : chamberCornerVector x (ray a) = S • (x 2-x 1)+a • (x 3-x 5) := by
    change _ = NF29.S_sp N.s N.t • (x 2-x 1)+a • (x 3-x 5)
    rw [← scaledEdge_vec N 2 1]
    simp [chamberCornerVector,ray,q,tilt,Matrix.cons_val,add_smul,mul_smul,neg_smul]
    module
  have hg₀ : 0 < gap 0 := by
    have hq : ray 0 = q := by funext i; simp [ray]
    dsimp only [gap,z]
    rw [hq]
    exact sub_pos.mpr hg
  have hlin (a : ℝ) : gap a = gap 0+a*(gap 1-gap 0) := by
    simp only [gap,z,saturationRayDepth,ray]
    ring
  have hOpen : IsOpen {a : ℝ | 0 < gap a} := by
    apply isOpen_lt continuous_const
    have hcont : Continuous (fun a : ℝ => gap 0+a*(gap 1-gap 0)) := by fun_prop
    convert hcont using 1
    funext a
    exact hlin a
  obtain ⟨ε,hε,hεball⟩ := Metric.isOpen_iff.mp hOpen 0 hg₀
  let a := ε/2
  have ha : 0 < a := half_pos hε
  have hg' : 0 < gap a := hεball (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    rw [abs_of_pos ha]
    exact half_lt_self hε)
  have hcell : CellAt F {0,2,3,4,6,7,8} {1,5} (chamberCornerVector x (ray a)) := by
    constructor
    · intro i hi
      rw [hvec,inner_add_right,real_inner_smul_right,real_inner_smul_right]
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact add_pos (mul_pos hS (hup _ (by decide))) (mul_pos ha (hpos _ (by decide)))
        | exact add_pos_of_pos_of_nonneg (mul_pos hS (hup _ (by decide)))
            (mul_nonneg ha.le (hzero _ (by decide)).1.ge)
        | exact add_pos_of_nonneg_of_pos (mul_nonneg hS.le (hflat _ (by decide)).ge)
            (mul_pos ha (hpos _ (by decide)))
    · intro i hi
      rw [hvec,inner_add_right,real_inner_smul_right,real_inner_smul_right]
      exact add_neg (mul_neg_of_pos_of_neg hS (hdown i hi)) (mul_neg_of_pos_of_neg ha (hneg i hi))
  exact h.saturationRayPoint_of_upper_depth_split N hc hs hp hf he (ray a) hcell (Or.inr (sub_pos.mp hg'))

open Chamber234Cert in
/-- A weighted 05 depth gap on the two geometric edge directions. -/
noncomputable def saturationEdgePairGap (N : NF29 x) (w e C : ℝ) : ℝ :=
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/
    (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
  let W := -d+fourth0143UpperSlope N*e
  let z := saturationRayDepth N e W C ![1,0,-1]
  let y := saturationRayDepth N e W C (scaledEdge N 2 1)
  w*(z 5-z 0)+(1-w)*(y 5-y 0)

/-- The two-edge test has only shape inputs. On the line where
the 35 edge has a 14 tie, check a weighted 05 gap at the two
coupling endpoints. -/
def SaturationEdgePairShape (N : NF29 x) : Prop :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let r := fourth0143UpperSlope N
  let F := N.s*N.b0-N.t*N.a0
  let E := F*d/(K+r*F)
  let L := fun e => -(1-N.t)*(-d+r*e)/N.t-e
  N.s+N.t-1 ≤ p ∧ ∃ w ∈ Set.Icc (0:ℝ) 1,
    0 < saturationEdgePairGap N w 0 (L 0) ∧ 0 < saturationEdgePairGap N w E (L E)

open Chamber234Cert in
/-- The shape test covers the entire allowed metric interval:
below the 14 line use edge 35, and above it use a strict 05
gap on whichever edge makes the weighted sum positive. -/
theorem Chamber29Remaining.saturationRayPoint_of_edgePairShape (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (hshape : SaturationEdgePairShape N) : ChamberSaturationRayPoint N := by
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let r := fourth0143UpperSlope N
  let F := N.s*N.b0-N.t*N.a0
  let E := F*d/(K+r*F)
  let W := fun e => -d+r*e
  let L := fun e => -(1-N.t)*W e/N.t-e
  let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let S := N.s+N.t-1
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  obtain ⟨hSP,w,hw,h0,hE⟩ := hshape
  change S ≤ p at hSP
  change 0 < saturationEdgePairGap N w 0 (L 0) at h0
  change 0 < saturationEdgePairGap N w E (L E) at hE
  have hm := h.saturationCovector_metric_domain N hc hs hp hf he
  have he0 : 0 ≤ e := hm.1
  have hcap := hm.2.2.2.2.1
  change K*e < F*(-W e) at hcap
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hK : 0 < K := add_pos (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20)))
    (fourth0143_P0_pos N h.1.2.1)
  have hF : 0 < F := sub_pos.mpr
    ((mul_neg_of_pos_of_neg N.ht N.ha0).trans (mul_pos N.hs h.1.2.1))
  have hr := (h.lowP0_lowerSlope_view N hc hs hp hf).1.trans
    (fourth0143_lowerSlope_lt_upperSlope N hf)
  have hG : 0 < K+r*F := add_pos hK (mul_pos hr hF)
  have heE : e < E := by
    apply (lt_div_iff₀ hG).2
    dsimp only [W] at hcap
    nlinarith only [hcap]
  have h14 : N.t*(e+L e) = -(1-N.t)*W e := by
    dsimp only [L]
    field_simp [N.ht.ne'] <;> ring
  by_cases hCL : C < L e
  · exact h.saturationRayPoint_of_edge35 N hc hs hp hf he
      (Or.inl (by nlinarith only [h14,mul_lt_mul_of_pos_left hCL N.ht]))
  have hL : L e ≤ C := le_of_not_gt hCL
  have haff : E*saturationEdgePairGap N w e (L e) =
      (E-e)*saturationEdgePairGap N w 0 (L 0)+e*saturationEdgePairGap N w E (L E) := by
    simp only [saturationEdgePairGap,L,W,saturationRayDepth]
    ring
  have hmL : 0 < saturationEdgePairGap N w e (L e) := by
    apply pos_of_mul_pos_right _ (he0.trans heE.le)
    rw [haff]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr heE) h0) (mul_nonneg he0 hE.le)
  have hdelta : saturationEdgePairGap N w e C-saturationEdgePairGap N w e (L e) =
      (C-L e)*(p-S)*(w+(1-w)*(N.t-N.D234)) := by
    norm_num [saturationEdgePairGap,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,
      Matrix.cons_val,NF29.S_sp]
    dsimp only [S,p]
    ring
  have hD := (secondHeight_margin_cap_cut N hc.1
    ((h.double_negative_height_band N hc hs).lowP0_secondHeight N h.1.2.1 hc.1 hp).1).2
  have hmono : 0 ≤ saturationEdgePairGap N w e C-saturationEdgePairGap N w e (L e) := by
    rw [hdelta]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hSP))
      (add_nonneg hw.1 (mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr hD.le)))
  have hgap : 0 < saturationEdgePairGap N w e C :=
    hmL.trans_le (sub_nonneg.mp hmono)
  let z := saturationRayDepth N e (W e) C ![1,0,-1]
  let y := saturationRayDepth N e (W e) C (scaledEdge N 2 1)
  change 0 < w*(z 5-z 0)+(1-w)*(y 5-y 0) at hgap
  by_cases hz : z 0 < z 5
  · have h05 : z 5-z 0 = (p-S)*(e+C)+D*W e-S*N.h0*(1/fourth0143LowerSlope N+e) := by
      norm_num [z,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,NF29.S_sp]
      dsimp only [S,p,D]
      ring
    exact h.saturationRayPoint_of_edge35 N hc hs hp hf he
      (Or.inr (by linarith only [h05,sub_pos.mpr hz]))
  · apply h.saturationRayPoint_of_edge12 N hc hs hp hf he
    change y 0 < y 5
    have hnon := mul_nonpos_of_nonneg_of_nonpos hw.1 (sub_nonpos.mpr (le_of_not_gt hz))
    exact sub_pos.mp (pos_of_mul_pos_right
      (show 0 < (1-w)*(y 5-y 0) by linarith only [hgap,hnon]) (sub_nonneg.mpr hw.2))

/-- The cap determinant has a positive contribution from the
first base-plane offset. -/
theorem saturation_P0_sub_S (N : NF29 x) :
    NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t-(N.s+N.t-1) =
      (N.s+N.t-1)*(N.b0-1)+N.t*N.del0 := by
  dsimp [NF29.P0_sp,NF29.del0]
  ring

theorem saturation_S_lt_P0_of_b0_ge_one (N : NF29 x) (hb : 1 ≤ N.b0) :
    N.s+N.t-1 < NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t := by
  apply sub_pos.mp
  rw [saturation_P0_sub_S]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr N.hst.le) (sub_nonneg.mpr hb))
    (mul_pos N.ht (by dsimp only [NF29.del0]; linarith only [N.t345_0]))

open Chamber234Cert in
/-- On the 035 wall, the 12-edge 05 gap along the 35-edge 14 tie
has slope proportional to P0-S and to the 124 facing margin. -/
theorem saturationEdge12Gap_tie_slope (N : NF29 x) (e : ℝ)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0) :
    let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let S := N.s+N.t-1
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
    let r := fourth0143UpperSlope N
    let L := fun u => -(1-N.t)*(-d+r*u)/N.t-u
    N.t*(saturationEdgePairGap N 0 e (L e)-saturationEdgePairGap N 0 0 (L 0)) =
      e*(p-S)*S*(N.t*N.h2+r*(N.b2+N.t*N.h2)) := by
  intro p S d r L
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let T := N.t-N.D234
  let J := N.s-NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t
  let H := S*N.h2
  have hA : r*D = p-S+S*N.h0 := by
    change r*D = _ at h035
    rw [h035]
    dsimp only [p,S,NF29.P0_sp]
    ring
  have hJ : N.t*J-(1-N.t)*T = S*(N.b2+N.t*N.h2) := by
    dsimp only [J,T,S,NF29.P2_sp,NF29.D234]
    ring
  have hL : N.t*(L e-L 0) = -((1-N.t)*r+N.t)*e := by
    dsimp only [L]
    field_simp [N.ht.ne']
    ring
  have hgap : saturationEdgePairGap N 0 e (L e)-saturationEdgePairGap N 0 0 (L 0) =
      e*((r*D-S*N.h0)*T+(p-S)*(H+r*J))+(p-S)*T*(L e-L 0) := by
    simp only [saturationEdgePairGap,zero_mul,sub_zero,one_mul,zero_add]
    norm_num [saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val]
    dsimp only [p,S,D,T,J,H,r,NF29.S_sp]
    ring
  rw [hgap]
  dsimp only [H]
  linear_combination e*N.t*T*hA+e*(p-S)*r*hJ+(p-S)*T*hL

/-- On the 035 wall in low P0, one strict zero-coupling 05 gap
on edge 12 supplies the full two-edge shape certificate. -/
theorem Chamber29Remaining.saturationEdgePairShape_of_edge12_zero (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (hSP : N.s+N.t-1 ≤ NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (h0 : let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
      0 < saturationEdgePairGap N 0 0 ((1-N.t)*d/N.t)) :
    SaturationEdgePairShape N := by
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let X := (1-N.t)*(-N.a0)-N.s*N.b0
  let d := X/K
  let r := fourth0143UpperSlope N
  let F := N.s*N.b0-N.t*N.a0
  let E := F*d/(K+r*F)
  let L := fun u => -(1-N.t)*(-d+r*u)/N.t-u
  have hb := h.1.2.1
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hK : 0 < K := add_pos (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20)))
    (fourth0143_P0_pos N hb)
  have hX : 0 < X := by
    obtain ⟨hY,_,hh,_,_⟩ := h.double_negative_height_band N hc hs
    exact pos_of_mul_pos_right ((mul_pos N.hh0 hY).trans hh) N.hh2.le
  have hlr := fourth0143_lowerSlope_lt_upperSlope N hf
  have hr : 0 < r := (h.lowP0_lowerSlope_view N hc hs hp hf).1.trans hlr
  have hF : 0 < F := sub_pos.mpr ((mul_neg_of_pos_of_neg N.ht N.ha0).trans (mul_pos N.hs hb))
  have hE : 0 < E := div_pos (mul_pos hF (div_pos hX hK)) (add_pos hK (mul_pos hr hF))
  have h124 := ((fourth0143_le_upperSlope_iff N hf r hlr.le).mp le_rfl).2.2
  have h124' : 0 ≤ N.t*N.h2+r*(N.b2+N.t*N.h2) := by linarith only [h124]
  have hL0 : L 0 = (1-N.t)*d/N.t := by dsimp only [L]; ring
  have h0' : 0 < saturationEdgePairGap N 0 0 (L 0) := by rwa [hL0]
  have hi := saturationEdge12Gap_tie_slope N E h035
  change N.t*(saturationEdgePairGap N 0 E (L E)-saturationEdgePairGap N 0 0 (L 0)) =
    E*(p-(N.s+N.t-1))*(N.s+N.t-1)*(N.t*N.h2+r*(N.b2+N.t*N.h2)) at hi
  have hcmp : 0 ≤ saturationEdgePairGap N 0 E (L E)-saturationEdgePairGap N 0 0 (L 0) := by
    apply nonneg_of_mul_nonneg_right _ N.ht
    rw [hi]
    exact mul_nonneg (mul_nonneg (mul_nonneg hE.le (sub_nonneg.mpr hSP))
      (sub_nonneg.mpr N.hst.le)) h124'
  exact ⟨hSP,0,⟨le_rfl,zero_le_one⟩,h0',h0'.trans_le (sub_nonneg.mp hcmp)⟩

/-- Two mixed-sign endpoint tests admit the same convex weight
when the product of the favorable gaps exceeds the adverse product. -/
theorem saturation_weight_of_crossing (a b c d : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hm : b*c < a*d) :
    ∃ w ∈ Set.Icc (0:ℝ) 1, 0 < w*a+(1-w)*b ∧ 0 < w*c+(1-w)*d := by
  by_cases hb : 0 < b
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simpa using hb,by simpa using hd⟩
  by_cases hc : 0 < c
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,by simpa using ha,by simpa using hc⟩
  let lo := -b/(a-b)
  let hi := d/(d-c)
  have hAB : 0 < a-b := sub_pos.mpr ((le_of_not_gt hb).trans_lt ha)
  have hDC : 0 < d-c := sub_pos.mpr ((le_of_not_gt hc).trans_lt hd)
  have hh : lo < hi := (div_lt_div_iff₀ hAB hDC).2 (by nlinarith only [hm])
  obtain ⟨w,hl,hu⟩ := exists_between hh
  have hw0 : 0 ≤ w := (div_nonneg (neg_nonneg.mpr (le_of_not_gt hb)) hAB.le).trans hl.le
  have hw1 : w ≤ 1 := hu.le.trans ((div_le_iff₀ hDC).2 (by linarith only [le_of_not_gt hc]))
  refine ⟨w,⟨hw0,hw1⟩,?_,?_⟩
  · have h := (div_lt_iff₀ hAB).1 hl
    nlinarith only [h]
  · have h := (lt_div_iff₀ hDC).1 hu
    nlinarith only [h]

/-- Opposite edges can supply the two endpoint gaps. In the
mixed-sign case, their positive gap product must dominate the
product of the two nonpositive gaps. -/
theorem saturationEdgePairShape_of_crossing (N : NF29 x)
    (hSP : N.s+N.t-1 ≤ NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (hg : let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let K := N.t*(N.h0-1)+p
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
      let r := fourth0143UpperSlope N
      let F := N.s*N.b0-N.t*N.a0
      let E := F*d/(K+r*F)
      let L := fun u => -(1-N.t)*(-d+r*u)/N.t-u
      let a := saturationEdgePairGap N 1 0 (L 0)
      let b := saturationEdgePairGap N 0 0 (L 0)
      let c := saturationEdgePairGap N 1 E (L E)
      let d' := saturationEdgePairGap N 0 E (L E)
      0 < a ∧ 0 < d' ∧ b*c < a*d') :
    SaturationEdgePairShape N := by
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let r := fourth0143UpperSlope N
  let F := N.s*N.b0-N.t*N.a0
  let E := F*d/(K+r*F)
  let L := fun u => -(1-N.t)*(-d+r*u)/N.t-u
  let a := saturationEdgePairGap N 1 0 (L 0)
  let b := saturationEdgePairGap N 0 0 (L 0)
  let c := saturationEdgePairGap N 1 E (L E)
  let d' := saturationEdgePairGap N 0 E (L E)
  obtain ⟨ha,hd,hm⟩ := hg
  change 0 < a at ha
  change 0 < d' at hd
  change b*c < a*d' at hm
  obtain ⟨w,hw,h0,hE⟩ := saturation_weight_of_crossing a b c d' ha hd hm
  refine ⟨hSP,w,hw,?_,?_⟩
  · change 0 < saturationEdgePairGap N w 0 (L 0)
    have he : saturationEdgePairGap N w 0 (L 0) = w*a+(1-w)*b := by
      simp [a,b,saturationEdgePairGap]
    rwa [he]
  · change 0 < saturationEdgePairGap N w E (L E)
    have he : saturationEdgePairGap N w E (L E) = w*c+(1-w)*d' := by
      simp [c,d',saturationEdgePairGap]
    rwa [he]

/-- On the 035 wall the remaining 015 facing is precisely the
sign of P0-S. The 015/035 tie is the equality case. -/
theorem saturation_015_margin_on_035 (N : NF29 x)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0) :
    ((1-N.s)*N.h0-fourth0143UpperSlope N*(N.a0+N.s*N.h0))*
      NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (-N.a0)*(NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t-(N.s+N.t-1)) := by
  have hi : (1-N.s)*N.h0*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t -
      ((1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)*(N.a0+N.s*N.h0) =
      (-N.a0)*(NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t-(N.s+N.t-1)) := by
    dsimp only [NF29.P0_sp,NF29.D035_sp]
    ring
  linear_combination hi-(N.a0+N.s*N.h0)*h035

/-- The closed upper facings prove the cap sign required by the
two-edge shape test, including the tie. -/
theorem saturation_S_le_P0_on_035 (N : NF29 x) (hf : Fourth0143LowerFacings N)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0) :
    N.s+N.t-1 ≤ NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t := by
  have hl := (fourth0143_lowerSlope_lt_upperSlope N hf).le
  have h015 := ((fourth0143_le_upperSlope_iff N hf _ hl).1 le_rfl).1
  have hd : 0 ≤ NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t := N.d035.le
  have hh := mul_nonneg (sub_nonneg.mpr h015) hd
  rw [saturation_015_margin_on_035 N h035] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (neg_pos.mpr N.ha0))

/-- On the 035 wall a single zero-coupling comparison suffices
for all normalized metrics whenever the 12 edge wins there. -/
theorem Chamber29Remaining.saturationRayPoint_of_edge12_zero (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (h0 : let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
      0 < saturationEdgePairGap N 0 0 ((1-N.t)*d/N.t)) :
    ChamberSaturationRayPoint N :=
  h.saturationRayPoint_of_edgePairShape N hc hs hp hf he
    (h.saturationEdgePairShape_of_edge12_zero N hc hs hp hf h035
      (saturation_S_le_P0_on_035 N hf h035) h0)


open Chamber234Cert in
/-- A closed 01465 ray whose 05 depth gap is positive can be
moved into the cell while retaining that comparison. -/
theorem saturation_upper_closed_05 (N : NF29 x) (e W C : ℝ) (q a : Fin 3 → ℝ)
    (hq : CellLe (s0x_fac29 N.facets) {0,2,3,4,6,7,8} {1,5} (chamberCornerVector x q))
    (ha : CellAt (s0x_fac29 N.facets) {0,2,3,4,6,7,8} {1,5} (chamberCornerVector x a))
    (hd : saturationRayDepth N e W C q 0 < saturationRayDepth N e W C q 5) :
    ∃ y : Fin 3 → ℝ,
      CellAt (s0x_fac29 N.facets) {0,2,3,4,6,7,8} {1,5} (chamberCornerVector x y) ∧
      saturationRayDepth N e W C y 0 < saturationRayDepth N e W C y 5 := by
  let ray (u : ℝ) : Fin 3 → ℝ := fun k => q k+u*(a k-q k)
  let gap (y : Fin 3 → ℝ) := saturationRayDepth N e W C y 5-saturationRayDepth N e W C y 0
  have hv (u : ℝ) : chamberCornerVector x (ray u) =
      chamberCornerVector x q+u • (chamberCornerVector x a-chamberCornerVector x q) := by
    simp only [chamberCornerVector,ray]
    module
  have hg (u : ℝ) : gap (ray u) = gap q+u*(gap a-gap q) := by
    simp only [gap,saturationRayDepth,ray]
    ring
  have ht : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < gap q+u*(gap a-gap q) :=
    eventually_pos_affine (Or.inl (sub_pos.mpr hd))
  obtain ⟨u,hcell,hgap⟩ := ((eventually_cellAt ha hq).and ht).exists
  refine ⟨ray u, hv u ▸ hcell, sub_pos.mp ?_⟩
  change 0 < gap (ray u)
  rwa [hg u]

/-- A ray on the 035 plane makes the 012 facing affine in its
second coordinate. This gives the intersection without a three-dimensional solve. -/
theorem saturation_012_035_facing (N : NF29 x) (u : ℝ)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0) :
    let r := fourth0143UpperSlope N
    let v := chamberCornerVector x ![1,u,r*u-1]
    ⟪(s0x_fac29 N.facets).N 3,v⟫ = 0 ∧
    ⟪(s0x_fac29 N.facets).N 0,v⟫ =
      (N.P4-N.D02+u*(N.t*N.P4-(1-N.s)*N.P5+r*(N.s*N.P5-(1-N.t)*N.P4)))*N.D^2 := by
  intro r v
  let F := s0x_fac29 N.facets
  have h3 := fourth0143_035_axial_facing N
  have h0 := fourth0143_012_axial_facing N
  obtain ⟨_,h3v,h0v,_⟩ := fourthEdge_reverse_facing_values N
  have h3f : ⟪F.N 3,x 5-x 6⟫ = NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t*N.D^2 := by
    rw [← h3]
    change ⟪F.N 3,x 5-x 6⟫ = ⟪F.N 3,x 3-x 6⟫
    simp only [← F.hN]
    change N.f035.f (x 5)-N.f035.f (x 6) = N.f035.f (x 3)-N.f035.f (x 6)
    rw [N.f035.zero 5 (by decide),N.f035.zero 3 (by decide)]
  have h0f : ⟪F.N 0,x 5-x 6⟫ = (N.s*N.P5-(1-N.t)*N.P4)*N.D^2 := by
    rw [← F.hN]
    change N.f012.f (x 5)-N.f012.f (x 6) = _
    dsimp only [NF29.f012,Face16.ofPoly,NF29.P4,NF29.P5]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  have he : x 4-x 6 = -(x 6-x 4) := by abel
  norm_num [v,chamberCornerVector,Matrix.cons_val]
  simp only [inner_add_right,real_inner_smul_right]
  rw [he,inner_neg_right,inner_neg_right,h3,h0,h3v,h0v,h3f,h0f]
  constructor
  · dsimp only [r]
    linear_combination u*N.D^2*h035
  · ring

open Chamber234Cert in
/-- A weighted 05 gap for a fixed ray and edge 12 at the two coupling endpoints
on the 35-edge 14 tie line. -/
def SaturationClosedPairShape (N : NF29 x) (q : Fin 3 → ℝ) : Prop :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let r := fourth0143UpperSlope N
  let F := N.s*N.b0-N.t*N.a0
  let E := F*d/(K+r*F)
  let W := fun e => -d+r*e
  let L := fun e => -(1-N.t)*W e/N.t-e
  let gap (y : Fin 3 → ℝ) (u v : ℝ) :=
    saturationRayDepth N u (W u) v y 5-saturationRayDepth N u (W u) v y 0
  let b := scaledEdge N 2 1
  ∃ w ∈ Set.Icc (0:ℝ) 1,
    0 < w*gap q 0 (L 0)+(1-w)*gap b 0 (L 0) ∧
    0 < w*gap q E (L E)+(1-w)*gap b E (L E)

open Chamber234Cert in
/-- Check the closed ray and edge 12 by a determinant of four
shape-dependent endpoint gaps. -/
theorem saturationClosedPairShape_of_crossing (N : NF29 x) (q : Fin 3 → ℝ)
    (hg : let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let K := N.t*(N.h0-1)+p
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
      let r := fourth0143UpperSlope N
      let F := N.s*N.b0-N.t*N.a0
      let E := F*d/(K+r*F)
      let W := fun u => -d+r*u
      let L := fun u => -(1-N.t)*W u/N.t-u
      let gap := fun y u => saturationRayDepth N u (W u) (L u) y 5-
        saturationRayDepth N u (W u) (L u) y 0
      let b := scaledEdge N 2 1
      0 < gap q 0 ∧ 0 < gap b E ∧ gap b 0*gap q E < gap q 0*gap b E) :
    SaturationClosedPairShape N q := by
  obtain ⟨ha,hd,hm⟩ := hg
  exact saturation_weight_of_crossing _ _ _ _ ha hd hm

open Chamber234Cert in
/-- On the 035 wall, combine a closed 01465 ray with nonpositive fifth
coefficient and edge 12. A positive weighted gap at both endpoints
covers above the 14 tie line, where edge 35 covers below it. -/
theorem Chamber29Remaining.saturationRayPoint_of_closedPairShape (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (q : Fin 3 → ℝ) (hq2 : q 2 ≤ 0)
    (hq : CellLe (s0x_fac29 N.facets) {0,2,3,4,6,7,8} {1,5} (chamberCornerVector x q))
    (hends : SaturationClosedPairShape N q) : ChamberSaturationRayPoint N := by
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let r := fourth0143UpperSlope N
  let F := N.s*N.b0-N.t*N.a0
  let E := F*d/(K+r*F)
  let W := fun e => -d+r*e
  let L := fun e => -(1-N.t)*W e/N.t-e
  let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let S := N.s+N.t-1
  let depth (y : Fin 3 → ℝ) (u v : ℝ) :=
    saturationRayDepth N u (W u) v y 5-saturationRayDepth N u (W u) v y 0
  let b := scaledEdge N 2 1
  obtain ⟨w,hw,h0,hE⟩ := hends
  let gap (u v : ℝ) := w*depth q u v+(1-w)*depth b u v
  change 0 < gap 0 (L 0) at h0
  change 0 < gap E (L E) at hE
  have hm := h.saturationCovector_metric_domain N hc hs hp hf he
  have he0 : 0 ≤ e := hm.1
  have hcap := hm.2.2.2.2.1
  change K*e < F*(-W e) at hcap
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hK : 0 < K := add_pos (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20)))
    (fourth0143_P0_pos N h.1.2.1)
  have hF : 0 < F := sub_pos.mpr
    ((mul_neg_of_pos_of_neg N.ht N.ha0).trans (mul_pos N.hs h.1.2.1))
  have hr := (h.lowP0_lowerSlope_view N hc hs hp hf).1.trans
    (fourth0143_lowerSlope_lt_upperSlope N hf)
  have hG : 0 < K+r*F := add_pos hK (mul_pos hr hF)
  have heE : e < E := by
    apply (lt_div_iff₀ hG).2
    dsimp only [W] at hcap
    nlinarith only [hcap]
  have h14 : N.t*(e+L e) = -(1-N.t)*W e := by
    dsimp only [L]
    field_simp [N.ht.ne'] <;> ring
  by_cases hCL : C < L e
  · exact h.saturationRayPoint_of_edge35 N hc hs hp hf he
      (Or.inl (by nlinarith only [h14,mul_lt_mul_of_pos_left hCL N.ht]))
  have hL : L e ≤ C := le_of_not_gt hCL
  have haff : E*gap e (L e) = (E-e)*gap 0 (L 0)+e*gap E (L E) := by
    simp only [gap,depth,L,W,saturationRayDepth]
    ring
  have hmL : 0 < gap e (L e) := by
    apply pos_of_mul_pos_right _ (he0.trans heE.le)
    rw [haff]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr heE) h0) (mul_nonneg he0 hE.le)
  have hdepth (y : Fin 3 → ℝ) (u C₁ C₂ : ℝ) :
      depth y u C₁-depth y u C₂ = (C₁-C₂)*(p-S)*(-y 2) := by
    simp only [depth,saturationRayDepth]
    have hcoef : scaledEdge N 5 6 2-scaledEdge N 0 6 2 = S-p := by
      norm_num [scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,NF29.S_sp,S,p]
    linear_combination (C₁-C₂)*y 2*hcoef
  have hb2 : b 2 = N.D234-N.t := by
    norm_num [b,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val]
  have hdelta : gap e C-gap e (L e) =
      (C-L e)*(p-S)*(w*(-q 2)+(1-w)*(N.t-N.D234)) := by
    calc
      _ = w*(depth q e C-depth q e (L e))+(1-w)*(depth b e C-depth b e (L e)) := by
        dsimp only [gap]
        ring
      _ = _ := by rw [hdepth,hdepth,hb2]; ring
  have hD := (secondHeight_margin_cap_cut N hc.1
    ((h.double_negative_height_band N hc hs).lowP0_secondHeight N h.1.2.1 hc.1 hp).1).2
  have hmono : 0 ≤ gap e C-gap e (L e) := by
    rw [hdelta]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr
      (saturation_S_le_P0_on_035 N hf h035)))
      (add_nonneg (mul_nonneg hw.1 (neg_nonneg.mpr hq2))
        (mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr hD.le)))
  have hgap : 0 < gap e C := hmL.trans_le (sub_nonneg.mp hmono)
  by_cases hq05 : 0 < depth q e C
  swap
  · apply h.saturationRayPoint_of_edge12 N hc hs hp hf he
    apply sub_pos.mp
    have hz := mul_nonpos_of_nonneg_of_nonpos hw.1 (le_of_not_gt hq05)
    exact pos_of_mul_pos_right (show 0 < (1-w)*depth b e C by
      dsimp only [gap] at hgap
      linarith only [hgap,hz]) (sub_nonneg.mpr hw.2)
  have h012 := (h.lowP0_ranked_comparisons N hc hs hp).1
  have hm2 := ((h.double_negative_height_band N hc hs).lowP0_secondHeight N h.1.2.1 hc.1 hp).1
  have h124 : 0 < N.b2+N.h2 := by
    apply pos_of_mul_pos_right _ (sub_pos.mpr hc.1).le
    nlinarith only [hm2,mul_neg_of_pos_of_neg (sub_pos.mpr hc.1) h.1.1,
      mul_neg_of_neg_of_pos N.hb2 (sub_pos.mpr N.hst)]
  have hseed : saturationRayDepth N 0 (-1) 0 ![1,0,-1] 4 <
      saturationRayDepth N 0 (-1) 0 ![1,0,-1] 1 := by
    have heq : saturationRayDepth N 0 (-1) 0 ![1,0,-1] 1 -
        saturationRayDepth N 0 (-1) 0 ![1,0,-1] 4 = 1-N.t := by
      norm_num [saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,NF29.S_sp]
      ring
    exact sub_pos.mp (heq.symm ▸ sub_pos.mpr hc.1)
  obtain ⟨a,ha,_⟩ := saturation_upper_35_open N 0 (-1) 0 hs h012 h124 4 1 hseed
  obtain ⟨y,hy,hy05⟩ := saturation_upper_closed_05 N e (W e) C q a hq ha (sub_pos.mp hq05)
  exact h.saturationRayPoint_of_upper_depth_split N hc hs hp hf he y hy (Or.inr hy05)

/-- The slope of the 012 facing on the 035 plane in the chart q₀=1. -/
noncomputable def saturation012035Slope (N : NF29 x) : ℝ :=
  N.t*N.P4-(1-N.s)*N.P5+fourth0143UpperSlope N*(N.s*N.P5-(1-N.t)*N.P4)

/-- The 012/035 intersection in the normalized 01465 ray chart. -/
noncomputable def saturation012035Ray (N : NF29 x) : Fin 3 → ℝ :=
  let u := (N.D02-N.P4)/saturation012035Slope N
  ![1,u,fourth0143UpperSlope N*u-1]

/-- The two active facings of the intersection vanish exactly. -/
theorem saturation012035Ray_ties (N : NF29 x)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (hd : saturation012035Slope N ≠ 0) :
    let v := chamberCornerVector x (saturation012035Ray N)
    ⟪(s0x_fac29 N.facets).N 3,v⟫ = 0 ∧ ⟪(s0x_fac29 N.facets).N 0,v⟫ = 0 := by
  let u := (N.D02-N.P4)/saturation012035Slope N
  obtain ⟨h3,h0⟩ := saturation_012_035_facing N u h035
  change _ = 0 ∧ _ = 0
  refine ⟨h3,?_⟩
  change ⟪(s0x_fac29 N.facets).N 0,chamberCornerVector x ![1,u,fourth0143UpperSlope N*u-1]⟫ = 0
  rw [h0]
  change (N.P4-N.D02+u*saturation012035Slope N)*N.D^2 = 0
  rw [show u*saturation012035Slope N = N.D02-N.P4 from div_mul_cancel₀ _ hd]
  ring

open Chamber234Cert in
/-- To use the intersection, check the remaining seven facings,
the fifth-coordinate sign, and the two-ray endpoint test. -/
theorem Chamber29Remaining.saturationRayPoint_of_012035 (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (hd : saturation012035Slope N ≠ 0)
    (hq2 : saturation012035Ray N 2 ≤ 0)
    (hq : CellLe (s0x_fac29 N.facets) {2,4,6,7,8} {1,5}
      (chamberCornerVector x (saturation012035Ray N)))
    (hends : SaturationClosedPairShape N (saturation012035Ray N)) : ChamberSaturationRayPoint N := by
  obtain ⟨h3,h0⟩ := saturation012035Ray_ties N h035 hd
  refine h.saturationRayPoint_of_closedPairShape N hc hs hp hf he h035 _ hq2 ⟨?_,hq.2⟩ hends
  intro i hi
  by_cases hi0 : i = 0
  · subst i
    exact h0.ge
  by_cases hi3 : i = 3
  · subst i
    exact h3.ge
  apply hq.1
  simpa [Finset.mem_insert,Finset.mem_singleton,hi0,hi3] using hi

/-- Given the 46 rise, six two-comparison tests exhaust the robust
02465 depth orders. -/
def SaturationLower46Orders (R : Fin 7 → Fin 7 → Prop) : Prop :=
  (R 0 2 ∧ R 2 4) ∨ (R 0 5 ∧ R 2 0) ∨ (R 0 5 ∧ R 2 4) ∨
  (R 2 0 ∧ R 6 5) ∨ (R 2 4 ∧ R 6 5) ∨ (R 6 5 ∧ R 5 0)

private theorem SaturationLower46Orders.blocks (R : Fin 7 → Fin 7 → Prop)
    (trans : ∀ {i j k}, R i j → R j k → R i k)
    (h46 : R 4 6) (h : SaturationLower46Orders R) (i : Fin 5) (flip : Bool) :
    let a := fun j => saturationCovector02465Cycle
      (fifthPentagonQuartet i (if flip then (![1,0,3,2] : Fin 4 → Fin 4) j else j))
    ∃ front back : Fin 2, R (a (if front = 0 then 0 else 2))
      (a (if back = 0 then 1 else 3)) := by
  rcases h with ⟨h02,h24⟩ | ⟨h05,h20⟩ | ⟨h05,h24⟩ | ⟨h20,h65⟩ | ⟨h24,h65⟩ | ⟨h65,h50⟩
  · fin_cases i <;> cases flip
    · exact ⟨0,0,h02⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨0,0,h02⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨0,0,h02⟩
    · exact ⟨0,1,(trans h24 h46)⟩
    · exact ⟨0,0,(trans h02 h24)⟩
    · exact ⟨0,1,h46⟩
    · exact ⟨0,0,h24⟩
    · exact ⟨0,1,h46⟩
  · fin_cases i <;> cases flip
    · exact ⟨1,1,h46⟩
    · exact ⟨0,0,h20⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,0,h20⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,0,h20⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,1,h46⟩
    · exact ⟨0,1,(trans h20 h05)⟩
    · exact ⟨0,1,h46⟩
  · fin_cases i <;> cases flip
    · exact ⟨1,1,h46⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,1,(trans h24 h46)⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,1,h46⟩
    · exact ⟨0,0,h24⟩
    · exact ⟨0,1,h46⟩
  · fin_cases i <;> cases flip
    · exact ⟨1,1,h46⟩
    · exact ⟨0,0,h20⟩
    · exact ⟨1,1,(trans h46 h65)⟩
    · exact ⟨0,0,h20⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,0,h20⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,1,h46⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,1,h46⟩
  · fin_cases i <;> cases flip
    · exact ⟨1,1,h46⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨1,1,(trans h46 h65)⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,1,(trans h24 h46)⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,1,h46⟩
    · exact ⟨0,0,h24⟩
    · exact ⟨0,1,h46⟩
  · fin_cases i <;> cases flip
    · exact ⟨1,1,h46⟩
    · exact ⟨1,0,(trans h65 h50)⟩
    · exact ⟨1,1,(trans h46 h65)⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,0,(trans (trans h46 h65) h50)⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,1,h46⟩

private theorem saturationLower46Orders_of_three (z : Fin 7 → ℝ) (h46 : z 4 < z 6)
    (ha : z 2 < z 4 ∨ z 2 < z 5 ∨ z 6 < z 4 ∨ z 6 < z 5)
    (hb : z 0 < z 2 ∨ z 0 < z 5 ∨ z 6 < z 2 ∨ z 6 < z 5)
    (hc : z 2 < z 0 ∨ z 2 < z 4 ∨ z 5 < z 0 ∨ z 5 < z 4) :
    SaturationLower46Orders (fun i j => z i < z j) := by
  unfold SaturationLower46Orders
  grind

/-- The six tests are exact at a fixed ray, including depth ties.
Only three oriented quartets are needed for necessity. -/
theorem saturationLower46Orders_iff (z : Fin 7 → ℝ) (h46 : z 4 < z 6) :
    SaturationLower46Orders (fun i j => z i < z j) ↔
      ∀ (i : Fin 5) (flip : Bool),
        let a := fun j => saturationCovector02465Cycle
          (fifthPentagonQuartet i (if flip then (![1,0,3,2] : Fin 4 → Fin 4) j else j))
        ∃ front back : Fin 2, z (a (if front = 0 then 0 else 2)) <
          z (a (if back = 0 then 1 else 3)) := by
  refine ⟨fun h => SaturationLower46Orders.blocks (fun i j => z i < z j) (fun a b => lt_trans a b) h46 h,?_⟩
  intro h
  apply saturationLower46Orders_of_three z h46
  · obtain ⟨a,b,h⟩ := h 4 false
    fin_cases a <;> fin_cases b
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · obtain ⟨a,b,h⟩ := h 2 false
    fin_cases a <;> fin_cases b
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · obtain ⟨a,b,h⟩ := h 1 true
    fin_cases a <;> fin_cases b
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- A 02465 ray with a 46 rise can be sent to the standard
pointwise certificate using two more depth comparisons. -/
theorem saturationRayBand_lower_of_46_orders (N : NF29 x) (e W C : ℝ)
    (q : Fin 3 → ℝ)
    (hcell : CellAt (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5} (chamberCornerVector x q))
    (h46 : saturationRayDepth N e W C q 4 < saturationRayDepth N e W C q 6)
    (h : SaturationLower46Orders (fun i j => saturationRayDepth N e W C q i <
      saturationRayDepth N e W C q j)) :
    SaturationRayBand N saturationCovector02465Cycle {2,3,6,7,8} {0,1,4,5} e W C C := by
  refine ⟨q,hcell,fun i flip => ?_⟩
  obtain ⟨a,b,hab⟩ := (saturationLower46Orders_iff _ h46).1 h i flip
  refine ⟨a,b,fun v hv => ?_⟩
  have : v = C := by simpa using hv
  subst v
  exact hab

open Chamber234Cert in
/-- Edge 01 provides a closed 02465 view when its seven nonincident
facings are strict. Tilting toward vertex 6 opens the two incident
facets without disturbing any of the strict quartet comparisons. -/
private theorem saturationRayBand_lower_of_edge01_aux (N : NF29 x) (e W C : ℝ)
    (hfac : CellAt (s0x_fac29 N.facets) {2,3,6,7,8} {4,5} (x 0-x 1))
    (h46 : saturationRayDepth N e W C (scaledEdge N 0 1) 4 <
      saturationRayDepth N e W C (scaledEdge N 0 1) 6)
    (hdepth : let z := saturationRayDepth N e W C (scaledEdge N 0 1)
      let t := saturationRayDepth N e W C (scaledEdge N 6 1)
      SaturationLower46Orders (fun i j => z i < z j) ∨
        (z 0 = z 5 ∧ t 0 < t 5 ∧ (z 2 < z 0 ∨ z 2 < z 4))) :
    SaturationRayBand N saturationCovector02465Cycle {2,3,6,7,8} {0,1,4,5} e W C C := by
  let F := s0x_fac29 N.facets
  let S := N.s+N.t-1
  let q := scaledEdge N 0 1
  let tilt := scaledEdge N 6 1
  let ray (u : ℝ) : Fin 3 → ℝ := fun k => q k+u*tilt k
  let z (u : ℝ) := saturationRayDepth N e W C (ray u)
  have hS : 0 < S := sub_pos.mpr N.hst
  have hvec (u : ℝ) : chamberCornerVector x (ray u) = S • (x 0-x 1)+u • (S • (x 6-x 1)) := by
    have hlin : chamberCornerVector x (ray u) =
        chamberCornerVector x q+u • chamberCornerVector x tilt := by
      simp only [chamberCornerVector,ray]
      module
    rw [hlin,scaledEdge_vec,scaledEdge_vec]
    rfl
  have hrow (i : Fin 9) (u : ℝ) : ⟪F.N i,chamberCornerVector x (ray u)⟫ =
      S*⟪F.N i,x 0-x 1⟫+u*(S*⟪F.N i,x 6-x 1⟫) := by
    rw [hvec,inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right]
  have hzero (i : Fin 9) (hi : i ∈ ({0,1} : Finset (Fin 9))) :
      ⟪F.N i,x 0-x 1⟫ = 0 ∧ ⟪F.N i,x 6-x 1⟫ < 0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · rw [← F.hN 0,← F.hN 0,F.zero 0 0 (by decide),F.zero 0 1 (by decide),sub_zero]
      exact ⟨rfl,by simpa using F.neg 0 6 (by decide)⟩
    · rw [← F.hN 1,← F.hN 1,F.zero 1 0 (by decide),F.zero 1 1 (by decide),sub_zero]
      exact ⟨rfl,by simpa using F.neg 1 6 (by decide)⟩
  have hcell : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      CellAt F {2,3,6,7,8} {0,1,4,5} (chamberCornerVector x (ray u)) := by
    refine (Filter.eventually_all_finset _ |>.2 fun i hi => ?_).and
      (Filter.eventually_all_finset _ |>.2 fun i hi => ?_)
    · have hh := eventually_pos_affine (B := S*⟪F.N i,x 6-x 1⟫)
          (Or.inl (mul_pos hS (hfac.1 i hi)))
      exact hh.mono fun u hu => by rwa [hrow]
    · have ht : 0 < -(S*⟪F.N i,x 0-x 1⟫) ∨
          (-(S*⟪F.N i,x 0-x 1⟫) = 0 ∧ 0 < -(S*⟪F.N i,x 6-x 1⟫)) := by
        by_cases hj : i ∈ ({0,1} : Finset (Fin 9))
        · obtain ⟨h0,h1⟩ := hzero i hj
          exact Or.inr ⟨by rw [h0,mul_zero,neg_zero],neg_pos.mpr (mul_neg_of_pos_of_neg hS h1)⟩
        · have hk : i ∈ ({4,5} : Finset (Fin 9)) := by
            fin_cases i <;> simp_all
          exact Or.inl (neg_pos.mpr (mul_neg_of_pos_of_neg hS (hfac.2 i hk)))
      exact (eventually_pos_affine ht).mono fun u hu => by rw [hrow]; linarith only [hu]
  have hpreserve (i j : Fin 7)
      (hd : saturationRayDepth N e W C q i < saturationRayDepth N e W C q j) :
      ∀ᶠ u in 𝓝[>] (0 : ℝ), z u i < z u j := by
    let gap (y : Fin 3 → ℝ) := saturationRayDepth N e W C y j-saturationRayDepth N e W C y i
    have he (u : ℝ) : z u j-z u i = gap q+u*gap tilt := by
      simp only [gap,z,ray,saturationRayDepth]
      ring
    exact (eventually_pos_affine (B := gap tilt) (Or.inl (sub_pos.mpr hd))).mono
      fun u hu => sub_pos.mp (he u ▸ hu)
  rcases hdepth with hdepth | ⟨h05,ht05,h2⟩
  · have horder := (saturationLower46Orders_iff _ h46).1 hdepth
    choose front back hcompare using horder
    have hall : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ (i : Fin 5) (flip : Bool),
        let a := fun j => saturationCovector02465Cycle
          (fifthPentagonQuartet i (if flip then (![1,0,3,2] : Fin 4 → Fin 4) j else j))
        z u (a (if front i flip = 0 then 0 else 2)) <
          z u (a (if back i flip = 0 then 1 else 3)) := by
      apply Filter.eventually_all.2
      intro i
      apply Filter.eventually_all.2
      intro flip
      exact hpreserve _ _ (hcompare i flip)
    obtain ⟨u,hu,hz⟩ := (hcell.and hall).exists
    refine ⟨ray u,hu,fun i flip => ⟨front i flip,back i flip,fun y hy => ?_⟩⟩
    have : y = C := by simpa using hy
    subst y
    exact hz i flip
  · have h05' : ∀ᶠ u in 𝓝[>] (0 : ℝ), z u 0 < z u 5 := by
      have hh (u : ℝ) : z u 5-z u 0 =
          u*(saturationRayDepth N e W C tilt 5-saturationRayDepth N e W C tilt 0) := by
        change saturationRayDepth N e W C q 0 = saturationRayDepth N e W C q 5 at h05
        simp only [z,ray,saturationRayDepth] at h05 ⊢
        linear_combination -h05
      filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with u hu
      exact sub_pos.mp ((hh u).symm ▸ mul_pos hu (sub_pos.mpr ht05))
    have hh := (hcell.and (hpreserve 4 6 h46)).and h05'
    rcases h2 with h20 | h24
    · obtain ⟨u,⟨⟨hc,h46⟩,h05⟩,h20⟩ := (hh.and (hpreserve 2 0 h20)).exists
      exact saturationRayBand_lower_of_46_orders N e W C (ray u) hc h46
        (Or.inr (Or.inl ⟨h05,h20⟩))
    · obtain ⟨u,⟨⟨hc,h46⟩,h05⟩,h24⟩ := (hh.and (hpreserve 2 4 h24)).exists
      exact saturationRayBand_lower_of_46_orders N e W C (ray u) hc h46
        (Or.inr (Or.inr (Or.inl ⟨h05,h24⟩)))

open Chamber234Cert in
/-- Open the two incident facings while keeping the strict depth orders. -/
theorem saturationRayBand_lower_of_edge01 (N : NF29 x) (e W C : ℝ)
    (hfac : CellAt (s0x_fac29 N.facets) {2,3,6,7,8} {4,5} (x 0-x 1))
    (h46 : saturationRayDepth N e W C (scaledEdge N 0 1) 4 <
      saturationRayDepth N e W C (scaledEdge N 0 1) 6)
    (hdepth : SaturationLower46Orders (fun i j =>
      saturationRayDepth N e W C (scaledEdge N 0 1) i <
        saturationRayDepth N e W C (scaledEdge N 0 1) j)) :
    SaturationRayBand N saturationCovector02465Cycle {2,3,6,7,8} {0,1,4,5} e W C C :=
  saturationRayBand_lower_of_edge01_aux N e W C hfac h46 (Or.inl hdepth)

open Chamber234Cert in
/-- The upper length cap for edge 01 and strict Schur positivity
force the 46 rise of that same ray. They also give the weak 65 rise. -/
theorem saturationEdge01_order_of_metric (N : NF29 x)
    (hm : SaturationCovectorMetricDomain N) (hl : 0 ≤ fourth0143LowerSlope N)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) :
    let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
    let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
    let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
    let W := -d+fourth0143UpperSlope N*e
    let z := saturationRayDepth N e W C (scaledEdge N 0 1)
    z 4 < z 6 ∧ z 6 ≤ z 5 ∧
      NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t < N.s := by
  intro e C p d W z
  let S := N.s+N.t-1
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let B := -S*N.h0*e+(D-N.s)*W
  have hS : 0 < S := sub_pos.mpr N.hst
  have hcap : C ≤ B/(N.t-p) := (hm.2.2.2.2.2.2.trans (min_le_left _ _))
  have hF := (le_div_iff₀ (sub_pos.mpr hp)).1 hcap
  have hW : W < 0 := by
    have hr := hm.2.2.2.1
    change fourth0143UpperSlope N*e < d at hr
    dsimp only [W]
    linarith only [hr]
  have hCW : W^2 < C := (le_add_of_nonneg_right (mul_nonneg hl (sq_nonneg e))).trans_lt hm.2.1
  have hg : (D-N.s)+W*(p-N.t) < 0 := by
    apply neg_of_mul_pos_left _ hW.le
    dsimp only [B] at hF
    have hh := mul_lt_mul_of_pos_left hCW (sub_pos.mpr hp)
    have he := mul_nonneg (mul_nonneg hS.le N.hh0.le) hm.1
    nlinarith only [hF,hh,he]
  have h4 : z 4-z 6 = S*((D-N.s)+W*(p-N.t)) := by
    norm_num [z,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,NF29.S_sp,S,D,p]
  have h5 : z 5-z 6 = S*(B-(N.t-p)*C) := by
    norm_num [z,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,NF29.S_sp,S,D,p,B]
    left
    ring
  exact ⟨sub_neg.mp (h4.symm ▸ mul_neg_of_pos_of_neg hS hg),
    sub_nonneg.mp (h5.symm ▸ mul_nonneg hS.le (by linarith only [hF])),
    sub_neg.mp (by linarith only [hg,mul_pos_of_neg_of_neg hW (sub_neg.mpr hp)])⟩

open Chamber234Cert in
/-- With the low-P0 metric, the sign of facet 234 is the only
nonincident facing check for edge 01. -/
theorem saturationEdge01_facings (N : NF29 x)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t)
    (hD : NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t < N.s)
    (h234 : 0 < N.f234.f (x 0)-N.f234.f (x 1)) :
    CellAt (s0x_fac29 N.facets) {2,3,6,7,8} {4,5} (x 0-x 1) := by
  let F := s0x_fac29 N.facets
  let S := N.s+N.t-1
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  have hS : 0 < S := sub_pos.mpr N.hst
  have hq : scaledEdge N 0 1 = ![S*N.h0,D-N.s,p-N.t] := by
    ext i
    fin_cases i <;> simp [scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,NF29.S_sp,S,D,p]
  have hvec : S • (x 0-x 1) =
      (S*N.h0) • (x 3-x 6)+(D-N.s) • (x 4-x 6)+(p-N.t) • (x 5-x 6) := by
    change NF29.S_sp N.s N.t • (x 0-x 1) = _
    rw [← scaledEdge_vec N 0 1,hq]
    rfl
  have hinner (i j : Fin 7) (k : Fin 9) :
      ⟪F.N k,x i-x j⟫ = F.f k (x i)-F.f k (x j) := by rw [← F.hN]
  have hrow (k : Fin 9) :
      S*⟪F.N k,x 0-x 1⟫ =
        S*N.h0*⟪F.N k,x 3-x 6⟫+(D-N.s)*⟪F.N k,x 4-x 6⟫+
          (p-N.t)*⟪F.N k,x 5-x 6⟫ := by
    have hh := congrArg (fun v : ℝ³ => ⟪F.N k,v⟫) hvec
    simpa only [inner_add_right,real_inner_smul_right] using hh
  constructor
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · rw [hinner,F.zero 2 0 (by decide),zero_sub,neg_pos]
      exact F.neg 2 1 (by decide)
    · rw [hinner,F.zero 3 0 (by decide),zero_sub,neg_pos]
      exact F.neg 3 1 (by decide)
    · rw [hinner]
      exact h234
    · apply pos_of_mul_pos_right _ hS.le
      rw [hrow,hinner,hinner,hinner]
      simp only [F.zero 7 3 (by decide),F.zero 7 4 (by decide),F.zero 7 6 (by decide),
        sub_zero,mul_zero,zero_add]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hp) (F.neg 7 5 (by decide))
    · apply pos_of_mul_pos_right _ hS.le
      rw [hrow,hinner,hinner,hinner]
      simp only [F.zero 8 3 (by decide),F.zero 8 5 (by decide),F.zero 8 6 (by decide),
        sub_zero,mul_zero,zero_add,add_zero]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hD) (F.neg 8 4 (by decide))
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · rw [hinner,F.zero 4 1 (by decide),sub_zero]
      exact F.neg 4 0 (by decide)
    · rw [hinner,F.zero 5 1 (by decide),sub_zero]
      exact F.neg 5 0 (by decide)

open Chamber234Cert in
/-- The saturation metric supplies the 46 rise and the other facing
signs. Edge 01 then requires one shape inequality and two more
depth comparisons from the six possible pairs. -/
theorem Chamber29Remaining.saturationRayPoint_of_edge01 (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (hl : 0 ≤ fourth0143LowerSlope N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h234 : N.DG4 < -N.b2)
    (hdepth : let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
      let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/
        (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
      let z := saturationRayDepth N e (-d+fourth0143UpperSlope N*e) C (scaledEdge N 0 1)
      SaturationLower46Orders (fun i j => z i < z j)) : ChamberSaturationRayPoint N := by
  have hface : N.f234.f (x 0)-N.f234.f (x 1) = -(N.DG4+N.b2)*N.D^2 := by
    dsimp only [NF29.f234,Face16.ofPoly,NF29.DG4,NF29.D02,NF29.dG4]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  have hfacepos : 0 < N.f234.f (x 0)-N.f234.f (x 1) := by
    rw [hface]
    exact mul_pos (by linarith only [h234]) (sq_pos_of_ne_zero N.hD)
  obtain ⟨h46,_,hD⟩ :=
    saturationEdge01_order_of_metric N (h.saturationCovector_metric_domain N hc hs hp hf he) hl hp
  exact Or.inr (saturationRayBand_lower_of_edge01 N _ _ _
    (saturationEdge01_facings N hp hD hfacepos) h46 hdepth)

/-- At edge 01, vertex 5 is at least as deep as 6. In the strict
case a single additional comparison suffices. On their tie
the exact condition requires 0<5 and one of the two comparisons of 2. -/
theorem saturationLower46Orders_iff_65_split (z : Fin 7 → ℝ)
    (h46 : z 4 < z 6) (h65 : z 6 ≤ z 5) :
    SaturationLower46Orders (fun i j => z i < z j) ↔
      (z 6 < z 5 ∧ (z 2 < z 0 ∨ z 2 < z 4 ∨ z 5 < z 0)) ∨
      (z 6 = z 5 ∧ z 0 < z 5 ∧ (z 2 < z 0 ∨ z 2 < z 4)) := by
  unfold SaturationLower46Orders
  grind

open Chamber234Cert in
/-- Equivalent depth test for the 01-edge cover, split at the
upper length cap. The metric and shape hypotheses are the same
as in the ordinary saturation dispatcher. -/
theorem Chamber29Remaining.saturationRayPoint_of_edge01_split (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (hl : 0 ≤ fourth0143LowerSlope N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h234 : N.DG4 < -N.b2)
    (hdepth : let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
      let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/
        (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
      let z := saturationRayDepth N e (-d+fourth0143UpperSlope N*e) C (scaledEdge N 0 1)
      (z 6 < z 5 ∧ (z 2 < z 0 ∨ z 2 < z 4 ∨ z 5 < z 0)) ∨
        (z 6 = z 5 ∧ z 0 < z 5 ∧ (z 2 < z 0 ∨ z 2 < z 4))) : ChamberSaturationRayPoint N := by
  obtain ⟨h46,h65,_⟩ :=
    saturationEdge01_order_of_metric N (h.saturationCovector_metric_domain N hc hs hp hf he) hl hp
  exact h.saturationRayPoint_of_edge01 N hc hs hp hf hl he h234
    ((saturationLower46Orders_iff_65_split _ h46 h65).2 hdepth)

/-- The part of the edge-01 depth gap 20 supplied by the first
two metric coordinates. The third contribution is nonnegative
when P0 is at least D234. -/
noncomputable def saturationEdge01Gap20Floor (N : NF29 x) (e : ℝ) : ℝ :=
  let S := N.s+N.t-1
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let P := NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let W := -d+fourth0143UpperSlope N*e
  S*(N.h0-N.h2)*(S*N.h0/fourth0143LowerSlope N-e*(p-N.t))+
    (D-P)*(D-N.s+W*(p-N.t))

/-- The weighted sum of the edge-01 depth gaps 20 and 24
cancels the fifth-diagonal entry. -/
noncomputable def saturationEdge01JointGap (N : NF29 x) (e : ℝ) : ℝ :=
  let S := N.s+N.t-1
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let P := NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let W := -d+fourth0143UpperSlope N*e
  S*(N.D234*N.h0-p*N.h2)*(S*N.h0/fourth0143LowerSlope N-e*(p-N.t))+
    (N.D234*(D-S)+p*(S-P))*(D-N.s+W*(p-N.t))

/-- The 05 gap at the upper length cap, where vertex 5 ties 6. -/
noncomputable def saturationEdge01Gap05OnCap (N : NF29 x) (e : ℝ) : ℝ :=
  let S := N.s+N.t-1
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let W := -d+fourth0143UpperSlope N*e
  (-S*N.h0)*(S*N.h0/fourth0143LowerSlope N-e*(p-N.t))-D*(D-N.s+W*(p-N.t))

/-- Shape-only tests for the joint 20/24 comparison throughout
the metric region and the 05 comparison on the upper length cap. -/
def SaturationEdge01Shape (N : NF29 x) : Prop :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let F := N.s*N.b0-N.t*N.a0
  let E := F*d/(K+fourth0143UpperSlope N*F)
  N.D234 ≤ p ∧
    ((0 < saturationEdge01Gap20Floor N 0 ∧ 0 < saturationEdge01Gap20Floor N E) ∨
      (0 < saturationEdge01JointGap N 0 ∧ 0 < saturationEdge01JointGap N E)) ∧
    0 < saturationEdge01Gap05OnCap N 0 ∧ 0 < saturationEdge01Gap05OnCap N E

open Chamber234Cert in
/-- These endpoint tests cover the whole saturated metric
region, including the upper length cap. -/
theorem Chamber29Remaining.saturationRayPoint_of_edge01Shape (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (hf : Fourth0143LowerFacings N)
    (hl : 0 ≤ fourth0143LowerSlope N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h234 : N.DG4 < -N.b2) (hshape : SaturationEdge01Shape N) : ChamberSaturationRayPoint N := by
  let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/
    (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
  let z := saturationRayDepth N e (-d+fourth0143UpperSlope N*e) C (scaledEdge N 0 1)
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let r := fourth0143UpperSlope N
  let F := N.s*N.b0-N.t*N.a0
  let E := F*d/(K+r*F)
  let W := -d+r*e
  let S := N.s+N.t-1
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let J := -e*(S*N.h0)+W*(D-N.s)+C*(p-N.t)
  obtain ⟨hp2,hends,h05₀,h05E⟩ := hshape
  change (0 < saturationEdge01Gap20Floor N 0 ∧ 0 < saturationEdge01Gap20Floor N E) ∨
    (0 < saturationEdge01JointGap N 0 ∧ 0 < saturationEdge01JointGap N E) at hends
  have hm := h.saturationCovector_metric_domain N hc hs hp hf he
  have he0 : 0 ≤ e := hm.1
  have hcap := hm.2.2.2.2.1
  change K*e < F*(-W) at hcap
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hK : 0 < K := add_pos (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20)))
    (fourth0143_P0_pos N h.1.2.1)
  have hF : 0 < F := sub_pos.mpr
    ((mul_neg_of_pos_of_neg N.ht N.ha0).trans (mul_pos N.hs h.1.2.1))
  have hr := hl.trans_lt (fourth0143_lowerSlope_lt_upperSlope N hf)
  have heE : e < E := by
    apply (lt_div_iff₀ (add_pos hK (mul_pos hr hF))).2
    dsimp only [W] at hcap
    nlinarith only [hcap]
  have interpolate {f : ℝ → ℝ} (h0 : 0 < f 0) (hE : 0 < f E)
      (haff : E*f e = (E-e)*f 0+e*f E) : 0 < f e := by
    apply pos_of_mul_pos_right _ (he0.trans heE.le)
    rw [haff]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr heE) h0) (mul_nonneg he0 hE.le)
  have h5 : z 5-z 6 = S*J := by
    norm_num [z,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,NF29.S_sp,S,D,p,J,W,r]
  have hsplit : z 2 < z 0 ∨ z 2 < z 4 := by
    rcases hends with ⟨h0,hE⟩ | ⟨h0,hE⟩
    · have hfloor := interpolate h0 hE (by dsimp only [saturationEdge01Gap20Floor]; ring)
      have hJ : 0 ≤ J := by
        apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr N.hst)
        rw [← h5]
        exact sub_nonneg.mpr (saturationEdge01_order_of_metric N hm hl hp).2.1
      have heq : z 0-z 2 = saturationEdge01Gap20Floor N e+(p-N.D234)*J := by
        norm_num [z,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,
          NF29.S_sp,S,D,p,J,W,r,saturationEdge01Gap20Floor]
        ring
      exact Or.inl (sub_pos.mp (heq.symm ▸ add_pos_of_pos_of_nonneg hfloor
        (mul_nonneg (sub_nonneg.mpr hp2) hJ)))
    · have hfloor := interpolate h0 hE (by dsimp only [saturationEdge01JointGap]; ring)
      have heq : N.D234*(z 0-z 2)+(p-N.D234)*(z 4-z 2) =
          saturationEdge01JointGap N e := by
        norm_num [z,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,
          NF29.S_sp,S,D,p,W,r,saturationEdge01JointGap]
        ring
      by_contra! hh
      have hnon := add_nonpos (mul_nonpos_of_nonneg_of_nonpos N.d234.le (sub_nonpos.mpr hh.1))
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp2) (sub_nonpos.mpr hh.2))
      exact (not_lt_of_ge (heq ▸ hnon)) hfloor
  apply h.saturationRayPoint_of_edge01_split N hc hs hp hf hl he h234
  rcases lt_or_eq_of_le (saturationEdge01_order_of_metric N hm hl hp).2.1 with h65 | h65
  · exact Or.inl ⟨h65,hsplit.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
  · refine Or.inr ⟨h65,?_,hsplit⟩
    have hJ0 : J = 0 := by
      have hSJ : S*J = 0 := h5.symm.trans (sub_eq_zero.mpr h65.symm)
      exact (mul_eq_zero.mp hSJ).resolve_left (sub_pos.mpr N.hst).ne'
    have hgap05 := interpolate h05₀ h05E (by dsimp only [saturationEdge01Gap05OnCap]; ring)
    have heq05 : z 5-z 0 = saturationEdge01Gap05OnCap N e+(S-p)*J := by
      norm_num [z,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,
        NF29.S_sp,S,D,p,J,W,r,saturationEdge01Gap05OnCap]
      ring
    rw [hJ0,mul_zero,add_zero] at heq05
    exact sub_pos.mp (heq05.symm ▸ hgap05)

open Chamber234Cert in
/-- On the double facing wall the 05 depth comparison of every
fixed view depends only on its shape coefficients. -/
theorem saturationRayDepth_05_on_tie (N : NF29 x) (e C : ℝ) (q : Fin 3 → ℝ)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1) :
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/
      (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    let r := fourth0143UpperSlope N
    let l := fourth0143LowerSlope N
    let z := saturationRayDepth N e (-d+r*e) C q
    z 5-z 0 = -NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t*(r/l*q 0+q 1-d*q 2) := by
  intro d r l z
  let S := N.s+N.t-1
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  have hA : r*D = S*N.h0 := by
    change r*D = _ at h035
    dsimp only [NF29.P0_sp] at htie
    dsimp only [S]
    linear_combination h035+htie
  norm_num [z,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,NF29.S_sp]
  rw [htie]
  dsimp only [S,l,r,D] at hA ⊢
  linear_combination (q 0/fourth0143LowerSlope N-e*q 2)*hA

open Chamber234Cert in
/-- On the simultaneous 015/035 wall the 01 ray ties 0 and 5
at every metric. The tilt toward 6 from 1 opens that depth
comparison together with the two incident facings. -/
theorem saturationEdge01_tie05 (N : NF29 x) (e C : ℝ)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (hl : 0 < fourth0143LowerSlope N) (hb : 0 < N.b0) (hh : 1 < N.h0)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0) :
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/
      (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    let W := -d+fourth0143UpperSlope N*e
    let z := saturationRayDepth N e W C (scaledEdge N 0 1)
    let y := saturationRayDepth N e W C (scaledEdge N 6 1)
    z 0 = z 5 ∧ y 0 < y 5 := by
  intro d W z y
  let S := N.s+N.t-1
  let v := 1-N.s
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let X := (1-N.t)*(-N.a0)-N.s*N.b0
  let r := fourth0143UpperSlope N
  let l := fourth0143LowerSlope N
  change p = S at htie
  have hS : 0 < S := sub_pos.mpr N.hst
  have hK : 0 < K := by
    dsimp only [K]
    rw [htie]
    exact add_pos (mul_pos N.ht (sub_pos.mpr hh)) hS
  have hd : d*K = X := div_mul_cancel₀ _ hK.ne'
  have hA : r*D = S*N.h0 := by
    change r*D = _ at h035
    dsimp only [p,S,NF29.P0_sp] at htie ⊢
    linear_combination h035+htie
  have ha : N.a0 = -N.h0+v*(1-N.b0)/N.t := by
    apply (mul_right_cancel₀ N.ht.ne')
    dsimp only [p,S,v,NF29.P0_sp] at htie ⊢
    rw [add_mul,div_mul_cancel₀ _ N.ht.ne']
    linarith only [htie]
  have hb0 : K*(S*N.h0+D-N.s)+S*N.h0*N.b0+v*X = 0 := by
    dsimp only [K,X,D,S,v,NF29.D035_sp]
    rw [htie,ha]
    dsimp only [S,v]
    field_simp [N.ht.ne'] <;> ring
  have htilt : N.s*K-N.t*X = S*(K+N.b0) := by
    dsimp only [K,X,S]
    rw [htie,ha]
    dsimp only [S,v]
    field_simp [N.ht.ne'] <;> ring
  have hb' : S*N.h0*(S*N.h0/l)+D*(D-N.s+d*v)=0 := by
    let U := S*N.h0/l
    have herr : K*(r-l) = l*N.b0 := he
    have hu : U*l = S*N.h0 := div_mul_cancel₀ _ hl.ne'
    have hzK : K*(r*U+D-N.s+d*v) = 0 := by
      linear_combination hb0+v*hd+U*herr+(K+N.b0)*hu
    have hz0 := (mul_eq_zero.mp hzK).resolve_left hK.ne'
    change S*N.h0*U+D*(D-N.s+d*v)=0
    linear_combination D*hz0-U*hA
  have htpos : 0 < N.s-N.t*d := by
    apply pos_of_mul_pos_right _ hK.le
    have hh : (N.s-N.t*d)*K = S*(K+N.b0) := by
      linear_combination htilt-N.t*hd
    rw [mul_comm K,hh]
    exact mul_pos hS (add_pos hK hb)
  have hz : z 5-z 0 = -(S*N.h0*(S*N.h0/l)+D*(D-N.s+d*v))+
      e*v*(r*D-S*N.h0) := by
    norm_num [z,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,
      NF29.S_sp]
    change _ = _
    dsimp only [W,r,D,v,S,l]
    dsimp only [p,S] at htie
    rw [htie]
    ring
  have hy : y 5-y 0 = D*(N.s-N.t*d)+e*N.t*(r*D-S*N.h0) := by
    norm_num [y,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,
      NF29.S_sp]
    dsimp only [W,r,D,S,l]
    dsimp only [p,S] at htie
    rw [htie]
    ring
  rw [hA,sub_self,mul_zero,add_zero,hb',neg_zero] at hz
  rw [hA,sub_self,mul_zero,add_zero] at hy
  exact ⟨(sub_eq_zero.mp hz).symm,sub_pos.mp (hy.symm ▸ mul_pos N.d035 htpos)⟩

open Chamber234Cert in
/-- On the 015/035 tie the incident-facet tilt of edge 01
only needs the pointwise 20 depth comparison. -/
theorem Chamber29Remaining.saturationRayPoint_of_edge01_tie_point (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (h234 : N.DG4 < -N.b2)
    (h20 : let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
      let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/
        (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
      let z := saturationRayDepth N e (-d+fourth0143UpperSlope N*e) C (scaledEdge N 0 1)
      z 2 < z 0) :
    ChamberSaturationRayPoint N := by
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let S := N.s+N.t-1
  let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let l := fourth0143LowerSlope N
  let W := -d+fourth0143UpperSlope N*e
  have hp : p < N.t := by
    change p = S at htie
    linarith only [htie,hs]
  have hl : 0 < l := (h.lowP0_lowerSlope_view N hc hs hp hf).1
  have hh := h.double_negative_unit_height_cut N hc hs
  have hm := h.saturationCovector_metric_domain N hc hs hp hf he
  obtain ⟨h46,_,hD⟩ := saturationEdge01_order_of_metric N hm hl.le hp
  obtain ⟨h05,ht05⟩ := saturationEdge01_tie05 N e C h035 htie hl h.1.2.1 (hh.1.trans hh.2) he
  have hface : N.f234.f (x 0)-N.f234.f (x 1) = -(N.DG4+N.b2)*N.D^2 := by
    dsimp only [NF29.f234,Face16.ofPoly,NF29.DG4,NF29.D02,NF29.dG4]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  have hfacepos : 0 < N.f234.f (x 0)-N.f234.f (x 1) := by
    rw [hface]
    exact mul_pos (by linarith only [h234]) (sq_pos_of_ne_zero N.hD)
  exact Or.inr (saturationRayBand_lower_of_edge01_aux N e W C
    (saturationEdge01_facings N hp hD hfacepos) h46 (Or.inr
      ⟨h05,ht05,Or.inl h20⟩))

open Chamber234Cert in
/-- On the 015/035 tie, the 01 edge and its incident-facet tilt
give a uniform 02465 cover under two shape comparisons. -/
theorem Chamber29Remaining.saturationRayPoint_of_edge01_tie (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (h234 : N.DG4 < -N.b2)
    (h20 : N.h2*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t <
      N.h0*NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t) :
    ChamberSaturationRayPoint N := by
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let P := NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t
  let S := N.s+N.t-1
  let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let l := fourth0143LowerSlope N
  let W := -d+fourth0143UpperSlope N*e
  let z := saturationRayDepth N e W C (scaledEdge N 0 1)
  let A := S*N.h0/l-e*(p-N.t)
  let B := D-N.s+W*(p-N.t)
  let J := -e*(S*N.h0)+W*(D-N.s)+C*(p-N.t)
  have hp : p < N.t := by
    change p = S at htie
    linarith only [htie,hs]
  have hl : 0 < l := (h.lowP0_lowerSlope_view N hc hs hp hf).1
  have hh := h.double_negative_unit_height_cut N hc hs
  have hm := h.saturationCovector_metric_domain N hc hs hp hf he
  have h65 := (saturationEdge01_order_of_metric N hm hl.le hp).2.1
  have h05 := (saturationEdge01_tie05 N e C h035 htie hl h.1.2.1 (hh.1.trans hh.2) he).1
  have hS : 0 < S := sub_pos.mpr N.hst
  have hA : 0 < A := sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hm.1
    (sub_nonpos.mpr hp.le)).trans_lt (div_pos (mul_pos hS N.hh0) hl))
  have hz5 : z 5-z 6 = S*J := by
    norm_num [z,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,
      NF29.S_sp,S,D,p,J,W]
  have hJ : 0 ≤ J := by
    apply nonneg_of_mul_nonneg_right _ hS
    rw [← hz5]
    exact sub_nonneg.mpr h65
  have hB : S*N.h0*A+D*B = 0 := by
    have heq : z 0-z 5 = S*N.h0*A+D*B+(p-S)*J := by
      norm_num [z,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,
        NF29.S_sp,S,D,p,J,W,A,B]
      ring
    change z 0 = z 5 at h05
    change p = S at htie
    rw [h05,sub_self,htie,sub_self,zero_mul,add_zero] at heq
    exact heq.symm
  have hx2 : z 5-z 2 = -S*N.h2*A-P*B+(S-N.D234)*J := by
    norm_num [z,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,
      NF29.S_sp,S,D,p,J,W,A,B,P]
    ring
  have hN : 0 ≤ S-N.D234 := by
    change p = S at htie
    rw [← htie]
    exact sub_nonneg.mpr (h.double_negative_shape_bounds N hc).2.2.2.2.1.le
  have hg : 0 < z 5-z 2 := by
    have hDpos : 0 < D := N.d035
    apply pos_of_mul_pos_left _ hDpos.le
    have hi : (z 5-z 2)*D = S*A*(N.h0*P-N.h2*D)+(S-N.D234)*J*D := by
      linear_combination D*hx2-P*hB
    rw [hi]
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hS hA) (sub_pos.mpr h20))
      (mul_nonneg (mul_nonneg hN hJ) N.d035.le)
  change z 0 = z 5 at h05
  have h20' : z 2 < z 0 := by
    rw [h05]
    exact sub_pos.mp hg
  exact h.saturationRayPoint_of_edge01_tie_point N hc hs hf he h035 htie h234 h20'


/-- Strict comparison pairs on 02465 when vertex 5 precedes 0. -/
def SaturationLower50Orders (R : Fin 7 → Fin 7 → Prop) : Prop :=
  (R 4 6 ∧ R 6 5) ∨ (R 4 2 ∧ R 6 4) ∨ (R 4 2 ∧ R 6 5) ∨
  (R 6 4 ∧ R 0 2) ∨ (R 6 5 ∧ R 0 2) ∨ (R 0 2 ∧ R 2 4)

private theorem SaturationLower50Orders.blocks (R : Fin 7 → Fin 7 → Prop)
    (trans : ∀ {i j k}, R i j → R j k → R i k)
    (h50 : R 5 0) (h : SaturationLower50Orders R) (i : Fin 5) (flip : Bool) :
    let a := fun j => saturationCovector02465Cycle
      (fifthPentagonQuartet i (if flip then (![1,0,3,2] : Fin 4 → Fin 4) j else j))
    ∃ front back : Fin 2, R (a (if front = 0 then 0 else 2))
      (a (if back = 0 then 1 else 3)) := by
  rcases h with ⟨h46,h65⟩ | ⟨h42,h64⟩ | ⟨h42,h65⟩ | ⟨h64,h02⟩ | ⟨h65,h02⟩ | ⟨h02,h24⟩
  · fin_cases i <;> cases flip
    · exact ⟨1,1,h46⟩
    · exact ⟨1,0,(trans h65 h50)⟩
    · exact ⟨1,1,(trans h46 h65)⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,0,(trans (trans h46 h65) h50)⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,1,h46⟩
  · fin_cases i <;> cases flip
    · exact ⟨1,0,h42⟩
    · exact ⟨1,1,h64⟩
    · exact ⟨1,0,h42⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,0,(trans h64 h42)⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,0,h64⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,0,h64⟩
    · exact ⟨0,0,h42⟩
  · fin_cases i <;> cases flip
    · exact ⟨1,0,h42⟩
    · exact ⟨1,0,(trans h65 h50)⟩
    · exact ⟨1,0,h42⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,0,h42⟩
  · fin_cases i <;> cases flip
    · exact ⟨0,0,h02⟩
    · exact ⟨1,1,h64⟩
    · exact ⟨0,0,h02⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨0,0,h02⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,0,h64⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,0,h64⟩
    · exact ⟨1,0,(trans h50 h02)⟩
  · fin_cases i <;> cases flip
    · exact ⟨0,0,h02⟩
    · exact ⟨1,0,(trans h65 h50)⟩
    · exact ⟨0,0,h02⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨0,0,h02⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨1,0,(trans h50 h02)⟩
  · fin_cases i <;> cases flip
    · exact ⟨0,0,h02⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨0,0,h02⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨0,0,h02⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨0,0,(trans h02 h24)⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨0,0,h24⟩
    · exact ⟨1,0,(trans h50 h02)⟩

/-- The six alternatives exhaust the strict quartet blockers on
02465 when 5 precedes 0, including ties among other depths. -/
theorem saturationLower50Orders_iff (z : Fin 7 → ℝ) (h50 : z 5 < z 0) :
    SaturationLower50Orders (fun i j => z i < z j) ↔
      ∀ (i : Fin 5) (flip : Bool),
        let a := fun j => saturationCovector02465Cycle
          (fifthPentagonQuartet i (if flip then (![1,0,3,2] : Fin 4 → Fin 4) j else j))
        ∃ front back : Fin 2, z (a (if front = 0 then 0 else 2)) <
          z (a (if back = 0 then 1 else 3)) := by
  refine ⟨fun h => SaturationLower50Orders.blocks (fun i j => z i < z j)
    (fun a b => lt_trans a b) h50 h,?_⟩
  intro h
  have hrow (a b c d : Fin 7)
      (hr : ∃ u v : Fin 2, z (if u = 0 then a else c) < z (if v = 0 then b else d)) :
      z a < z b ∨ z a < z d ∨ z c < z b ∨ z c < z d := by
    obtain ⟨u,v,huv⟩ := hr
    fin_cases u <;> fin_cases v
    · exact Or.inl huv
    · exact Or.inr (Or.inl huv)
    · exact Or.inr (Or.inr (Or.inl huv))
    · exact Or.inr (Or.inr (Or.inr huv))
  have h₂ := hrow 0 2 6 5 (by
    obtain ⟨a,b,h⟩ := h 2 false
    exact ⟨a,b,by fin_cases a <;> fin_cases b <;> exact h⟩)
  have h₀ := hrow 0 2 4 6 (by
    obtain ⟨a,b,h⟩ := h 0 false
    exact ⟨a,b,by fin_cases a <;> fin_cases b <;> exact h⟩)
  have h₄ := hrow 2 4 6 5 (by
    obtain ⟨a,b,h⟩ := h 4 false
    exact ⟨a,b,by fin_cases a <;> fin_cases b <;> exact h⟩)
  unfold SaturationLower50Orders
  grind

private theorem saturationCellAt_eventually_of_lex (N : NF29 x)
    (up down : Finset (Fin 9)) (q tilt : Fin 3 → ℝ)
    (hup : ∀ i ∈ up, h21b_LP ⟪(s0x_fac29 N.facets).N i,chamberCornerVector x q⟫
      ⟪(s0x_fac29 N.facets).N i,chamberCornerVector x tilt⟫)
    (hdown : ∀ i ∈ down, h21b_LP (-⟪(s0x_fac29 N.facets).N i,chamberCornerVector x q⟫)
      (-⟪(s0x_fac29 N.facets).N i,chamberCornerVector x tilt⟫)) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), CellAt (s0x_fac29 N.facets) up down
      (chamberCornerVector x (fun k => q k+u*tilt k)) := by
  let F := s0x_fac29 N.facets
  let ray (u : ℝ) : Fin 3 → ℝ := fun k => q k+u*tilt k
  have hv (u : ℝ) : chamberCornerVector x (ray u) =
      chamberCornerVector x q+u • chamberCornerVector x tilt := by
    simp only [chamberCornerVector,ray]
    module
  change ∀ᶠ u in 𝓝[>] (0 : ℝ), CellAt F up down (chamberCornerVector x (ray u))
  have hcell : ∀ᶠ u in 𝓝[>] (0 : ℝ), CellAt F up down (chamberCornerVector x (ray u)) := by
    refine (Filter.eventually_all_finset _ |>.2 fun i hi => ?_).and
      (Filter.eventually_all_finset _ |>.2 fun i hi => ?_)
    · exact (eventually_pos_affine (hup i hi)).mono fun u hu => by
        rwa [hv,inner_add_right,real_inner_smul_right]
    · exact (eventually_pos_affine (hdown i hi)).mono fun u hu => by
        rw [hv,inner_add_right,real_inner_smul_right]
        linarith only [hu]
  exact hcell

open Chamber234Cert in
/-- A small tilt opens the edge-on facets while preserving strict
quartet blockers at the closed view. -/
private theorem saturationRayBand_of_weak_view (N : NF29 x) (cycle : ZMod 5 → Fin 7)
    (up down : Finset (Fin 9)) (e W C : ℝ) (q tilt : Fin 3 → ℝ)
    (hup : ∀ i ∈ up, h21b_LP ⟪(s0x_fac29 N.facets).N i,chamberCornerVector x q⟫
      ⟪(s0x_fac29 N.facets).N i,chamberCornerVector x tilt⟫)
    (hdown : ∀ i ∈ down, h21b_LP (-⟪(s0x_fac29 N.facets).N i,chamberCornerVector x q⟫)
      (-⟪(s0x_fac29 N.facets).N i,chamberCornerVector x tilt⟫))
    (hdepth : ∀ (i : Fin 5) (flip : Bool),
      let a := fun j => cycle
        (fifthPentagonQuartet i (if flip then (![1,0,3,2] : Fin 4 → Fin 4) j else j))
      ∃ front back : Fin 2,
        saturationRayDepth N e W C q (a (if front = 0 then 0 else 2)) <
          saturationRayDepth N e W C q (a (if back = 0 then 1 else 3))) :
    SaturationRayBand N cycle up down e W C C := by
  let ray (u : ℝ) : Fin 3 → ℝ := fun k => q k+u*tilt k
  have hcell := saturationCellAt_eventually_of_lex N up down q tilt hup hdown
  choose front back hcomp using hdepth
  have hpreserve (i j : Fin 7)
      (hd : saturationRayDepth N e W C q i < saturationRayDepth N e W C q j) :
      ∀ᶠ u in 𝓝[>] (0 : ℝ),
        saturationRayDepth N e W C (ray u) i < saturationRayDepth N e W C (ray u) j := by
    let gap (y : Fin 3 → ℝ) := saturationRayDepth N e W C y j-saturationRayDepth N e W C y i
    have he (u : ℝ) : gap (ray u) = gap q+u*gap tilt := by
      simp only [gap,ray,saturationRayDepth]
      ring
    exact (eventually_pos_affine (B := gap tilt) (Or.inl (sub_pos.mpr hd))).mono fun u hu => by
      apply sub_pos.mp
      change 0 < gap (ray u)
      rwa [he]
  have hall : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ (i : Fin 5) (flip : Bool),
      let a := fun j => cycle
        (fifthPentagonQuartet i (if flip then (![1,0,3,2] : Fin 4 → Fin 4) j else j))
      saturationRayDepth N e W C (ray u) (a (if front i flip = 0 then 0 else 2)) <
        saturationRayDepth N e W C (ray u) (a (if back i flip = 0 then 1 else 3)) := by
    exact Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun flip =>
      hpreserve _ _ (hcomp i flip)
  obtain ⟨u,hu,hz⟩ := (hcell.and hall).exists
  refine ⟨ray u,hu,fun i flip => ⟨front i flip,back i flip,fun y hy => ?_⟩⟩
  have : y = C := by simpa using hy
  subst y
  exact hz i flip

open Chamber234Cert in
private theorem Chamber29Remaining.saturationEdge12_lower_lex (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) :
    let F := s0x_fac29 N.facets
    let q := chamberCornerVector x (scaledEdge N 2 1)
    let tilt := chamberCornerVector x (scaledEdge N 6 1)
    (∀ i ∈ ({2,3,6,7,8} : Finset (Fin 9)), h21b_LP ⟪F.N i,q⟫ ⟪F.N i,tilt⟫) ∧
    ∀ i ∈ ({0,1,4,5} : Finset (Fin 9)), h21b_LP (-⟪F.N i,q⟫) (-⟪F.N i,tilt⟫) := by
  let F := s0x_fac29 N.facets
  let S := NF29.S_sp N.s N.t
  have hS : 0 < S := sub_pos.mpr N.hst
  obtain ⟨hu,hd,hflat⟩ := h.saturation_edge12_facings N hc hs hp
  constructor
  · intro i hi
    rw [scaledEdge_vec,real_inner_smul_right]
    exact Or.inl (mul_pos hS (hu i hi))
  · intro i hi
    change h21b_LP (-⟪F.N i,chamberCornerVector x (scaledEdge N 2 1)⟫)
      (-⟪F.N i,chamberCornerVector x (scaledEdge N 6 1)⟫)
    rw [scaledEdge_vec,scaledEdge_vec,real_inner_smul_right,real_inner_smul_right]
    by_cases hz : i ∈ ({0,4} : Finset (Fin 9))
    · have hneg : ⟪F.N i,x 6-x 1⟫ < 0 := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · rw [← F.hN 0,F.zero 0 1 (by decide),sub_zero]
          exact F.neg 0 6 (by decide)
        · rw [← F.hN 4,F.zero 4 1 (by decide),sub_zero]
          exact F.neg 4 6 (by decide)
      exact Or.inr ⟨by rw [hflat i hz,mul_zero,neg_zero],
        neg_pos.mpr (mul_neg_of_pos_of_neg hS hneg)⟩
    · have hi' : i ∈ ({1,5} : Finset (Fin 9)) := by
        fin_cases i <;> simp_all
      exact Or.inl (neg_pos.mpr (mul_neg_of_pos_of_neg hS (hd i hi')))

open Chamber234Cert in
/-- The same edge that supports 01465 can open the opposite two
facings toward 02465. The depth blockers are retained. -/
theorem Chamber29Remaining.saturationRayBand_lower_of_edge12 (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (e W C : ℝ)
    (h50 : saturationRayDepth N e W C (scaledEdge N 2 1) 5 <
      saturationRayDepth N e W C (scaledEdge N 2 1) 0)
    (hdepth : SaturationLower50Orders (fun i j => saturationRayDepth N e W C (scaledEdge N 2 1) i <
      saturationRayDepth N e W C (scaledEdge N 2 1) j)) :
    SaturationRayBand N saturationCovector02465Cycle {2,3,6,7,8} {0,1,4,5} e W C C := by
  obtain ⟨hu,hd⟩ := h.saturationEdge12_lower_lex N hc hs hp
  exact saturationRayBand_of_weak_view N _ _ _ e W C _ _ hu hd
    ((saturationLower50Orders_iff _ h50).1 hdepth)


open Chamber234Cert in
/-- The exact tie fixes the sign of the 50 depth comparison
on edge 12 by one scalar expression in the shape. -/
theorem Chamber29Remaining.saturationRayPoint_of_edge12_50_tie (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (h50 : let q := scaledEdge N 2 1
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/
        (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
      0 < fourth0143UpperSlope N/fourth0143LowerSlope N*q 0+q 1-d*q 2)
    (hdepth : let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
      let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/
        (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
      let z := saturationRayDepth N e (-d+fourth0143UpperSlope N*e) C (scaledEdge N 2 1)
      SaturationLower50Orders (fun i j => z i < z j)) : ChamberSaturationRayPoint N := by
  have hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t := by linarith only [htie,hs]
  refine Or.inr (h.saturationRayBand_lower_of_edge12 N hc hs hp _ _ _ ?_ hdepth)
  apply sub_neg.mp
  rw [saturationRayDepth_05_on_tie N _ _ _ h035 htie]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos N.d035) h50

open Chamber234Cert in
/-- A limiting 02465 ray can use weak facings, including q₀=0.
The open cell supplied by edge 12 gives a common inward tilt. -/
theorem Chamber29Remaining.saturationRayBand_lower_of_closed_ray (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (e W C : ℝ)
    (q : Fin 3 → ℝ)
    (hfac : CellLe (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5} (chamberCornerVector x q))
    (hdepth : ∀ (i : Fin 5) (flip : Bool),
      let a := fun j => saturationCovector02465Cycle
        (fifthPentagonQuartet i (if flip then (![1,0,3,2] : Fin 4 → Fin 4) j else j))
      ∃ front back : Fin 2,
        saturationRayDepth N e W C q (a (if front = 0 then 0 else 2)) <
          saturationRayDepth N e W C q (a (if back = 0 then 1 else 3))) :
    SaturationRayBand N saturationCovector02465Cycle {2,3,6,7,8} {0,1,4,5} e W C C := by
  obtain ⟨hu,hd⟩ := h.saturationEdge12_lower_lex N hc hs hp
  obtain ⟨u,ha⟩ := (saturationCellAt_eventually_of_lex N _ _ _ _ hu hd).exists
  let a : Fin 3 → ℝ := fun k => scaledEdge N 2 1 k+u*scaledEdge N 6 1 k
  change CellAt (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5} (chamberCornerVector x a) at ha
  apply saturationRayBand_of_weak_view N _ _ _ e W C q a _ _ hdepth
  · intro i hi
    rcases lt_or_eq_of_le (hfac.1 i hi) with hh | hh
    · exact Or.inl hh
    · exact Or.inr ⟨hh.symm,ha.1 i hi⟩
  · intro i hi
    rcases lt_or_eq_of_le (hfac.2 i hi) with hh | hh
    · exact Or.inl (neg_pos.mpr hh)
    · exact Or.inr ⟨by rw [hh,neg_zero],neg_pos.mpr (ha.2 i hi)⟩

/-- The limiting 02465 views reduce to an interval between the
015 and 124 facings, cut only by the 234 facing. -/
theorem Chamber29Remaining.saturationLowerLimit_facings (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1) (v : ℝ)
    (hlo : 1-N.s ≤ N.s*v) (hhi : (1-N.t)*v ≤ N.t)
    (h234 : N.D234 ≤ ((1-N.t)*(1-N.a2-N.h2)-N.s*N.b2)*v) :
    CellLe (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5}
      (chamberCornerVector x ![0,-1,-v]) := by
  let q : Fin 3 → ℝ := ![0,-1,-v]
  let f := fun i => saturationRayLinearValue N false q (.inl i)
  have hv : 0 < v := pos_of_mul_pos_right ((sub_pos.mpr hs).trans_le hlo) N.hs.le
  obtain ⟨hG,hG4,_⟩ := h.double_negative_both_below N hc hs
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  obtain ⟨h0,h2⟩ := saturation_lower_012_023_facings_closed N v hlo hhi hG hG4.le
  have h3 := saturation_lower_035_facing N v hc.1 h.1.2.1 (hh2.trans hh20) hhi
  obtain ⟨h1,h4,h6⟩ := saturation_lower_threshold_values N v
  dsimp only at h1 h4 h6
  obtain ⟨h7,h8,h5,_⟩ := saturation_lower_edge_facings N v hv
  have hD := sq_nonneg N.D
  have h1' : 0 ≤ f 1 := by
    change 0 ≤ saturationRayLinearValue N false ![0,-1,-v] (.inl 1)
    rw [h1]
    exact mul_nonneg (sub_nonneg.mpr hlo) (mul_nonneg N.hh0.le hD)
  have h4' : 0 ≤ f 4 := by
    change 0 ≤ saturationRayLinearValue N false ![0,-1,-v] (.inl 4)
    rw [h4]
    exact mul_nonneg (sub_nonneg.mpr hhi) (mul_nonneg N.hh2.le hD)
  have h6' : 0 ≤ f 6 := by
    change 0 ≤ saturationRayLinearValue N false ![0,-1,-v] (.inl 6)
    rw [h6]
    exact mul_nonneg (sub_nonneg.mpr h234) hD
  constructor
  · intro i hi
    have hi' : i ∈ saturationRayUp false := hi
    have heq : f i = ⟪(s0x_fac29 N.facets).N i,chamberCornerVector x q⟫ := by
      simp [f,saturationRayLinearValue,hi']
    change 0 ≤ ⟪(s0x_fac29 N.facets).N i,chamberCornerVector x q⟫
    rw [← heq]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact h2
    · exact h3.le
    · exact h6'
    · exact h7.le
    · exact h8.le
  · intro i hi
    have hi' : i ∉ saturationRayUp false := by fin_cases i <;> simp_all [saturationRayUp]
    have heq : f i = -⟪(s0x_fac29 N.facets).N i,chamberCornerVector x q⟫ := by
      simp [f,saturationRayLinearValue,hi']
    apply nonpos_of_neg_nonneg
    change 0 ≤ -⟪(s0x_fac29 N.facets).N i,chamberCornerVector x q⟫
    rw [← heq]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1'
    · exact h4'
    · exact (h5 v).ge

/-- The 124-end limiting ray has weak 02465 facings throughout
the branch. Its 234 margin is strictly positive. -/
theorem Chamber29Remaining.saturationLowerLimit_124_facings (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1) :
    CellLe (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5}
      (chamberCornerVector x ![0,-1,-(N.t/(1-N.t))]) := by
  have ht := sub_pos.mpr hc.1
  let v := N.t/(1-N.t)
  have hv : v*(1-N.t) = N.t := div_mul_cancel₀ _ ht.ne'
  apply h.saturationLowerLimit_facings N hc hs v
  · apply le_of_mul_le_mul_right _ ht
    rw [mul_assoc,hv]
    nlinarith only [N.hst]
  · simpa [mul_comm] using hv.le
  · apply le_of_mul_le_mul_right _ ht
    have hid : ((1-N.t)*(1-N.a2-N.h2)-N.s*N.b2)*N.t-N.D234*(1-N.t) =
        (-N.b2)*(N.s+N.t-1) := by
      dsimp only [NF29.D234]
      ring
    have hh := mul_pos (neg_pos.mpr N.hb2) (sub_pos.mpr N.hst)
    calc
      N.D234*(1-N.t) ≤ ((1-N.t)*(1-N.a2-N.h2)-N.s*N.b2)*N.t := by linarith only [hid,hh]
      _ = _ := by rw [mul_assoc,hv]

/-- The 015-end limiting ray has weak 02465 facings whenever
the second base-plane coordinate sum reaches one. -/
theorem Chamber29Remaining.saturationLowerLimit_015_facings (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (ha : 1 ≤ N.a2+N.h2) :
    CellLe (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5}
      (chamberCornerVector x ![0,-1,-((1-N.s)/N.s)]) := by
  let v := (1-N.s)/N.s
  have hv : v*N.s = 1-N.s := div_mul_cancel₀ _ N.hs.ne'
  apply h.saturationLowerLimit_facings N hc hs v
  · simpa [mul_comm] using hv.ge
  · apply le_of_mul_le_mul_right _ N.hs
    rw [mul_assoc,hv]
    nlinarith only [N.hst]
  · apply le_of_mul_le_mul_right _ N.hs
    have hid : ((1-N.t)*(1-N.a2-N.h2)-N.s*N.b2)*(1-N.s)-N.D234*N.s =
        (N.a2+N.h2-1)*(N.s+N.t-1) := by
      dsimp only [NF29.D234]
      ring
    have hh := mul_nonneg (sub_nonneg.mpr ha) (sub_pos.mpr N.hst).le
    calc
      N.D234*N.s ≤ ((1-N.t)*(1-N.a2-N.h2)-N.s*N.b2)*(1-N.s) := by linarith only [hid,hh]
      _ = _ := by rw [mul_assoc,hv]

/-- The two standard 02465 depth orders also work on a limiting
ray, with its strict depth comparisons preserved by an inward tilt. -/
theorem Chamber29Remaining.saturationRayPoint_of_lowerLimit (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t) (v : ℝ)
    (hfac : CellLe (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5}
      (chamberCornerVector x ![0,-1,-v]))
    (hdepth : let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
      let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/
        (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
      let z := saturationRayDepth N e (-d+fourth0143UpperSlope N*e) C ![0,-1,-v]
      SaturationLowerOrders (fun i j => z i < z j)) : ChamberSaturationRayPoint N := by
  let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/
    (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
  let W := -d+fourth0143UpperSlope N*e
  let z := saturationRayDepth N e W C ![0,-1,-v]
  refine Or.inr (h.saturationRayBand_lower_of_closed_ray N hc hs hp e W C _ hfac ?_)
  exact SaturationLowerOrders.blocks (fun i j => z i < z j) (fun a b => lt_trans a b) hdepth


open Chamber234Cert in
/-- On the double facing tie, the limiting 02465 ray has both
the 05 and 46 comparisons. Either 20 or 24 therefore supplies
the remaining strict comparison. -/
theorem Chamber29Remaining.saturationRayPoint_of_lowerLimit_tieDepth (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (v : ℝ) (hv : 0 ≤ v) (hiv : (1-N.t)*v ≤ N.t)
    (hfac : CellLe (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5}
      (chamberCornerVector x ![0,-1,-v]))
    (hdepth : let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
      let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/
        (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
      let z := saturationRayDepth N e (-d+fourth0143UpperSlope N*e) C ![0,-1,-v]
      z 2 < z 0 ∨ z 2 < z 4) : ChamberSaturationRayPoint N := by
  let S := N.s+N.t-1
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let X := (1-N.t)*(-N.a0)-N.s*N.b0
  let d := X/K
  let r := fourth0143UpperSlope N
  let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let W := -d+r*e
  let z := saturationRayDepth N e W C ![0,-1,-v]
  have hp : p < N.t := by
    dsimp only [p]
    linarith only [htie,hs]
  have hS : 0 < S := sub_pos.mpr N.hst
  have hb := h.1.2.1
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hK : 0 < K := add_pos (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20)))
    (fourth0143_P0_pos N hb)
  have hKd : d*K = X := div_mul_cancel₀ _ hK.ne'
  have hi : (1-N.t)*K-N.t*X = S*N.b0 := by
    dsimp only [K,X,S,p,NF29.P0_sp]
    ring
  have ht : 0 < (1-N.t)-N.t*d := by
    have hh : K*((1-N.t)-N.t*d) = S*N.b0 := by linear_combination hi-N.t*hKd
    exact pos_of_mul_pos_right (hh.symm ▸ mul_pos hS hb) hK.le
  have hdv : d*v < 1 := by
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hh := mul_lt_mul_of_pos_right (sub_pos.mp ht) (lt_of_le_of_ne hv (Ne.symm hv0))
      apply lt_of_mul_lt_mul_left _ N.ht.le
      nlinarith only [hh,hiv]
  have hr := (h.lowP0_lowerSlope_view N hc hs hp hf).1.trans
    (fourth0143_lowerSlope_lt_upperSlope N hf)
  have ha : W*v+1 > 0 := by
    dsimp only [W]
    nlinarith only [hdv,mul_nonneg (mul_nonneg hr.le
      (h.saturationCovector_metric_domain N hc hs hp hf he).1) hv]
  have h46v : z 6-z 4 = S*(W*v+1) := by
    norm_num [z,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,NF29.S_sp,S] <;> ring
  have h05v : z 5-z 0 = NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t*(1-d*v) := by
    have heq := saturationRayDepth_05_on_tie N e C ![0,-1,-v] h035 htie
    change z 5-z 0 = _ at heq
    rw [heq]
    norm_num [Matrix.cons_val] <;> ring
  have h05 : z 0 < z 5 := sub_pos.mp (h05v.symm ▸ mul_pos N.d035 (sub_pos.mpr hdv))
  have h46 : z 4 < z 6 := sub_pos.mp (h46v.symm ▸ mul_pos hS ha)
  have horders : SaturationLower46Orders (fun i j => z i < z j) := by
    change z 2 < z 0 ∨ z 2 < z 4 at hdepth
    exact hdepth.elim (fun hh => Or.inr (Or.inl ⟨h05,hh⟩))
      (fun hh => Or.inr (Or.inr (Or.inl ⟨h05,hh⟩)))
  exact Or.inr (h.saturationRayBand_lower_of_closed_ray N hc hs hp e W C _ hfac
    ((saturationLower46Orders_iff _ h46).1 horders))

open Chamber234Cert in
/-- On the double facing tie, the limiting 02465 ray has both
the 05 and 46 comparisons. Only its 24 depth gap remains. -/
theorem Chamber29Remaining.saturationRayPoint_of_lowerLimit_tie24 (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (v : ℝ) (hv : 0 ≤ v) (hiv : (1-N.t)*v ≤ N.t)
    (hfac : CellLe (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5}
      (chamberCornerVector x ![0,-1,-v]))
    (h24 : let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
      let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/
        (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
      let z := saturationRayDepth N e (-d+fourth0143UpperSlope N*e) C ![0,-1,-v]
      z 2 < z 4) : ChamberSaturationRayPoint N :=
  h.saturationRayPoint_of_lowerLimit_tieDepth N hc hs hf he h035 htie v hv hiv hfac (Or.inr h24)

open Chamber234Cert in
/-- The limiting-ray 24 gap along the affine 03 length floor. -/
noncomputable def saturationLimit24On03 (N : NF29 x) (v e : ℝ) : ℝ :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let W := -d+fourth0143UpperSlope N*e
  let C := ((N.s+N.t-1)*(N.h0-1)*e-NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t*W)/p
  let z := saturationRayDepth N e W C ![0,-1,-v]
  z 4-z 2

/-- Two shape-only endpoint inequalities for the limiting-ray
24 comparison throughout the metric chamber. -/
def SaturationLimit24Shape (N : NF29 x) (v : ℝ) : Prop :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let F := N.s*N.b0-N.t*N.a0
  let E := F*d/(K+fourth0143UpperSlope N*F)
  0 < saturationLimit24On03 N v 0 ∧ 0 < saturationLimit24On03 N v E

open Chamber234Cert in
/-- The 24 gap evaluated on the tangent to the Schur parabola
at coupling z. This is affine in the running coupling e. -/
noncomputable def saturationLimit24OnTangent (N : NF29 x) (v z e : ℝ) : ℝ :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let r := fourth0143UpperSlope N
  let Q := r^2+fourth0143LowerSlope N
  let C := d^2-Q*z^2+(2*Q*z-2*d*r)*e
  let depth := saturationRayDepth N e (-d+r*e) C ![0,-1,-v]
  depth 4-depth 2

/-- A common convex combination of the 03 floor and one Schur
tangent is strict at both coupling endpoints. -/
def SaturationLimit24MixedShape (N : NF29 x) (v : ℝ) : Prop :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let F := N.s*N.b0-N.t*N.a0
  let E := F*d/(K+fourth0143UpperSlope N*F)
  ∃ z w : ℝ, w ∈ Set.Icc 0 1 ∧
    0 < w*saturationLimit24On03 N v 0+(1-w)*saturationLimit24OnTangent N v z 0 ∧
    0 < w*saturationLimit24On03 N v E+(1-w)*saturationLimit24OnTangent N v z E

theorem SaturationLimit24Shape.mixed (N : NF29 x) (v : ℝ)
    (h : SaturationLimit24Shape N v) : SaturationLimit24MixedShape N v := by
  obtain ⟨h0,hE⟩ := h
  exact ⟨0,1,⟨zero_le_one,le_rfl⟩,by simpa using h0,by simpa using hE⟩

open Chamber234Cert in
/-- On the double facing tie, a fixed limiting ray covers the
whole metric region if a common mixture of its two lower estimates
has strict endpoint gaps. -/
theorem Chamber29Remaining.saturationRayPoint_of_lowerLimit_tieMixed (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (v : ℝ) (hv : 0 ≤ v) (hiv : (1-N.t)*v ≤ N.t)
    (hfac : CellLe (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5}
      (chamberCornerVector x ![0,-1,-v])) (hshape : SaturationLimit24MixedShape N v) :
    ChamberSaturationRayPoint N := by
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let r := fourth0143UpperSlope N
  let F := N.s*N.b0-N.t*N.a0
  let E := F*d/(K+r*F)
  let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let W := -d+r*e
  let lo := ((N.s+N.t-1)*(N.h0-1)*e-NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t*W)/p
  let z := saturationRayDepth N e W C ![0,-1,-v]
  have hp : p < N.t := by dsimp only [p]; linarith only [htie,hs]
  have hm := h.saturationCovector_metric_domain N hc hs hp hf he
  have he0 : 0 ≤ e := hm.1
  have hcap := hm.2.2.2.2.1
  change K*e < F*(-W) at hcap
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hK : 0 < K := add_pos (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20)))
    (fourth0143_P0_pos N h.1.2.1)
  have hF : 0 < F := sub_pos.mpr
    ((mul_neg_of_pos_of_neg N.ht N.ha0).trans (mul_pos N.hs h.1.2.1))
  have hr := (h.lowP0_lowerSlope_view N hc hs hp hf).1.trans
    (fourth0143_lowerSlope_lt_upperSlope N hf)
  have heE : e < E := by
    apply (lt_div_iff₀ (add_pos hK (mul_pos hr hF))).2
    dsimp only [W] at hcap
    nlinarith only [hcap]
  obtain ⟨u,w,hw,h0,hE⟩ := hshape
  let g (e : ℝ) := w*saturationLimit24On03 N v e+(1-w)*saturationLimit24OnTangent N v u e
  change 0 < g 0 at h0
  change 0 < g E at hE
  have haff : E*g e = (E-e)*g 0+e*g E := by
    dsimp only [g,saturationLimit24On03,saturationLimit24OnTangent,saturationRayDepth]
    ring
  have hgap : 0 < g e := by
    apply pos_of_mul_pos_right _ (he0.trans heE.le)
    rw [haff]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr heE) h0) (mul_nonneg he0 hE.le)
  have hC : lo ≤ C := hm.2.2.2.2.2.1
  have hdelta (C₁ C₂ : ℝ) :
      (saturationRayDepth N e W C₁ ![0,-1,-v] 4-saturationRayDepth N e W C₁ ![0,-1,-v] 2) -
      (saturationRayDepth N e W C₂ ![0,-1,-v] 4-saturationRayDepth N e W C₂ ![0,-1,-v] 2) =
      (C₁-C₂)*v*N.D234 := by
    norm_num [saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val] <;> ring
  have hdelta' : z 4-z 2-saturationLimit24On03 N v e = (C-lo)*v*N.D234 := hdelta C lo
  let Q := r^2+fourth0143LowerSlope N
  let tangent := d^2-Q*u^2+(2*Q*u-2*d*r)*e
  have hl := (h.lowP0_lowerSlope_view N hc hs hp hf).1
  have htangent : tangent ≤ C := by
    have hQ : 0 ≤ Q := add_nonneg (sq_nonneg r) hl.le
    have hdiff : W^2+fourth0143LowerSlope N*e^2-tangent = Q*(e-u)^2 := by
      dsimp only [W,tangent,Q]
      ring
    have hschur : W^2+fourth0143LowerSlope N*e^2 < C := hm.2.1
    linarith only [hdiff,hschur,mul_nonneg hQ (sq_nonneg (e-u))]
  have hdelta₂ : z 4-z 2-saturationLimit24OnTangent N v u e = (C-tangent)*v*N.D234 :=
    hdelta C tangent
  have h03le : saturationLimit24On03 N v e ≤ z 4-z 2 := sub_nonneg.mp
    (hdelta'.symm ▸ mul_nonneg (mul_nonneg (sub_nonneg.mpr hC) hv) N.d234.le)
  have htle : saturationLimit24OnTangent N v u e ≤ z 4-z 2 := sub_nonneg.mp
    (hdelta₂.symm ▸ mul_nonneg (mul_nonneg (sub_nonneg.mpr htangent) hv) N.d234.le)
  have hle : g e ≤ z 4-z 2 := by
    dsimp only [g]
    linarith only [mul_le_mul_of_nonneg_left h03le hw.1,
      mul_le_mul_of_nonneg_left htle (sub_nonneg.mpr hw.2)]
  exact h.saturationRayPoint_of_lowerLimit_tie24 N hc hs hf he h035 htie v hv hiv hfac
    (sub_pos.mp (hgap.trans_le hle))

open Chamber234Cert in
/-- On the double facing tie, a fixed limiting ray covers the
whole metric region if its 03-floor gaps are positive at the two
coupling endpoints. -/
theorem Chamber29Remaining.saturationRayPoint_of_lowerLimit_tieShape (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (v : ℝ) (hv : 0 ≤ v) (hiv : (1-N.t)*v ≤ N.t)
    (hfac : CellLe (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5}
      (chamberCornerVector x ![0,-1,-v])) (hshape : SaturationLimit24Shape N v) :
    ChamberSaturationRayPoint N :=
  h.saturationRayPoint_of_lowerLimit_tieMixed N hc hs hf he h035 htie v hv hiv hfac
    (hshape.mixed N v)

/-- Either admissible limiting endpoint with positive mixed lower
gaps at both coupling endpoints discharges the saturation guard. -/
theorem Chamber29Remaining.saturationRayPoint_of_lowerLimit_tieMixedEndpoints (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (hshape : (1 ≤ N.a2+N.h2 ∧ SaturationLimit24MixedShape N ((1-N.s)/N.s)) ∨
      SaturationLimit24MixedShape N (N.t/(1-N.t))) : ChamberSaturationRayPoint N := by
  have ht := sub_pos.mpr hc.1
  rcases hshape with ⟨ha,hlo⟩ | hhi
  · have hv : ((1-N.s)/N.s)*N.s = 1-N.s := div_mul_cancel₀ _ N.hs.ne'
    have hb : (1-N.t)*((1-N.s)/N.s) ≤ N.t := by
      apply le_of_mul_le_mul_right _ N.hs
      rw [mul_assoc,hv]
      nlinarith only [N.hst]
    exact h.saturationRayPoint_of_lowerLimit_tieMixed N hc hs hf he h035 htie _
      (div_nonneg (sub_nonneg.mpr hs.le) N.hs.le) hb
      (h.saturationLowerLimit_015_facings N hc hs ha) hlo
  · have hv : (1-N.t)*(N.t/(1-N.t)) = N.t := by
      rw [mul_comm,div_mul_cancel₀ _ ht.ne']
    exact h.saturationRayPoint_of_lowerLimit_tieMixed N hc hs hf he h035 htie _
      (div_nonneg N.ht.le ht.le) hv.le
      (h.saturationLowerLimit_124_facings N hc hs) hhi

/-- Either admissible limiting endpoint with positive 03-floor
gaps at both coupling endpoints discharges the saturation guard. -/
theorem Chamber29Remaining.saturationRayPoint_of_lowerLimit_tieEndpoints (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (hshape : (1 ≤ N.a2+N.h2 ∧ SaturationLimit24Shape N ((1-N.s)/N.s)) ∨
      SaturationLimit24Shape N (N.t/(1-N.t))) : ChamberSaturationRayPoint N := by
  apply h.saturationRayPoint_of_lowerLimit_tieMixedEndpoints N hc hs hf he h035 htie
  exact hshape.elim (fun ⟨ha,hl⟩ => Or.inl ⟨ha,hl.mixed N _⟩) (fun hr => Or.inr (hr.mixed N _))

/-- The lower end of the feasible limiting-ray interval is the
larger of the 015 and 234 facing thresholds. -/
noncomputable def saturationLowerLimitMin (N : NF29 x) : ℝ :=
  max ((1-N.s)/N.s) (N.D234/((1-N.t)*(1-N.a2-N.h2)-N.s*N.b2))

theorem saturationLowerLimitMin_bounds (N : NF29 x) (ht : N.t < 1) (hs : N.s < 1) :
    let v := saturationLowerLimitMin N
    0 ≤ v ∧ 1-N.s ≤ N.s*v ∧ (1-N.t)*v ≤ N.t ∧
      N.D234 ≤ ((1-N.t)*(1-N.a2-N.h2)-N.s*N.b2)*v := by
  intro v
  let H := (1-N.t)*(1-N.a2-N.h2)-N.s*N.b2
  let u := N.t/(1-N.t)
  have ht' := sub_pos.mpr ht
  have hu : u*(1-N.t) = N.t := div_mul_cancel₀ _ ht'.ne'
  have hu0 : 0 < u := div_pos N.ht ht'
  have hid : H*N.t-N.D234*(1-N.t) = (-N.b2)*(N.s+N.t-1) := by
    dsimp only [H,NF29.D234]
    ring
  have hD : N.D234 < H*u := by
    apply lt_of_mul_lt_mul_right _ ht'.le
    rw [mul_assoc,hu]
    linarith only [hid,mul_pos (neg_pos.mpr N.hb2) (sub_pos.mpr N.hst)]
  have hH : 0 < H := pos_of_mul_pos_left (N.d234.trans hD) hu0.le
  have h1 : (1-N.s)/N.s ≤ u := by
    apply (div_le_iff₀ N.hs).2
    apply le_of_mul_le_mul_right _ ht'
    rw [mul_right_comm,hu]
    nlinarith only [N.hst]
  have h2 : N.D234/H ≤ u := (div_le_iff₀ hH).2 (by simpa [mul_comm] using hD.le)
  have hmax : v ≤ u := max_le h1 h2
  have hv : (1-N.s)/N.s ≤ v := le_max_left _ _
  refine ⟨(div_nonneg (sub_nonneg.mpr hs.le) N.hs.le).trans hv,?_,?_,?_⟩
  · simpa [mul_comm] using (div_le_iff₀ N.hs).1 hv
  · exact (mul_le_mul_of_nonneg_left hmax ht'.le).trans (by simpa [mul_comm] using hu.le)
  · have h3 : N.D234/H ≤ v := le_max_right _ _
    have h4 := (div_le_iff₀ hH).1 h3
    dsimp only [H] at h4
    nlinarith only [h4]

/-- The two ends of the full limiting-ray interval give a
shape-only cover test even when the 015 ray fails facet 234. -/
theorem Chamber29Remaining.saturationRayPoint_of_lowerLimit_tieFullEndpoints (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (hshape : SaturationLimit24MixedShape N (saturationLowerLimitMin N) ∨
      SaturationLimit24MixedShape N (N.t/(1-N.t))) : ChamberSaturationRayPoint N := by
  rcases hshape with hlo | hhi
  · obtain ⟨hv,h1,h2,h3⟩ := saturationLowerLimitMin_bounds N hc.1 hs
    exact h.saturationRayPoint_of_lowerLimit_tieMixed N hc hs hf he h035 htie _ hv h2
      (h.saturationLowerLimit_facings N hc hs _ h1 h2 h3) hlo
  · exact h.saturationRayPoint_of_lowerLimit_tieMixedEndpoints N hc hs hf he h035 htie (Or.inr hhi)

open Chamber234Cert in
/-- The 24 comparison is affine along the limiting interval.
At a fixed metric one of its two endpoints attains the maximum. -/
theorem saturationLimit24_interval_iff (N : NF29 x) (e W C : ℝ)
    (ht : N.t < 1) (hs : N.s < 1) :
    let a := saturationLowerLimitMin N
    let b := N.t/(1-N.t)
    let gap := fun v : ℝ => saturationRayDepth N e W C ![0,-1,-v] 4 -
      saturationRayDepth N e W C ![0,-1,-v] 2
    (∃ v ∈ Set.Icc a b, 0 < gap v) ↔ 0 < gap a ∨ 0 < gap b := by
  intro a b gap
  obtain ⟨_,_,ha,_⟩ := saturationLowerLimitMin_bounds N ht hs
  have hab : a ≤ b := by
    exact (le_div_iff₀ (sub_pos.mpr ht)).2 (by simpa [mul_comm] using ha)
  have hlin (u v : ℝ) : gap u-gap v = (u-v)*(gap 1-gap 0) := by
    norm_num [gap,saturationRayDepth,Matrix.cons_val]
    ring
  constructor
  · rintro ⟨v,hv,hpos⟩
    by_cases hm : 0 ≤ gap 1-gap 0
    · exact Or.inr (hpos.trans_le (sub_nonneg.mp ((hlin b v).symm ▸
        mul_nonneg (sub_nonneg.mpr hv.2) hm)))
    · exact Or.inl (hpos.trans_le (sub_nonneg.mp ((hlin a v).symm ▸
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hv.1) (le_of_not_ge hm))))
  · rintro (ha | hb)
    · exact ⟨a,⟨le_rfl,hab⟩,ha⟩
    · exact ⟨b,⟨hab,le_rfl⟩,hb⟩

/-- A combination of the two successful limiting-ray comparisons
in which the length coefficient cancels on the double tie. -/
noncomputable def saturationLimitJointGap (N : NF29 x) (v e : ℝ) : ℝ :=
  let S := N.s+N.t-1
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let P := NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t
  let T := N.D234
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let W := -d+fourth0143UpperSlope N*e
  S*(T*N.h0-S*N.h2)*e*v+(T*(D-S)+S*(S-P))*(-1-W*v)

/-- Both coupling endpoints test a uniform 20-or-24 cover. -/
def SaturationLimitJointShape (N : NF29 x) (v : ℝ) : Prop :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let F := N.s*N.b0-N.t*N.a0
  let E := F*d/(K+fourth0143UpperSlope N*F)
  0 < saturationLimitJointGap N v 0 ∧ 0 < saturationLimitJointGap N v E

open Chamber234Cert in
/-- The limiting ray covers the whole metric region if its
length-independent joint gap is strict at both coupling endpoints. -/
theorem Chamber29Remaining.saturationRayPoint_of_lowerLimit_tieJoint (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (v : ℝ) (hv : 0 ≤ v) (hiv : (1-N.t)*v ≤ N.t)
    (hfac : CellLe (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5}
      (chamberCornerVector x ![0,-1,-v])) (hshape : SaturationLimitJointShape N v) :
    ChamberSaturationRayPoint N := by
  let S := N.s+N.t-1
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let r := fourth0143UpperSlope N
  let F := N.s*N.b0-N.t*N.a0
  let E := F*d/(K+r*F)
  let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let W := -d+r*e
  let z := saturationRayDepth N e W C ![0,-1,-v]
  have hp : p < N.t := by dsimp only [p]; linarith only [htie,hs]
  have hm := h.saturationCovector_metric_domain N hc hs hp hf he
  have he0 : 0 ≤ e := hm.1
  have hcap := hm.2.2.2.2.1
  change K*e < F*(-W) at hcap
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hK : 0 < K := add_pos (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20)))
    (fourth0143_P0_pos N h.1.2.1)
  have hF : 0 < F := sub_pos.mpr
    ((mul_neg_of_pos_of_neg N.ht N.ha0).trans (mul_pos N.hs h.1.2.1))
  have hr := (h.lowP0_lowerSlope_view N hc hs hp hf).1.trans
    (fourth0143_lowerSlope_lt_upperSlope N hf)
  have heE : e < E := by
    apply (lt_div_iff₀ (add_pos hK (mul_pos hr hF))).2
    dsimp only [W] at hcap
    nlinarith only [hcap]
  obtain ⟨h0,hE⟩ := hshape
  change 0 < saturationLimitJointGap N v E at hE
  have haff : E*saturationLimitJointGap N v e =
      (E-e)*saturationLimitJointGap N v 0+e*saturationLimitJointGap N v E := by
    dsimp only [saturationLimitJointGap]
    ring
  have hpos : 0 < saturationLimitJointGap N v e := by
    apply pos_of_mul_pos_right _ (he0.trans heE.le)
    rw [haff]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr heE) h0) (mul_nonneg he0 hE.le)
  have hj : (S-N.D234)*(z 4-z 2)+N.D234*(z 0-z 2) = saturationLimitJointGap N v e := by
    norm_num [z,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,
      NF29.S_sp,S,saturationLimitJointGap,W,r,NF29.D234,NF29.P2_sp,d,K,p,htie]
    ring
  have hT : N.D234 < S := (h.double_negative_shape_bounds N hc).2.2.2.2.1.trans_eq htie
  apply h.saturationRayPoint_of_lowerLimit_tieDepth N hc hs hf he h035 htie v hv hiv hfac
  change z 2 < z 0 ∨ z 2 < z 4
  by_contra! hfail
  have hn := add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hT.le)
      (sub_nonpos.mpr hfail.2)) (mul_nonpos_of_nonneg_of_nonpos N.d234.le
      (sub_nonpos.mpr hfail.1))
  exact (not_lt_of_ge (hj ▸ hn)) hpos

/-- Every admissible limiting ray has the same zero-coupling
joint sign, with a positive ray-dependent factor. -/
theorem saturationLimitJointGap_zero (N : NF29 x) (v : ℝ) :
    let S := N.s+N.t-1
    let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
    saturationLimitJointGap N v 0 = (1-d*v)*
      (S*(NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t-S)+
        N.D234*(S-NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t)) := by
  dsimp only [saturationLimitJointGap]
  ring

/-- The scalar controlling the zero-coupling sign can be
checked once for both endpoints of the limiting-ray interval. -/
theorem saturationLimitJointGap_pos_at_zero (N : NF29 x)
    (hb : 0 < N.b0) (hh : 1 < N.h0) (v : ℝ)
    (hv : 0 ≤ v) (hiv : (1-N.t)*v ≤ N.t)
    (hzero : let S := N.s+N.t-1
      0 < S*(NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t-S)+
        N.D234*(S-NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t))
    : 0 < saturationLimitJointGap N v 0 := by
  let S := N.s+N.t-1
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let X := (1-N.t)*(-N.a0)-N.s*N.b0
  let d := X/K
  have hK : 0 < K := add_pos (mul_pos N.ht (sub_pos.mpr hh)) (fourth0143_P0_pos N hb)
  have hKd : d*K = X := div_mul_cancel₀ _ hK.ne'
  have hi : (1-N.t)*K-N.t*X = S*N.b0 := by
    dsimp only [K,X,S,p,NF29.P0_sp]
    ring
  have hd : N.t*d < 1-N.t := by
    apply lt_of_sub_pos
    have he : K*((1-N.t)-N.t*d) = S*N.b0 := by linear_combination hi-N.t*hKd
    exact pos_of_mul_pos_right (he.symm ▸ mul_pos (sub_pos.mpr N.hst) hb) hK.le
  have hdv : d*v < 1 := by
    by_cases hz : v=0
    · simp [hz]
    · have hm := mul_lt_mul_of_pos_right hd (lt_of_le_of_ne hv (Ne.symm hz))
      apply lt_of_mul_lt_mul_left _ N.ht.le
      nlinarith only [hm,hiv]
  rw [saturationLimitJointGap_zero]
  exact mul_pos (sub_pos.mpr hdv) hzero

theorem saturationLimitJointShape_of_common_zero (N : NF29 x)
    (hb : 0 < N.b0) (hh : 1 < N.h0) (v : ℝ)
    (hv : 0 ≤ v) (hiv : (1-N.t)*v ≤ N.t)
    (hzero : let S := N.s+N.t-1
      0 < S*(NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t-S)+
        N.D234*(S-NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t))
    (hfar : let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let K := N.t*(N.h0-1)+p
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
      let F := N.s*N.b0-N.t*N.a0
      let E := F*d/(K+fourth0143UpperSlope N*F)
      0 < saturationLimitJointGap N v E) : SaturationLimitJointShape N v := by
  exact ⟨saturationLimitJointGap_pos_at_zero N hb hh v hv hiv hzero,hfar⟩

/-- Use the shared zero-coupling sign and just the far-end
joint comparison at the lower endpoint of the limiting interval. -/
theorem Chamber29Remaining.saturationRayPoint_of_lowerLimit_tieCommonZero (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (hzero : let S := N.s+N.t-1
      0 < S*(NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t-S)+
        N.D234*(S-NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t))
    (hfar : let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let K := N.t*(N.h0-1)+p
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
      let F := N.s*N.b0-N.t*N.a0
      let E := F*d/(K+fourth0143UpperSlope N*F)
      0 < saturationLimitJointGap N (saturationLowerLimitMin N) E) : ChamberSaturationRayPoint N := by
  obtain ⟨hv,hlo,hhi,h234⟩ := saturationLowerLimitMin_bounds N hc.1 hs
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  exact h.saturationRayPoint_of_lowerLimit_tieJoint N hc hs hf he h035 htie _ hv hhi
    (h.saturationLowerLimit_facings N hc hs _ hlo hhi h234)
    (saturationLimitJointShape_of_common_zero N h.1.2.1 (hh2.trans hh20) _ hv hhi hzero hfar)

/-- The common joint sign on the double tie compares two
height-weighted base determinants. -/
theorem saturationLimitJoint_zero_shape_identity (N : NF29 x)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1) :
    let S := N.s+N.t-1
    N.t*(S*(NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t-S)+
      N.D234*(S-NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t)) =
      S*(N.D234*(N.t*N.h0+N.b0)-S*(N.t*N.h2+N.b2)) := by
  intro S
  dsimp only [S,NF29.P0_sp,NF29.P2_sp,NF29.D035_sp,NF29.D234] at htie ⊢
  linear_combination -(N.b2*(N.s-1)+(1-N.a2-N.h2)*N.t)*(1-N.t)*htie

/-- Clear the coupling-cap denominator in the far joint gap.
The slope-dependent term reduces to the two lateral coefficients and
a correction from the 035 facing. -/
theorem saturationLimitJoint_far_scaled (N : NF29 x) (v : ℝ)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (hQ : let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let F := N.s*N.b0-N.t*N.a0
      0 < N.t*(N.h0-1)+p+fourth0143UpperSlope N*F) :
    let S := N.s+N.t-1
    let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let K := N.t*(N.h0-1)+p
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
    let F := N.s*N.b0-N.t*N.a0
    let Q := K+fourth0143UpperSlope N*F
    let E := F*d/Q
    let T := N.D234
    let M := T*(N.t*N.h0+N.b0)-S*(N.t*N.h2+N.b2)
    N.t*Q*saturationLimitJointGap N v E =
      S*(Q*M+d*v*(N.b0*T*(1-N.s)+S*(K*N.b2-N.t*N.b0*N.h2))) := by
  intro S p K d F Q E T M
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let P := NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t
  let r := fourth0143UpperSlope N
  have hM : N.t*(T*(D-S)+S*(S-P)) = -S*M := by
    have h := saturationLimitJoint_zero_shape_identity N htie
    change N.t*(S*(P-S)+T*(S-D)) = S*M at h
    linear_combination -h
  have hK : K = N.t*N.h0-(1-N.s) := by
    dsimp only [K]
    change p = S at htie
    rw [htie]
    dsimp only [S]
    ring
  have hF : F = K+N.b0 := by
    dsimp only [F,K,p,NF29.P0_sp]
    ring
  have hQ' : 0 < Q := hQ
  have hE : Q*E = F*d := mul_div_cancel₀ _ hQ'.ne'
  have hW : Q*(-d+r*E) = -K*d := by
    dsimp only [Q]
    linear_combination r*hE
  have hcoeff : N.t*F*(T*N.h0-S*N.h2)-K*M =
      N.b0*T*(1-N.s)+S*(K*N.b2-N.t*N.b0*N.h2) := by
    dsimp only [M]
    linear_combination N.t*(T*N.h0-S*N.h2)*hF-N.b0*T*hK
  change N.t*Q*(S*(T*N.h0-S*N.h2)*E*v+
      (T*(D-S)+S*(S-P))*(-1-(-d+r*E)*v)) = _
  linear_combination N.t*S*(T*N.h0-S*N.h2)*v*hE+
    (-Q-Q*(-d+r*E)*v)*hM + S*M*v*hW + S*d*v*hcoeff

/-- The correction in the scaled far numerator is negative.
The 2-side height term alone dominates the positive 0-side term. -/
theorem saturationLimitJoint_far_correction_neg (N : NF29 x)
    (hb : 0 < N.b0) (hh : 1 < N.h2) (hs : N.s < 1)
    (hT : N.D234 < N.s+N.t-1)
    (hK : 0 < N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t) :
    let S := N.s+N.t-1
    let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    N.b0*N.D234*(1-N.s)+S*(K*N.b2-N.t*N.b0*N.h2) < 0 := by
  intro S K
  have hS : 0 < S := sub_pos.mpr N.hst
  have h1 : 0 < 1-N.s := sub_pos.mpr hs
  have ht : 1-N.s < N.t := by linarith only [N.hst]
  have hhT : N.D234*(1-N.s) < S*(N.t*N.h2) :=
    (mul_lt_mul_of_pos_right hT h1).trans
      (mul_lt_mul_of_pos_left (ht.trans (by simpa using mul_lt_mul_of_pos_left hh N.ht)) hS)
  calc
    _ = N.b0*(N.D234*(1-N.s)-S*(N.t*N.h2))+S*(K*N.b2) := by ring
    _ < 0 := add_neg (mul_neg_of_pos_of_neg hb (sub_neg.mpr hhT))
      (mul_neg_of_pos_of_neg hS (mul_neg_of_pos_of_neg hK N.hb2))

/-- At the far coupling cap, the joint gap strictly decreases
with the limiting-ray parameter. -/
theorem saturationLimitJoint_far_strictAnti (N : NF29 x)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (hb : 0 < N.b0) (hh : 1 < N.h2) (hs : N.s < 1) (hT : N.D234 < N.s+N.t-1)
    (hK : 0 < N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (hd : 0 < (1-N.t)*(-N.a0)-N.s*N.b0)
    (hr : 0 < fourth0143UpperSlope N) :
    let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let K := N.t*(N.h0-1)+p
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
    let F := N.s*N.b0-N.t*N.a0
    let E := F*d/(K+fourth0143UpperSlope N*F)
    StrictAnti (fun v => saturationLimitJointGap N v E) := by
  intro p K d F E a b hab
  let S := N.s+N.t-1
  let T := N.D234
  let Q := K+fourth0143UpperSlope N*F
  let B := N.b0*T*(1-N.s)+S*(K*N.b2-N.t*N.b0*N.h2)
  have hF : 0 < F := sub_pos.mpr
    ((mul_neg_of_pos_of_neg N.ht N.ha0).trans (mul_pos N.hs hb))
  have hQ : 0 < Q := add_pos hK (mul_pos hr hF)
  have hB : B < 0 := saturationLimitJoint_far_correction_neg N hb hh hs hT hK
  have hd' : 0 < d := div_pos hd hK
  have ha := saturationLimitJoint_far_scaled N a htie hQ
  have hb' := saturationLimitJoint_far_scaled N b htie hQ
  have hid : N.t*Q*(saturationLimitJointGap N a E-saturationLimitJointGap N b E) =
      S*d*(a-b)*B := by
    linear_combination ha-hb'
  have hpos := mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr N.hst) hd') (sub_neg.mpr hab)) hB
  apply sub_pos.mp
  exact pos_of_mul_pos_right (hid.symm ▸ hpos) (mul_pos N.ht hQ).le

/-- Among the feasible limiting rays, the first one passes the
far joint test whenever any of them does. -/
theorem saturationLimitJoint_far_first_iff (N : NF29 x)
    (ht : N.t < 1) (hs : N.s < 1)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (hb : 0 < N.b0) (hh : 1 < N.h2) (hT : N.D234 < N.s+N.t-1)
    (hK : 0 < N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (hd : 0 < (1-N.t)*(-N.a0)-N.s*N.b0)
    (hr : 0 < fourth0143UpperSlope N) :
    let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let K := N.t*(N.h0-1)+p
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
    let F := N.s*N.b0-N.t*N.a0
    let E := F*d/(K+fourth0143UpperSlope N*F)
    let H := (1-N.t)*(1-N.a2-N.h2)-N.s*N.b2
    (∃ v, 1-N.s ≤ N.s*v ∧ (1-N.t)*v ≤ N.t ∧ N.D234 ≤ H*v ∧
      0 ≤ saturationLimitJointGap N v E) ↔
      0 ≤ saturationLimitJointGap N (saturationLowerLimitMin N) E := by
  intro p K d F E H
  have ⟨hv,h1,h2,h3⟩ := saturationLowerLimitMin_bounds N ht hs
  have hH : 0 < H := pos_of_mul_pos_left (N.d234.trans_le h3) hv
  have hn := saturationLimitJoint_far_strictAnti N htie hb hh hs hT hK hd hr
  change StrictAnti (fun v => saturationLimitJointGap N v E) at hn
  constructor
  · rintro ⟨v,ha,_,hc,hg⟩
    have hvmin : saturationLowerLimitMin N ≤ v := by
      unfold saturationLowerLimitMin
      exact max_le ((div_le_iff₀ N.hs).2 (by simpa [mul_comm] using ha))
        ((div_le_iff₀ hH).2 (by simpa [mul_comm] using hc))
    exact hg.trans (hn.antitone hvmin)
  · intro hg
    exact ⟨saturationLowerLimitMin N,h1,h2,h3,hg⟩

/-- The best-ray numerator can be checked with two polynomial
comparisons, one for each facing threshold. -/
theorem saturationLimitJoint_far_facing_rows (N : NF29 x)
    (ht : N.t < 1) (hs : N.s < 1)
    (hb : 0 < N.b0) (hh : 1 < N.h2) (hT : N.D234 < N.s+N.t-1)
    (hK : 0 < N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (hX : 0 ≤ (1-N.t)*(-N.a0)-N.s*N.b0) :
    let S := N.s+N.t-1
    let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let K := N.t*(N.h0-1)+p
    let X := (1-N.t)*(-N.a0)-N.s*N.b0
    let d := X/K
    let F := N.s*N.b0-N.t*N.a0
    let Q := K+fourth0143UpperSlope N*F
    let T := N.D234
    let M := T*(N.t*N.h0+N.b0)-S*(N.t*N.h2+N.b2)
    let B := N.b0*T*(1-N.s)+S*(K*N.b2-N.t*N.b0*N.h2)
    let H := (1-N.t)*(1-N.a2-N.h2)-N.s*N.b2
    0 ≤ Q*M+d*saturationLowerLimitMin N*B ↔
      0 ≤ N.s*K*Q*M+X*(1-N.s)*B ∧ 0 ≤ H*K*Q*M+X*T*B := by
  intro S p K X d F Q T M B H
  have ⟨hv,_,_,hface⟩ := saturationLowerLimitMin_bounds N ht hs
  have hH : 0 < H := pos_of_mul_pos_left (N.d234.trans_le hface) hv
  have hB : B < 0 := saturationLimitJoint_far_correction_neg N hb hh hs hT hK
  have hd : 0 ≤ d := div_nonneg hX hK.le
  let g (v : ℝ) := Q*M+d*v*B
  have hg : Antitone g := by
    intro a b hab
    exact add_le_add (le_refl _)
      (mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hab hd) hB.le)
  have clear (a b : ℝ) (hb : 0 < b) :
      0 ≤ g (a/b) ↔ 0 ≤ b*K*Q*M+X*a*B := by
    have h1 : d*K = X := div_mul_cancel₀ _ hK.ne'
    have h2 : (a/b)*b = a := div_mul_cancel₀ _ hb.ne'
    have hexp : (b*K)*g (a/b) = b*K*Q*M+X*a*B := by
      dsimp only [g]
      linear_combination B*((a/b)*b)*h1+B*X*h2
    rw [←hexp]
    exact ⟨fun h => mul_nonneg (mul_pos hb hK).le h,
      fun h => nonneg_of_mul_nonneg_right h (mul_pos hb hK)⟩
  change 0 ≤ g (saturationLowerLimitMin N) ↔ _
  change 0 ≤ g (max ((1-N.s)/N.s) (T/H)) ↔ _
  rw [←clear (1-N.s) N.s N.hs,←clear T H hH]
  constructor
  · intro h
    exact ⟨h.trans (hg (le_max_left _ _)),h.trans (hg (le_max_right _ _))⟩
  · rintro ⟨ha,hb⟩
    rcases le_total ((1-N.s)/N.s) (T/H) with h | h
    · rw [max_eq_right h]
      exact hb
    · rw [max_eq_left h]
      exact ha

/-- The two ray thresholds cross exactly at (a_2+h_2=1). -/
theorem saturationLowerLimitMin_facing_split (N : NF29 x) (ht : N.t < 1) (hs : N.s < 1) :
    let H := (1-N.t)*(1-N.a2-N.h2)-N.s*N.b2
    (1 ≤ N.a2+N.h2 → saturationLowerLimitMin N = (1-N.s)/N.s) ∧
    (N.a2+N.h2 ≤ 1 → saturationLowerLimitMin N = N.D234/H) := by
  intro H
  obtain ⟨hv,_,_,hface⟩ := saturationLowerLimitMin_bounds N ht hs
  have hH : 0 < H := pos_of_mul_pos_left (N.d234.trans_le hface) hv
  have hid : N.s*N.D234-(1-N.s)*H = (N.s+N.t-1)*(1-N.a2-N.h2) := by
    dsimp only [H,NF29.D234]
    ring
  constructor
  · intro ha
    have hprod := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr N.hst).le
      (show 1-N.a2-N.h2 ≤ 0 by linarith only [ha])
    unfold saturationLowerLimitMin
    change max ((1-N.s)/N.s) (N.D234/H) = _
    rw [max_eq_left]
    exact (div_le_div_iff₀ hH N.hs).2 (by linarith only [hid,hprod])
  · intro ha
    have hprod := mul_nonneg (sub_pos.mpr N.hst).le
      (show 0 ≤ 1-N.a2-N.h2 by linarith only [ha])
    unfold saturationLowerLimitMin
    change max ((1-N.s)/N.s) (N.D234/H) = _
    rw [max_eq_right]
    exact (div_le_div_iff₀ N.hs hH).2 (by linarith only [hid,hprod])

/-- Scaling the displacement of vertex 2 from its unit-height
position preserves the two facing thresholds. In these coordinates
the far numerator is affine in height above the unit plane. -/
theorem saturationLimitJoint_far_height_form (N : NF29 x) (hh : 1 < N.h2) :
    let S := N.s+N.t-1
    let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let K := N.t*(N.h0-1)+p
    let X := (1-N.t)*(-N.a0)-N.s*N.b0
    let d := X/K
    let F := N.s*N.b0-N.t*N.a0
    let Q := K+fourth0143UpperSlope N*F
    let T := N.D234
    let M := T*(N.t*N.h0+N.b0)-S*(N.t*N.h2+N.b2)
    let B := N.b0*T*(1-N.s)+S*(K*N.b2-N.t*N.b0*N.h2)
    let η := N.h2-1
    let a := (1-N.a2-N.h2)/η
    let b := N.b2/η
    let T' := N.t*a-(1-N.s)*b
    let H' := (1-N.t)*a-N.s*b
    let v := max ((1-N.s)/N.s) (T'/H')
    let M' := T'*(N.t*N.h0+N.b0)-S*(N.t+b)
    let B' := N.b0*T'*(1-N.s)+S*(K*b-N.t*N.b0)
    saturationLowerLimitMin N = v ∧
      Q*M+d*v*B = η*(Q*M'+d*v*B')-S*N.t*(Q+d*v*N.b0) := by
  intro S p K X d F Q T M B η a b T' H' v M' B'
  have hη : 0 < η := sub_pos.mpr hh
  have ha : a*η = 1-N.a2-N.h2 := div_mul_cancel₀ _ hη.ne'
  have hb : b*η = N.b2 := div_mul_cancel₀ _ hη.ne'
  have hT : T = T'*η := by
    dsimp only [T,T',NF29.D234]
    linear_combination -N.t*ha+(1-N.s)*hb
  have hH : (1-N.t)*(1-N.a2-N.h2)-N.s*N.b2 = H'*η := by
    dsimp only [H']
    linear_combination -(1-N.t)*ha+N.s*hb
  constructor
  · unfold saturationLowerLimitMin
    change max ((1-N.s)/N.s) (T/_) = v
    rw [hT,hH,mul_div_mul_right _ _ hη.ne']
  · have h2 : N.h2 = 1+η := by dsimp only [η]; ring
    have hM : M = η*M'-S*N.t := by
      dsimp only [M,M']
      rw [hT,←hb,h2]
      ring
    have hB : B = η*B'-S*N.t*N.b0 := by
      dsimp only [B,B']
      rw [hT,←hb,h2]
      ring
    rw [hM,hB]
    ring

/-- The 012/035 ray's chart denominator is another affine function
of the normalized vertex-2 height. Its intercept only uses vertex 0. -/
theorem saturation012035Slope_height_form (N : NF29 x) (hh : 1 < N.h2) :
    let η := N.h2-1
    let a := (1-N.a2-N.h2)/η
    let b := N.b2/η
    let r := fourth0143UpperSlope N
    let p4 := -(a+1)*N.h0-N.a0
    let p5 := N.b0-b*N.h0
    let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let X := (1-N.t)*(-N.a0)-N.s*N.b0
    saturation012035Slope N = K-r*X+
      η*(N.t*p4-(1-N.s)*p5+r*(N.s*p5-(1-N.t)*p4)) := by
  intro η a b r p4 p5 K X
  have hη : 0 < η := sub_pos.mpr hh
  have ha : a*η = 1-N.a2-N.h2 := div_mul_cancel₀ _ hη.ne'
  have hb : b*η = N.b2 := div_mul_cancel₀ _ hη.ne'
  have h2 : N.h2 = 1+η := by dsimp only [η]; ring
  have h4 : N.P4 = -N.a0+η*p4 := by
    dsimp only [NF29.P4,p4]
    linear_combination N.h0*ha-(N.h0+N.a0)*h2
  have h5 : N.P5 = N.b0+η*p5 := by
    dsimp only [NF29.P5,p5]
    linear_combination N.h0*hb+N.b0*h2
  simp only [saturation012035Slope,h4,h5]
  dsimp only [K,X,r,NF29.P0_sp]
  ring

/-- At unit vertex-2 height the chart denominator is the
horizontal 035 scale times (1-h_0). -/
theorem saturation012035Slope_height_intercept (N : NF29 x)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1) :
    let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let K := N.t*(N.h0-1)+p
    let X := (1-N.t)*(-N.a0)-N.s*N.b0
    let F := N.s*N.b0-N.t*N.a0
    let r := fourth0143UpperSlope N
    K-r*X = (K+r*F)*(1-N.h0) := by
  intro p K X F r
  let Q := N.s*r-(1-N.s)
  let A := (1-N.t)*r-N.t
  let S := N.s+N.t-1
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  have hdir : N.a0*A+(N.b0+N.h0-1)*Q = 0 := by
    dsimp only [A,Q,r,NF29.D035_sp] at h035 ⊢
    linear_combination -h035
  have hA : r*D = S*N.h0 := by
    change r*D = _ at h035
    dsimp only [p,S,NF29.P0_sp] at htie ⊢
    linear_combination h035+htie
  have hF : F = K+N.b0 := by
    dsimp only [F,K,p,NF29.P0_sp]
    ring
  have hD : N.t*D = S*(1-N.b0-N.t*N.h0) := by
    dsimp only [D,S,NF29.D035_sp,p,NF29.P0_sp] at htie ⊢
    linear_combination (1-N.t)*htie
  have hDS : N.t*D = S*(N.s-F) := by
    rw [hD,hF]
    have heq : N.s-(K+N.b0) = 1-N.b0-N.t*N.h0 := by
      dsimp only [K]
      change p = S at htie
      rw [htie]
      dsimp only [S]
      ring
    rw [heq]
  have hsr : Q = K+r*F := by
    apply mul_right_cancel₀ (sub_pos.mpr N.hst).ne'
    change Q*S = (K+r*F)*S
    have hts : N.t*N.h0-(1-N.s) = K := by
      dsimp only [K]
      change p = S at htie
      rw [htie]
      dsimp only [S]
      ring
    dsimp only [Q]
    linear_combination N.t*hA-r*hDS+S*hts
  rw [←hsr]
  dsimp only [K,X,p,NF29.P0_sp]
  dsimp only [A,Q] at hdir ⊢
  linear_combination hdir

/-- If the far comparison can hold on a normalized vertex-2 ray,
the affine coefficient is positive and the height exceeds its
explicit threshold. -/
theorem saturationLimitJoint_far_height_iff
    {height rate intercept : ℝ} (hh : 0 < height) (hi : 0 < intercept) :
    0 ≤ height*rate-intercept ↔ 0 < rate ∧ intercept/rate ≤ height := by
  constructor
  · intro h
    have hr : 0 < rate := pos_of_mul_pos_right
      (hi.trans_le (sub_nonneg.mp h)) hh.le
    exact ⟨hr,(div_le_iff₀ hr).2 (sub_nonneg.mp h)⟩
  · rintro ⟨hr,hm⟩
    exact sub_nonneg.mpr ((div_le_iff₀ hr).1 hm)

/-- On a fixed normalized ray, the far threshold must precede
the larger of the chart and base thresholds. The base inequality is
strict because its tie is already covered. The two alternatives are
the denominator-cleared comparisons. -/
theorem saturation_far_height_max_iff {I C L f z b : ℝ}
    (hI : 0 < I) (hC : 0 < C) (hL : 0 < L) (hz : 0 < z) (hb : 0 < b) :
    (∀ h : ℝ, C ≤ h*z → L < h*b → I ≤ h*f) ↔
      I*z ≤ C*f ∨ I*b ≤ L*f := by
  constructor
  · intro h
    by_contra! hbad
    let a := max (C/z) (L/b)
    have ha0 : 0 < a := (div_pos hC hz).trans_le (le_max_left _ _)
    have hCa : C ≤ a*z := (div_le_iff₀ hz).mp (le_max_left _ _)
    have hLa : L ≤ a*b := (div_le_iff₀ hb).mp (le_max_right _ _)
    have haf : a*f < I := by
      rcases le_total (C/z) (L/b) with hle | hle
      · change max (C/z) (L/b)*f < I
        rw [max_eq_right hle]
        apply lt_of_mul_lt_mul_right _ hb.le
        rw [mul_right_comm,div_mul_cancel₀ _ hb.ne']
        exact hbad.2
      · change max (C/z) (L/b)*f < I
        rw [max_eq_left hle]
        apply lt_of_mul_lt_mul_right _ hz.le
        rw [mul_right_comm,div_mul_cancel₀ _ hz.ne']
        exact hbad.1
    by_cases hf : 0 < f
    · have hright : a < I/f := (lt_div_iff₀ hf).2 haf
      obtain ⟨k,hak,hk⟩ := exists_between hright
      have hCk := hCa.trans (mul_lt_mul_of_pos_right hak hz).le
      have hLk := hLa.trans_lt (mul_lt_mul_of_pos_right hak hb)
      exact (not_le_of_gt ((lt_div_iff₀ hf).1 hk)) (h k hCk hLk)
    · let k := a+1
      have hak : a < k := lt_add_one a
      have hCk := hCa.trans (mul_lt_mul_of_pos_right hak hz).le
      have hLk := hLa.trans_lt (mul_lt_mul_of_pos_right hak hb)
      have hk0 : 0 ≤ k := (ha0.trans hak).le
      exact (not_le_of_gt ((mul_nonpos_of_nonneg_of_nonpos hk0 (le_of_not_gt hf)).trans_lt hI))
        (h k hCk hLk)
  · rintro (hc | hl) h hch hbh
    · have hf : 0 < f := pos_of_mul_pos_right ((mul_pos hI hz).trans_le hc) hC.le
      have hh := mul_le_mul_of_nonneg_right hch hf.le
      apply le_of_mul_le_mul_right _ hz
      nlinarith only [hc,hh]
    · have hf : 0 < f := pos_of_mul_pos_right ((mul_pos hI hb).trans_le hl) hL.le
      have hh := mul_lt_mul_of_pos_right hbh hf
      apply le_of_mul_le_mul_right _ hb
      nlinarith only [hl,hh]

/-- A nonpositive 124 coefficient proves the shared zero-end
test on the double tie. -/
theorem saturationLimitJoint_zero_of_124_nonpos (N : NF29 x)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (hb : 0 < N.b0) (h124 : N.b2+N.t*N.h2 ≤ 0) :
    let S := N.s+N.t-1
    0 < S*(NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t-S)+
      N.D234*(S-NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t) := by
  intro S
  have hid := saturationLimitJoint_zero_shape_identity N htie
  dsimp only at hid
  apply pos_of_mul_pos_right _ N.ht.le
  change 0 < N.t*(S*(NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t-S)+
    N.D234*(S-NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t))
  rw [hid]
  have hS : 0 < S := sub_pos.mpr N.hst
  exact mul_pos hS (sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hS.le
    (by linarith only [h124])).trans_lt (mul_pos N.d234 (add_pos (mul_pos N.ht N.hh0) hb))))

/-- The limiting ray's 20 gap on the 01 upper length cap. -/
noncomputable def saturationLimit20On01 (N : NF29 x) (v e : ℝ) : ℝ :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let W := -d+fourth0143UpperSlope N*e
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let C := (-(N.s+N.t-1)*N.h0*e+(D-N.s)*W)/(N.t-p)
  let z := saturationRayDepth N e W C ![0,-1,-v]
  z 0-z 2

/-- The coincident facings eliminate the mixed shape coefficients
from both affine length bounds on the double tie. -/
theorem saturation_double_tie_length_lines (N : NF29 x) (e : ℝ)
    (hs : N.s < 1)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1) :
    let S := N.s+N.t-1
    let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
    let r := fourth0143UpperSlope N
    let W := -d+r*e
    (S*(N.h0-1)*e-D*W)/p = D*d/S-e ∧
      (-S*N.h0*e+(D-N.s)*W)/(N.t-p) = ((N.s-D)*d-N.s*r*e)/(1-N.s) := by
  intro S p D d r W
  change p = S at htie
  have hS : 0 < S := sub_pos.mpr N.hst
  have hA : r*D = S*N.h0 := by
    change r*D = _ at h035
    dsimp only [p,S,NF29.P0_sp] at htie ⊢
    linear_combination h035+htie
  have htS : N.t-S = 1-N.s := by dsimp only [S]; ring
  constructor
  · rw [htie]
    apply (div_eq_iff hS.ne').2
    simp only [sub_mul,div_mul_cancel₀ _ hS.ne']
    dsimp only [W]
    linear_combination -e*hA
  · rw [htie,htS]
    congr 1
    dsimp only [W]
    linear_combination e*hA

/-- Away from the Schur floor, the double-tie metric domain
lies in a triangle. Its two affine length bounds meet at E. -/
theorem saturation_double_tie_triangle_width (N : NF29 x) (e : ℝ)
    (hs : N.s < 1)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1) :
    let S := N.s+N.t-1
    let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
    let K := N.t*(N.h0-1)+p
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
    let r := fourth0143UpperSlope N
    let F := N.s*N.b0-N.t*N.a0
    (1-N.s)*(((N.s-D)*d-N.s*r*e)/(1-N.s)-(D*d/S-e)) =
      F*d-(K+r*F)*e := by
  intro S p D K d r F
  change p = S at htie
  have hA : r*D = S*N.h0 := by
    change r*D = _ at h035
    dsimp only [p,S,NF29.P0_sp] at htie ⊢
    linear_combination h035+htie
  have hF : F = K+N.b0 := by
    dsimp only [F,K,p,NF29.P0_sp]
    ring
  have hD : N.t*D = S*(1-N.b0-N.t*N.h0) := by
    dsimp only [D,S,NF29.D035_sp,p,NF29.P0_sp] at htie ⊢
    linear_combination (1-N.t)*htie
  have hDS : N.t*D = S*(N.s-F) := by
    rw [hD,hF]
    have heq : N.s-(K+N.b0) = 1-N.b0-N.t*N.h0 := by
      dsimp only [K]
      rw [htie]
      dsimp only [S]
      ring
    rw [heq]
  have hS : 0 < S := sub_pos.mpr N.hst
  have hsr : N.s*r-(1-N.s) = K+r*F := by
    apply mul_right_cancel₀ hS.ne'
    have hts : N.t*N.h0-(1-N.s) = K := by
      dsimp only [K]
      rw [htie]
      dsimp only [S]
      ring
    linear_combination N.t*hA-r*hDS+S*hts
  have hu : 0 < 1-N.s := sub_pos.mpr hs
  have hc : (1-N.s)*(D*d/S) = (N.s-D)*d-F*d := by
    apply mul_right_cancel₀ hS.ne'
    rw [mul_assoc,div_mul_cancel₀ _ hS.ne']
    dsimp only [S] at hDS ⊢
    linear_combination d*hDS
  rw [mul_sub,mul_comm (1-N.s) (((N.s-D)*d-N.s*r*e)/(1-N.s)),
    div_mul_cancel₀ _ hu.ne',mul_sub,hc]
  linear_combination -e*hsr

/-- Axial saturation on the double tie fixes a line of normalized
vertex-2 directions. The coefficient of the lateral coordinate is
strictly positive, so the line can be solved without a sign split. -/
theorem saturation_vertex2_direction_line (N : NF29 x)
    (hb : 0 < N.b0) (hh : 1 < N.h2) (hh0 : 1 < N.h0)
    (hs : N.s < 1) (hr : 0 < fourth0143UpperSlope N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1) :
    let S := N.s+N.t-1
    let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let K := N.t*(N.h0-1)+p
    let F := N.s*N.b0-N.t*N.a0
    let r := fourth0143UpperSlope N
    let Q := K+r*F
    let η := N.h2-1
    let a := (1-N.a2-N.h2)/η
    let b := N.b2/η
    let A := K*r*(N.b0+N.t*(N.h0-1))+F*N.t*(N.h0-1)
    let B := K*Q+N.b0*(N.h0-1)*(1-N.s)
    0 < A ∧ 0 < B ∧ B*b = A*a-S*(K*r+F) := by
  intro S p K F r Q η a b A B
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let L := (1-N.s)*N.dG4-N.t*N.dG
  have hη := sub_pos.mpr hh
  have ha : a*η = 1-N.a2-N.h2 := div_mul_cancel₀ _ hη.ne'
  have hbη : b*η = N.b2 := div_mul_cancel₀ _ hη.ne'
  have hd023 : 0 < N.D023 := N.d023
  have hK : 0 < K := add_pos (mul_pos N.ht (sub_pos.mpr hh0)) (fourth0143_P0_pos N hb)
  have hF : 0 < F := sub_pos.mpr
    ((mul_neg_of_pos_of_neg N.ht N.ha0).trans (mul_pos N.hs hb))
  have hQ : 0 < Q := add_pos hK (mul_pos hr hF)
  have hA : 0 < A := add_pos (mul_pos (mul_pos hK hr)
    (add_pos hb (mul_pos N.ht (sub_pos.mpr hh0))))
    (mul_pos (mul_pos hF N.ht) (sub_pos.mpr hh0))
  have hB : 0 < B := add_pos (mul_pos hK hQ)
    (mul_pos (mul_pos hb (sub_pos.mpr hh0)) (sub_pos.mpr hs))
  refine ⟨hA,hB,?_⟩
  have hFdef : F = K+N.b0 := by
    dsimp only [F,K,p,NF29.P0_sp]
    ring
  have hsat : K*r*N.D023 = F*L := by
    change K*(r-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0 at he
    rw [fourth0143LowerSlope_shape] at he
    change K*(r-L/N.D023) = (L/N.D023)*N.b0 at he
    have hL : (L/N.D023)*N.D023 = L := div_mul_cancel₀ _ hd023.ne'
    linear_combination N.D023*he+(K+N.b0)*hL-L*hFdef
  have hDbar : N.D023 =
      ((N.a0+N.s*(N.h0-1))*b+(N.b0+N.t*(N.h0-1))*a-S)*η := by
    dsimp only [NF29.D023,NF29.D02,NF29.dG,NF29.dG4]
    have h2 : N.h2 = 1+η := by dsimp only [η]; ring
    change p = S at htie
    dsimp only [p,NF29.P0_sp] at htie
    linear_combination -(N.a0+N.s*(N.h0-1))*hbη-
      (N.b0+N.t*(N.h0-1))*ha+(N.b0+N.t*(N.h0-1)-F)*h2-η*htie
  have hLbar : L = ((N.h0-1)*((1-N.s)*b-N.t*a)+S)*η := by
    dsimp only [L,NF29.dG,NF29.dG4]
    have h2 : N.h2 = 1+η := by dsimp only [η]; ring
    change p = S at htie
    dsimp only [p,NF29.P0_sp] at htie
    linear_combination -(N.h0-1)*((1-N.s)*hbη-N.t*ha)-
      ((1-N.s)*N.b0+N.t*N.a0+N.t*(N.h0-1))*h2+η*htie
  have hdir : r*(N.a0+N.s*N.h0) = (1-N.s)*N.h0 := by
    have h0 : S*(N.a0+N.s*N.h0) = (1-N.s)*D := by
      dsimp only [S,D,NF29.D035_sp]
      dsimp only [NF29.P0_sp] at htie
      linear_combination -N.s*htie
    have hd : r*D = S*N.h0 := by
      change r*D = _ at h035
      dsimp only [S,NF29.P0_sp] at htie ⊢
      linear_combination h035+htie
    apply mul_right_cancel₀ (sub_pos.mpr N.hst).ne'
    change _*S = _*S
    linear_combination r*h0+(1-N.s)*hd
  have hQ' : Q = N.s*r-(1-N.s) := by
    have he := saturation_double_tie_triangle_width N 1 hs h035 htie
    -- Compare the widths at 0 and 1 to read off the coupling coefficient.
    have h0 := saturation_double_tie_triangle_width N 0 hs h035 htie
    have h01 : (1-N.s)*(((N.s-D)*(((1-N.t)*(-N.a0)-N.s*N.b0)/K)-N.s*r)/(1-N.s)-
        (D*(((1-N.t)*(-N.a0)-N.s*N.b0)/K)/S-1)) =
        F*(((1-N.t)*(-N.a0)-N.s*N.b0)/K)-Q := by
      simpa only [mul_one] using he
    have h00 : (1-N.s)*(((N.s-D)*(((1-N.t)*(-N.a0)-N.s*N.b0)/K))/(1-N.s)-
        D*(((1-N.t)*(-N.a0)-N.s*N.b0)/K)/S) =
        F*(((1-N.t)*(-N.a0)-N.s*N.b0)/K) := by
      simpa only [mul_zero,sub_zero] using h0
    have hcancel := sub_pos.mpr hs
    simp only [mul_sub,mul_div_cancel₀ _ hcancel.ne'] at h01 h00
    linear_combination h01-h00
  rw [hDbar,hLbar] at hsat
  apply mul_right_cancel₀ hη.ne'
  dsimp only [A,B]
  linear_combination -hsat+K*b*η*hdir+K*b*η*hQ'-
    b*(N.h0-1)*(1-N.s)*η*hFdef

/-- The strict upper height bound strengthens the normalized
124 cutoff, even when the 124 coefficient is zero. -/
theorem saturation_vertex2_lateral_ceiling (N : NF29 x)
    (hh : 1 < N.h2) (hh20 : N.h2 < N.h0) (h124 : N.b2+N.t*N.h2 ≤ 0) :
    N.b2/(N.h2-1) < -(N.t*N.h0)/(N.h0-1) := by
  have hh0 := hh.trans hh20
  have h₁ : N.b2*(N.h0-1) ≤ -(N.t*N.h2)*(N.h0-1) :=
    mul_le_mul_of_nonneg_right (by linarith only [h124]) (sub_nonneg.mpr hh0.le)
  have h₂ : -(N.t*N.h2)*(N.h0-1) < -(N.t*N.h0)*(N.h2-1) := by
    nlinarith only [mul_pos N.ht (sub_pos.mpr hh20)]
  exact (div_lt_div_iff₀ (sub_pos.mpr hh) (sub_pos.mpr hh0)).2 (h₁.trans_lt h₂)

/-- The normalized direction lies below the endpoint obtained
from the 124 cutoff at maximal vertex-2 height. -/
theorem saturation_vertex2_direction_ceiling (N : NF29 x)
    (hb : 0 < N.b0) (hh : 1 < N.h2) (hh20 : N.h2 < N.h0)
    (hs : N.s < 1) (hr : 0 < fourth0143UpperSlope N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (h124 : N.b2+N.t*N.h2 ≤ 0) :
    let S := N.s+N.t-1
    let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let K := N.t*(N.h0-1)+p
    let F := N.s*N.b0-N.t*N.a0
    let r := fourth0143UpperSlope N
    let Q := K+r*F
    let A := K*r*(N.b0+N.t*(N.h0-1))+F*N.t*(N.h0-1)
    let B := K*Q+N.b0*(N.h0-1)*(1-N.s)
    (1-N.a2-N.h2)/(N.h2-1) < (S*(K*r+F)-B*(N.t*N.h0/(N.h0-1)))/A := by
  intro S p K F r Q A B
  obtain ⟨hA,hB,hline⟩ := saturation_vertex2_direction_line N hb hh (hh.trans hh20)
    hs hr he h035 htie
  have hB' : 0 < B := hB
  have hA' : 0 < A := hA
  have hbound := mul_lt_mul_of_pos_left (saturation_vertex2_lateral_ceiling N hh hh20 h124) hB'
  change B*(N.b2/(N.h2-1)) =
    A*((1-N.a2-N.h2)/(N.h2-1))-S*(K*r+F) at hline
  apply (lt_div_iff₀ hA').2
  rw [neg_div] at hbound
  linarith only [hline,hbound]

open Chamber234Cert in
/-- The 20 gap on the 01 cap is affine in coupling. At the
015 limiting slope its rate has the same sign as the
edge-01 shape comparison. -/
theorem saturationLimit20On01_015_slope (N : NF29 x) (e : ℝ)
    (hs : N.s < 1)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1) :
    let v := (1-N.s)/N.s
    let S := N.s+N.t-1
    saturationLimit20On01 N v e-saturationLimit20On01 N v 0 =
      e*v*(fourth0143UpperSlope N*NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t-S*N.h2) := by
  intro v S
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let r := fourth0143UpperSlope N
  let W (u : ℝ) := -d+r*u
  let U (u : ℝ) := ((N.s-D)*d-N.s*r*u)/(1-N.s)
  let z (u : ℝ) := saturationRayDepth N u (W u) (U u) ![0,-1,-v]
  have hu (u : ℝ) : saturationLimit20On01 N v u = z u 0-z u 2 := by
    have he := (saturation_double_tie_length_lines N u hs h035 htie).2
    simp only [saturationLimit20On01]
    rw [he]
  have hA : r*D = S*N.h0 := by
    change r*D = _ at h035
    dsimp only [S,NF29.P0_sp] at htie ⊢
    linear_combination h035+htie
  have hU : (U e-U 0)*v = -r*e := by
    have hv : v/(1-N.s) = 1/N.s := by
      dsimp only [v]
      field_simp [N.hs.ne',(sub_pos.mpr hs).ne']
    calc
      _ = v/(1-N.s)*(-N.s*r*e) := by dsimp only [U]; ring
      _ = _ := by rw [hv]; field_simp [N.hs.ne']
  rw [hu,hu]
  have he : z e 0-z e 2-(z 0 0-z 0 2) =
      S*(N.h0-N.h2)*e*v+(D-NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t)*(-r*e*v)+
        (p-N.D234)*(-r*e-(U e-U 0)*v) := by
    norm_num [z,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,
      NF29.S_sp,S,D,p,W,r]
    ring
  rw [he,hU,sub_self,mul_zero,add_zero]
  linear_combination -e*v*hA

open Chamber234Cert in
/-- The cap gap's coupling rate on the double tie. The first term is
the rate at the 015 slope. The second records the change of slope
needed to keep the 234 facing. -/
theorem saturationLimit20On01_double_tie_rate (N : NF29 x) (v e : ℝ)
    (hs : N.s < 1)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1) :
    let S := N.s+N.t-1
    let r := fourth0143UpperSlope N
    let P := NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t
    (1-N.s)*(saturationLimit20On01 N v e-saturationLimit20On01 N v 0) =
      e*((1-N.s)*v*(r*P-S*N.h2)+(S-N.D234)*r*(N.s*v-(1-N.s))) := by
  intro S r P
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let W (u : ℝ) := -d+r*u
  let U (u : ℝ) := ((N.s-D)*d-N.s*r*u)/(1-N.s)
  let z (u : ℝ) := saturationRayDepth N u (W u) (U u) ![0,-1,-v]
  have hu (u : ℝ) : saturationLimit20On01 N v u = z u 0-z u 2 := by
    have he := (saturation_double_tie_length_lines N u hs h035 htie).2
    simp only [saturationLimit20On01]
    rw [he]
  have hA : r*D = S*N.h0 := by
    change r*D = _ at h035
    dsimp only [p,S,NF29.P0_sp] at htie ⊢
    linear_combination h035+htie
  have he : z e 0-z e 2-(z 0 0-z 0 2) =
      S*(N.h0-N.h2)*e*v+(D-P)*(-r*e*v)+
        (S-N.D234)*(-r*e-(U e-U 0)*v) := by
    norm_num [z,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,
      NF29.S_sp,S,D,P,p,W,r,htie]
    ring
  rw [hu,hu,he]
  have hU : (1-N.s)*(U e-U 0) = -N.s*r*e := by
    dsimp only [U]
    simp only [mul_sub,mul_div_cancel₀ _ (sub_pos.mpr hs).ne']
    ring
  linear_combination -v*(S-N.D234)*hU-e*v*(1-N.s)*hA

/-- In the crossing determinant the positive coupling cap factors out.
The remaining expression only needs the gaps and rates at zero. -/
theorem saturationLimit_crossing_rate (N : NF29 x) (vj vg e : ℝ)
    (hs : N.s < 1)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1) :
    let S := N.s+N.t-1
    let r := fourth0143UpperSlope N
    let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
    let P := NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t
    let T := N.D234
    let j := vj*(S*(T*N.h0-S*N.h2)-r*(T*(D-S)+S*(S-P)))
    let g := (1-N.s)*vg*(r*P-S*N.h2)+(S-T)*r*(N.s*vg-(1-N.s))
    (1-N.s)*(saturationLimitJointGap N vj 0*saturationLimit20On01 N vg e-
      saturationLimit20On01 N vg 0*saturationLimitJointGap N vj e) =
      e*(saturationLimitJointGap N vj 0*g-(1-N.s)*saturationLimit20On01 N vg 0*j) := by
  intro S r D P T j g
  have hj : saturationLimitJointGap N vj e-saturationLimitJointGap N vj 0 = e*j := by
    dsimp only [saturationLimitJointGap,j,S,r,D,P,T]
    ring
  have hg : (1-N.s)*(saturationLimit20On01 N vg e-saturationLimit20On01 N vg 0) =
      e*g := saturationLimit20On01_double_tie_rate N vg e hs h035 htie
  linear_combination saturationLimitJointGap N vj 0*hg-
    (1-N.s)*saturationLimit20On01 N vg 0*hj

/-- The 40 depth gap on the 01 upper length cap. -/
noncomputable def saturationLimit40On01 (N : NF29 x) (v e : ℝ) : ℝ :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let W := -d+fourth0143UpperSlope N*e
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let C := (-(N.s+N.t-1)*N.h0*e+(D-N.s)*W)/(N.t-p)
  let z := saturationRayDepth N e W C ![0,-1,-v]
  z 0-z 4

open Chamber234Cert in
/-- The joint gap is the cap-20 gap scaled by S, minus the
cap-40 gap scaled by S-D234. Only the first term contains vertex 2. -/
theorem saturationLimit_joint_cap40 (N : NF29 x) (v e : ℝ)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1) :
    let S := N.s+N.t-1
    S*saturationLimit20On01 N v e-saturationLimitJointGap N v e =
      (S-N.D234)*saturationLimit40On01 N v e := by
  intro S
  norm_num [saturationLimit20On01,saturationLimit40On01,saturationLimitJointGap,
    saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,NF29.S_sp,S,htie]
  ring

/-- On one ray the crossing sign is the comparison between the
joint gap and the 40 gap. Vertex 2 enters only through the joint gap. -/
theorem saturationLimit_crossing_cap40 (N : NF29 x) (v e : ℝ)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1) :
    let S := N.s+N.t-1
    S*(saturationLimitJointGap N v 0*saturationLimit20On01 N v e-
      saturationLimit20On01 N v 0*saturationLimitJointGap N v e) =
      (S-N.D234)*(saturationLimitJointGap N v 0*saturationLimit40On01 N v e-
        saturationLimit40On01 N v 0*saturationLimitJointGap N v e) := by
  have h0 := saturationLimit_joint_cap40 N v 0 htie
  have he := saturationLimit_joint_cap40 N v e htie
  linear_combination saturationLimitJointGap N v 0*he-saturationLimitJointGap N v e*h0

open Chamber234Cert in
/-- The cap-40 rate depends only on the 0-side shape and the
chosen limiting ray. -/
theorem saturationLimit40On01_rate (N : NF29 x) (v e : ℝ)
    (hs : N.s < 1)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1) :
    (1-N.s)*(saturationLimit40On01 N v e-saturationLimit40On01 N v 0) =
      e*(N.s+N.t-1)*fourth0143UpperSlope N*(v-(1-N.s)) := by
  let S := N.s+N.t-1
  let r := fourth0143UpperSlope N
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  have hA : r*D = S*N.h0 := by
    change r*D = _ at h035
    dsimp only [S,NF29.P0_sp] at htie ⊢
    linear_combination h035+htie
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let W (u : ℝ) := -d+r*u
  let U (u : ℝ) := ((N.s-D)*d-N.s*r*u)/(1-N.s)
  let z (u : ℝ) := saturationRayDepth N u (W u) (U u) ![0,-1,-v]
  have hcap (u : ℝ) : saturationLimit40On01 N v u = z u 0-z u 4 := by
    have he := (saturation_double_tie_length_lines N u hs h035 htie).2
    simp only [saturationLimit40On01]
    rw [he]
  have he : z e 0-z e 4-(z 0 0-z 0 4) =
      S*N.h0*e*v+(D-S)*(-r*e*v)+S*(-r*e-(U e-U 0)*v) := by
    norm_num [z,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,
      NF29.S_sp,S,D,p,W,r,htie]
    ring
  rw [hcap,hcap,he]
  have hU : (1-N.s)*(U e-U 0) = -N.s*r*e := by
    dsimp only [U]
    simp only [mul_sub,mul_div_cancel₀ _ (sub_pos.mpr hs).ne']
    ring
  change _ = e*S*r*(v-(1-N.s))
  linear_combination -v*S*hU-e*v*(1-N.s)*hA

open Chamber234Cert in
/-- The cap-40 intercept on the double tie only uses the 0-side
shape. Write it with the denominator cleared for the root test. -/
theorem saturationLimit40On01_zero (N : NF29 x) (v : ℝ)
    (hs : N.s < 1)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1) :
    let S := N.s+N.t-1
    let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/
      (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (1-N.s)*saturationLimit40On01 N v 0 =
      (1-N.s)*(S-D+S*d)-S*d*v*(N.b0+N.t*N.h0) := by
  intro S D d
  have hD : N.t*D = S*(1-N.b0-N.t*N.h0) := by
    dsimp only [D,S,NF29.D035_sp,NF29.P0_sp] at htie ⊢
    linear_combination (1-N.t)*htie
  let U := (N.s-D)*d/(1-N.s)
  have hU : (1-N.s)*U = (N.s-D)*d :=
    mul_div_cancel₀ _ (sub_pos.mpr hs).ne'
  have hz : saturationLimit40On01 N v 0 =
      (D-S)*(-1+d*v)+S*(d-U*v) := by
    have he := (saturation_double_tie_length_lines N 0 hs h035 htie).2
    simp only [saturationLimit40On01]
    rw [he]
    norm_num [saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,
      NF29.S_sp,S,D,d,htie,U]
    ring
  rw [hz]
  dsimp only [S] at hD ⊢
  linear_combination d*v*hD-(N.s+N.t-1)*v*hU

/-- The cap-40 gap strictly increases along every admissible
coupling interval. Hence it can change sign at most once. -/
theorem saturationLimit40On01_strictMono (N : NF29 x) (v : ℝ)
    (hs : N.s < 1) (hr : 0 < fourth0143UpperSlope N)
    (hv : 1-N.s ≤ N.s*v)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1) :
    StrictMono (saturationLimit40On01 N v) := by
  have hv0 : 0 < v := pos_of_mul_pos_right ((sub_pos.mpr hs).trans_le hv) N.hs.le
  have hvs : 1-N.s < v := hv.trans_lt (by simpa using mul_lt_mul_of_pos_right hs hv0)
  intro a b hab
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr hs.le)
  have ha := saturationLimit40On01_rate N v a hs h035 htie
  have hb := saturationLimit40On01_rate N v b hs h035 htie
  have he : (1-N.s)*(saturationLimit40On01 N v b-saturationLimit40On01 N v a) =
      (b-a)*(N.s+N.t-1)*fourth0143UpperSlope N*(v-(1-N.s)) := by
    linear_combination hb-ha
  rw [he]
  exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr N.hst)) hr) (sub_pos.mpr hvs)

/-- A common convex weight certifies overlap of the joint gap
and the 01-cap comparison. -/
def SaturationLimitUpperOverlap (N : NF29 x) (v : ℝ) : Prop :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let F := N.s*N.b0-N.t*N.a0
  let E := F*d/(K+fourth0143UpperSlope N*F)
  ∃ w ∈ Set.Icc (0:ℝ) 1,
    0 < w*saturationLimitJointGap N v 0+(1-w)*saturationLimit20On01 N v 0 ∧
    0 < w*saturationLimitJointGap N v E+(1-w)*saturationLimit20On01 N v E

/-- The crossing determinant checks strict overlap with opposite
successful endpoints. -/
theorem saturationLimitUpperOverlap_of_crossing (N : NF29 x) (v : ℝ)
    (hg : let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let K := N.t*(N.h0-1)+p
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
      let F := N.s*N.b0-N.t*N.a0
      let E := F*d/(K+fourth0143UpperSlope N*F)
      0 < saturationLimitJointGap N v 0 ∧ 0 < saturationLimit20On01 N v E ∧
        saturationLimit20On01 N v 0*saturationLimitJointGap N v E <
          saturationLimitJointGap N v 0*saturationLimit20On01 N v E) :
    SaturationLimitUpperOverlap N v := by
  obtain ⟨ha,hd,hm⟩ := hg
  exact saturation_weight_of_crossing _ _ _ _ ha hd hm

/-- The sign of the cap-40 determinant suffices for a same-ray
handoff between the joint gap and the cap-20 gap. -/
theorem saturationLimitUpperOverlap_of_cap40_crossing (N : NF29 x) (v : ℝ)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (hT : N.D234 < N.s+N.t-1)
    (hg : let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let K := N.t*(N.h0-1)+p
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
      let F := N.s*N.b0-N.t*N.a0
      let E := F*d/(K+fourth0143UpperSlope N*F)
      0 < saturationLimitJointGap N v 0 ∧ 0 < saturationLimit20On01 N v E ∧
        saturationLimit40On01 N v 0*saturationLimitJointGap N v E <
          saturationLimitJointGap N v 0*saturationLimit40On01 N v E) :
    SaturationLimitUpperOverlap N v := by
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let F := N.s*N.b0-N.t*N.a0
  let E := F*d/(K+fourth0143UpperSlope N*F)
  let S := N.s+N.t-1
  obtain ⟨h0,hE,hcross⟩ := hg
  apply saturationLimitUpperOverlap_of_crossing N v
  refine ⟨h0,hE,?_⟩
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr N.hst.le)
  change 0 < S*(saturationLimitJointGap N v 0*saturationLimit20On01 N v E-
    saturationLimit20On01 N v 0*saturationLimitJointGap N v E)
  have h := saturationLimit_crossing_cap40 N v E htie
  change S*_ = _ at h
  rw [h]
  exact mul_pos (sub_pos.mpr hT) (sub_pos.mpr hcross)

/-- With a positive cap-40 rate, it suffices that the joint gap
is still positive when 40 ties. This test does not need the 40
gap at the far coupling cap. -/
theorem saturationLimitUpperOverlap_of_cap40_root (N : NF29 x) (v : ℝ)
    (hs : N.s < 1) (hr : 0 < fourth0143UpperSlope N) (hv : 1-N.s ≤ N.s*v)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (hT : N.D234 < N.s+N.t-1)
    (hg : let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let K := N.t*(N.h0-1)+p
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
      let F := N.s*N.b0-N.t*N.a0
      let E := F*d/(K+fourth0143UpperSlope N*F)
      let A := (N.s+N.t-1)*fourth0143UpperSlope N*(v-(1-N.s))
      let u := -(1-N.s)*saturationLimit40On01 N v 0/A
      0 < E ∧ 0 < saturationLimitJointGap N v 0 ∧ 0 < saturationLimit20On01 N v E ∧
        0 < saturationLimitJointGap N v u) : SaturationLimitUpperOverlap N v := by
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let F := N.s*N.b0-N.t*N.a0
  let E := F*d/(K+fourth0143UpperSlope N*F)
  let A := (N.s+N.t-1)*fourth0143UpperSlope N*(v-(1-N.s))
  let J := saturationLimitJointGap N v
  let G := saturationLimit40On01 N v
  let u := -(1-N.s)*G 0/A
  obtain ⟨hE,hJ,h20,hu⟩ := hg
  change 0 < E at hE
  change 0 < J u at hu
  have hmono := saturationLimit40On01_strictMono N v hs hr hv h035 htie
  have hA : 0 < A := by
    have h : (1-N.s)*(G 1-G 0) = A := by
      simpa only [G,A,one_mul] using saturationLimit40On01_rate N v 1 hs h035 htie
    exact h ▸ mul_pos (sub_pos.mpr hs) (sub_pos.mpr (hmono zero_lt_one))
  have huA : u*A = -(1-N.s)*G 0 := div_mul_cancel₀ _ hA.ne'
  have hGE : (1-N.s)*(G E-G 0) = E*A := by
    simpa only [G,A,mul_assoc] using saturationLimit40On01_rate N v E hs h035 htie
  have hJaff : E*(J u-J 0) = u*(J E-J 0) := by
    dsimp only [J,saturationLimitJointGap]
    ring
  have hdet : (1-N.s)*(J 0*G E-G 0*J E) = E*A*J u := by
    linear_combination J 0*hGE-A*hJaff-(J E-J 0)*huA
  apply saturationLimitUpperOverlap_of_cap40_crossing N v htie hT
  refine ⟨hJ,h20,?_⟩
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr hs.le)
  change 0 < (1-N.s)*(J 0*G E-G 0*J E)
  rw [hdet]
  exact mul_pos (mul_pos hE hA) hu

/-- Two admissible limiting rays may share the two comparisons.
The far coupling cap is outside the actual metric domain. -/
def SaturationLimitUpperTwoRays (N : NF29 x) (vj vg : ℝ) : Prop :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let F := N.s*N.b0-N.t*N.a0
  let E := F*d/(K+fourth0143UpperSlope N*F)
  ∃ w ∈ Set.Icc (0:ℝ) 1,
    0 < w*saturationLimitJointGap N vj 0+(1-w)*saturationLimit20On01 N vg 0 ∧
    0 ≤ w*saturationLimitJointGap N vj E+(1-w)*saturationLimit20On01 N vg E

/-- The crossing determinant can use the joint gap and the cap gap
from different admissible rays. -/
theorem saturationLimitUpperTwoRays_of_crossing (N : NF29 x) (vj vg : ℝ)
    (hg : let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let K := N.t*(N.h0-1)+p
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
      let F := N.s*N.b0-N.t*N.a0
      let E := F*d/(K+fourth0143UpperSlope N*F)
      0 < saturationLimitJointGap N vj 0 ∧ 0 < saturationLimit20On01 N vg E ∧
        saturationLimit20On01 N vg 0*saturationLimitJointGap N vj E <
          saturationLimitJointGap N vj 0*saturationLimit20On01 N vg E) :
    SaturationLimitUpperTwoRays N vj vg := by
  obtain ⟨ha,hd,hm⟩ := hg
  obtain ⟨w,hw,h0,hE⟩ := saturation_weight_of_crossing _ _ _ _ ha hd hm
  exact ⟨w,hw,h0,hE.le⟩

/-- For a positive coupling cap, the crossing determinant may be
checked at unit coupling. The far-end gap still checks that the
second ray reaches the domain before the handoff is needed. -/
theorem saturationLimitUpperTwoRays_of_unit_crossing (N : NF29 x) (vj vg : ℝ)
    (hs : N.s < 1)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (hg : let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let K := N.t*(N.h0-1)+p
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
      let F := N.s*N.b0-N.t*N.a0
      let E := F*d/(K+fourth0143UpperSlope N*F)
      0 < E ∧ 0 < saturationLimitJointGap N vj 0 ∧ 0 < saturationLimit20On01 N vg E ∧
        saturationLimit20On01 N vg 0*saturationLimitJointGap N vj 1 <
          saturationLimitJointGap N vj 0*saturationLimit20On01 N vg 1) :
    SaturationLimitUpperTwoRays N vj vg := by
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let F := N.s*N.b0-N.t*N.a0
  let E := F*d/(K+fourth0143UpperSlope N*F)
  obtain ⟨hE,ha,hd,hh⟩ := hg
  change 0 < E at hE
  let det (e : ℝ) := saturationLimitJointGap N vj 0*saturationLimit20On01 N vg e-
    saturationLimit20On01 N vg 0*saturationLimitJointGap N vj e
  have h1 := saturationLimit_crossing_rate N vj vg 1 hs h035 htie
  have h2 := saturationLimit_crossing_rate N vj vg E hs h035 htie
  have hdet : (1-N.s)*det E = E*((1-N.s)*det 1) := by
    dsimp only [det]
    linear_combination h2-E*h1
  have hpos : 0 < det E := by
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr hs.le)
    rw [hdet]
    exact mul_pos hE (mul_pos (sub_pos.mpr hs) (sub_pos.mpr hh))
  exact saturationLimitUpperTwoRays_of_crossing N vj vg ⟨ha,hd,sub_pos.mp hpos⟩

/-- A Schur tangent minus the upper length cap. This affine row
is strictly negative on every realized metric. -/
noncomputable def saturationSchurTangentAbove01 (N : NF29 x) (u e : ℝ) : ℝ :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let r := fourth0143UpperSlope N
  let Q := r^2+fourth0143LowerSlope N
  let W := -d+r*e
  let S := N.s+N.t-1
  let U := (-S*N.h0*e+(NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t-N.s)*W)/(N.t-p)
  d^2-Q*u^2+(2*Q*u-2*d*r)*e-U

/-- An affine combination of the two depth comparisons and a strict
metric restriction. A positive tangent weight supplies strictness
even when both endpoint evaluations vanish. -/
def SaturationLimitUpperWithSchur (N : NF29 x) (vj vg u : ℝ) : Prop :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let F := N.s*N.b0-N.t*N.a0
  let E := F*d/(K+fourth0143UpperSlope N*F)
  ∃ w ∈ Set.Icc (0:ℝ) 1, ∃ c : ℝ, 0 ≤ c ∧
    let g := fun e => w*saturationLimitJointGap N vj e+(1-w)*saturationLimit20On01 N vg e+
      c*saturationSchurTangentAbove01 N u e
    0 ≤ g 0 ∧ 0 ≤ g E ∧ (0 < g 0 ∨ 0 < c)

open Chamber234Cert in
/-- The Schur tangent removes metrics from the putative gap between
the two depth comparisons. -/
theorem Chamber29Remaining.saturationRayPoint_of_lowerLimit_tieUpperWithSchur (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (vj vg : ℝ) (hj0 : 0 ≤ vj) (hg0 : 0 ≤ vg)
    (hjv : (1-N.t)*vj ≤ N.t) (hgv : (1-N.t)*vg ≤ N.t)
    (hjfac : CellLe (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5}
      (chamberCornerVector x ![0,-1,-vj]))
    (hgfac : CellLe (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5}
      (chamberCornerVector x ![0,-1,-vg]))
    (u : ℝ) (hshape : SaturationLimitUpperWithSchur N vj vg u) :
    ChamberSaturationRayPoint N := by
  let S := N.s+N.t-1
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let r := fourth0143UpperSlope N
  let F := N.s*N.b0-N.t*N.a0
  let E := F*d/(K+r*F)
  let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let W := -d+r*e
  let z (v : ℝ) := saturationRayDepth N e W C ![0,-1,-v]
  have hp : p < N.t := by dsimp only [p]; linarith only [htie,hs]
  have hm := h.saturationCovector_metric_domain N hc hs hp hf he
  have he0 : 0 ≤ e := hm.1
  have hcap := hm.2.2.2.2.1
  change K*e < F*(-W) at hcap
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  have hK : 0 < K := add_pos (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20)))
    (fourth0143_P0_pos N h.1.2.1)
  have hF : 0 < F := sub_pos.mpr
    ((mul_neg_of_pos_of_neg N.ht N.ha0).trans (mul_pos N.hs h.1.2.1))
  have hr := (h.lowP0_lowerSlope_view N hc hs hp hf).1.trans
    (fourth0143_lowerSlope_lt_upperSlope N hf)
  have heE : e < E := by
    apply (lt_div_iff₀ (add_pos hK (mul_pos hr hF))).2
    dsimp only [W] at hcap
    nlinarith only [hcap]
  obtain ⟨w,hw,c,hc0,h0,hE,hstrict⟩ := hshape
  let g (e : ℝ) := w*saturationLimitJointGap N vj e+(1-w)*saturationLimit20On01 N vg e+
    c*saturationSchurTangentAbove01 N u e
  change 0 ≤ g 0 at h0
  change 0 < g 0 ∨ 0 < c at hstrict
  change 0 ≤ g E at hE
  have haff : E*g e = (E-e)*g 0+e*g E := by
    dsimp only [g,saturationLimitJointGap,saturationLimit20On01,saturationRayDepth,
      saturationSchurTangentAbove01]
    ring
  have hj : (S-N.D234)*(z vj 4-z vj 2)+N.D234*(z vj 0-z vj 2) = saturationLimitJointGap N vj e := by
    norm_num [z,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,Matrix.cons_val,
      NF29.S_sp,S,saturationLimitJointGap,W,r,NF29.D234,NF29.P2_sp,d,K,p,htie]
    ring
  have hT : N.D234 < S := (h.double_negative_shape_bounds N hc).2.2.2.2.1.trans_eq htie
  by_contra hfail
  have hbad (v : ℝ) (hv : 0 ≤ v) (hiv : (1-N.t)*v ≤ N.t)
      (hfac : CellLe (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5}
        (chamberCornerVector x ![0,-1,-v])) :
      z v 0 ≤ z v 2 ∧ z v 4 ≤ z v 2 := by
    exact ⟨le_of_not_gt (fun hp => hfail
      (h.saturationRayPoint_of_lowerLimit_tieDepth N hc hs hf he h035 htie v hv hiv hfac (Or.inl hp))),
      le_of_not_gt (fun hp => hfail
        (h.saturationRayPoint_of_lowerLimit_tieDepth N hc hs hf he h035 htie v hv hiv hfac (Or.inr hp)))⟩
  have hjbad := hbad vj hj0 hjv hjfac
  have hgbad := hbad vg hg0 hgv hgfac
  have hn := add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hT.le)
      (sub_nonpos.mpr hjbad.2)) (mul_nonpos_of_nonneg_of_nonpos N.d234.le
      (sub_nonpos.mpr hjbad.1))
  let U := (-S*N.h0*e+(NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t-N.s)*W)/(N.t-p)
  have hU : C ≤ U := hm.2.2.2.2.2.2.trans (min_le_left _ _)
  have hdiff : z vg 0-z vg 2-saturationLimit20On01 N vg e = (U-C)*vg*(S-N.D234) := by
    norm_num [z,saturationLimit20On01,saturationRayDepth,scaledEdge,scaledVertex,Pi.sub_apply,
      Matrix.cons_val,NF29.S_sp,S,U,W,r,d,K,p,htie]
    ring
  have hc20 : saturationLimit20On01 N vg e ≤ z vg 0-z vg 2 := sub_nonneg.mp
    (hdiff.symm ▸ mul_nonneg (mul_nonneg (sub_nonneg.mpr hU) hg0) (sub_nonneg.mpr hT.le))
  have h1 := mul_nonpos_of_nonneg_of_nonpos hw.1 (hj ▸ hn)
  have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw.2)
    (hc20.trans (sub_nonpos.mpr hgbad.1))
  have hl : 0 < fourth0143LowerSlope N := (h.lowP0_lowerSlope_view N hc hs hp hf).1
  let Q := r^2+fourth0143LowerSlope N
  have hQ : 0 ≤ Q := add_nonneg (sq_nonneg r) hl.le
  have hdiffQ : W^2+fourth0143LowerSlope N*e^2-U-saturationSchurTangentAbove01 N u e =
      Q*(e-u)^2 := by
    dsimp only [saturationSchurTangentAbove01,W,r,U,S,d,K,p,Q]
    ring
  have htan : saturationSchurTangentAbove01 N u e < 0 := by
    have hh : W^2+fourth0143LowerSlope N*e^2 < C := hm.2.1
    have hle := mul_nonneg hQ (sq_nonneg (e-u))
    linarith only [hdiffQ,hh,hU,hle]
  have hg_nonpos : g e ≤ 0 :=
    add_nonpos (add_nonpos h1 h2) (mul_nonpos_of_nonneg_of_nonpos hc0 htan.le)
  rcases hstrict with hs0 | hcp
  · have hpos : 0 < g e := by
      apply pos_of_mul_pos_right _ (he0.trans heE.le)
      rw [haff]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr heE) hs0) (mul_nonneg he0 hE)
    exact (not_lt_of_ge hg_nonpos) hpos
  · have hg_neg : g e < 0 := add_neg_of_nonpos_of_neg (add_nonpos h1 h2)
      (mul_neg_of_pos_of_neg hcp htan)
    have hg_nonneg : 0 ≤ g e := by
      apply nonneg_of_mul_nonneg_right _ (he0.trans_lt heE)
      rw [haff]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr heE.le) h0) (mul_nonneg he0 hE)
    exact (not_lt_of_ge hg_nonneg) hg_neg


/-- The joint gap on one limiting ray can hand off to the upper-cap gap
on a different ray. Strictness at the near endpoint suffices, since the
actual coupling lies strictly below the far endpoint. -/
theorem Chamber29Remaining.saturationRayPoint_of_lowerLimit_tieUpperTwoRays (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (vj vg : ℝ) (hj0 : 0 ≤ vj) (hg0 : 0 ≤ vg)
    (hjv : (1-N.t)*vj ≤ N.t) (hgv : (1-N.t)*vg ≤ N.t)
    (hjfac : CellLe (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5}
      (chamberCornerVector x ![0,-1,-vj]))
    (hgfac : CellLe (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5}
      (chamberCornerVector x ![0,-1,-vg]))
    (hshape : SaturationLimitUpperTwoRays N vj vg) : ChamberSaturationRayPoint N := by
  obtain ⟨w,hw,h0,hE⟩ := hshape
  apply h.saturationRayPoint_of_lowerLimit_tieUpperWithSchur N hc hs hf he h035 htie
    vj vg hj0 hg0 hjv hgv hjfac hgfac 0
  refine ⟨w,hw,0,le_rfl,?_,?_,Or.inl ?_⟩
  · simpa only [zero_mul,add_zero] using h0.le
  · simpa only [zero_mul,add_zero] using hE
  · simpa only [zero_mul,add_zero] using h0

/-- The joint gap can hand coverage to the upper-cap 20 gap
before it loses strictness. -/
theorem Chamber29Remaining.saturationRayPoint_of_lowerLimit_tieUpperOverlap (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (v : ℝ) (hv : 0 ≤ v) (hiv : (1-N.t)*v ≤ N.t)
    (hfac : CellLe (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5}
      (chamberCornerVector x ![0,-1,-v])) (hshape : SaturationLimitUpperOverlap N v) :
    ChamberSaturationRayPoint N := by
  obtain ⟨w,hw,h0,hE⟩ := hshape
  exact h.saturationRayPoint_of_lowerLimit_tieUpperTwoRays N hc hs hf he h035 htie
    v v hv hv hiv hiv hfac hfac ⟨w,hw,h0,hE.le⟩

/-- The first limiting ray covers the double tie when the
scaled far numerator is nonnegative. The negative correction
forces the near gap to be positive. -/
theorem Chamber29Remaining.saturationRayPoint_of_lowerLimit_tieFarNumerator (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (hfar : let S := N.s+N.t-1
      let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let K := N.t*(N.h0-1)+p
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
      let F := N.s*N.b0-N.t*N.a0
      let Q := K+fourth0143UpperSlope N*F
      let T := N.D234
      let M := T*(N.t*N.h0+N.b0)-S*(N.t*N.h2+N.b2)
      0 ≤ Q*M+d*saturationLowerLimitMin N*
        (N.b0*T*(1-N.s)+S*(K*N.b2-N.t*N.b0*N.h2))) :
    ChamberSaturationRayPoint N := by
  let v := saturationLowerLimitMin N
  obtain ⟨hv,hlo,hhi,h234⟩ := saturationLowerLimitMin_bounds N hc.1 hs
  have hfac := h.saturationLowerLimit_facings N hc hs v hlo hhi h234
  obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let F := N.s*N.b0-N.t*N.a0
  let Q := K+fourth0143UpperSlope N*F
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let E := F*d/Q
  have hp : p < N.t := by dsimp only [p]; linarith only [htie,hs]
  have hK : 0 < K := add_pos (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20)))
    (fourth0143_P0_pos N h.1.2.1)
  have hF : 0 < F := sub_pos.mpr
    ((mul_neg_of_pos_of_neg N.ht N.ha0).trans (mul_pos N.hs h.1.2.1))
  have hr := (h.lowP0_lowerSlope_view N hc hs hp hf).1.trans
    (fourth0143_lowerSlope_lt_upperSlope N hf)
  have hQ : 0 < Q := add_pos hK (mul_pos hr hF)
  let S := N.s+N.t-1
  let T := N.D234
  let M := T*(N.t*N.h0+N.b0)-S*(N.t*N.h2+N.b2)
  let B := N.b0*T*(1-N.s)+S*(K*N.b2-N.t*N.b0*N.h2)
  have hT : T < S := (h.double_negative_shape_bounds N hc).2.2.2.2.1.trans_eq htie
  have hB : B < 0 := saturationLimitJoint_far_correction_neg N h.1.2.1 hh2 hs hT hK
  have hm := h.saturationCovector_metric_domain N hc hs hp hf he
  have hd : 0 < d := (mul_nonneg hr.le hm.1).trans_lt hm.2.2.2.1
  have hv' : 0 < v := pos_of_mul_pos_right ((sub_pos.mpr hs).trans_le hlo) N.hs.le
  have hneg : d*v*B < 0 := mul_neg_of_pos_of_neg (mul_pos hd hv') hB
  change 0 ≤ Q*M+d*v*B at hfar
  have hM : 0 < M := pos_of_mul_pos_right (by linarith only [hfar,hneg]) hQ.le
  have hzero := saturationLimitJoint_zero_shape_identity N htie
  have hJ := saturationLimitJointGap_pos_at_zero N h.1.2.1 (hh2.trans hh20) v hv hhi
    (pos_of_mul_pos_right (hzero.symm ▸ mul_pos (sub_pos.mpr N.hst) hM) N.ht.le)
  have hJe : 0 ≤ saturationLimitJointGap N v E := by
    apply nonneg_of_mul_nonneg_right _ (mul_pos N.ht hQ)
    have hh := saturationLimitJoint_far_scaled N v htie hQ
    change N.t*Q*saturationLimitJointGap N v E = _ at hh
    rw [hh]
    exact mul_nonneg (sub_nonneg.mpr N.hst.le) hfar
  apply h.saturationRayPoint_of_lowerLimit_tieUpperTwoRays N hc hs hf he h035 htie
    v v hv hv hhi hhi hfac hfac
  refine ⟨1,⟨zero_le_one,le_rfl⟩,?_,?_⟩
  · simpa using hJ
  · simpa only [one_mul,sub_self,zero_mul,add_zero] using hJe

/-- Select the 01-cap endpoint by the sign of the coupling slope.
The far endpoint lies outside the metric domain, so its gap may vanish
when the slope is strictly negative. -/
theorem Chamber29Remaining.saturationRayPoint_of_lowerLimit_015_cap20_endpoint (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (ha : 1 ≤ N.a2+N.h2)
    (hends :
      let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let K := N.t*(N.h0-1)+p
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
      let F := N.s*N.b0-N.t*N.a0
      let E := F*d/(K+fourth0143UpperSlope N*F)
      let m := N.h0*NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t-
        N.h2*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
      let v := (1-N.s)/N.s
      (0 ≤ m ∧ 0 < saturationLimit20On01 N v 0) ∨
      (m < 0 ∧ 0 ≤ saturationLimit20On01 N v E)) : ChamberSaturationRayPoint N := by
  let S := N.s+N.t-1
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let P := NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t
  let v := (1-N.s)/N.s
  let r := fourth0143UpperSlope N
  have hA : r*D = S*N.h0 := by
    change r*D = _ at h035
    have hh := htie
    dsimp only [S,NF29.P0_sp] at hh ⊢
    linear_combination h035+hh
  have hprod : (r*P-S*N.h2)*D = S*(N.h0*P-N.h2*D) := by
    linear_combination P*hA
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hs.le) N.hs.le
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  have hp : p < N.t := by dsimp only [p]; linarith only [htie,hs]
  have hm := h.saturationCovector_metric_domain N hc hs hp hf he
  let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let W := -d+r*e
  let U := (-S*N.h0*e+(D-N.s)*W)/(N.t-p)
  let z := saturationRayDepth N e W C ![0,-1,-v]
  have hC : C ≤ U := hm.2.2.2.2.2.2.trans (min_le_left _ _)
  have hT : N.D234 < S := (h.double_negative_shape_bounds N hc).2.2.2.2.1.trans_eq htie
  have hdif : z 0-z 2-saturationLimit20On01 N v e = (U-C)*v*(S-N.D234) := by
    norm_num [z,saturationLimit20On01,saturationRayDepth,Chamber234Cert.scaledEdge,
      Chamber234Cert.scaledVertex,Pi.sub_apply,Matrix.cons_val,NF29.S_sp,S,U,W,r,d,p,htie]
    ring
  have hle : saturationLimit20On01 N v e ≤ z 0-z 2 := sub_nonneg.mp
    (hdif.symm ▸ mul_nonneg (mul_nonneg (sub_nonneg.mpr hC) hv) (sub_nonneg.mpr hT.le))
  have hD : 0 < D := N.d035
  have hgap : 0 < saturationLimit20On01 N v e := by
    rcases hends with ⟨hmono,hzero⟩ | ⟨hneg,hfar⟩
    · have hrate : 0 ≤ r*P-S*N.h2 := by
        apply nonneg_of_mul_nonneg_left _ hD
        rw [hprod]
        exact mul_nonneg (sub_pos.mpr N.hst).le hmono
      have hge : saturationLimit20On01 N v 0 ≤ saturationLimit20On01 N v e := by
        apply sub_nonneg.mp
        rw [saturationLimit20On01_015_slope N e hs h035 htie]
        exact mul_nonneg (mul_nonneg hm.1 hv) hrate
      exact hzero.trans_le hge
    · let K := N.t*(N.h0-1)+p
      let F := N.s*N.b0-N.t*N.a0
      let E := F*d/(K+r*F)
      have hcap := hm.2.2.2.2.1
      change K*e < F*(-W) at hcap
      obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
      have hK : 0 < K := add_pos (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20)))
        (fourth0143_P0_pos N h.1.2.1)
      have hF : 0 < F := sub_pos.mpr
        ((mul_neg_of_pos_of_neg N.ht N.ha0).trans (mul_pos N.hs h.1.2.1))
      have hr := (h.lowP0_lowerSlope_view N hc hs hp hf).1.trans
        (fourth0143_lowerSlope_lt_upperSlope N hf)
      have heE : e < E := by
        apply (lt_div_iff₀ (add_pos hK (mul_pos hr hF))).2
        dsimp only [W] at hcap
        nlinarith only [hcap]
      have hrate : r*P-S*N.h2 < 0 := by
        apply neg_of_mul_neg_left _ hD.le
        rw [hprod]
        exact mul_neg_of_pos_of_neg (sub_pos.mpr N.hst) hneg
      have hslope : saturationLimit20On01 N v E-saturationLimit20On01 N v e =
          (E-e)*v*(r*P-S*N.h2) := by
        have h1 := saturationLimit20On01_015_slope N E hs h035 htie
        have h2 := saturationLimit20On01_015_slope N e hs h035 htie
        change _ = E*v*(r*P-S*N.h2) at h1
        change _ = e*v*(r*P-S*N.h2) at h2
        linear_combination h1-h2
      have hlt : saturationLimit20On01 N v E < saturationLimit20On01 N v e := by
        apply sub_neg.mp
        rw [hslope]
        exact mul_neg_of_pos_of_neg
          (mul_pos (sub_pos.mpr heE) (div_pos (sub_pos.mpr hs) N.hs)) hrate
      exact hfar.trans_lt hlt
  have hvs : v*N.s = 1-N.s := div_mul_cancel₀ _ N.hs.ne'
  have hiv : (1-N.t)*v ≤ N.t := by
    apply le_of_mul_le_mul_right _ N.hs
    rw [mul_assoc,hvs]
    nlinarith only [N.hst]
  exact h.saturationRayPoint_of_lowerLimit_tieDepth N hc hs hf he h035 htie v hv hiv
    (h.saturationLowerLimit_015_facings N hc hs ha) (Or.inl (sub_pos.mp (hgap.trans_le hle)))

/-- When its slope is nonnegative, the 015 limiting ray needs
only the zero-coupling 20 comparison at the upper length cap. -/
theorem Chamber29Remaining.saturationRayPoint_of_lowerLimit_015_cap20_zero (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (ha : 1 ≤ N.a2+N.h2)
    (hmono : N.h2*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t ≤
      N.h0*NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t)
    (hzero : 0 < saturationLimit20On01 N ((1-N.s)/N.s) 0) : ChamberSaturationRayPoint N := by
  exact h.saturationRayPoint_of_lowerLimit_015_cap20_endpoint N hc hs hf he h035 htie ha
    (Or.inl ⟨sub_nonneg.mpr hmono,hzero⟩)

/-- The two ends of the full limiting-ray interval give a
shape-only cover test even when the 015 ray fails facet 234. -/
theorem Chamber29Remaining.saturationRayPoint_of_lowerLimit_tieUpperEndpoints (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hf : Fourth0143LowerFacings N)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (hshape : SaturationLimitUpperOverlap N (saturationLowerLimitMin N) ∨
      SaturationLimitUpperOverlap N (N.t/(1-N.t))) : ChamberSaturationRayPoint N := by
  rcases hshape with hlo | hhi
  · obtain ⟨hv,h1,h2,h3⟩ := saturationLowerLimitMin_bounds N hc.1 hs
    exact h.saturationRayPoint_of_lowerLimit_tieUpperOverlap N hc hs hf he h035 htie _ hv h2
      (h.saturationLowerLimit_facings N hc hs _ h1 h2 h3) hlo
  · have ht := sub_pos.mpr hc.1
    have hv : (1-N.t)*(N.t/(1-N.t)) = N.t := by
      rw [mul_comm,div_mul_cancel₀ _ ht.ne']
    exact h.saturationRayPoint_of_lowerLimit_tieUpperOverlap N hc hs hf he h035 htie _
      (div_nonneg N.ht.le ht.le) hv.le
      (h.saturationLowerLimit_124_facings N hc hs) hhi

private def strictTriangle015Cycle : ZMod 3 → Fin 7 := ![0,1,5]

open Minimality.LexCell in
/-- A strict view isolating facet 015 gives a triangular
silhouette and a metric-independent Rupert certificate. -/
theorem isRupert_of_triangle015_cell (N : NF29 x) (q : ℝ³)
    (h : CellAt (s0x_fac29 N.facets) {1} {0,2,3,4,5,6,7,8} q) :
    IsRupert (univ.image x) := by
  have hcyc : S0xCycUD s0x_S29 strictTriangle015Cycle {1} {0,2,3,4,5,6,7,8} := by decide
  obtain ⟨D⟩ := silL_of_cell (s0x_fac29 N.facets) hcyc h.cellLe h
  have hq : q ≠ 0 := by
    intro he
    have hp := h.1 1 (by decide)
    rw [he,inner_zero_right] at hp
    exact (lt_irrefl 0) hp
  exact s0x_sil_isRupert_lex le_rfl N.inj (by decide : Function.Injective strictTriangle015Cycle) hq D (by
    intro _ b c d hb hbc hcd hd
    omega)

/-- Shape guard for an open cell with triangular silhouette 015. -/
def ChamberTriangle015Cell (N : NF29 x) : Prop :=
  ∃ q : ℝ³, CellAt (s0x_fac29 N.facets) {1} {0,2,3,4,5,6,7,8} q

open Minimality.LexCell in
/-- The 012/035 boundary ray opens into the 015 triangular cell
when the seven other facings already have their strict signs. -/
theorem chamberTriangle015Cell_of_012035 (N : NF29 x)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (hd : saturation012035Slope N ≠ 0)
    (hcell : CellAt (s0x_fac29 N.facets) {1} {2,4,5,6,7,8}
      (chamberCornerVector x (saturation012035Ray N))) : ChamberTriangle015Cell N := by
  let F := s0x_fac29 N.facets
  let q := chamberCornerVector x (saturation012035Ray N)
  let tilt := x 6-x 0
  have ⟨h3,h0⟩ := saturation012035Ray_ties N h035 hd
  have htilt (i : Fin 9) (hi : i = 0 ∨ i = 3) : ⟪F.N i,tilt⟫ < 0 := by
    have hi0 : 0 ∈ s0x_S29 i := by rcases hi with rfl | rfl <;> decide
    have hi6 : 6 ∉ s0x_S29 i := by rcases hi with rfl | rfl <;> decide
    dsimp only [tilt]
    rw [← F.hN i,F.zero i 0 hi0,sub_zero]
    exact F.neg i 6 hi6
  have hview : ∀ᶠ e in 𝓝[>] (0 : ℝ), CellAt F {1} {0,2,3,4,5,6,7,8} (q+e • tilt) := by
    refine (Filter.eventually_all_finset ({1} : Finset (Fin 9)) |>.2 fun i hi => ?_).and
      (Filter.eventually_all_finset ({0,2,3,4,5,6,7,8} : Finset (Fin 9)) |>.2 fun i hi => ?_)
    · filter_upwards [ev_lexPos3 (Or.inl (hcell.1 i hi) :
        LexPos3 ⟪F.N i,q⟫ ⟪F.N i,tilt⟫ 0)] with e he
      simpa only [inner_add_right,real_inner_smul_right,mul_zero,add_zero] using he
    · have hneg : LexPos3 (-⟪F.N i,q⟫) (-⟪F.N i,tilt⟫) 0 := by
        by_cases he : i = 0 ∨ i = 3
        · have hq : ⟪F.N i,q⟫ = 0 := he.elim (fun h => h ▸ h0) (fun h => h ▸ h3)
          exact Or.inr ⟨by rw [hq,neg_zero],Or.inl (neg_pos.mpr (htilt i he))⟩
        · have hmem : i ∈ ({2,4,5,6,7,8} : Finset (Fin 9)) := by
            simp only [mem_insert,mem_singleton] at hi ⊢
            tauto
          exact Or.inl (neg_pos.mpr (hcell.2 i hmem))
      filter_upwards [ev_lexPos3 hneg] with e he
      rw [inner_add_right,real_inner_smul_right]
      linarith only [he]
  obtain ⟨e,he⟩ := hview.exists
  exact ⟨q+e • tilt,he⟩

/-- A negative chart denominator puts the 012/035 ray on the
down-facing side of each of the three facets through vertex 6. -/
theorem saturation012035Ray_base_down (N : NF29 x) (hs : N.s < 1)
    (hr : 0 < fourth0143UpperSlope N) (hD : N.D02 < N.P5) (hP : N.P5 < N.P4)
    (hZ : saturation012035Slope N < 0) :
    ∀ i ∈ ({5,7,8} : Finset (Fin 9)),
      ⟪(s0x_fac29 N.facets).N i,chamberCornerVector x (saturation012035Ray N)⟫ < 0 := by
  let r := fourth0143UpperSlope N
  let Z := saturation012035Slope N
  let u := (N.D02-N.P4)/Z
  have hP5 : 0 < N.P5 := by dsimp only [NF29.P5]; linarith only [N.hF4]
  have h1 : 0 < N.t*N.P4-(1-N.s)*N.P5 := by
    have ht : 1-N.s < N.t := by linarith only [N.hst]
    exact sub_pos.mpr ((mul_lt_mul_of_pos_right ht hP5).trans
      (mul_lt_mul_of_pos_left hP N.ht))
  have h2 : 0 < N.s*N.P5+N.t*N.P4-N.D02 := by
    have hsum : N.P5 < (N.s+N.t)*N.P5 := by
      simpa using mul_lt_mul_of_pos_right N.hst hP5
    have hsum' : (N.s+N.t)*N.P5 ≤ N.s*N.P5+N.t*N.P4 := by
      rw [add_mul]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hP.le N.ht.le)
    exact sub_pos.mpr (hD.trans (hsum.trans_le hsum'))
  have hgap : 0 < Z-r*(N.D02-N.P4) := by
    calc
      _ = (N.t*N.P4-(1-N.s)*N.P5)+r*(N.s*N.P5+N.t*N.P4-N.D02) := by
        dsimp only [Z,saturation012035Slope,r]
        ring
      _ > 0 := add_pos h1 (mul_pos hr h2)
  have hu : 0 < u := div_pos_of_neg_of_neg (sub_neg.mpr (hD.trans hP)) hZ
  have huZ : u*Z = N.D02-N.P4 := div_mul_cancel₀ _ hZ.ne
  have hq2 : 0 < r*u-1 := by
    apply pos_of_mul_pos_left _ (neg_nonneg.mpr hZ.le)
    have he : (r*u-1)*(-Z) = Z-r*(N.D02-N.P4) := by linear_combination -r*huZ
    rwa [he]
  let F := s0x_fac29 N.facets
  have hzero (i : Fin 9) (j : Fin 7) (hj : j ∈ s0x_S29 i) (h6 : 6 ∈ s0x_S29 i) :
      ⟪F.N i,x j-x 6⟫ = 0 := by rw [← F.hN i,F.zero i j hj,F.zero i 6 h6,sub_self]
  have hneg (i : Fin 9) (j : Fin 7) (hj : j ∉ s0x_S29 i) (h6 : 6 ∈ s0x_S29 i) :
      ⟪F.N i,x j-x 6⟫ < 0 := by
    rw [← F.hN i,F.zero i 6 h6,sub_zero]
    exact F.neg i j hj
  intro i hi
  change ⟪F.N i,chamberCornerVector x ![1,u,r*u-1]⟫ < 0
  norm_num [chamberCornerVector,Matrix.cons_val,inner_add_right,real_inner_smul_right]
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · rw [hzero 5 4 (by decide) (by decide),hzero 5 5 (by decide) (by decide)]
    simpa only [mul_zero,add_zero] using hneg 5 3 (by decide) (by decide)
  · rw [hzero 7 3 (by decide) (by decide),hzero 7 4 (by decide) (by decide)]
    simpa only [mul_zero,zero_add] using mul_neg_of_pos_of_neg hq2 (hneg 7 5 (by decide) (by decide))
  · rw [hzero 8 3 (by decide) (by decide),hzero 8 5 (by decide) (by decide)]
    simpa only [mul_zero,zero_add,add_zero] using mul_neg_of_pos_of_neg hu (hneg 8 4 (by decide) (by decide))

/-- The remaining four facings are affine in the second ray
coordinate on the 035 plane. The two coefficients are the
horizontal components of the in-plane ray through the origin. -/
theorem saturation012035_triangle_facing_values (N : NF29 x) (u r : ℝ) :
    let Q := N.s*r-(1-N.s)
    let A := (1-N.t)*r-N.t
    let H := 1-N.a2-N.h2
    let F := s0x_fac29 N.facets
    let q := chamberCornerVector x ![1,u,r*u-1]
    ⟪F.N 1,q⟫ = (N.a0+N.h0*Q*u)*N.D^2 ∧
    ⟪F.N 2,q⟫ = (N.DG5+(N.dG4*Q-N.dG*A)*u)*N.D^2 ∧
    ⟪F.N 4,q⟫ = (N.h2+N.b2-N.h2*A*u)*N.D^2 ∧
    ⟪F.N 6,q⟫ = (H-N.b2+(N.b2*Q-H*A)*u)*N.D^2 := by
  intro Q A H F q
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    norm_num [q,chamberCornerVector,Matrix.cons_val,inner_add_right,real_inner_smul_right]
    simp only [← F.hN]
    dsimp only [F,s0x_fac29,NF29.facets,Matrix.cons_val,Fin.isValue,Fin.zero_eta,Fin.reduceFinMk,
      NF29.f015,NF29.f023,NF29.f124,NF29.f234,Face16.ofPoly,
      Q,A,H,NF29.DG5,NF29.D02,NF29.dG,NF29.dG4]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring

/-- After the chart sign is fixed, the triangle test only needs
the four facings that depend on the remaining shape geometry. -/
theorem chamberTriangle015Cell_of_012035_negative_chart (N : NF29 x)
    (hs : N.s < 1) (hr : 0 < fourth0143UpperSlope N) (hD : N.D02 < N.P5) (hP : N.P5 < N.P4)
    (hZ : saturation012035Slope N < 0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (hcell : CellAt (s0x_fac29 N.facets) {1} {2,4,6}
      (chamberCornerVector x (saturation012035Ray N))) : ChamberTriangle015Cell N := by
  apply chamberTriangle015Cell_of_012035 N h035 hZ.ne
  refine ⟨hcell.1,fun i hi => ?_⟩
  have hsplit : i ∈ ({2,4,6} : Finset (Fin 9)) ∨ i ∈ ({5,7,8} : Finset (Fin 9)) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi ⊢
    tauto
  exact hsplit.elim (hcell.2 i) (saturation012035Ray_base_down N hs hr hD hP hZ i)

/-- Four scalar comparisons suffice for the 015 triangular
silhouette on the negative side of the chart. -/
theorem chamberTriangle015Cell_of_012035_shape (N : NF29 x)
    (hs : N.s < 1) (hr : 0 < fourth0143UpperSlope N) (hD : N.D02 < N.P5) (hP : N.P5 < N.P4)
    (hZ : saturation012035Slope N < 0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (hshape : let r := fourth0143UpperSlope N
      let u := (N.D02-N.P4)/saturation012035Slope N
      let Q := N.s*r-(1-N.s)
      let A := (1-N.t)*r-N.t
      let H := 1-N.a2-N.h2
      0 < N.a0+N.h0*Q*u ∧
        N.DG5+(N.dG4*Q-N.dG*A)*u < 0 ∧
        N.h2+N.b2-N.h2*A*u < 0 ∧ H-N.b2+(N.b2*Q-H*A)*u < 0) :
    ChamberTriangle015Cell N := by
  let r := fourth0143UpperSlope N
  let u := (N.D02-N.P4)/saturation012035Slope N
  obtain ⟨h1,h2,h4,h6⟩ := saturation012035_triangle_facing_values N u r
  obtain ⟨hh1,hh2,hh4,hh6⟩ := hshape
  have hsq : 0 < N.D^2 := sq_pos_of_ne_zero N.hD
  apply chamberTriangle015Cell_of_012035_negative_chart N hs hr hD hP hZ h035
  change CellAt (s0x_fac29 N.facets) {1} {2,4,6} (chamberCornerVector x ![1,u,r*u-1])
  constructor <;> intro i hi
  · rw [Finset.mem_singleton.mp hi,h1]
    exact mul_pos hh1 hsq
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · rw [h2]
      exact mul_neg_of_neg_of_pos hh2 hsq
    · rw [h4]
      exact mul_neg_of_neg_of_pos hh4 hsq
    · rw [h6]
      exact mul_neg_of_neg_of_pos hh6 hsq

/-- On the negative chart the 012 tie forces the required
015, 124, and 234 signs. The oriented 023/035 edge
forces the last sign through E35. -/
theorem chamberTriangle015Cell_of_012035_negative_chart_cover (N : NF29 x)
    (hs : N.s < 1) (hr : 0 < fourth0143UpperSlope N) (hD : N.D02 < N.P5) (hP : N.P5 < N.P4)
    (hdel0 : 0 < N.del0) (hdel2 : 0 < N.del2)
    (hZ : saturation012035Slope N < 0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1) :
    ChamberTriangle015Cell N := by
  let r := fourth0143UpperSlope N
  let Z := saturation012035Slope N
  let u := (N.D02-N.P4)/Z
  let Q := N.s*r-(1-N.s)
  let A := (1-N.t)*r-N.t
  let H := 1-N.a2-N.h2
  have hu : 0 < u := div_pos_of_neg_of_neg (sub_neg.mpr (hD.trans hP)) hZ
  have hP5 : 0 < N.P5 := by dsimp only [NF29.P5]; linarith only [N.hF4]
  have hP4 : 0 < N.P4 := hP5.trans hP
  have hAQ : A < Q := by
    have h := mul_pos (sub_pos.mpr N.hst) (add_pos zero_lt_one hr)
    dsimp only [A,Q]
    nlinarith only [h]
  have hZA : Z = Q*N.P5-A*N.P4 := by
    dsimp only [Z,saturation012035Slope,Q,A,r]
    ring
  have hA : 0 < A := by
    by_contra! ha
    have hle : A*N.P4 ≤ Q*N.P5 := by
      calc
        _ ≤ A*N.P5 := mul_le_mul_of_nonpos_left hP.le ha
        _ ≤ _ := mul_le_mul_of_nonneg_right hAQ.le hP5.le
    change Z < 0 at hZ
    linarith only [hZA,hle,hZ]
  have huZ : u*Z = N.D02-N.P4 := div_mul_cancel₀ _ hZ.ne
  have haux : 0 < Q*N.P5-A*N.D02 := sub_pos.mpr
    ((mul_lt_mul_of_pos_left hD hA).trans (mul_lt_mul_of_pos_right hAQ hP5))
  have hAu : 1 < A*u := by
    apply lt_of_sub_pos
    apply pos_of_mul_pos_left _ (neg_nonneg.mpr hZ.le)
    have he : (A*u-1)*(-Z) = Q*N.P5-A*N.D02 := by linear_combination -A*huZ+hZA
    rwa [he]
  have hQu : A*u < Q*u := mul_lt_mul_of_pos_right hAQ hu
  have h0 : 0 < N.a0+N.h0 := by
    have hdel : 0 < 1-N.b0 := by
      have he : N.t*N.del0 = (N.s+N.t-1)*(1-N.b0) := by
        dsimp only [NF29.P0_sp] at htie
        dsimp only [NF29.del0]
        linear_combination htie
      exact pos_of_mul_pos_right (he ▸ mul_pos N.ht hdel0) (sub_pos.mpr N.hst).le
    have he : N.t*(N.a0+N.h0) = (1-N.s)*(1-N.b0) := by
      dsimp only [NF29.P0_sp] at htie
      linear_combination -htie
    exact pos_of_mul_pos_right (he.symm ▸ mul_pos (sub_pos.mpr hs) hdel) N.ht.le
  have h023' : N.DG5+(N.dG4*Q-N.dG*A)*u < 0 := by
    have hdet : N.D02 > 0 := N.hDD
    have he : Z*(N.DG5+(N.dG4*Q-N.dG*A)*u) =
        N.D02*(Q*(N.h0-N.h2+N.b0-N.b2)-A*(N.a2-N.a0)) := by
      calc
        _ = (Q*N.P5-A*N.P4)*N.DG5+(N.dG4*Q-N.dG*A)*(N.D02-N.P4) := by
          linear_combination N.DG5*hZA+(N.dG4*Q-N.dG*A)*huZ
        _ = _ := by
          dsimp only [NF29.DG5,NF29.D02,NF29.dG,NF29.dG4,NF29.P4,NF29.P5]
          ring
    have hdir : N.a0*A+(N.b0+N.h0-1)*Q = 0 := by
      dsimp only [A,Q,r,NF29.D035_sp] at h035 ⊢
      linear_combination -h035
    have hrow : A*(N.a2-N.a0) < Q*(N.h0-N.h2+N.b0-N.b2) := by
      apply lt_of_sub_pos
      apply pos_of_mul_pos_right _ (neg_nonneg.mpr N.ha0.le)
      have hE : (-N.a0)*(Q*(N.h0-N.h2+N.b0-N.b2)-A*(N.a2-N.a0)) = -Q*N.E35 := by
        dsimp only [NF29.E35]
        linear_combination (N.a2-N.a0)*hdir
      rw [hE,neg_mul]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (hA.trans hAQ) N.hE35)
    have hpos := mul_pos hdet (sub_pos.mpr hrow)
    apply neg_of_mul_pos_left _ hZ.le
    change 0 < (N.DG5+(N.dG4*Q-N.dG*A)*u)*Z
    rwa [mul_comm,he]
  apply chamberTriangle015Cell_of_012035_shape N hs hr hD hP hZ h035
  change 0 < N.a0+N.h0*Q*u ∧ _ ∧ N.h2+N.b2-N.h2*A*u < 0 ∧
    H-N.b2+(N.b2*Q-H*A)*u < 0
  refine ⟨?_,h023',?_,?_⟩
  · nlinarith only [h0,mul_pos N.hh0 (sub_pos.mpr (hAu.trans hQu))]
  · nlinarith only [N.hb2,mul_pos N.hh2 (sub_pos.mpr hAu)]
  · have hd : 0 < H-N.b2 := by
      dsimp only [H,NF29.del2] at hdel2 ⊢
      linarith only [hdel2]
    calc
      _ = -(H-N.b2)*(A*u-1)+N.b2*(Q*u-A*u) := by ring
      _ < 0 := add_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos hd) (sub_pos.mpr hAu))
        (mul_neg_of_neg_of_pos N.hb2 (sub_pos.mpr hQu))

theorem isRupert_of_chamberTriangle015Cell (N : NF29 x) (h : ChamberTriangle015Cell N) :
    IsRupert (univ.image x) := by
  obtain ⟨q,hq⟩ := h
  exact isRupert_of_triangle015_cell N q hq

private def saturationBase1456Cycle : ZMod 4 → Fin 7 := ![1,4,6,5]

open Minimality.RimCell in
/-- The diagonals of the base intersect. The weighted depth
identity rules out either alternating order if the 16 gap is nonzero. -/
private theorem saturationBase1456_robUni (N : NF29 x) (q : ℝ³)
    (hne : ⟪x 6-x 1,q⟫ ≠ 0) :
    RobUni (fun i => ⟪x (saturationBase1456Cycle i),q⟫) := by
  let z (i : ZMod 4) := ⟪x (saturationBase1456Cycle i),q⟫
  let S := N.s+N.t-1
  have hS : 0 < S := sub_pos.mpr N.hst
  have hv : S • x 1+x 6 = N.s • x 4+N.t • x 5 := by
    dsimp only [S]
    nf29_vec N
  have hid : S*z 0+z 2 = N.s*z 1+N.t*z 3 := by
    have h := congrArg (fun w : ℝ³ => ⟪w,q⟫) hv
    simpa only [z,saturationBase1456Cycle,Matrix.cons_val,inner_add_left,real_inner_smul_left] using h
  have hne' : z 2 ≠ z 0 := by
    intro he
    apply hne
    rw [inner_sub_left]
    exact sub_eq_zero.mpr he
  have p01 : ((0 : ZMod 4), (1 : ZMod 4)) ∈ diagPairs := by decide
  have p03 : ((0 : ZMod 4), (3 : ZMod 4)) ∈ diagPairs := by decide
  have p21 : ((2 : ZMod 4), (1 : ZMod 4)) ∈ diagPairs := by decide
  have p23 : ((2 : ZMod 4), (3 : ZMod 4)) ∈ diagPairs := by decide
  apply robUni_four_of_mixed
  · by_contra! h
    have h01 := mul_nonneg N.hs.le (h _ p01)
    have h03 := mul_nonneg N.ht.le (h _ p03)
    have h21 := mul_nonneg N.hs.le (h _ p21)
    have h23 := mul_nonneg N.ht.le (h _ p23)
    have hz : z 2 ≤ z 0 := by
      dsimp only [S] at hid
      nlinarith only [hid,h01,h03]
    have hprod : 0 ≤ S*(z 2-z 0) := by
      dsimp only [S] at hid ⊢
      nlinarith only [hid,h21,h23]
    exact hne' (le_antisymm hz (sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod hS)))
  · by_contra! h
    have h01 := mul_nonpos_of_nonneg_of_nonpos N.hs.le (h _ p01)
    have h03 := mul_nonpos_of_nonneg_of_nonpos N.ht.le (h _ p03)
    have h21 := mul_nonpos_of_nonneg_of_nonpos N.hs.le (h _ p21)
    have h23 := mul_nonpos_of_nonneg_of_nonpos N.ht.le (h _ p23)
    have hz : z 0 ≤ z 2 := by
      dsimp only [S] at hid
      nlinarith only [hid,h01,h03]
    have hprod : 0 ≤ S*(z 0-z 2) := by
      dsimp only [S] at hid ⊢
      nlinarith only [hid,h21,h23]
    exact hne' (le_antisymm (sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod hS)) hz)

open Minimality.LexCell in
private theorem isRupert_of_1456_cell (N : NF29 x) (q : ℝ³)
    (hc : CellAt (s0x_fac29 N.facets) {0,1,2,3,4,6,7,8} {5} q) :
    IsRupert (univ.image x) := by
  let F := s0x_fac29 N.facets
  let up : Finset (Fin 9) := {0,1,2,3,4,6,7,8}
  let g := x 6-x 1
  have finish (r : ℝ³) (h : CellAt F up {5} r) (hn : ⟪g,r⟫ ≠ 0) :
      IsRupert (univ.image x) :=
    isRupert_of_closedCell (by decide) F N.inj (c := saturationBase1456Cycle)
      (by decide) (by decide) h h.cellLe (saturationBase1456_robUni N r hn)
  by_cases hn : ⟪g,q⟫ = 0
  · have hg : 0 < ⟪g,g⟫ := real_inner_self_pos.mpr
      (sub_ne_zero.mpr (N.inj.ne (by decide : (6 : Fin 7) ≠ 1)))
    have hr : ∀ᶠ e in 𝓝[>] (0 : ℝ), CellAt F up {5} (q+e • g) := by
      refine (Filter.eventually_all_finset up |>.2 fun i hi => ?_).and
        (Filter.eventually_all_finset ({5} : Finset (Fin 9)) |>.2 fun i hi => ?_)
      · filter_upwards [ev_lexPos3 (Or.inl (hc.1 i hi) :
          LexPos3 ⟪F.N i,q⟫ ⟪F.N i,g⟫ 0)] with e he
        simpa [inner_add_right,real_inner_smul_right] using he
      · filter_upwards [ev_lexPos3 (Or.inl (neg_pos.mpr (hc.2 i hi)) :
          LexPos3 (-⟪F.N i,q⟫) (-⟪F.N i,g⟫) 0)] with e he
        simp only [inner_add_right,real_inner_smul_right]
        simp only [mul_zero,add_zero] at he
        linarith only [he]
    have he : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
    obtain ⟨e,hc',he'⟩ := (hr.and he).exists
    apply finish _ hc'
    rw [inner_add_right,real_inner_smul_right,hn,zero_add]
    exact (mul_pos he' hg).ne'
  · exact finish q hc hn

/-- Strict membership in the base quadrilateral gives positive weights on
all four vertices. -/
private theorem base1456_weights (N : NF29 x) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (ht : N.t*A+(1-N.s)*B < N.t)
    (hs : (1-N.t)*A+N.s*B < N.s) :
    ∃ w : ℝ, 0 < w ∧ 0 < A-N.s*w ∧ 0 < B-N.t*w ∧
      0 < 1-A-B+(N.s+N.t-1)*w := by
  have hS : 0 < N.s+N.t-1 := sub_pos.mpr N.hst
  have hlA : (A+B-1)/(N.s+N.t-1) < A/N.s :=
    (div_lt_div_iff₀ hS N.hs).2 (by linarith only [hs])
  have hlB : (A+B-1)/(N.s+N.t-1) < B/N.t :=
    (div_lt_div_iff₀ hS N.ht).2 (by linarith only [ht])
  obtain ⟨w,hl,hu⟩ := exists_between
    (max_lt (lt_min (div_pos hA N.hs) (div_pos hB N.ht)) (lt_min hlA hlB))
  refine ⟨w,(le_max_left _ _).trans_lt hl,?_,?_,?_⟩
  · linarith only [(lt_div_iff₀ N.hs).mp (hu.trans_le (min_le_left _ _))]
  · linarith only [(lt_div_iff₀ N.ht).mp (hu.trans_le (min_le_right _ _))]
  · linarith only [(div_lt_iff₀ hS).mp ((le_max_right _ _).trans_lt hl)]

/-- Project the three off-base vertices strictly inside the base. -/
theorem isRupert_of_1456_projection (N : NF29 x) (u v : ℝ)
    (h : ∀ i : Fin 3,
      let A := (![N.a0,N.a2,0] : Fin 3 → ℝ) i + (![N.h0,N.h2,1] : Fin 3 → ℝ) i*u
      let B := (![N.b0,N.b2,0] : Fin 3 → ℝ) i + (![N.h0,N.h2,1] : Fin 3 → ℝ) i*v
      0 < A ∧ 0 < B ∧ N.t*A+(1-N.s)*B < N.t ∧ (1-N.t)*A+N.s*B < N.s) :
    IsRupert (univ.image x) := by
  let q := nfV N.E₁ N.E₂ N.E₃ u v 1
  let F := s0x_fac29 N.facets
  have hp (j : Fin 7) (hj : j = 0 ∨ j = 2 ∨ j = 3) :
      ∃ d α β γ : ℝ, 0 < d ∧ 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < 1-α-β-γ ∧
        d • q = (1-α-β-γ) • (x 1-x j) + α • (x 4-x j) +
          β • (x 5-x j) + γ • (x 6-x j) := by
    rcases hj with rfl | rfl | rfl <;>
      first
      | have ⟨hA,hB,ht,hs⟩ := h 0
        obtain ⟨w,hw,hα,hβ,hγ⟩ := base1456_weights N hA hB ht hs
        refine ⟨N.h0,_,_,w,N.hh0,hα,hβ,hw,?_,?_⟩
        · simpa only [Matrix.cons_val] using (show _ from by
            dsimp at hγ ⊢
            linarith only [hγ])
        · dsimp only [q, Matrix.cons_val]
          nf29_vec N
      | have ⟨hA,hB,ht,hs⟩ := h 1
        obtain ⟨w,hw,hα,hβ,hγ⟩ := base1456_weights N hA hB ht hs
        refine ⟨N.h2,_,_,w,N.hh2,hα,hβ,hw,?_,?_⟩
        · dsimp at hγ ⊢
          linarith only [hγ]
        · dsimp only [q, Matrix.cons_val, Matrix.cons_val_one]
          nf29_vec N
      | have ⟨hA,hB,ht,hs⟩ := h 2
        obtain ⟨w,hw,hα,hβ,hγ⟩ := base1456_weights N hA hB ht hs
        refine ⟨1,_,_,w,zero_lt_one,hα,hβ,hw,?_,?_⟩
        · dsimp at hγ ⊢
          linarith only [hγ]
        · dsimp [q]
          nf29_vec N
  apply isRupert_of_1456_cell N (-q)
  constructor
  · intro i hi
    have hh (i : Fin 9) : i ∈ ({0,1,2,3,4,6,7,8} : Finset (Fin 9)) →
        (∃ j, (j = 0 ∨ j = 2 ∨ j = 3) ∧ j ∈ s0x_S29 i) ∧
        (1 ∉ s0x_S29 i ∨ 4 ∉ s0x_S29 i ∨ 5 ∉ s0x_S29 i ∨ 6 ∉ s0x_S29 i) := by
      fin_cases i <;> decide
    obtain ⟨⟨j,hj,hji⟩,hout⟩ := hh i hi
    obtain ⟨d,α,β,γ,hd,hα,hβ,hγ,hδ,hp⟩ := hp j hj
    have he := congrArg (fun p : ℝ³ => ⟪F.N i,p⟫) hp
    simp only [inner_add_right,real_inner_smul_right,← F.hN i,F.zero i j hji,sub_zero] at he
    have h1 := mul_nonpos_of_nonneg_of_nonpos hδ.le (F.le i 1)
    have h4 := mul_nonpos_of_nonneg_of_nonpos hα.le (F.le i 4)
    have h5 := mul_nonpos_of_nonneg_of_nonpos hβ.le (F.le i 5)
    have h6 := mul_nonpos_of_nonneg_of_nonpos hγ.le (F.le i 6)
    have hn : d * ⟪F.N i,q⟫ < 0 := by
      rcases hout with h | h | h | h
      · linarith only [he,mul_neg_of_pos_of_neg hδ (F.neg i 1 h),h4,h5,h6]
      · linarith only [he,h1,mul_neg_of_pos_of_neg hα (F.neg i 4 h),h5,h6]
      · linarith only [he,h1,h4,mul_neg_of_pos_of_neg hβ (F.neg i 5 h),h6]
      · linarith only [he,h1,h4,h5,mul_neg_of_pos_of_neg hγ (F.neg i 6 h)]
    rw [inner_neg_right]
    exact neg_pos.mpr (neg_of_mul_neg_right hn hd.le)
  · intro i hi
    rw [Finset.mem_singleton.mp hi]
    obtain ⟨d,α,β,γ,hd,hα,hβ,hγ,hδ,hp⟩ := hp 3 (Or.inr (Or.inr rfl))
    have he := congrArg (fun p : ℝ³ => ⟪F.N 5,p⟫) hp
    have hz (j : Fin 7) (hj : j ∈ s0x_S29 5) := F.zero 5 j hj
    simp only [inner_add_right,real_inner_smul_right,← F.hN 5,
      hz 1 (by decide),hz 4 (by decide),hz 5 (by decide),hz 6 (by decide)] at he
    have hh : 0 < -F.f 5 (x 3) := neg_pos.mpr (F.neg 5 3 (by decide))
    have hn : 0 < d * ⟪F.N 5,q⟫ := by
      linarith only [he,mul_pos hδ hh,mul_pos hα hh,mul_pos hβ hh,mul_pos hγ hh]
    rw [inner_neg_right]
    exact neg_neg_of_pos (pos_of_mul_pos_right hn hd.le)

/-- At the lower corner of the projection constraints, only the six
upper-edge inequalities need to be tested. -/
def Base1456LowerCorner (N : NF29 x) : Prop :=
  let u := max (-N.a0/N.h0) (-N.a2/N.h2)
  let v := -N.b2/N.h2
  ∀ i : Fin 3,
    let A := (![N.a0,N.a2,0] : Fin 3 → ℝ) i + (![N.h0,N.h2,1] : Fin 3 → ℝ) i*u
    let B := (![N.b0,N.b2,0] : Fin 3 → ℝ) i + (![N.h0,N.h2,1] : Fin 3 → ℝ) i*v
    N.t*A+(1-N.s)*B < N.t ∧ (1-N.t)*A+N.s*B < N.s

open Minimality.LexCell in
theorem isRupert_of_1456_lowerCorner (N : NF29 x) (hb : 0 < N.b0)
    (hc : Base1456LowerCorner N) : IsRupert (univ.image x) := by
  let u := max (-N.a0/N.h0) (-N.a2/N.h2)
  let v := -N.b2/N.h2
  let a : Fin 3 → ℝ := ![N.a0,N.a2,0]
  let b : Fin 3 → ℝ := ![N.b0,N.b2,0]
  let d : Fin 3 → ℝ := ![N.h0,N.h2,1]
  have hu : 0 < u := (div_pos (neg_pos.mpr N.ha0) N.hh0).trans_le (le_max_left _ _)
  have hv : 0 < v := div_pos (neg_pos.mpr N.hb2) N.hh2
  have hd (i : Fin 3) : 0 < d i := by
    fin_cases i
    · exact N.hh0
    · exact N.hh2
    · exact zero_lt_one
  have ha (i : Fin 3) : 0 ≤ a i+d i*u := by
    fin_cases i
    · change 0 ≤ N.a0+N.h0*u
      linarith only [(div_le_iff₀ N.hh0).mp (le_max_left (-N.a0/N.h0) (-N.a2/N.h2))]
    · change 0 ≤ N.a2+N.h2*u
      linarith only [(div_le_iff₀ N.hh2).mp (le_max_right (-N.a0/N.h0) (-N.a2/N.h2))]
    · simpa [a,d] using hu.le
  have hb' (i : Fin 3) : 0 ≤ b i+d i*v := by
    fin_cases i
    · exact (add_pos hb (mul_pos N.hh0 hv)).le
    · change 0 ≤ N.b2+N.h2*v
      linarith only [(div_mul_cancel₀ (-N.b2) N.hh2.ne')]
    · simpa [b,d] using hv.le
  have hr : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ i : Fin 3,
      0 < a i+d i*(u+e) ∧ 0 < b i+d i*(v+e) ∧
      N.t*(a i+d i*(u+e))+(1-N.s)*(b i+d i*(v+e)) < N.t ∧
      (1-N.t)*(a i+d i*(u+e))+N.s*(b i+d i*(v+e)) < N.s := by
    have he : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
    refine (Filter.eventually_all_finset (univ : Finset (Fin 3))).2 (fun i _ => ?_) |>.mono
      (fun _ hh i => hh i (mem_univ i))
    · have hh := hc i
      change N.t*(a i+d i*u)+(1-N.s)*(b i+d i*v) < N.t ∧
        (1-N.t)*(a i+d i*u)+N.s*(b i+d i*v) < N.s at hh
      filter_upwards [he, ev_lexPos3 (Or.inl (sub_pos.mpr hh.1) :
        LexPos3 (N.t-(N.t*(a i+d i*u)+(1-N.s)*(b i+d i*v)))
          (-(N.t*d i+(1-N.s)*d i)) 0),
        ev_lexPos3 (Or.inl (sub_pos.mpr hh.2) :
        LexPos3 (N.s-((1-N.t)*(a i+d i*u)+N.s*(b i+d i*v)))
          (-((1-N.t)*d i+N.s*d i)) 0)] with e he ht hs
      exact ⟨by linarith only [ha i,mul_pos (hd i) he],
        by linarith only [hb' i,mul_pos (hd i) he],
        by linarith only [ht],by linarith only [hs]⟩
  obtain ⟨e,he⟩ := hr.exists
  exact isRupert_of_1456_projection N (u+e) (v+e) he

open Minimality.LexCell in
/-- At the edge-36 axis only the 124 row and the two tied base
rows need an explicit choice of tilt. -/
private theorem isRupert_of_1456_axial_lex (N : NF29 x)
    (hD : N.D02 < N.P5) (hP : N.P5 < N.P4) (h015 : 0 < N.a0+N.s*N.h0)
    (tilt : ℝ³)
    (hspecial : ∀ i ∈ ({4,7,8} : Finset (Fin 9)),
      let F := s0x_fac29 N.facets
      LexPos3 ⟪F.N i,x 3-x 6⟫ ⟪F.N i,tilt⟫ ⟪F.N i,x 1-x 6⟫) :
    IsRupert (univ.image x) := by
  let tilt2 := x 1-x 6
  let F := s0x_fac29 N.facets
  let q := x 3-x 6
  let up : Finset (Fin 9) := {0,1,2,3,4,6,7,8}
  have hcyc : S0xCycUD s0x_S29 saturationBase1456Cycle up {5} := by decide
  have hsquare : 0 < N.D^2 := sq_pos_of_ne_zero N.hD
  have hP5 : 0 < N.P5 := by dsimp only [NF29.P5]; linarith only [N.hF4]
  have hsum : N.P5 < (N.s+N.t)*N.P5 := by
    simpa using mul_lt_mul_of_pos_right N.hst hP5
  have hsum' : (N.s+N.t)*N.P5 ≤ N.t*N.P4+N.s*N.P5 := by
    rw [add_mul,add_comm (N.s*N.P5)]
    exact add_le_add (mul_le_mul_of_nonneg_left hP.le N.ht.le) (le_refl _)
  have h0 : 0 < ⟪F.N 0,q⟫ := by
    rw [fourth0143_012_axial_facing N]
    exact mul_pos (by linarith only [hD.trans (hsum.trans_le hsum')]) hsquare
  have h1 : 0 < ⟪F.N 1,q⟫ := by
    rw [fourth0143_015_axial_facing N]
    exact mul_pos h015 hsquare
  have hup (i : Fin 9) (hi : i ∈ up) :
      LexPos3 ⟪F.N i,q⟫ ⟪F.N i,tilt⟫ ⟪F.N i,tilt2⟫ := by
    have hh : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
      simpa only [up,Finset.mem_insert,Finset.mem_singleton] using hi
    have hface (i : Fin 9) (h3 : 3 ∈ s0x_S29 i) (h6 : 6 ∉ s0x_S29 i) :
        0 < ⟪F.N i,q⟫ := by
      dsimp only [q]
      rw [← F.hN i,F.zero i 3 h3,zero_sub]
      exact neg_pos.mpr (F.neg i 6 h6)
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl h0
    · exact Or.inl h1
    · exact Or.inl (hface 2 (by decide) (by decide))
    · exact Or.inl (hface 3 (by decide) (by decide))
    · exact hspecial 4 (by decide)
    · exact Or.inl (hface 6 (by decide) (by decide))
    · exact hspecial 7 (by decide)
    · exact hspecial 8 (by decide)
  have hdown : ⟪F.N 5,q⟫ < 0 := by
    dsimp only [q]
    rw [← F.hN 5,F.zero 5 6 (by decide),sub_zero]
    exact F.neg 5 3 (by decide)
  let ray (e : ℝ) := q+e • tilt+e^2 • tilt2
  have hcell : ∀ᶠ e in 𝓝[>] (0 : ℝ), CellAt F up {5} (ray e) := by
    refine (Filter.eventually_all_finset up |>.2 fun i hi => ?_).and
      (Filter.eventually_all_finset ({5} : Finset (Fin 9)) |>.2 fun i hi => ?_)
    · filter_upwards [ev_lexPos3 (hup i hi)] with e he
      simpa only [ray,inner_add_right,real_inner_smul_right] using he
    · rw [Finset.mem_singleton.mp hi]
      filter_upwards [ev_lexPos3 (Or.inl (neg_pos.mpr hdown) :
        LexPos3 (-⟪F.N 5,q⟫) (-⟪F.N 5,tilt⟫) (-⟪F.N 5,tilt2⟫))] with e he
      simp only [ray,inner_add_right,real_inner_smul_right]
      linarith only [he]
  let g := x 6-x 1
  have hg0 : g ≠ 0 := sub_ne_zero.mpr (N.inj.ne (by decide : (6:Fin 7) ≠ 1))
  have htneg : 0 < -⟪g,tilt2⟫ := by
    have he : tilt2 = -g := by dsimp only [tilt2,g]; abel
    rw [he,inner_neg_right,neg_neg]
    exact real_inner_self_pos.mpr hg0
  have hlex : LexPos3 ⟪g,q⟫ ⟪g,tilt⟫ ⟪g,tilt2⟫ ∨
      LexPos3 (-⟪g,q⟫) (-⟪g,tilt⟫) (-⟪g,tilt2⟫) := by
    rcases lt_trichotomy ⟪g,q⟫ 0 with hn | hz | hp
    · exact Or.inr (Or.inl (neg_pos.mpr hn))
    · rcases lt_trichotomy ⟪g,tilt⟫ 0 with hn | hb | hp
      · exact Or.inr (Or.inr ⟨by rw [hz,neg_zero],Or.inl (neg_pos.mpr hn)⟩)
      · exact Or.inr (Or.inr ⟨by rw [hz,neg_zero],Or.inr ⟨by rw [hb,neg_zero],htneg⟩⟩)
      · exact Or.inl (Or.inr ⟨hz,Or.inl hp⟩)
    · exact Or.inl (Or.inl hp)
  have hne : ∀ᶠ e in 𝓝[>] (0 : ℝ), ⟪g,ray e⟫ ≠ 0 := by
    rcases hlex with hp | hn
    · filter_upwards [ev_lexPos3 hp] with e he
      exact (show 0 < ⟪g,ray e⟫ by simpa only [ray,inner_add_right,real_inner_smul_right] using he).ne'
    · filter_upwards [ev_lexPos3 hn] with e he
      have hn' : ⟪g,ray e⟫ < 0 := by
        simp only [ray,inner_add_right,real_inner_smul_right]
        linarith only [he]
      exact hn'.ne
  obtain ⟨e,ha,hn⟩ := (hcell.and hne).exists
  exact isRupert_of_closedCell (by decide) F N.inj
    (c := saturationBase1456Cycle) (by decide) hcyc ha ha.cellLe (saturationBase1456_robUni N _ hn)

open Minimality.LexCell in
/-- The edge-36 axis opens into 1456 when the two axial facings are strict. -/
theorem isRupert_of_1456_axial (N : NF29 x) (hD : N.D02 < N.P5) (hP : N.P5 < N.P4)
    (h015 : 0 < N.a0+N.s*N.h0) (h124 : 0 < N.b2+N.t*N.h2) :
    IsRupert (univ.image x) := by
  apply isRupert_of_1456_axial_lex N hD hP h015 (x 6-x 1)
  let F := s0x_fac29 N.facets
  have htie (i : Fin 9) (h3 : 3 ∈ s0x_S29 i) (h6 : 6 ∈ s0x_S29 i) (h1 : 1 ∉ s0x_S29 i) :
      LexPos3 ⟪F.N i,x 3-x 6⟫ ⟪F.N i,x 6-x 1⟫ ⟪F.N i,x 1-x 6⟫ := by
    rw [← F.hN i,← F.hN i,F.zero i 3 h3,F.zero i 6 h6,sub_self,zero_sub]
    exact Or.inr ⟨rfl,Or.inl (neg_pos.mpr (F.neg i 1 h1))⟩
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · apply Or.inl
    rw [fourth0143_124_axial_facing N]
    exact mul_pos h124 (sq_pos_of_ne_zero N.hD)
  · exact htie 7 (by decide) (by decide) (by decide)
  · exact htie 8 (by decide) (by decide) (by decide)

open Minimality.LexCell in
/-- The edge-36 view opens into the base quadrilateral when the
015 axis facing is positive and the 124 facing is nonnegative.
A second tilt opens 124 when equality holds. -/
theorem isRupert_of_1456_axial_weak124 (N : NF29 x) (ht : N.t < 1) (hD : N.D02 < N.P5) (hP : N.P5 < N.P4)
    (h015 : 0 < N.a0+N.s*N.h0) (h124 : 0 ≤ N.b2+N.t*N.h2) :
    IsRupert (univ.image x) := by
  apply isRupert_of_1456_axial_lex N hD hP h015 (x 4-x 1)
  let F := s0x_fac29 N.facets
  let q := x 3-x 6
  let tilt := x 4-x 1
  let tilt2 := x 1-x 6
  have hsquare : 0 < N.D^2 := sq_pos_of_ne_zero N.hD
  have h4 : 0 ≤ ⟪F.N 4,q⟫ := by
    rw [fourth0143_124_axial_facing N]
    exact mul_nonneg h124 hsquare.le
  have hzero (i : Fin 9) (h3 : 3 ∈ s0x_S29 i) (h6 : 6 ∈ s0x_S29 i) :
      ⟪F.N i,q⟫ = 0 := by
    dsimp only [q]
    rw [← F.hN i,F.zero i 3 h3,F.zero i 6 h6,sub_self]
  have h7 : 0 < ⟪F.N 7,tilt⟫ := by
    dsimp only [tilt]
    rw [← F.hN 7,F.zero 7 4 (by decide),zero_sub]
    exact neg_pos.mpr (F.neg 7 1 (by decide))
  have h8 : 0 < ⟪F.N 8,tilt⟫ := by
    have he : ⟪F.N 8,x 4-x 1⟫ = (1-N.t)*N.D^2 := by
      rw [← F.hN 8]
      change N.f356.f (x 4)-N.f356.f (x 1) = _
      dsimp only [NF29.f356,Face16.ofPoly]
      nf29_simp N
      simp only [det3c,NF29.D]
      ring
    exact he.symm ▸ mul_pos (sub_pos.mpr ht) hsquare
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · rcases lt_or_eq_of_le h4 with hp | hz
    · exact Or.inl hp
    · have htilt : ⟪F.N 4,tilt⟫ = 0 := by
        dsimp only [tilt]
        rw [← F.hN 4,F.zero 4 4 (by decide),F.zero 4 1 (by decide),sub_self]
      have hpos : 0 < ⟪F.N 4,tilt2⟫ := by
        dsimp only [tilt2]
        rw [← F.hN 4,F.zero 4 1 (by decide),zero_sub]
        exact neg_pos.mpr (F.neg 4 6 (by decide))
      exact Or.inr ⟨hz.symm,Or.inr ⟨htilt,hpos⟩⟩
  · exact Or.inr ⟨hzero 7 (by decide) (by decide),Or.inl h7⟩
  · exact Or.inr ⟨hzero 8 (by decide) (by decide),Or.inl h8⟩

private theorem saturation015_axis_pos_of_double_tie (N : NF29 x) (hs : N.s < 1)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1) :
    0 < N.a0+N.s*N.h0 := by
  have he : (N.s+N.t-1)*(N.a0+N.s*N.h0) =
      (1-N.s)*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t := by
    dsimp only [NF29.P0_sp] at htie
    dsimp only [NF29.D035_sp]
    linear_combination -N.s*htie
  exact pos_of_mul_pos_right (he.symm ▸ mul_pos (sub_pos.mpr hs) N.d035)
      (sub_pos.mpr N.hst).le

/-- On the double tie, the lower-corner test reduces to two axis
intercepts and the 56-edge inequality at vertex 3. -/
theorem base1456LowerCorner_iff_double_tie (N : NF29 x) (hs : N.s < 1)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1) :
    Base1456LowerCorner N ↔
      N.h2*N.b0-N.h0*N.b2 < N.h2 ∧ N.h0*N.a2-N.h2*N.a0 < N.h0 ∧
        (1-N.t)*(-N.a0/N.h0)+N.s*(-N.b2/N.h2) < N.s := by
  let u := -N.a0/N.h0
  let v := -N.b2/N.h2
  let A := N.a2+N.h2*u
  let B := N.b0+N.h0*v
  have hu : u*N.h0 = -N.a0 := div_mul_cancel₀ _ N.hh0.ne'
  have hv : v*N.h2 = -N.b2 := div_mul_cancel₀ _ N.hh2.ne'
  have hm : max (-N.a0/N.h0) (-N.a2/N.h2) = u := by
    apply max_eq_left
    apply (div_le_iff₀ N.hh2).2
    apply le_of_mul_le_mul_right _ N.hh0
    nlinarith only [N.hF5, mul_left_comm u N.h2 N.h0, congrArg (N.h2 * ·) hu]
  have huS : u < N.s := (div_lt_iff₀ N.hh0).2 (by
    linarith only [saturation015_axis_pos_of_double_tie N hs htie])
  have hA : A*N.h0 = N.h0*N.a2-N.h2*N.a0 := by
    linear_combination N.h2*hu
  have hB : B*N.h2 = N.h2*N.b0-N.h0*N.b2 := by
    linear_combination N.h0*hv
  have rows : Base1456LowerCorner N ↔
      ((1-N.s)*B < N.t ∧ N.s*B < N.s) ∧
      (N.t*A < N.t ∧ (1-N.t)*A < N.s) ∧
      (N.t*u+(1-N.s)*v < N.t ∧ (1-N.t)*u+N.s*v < N.s) := by
    have h0 : N.a0+N.h0*u = 0 := by linarith only [hu]
    have h2 : N.b2+N.h2*v = 0 := by linarith only [hv]
    unfold Base1456LowerCorner
    have h2' : N.b2+N.h2*(-N.b2/N.h2)=0 := h2
    simp only [hm, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, h0,h2', mul_zero,
      zero_add, add_zero, one_mul, Fin.forall_fin_zero, and_true]
    rfl
  rw [rows]
  change _ ↔ _ ∧ _ ∧ (1-N.t)*u+N.s*v < N.s
  constructor
  · rintro ⟨h0,h2,h3⟩
    refine ⟨?_,?_,h3.2⟩
    · rw [← hB]
      have hB1 : N.s*B < N.s*1 := by simpa only [mul_one] using h0.2
      simpa only [one_mul] using mul_lt_mul_of_pos_right
        (lt_of_mul_lt_mul_left hB1 N.hs.le) N.hh2
    · rw [← hA]
      have hA1 : N.t*A < N.t*1 := by simpa only [mul_one] using h2.1
      simpa only [one_mul] using mul_lt_mul_of_pos_right
        (lt_of_mul_lt_mul_left hA1 N.ht.le) N.hh0
  · rintro ⟨h0,h2,h3⟩
    have hB1 : B < 1 := lt_of_mul_lt_mul_right (by simpa only [hB,one_mul] using h0) N.hh2.le
    have hA1 : A < 1 := lt_of_mul_lt_mul_right (by simpa only [hA,one_mul] using h2) N.hh0.le
    have h3' : 0 < N.s*(N.t-(N.t*u+(1-N.s)*v)) := by
      nlinarith only [mul_pos (sub_pos.mpr hs) (sub_pos.mpr h3),
        mul_pos (sub_pos.mpr N.hst) (sub_pos.mpr huS)]
    refine ⟨⟨?_,by simpa using mul_lt_mul_of_pos_left hB1 N.hs⟩,
      ⟨by simpa using mul_lt_mul_of_pos_left hA1 N.ht,?_⟩,
      ⟨sub_pos.mp (pos_of_mul_pos_right h3' N.hs.le),h3⟩⟩
    · nlinarith only [N.hst,mul_lt_mul_of_pos_left hB1 (sub_pos.mpr hs)]
    · by_cases ht : N.t < 1
      · nlinarith only [N.hst,mul_lt_mul_of_pos_left hA1 (sub_pos.mpr ht)]
      · have hApos : 0 < A := by
          apply pos_of_mul_pos_right _ N.hh0.le
          rw [mul_comm N.h0 A,hA]
          exact N.hF5
        exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt ht)) hApos.le).trans_lt N.hs


/-- Failure at the 56 edge forces a quantitative gap from the 124 tie
whenever both axis projections stay below their outer vertices. -/
theorem base1456_124_gap_of_double_tie (N : NF29 x) (hs : N.s < 1) (ht : N.t < 1)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (hn : ¬ Base1456LowerCorner N)
    (h5 : N.h2*N.b0-N.h0*N.b2 < N.h2) (h4 : N.h0*N.a2-N.h2*N.a0 < N.h0) :
    N.s * (-(N.b2+N.t*N.h2)) ≥
      N.h2*(1-N.t)*(N.s-(-N.a0/N.h0)) ∧ N.b2+N.t*N.h2 < 0 := by
  let u := -N.a0/N.h0
  let v := -N.b2/N.h2
  have hf : N.s ≤ (1-N.t)*u+N.s*v := le_of_not_gt
    (fun hh => hn ((base1456LowerCorner_iff_double_tie N hs htie).2 ⟨h5,h4,hh⟩))
  have hv : v*N.h2 = -N.b2 := div_mul_cancel₀ _ N.hh2.ne'
  have hu : u < N.s := (div_lt_iff₀ N.hh0).2 (by
    linarith only [saturation015_axis_pos_of_double_tie N hs htie])
  have hg : N.h2*(1-N.t)*(N.s-u) ≤ N.s*(-(N.b2+N.t*N.h2)) := by
    nlinarith only [mul_le_mul_of_nonneg_right hf N.hh2.le, congrArg (N.s * ·) hv]
  refine ⟨hg,?_⟩
  have hp := (mul_pos (mul_pos N.hh2 (sub_pos.mpr ht)) (sub_pos.mpr hu)).trans_le hg
  exact neg_pos.mp (pos_of_mul_pos_right hp N.hs.le)

/-- On the two ties the 035 slope is positive and its direction
passes through the lower projection corner. -/
private theorem double_tie_035_axis (N : NF29 x)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1) :
    0 < fourth0143UpperSlope N ∧
      fourth0143UpperSlope N*(N.a0+N.s*N.h0) = (1-N.s)*N.h0 := by
  let r := fourth0143UpperSlope N
  let S := N.s+N.t-1
  have hS : 0 < S := sub_pos.mpr N.hst
  have hD : r*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t = S*N.h0 := by
    change r*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t = _ at h035
    dsimp only [S,NF29.P0_sp] at htie ⊢
    linear_combination h035+htie
  have hr : 0 < r := pos_of_mul_pos_left (hD.symm ▸ mul_pos hS N.hh0) N.d035.le
  have hface : S*(N.a0+N.s*N.h0) =
      (1-N.s)*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t := by
    dsimp only [S,NF29.D035_sp]
    dsimp only [NF29.P0_sp] at htie
    linear_combination -N.s*htie
  have hdir : r*(N.a0+N.s*N.h0) = (1-N.s)*N.h0 := by
    apply mul_right_cancel₀ hS.ne'
    linear_combination r*hface+(1-N.s)*hD
  exact ⟨hr,hdir⟩

/-- On the strict 124 side of the lower-facing cone, the two axis
projections lie inside their edges. Only vertex 3 can fail the test. -/
theorem base1456_axes_of_double_tie (N : NF29 x) (hs : N.s < 1)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (h124 : fourth0143UpperSlope N*(-(N.b2+N.t*N.h2)) < N.t*N.h2) :
    N.h2*N.b0-N.h0*N.b2 < N.h2 ∧ N.h0*N.a2-N.h2*N.a0 < N.h0 := by
  let r := fourth0143UpperSlope N
  obtain ⟨hr,hdir⟩ := double_tie_035_axis N h035 htie
  have hrow : (1-N.s)*(1-N.b0-N.t*N.h0) = N.t*(N.a0+N.s*N.h0) := by
    dsimp only [NF29.P0_sp] at htie
    linear_combination htie
  have hr0 : r*(1-N.b0-N.t*N.h0) = N.t*N.h0 := by
    apply mul_left_cancel₀ (sub_pos.mpr hs).ne'
    linear_combination r*hrow+N.t*hdir
  let Δ := N.t*N.h2-r*(-(N.b2+N.t*N.h2))
  have hΔ : 0 < Δ := sub_pos.mpr h124
  have h5 : r*(N.h2-(N.h2*N.b0-N.h0*N.b2)) = N.h0*Δ := by
    dsimp only [Δ]
    linear_combination N.h2*hr0
  have h4 : r*N.t*(N.h0-(N.h0*N.a2-N.h2*N.a0)) =
      N.h0*r*(N.b2*N.s+(1-N.h2-N.a2)*N.t-N.b2)+(1-N.s)*N.h0*Δ := by
    dsimp only [Δ]
    linear_combination N.h2*N.t*hdir
  exact ⟨sub_pos.mp (pos_of_mul_pos_right (h5.symm ▸ mul_pos N.hh0 hΔ) hr.le),
    sub_pos.mp (pos_of_mul_pos_right (h4.symm ▸
      add_pos (mul_pos (mul_pos N.hh0 hr) N.d234)
        (mul_pos (mul_pos (sub_pos.mpr hs) N.hh0) hΔ)) (mul_pos hr N.ht).le)⟩

/-- The base projection covers the strict 124 lower-facing sector
up to the single 56 edge at vertex 3. -/
theorem isRupert_of_double_tie_base56 (N : NF29 x) (hb : 0 < N.b0) (hs : N.s < 1)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (h124 : fourth0143UpperSlope N*(-(N.b2+N.t*N.h2)) < N.t*N.h2)
    (h56 : (1-N.t)*(-N.a0/N.h0)+N.s*(-N.b2/N.h2) < N.s) :
    IsRupert (univ.image x) := by
  obtain ⟨h5,h4⟩ := base1456_axes_of_double_tie N hs h035 htie h124
  exact isRupert_of_1456_lowerCorner N hb
    ((base1456LowerCorner_iff_double_tie N hs htie).2 ⟨h5,h4,h56⟩)

/-- The 015 axis facing is strict on the double tie, so a
positive 124 coefficient alone supplies the base-face cover. -/
theorem isRupert_of_1456_axial_double_tie (N : NF29 x) (hs : N.s < 1)
    (hD : N.D02 < N.P5) (hP : N.P5 < N.P4)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (h124 : 0 < N.b2+N.t*N.h2) : IsRupert (univ.image x) := by
  exact isRupert_of_1456_axial N hD hP (saturation015_axis_pos_of_double_tie N hs htie) h124

/-- The exact 124 tie is also covered by the base silhouette. -/
theorem isRupert_of_1456_axial_double_tie_weak124 (N : NF29 x) (ht : N.t < 1) (hs : N.s < 1)
    (hD : N.D02 < N.P5) (hP : N.P5 < N.P4)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (h124 : 0 ≤ N.b2+N.t*N.h2) : IsRupert (univ.image x) := by
  exact isRupert_of_1456_axial_weak124 N ht hD hP (saturation015_axis_pos_of_double_tie N hs htie) h124

/-- The open part of the double tie has strictly negative 124 coefficient. -/
theorem Chamber29Remaining.double_tie_124_coeff_neg (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hD : N.D02 < N.P5) (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (hnot : ¬ IsRupert (univ.image x)) : N.b2+N.t*N.h2 < 0 := by
  exact lt_of_not_ge (fun h124 => hnot
    (isRupert_of_1456_axial_double_tie_weak124 N hc.1 hs hD
      (h.double_negative_shape_bounds N hc).2.2.1 htie h124))

/-- A double-tie counterexample has nonpositive 124 coefficient.
In particular its joint depth gap at zero coupling is strict. -/
theorem Chamber29Remaining.double_tie_124_coeff_nonpos (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hD : N.D02 < N.P5) (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (hnot : ¬ IsRupert (univ.image x)) : N.b2+N.t*N.h2 ≤ 0 := by
  exact le_of_not_gt (fun h124 => hnot
    (isRupert_of_1456_axial_double_tie N hs hD (h.double_negative_shape_bounds N hc).2.2.1 htie h124))

/-- On the double tie, the two height certificates meet if the
far numerator exceeds the chart denominator times the ratio of their
negative height-zero intercepts. This test contains no metric variable. -/
theorem Chamber29Remaining.rupert_of_double_tie_height_handoff (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hf : Fourth0143LowerFacings N) (hD : N.D02 < N.P5)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (horder : let S := N.s+N.t-1
      let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let K := N.t*(N.h0-1)+p
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
      let F := N.s*N.b0-N.t*N.a0
      let Q := K+fourth0143UpperSlope N*F
      let T := N.D234
      let M := T*(N.t*N.h0+N.b0)-S*(N.t*N.h2+N.b2)
      let B := N.b0*T*(1-N.s)+S*(K*N.b2-N.t*N.b0*N.h2)
      let v := saturationLowerLimitMin N
      S*N.t*(Q+d*v*N.b0)*saturation012035Slope N ≤
        Q*(N.h0-1)*(Q*M+d*v*B)) : IsRupert (univ.image x) := by
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let F := N.s*N.b0-N.t*N.a0
  let Q := K+fourth0143UpperSlope N*F
  let S := N.s+N.t-1
  let T := N.D234
  let M := T*(N.t*N.h0+N.b0)-S*(N.t*N.h2+N.b2)
  let B := N.b0*T*(1-N.s)+S*(K*N.b2-N.t*N.b0*N.h2)
  let v := saturationLowerLimitMin N
  have hp : p < N.t := by dsimp only [p]; linarith only [htie,hs]
  have hr := (h.lowP0_lowerSlope_view N hc hs hp hf).1.trans
    (fourth0143_lowerSlope_lt_upperSlope N hf)
  rcases lt_or_ge (saturation012035Slope N) 0 with hneg | hnon
  · have hP := (h.double_negative_shape_bounds N hc).2.2.1
    have hdel0 : 0 < N.del0 := by dsimp only [NF29.del0]; linarith only [N.t345_0]
    have hdel2 : 0 < N.del2 := by dsimp only [NF29.del2]; linarith only [N.t345_2]
    exact isRupert_of_chamberTriangle015Cell N
      (chamberTriangle015Cell_of_012035_negative_chart_cover N hs hr hD hP hdel0 hdel2 hneg h035 htie)
  · obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
    have hh := hh2.trans hh20
    have hK : 0 < K := add_pos (mul_pos N.ht (sub_pos.mpr hh))
      (fourth0143_P0_pos N h.1.2.1)
    have hF : 0 < F := sub_pos.mpr
      ((mul_neg_of_pos_of_neg N.ht N.ha0).trans (mul_pos N.hs h.1.2.1))
    have hQ : 0 < Q := add_pos hK (mul_pos hr hF)
    have hm := h.saturationCovector_metric_domain N hc hs hp hf he
    have hd : 0 < d := (mul_nonneg hr.le hm.1).trans_lt hm.2.2.2.1
    have hv : 0 ≤ v := (saturationLowerLimitMin_bounds N hc.1 hs).1
    have hi : 0 ≤ S*N.t*(Q+d*v*N.b0) :=
      mul_nonneg (mul_pos (sub_pos.mpr N.hst) N.ht).le
        (add_nonneg hQ.le (mul_nonneg (mul_nonneg hd.le hv) h.1.2.1.le))
    have hfar : 0 ≤ Q*M+d*v*B :=
      nonneg_of_mul_nonneg_right ((mul_nonneg hi hnon).trans horder)
        (mul_pos hQ (sub_pos.mpr hh))
    exact h.rupert_of_saturationRayPoint N hc hs hp hf he
      (h.saturationRayPoint_of_lowerLimit_tieFarNumerator N hc hs hf he h035 htie hfar)

/-- Either the chart threshold or the 124 threshold can reach
the range where the far joint cover begins. -/
theorem Chamber29Remaining.rupert_of_double_tie_height_handoff_max (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hf : Fourth0143LowerFacings N) (hD : N.D02 < N.P5)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (horder : N.b2+N.t*N.h2 < 0 → let S := N.s+N.t-1
      let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let K := N.t*(N.h0-1)+p
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
      let F := N.s*N.b0-N.t*N.a0
      let Q := K+fourth0143UpperSlope N*F
      let T := N.D234
      let M := T*(N.t*N.h0+N.b0)-S*(N.t*N.h2+N.b2)
      let B := N.b0*T*(1-N.s)+S*(K*N.b2-N.t*N.b0*N.h2)
      let v := saturationLowerLimitMin N
      let I := S*N.t*(Q+d*v*N.b0)
      let Y := Q*M+d*v*B
      I*saturation012035Slope N ≤ Q*(N.h0-1)*Y ∨
        0 ≤ N.t*Y+I*(N.b2+N.t*N.h2)) : IsRupert (univ.image x) := by
  by_contra hnot
  have h124 := h.double_tie_124_coeff_neg N hc hs hD htie hnot
  rcases horder h124 with hchart | hbase
  · exact hnot (h.rupert_of_double_tie_height_handoff N hc hs hf hD he h035 htie hchart)
  · let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let K := N.t*(N.h0-1)+p
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
    let F := N.s*N.b0-N.t*N.a0
    let Q := K+fourth0143UpperSlope N*F
    let S := N.s+N.t-1
    let T := N.D234
    let M := T*(N.t*N.h0+N.b0)-S*(N.t*N.h2+N.b2)
    let B := N.b0*T*(1-N.s)+S*(K*N.b2-N.t*N.b0*N.h2)
    let v := saturationLowerLimitMin N
    let I := S*N.t*(Q+d*v*N.b0)
    let Y := Q*M+d*v*B
    have hp : p < N.t := by dsimp only [p]; linarith only [htie,hs]
    have hr := (h.lowP0_lowerSlope_view N hc hs hp hf).1.trans
      (fourth0143_lowerSlope_lt_upperSlope N hf)
    obtain ⟨hh2,hh20⟩ := h.double_negative_unit_height_cut N hc hs
    have hK : 0 < K := add_pos (mul_pos N.ht (sub_pos.mpr (hh2.trans hh20)))
      (fourth0143_P0_pos N h.1.2.1)
    have hF : 0 < F := sub_pos.mpr
      ((mul_neg_of_pos_of_neg N.ht N.ha0).trans (mul_pos N.hs h.1.2.1))
    have hQ : 0 < Q := add_pos hK (mul_pos hr hF)
    have hm := h.saturationCovector_metric_domain N hc hs hp hf he
    have hd : 0 < d := (mul_nonneg hr.le hm.1).trans_lt hm.2.2.2.1
    have hv : 0 ≤ v := (saturationLowerLimitMin_bounds N hc.1 hs).1
    have hi : 0 < I := mul_pos (mul_pos (sub_pos.mpr N.hst) N.ht)
      (add_pos_of_pos_of_nonneg hQ (mul_nonneg (mul_nonneg hd.le hv) h.1.2.1.le))
    change 0 ≤ N.t*Y+I*(N.b2+N.t*N.h2) at hbase
    have hY : 0 ≤ Y := nonneg_of_mul_nonneg_right
      (by linarith only [hbase,mul_neg_of_pos_of_neg hi h124]) N.ht
    exact hnot (h.rupert_of_saturationRayPoint N hc hs hp hf he
      (h.saturationRayPoint_of_lowerLimit_tieFarNumerator N hc hs hf he h035 htie hY))

/-- The height-order comparison is only needed on the
strictly negative 124 side. The other side has the base view. -/
theorem Chamber29Remaining.rupert_of_double_tie_height_handoff_124 (N : NF29 x)
    (h : Chamber29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (hf : Fourth0143LowerFacings N) (hD : N.D02 < N.P5)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (horder : N.b2+N.t*N.h2 < 0 → let S := N.s+N.t-1
      let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let K := N.t*(N.h0-1)+p
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
      let F := N.s*N.b0-N.t*N.a0
      let Q := K+fourth0143UpperSlope N*F
      let T := N.D234
      let M := T*(N.t*N.h0+N.b0)-S*(N.t*N.h2+N.b2)
      let B := N.b0*T*(1-N.s)+S*(K*N.b2-N.t*N.b0*N.h2)
      let v := saturationLowerLimitMin N
      S*N.t*(Q+d*v*N.b0)*saturation012035Slope N ≤
        Q*(N.h0-1)*(Q*M+d*v*B)) : IsRupert (univ.image x) := by
  exact h.rupert_of_double_tie_height_handoff_max N hc hs hf hD he h035 htie
    (fun hn => Or.inl (horder hn))

/-- The finite test for either rim is equivalent to the pointwise
guard in the active Type 29 residue. -/
theorem chamberSaturationRayPoint_iff_affine (N : NF29 x) :
    let e := -⟪x 3-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
    let C := ⟪x 5-x 6,x 5-x 6⟫/⟪x 4-x 6,x 4-x 6⟫
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    let W := -d+fourth0143UpperSlope N*e
    ChamberSaturationRayPoint N ↔
      SaturationPointAffine N saturationCovector01465Cycle {0,2,3,4,6,7,8} e W C ∨
      SaturationPointAffine N saturationCovector02465Cycle {2,3,6,7,8} e W C := by
  intro e C d W
  change SaturationRayMenu N e W C C ↔ _
  unfold SaturationRayMenu
  exact or_congr
    (saturationPointAffine_iff N _ _ _ (by decide) (by decide) e W C).symm
    (saturationPointAffine_iff N _ _ _ (by decide) (by decide) e W C).symm

/-- Metric restrictions from the closed 0143 axial interval. These
apply in low P0 once the three strict lower-ray facings hold. -/
def LowP0AxialResidual29 (N : NF29 x) : Prop :=
  let u := x 3-x 6
  let v := x 4-x 6
  let w := x 5-x 6
  let z := fun i => ⟪x i,v⟫;
  -fourth0143LowerSlope N*⟪u,x 1-x 4⟫ ≤ z 1-z 4 ∧
    (z 4 ≤ z 1 ∧ (z 1 = z 4 → ⟪u,v⟫ = 0 ∧ ⟪u,w⟫ = 0)) ∧
    Fourth0143CouplingBound N ∧ (z 1 = z 4 → Fourth0143TieFifthBand N) ∧
    (Fourth0143AxialChecks N (fourth0143LowerSlope N) ∧
      Fourth0143AxialChecks N (fourth0143UpperSlope N)) ∧
    (let r := fourth0143UpperSlope N
     (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
            (r-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0 →
          ⟪u,v⟫ = 0 ∧ ⟪v,v⟫ = fourth0143LowerSlope N*⟪u,u⟫ ∧
            ⟪x 1-x 4,v⟫+r*⟪u,x 1-x 4⟫ = r*⟪u,u⟫-⟪v,v⟫ ∧
            (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
              (⟪w,v⟫+r*⟪u,w⟫) = -((1-N.t)*(-N.a0)-N.s*N.b0)*⟪v,v⟫ ∧
            ((1-N.t)*(-N.a0)-N.s*N.b0)^2*⟪v,v⟫^2 <
              (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)^2*
                ⟪w,w⟫*(⟪v,v⟫+r^2*⟪u,u⟫) ∧
            (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
              (1-N.s)*⟪w,w⟫ ≤ N.s*((1-N.t)*(-N.a0)-N.s*N.b0)*⟪v,v⟫ ∧
            (0 ≤ -⟪u,w⟫ ∧ 0 < ⟪w,w⟫ ∧
              (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
                (N.s*r*(-⟪u,w⟫)+(1-N.s)*⟪w,w⟫) ≤
                N.s*((1-N.t)*(-N.a0)-N.s*N.b0)*⟪v,v⟫) ∧
            z 4 < z 1 ∧ (r*(N.a0+N.s*N.h0) = (1-N.s)*N.h0 ∨
              r*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t = (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0 ∨
              r*(-(N.b2+N.t*N.h2)) = N.t*N.h2) ∧
            (N.s+N.t-1)*(N.b2+N.t*(N.h2-1)) < N.D234*(1-N.t) ∧
            (N.D234 ≤ NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t →
              (NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t-N.D234)*N.b0 ≤
                (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
                  (N.b0-N.b2+N.t*(N.h0-N.h2))) ∧
            ¬ (Chamber0123SaturationCover N ∨ Chamber1235SaturationCover N ∨ Chamber01463TrimmedPlane N) ∧
            SaturationCovectorMetricDomain N ∧ ¬ ChamberSaturationRayPoint N) ∧
    (let k := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
     let r := fourth0143LowerSlope N*(1+N.b0/k)
     (1-N.s)*N.h0 ≤ r*(N.a0+N.s*N.h0) ∨
       (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0 ≤ r*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t ∨
       N.t*N.h2 ≤ r*(-(N.b2+N.t*N.h2)))

/-- Extra restrictions in the double-negative 0153 sector below both cap
walls. The shape, upper-pentagon, and metric tests apply conditionally. -/
def BelowCapWallsResidual29 (N : NF29 x) : Prop :=
  ¬ Chamber0143CriticalFacings N ∧ ¬ Chamber0143ThirdCriticalFacings N ∧
    FourthFifthHeightBand N ∧
    (NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t → LowP0ShapeResidual29 N) ∧
    Upper02143Residual29 N ∧ FourthEdgeResidual29 N ∧
    (NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t →
      Fourth0143LowerFacings N → LowP0AxialResidual29 N)

/-- The outstanding chamber conditions after the nine admissible-face
tests and the 0143 wide-pair cover. The below-wall sector carries extra
restrictions when its defining hypotheses hold. -/
def Hole29Remaining (N : NF29 x) : Prop :=
  Chamber29Remaining N ∧
    (∀ i : Fin 9, ¬ (admissibleViews (univ.image x) ((s0x_S29 i).image x)).Nonempty) ∧
    ¬ Chamber0143WidePair N ∧ ¬ ChamberTriangle015Cell N ∧ ¬ Base1456LowerCorner N ∧
    (ChamberFifth0153 N → N.s < 1 → BelowCapWallsResidual29 N)

/-- In the strict 124 lower-facing sector of the double tie, the
base exclusion forces a quantitative gap from zero 124 coefficient. -/
theorem Hole29Remaining.double_tie_base_gap (N : NF29 x) (h : Hole29Remaining N)
    (hs : N.s < 1) (ht : N.t < 1)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (h124 : fourth0143UpperSlope N*(-(N.b2+N.t*N.h2)) < N.t*N.h2) :
    N.s * (-(N.b2+N.t*N.h2)) ≥
      N.h2*(1-N.t)*(N.s-(-N.a0/N.h0)) ∧ N.b2+N.t*N.h2 < 0 := by
  obtain ⟨h5,h4⟩ := base1456_axes_of_double_tie N hs h035 htie h124
  exact base1456_124_gap_of_double_tie N hs ht htie h.2.2.2.2.1 h5 h4

/-- After excluding the 1456 projection, the normalized 124 facing
occupies a strip of width `(s+t-1)/(s*t)`, including the upper equality. -/
theorem Hole29Remaining.double_tie_124_strip (N : NF29 x) (h : Hole29Remaining N)
    (hs : N.s < 1) (ht : N.t < 1)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (h124 : fourth0143UpperSlope N*(-(N.b2+N.t*N.h2)) ≤ N.t*N.h2) :
    N.h2*(1-N.s)*(1-N.t) ≤ N.s*fourth0143UpperSlope N*(-(N.b2+N.t*N.h2)) := by
  let r := fourth0143UpperSlope N
  rcases lt_or_eq_of_le h124 with hlt | heq
  · obtain ⟨hr,hdir⟩ := double_tie_035_axis N h035 htie
    let u := -N.a0/N.h0
    have hu : u*N.h0 = -N.a0 := div_mul_cancel₀ _ N.hh0.ne'
    have hru : r*(N.s-u) = 1-N.s := by
      apply mul_right_cancel₀ N.hh0.ne'
      linear_combination hdir-r*hu
    have hg := mul_le_mul_of_nonneg_right (h.double_tie_base_gap N hs ht h035 htie hlt).1 hr.le
    change N.h2*(1-N.t)*(N.s-u)*r ≤ N.s*(-(N.b2+N.t*N.h2))*r at hg
    nlinarith only [hg, congrArg (N.h2*(1-N.t) * ·) hru]
  · change r*(-(N.b2+N.t*N.h2)) = N.t*N.h2 at heq
    nlinarith only [congrArg (N.s * ·) heq, mul_pos N.hh2 (sub_pos.mpr N.hst)]

/-- The edge-56 failure sharpens the ceiling on the normalized
vertex-2 direction even at lower-facing 124 equality. -/
theorem Hole29Remaining.double_tie_lateral_ceiling56 (N : NF29 x)
    (h : Hole29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (h124 : fourth0143UpperSlope N*(-(N.b2+N.t*N.h2)) ≤ N.t*N.h2) :
    let r := fourth0143UpperSlope N
    let L := N.t+(1-N.s)*(1-N.t)/(N.s*r)
    N.b2/(N.h2-1) < -(L*N.h0)/(N.h0-1) := by
  intro r L
  obtain ⟨hr,_⟩ := double_tie_035_axis N h035 htie
  obtain ⟨hh2,hh20⟩ := h.1.double_negative_unit_height_cut N hc hs
  have hh0 := hh2.trans hh20
  have hsr : 0 < N.s*r := mul_pos N.hs hr
  have hL : 0 < L := add_pos N.ht
    (div_pos (mul_pos (sub_pos.mpr hs) (sub_pos.mpr hc.1)) hsr)
  have hLr : L*(N.s*r) = N.t*(N.s*r)+(1-N.s)*(1-N.t) := by
    dsimp only [L]
    rw [add_mul,div_mul_cancel₀ _ hsr.ne']
  have hstrip := h.double_tie_124_strip N hs hc.1 h035 htie h124
  have hb : N.b2 ≤ -(L*N.h2) := by
    apply le_of_mul_le_mul_right _ hsr
    nlinarith only [hstrip, congrArg (N.h2 * ·) hLr]
  apply (div_lt_div_iff₀ (sub_pos.mpr hh2) (sub_pos.mpr hh0)).2
  have h₁ := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hh0.le)
  exact h₁.trans_lt (by nlinarith only [mul_pos hL (sub_pos.mpr hh20)])

/-- Use the sharper 56 cutoff on the normalized direction line. -/
theorem Hole29Remaining.double_tie_direction_ceiling56 (N : NF29 x)
    (h : Hole29Remaining N) (hc : ChamberFifth0153 N) (hs : N.s < 1)
    (he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
      (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0)
    (h035 : fourth0143UpperSlope N*NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t =
      (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)
    (htie : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t = N.s+N.t-1)
    (h124 : fourth0143UpperSlope N*(-(N.b2+N.t*N.h2)) ≤ N.t*N.h2) :
    let S := N.s+N.t-1
    let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let F := N.s*N.b0-N.t*N.a0
    let r := fourth0143UpperSlope N
    let Q := K+r*F
    let A := K*r*(N.b0+N.t*(N.h0-1))+F*N.t*(N.h0-1)
    let B := K*Q+N.b0*(N.h0-1)*(1-N.s)
    let L := N.t+(1-N.s)*(1-N.t)/(N.s*r)
    (1-N.a2-N.h2)/(N.h2-1) < (S*(K*r+F)-B*(L*N.h0/(N.h0-1)))/A := by
  intro S K F r Q A B L
  obtain ⟨hr,_⟩ := double_tie_035_axis N h035 htie
  obtain ⟨hh2,hh20⟩ := h.1.double_negative_unit_height_cut N hc hs
  obtain ⟨hA,hB,hline⟩ := saturation_vertex2_direction_line N h.1.1.2.1 hh2
    (hh2.trans hh20) hs hr he h035 htie
  have hA' : 0 < A := hA
  have hB' : 0 < B := hB
  have hbound := mul_lt_mul_of_pos_left (h.double_tie_lateral_ceiling56 N hc hs h035 htie h124) hB'
  change B*(N.b2/(N.h2-1)) < B*(-(L*N.h0)/(N.h0-1)) at hbound
  change B*(N.b2/(N.h2-1)) =
    A*((1-N.a2-N.h2)/(N.h2-1))-S*(K*r+F) at hline
  apply (lt_div_iff₀ hA').2
  rw [neg_div] at hbound
  linarith only [hline,hbound]

end Minimality.H29
