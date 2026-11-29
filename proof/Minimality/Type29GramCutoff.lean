module

public import Minimality.Type29HoleReduce

@[expose] public section

/-! The exact upper end of the possible metric residue in the 015 × 023 four-rim cell. -/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality.Gen Minimality.GenQuad Minimality.H21 Minimality.NF29 Minimality.H29K1 Minimality.H29S

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

private def rim015023 : ZMod 4 → Fin 7 := ![0, 1, 4, 2]

/-- Affine chamber of the four-rim tilt of the 015 × 023 view. -/
def GramCutoffCell (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let u := N.u015_023 x
  N.dG < 0 ∧
    (∀ i ∈ ({0, 4} : Finset (Fin 9)), 0 < ⟪F.N i, u⟫) ∧
    (∀ i ∈ ({3, 5, 6, 7, 8} : Finset (Fin 9)), ⟪F.N i, u⟫ < 0)

private theorem lexAny_of_cutoff_clauses (N : NF29 x) (hc : GramCutoffCell N)
    (hA : LexClause (x 1) (x 2) (x 0) (x 4) (N.u015_023 x) (x 4 - x 0) 0)
    (hB : LexClause (x 0) (x 4) (x 1) (x 2) (N.u015_023 x) (x 4 - x 0) 0) :
    LexAny29 (s0x_fac29 N.facets) := by
  let F := s0x_fac29 N.facets
  let u := N.u015_023 x
  let tilt := x 4 - x 0
  have hzero (i : Fin 9) (hi : i = 1 ∨ i = 2) : ⟪F.N i, u⟫ = 0 := by
    rcases hi with rfl | rfl
    · rw [← show F.f 1 (x 3 + u) - F.f 1 (x 3) = ⟪F.N 1, u⟫ by rw [F.hN, add_sub_cancel_left]]
      exact N.f015_u015_023
    · rw [← show F.f 2 (x 3 + u) - F.f 2 (x 3) = ⟪F.N 2, u⟫ by rw [F.hN, add_sub_cancel_left]]
      exact N.f023_u015_023
  have htilt (i : Fin 9) (hi : i = 1 ∨ i = 2) : ⟪F.N i, tilt⟫ < 0 := by
    rw [show ⟪F.N i, tilt⟫ = F.f i (x 4) - F.f i (x 0) from (F.hN i (x 4) (x 0)).symm]
    rcases hi with rfl | rfl
    · rw [F.zero 1 0 (by decide), sub_zero]
      exact F.neg 1 4 (by decide)
    · rw [F.zero 2 0 (by decide), sub_zero]
      exact F.neg 2 4 (by decide)
  refine lexAny_of_clauses F (le_refl 4) (c := rim015023) (by decide)
    (U := {0, 4}) (Dn := {1, 2, 3, 5, 6, 7, 8}) (by decide) u tilt 0 ?_ ?_ ?_
  · intro i hi
    exact Or.inl (hc.2.1 i hi)
  · intro i hi
    by_cases h : i = 1 ∨ i = 2
    · exact Or.inr ⟨by rw [hzero i h, neg_zero], Or.inl (neg_pos.mpr (htilt i h))⟩
    · have hm : i ∈ ({3, 5, 6, 7, 8} : Finset (Fin 9)) := by
        simp only [mem_insert, mem_singleton] at hi ⊢
        tauto
      exact Or.inl (neg_pos.mpr (hc.2.2 i hm))
  · exact clauses_four (p := fun i => x (rim015023 i)) hA hB

private theorem lexAny_of_cutoff_depths (N : NF29 x) (hc : GramCutoffCell N)
    (h01 : 0 < ⟪x 0 - x 1, N.u015_023 x⟫)
    (h24 : 0 < ⟪x 2 - x 4, N.u015_023 x⟫) :
    LexAny29 (s0x_fac29 N.facets) := by
  rw [inner_sub_left, sub_pos] at h01 h24
  apply lexAny_of_cutoff_clauses N hc
  · apply lexClause_of_notM
    intro h
    exact (not_lt_of_ge h.2.2.2) h24
  · apply lexClause_of_notM
    intro h
    exact (not_lt_of_ge h.1) h01

/-- The front diagonal removes one of the two failure cones on the four-rim chamber. -/
theorem cone015023_of_not_lexAny (N : NF29 x) (hc : GramCutoffCell N)
    (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    let u := N.u015_023 x
    ⟪x 0, u⟫ ≤ ⟪x 1, u⟫ ∧ ⟪x 0, u⟫ ≤ ⟪x 2, u⟫ ∧
      ⟪x 4, u⟫ ≤ ⟪x 1, u⟫ ∧ ⟪x 4, u⟫ ≤ ⟪x 2, u⟫ := by
  by_contra hm
  have hu : N.u015_023 x ≠ 0 := by
    intro hz
    have hpos := hc.2.1 0 (by decide)
    change 0 < ⟪(s0x_fac29 N.facets).N 0, N.u015_023 x⟫ at hpos
    rw [hz, inner_zero_right] at hpos
    exact (lt_irrefl 0) hpos
  exact hn (lexAny_of_cutoff_clauses N hc (lexClause_of_frontOf hu hf) (lexClause_of_notM hm))

/-- The constant term of a depth comparison after removing the axial contribution. -/
noncomputable def gramDepthOffset (axis d u : ℝ³) (hd hu : ℝ) : ℝ :=
  ⟪d - hd • axis, u - hu • axis⟫ +
    hd * ⟪axis, u - hu • axis⟫ + hu * ⟪d - hd • axis, axis⟫

theorem gramDepth_eq (axis d u : ℝ³) (hd hu : ℝ) :
    ⟪d, u⟫ = gramDepthOffset axis d u hd hu + hd * hu * ⟪axis, axis⟫ := by
  simp only [gramDepthOffset, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  ring

/-- Exact upper endpoint of the metric interval left by the two strict depth comparisons. -/
noncomputable def gramCutoff015023 (N : NF29 x) : ℝ :=
  let axis := x 3 - x 6
  let u := N.u015_023 x
  let hu := -(N.h0 * N.dG)
  max (-gramDepthOffset axis (x 0 - x 1) u N.h0 hu / (N.h0 * hu))
    (-gramDepthOffset axis (x 2 - x 4) u N.h2 hu / (N.h2 * hu))

theorem lexAny_of_gramCutoff015023 (N : NF29 x) (hc : GramCutoffCell N)
    (ht : gramCutoff015023 N < ⟪x 3 - x 6, x 3 - x 6⟫) :
    LexAny29 (s0x_fac29 N.facets) := by
  let hu := -(N.h0 * N.dG)
  have hhu : 0 < hu := neg_pos.mpr (mul_neg_of_pos_of_neg N.hh0 hc.1)
  have h0 := mul_pos N.hh0 hhu
  have h2 := mul_pos N.hh2 hhu
  rw [gramCutoff015023, max_lt_iff] at ht
  have h01 := (div_lt_iff₀ h0).mp ht.1
  have h24 := (div_lt_iff₀ h2).mp ht.2
  apply lexAny_of_cutoff_depths N hc
  · rw [gramDepth_eq (x 3 - x 6) _ _ N.h0 hu]
    nlinarith only [h01]
  · rw [gramDepth_eq (x 3 - x 6) _ _ N.h2 hu]
    nlinarith only [h24]

/-- On this chamber the remaining type-29 cases obey the exact upper bound. -/
theorem gram_le_cutoff_of_hole29R7 (N : NF29 x) (h : Hole29R7 x N) (hc : GramCutoffCell N) :
    ⟪x 3 - x 6, x 3 - x 6⟫ ≤ gramCutoff015023 N := by
  exact le_of_not_gt (fun ht =>
    (hole29_of_hole29R7 h).2.2.2.2.2.1 (lexAny_of_gramCutoff015023 N hc ht))

/-- These three residual vectors are combinations of the transverse corner axes.
This accounts for the dependence of the cutoff on the other five Gram entries. -/
theorem gramCutoff015023_transverse (N : NF29 x) :
    let a := x 3 - x 6
    let b := x 4 - x 6
    let c := x 5 - x 6
    let u := N.u015_023 x
    ∀ d ∈ ({x 0 - x 1 - N.h0 • a, x 2 - x 4 - N.h2 • a,
      u + (N.h0 * N.dG) • a} : Set ℝ³), ∃ p q : ℝ, d = p • b + q • c := by
  dsimp only
  have hS : S_sp N.s N.t ≠ 0 := (sub_pos.mpr N.hst).ne'
  have hbase (p q h : ℝ) :
      p • (x 4 - x 6) + q • (x 5 - x 6) - (p + q + h) • (x 1 - x 6) =
      (p - (p + q + h) * (N.s / S_sp N.s N.t)) • (x 4 - x 6) +
      (q - (p + q + h) * (N.t / S_sp N.s N.t)) • (x 5 - x 6) := by
    have he : x 1 - x 6 = (N.s / S_sp N.s N.t) • (x 4 - x 6) +
        (N.t / S_sp N.s N.t) • (x 5 - x 6) := by
      rw [div_eq_inv_mul N.s, div_eq_inv_mul N.t, ← smul_smul, ← smul_smul, ← smul_add,
        ← (nf29_q_coords N).2.1, smul_smul, inv_mul_cancel₀ hS, one_smul]
    rw [he]
    module
  intro d hd
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
  rcases hd with rfl | rfl | rfl
  · refine ⟨_, _, Eq.trans ?_ (hbase N.a0 N.b0 N.h0)⟩
    nf29_vec N
  · refine ⟨_, _, Eq.trans ?_ (hbase (N.a2 - 1) N.b2 N.h2)⟩
    nf29_vec N
  · let k := N.a0 * (1 - N.h2) + N.a2 * N.h0
    refine ⟨_, _, Eq.trans ?_ (hbase (k * N.a0 - N.a0 * N.a2) (k * N.b0 - N.a0 * N.b2)
      (-(N.h0 * N.dG)))⟩
    dsimp [NF29.u015_023, NF29.dG, k]
    nf29_vec N

/-- Schur lower endpoint for the variable diagonal in a corner Gram matrix. -/
noncomputable def gramSchurFloor (a b c : ℝ³) : ℝ :=
  let B := ⟪b, b⟫
  let C := ⟪c, c⟫
  let D := ⟪b, c⟫
  let P := ⟪a, b⟫
  let Q := ⟪a, c⟫
  (C * P ^ 2 - 2 * D * P * Q + B * Q ^ 2) / (B * C - D ^ 2)

theorem gramSchurFloor_lt (a b c : ℝ³)
    (hdet : ⟪b, b⟫ * ⟪c, c⟫ - ⟪b, c⟫ ^ 2 ≠ 0)
    (hind : ∀ p q : ℝ, a - p • b - q • c ≠ 0) :
    gramSchurFloor a b c < ⟪a, a⟫ := by
  let B := ⟪b, b⟫
  let C := ⟪c, c⟫
  let D := ⟪b, c⟫
  let P := ⟪a, b⟫
  let Q := ⟪a, c⟫
  let δ := B * C - D ^ 2
  let p := (C * P - D * Q) / δ
  let q := (B * Q - D * P) / δ
  have h : 0 < ⟪a - p • b - q • c, a - p • b - q • c⟫ :=
    real_inner_self_pos.mpr (hind p q)
  have hb : p * B + q * D = P := by
    dsimp only [p, q]
    field_simp [show δ ≠ 0 from hdet]
    dsimp only [δ]
    ring
  have hc : p * D + q * C = Q := by
    dsimp only [p, q]
    field_simp [show δ ≠ 0 from hdet]
    dsimp only [δ]
    ring
  have he : p * P + q * Q = gramSchurFloor a b c := by
    change p * P + q * Q = (C * P ^ 2 - 2 * D * P * Q + B * Q ^ 2) / δ
    dsimp only [p, q]
    field_simp [show δ ≠ 0 from hdet]
    ring
  rw [← he]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    ← real_inner_comm b a, ← real_inner_comm c a, ← real_inner_comm c b] at h
  change 0 < ⟪a, a⟫ - p * P - q * Q - (p * P - p * (p * B) - p * (q * D)) -
    (q * Q - q * (p * D) - q * (q * C)) at h
  nlinarith only [h, congrArg (p * ·) hb, congrArg (q * ·) hc]

/-- The Gram entry in a type-29 normal form is strictly above the Schur floor. -/
theorem gramSchurFloor_lt_nf29 (N : NF29 x) :
    gramSchurFloor (x 3 - x 6) (x 4 - x 6) (x 5 - x 6) < ⟪x 3 - x 6, x 3 - x 6⟫ := by
  let a := x 3 - x 6
  let b := x 4 - x 6
  let c := x 5 - x 6
  have hdet : det3 a b c ≠ 0 := by
    dsimp only [a, b, c]
    nf29_simp N
    have hcoef : det3c (0 - N.s) (0 - N.t) (-1 - 0)
        (1 - N.s) (0 - N.t) (0 - 0) (0 - N.s) (1 - N.t) (0 - 0) = N.s + N.t - 1 := by
      simp only [det3c]
      ring
    rw [hcoef]
    exact mul_ne_zero (sub_pos.mpr N.hst).ne' N.hD
  have hind (p q : ℝ) : a - p • b - q • c ≠ 0 := by
    have he : det3 (a - p • b - q • c) b c = det3 a b c := by
      simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    intro hn
    rw [hn] at he
    exact hdet (by simpa [det3_expand] using he.symm)
  have hB : 0 < ⟪b, b⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr (fun he => absurd (N.inj he) (by decide)))
  let r := ⟪b, c⟫ / ⟪b, b⟫
  have hres : c - r • b ≠ 0 := by
    have he : det3 a b (c - r • b) = det3 a b c := by
      simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    intro hn
    rw [hn] at he
    exact hdet (by simpa [det3_expand] using he.symm)
  have hp := real_inner_self_pos.mpr hres
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    ← real_inner_comm c b] at hp
  have hr : r * ⟪b, b⟫ = ⟪b, c⟫ := by
    dsimp [r]
    field_simp [hB.ne']
  have he : 0 < ⟪b, b⟫ * ⟪c, c⟫ - ⟪b, c⟫ ^ 2 := by
    nlinarith only [mul_pos hB hp, congrArg (fun v => v * ⟪b, c⟫) hr,
      congrArg (fun v => v ^ 2) hr]
  exact gramSchurFloor_lt a b c he.ne' hind

/-- A cutoff at or below the Schur floor closes the whole admissible slice. -/
theorem lexAny_of_gramCutoff_le_schur (N : NF29 x) (hc : GramCutoffCell N)
    (h : gramCutoff015023 N ≤ gramSchurFloor (x 3 - x 6) (x 4 - x 6) (x 5 - x 6)) :
    LexAny29 (s0x_fac29 N.facets) :=
  lexAny_of_gramCutoff015023 N hc (h.trans_lt (gramSchurFloor_lt_nf29 N))

/-- A choice of closed failure intervals has a common point above the Schur floor
and at or below the cutoff exactly when it reaches the floor from above or contains
one of its lower endpoints. Include the cutoff as an upper bound when a failure
interval is unbounded above. -/
theorem exists_joint_failure_iff {ι : Type*} [Fintype ι]
    (floor cutoff : ℝ) (lower upper : ι → ℝ) :
    (∃ t, floor < t ∧ t ≤ cutoff ∧ ∀ i, lower i ≤ t ∧ t ≤ upper i) ↔
      (floor < cutoff ∧ ∀ i, lower i ≤ floor ∧ floor < upper i) ∨
      (∃ j, floor < lower j ∧ lower j ≤ cutoff ∧ ∀ i, lower i ≤ lower j ∧ lower j ≤ upper i) := by
  classical
  let L := insert floor (univ.image lower)
  have hL : L.Nonempty := ⟨floor, mem_insert_self _ _⟩
  constructor
  · rintro ⟨t, hft, htc, hi⟩
    have hmax := L.max'_mem hL
    rcases mem_insert.mp hmax with he | hj
    · exact Or.inl ⟨hft.trans_le htc, fun i => ⟨he ▸ L.le_max' _ (mem_insert_of_mem
        (mem_image_of_mem lower (mem_univ i))), hft.trans_le (hi i).2⟩⟩
    · obtain ⟨j, _, hj⟩ := mem_image.mp hj
      have hfj : floor ≤ lower j := hj.symm ▸ L.le_max' floor (mem_insert_self _ _)
      rcases hfj.lt_or_eq with hlt | he
      · have hjt := (hi j).1
        exact Or.inr ⟨j, hlt, hjt.trans htc, fun i => ⟨hj.symm ▸ L.le_max' _
          (mem_insert_of_mem (mem_image_of_mem lower (mem_univ i))), hjt.trans (hi i).2⟩⟩
      · exact Or.inl ⟨hft.trans_le htc, fun i => ⟨(hj.symm.trans he.symm) ▸ L.le_max' _
        (mem_insert_of_mem (mem_image_of_mem lower (mem_univ i))), hft.trans_le (hi i).2⟩⟩
  · rintro (⟨hfc, hi⟩ | ⟨j, hfj, hjc, hi⟩)
    · let U := insert cutoff (univ.image upper)
      have hU : U.Nonempty := ⟨cutoff, mem_insert_self _ _⟩
      have hfu : floor < U.min' hU := by
        rcases mem_insert.mp (U.min'_mem hU) with he | hm
        · exact he.symm ▸ hfc
        · obtain ⟨i, _, he⟩ := mem_image.mp hm
          exact he ▸ (hi i).2
      obtain ⟨t, hft, htu⟩ := exists_between hfu
      exact ⟨t, hft, htu.le.trans (U.min'_le _ (mem_insert_self _ _)),
        fun i => ⟨(hi i).1.trans hft.le, htu.le.trans
          (U.min'_le _ (mem_insert_of_mem (mem_image_of_mem upper (mem_univ i))))⟩⟩
    · exact ⟨lower j, hfj, hjc, hi⟩

/-- Type-29 residue with the open tail removed on the 015 × 023 chamber. -/
def Hole29R8 (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  Hole29R7 x N ∧ (GramCutoffCell N →
    gramSchurFloor (x 3 - x 6) (x 4 - x 6) (x 5 - x 6) < ⟪x 3 - x 6, x 3 - x 6⟫ ∧
    ⟪x 3 - x 6, x 3 - x 6⟫ ≤ gramCutoff015023 N)

theorem type29_rupert_or_holeR8 (N : NF29 x) (hK1 : K1_29 N) (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨ Hole29R8 x N :=
  (type29_rupert_or_hole''''''' N hK1 hZ hOB).imp id
    (fun h => ⟨h, fun hc => ⟨gramSchurFloor_lt_nf29 N, gram_le_cutoff_of_hole29R7 N h hc⟩⟩)

end Minimality.H29
