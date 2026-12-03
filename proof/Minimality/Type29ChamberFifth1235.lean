module

public import Minimality.Type29ChamberFifthRay

@[expose] public section

/-! The 1235 quadrilateral at the fifth corner edge. -/

set_option autoImplicit false
open Finset
open scoped RealInnerProductSpace
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.LexCell Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- Facet signs for the 1235 rim when both tangent facets are tilted back. -/
def ChamberFifth1235 (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let v := x 5 - x 6
  (∀ i ∈ ({0, 1, 2, 3} : Finset (Fin 9)), 0 < ⟪F.N i, v⟫) ∧
  (∀ i ∈ ({4, 6} : Finset (Fin 9)), ⟪F.N i, v⟫ < 0)

private theorem fifthEdge_012_023 (N : NF29 x) :
    let F := s0x_fac29 N.facets
    let v := x 5 - x 6
    ⟪F.N 0, v⟫ = (N.s * N.P5 - (1 - N.t) * N.P4) * N.D ^ 2 ∧
    ⟪F.N 2, v⟫ = (N.s * N.dG4 - (1 - N.t) * N.dG) * N.D ^ 2 := by
  let F := s0x_fac29 N.facets
  let v := x 5 - x 6
  have h0 : ⟪F.N 0, v⟫ = (N.s * N.P5 - (1 - N.t) * N.P4) * N.D ^ 2 := by
    rw [← F.hN]
    change N.f012.f (x 5) - N.f012.f (x 6) = _
    dsimp only [f012, Face16.ofPoly, P4, P5]
    nf29_simp N
    simp only [det3c, NF29.D]
    ring
  have h2 : ⟪F.N 2, v⟫ = (N.s * N.dG4 - (1 - N.t) * N.dG) * N.D ^ 2 := by
    rw [← F.hN]
    change N.f023.f (x 5) - N.f023.f (x 6) = _
    dsimp only [f023, Face16.ofPoly, dG4, dG]
    nf29_simp N
    simp only [det3c, NF29.D]
    ring
  exact ⟨h0, h2⟩

private theorem fifthEdge_facing (N : NF29 x) :
    let F := s0x_fac29 N.facets
    let v := x 5 - x 6
    (0 < ⟪F.N 0, v⟫ ↔ (1 - N.t) * N.P4 < N.s * N.P5) ∧
    (0 < ⟪F.N 1, v⟫) ∧
    (0 < ⟪F.N 2, v⟫ ↔ (1 - N.t) * N.dG < N.s * N.dG4) ∧
    (0 < ⟪F.N 3, v⟫) ∧
    (⟪F.N 4, v⟫ < 0 ↔ N.t < 1) ∧
    (0 < ⟪F.N 4, v⟫ ↔ 1 < N.t) ∧
    (⟪F.N 6, v⟫ ≤ 0 ↔ N.D234 ≤ N.del2) ∧
    (N.t ≤ 1 → ⟪F.N 6, v⟫ < 0) := by
  let F := s0x_fac29 N.facets
  let v := x 5 - x 6
  have hD : 0 < N.D ^ 2 := sq_pos_of_ne_zero N.hD
  obtain ⟨h0, h2⟩ := fifthEdge_012_023 N
  have h4 : ⟪F.N 4, v⟫ = ((N.t - 1) * N.h2) * N.D ^ 2 := by
    rw [← F.hN]
    change N.f124.f (x 5) - N.f124.f (x 6) = _
    dsimp only [f124, Face16.ofPoly]
    nf29_simp N
    simp only [det3c, NF29.D]
    ring
  have h6 : ⟪F.N 6, v⟫ = ((N.t - 1) * N.del2 + (N.s + N.t - 1) * N.b2) * N.D ^ 2 := by
    rw [← F.hN]
    change N.f234.f (x 5) - N.f234.f (x 6) = _
    dsimp only [f234, Face16.ofPoly, del2]
    nf29_simp N
    simp only [det3c, NF29.D]
    ring
  have ha (i : Fin 9) (hi : 5 ∈ s0x_S29 i) (hj : 6 ∉ s0x_S29 i) :
      0 < ⟪F.N i, v⟫ := by
    rw [← F.hN, F.zero i 5 hi, zero_sub, neg_pos]
    exact F.neg i 6 hj
  change (0 < ⟪F.N 0, v⟫ ↔ _) ∧ _ ∧ (0 < ⟪F.N 2, v⟫ ↔ _) ∧ _ ∧
    (⟪F.N 4, v⟫ < 0 ↔ _) ∧ (0 < ⟪F.N 4, v⟫ ↔ _) ∧
    (⟪F.N 6, v⟫ ≤ 0 ↔ _) ∧ (_ → ⟪F.N 6, v⟫ < 0)
  rw [h0, h2, h4, h6]
  refine ⟨?_, ha 1 (by decide) (by decide), ?_, ha 3 (by decide) (by decide), ?_, ?_, ?_, ?_⟩
  · rw [mul_pos_iff_of_pos_right hD, sub_pos]
  · rw [mul_pos_iff_of_pos_right hD, sub_pos]
  · constructor
    · intro h
      exact sub_neg.mp (neg_of_mul_neg_left (neg_of_mul_neg_left h hD.le) N.hh2.le)
    · intro h
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h) N.hh2) hD
  · rw [mul_pos_iff_of_pos_right hD, mul_pos_iff_of_pos_right N.hh2, sub_pos]
  · have he : (N.t - 1) * N.del2 + (N.s + N.t - 1) * N.b2 = N.D234 - N.del2 := by
      dsimp only [del2, D234]
      ring
    rw [he]
    constructor
    · intro h
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_left h hD)
    · intro h
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hD.le
  · intro ht
    have hd : 0 < N.del2 := by dsimp [NF29.del2]; linarith [N.t345_2]
    exact mul_neg_of_neg_of_pos
      (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd.le)
        (mul_neg_of_pos_of_neg (sub_pos.mpr N.hst) N.hb2)) hD

/-- The two fifth-edge facing forms have a common ratio on their
zero sets exactly at equal heights. -/
theorem fifthEdge_facing_balance (N : NF29 x) :
    N.P4 * (N.s * N.dG4 - (1 - N.t) * N.dG) -
      N.dG * (N.s * N.P5 - (1 - N.t) * N.P4) =
      N.s * N.D02 * (N.h2 - N.h0) := by
  dsimp only [P4, P5, dG4, dG, D02]
  ring

/-- On the 012 wall, the 023 weak sign is precisely height order. -/
theorem fifthEdge_023_weak_on_012_wall (N : NF29 x)
    (h012 : (1 - N.t) * N.P4 = N.s * N.P5) :
    (1 - N.t) * N.dG ≤ N.s * N.dG4 ↔ N.h0 ≤ N.h2 := by
  have h := fifthEdge_facing_balance N
  rw [h012, sub_self, mul_zero, sub_zero] at h
  have hp : 0 < N.P4 := by simpa [P4, mul_comm] using N.hF5
  have hd : 0 < N.s * N.D02 := mul_pos N.hs (show 0 < N.D02 from N.hDD)
  constructor
  · intro h023
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hd
    rw [← h]
    exact mul_nonneg hp.le (sub_nonneg.mpr h023)
  · intro hh
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hp
    rw [h]
    exact mul_nonneg hd.le (sub_nonneg.mpr hh)

theorem fifthEdge_double_tie_iff (N : NF29 x)
    (h012 : (1 - N.t) * N.P4 = N.s * N.P5) :
    (1 - N.t) * N.dG = N.s * N.dG4 ↔ N.h0 = N.h2 := by
  have h := fifthEdge_facing_balance N
  rw [h012, sub_self, mul_zero, sub_zero] at h
  have hp : N.P4 ≠ 0 := (show 0 < N.P4 by simpa [P4, mul_comm] using N.hF5).ne'
  have hd : N.s * N.D02 ≠ 0 := (mul_pos N.hs (show 0 < N.D02 from N.hDD)).ne'
  constructor
  · intro hz
    rw [hz, sub_self, mul_zero] at h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hd)).symm
  · intro hh
    rw [hh, sub_self, mul_zero] at h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hp)).symm

/-- If the fifth edge crosses the 124 wall in canonical K1a, the
023 facet faces strictly forward. The 035 facet bounds the slope
when the 023 coefficient of that slope is negative. -/
theorem fifthEdge_023_pos_of_t_gt_one (N : NF29 x) (ha : N.a2 < 0)
    (hb : 0 < N.b0) (ht : 1 < N.t) :
    (1 - N.t) * N.dG < N.s * N.dG4 := by
  let A := 1 - N.b0 - N.h0
  have h035 : 0 < N.s * A + N.a0 * (N.t - 1) := by
    dsimp only [A]
    nlinarith only [N.d035]
  have hA : 0 < A := by
    have hneg := mul_neg_of_neg_of_pos N.ha0 (sub_pos.mpr ht)
    exact pos_of_mul_pos_left (by linarith only [h035, hneg]) N.hs.le
  have hh0 : 0 < 1 - N.h0 := by dsimp [A] at hA; linarith
  by_cases hg : 0 ≤ N.dG
  · have hh2 : 0 < 1 - N.h2 := by
      by_contra! h
      have hneg := mul_neg_of_neg_of_pos ha hh0
      have hnonpos := mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr N.ha0.le) h
      dsimp [dG] at hg
      nlinarith only [hg, hneg, hnonpos]
    have hdg4 : 0 < N.dG4 := by
      dsimp [dG4]
      exact sub_pos.mpr ((mul_neg_of_neg_of_pos N.hb2 hh0).trans (mul_pos hb hh2))
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.le) hg).trans_lt
      (mul_pos N.hs hdg4)
  · have hg' : N.dG < 0 := lt_of_not_ge hg
    have he : (-N.a0) * N.dG4 + A * N.dG = (1 - N.h0) * N.DG5 := by
      dsimp [A, dG4, dG, DG5, D02]
      ring
    have hDG5 : 0 < N.DG5 := N.hDG5
    have hp := mul_pos N.hs (mul_pos hh0 hDG5)
    have hq := mul_neg_of_pos_of_neg h035 hg'
    apply lt_of_mul_lt_mul_left _ (neg_nonneg.mpr N.ha0.le)
    nlinarith only [hp, hq, congrArg (fun r : ℝ => N.s * r) he]

/-- On the side `t < 1` only two further affine facing inequalities
determine whether the fifth corner edge exposes the 1235 rim. -/
theorem chamberFifth1235_iff (N : NF29 x) :
    ChamberFifth1235 N ↔ N.t < 1 ∧
      (1 - N.t) * N.P4 < N.s * N.P5 ∧
      (1 - N.t) * N.dG < N.s * N.dG4 := by
  obtain ⟨h0, h1, h2, h3, h4, _, _, h6⟩ := fifthEdge_facing N
  constructor
  · intro hc
    exact ⟨h4.mp (hc.2 4 (by decide)), h0.mp (hc.1 0 (by decide)), h2.mp (hc.1 2 (by decide))⟩
  · rintro ⟨ht, hu, hw⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      exacts [h0.mpr hu, h1, h2.mpr hw, h3]
    · intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      exacts [h4.mpr ht, h6 ht.le]

/-- The 2364 tilt is the companion fifth-edge region on `1 < t`.
The last inequality permits equality at the facet 234 wall. -/
theorem chamberCapFiveQuad_iff (N : NF29 x) :
    ChamberCapFiveQuad N ↔ 1 < N.t ∧
      (1 - N.t) * N.P4 < N.s * N.P5 ∧
      (1 - N.t) * N.dG < N.s * N.dG4 ∧ N.D234 ≤ N.del2 := by
  obtain ⟨h0, h1, h2, h3, _, h4, h6, _⟩ := fifthEdge_facing N
  constructor
  · intro hc
    exact ⟨h4.mp (hc.1 4 (by decide)), h0.mp (hc.1 0 (by decide)),
      h2.mp (hc.1 2 (by decide)), h6.mp hc.2⟩
  · rintro ⟨ht, hu, hw, hs⟩
    refine ⟨?_, h6.mpr hs⟩
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    exacts [h0.mpr hu, h1, h2.mpr hw, h3, h4.mpr ht]

theorem fifth1235_front_bound (N : NF29 x) (ha : N.a2 < 0) (ht : N.t ≤ 1) :
    N.s * (1 - N.h2) < P2_sp N.a2 N.b2 N.h2 N.s N.t := by
  dsimp only [P2_sp]
  nlinarith only [mul_nonneg (neg_nonneg.mpr ha.le) (sub_nonneg.mpr ht),
    mul_pos (neg_pos.mpr N.hb2) N.hs]

theorem fifth1235_p_pos (N : NF29 x) : 0 < P2_sp N.a2 N.b2 N.h2 N.s N.t := by
  have hS : 0 < S_sp N.s N.t := sub_pos.mpr N.hst
  let F := s0x_fac29 N.facets
  have he := congrArg (fun v : ℝ³ => ⟪F.N 8, v⟫) (nf29_q_coords N).2.2
  simp only [inner_add_right, real_inner_smul_right, ← F.hN,
    F.zero 8 3 (by decide), F.zero 8 5 (by decide), F.zero 8 6 (by decide),
    sub_zero, sub_self, mul_zero, add_zero] at he
  have h := mul_neg_of_pos_of_neg hS (F.neg 8 2 (by decide))
  rw [he] at h
  exact (mul_neg_iff.mp h).elim And.left
    (fun h => (not_lt_of_ge (F.neg 8 4 (by decide)).le h.2).elim)

theorem fifth1235_front (N : NF29 x) (ha : N.a2 < 0)
    (hp : N.s * (1 - N.h2) ≤ P2_sp N.a2 N.b2 N.h2 N.s N.t) :
    FrontOf (x 2) (x 5) (x 1) (x 3) (x 5 - x 6) := by
  let S := S_sp N.s N.t
  let p := P2_sp N.a2 N.b2 N.h2 N.s N.t
  let D := N.D234
  let L := N.s * N.h2 + p
  have hS : 0 < S := sub_pos.mpr N.hst
  have hsL : N.s ≤ L := by dsimp [L, p]; linarith
  have hL : 0 < L := N.hs.trans_le hsL
  have hp0 : 0 < p := fifth1235_p_pos N
  have h1 := (nf29_q_coords N).2.1
  have h2 := (nf29_q_coords N).2.2
  have hv : S • (N.s • (x 2 - x 6) + (L - N.s) • (x 5 - x 6)) =
      S • (p • (x 1 - x 6) + (L - p) • (x 3 - x 6) + (-N.a2) • (x 5 - x 6)) := by
    simp only [smul_add]
    rw [smul_comm S N.s, h2, smul_comm S p, h1]
    dsimp [L, p, S, P2_sp, D234_sp, S_sp]
    match_scalars <;> ring
  have he : N.s • (x 2 - x 6) + (L - N.s) • (x 5 - x 6) =
      p • (x 1 - x 6) + (L - p) • (x 3 - x 6) + (-N.a2) • (x 5 - x 6) :=
    (smul_right_injective ℝ³ hS.ne') hv
  refine ⟨N.s / L, p / L, -N.a2 / L, (div_pos N.hs hL).le, (div_le_one hL).2 hsL,
    (div_pos hp0 hL).le, (div_le_one hL).2 (le_add_of_nonneg_left (mul_nonneg N.hs.le N.hh2.le)),
    div_pos (neg_pos.mpr ha) hL, ?_⟩
  have hSL : 1 - N.s / L = (L - N.s) / L := by field_simp
  have hpL : 1 - p / L = (L - p) / L := by field_simp
  calc
    _ = (1 / L) • (N.s • (x 2 - x 6) + (L - N.s) • (x 5 - x 6)) + x 6 := by
      rw [hSL]
      match_scalars <;> (field_simp [hL.ne']; try ring)
    _ = _ := by
      rw [he, hpL]
      match_scalars <;> (field_simp [hL.ne']; try ring)

/-- Facet signs at the fifth edge and a common tilt for its tangent facets. -/
def ChamberFifth1235Tilt (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let v := x 5 - x 6
  (∀ i ∈ ({0, 1, 2, 3} : Finset (Fin 9)), 0 < ⟪F.N i, v⟫) ∧
    ∃ d : ℝ³, ∀ i ∈ ({4, 5, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 (-⟪F.N i, v⟫) (-⟪F.N i, d⟫) 0

/-- Both facing lists may use the common tilt when a leading sign is zero. -/
def ChamberFifth1235LexTilt (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let v := x 5 - x 6
  ∃ d : ℝ³,
    (∀ i ∈ ({0, 1, 2, 3} : Finset (Fin 9)), LexPos3 ⟪F.N i, v⟫ ⟪F.N i, d⟫ 0) ∧
    (∀ i ∈ ({4, 5, 6, 7, 8} : Finset (Fin 9)), LexPos3 (-⟪F.N i, v⟫) (-⟪F.N i, d⟫) 0)

theorem ChamberFifth1235Tilt.toLexTilt (N : NF29 x) (h : ChamberFifth1235Tilt N) :
    ChamberFifth1235LexTilt N := by
  obtain ⟨hu, d, hd⟩ := h
  exact ⟨d, fun i hi => Or.inl (hu i hi), hd⟩

private theorem fifth1235_neg_of_incidence (N : NF29 x) (i : Fin 9)
    (h5 : 5 ∉ s0x_S29 i) (h6 : 6 ∈ s0x_S29 i) :
    ⟪(s0x_fac29 N.facets).N i, x 5 - x 6⟫ < 0 := by
  let F := s0x_fac29 N.facets
  rw [← F.hN, F.zero i 6 h6, sub_zero]
  exact F.neg i 5 h5

theorem ChamberFifth1235.toTilt (N : NF29 x) (hc : ChamberFifth1235 N) :
    ChamberFifth1235Tilt N := by
  let F := s0x_fac29 N.facets
  refine ⟨hc.1, x 2 - x 6, ?_⟩
  intro i hi
  by_cases ht : i = 5 ∨ i = 8
  · have h5 : 5 ∈ s0x_S29 i := by rcases ht with rfl | rfl <;> decide
    have h6 : 6 ∈ s0x_S29 i := by rcases ht with rfl | rfl <;> decide
    have h2 : 2 ∉ s0x_S29 i := by rcases ht with rfl | rfl <;> decide
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [← F.hN, F.zero i 5 h5, F.zero i 6 h6, sub_self, neg_zero]
    · rw [← F.hN, F.zero i 6 h6, sub_zero, neg_pos]
      exact F.neg i 2 h2
  by_cases h7 : i = 7
  · subst i
    exact Or.inl (neg_pos.mpr (fifth1235_neg_of_incidence N 7 (by decide) (by decide)))
  apply Or.inl (neg_pos.mpr (hc.2 i ?_))
  simp only [mem_insert, mem_singleton] at hi ⊢
  tauto

/-- At `t < 1`, tilting toward vertex 2 resolves both of the
remaining possible facing ties toward the 1235 rim. -/
theorem chamberFifth1235LexTilt_of_t_lt_one (N : NF29 x) (ht : N.t < 1)
    (h012 : (1 - N.t) * N.P4 ≤ N.s * N.P5)
    (h023 : (1 - N.t) * N.dG ≤ N.s * N.dG4) : ChamberFifth1235LexTilt N := by
  let F := s0x_fac29 N.facets
  let v := x 5 - x 6
  let d := x 2 - x 6
  obtain ⟨h0, h2⟩ := fifthEdge_012_023 N
  obtain ⟨_, h1, _, h3, h4, _, _, h6⟩ := fifthEdge_facing N
  have hu (i : Fin 9) (hi : 2 ∈ s0x_S29 i) (hj : 6 ∉ s0x_S29 i)
      (h : 0 ≤ ⟪F.N i, v⟫) : LexPos3 ⟪F.N i, v⟫ ⟪F.N i, d⟫ 0 := by
    rcases h.eq_or_lt with hz | hp
    · refine Or.inr ⟨hz.symm, Or.inl ?_⟩
      rw [← F.hN, F.zero i 2 hi, zero_sub, neg_pos]
      exact F.neg i 6 hj
    · exact Or.inl hp
  refine ⟨d, ?_, ?_⟩
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · apply hu 0 (by decide) (by decide)
      change 0 ≤ ⟪F.N 0, v⟫
      rw [h0]
      exact mul_nonneg (sub_nonneg.mpr h012) (sq_nonneg _)
    · exact Or.inl h1
    · apply hu 2 (by decide) (by decide)
      change 0 ≤ ⟪F.N 2, v⟫
      rw [h2]
      exact mul_nonneg (sub_nonneg.mpr h023) (sq_nonneg _)
    · exact Or.inl h3
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.mpr (h4.mpr ht))
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [← F.hN, F.zero 5 5 (by decide), F.zero 5 6 (by decide), sub_self, neg_zero]
      · rw [← F.hN, F.zero 5 6 (by decide), sub_zero, neg_pos]
        exact F.neg 5 2 (by decide)
    · exact Or.inl (neg_pos.mpr (h6 ht.le))
    · exact Or.inl (neg_pos.mpr (fifth1235_neg_of_incidence N 7 (by decide) (by decide)))
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [← F.hN, F.zero 8 5 (by decide), F.zero 8 6 (by decide), sub_self, neg_zero]
      · rw [← F.hN, F.zero 8 6 (by decide), sub_zero, neg_pos]
        exact F.neg 8 2 (by decide)

/-- At `t = 1` the 124 normal is also tangent. When `b2 + h2 < 0`,
the direction from 5 to 3 points inward at 124 and 1456. A small
component from 5 to 1 points it inward at 356 as well. -/
theorem chamberFifth1235Tilt_at_t_one (N : NF29 x) (ht : N.t = 1)
    (hdG : 0 < N.dG4) (hb : N.b2 + N.h2 < 0) : ChamberFifth1235Tilt N := by
  let F := s0x_fac29 N.facets
  let v := x 5 - x 6
  let e := -(N.b2 + N.h2) / (2 * N.h2)
  let d := x 3 - x 5 + e • (x 1 - x 5)
  have he : 0 < e := div_pos (neg_pos.mpr hb) (mul_pos (by norm_num) N.hh2)
  obtain ⟨h0, h1, h2, h3, h4n, h4p, _, h6⟩ := fifthEdge_facing N
  have hz4 : ⟪F.N 4, v⟫ = 0 := by
    apply le_antisymm
    · exact le_of_not_gt fun h => (ne_of_gt (h4p.mp h)) ht
    · exact le_of_not_gt fun h => (ne_of_lt (h4n.mp h)) ht
  have h4a : ⟪F.N 4, x 3 - x 5⟫ = (N.b2 + N.h2) * N.D ^ 2 := by
    rw [← F.hN]
    change N.f124.f (x 3) - N.f124.f (x 5) = _
    dsimp only [f124, Face16.ofPoly]
    nf29_simp N
    simp only [det3c, NF29.D]
    ring
  have h4b : ⟪F.N 4, x 1 - x 5⟫ = N.h2 * N.D ^ 2 := by
    rw [← F.hN]
    change N.f124.f (x 1) - N.f124.f (x 5) = _
    dsimp only [f124, Face16.ofPoly]
    nf29_simp N
    simp only [det3c, NF29.D]
    ring
  have hd4 : ⟪F.N 4, d⟫ < 0 := by
    dsimp only [d]
    rw [inner_add_right, real_inner_smul_right, h4a, h4b, ← mul_assoc, ← add_mul]
    apply mul_neg_of_neg_of_pos _ (sq_pos_of_ne_zero N.hD)
    have hmul : e * N.h2 = -(N.b2 + N.h2) / 2 := by
      dsimp only [e]
      field_simp [N.hh2.ne']
    linarith
  have hd5 : ⟪F.N 5, d⟫ < 0 := by
    dsimp only [d]
    rw [inner_add_right, real_inner_smul_right, ← F.hN 5, ← F.hN 5,
      F.zero 5 5 (by decide), F.zero 5 1 (by decide), sub_zero, sub_self, mul_zero, add_zero]
    exact F.neg 5 3 (by decide)
  have hd8 : ⟪F.N 8, d⟫ < 0 := by
    dsimp only [d]
    rw [inner_add_right, real_inner_smul_right, ← F.hN 8, ← F.hN 8,
      F.zero 8 5 (by decide), F.zero 8 3 (by decide), sub_self, sub_zero, zero_add]
    exact mul_neg_of_pos_of_neg he (F.neg 8 1 (by decide))
  refine ⟨?_, d, ?_⟩
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · apply h0.mpr
      rw [ht, sub_self, zero_mul]
      exact mul_pos N.hs (by simpa [P5, mul_comm] using N.hF4)
    · exact h1
    · apply h2.mpr
      rw [ht, sub_self, zero_mul]
      exact mul_pos N.hs hdG
    · exact h3
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨by rw [hz4, neg_zero], Or.inl (neg_pos.mpr hd4)⟩
    · refine Or.inr ⟨?_, Or.inl (neg_pos.mpr hd5)⟩
      rw [← F.hN, F.zero 5 5 (by decide), F.zero 5 6 (by decide), sub_self, neg_zero]
    · exact Or.inl (neg_pos.mpr (h6 ht.le))
    · exact Or.inl (neg_pos.mpr (fifth1235_neg_of_incidence N 7 (by decide) (by decide)))
    · refine Or.inr ⟨?_, Or.inl (neg_pos.mpr hd8)⟩
      rw [← F.hN, F.zero 8 5 (by decide), F.zero 8 6 (by decide), sub_self, neg_zero]

set_option maxHeartbeats 1000000 in
private theorem fifthEdge_tangent_normals (N : NF29 x) (ht : N.t = 1) :
    let F := s0x_fac29 N.facets
    N.s • F.N 4 + N.h2 • F.N 8 + (N.s * (N.b2 + N.h2)) • F.N 5 = 0 := by
  change N.s • N.f124.N + N.h2 • N.f356.N +
    (N.s * (N.b2 + N.h2)) • N.f1456.N = 0
  dsimp only [f124, f356, f1456, Face16.ofPoly]
  nf29_simp N
  rw [ht]
  ext i
  fin_cases i <;>
    simp [cross, nfV, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    ring

set_option maxHeartbeats 1000000 in
/-- The three tangent normals give an exact criterion for the 1235
wall tilt. -/
theorem chamberFifth1235Tilt_t_one_iff (N : NF29 x) (ht : N.t = 1) :
    ChamberFifth1235Tilt N ↔ 0 < N.dG4 ∧ N.b2 + N.h2 < 0 := by
  constructor
  · rintro ⟨hup, d, hdown⟩
    let F := s0x_fac29 N.facets
    let v := x 5 - x 6
    obtain ⟨_, _, h2, _, h4n, h4p, _, _⟩ := fifthEdge_facing N
    have hw := h2.mp (hup 2 (by decide))
    rw [ht, sub_self, zero_mul] at hw
    refine ⟨pos_of_mul_pos_right hw N.hs.le, ?_⟩
    have hz4 : ⟪F.N 4, v⟫ = 0 := by
      apply le_antisymm
      · exact le_of_not_gt fun h => (ne_of_gt (h4p.mp h)) ht
      · exact le_of_not_gt fun h => (ne_of_lt (h4n.mp h)) ht
    have hz5 : ⟪F.N 5, v⟫ = 0 := by
      rw [← F.hN, F.zero 5 5 (by decide), F.zero 5 6 (by decide), sub_self]
    have hz8 : ⟪F.N 8, v⟫ = 0 := by
      rw [← F.hN, F.zero 8 5 (by decide), F.zero 8 6 (by decide), sub_self]
    have hd4 : 0 < -⟪F.N 4, d⟫ := by
      have h := hdown 4 (by decide)
      change LexPos3 (-⟪F.N 4, v⟫) (-⟪F.N 4, d⟫) 0 at h
      simpa [LexPos3, hz4] using h
    have hd5 : 0 < -⟪F.N 5, d⟫ := by
      have h := hdown 5 (by decide)
      change LexPos3 (-⟪F.N 5, v⟫) (-⟪F.N 5, d⟫) 0 at h
      simpa [LexPos3, hz5] using h
    have hd8 : 0 < -⟪F.N 8, d⟫ := by
      have h := hdown 8 (by decide)
      change LexPos3 (-⟪F.N 8, v⟫) (-⟪F.N 8, d⟫) 0 at h
      simpa [LexPos3, hz8] using h
    have hh := congrArg (fun u : ℝ³ => ⟪u, d⟫) (fifthEdge_tangent_normals N ht)
    change ⟪N.s • F.N 4 + N.h2 • F.N 8 + (N.s * (N.b2 + N.h2)) • F.N 5, d⟫ =
      ⟪(0 : ℝ³), d⟫ at hh
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at hh
    by_contra! hb
    nlinarith only [hh, mul_pos N.hs hd4, mul_pos N.hh2 hd8,
      mul_nonneg (mul_nonneg N.hs.le hb) hd5.le]
  · rintro ⟨h, hb⟩
    exact chamberFifth1235Tilt_at_t_one N ht h hb

set_option maxHeartbeats 1000000 in
/-- The opposite tilt of the same wall ray exposes the companion
2364 quadrilateral, giving access to the 02465 comparison. -/
theorem chamberCapFiveTilt_at_t_one (N : NF29 x) (ht : N.t = 1)
    (hdG : 0 < N.dG4) (hb : N.b2 + N.h2 < 0) : ChamberCapFiveTilt N := by
  let F := s0x_fac29 N.facets
  let v := x 5 - x 6
  obtain ⟨hup, d, hdown⟩ := chamberFifth1235Tilt_at_t_one N ht hdG hb
  obtain ⟨_, _, _, _, h4n, h4p, _, h6⟩ := fifthEdge_facing N
  have hzero (i : Fin 9) (hi : i ∈ ({4, 5, 8} : Finset (Fin 9))) :
      ⟪F.N i, v⟫ = 0 := by
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · apply le_antisymm
      · exact le_of_not_gt fun h => (ne_of_gt (h4p.mp h)) ht
      · exact le_of_not_gt fun h => (ne_of_lt (h4n.mp h)) ht
    · rw [← F.hN, F.zero 5 5 (by decide), F.zero 5 6 (by decide), sub_self]
    · rw [← F.hN, F.zero 8 5 (by decide), F.zero 8 6 (by decide), sub_self]
  have hflip (i : Fin 9) (hi : i ∈ ({4, 5, 8} : Finset (Fin 9))) :
      LexPos3 ⟪F.N i, v⟫ ⟪F.N i, -d⟫ 0 := by
    have hi' : i ∈ ({4, 5, 6, 7, 8} : Finset (Fin 9)) := by
      simp only [mem_insert, mem_singleton] at hi ⊢
      tauto
    have h := hdown i hi'
    change LexPos3 (-⟪F.N i, v⟫) (-⟪F.N i, d⟫) 0 at h
    rw [hzero i hi, neg_zero] at h
    rw [hzero i hi, inner_neg_right]
    exact h
  change ⟪F.N 6, v⟫ ≤ 0 ∧ ∃ e : ℝ³,
    (∀ i ∈ ({0, 1, 2, 3, 4, 5, 8} : Finset (Fin 9)), LexPos3 ⟪F.N i, v⟫ ⟪F.N i, e⟫ 0) ∧
    (∀ i ∈ ({6, 7} : Finset (Fin 9)), LexPos3 (-⟪F.N i, v⟫) (-⟪F.N i, e⟫) 0)
  refine ⟨(h6 ht.le).le, -d, ?_, ?_⟩
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (hup 0 (by decide))
    · exact Or.inl (hup 1 (by decide))
    · exact Or.inl (hup 2 (by decide))
    · exact Or.inl (hup 3 (by decide))
    · exact hflip 4 (by decide)
    · exact hflip 5 (by decide)
    · exact hflip 8 (by decide)
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Or.inl (neg_pos.mpr (h6 ht.le))
    · exact Or.inl (neg_pos.mpr (fifth1235_neg_of_incidence N 7 (by decide) (by decide)))

private def fifthMixedRim : ZMod 5 → Fin 7 := ![1, 4, 2, 3, 5]

set_option maxHeartbeats 1200000 in
/-- The mixed tangent signs on `t = 1` give the pentagon 14235.
Its weak failure still forces the two 2364 depth comparisons. -/
theorem fifthEdge_mixed_wall_depths (N : NF29 x) (ht : N.t = 1)
    (ha : N.a2 < 0) (hdG : 0 < N.dG4) (hb : 0 ≤ N.b2 + N.h2)
    (hheight : N.b2 + N.h2 < 1) (hOB : OB6 x)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    let v := x 5 - x 6
    ⟪x 3, v⟫ ≤ ⟪x 2, v⟫ ∧ ⟪x 4, v⟫ ≤ ⟪x 2, v⟫ := by
  let F := s0x_fac29 N.facets
  let v := x 5 - x 6
  let d := x 3 - x 5 + (x 1 - x 5)
  have hv : v ≠ 0 := sub_ne_zero.mpr fun h => absurd (N.inj h) (by decide)
  have hpar : v = N.s • (x 1 - x 4) := by
    dsimp only [v]
    nf29_simp N
    rw [ht]
    ext i
    simp only [nfV, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have h14 : x 1 = x 4 + N.s⁻¹ • v := by
    rw [hpar, smul_smul, inv_mul_cancel₀ N.hs.ne', one_smul]
    abel
  have h14d : ⟪x 4, v⟫ < ⟪x 1, v⟫ := by
    rw [← sub_pos, ← inner_sub_left, hpar, real_inner_smul_right]
    exact mul_pos N.hs (real_inner_self_pos.mpr (sub_ne_zero.mpr
      (fun he => absurd (N.inj he) (by decide))))
  have h53 : ⟪x 3, v⟫ < ⟪x 5, v⟫ := by
    have he := hOB.2.1
    rw [inner_sub_left] at he
    have hpos := real_inner_self_pos.mpr hv
    rw [show v = x 5 - x 6 from rfl, inner_sub_left] at hpos
    linarith only [he, hpos]
  have hf14 (p q : ℝ³) : FrontOf (x 1) p (x 4) q v := by
    refine ⟨1, 1, N.s⁻¹, zero_le_one, le_rfl, zero_le_one, le_rfl, inv_pos.mpr N.hs, ?_⟩
    simpa only [sub_self, one_smul, zero_smul, add_zero] using h14
  have hf25 := fifth1235_front N ha (fifth1235_front_bound N ha ht.le).le
  have hf2543 : FrontOf (x 2) (x 5) (x 4) (x 3) v := by
    let k := 1 - N.b2
    have hk : 0 < k := by dsimp [k]; linarith [N.hb2]
    have hk2 : 0 ≤ k - N.h2 := by dsimp [k]; linarith
    have he : 0 < k - N.h2 - N.a2 := by dsimp [k]; linarith [N.t345_2]
    have hvec : x 2 + (k - 1) • x 5 =
        (k - N.h2) • x 4 + N.h2 • x 3 + ((k - N.h2 - N.a2) / N.s) • v := by
      rw [hpar, smul_smul, div_mul_cancel₀ _ N.hs.ne']
      dsimp only [k]
      nf29_vec N
    refine ⟨1/k, (k-N.h2)/k, (k-N.h2-N.a2)/N.s/k, (div_pos one_pos hk).le,
      (div_le_one hk).mpr (by dsimp [k]; linarith [N.hb2]), div_nonneg hk2 hk.le,
      (div_le_one hk).mpr (by linarith [N.hh2]), div_pos (div_pos he N.hs) hk, ?_⟩
    have h1 : 1 - 1/k = (k-1)/k := by field_simp
    have h2 : 1 - (k-N.h2)/k = N.h2/k := by field_simp <;> ring
    rw [h1, h2]
    calc
      _ = (1/k) • (x 2 + (k - 1) • x 5) := by module
      _ = _ := by rw [hvec]; module
  obtain ⟨h0, h1, h2, h3, h4n, h4p, _, h6⟩ := fifthEdge_facing N
  have hu0 : 0 < ⟪F.N 0, v⟫ := by
    apply h0.mpr
    rw [ht, sub_self, zero_mul]
    exact mul_pos N.hs (by simpa [P5, mul_comm] using N.hF4)
  have hu2 : 0 < ⟪F.N 2, v⟫ := h2.mpr (by rw [ht, sub_self, zero_mul]; exact mul_pos N.hs hdG)
  have hz4 : ⟪F.N 4, v⟫ = 0 := by
    apply le_antisymm
    · exact le_of_not_gt fun h => (ne_of_gt (h4p.mp h)) ht
    · exact le_of_not_gt fun h => (ne_of_lt (h4n.mp h)) ht
  have hd4 : 0 < ⟪F.N 4, d⟫ := by
    have he : ⟪F.N 4, d⟫ = ((N.b2 + N.h2) + N.h2) * N.D ^ 2 := by
      dsimp only [d]
      rw [inner_add_right, ← F.hN 4, ← F.hN 4]
      change (N.f124.f (x 3) - N.f124.f (x 5)) + (N.f124.f (x 1) - N.f124.f (x 5)) = _
      dsimp only [f124, Face16.ofPoly]
      nf29_simp N
      simp only [det3c, NF29.D]
      ring
    rw [he]
    exact mul_pos (add_pos_of_nonneg_of_pos hb N.hh2) (sq_pos_of_ne_zero N.hD)
  have hz (i : Fin 9) (hi : i = 5 ∨ i = 8) : ⟪F.N i, v⟫ = 0 := by
    have h5 : 5 ∈ s0x_S29 i := by rcases hi with rfl | rfl <;> decide
    have h6 : 6 ∈ s0x_S29 i := by rcases hi with rfl | rfl <;> decide
    rw [← F.hN, F.zero i 5 h5, F.zero i 6 h6, sub_self]
  have hd5 : ⟪F.N 5, d⟫ < 0 := by
    dsimp only [d]
    rw [inner_add_right, ← F.hN 5, ← F.hN 5, F.zero 5 5 (by decide),
      F.zero 5 1 (by decide), sub_zero, sub_self, add_zero]
    exact F.neg 5 3 (by decide)
  have hd8 : ⟪F.N 8, d⟫ < 0 := by
    dsimp only [d]
    rw [inner_add_right, ← F.hN 8, ← F.hN 8, F.zero 8 5 (by decide),
      F.zero 8 3 (by decide), sub_self, sub_zero, zero_add]
    exact F.neg 8 1 (by decide)
  by_contra h
  apply hn
  refine lexAny_of_clauses F (k := 5) (by decide) (c := fifthMixedRim) (by decide)
    (U := {0, 1, 2, 3, 4}) (Dn := {5, 6, 7, 8}) (by decide) v d 0 ?_ ?_ ?_
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    exacts [Or.inl hu0, Or.inl h1, Or.inl hu2, Or.inl h3, Or.inr ⟨hz4, Or.inl hd4⟩]
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨by rw [hz 5 (Or.inl rfl), neg_zero], Or.inl (neg_pos.mpr hd5)⟩
    · exact Or.inl (neg_pos.mpr (h6 ht.le))
    · exact Or.inl (neg_pos.mpr (fifth1235_neg_of_incidence N 7 (by decide) (by decide)))
    · exact Or.inr ⟨by rw [hz 8 (Or.inr rfl), neg_zero], Or.inl (neg_pos.mpr hd8)⟩
  · refine clauses_five (p := fun i => x (fifthMixedRim i))
      (lexClause_of_notM ?_) (lexClause_of_frontOf hv (hf14 (x 2) (x 3)))
      (lexClause_of_notM ?_) (lexClause_of_frontOf hv (hf14 (x 2) (x 5)))
      (lexClause_of_notM ?_) (lexClause_of_frontOf hv (hf14 (x 3) (x 5)))
      (lexClause_of_frontOf hv hf25) (lexClause_of_notM ?_)
      (lexClause_of_frontOf hv hf2543) (lexClause_of_notM ?_)
    · exact fun hm => h ⟨hm.2.2.2, hm.2.1⟩
    · exact fun hm => h ⟨h53.le.trans hm.2.2.2, hm.2.1⟩
    · exact fun hm => (not_lt_of_ge hm.2.2.2) h53
    · exact fun hm => h ⟨hm.2.2.1, h14d.le.trans hm.1⟩
    · exact fun hm => h ⟨hm.2.2.1, hm.1⟩

/-- The 1435 fifth-edge region on the high side of the 234 facing wall. -/
def ChamberFifth1435 (N : NF29 x) : Prop :=
  1 < N.t ∧ (1 - N.t) * N.dG < N.s * N.dG4 ∧ N.del2 ≤ N.D234

private def fifth1435Rim : ZMod 4 → Fin 7 := ![1, 4, 3, 5]

set_option maxHeartbeats 600000 in
/-- The entire 1435 region is covered by a single depth row. On the
234 wall the tilt toward vertex 2 also turns that facet forward. -/
theorem lexAny_of_chamberFifth1435 (N : NF29 x) (hOB : OB6 x)
    (hc : ChamberFifth1435 N) : LexAny29 (s0x_fac29 N.facets) := by
  obtain ⟨ht, hw, hD⟩ := hc
  have hu : (1 - N.t) * N.P4 < N.s * N.P5 := by
    have hP4 : 0 < N.P4 := by simpa [P4, mul_comm] using N.hF5
    have hP5 : 0 < N.P5 := by simpa [P5, mul_comm] using N.hF4
    exact (mul_neg_of_neg_of_pos (sub_neg.mpr ht) hP4).trans (mul_pos N.hs hP5)
  let F := s0x_fac29 N.facets
  let v := x 5 - x 6
  let d := x 2 - x 6
  let S := S_sp N.s N.t
  have hS : 0 < S := sub_pos.mpr N.hst
  have hv : v ≠ 0 := sub_ne_zero.mpr (fun h => absurd (N.inj h) (by decide))
  obtain ⟨h0, h1, h2, h3, _, h4, _, _⟩ := fifthEdge_facing N
  have h6 : 0 ≤ ⟪F.N 6, v⟫ := by
    have he : ⟪F.N 6, v⟫ = (N.D234 - N.del2) * N.D ^ 2 := by
      rw [← F.hN]
      change N.f234.f (x 5) - N.f234.f (x 6) = _
      dsimp only [f234, Face16.ofPoly, D234, del2]
      nf29_simp N
      simp only [det3c, NF29.D]
      ring
    rw [he]
    exact mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg _)
  have hd6 : 0 < ⟪F.N 6, d⟫ := by
    rw [← F.hN, F.zero 6 2 (by decide), zero_sub, neg_pos]
    exact F.neg 6 6 (by decide)
  have hz (i : Fin 9) (hi : i = 5 ∨ i = 8) :
      LexPos3 (-⟪F.N i, v⟫) (-⟪F.N i, d⟫) 0 := by
    have h5 : 5 ∈ s0x_S29 i := by rcases hi with rfl | rfl <;> decide
    have h6 : 6 ∈ s0x_S29 i := by rcases hi with rfl | rfl <;> decide
    have h2 : 2 ∉ s0x_S29 i := by rcases hi with rfl | rfl <;> decide
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [← F.hN, F.zero i 5 h5, F.zero i 6 h6, sub_self, neg_zero]
    · rw [← F.hN, F.zero i 6 h6, sub_zero, neg_pos]
      exact F.neg i 2 h2
  have hf : FrontOf (x 1) (x 3) (x 4) (x 5) v := by
    have hvec : S • (x 1 - x 6) = N.s • (x 4 - x 6) + N.t • (x 5 - x 6) :=
      (nf29_q_coords N).2.1
    have he : S • x 1 = N.s • x 4 + (N.t - 1) • x 5 + v := by
      calc
        _ = S • (x 1 - x 6) + S • x 6 := by module
        _ = _ := by
          rw [hvec]
          dsimp only [v, S, S_sp]
          module
    have hmu : 1 - N.s / S = (N.t - 1) / S := by
      field_simp [hS.ne']
      dsimp [S, S_sp]
      ring
    refine ⟨1, N.s / S, 1 / S, zero_le_one, le_rfl, (div_pos N.hs hS).le,
      (div_le_one hS).mpr (by dsimp [S, S_sp]; linarith), div_pos one_pos hS, ?_⟩
    simp only [sub_self, one_smul, zero_smul, add_zero, hmu]
    calc
      _ = (1 / S) • (S • x 1) := by rw [smul_smul, div_mul_cancel₀ _ hS.ne', one_smul]
      _ = _ := by rw [he]; module
  have hdepth : ⟪x 3, v⟫ < ⟪x 5, v⟫ := by
    have h := hOB.2.1
    rw [inner_sub_left] at h
    have hpos := real_inner_self_pos.mpr hv
    change 0 < ⟪x 5 - x 6, v⟫ at hpos
    rw [inner_sub_left] at hpos
    linarith only [h, hpos]
  refine lexAny_of_clauses F (le_refl 4) (c := fifth1435Rim) (by decide)
    (U := {0, 1, 2, 3, 4, 6}) (Dn := {5, 7, 8}) (by decide) v d 0 ?_ ?_ ?_
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (h0.mpr hu)
    · exact Or.inl h1
    · exact Or.inl (h2.mpr hw)
    · exact Or.inl h3
    · exact Or.inl (h4.mpr ht)
    · rcases h6.eq_or_lt with he | he
      · exact Or.inr ⟨he.symm, Or.inl hd6⟩
      · exact Or.inl he
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · simpa only [inner_zero_right, neg_zero] using hz 5 (Or.inl rfl)
    · exact Or.inl (neg_pos.mpr (fifth1235_neg_of_incidence N 7 (by decide) (by decide)))
    · simpa only [inner_zero_right, neg_zero] using hz 8 (Or.inr rfl)
  · exact clauses_four (p := fun i => x (fifth1435Rim i)) (lexClause_of_notM
      (fun h => (not_le_of_gt hdepth) h.2.2.2)) (lexClause_of_frontOf hv hf)

/-- The fifth-edge cell when both remaining leading signs face back. -/
def ChamberFifth0153 (N : NF29 x) : Prop :=
  N.t < 1 ∧ N.s * N.P5 < (1 - N.t) * N.P4 ∧
    N.s * N.dG4 < (1 - N.t) * N.dG

private def fifth0153Rim : ZMod 4 → Fin 7 := ![0, 1, 5, 3]

set_option maxHeartbeats 700000 in
theorem fifth0153_failure (N : NF29 x) (ha : N.a2 < 0) (hc : ChamberFifth0153 N)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    let v := x 5 - x 6
    ⟪x 1, v⟫ ≤ ⟪x 0, v⟫ ∧ ⟪x 3, v⟫ ≤ ⟪x 0, v⟫ ∧ ⟪x 1, v⟫ ≤ ⟪x 5, v⟫ := by
  obtain ⟨ht, h012, h023⟩ := hc
  let F := s0x_fac29 N.facets
  let v := x 5 - x 6
  let d := x 2 - x 6
  let p := D035_sp N.a0 N.b0 N.h0 N.s N.t
  let L := N.s * N.h0 + p
  have hp : 0 < p := N.d035
  have hneg : N.s * N.b0 + (1 - N.t) * N.a0 < 0 := by
    have hv := add_neg (mul_neg_of_pos_of_neg N.hs N.hb2)
      (mul_neg_of_pos_of_neg (sub_pos.mpr ht) ha)
    have hh := mul_neg_of_pos_of_neg N.hh0 hv
    by_contra! h
    have hpos := mul_nonneg N.hh2.le h
    dsimp [P4, P5] at h012
    nlinarith only [h012, hh, hpos]
  have hL : N.s ≤ L := by dsimp [L, p, D035_sp]; nlinarith only [hneg]
  have hL0 := N.hs.trans_le hL
  have he : N.s • x 0 + (L - N.s) • x 5 =
      p • x 1 + (L - p) • x 3 + (-N.a0) • v := by
    dsimp [L, p, v, D035_sp]
    nf29_vec N
  have hf : FrontOf (x 0) (x 5) (x 1) (x 3) v := by
    refine ⟨N.s / L, p / L, -N.a0 / L, (div_pos N.hs hL0).le, (div_le_one hL0).2 hL,
      (div_pos hp hL0).le, (div_le_one hL0).2 (le_add_of_nonneg_left (mul_nonneg N.hs.le N.hh0.le)),
      div_pos (neg_pos.mpr N.ha0) hL0, ?_⟩
    have h₁ : 1 - N.s / L = (L - N.s) / L := by field_simp
    have h₂ : 1 - p / L = (L - p) / L := by field_simp
    rw [h₁, h₂]
    calc
      _ = (1 / L) • (N.s • x 0 + (L - N.s) • x 5) := by module
      _ = _ := by rw [he]; module
  obtain ⟨h0, h2⟩ := fifthEdge_012_023 N
  obtain ⟨_, h1, _, h3, h4, _, _, h6⟩ := fifthEdge_facing N
  have hdown (i : Fin 9) (hi : i = 5 ∨ i = 8) :
      ⟪F.N i, d⟫ < 0 := by
    have hm : 6 ∈ s0x_S29 i := by rcases hi with rfl | rfl <;> decide
    have hn' : 2 ∉ s0x_S29 i := by rcases hi with rfl | rfl <;> decide
    rw [← F.hN, F.zero i 6 hm, sub_zero]
    exact F.neg i 2 hn'
  have hv : v ≠ 0 := sub_ne_zero.mpr (fun h => absurd (N.inj h) (by decide))
  by_contra hh
  apply hn
  refine lexAny_of_clauses F (le_refl 4) (c := fifth0153Rim) (by decide)
    (U := {1, 3}) (Dn := {0, 2, 4, 5, 6, 7, 8}) (by decide) v d 0 ?_ ?_ ?_
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Or.inl h1
    · exact Or.inl h3
  · intro i hi
    have lex (j : Fin 9) (hj : j = 5 ∨ j = 8)
        (h : ⟪F.N j, v⟫ ≤ 0) :
        LexPos3 (-⟪F.N j, v⟫) (-⟪F.N j, d⟫) (-⟪F.N j, (0 : ℝ³)⟫) := by
      rcases h.eq_or_lt with he | he
      · exact Or.inr ⟨by rw [he, neg_zero], Or.inl (neg_pos.mpr (hdown j hj))⟩
      · exact Or.inl (neg_pos.mpr he)
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply Or.inl
      change 0 < -⟪F.N 0, v⟫
      rw [h0, neg_pos]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr h012) (sq_pos_of_ne_zero N.hD)
    · apply Or.inl
      change 0 < -⟪F.N 2, v⟫
      rw [h2, neg_pos]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr h023) (sq_pos_of_ne_zero N.hD)
    · exact Or.inl (neg_pos.mpr (h4.mpr ht))
    · apply lex 5 (Or.inl rfl)
      rw [← F.hN, F.zero 5 5 (by decide), F.zero 5 6 (by decide), sub_self]
    · exact Or.inl (neg_pos.mpr (h6 ht.le))
    · exact Or.inl (neg_pos.mpr (fifth1235_neg_of_incidence N 7 (by decide) (by decide)))
    · apply lex 8 (Or.inr rfl)
      rw [← F.hN, F.zero 8 5 (by decide), F.zero 8 6 (by decide), sub_self]
  · exact clauses_four (p := fun i => x (fifth0153Rim i)) (lexClause_of_notM
      (fun hm => hh ⟨hm.1, hm.2.2.1, hm.2.1⟩)) (lexClause_of_frontOf hv hf)

/-- In canonical K1a the three 0153 leading depth rows alone admit
a weak Gram assignment with G55 = 1, g35 = 0 and g45 = -u. -/
theorem fifth0153_leading_failure (N : NF29 x) (hb : 0 < N.b0) :
    let p := D035_sp N.a0 N.b0 N.h0 N.s N.t
    let q := P0_sp N.a0 N.b0 N.h0 N.s N.t
    ∃ u : ℝ, 0 ≤ u ∧ 1 - N.s ≤ N.s * u ∧
      (p - N.s) * u ≤ q - N.t ∧ p * u ≤ q := by
  let p := D035_sp N.a0 N.b0 N.h0 N.s N.t
  let q := P0_sp N.a0 N.b0 N.h0 N.s N.t
  let S := S_sp N.s N.t
  have hS : 0 < S := sub_pos.mpr N.hst
  have hp : 0 < p := N.d035
  have ht : 1 - N.s < N.t := by linarith [N.hst]
  have he : N.s * q - N.t * p = S * (N.b0 * N.s - N.a0 * N.t) := by
    dsimp [p, q, S, D035_sp, P0_sp, S_sp]
    ring
  have hprod : 0 < S * (N.b0 * N.s - N.a0 * N.t) :=
    mul_pos hS (sub_pos.mpr ((mul_neg_of_neg_of_pos N.ha0 N.ht).trans (mul_pos hb N.hs)))
  have hq : 0 < q := pos_of_mul_pos_right (by nlinarith only [he, hprod, mul_pos N.ht hp]) N.hs.le
  by_cases hsp : N.s ≤ p
  · have hD : N.t < q := by
      apply lt_of_mul_lt_mul_left _ N.hs.le
      nlinarith only [he, hprod, mul_nonneg N.ht.le (sub_nonneg.mpr hsp)]
    by_cases hs : 1 ≤ N.s
    · exact ⟨0, le_rfl, by simpa using sub_nonpos.mpr hs, by simpa using sub_nonneg.mpr hD.le,
        by simpa only [mul_zero] using hq.le⟩
    · let u := (1 - N.s) / N.s
      have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (le_of_not_ge hs)) N.hs.le
      have hu' : N.s * u = 1 - N.s := by dsimp [u]; field_simp [N.hs.ne']
      have hA : N.a0 + N.s * N.h0 ≤ 0 := by
        by_contra! hA
        have hpt : 0 ≤ p - N.s := sub_nonneg.mpr hsp
        have hn : N.a0 * N.t < 0 := mul_neg_of_neg_of_pos N.ha0 N.ht
        have hs' := mul_pos N.hs hb
        dsimp [p, D035_sp] at hpt
        nlinarith only [hpt, hA, hn, hs']
      have hid : N.s * (q - N.t) + (p - N.s) * (N.s - 1) =
          -S * (N.a0 + N.s * N.h0) := by
        dsimp [p, q, S, D035_sp, P0_sp, S_sp]
        ring
      have hm : (p - N.s) * u ≤ q - N.t := by
        apply le_of_mul_le_mul_left _ N.hs
        nlinarith only [hid, hu', mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hS.le) hA,
          congrArg (fun v : ℝ => (p - N.s) * v) hu']
      exact ⟨u, hu, hu'.ge, hm, by nlinarith only [hm, hu', ht]⟩
  · let u := q / p
    have hu : p * u = q := by dsimp [u]; field_simp [hp.ne']
    have hm : N.t ≤ N.s * u := by
      apply le_of_mul_le_mul_left _ hp
      nlinarith only [he, hprod, congrArg (fun v : ℝ => N.s * v) hu]
    exact ⟨u, (div_pos hq hp).le, ht.le.trans hm, by nlinarith only [hm, hu], hu.le⟩

private def fifth1235Rim : ZMod 4 → Fin 7 := ![1, 2, 3, 5]

theorem fifth1235_failure (N : NF29 x) (hc : ChamberFifth1235LexTilt N)
    (hf : FrontOf (x 2) (x 5) (x 1) (x 3) (x 5 - x 6))
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    let v := x 5 - x 6
    ⟪x 1, v⟫ ≤ ⟪x 2, v⟫ ∧ ⟪x 3, v⟫ ≤ ⟪x 2, v⟫ ∧ ⟪x 1, v⟫ ≤ ⟪x 5, v⟫ := by
  let F := s0x_fac29 N.facets
  let v := x 5 - x 6
  obtain ⟨tilt, hup, hdown⟩ := hc
  have hv : v ≠ 0 := sub_ne_zero.mpr fun h => absurd (N.inj h) (by decide)
  by_contra h
  apply hn
  refine lexAny_of_clauses F (le_refl 4) (c := fifth1235Rim) (by decide)
    (U := {0, 1, 2, 3}) (Dn := {4, 5, 6, 7, 8}) (by decide) v tilt 0
    (fun i hi => ?_) (fun i hi => ?_) ?_
  · simpa only [inner_zero_right] using hup i hi
  · simpa only [inner_zero_right, neg_zero] using hdown i hi
  · refine clauses_four (p := fun i => x (fifth1235Rim i)) (lexClause_of_frontOf hv hf)
      (lexClause_of_notM ?_)
    exact fun hm => h ⟨hm.1, hm.2.2.1, hm.2.1⟩

/-- The two alternatives correspond to using vertex 1 alone or a point
on segment 13 that matches the fourth corner coordinate of vertex 2. -/
def ChamberFifth1235Comparison (N : NF29 x) : Prop :=
  let p := P2_sp N.a2 N.b2 N.h2 N.s N.t
  (N.s ≤ p ∧ (N.D234 < N.t ∨ 0 < N.a2 + N.s * N.h2)) ∨
    (p ≤ N.s ∧ 0 < N.a2 * N.t - N.b2 * N.s)

private theorem fifth1235_coefficient (N : NF29 x) :
    let p := P2_sp N.a2 N.b2 N.h2 N.s N.t
    N.s * (N.D234 - N.t) + (p - N.s) * (N.s - 1) =
      -S_sp N.s N.t * (N.a2 + N.s * N.h2) := by
  dsimp [P2_sp, NF29.D234, S_sp]
  ring

private theorem fifth1235_determinant (N : NF29 x) :
    N.t * P2_sp N.a2 N.b2 N.h2 N.s N.t - N.s * N.D234 =
      S_sp N.s N.t * (N.a2 * N.t - N.b2 * N.s) := by
  dsimp [P2_sp, NF29.D234, S_sp]
  ring

/-- A convex combination of vertices 1 and 3 contradicts failure in the
fifth-edge depth for every weakly obtuse corner metric. -/
theorem lexAny_of_chamberFifth1235 (N : NF29 x) (hOB : OB6 x) (ha : N.a2 < 0)
    (hc : ChamberFifth1235LexTilt N)
    (hp : N.s * (1 - N.h2) ≤ P2_sp N.a2 N.b2 N.h2 N.s N.t)
    (hcmp : ChamberFifth1235Comparison N) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  let S := S_sp N.s N.t
  let p := P2_sp N.a2 N.b2 N.h2 N.s N.t
  let D := N.D234
  let v := x 5 - x 6
  let l := min 1 (p / N.s)
  have hS : 0 < S := sub_pos.mpr N.hst
  have hl3 : 1 - N.h2 ≤ l :=
    le_min (by linarith [N.hh2]) ((le_div_iff₀ N.hs).2 (by simpa [mul_comm] using hp))
  have hl0 : 0 ≤ l := le_min zero_le_one (div_nonneg (fifth1235_p_pos N).le N.hs.le)
  have hl1 : l ≤ 1 := min_le_left _ _
  have hl4 : l * N.s ≤ p := (le_div_iff₀ N.hs).1 (min_le_right _ _)
  obtain ⟨hw1, hw3, hw5⟩ := fifth1235_failure N hc (fifth1235_front N ha hp) hn
  have hh : 0 ≤ ⟪x 2 - (l • x 1 + (1 - l) • x 3), v⟫ := by
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
    nlinarith only [mul_nonneg hl0 (sub_nonneg.mpr hw1),
      mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hw3)]
  have hcoords : S • (x 2 - (l • x 1 + (1 - l) • x 3)) =
      (p - l * N.s) • (x 4 - x 6) + (D - l * N.t) • v +
        (S * (N.h2 - (1 - l))) • (x 3 - x 6) := by
    calc
      _ = S • (x 2 - x 6) - l • (S • (x 1 - x 6)) -
          (S * (1 - l)) • (x 3 - x 6) := by module
      _ = _ := by
        change _ = (p - l * N.s) • (x 4 - x 6) + (D - l * N.t) • (x 5 - x 6) + _
        rw [(nf29_q_coords N).2.1, (nf29_q_coords N).2.2]
        dsimp only [D, NF29.D234, D234_sp, p]
        module
  have he := congrArg (fun u : ℝ³ => ⟪u, v⟫) hcoords
  simp only [inner_add_left, real_inner_smul_left] at he
  have hv : 0 < ⟪v, v⟫ := real_inner_self_pos.mpr
    (sub_ne_zero.mpr fun he => absurd (N.inj he) (by decide))
  have neg4 : (p - l * N.s) * ⟪x 4 - x 6, v⟫ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl4) hOB.2.2
  have neg3 : (S * (N.h2 - (1 - l))) * ⟪x 3 - x 6, v⟫ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hS.le (by linarith only [hl3])) hOB.2.1
  have hn5 (hl5 : D - l * N.t < 0) : False := by
    linarith only [he, neg3, neg4, mul_neg_of_neg_of_pos hl5 hv, mul_nonneg hS.le hh]
  rcases hcmp with ⟨hs, hD | hH⟩ | ⟨hs, hχ⟩
  · have hl : l = 1 := min_eq_left ((le_div_iff₀ N.hs).2 (by simpa using hs))
    apply hn5
    simpa [hl] using sub_neg.mpr hD
  · have hl : l = 1 := min_eq_left ((le_div_iff₀ N.hs).2 (by simpa using hs))
    have hv1 : N.s * ⟪x 4 - x 6, v⟫ ≤ (N.s - 1) * ⟪v, v⟫ := by
      have h := congrArg (fun u : ℝ³ => ⟪u, v⟫) (nf29_q_coords N).2.1
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at h
      change S * (⟪x 1, v⟫ - ⟪x 6, v⟫) =
        N.s * (⟪x 4, v⟫ - ⟪x 6, v⟫) + N.t * (⟪x 5, v⟫ - ⟪x 6, v⟫) at h
      have hdepth : ⟪x 1, v⟫ - ⟪x 6, v⟫ ≤ ⟪v, v⟫ := by
        rw [show ⟪v, v⟫ = ⟪x 5, v⟫ - ⟪x 6, v⟫ from inner_sub_left _ _ _]
        exact sub_le_sub_right hw5 _
      calc
        _ = S * (⟪x 1, v⟫ - ⟪x 6, v⟫) - N.t * ⟪v, v⟫ := by
          rw [inner_sub_left, show ⟪v, v⟫ = ⟪x 5, v⟫ - ⟪x 6, v⟫ from inner_sub_left _ _ _]
          linarith only [h]
        _ ≤ S * ⟪v, v⟫ - N.t * ⟪v, v⟫ :=
          sub_le_sub_right (mul_le_mul_of_nonneg_left hdepth hS.le) _
        _ = _ := by dsimp [S, S_sp]; ring
    have hcoeff : N.s * (D - N.t) + (p - N.s) * (N.s - 1) =
        -S * (N.a2 + N.s * N.h2) :=
      fifth1235_coefficient N
    have hlim := mul_nonneg (sub_nonneg.mpr (show N.s ≤ p from hs)) (sub_nonneg.mpr hv1)
    have hneg : (N.s * (D - N.t) + (p - N.s) * (N.s - 1)) * ⟪v, v⟫ < 0 := by
      rw [hcoeff]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hS) hH) hv
    rw [hl] at he hh neg3
    nlinarith only [mul_nonneg N.hs.le (mul_nonneg hS.le hh), congrArg (fun z : ℝ => N.s * z) he,
      mul_nonpos_of_nonneg_of_nonpos N.hs.le neg3, hlim, hneg, hl]
  · have hl : l = p / N.s := min_eq_right ((div_le_one N.hs).2 hs)
    have he : N.t * p - N.s * D = S * (N.a2 * N.t - N.b2 * N.s) := fifth1235_determinant N
    apply hn5
    rw [hl, div_mul_eq_mul_div, sub_neg]
    exact (lt_div_iff₀ N.hs).2 (by nlinarith only [he, mul_pos hS hχ])

/-- Outside the shape comparison the four leading-order depth inequalities
are feasible with `G55 = 1`, `g35 = 0` and `g45 = -u`. The remaining Gram
entries do not occur in these inequalities. -/
theorem fifth1235_leading_failure_of_not_comparison (N : NF29 x)
    (h : ¬ ChamberFifth1235Comparison N) :
    let p := P2_sp N.a2 N.b2 N.h2 N.s N.t
    ∃ u : ℝ, 0 ≤ u ∧ 1 - N.s ≤ N.s * u ∧
      (p - N.s) * u ≤ N.D234 - N.t ∧ p * u ≤ N.D234 := by
  let p := P2_sp N.a2 N.b2 N.h2 N.s N.t
  let D := N.D234
  have hp : 0 < p := fifth1235_p_pos N
  have hS : 0 < S_sp N.s N.t := sub_pos.mpr N.hst
  have ht : 1 - N.s < N.t := by linarith only [N.hst]
  by_cases hs : N.s ≤ p
  · have hD : N.t ≤ D :=
      le_of_not_gt fun hh => h (Or.inl ⟨hs, Or.inl hh⟩)
    have hH : N.a2 + N.s * N.h2 ≤ 0 :=
      le_of_not_gt fun hh => h (Or.inl ⟨hs, Or.inr hh⟩)
    by_cases hs1 : 1 ≤ N.s
    · exact ⟨0, le_rfl, by simpa using sub_nonpos.mpr hs1, by simpa using sub_nonneg.mpr hD,
        by simpa only [mul_zero] using (show 0 < N.D234 from N.d234).le⟩
    · let u := (1 - N.s) / N.s
      have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (le_of_not_ge hs1)) N.hs.le
      have hu' : N.s * u = 1 - N.s := by
        dsimp [u]
        field_simp [N.hs.ne']
      have he : N.s * (D - N.t) + (p - N.s) * (N.s - 1) =
          -S_sp N.s N.t * (N.a2 + N.s * N.h2) := fifth1235_coefficient N
      have hm : (p - N.s) * u ≤ D - N.t := by
        apply le_of_mul_le_mul_left _ N.hs
        nlinarith only [he, hu', mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hS.le) hH,
          congrArg (fun v : ℝ => (p - N.s) * v) hu']
      exact ⟨u, hu, hu'.ge, hm, by nlinarith only [hm, hu', ht]⟩
  · have hχ : N.a2 * N.t - N.b2 * N.s ≤ 0 :=
      le_of_not_gt fun hh => h (Or.inr ⟨(le_of_not_ge hs), hh⟩)
    let u := D / p
    have hu : p * u = D := by dsimp [u]; field_simp [hp.ne']
    have he : N.t * p - N.s * D = S_sp N.s N.t * (N.a2 * N.t - N.b2 * N.s) :=
      fifth1235_determinant N
    have hm : N.t ≤ N.s * u := by
      apply le_of_mul_le_mul_left _ hp
      nlinarith only [he, mul_nonpos_of_nonneg_of_nonpos hS.le hχ,
        congrArg (fun v : ℝ => N.s * v) hu]
    exact ⟨u, (div_pos N.d234 hp).le, ht.le.trans hm, by nlinarith only [hm, hu], hu.le⟩

end Minimality.H29

end
