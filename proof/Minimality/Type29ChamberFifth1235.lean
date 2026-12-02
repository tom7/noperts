module

public import Minimality.Type29ChamberCapFive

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

private theorem fifth1235_p_pos (N : NF29 x) : 0 < P2_sp N.a2 N.b2 N.h2 N.s N.t := by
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

private theorem fifth1235_front (N : NF29 x) (ha : N.a2 < 0)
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

private def fifth1235Rim : ZMod 4 → Fin 7 := ![1, 2, 3, 5]

private theorem fifth1235_failure (N : NF29 x) (hc : ChamberFifth1235 N)
    (hf : FrontOf (x 2) (x 5) (x 1) (x 3) (x 5 - x 6))
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    let v := x 5 - x 6
    ⟪x 1, v⟫ ≤ ⟪x 2, v⟫ ∧ ⟪x 3, v⟫ ≤ ⟪x 2, v⟫ ∧ ⟪x 1, v⟫ ≤ ⟪x 5, v⟫ := by
  let F := s0x_fac29 N.facets
  let v := x 5 - x 6
  let tilt := x 2 - x 6
  have hv : v ≠ 0 := sub_ne_zero.mpr fun h => absurd (N.inj h) (by decide)
  by_contra h
  apply hn
  refine lexAny_of_clauses F (le_refl 4) (c := fifth1235Rim) (by decide)
    (U := {0, 1, 2, 3}) (Dn := {4, 5, 6, 7, 8}) (by decide) v tilt 0 ?_ ?_ ?_
  · exact fun i hi => Or.inl (hc.1 i hi)
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.mpr (hc.2 4 (by decide)))
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · dsimp [v]
        rw [← F.hN, F.zero 5 5 (by decide), F.zero 5 6 (by decide), sub_self, neg_zero]
      · dsimp [tilt]
        rw [← F.hN, F.zero 5 6 (by decide), sub_zero, neg_pos]
        exact F.neg 5 2 (by decide)
    · exact Or.inl (neg_pos.mpr (hc.2 6 (by decide)))
    · apply Or.inl
      dsimp [v]
      rw [← F.hN, F.zero 7 6 (by decide), sub_zero, neg_pos]
      exact F.neg 7 5 (by decide)
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · dsimp [v]
        rw [← F.hN, F.zero 8 5 (by decide), F.zero 8 6 (by decide), sub_self, neg_zero]
      · dsimp [tilt]
        rw [← F.hN, F.zero 8 6 (by decide), sub_zero, neg_pos]
        exact F.neg 8 2 (by decide)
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
    (hc : ChamberFifth1235 N)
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
