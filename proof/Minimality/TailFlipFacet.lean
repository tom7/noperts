module

public import Minimality.TailFlip
public import Minimality.TailQNonpos

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Minimality.TailFlipFacet

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Z0
  Minimality.T24.ResidueRows Minimality.T24.TailCerts Minimality.Frame Minimality.TailQNonpos
  Minimality.RimCell

/-- determinants of the tail frame -/
noncomputable def aD (Y : Fin 7 → Fin 3 → ℝ) (i : Fin 7) : ℝ :=
  (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y i - Y 0]).det
noncomputable def dD (Y : Fin 7 → Fin 3 → ℝ) (i : Fin 7) : ℝ :=
  (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y i - Y 2]).det
noncomputable def LamD (Y : Fin 7 → Fin 3 → ℝ) : ℝ := Y 3 1 * aD Y 2 + (1 - Y 3 1) * aD Y 6

/-- (1) F1 -/
theorem F1_of_lam {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hLam : LamD Y < 0) :
    Y 5 1 < Y 3 1 := by
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  have hid : dD Y 0 * (Y 3 1 - Y 5 1) = Y 3 1 * dD Y 5 + s * (-LamD Y) := by
    unfold dD LamD aD
    rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      H.hY0, H.hY1, H.hY2, H.hY6]
    ring
  have hd0 : 0 < dD Y 0 := H.d0
  have hd5 : 0 < dD Y 5 := H.d5
  have hpos : 0 < dD Y 0 * (Y 3 1 - Y 5 1) := by
    rw [hid]; exact add_pos (mul_pos H.p31 hd5) (mul_pos H.hs (neg_pos.mpr hLam))
  have := (mul_pos_iff_of_pos_left hd0).mp hpos
  linarith

/-- (2) F4 -/
theorem F4_of_lam {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hLam : LamD Y < 0) :
    dD Y 5 < dD Y 0 := by
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  have hid : dD Y 0 - dD Y 5 =
      -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det + s * (aD Y 6 - aD Y 2) := by
    unfold dD aD
    rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      H.hY0, H.hY1, H.hY2, H.hY6]
    ring
  have hq : Y 3 1 * (aD Y 6 - aD Y 2) = aD Y 6 - LamD Y := by unfold LamD; ring
  have ha6 : 0 < aD Y 6 := H.a6
  have hpos : 0 < Y 3 1 * (aD Y 6 - aD Y 2) := by
    rw [hq]; linarith
  have h62 : 0 < aD Y 6 - aD Y 2 := (mul_pos_iff_of_pos_left H.p31).mp hpos
  have hc6 := H.c6
  nlinarith [mul_pos H.hs h62]

/-- Q = d0 - d4 -/
theorem dD_sub_Q {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    dD Y 0 - dD Y 4 = Qval Y t := by
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  unfold dD Qval
  rw [h3]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    H.hY0, H.hY1, H.hY2, H.hY6]
  ring

/-- Transfer of linear relations among frame coordinates to the `f k` values. -/
theorem rel_f {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (c : Fin 7 → ℝ)
    (hc : ∑ i, c i • frameY x 1 0 2 6 i = 0) (k : Fin 9) :
    ∑ i, c i * (F.f k (x i) - F.f k (x 1)) = 0 := by
  have hE := frameE_det_ne_of_fac F
  have hmul : ∀ v : Fin 7,
      WithLp.ofLp (x v - x 1) = (frameE x 1 0 2 6) *ᵥ (frameY x 1 0 2 6 v) := by
    intro v
    have hv := congrArg WithLp.ofLp (frame_eq (x := x) 1 0 2 6 hE v)
    simp only [WithLp.ofLp_add, Minimality.RimCell.emb] at hv
    rw [WithLp.ofLp_sub, hv]
    abel
  have h0 : ∑ i, c i • (x i - x 1) = 0 := by
    apply WithLp.ofLp_injective
    have : WithLp.ofLp (∑ i, c i • (x i - x 1)) =
        (frameE x 1 0 2 6) *ᵥ (∑ i, c i • frameY x 1 0 2 6 i) := by
      rw [WithLp.ofLp_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [WithLp.ofLp_smul, hmul, Matrix.mulVec_smul]
    rw [this, hc, Matrix.mulVec_zero]; rfl
  have h := congrArg (fun v => ⟪F.N k, v⟫) h0
  simp only [inner_sum, real_inner_smul_right, F.inner_sub, inner_zero_right] at h
  exact h

theorem small_eps (c1 c2 k1 k2 : ℝ) (h1 : 0 < c1) (h2 : 0 < c2) :
    ∃ ε : ℝ, 0 < ε ∧ 0 < c1 + ε * k1 ∧ 0 < c2 + ε * k2 := by
  have hden : 0 < 2 * (1 + |k1| + |k2|) := by positivity
  have hmp : 0 < min c1 c2 := lt_min h1 h2
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min c1 c2 / (2 * (1 + |k1| + |k2|)) := ⟨_, rfl⟩
  have hεpos : 0 < ε := hε ▸ div_pos hmp hden
  have hE : ε * (2 * (1 + |k1| + |k2|)) = min c1 c2 := by rw [hε]; field_simp
  have hm1 : min c1 c2 ≤ c1 := min_le_left _ _
  have hm2 : min c1 c2 ≤ c2 := min_le_right _ _
  have e1 := mul_le_mul_of_nonneg_left (neg_abs_le k1) hεpos.le
  have e2 := mul_le_mul_of_nonneg_left (neg_abs_le k2) hεpos.le
  have a1 := mul_nonneg hεpos.le (abs_nonneg k1)
  have a2 := mul_nonneg hεpos.le (abs_nonneg k2)
  refine ⟨ε, hεpos, ?_, ?_⟩ <;> nlinarith

/-- (3) F2: `q < b` gives a facet cell at facet `E = 046` (index 4). -/
theorem facetCellF_of_q_lt_b {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hqb : frameY x 1 0 2 6 3 1 < frameY x 1 0 2 6 4 1) : FacetCellF F := by
  obtain ⟨Y, hY_eq⟩ : ∃ Y, Y = frameY x 1 0 2 6 := ⟨_, rfl⟩
  have H : Facts Y s t := hY_eq ▸ facts_of_fac F hs ht hx3
  rw [← hY_eq] at hqb
  have hq : 0 < Y 3 1 := H.p31
  -- relation: f1 (x4) = (b/q) f1 (x3)
  have hrel : F.f 1 (x 4) = (Y 4 1 / Y 3 1) * F.f 1 (x 3) := by
    let c : Fin 7 → ℝ := ![-(Y 4 0 - (Y 4 1 / Y 3 1) * Y 3 0), 0, 0, -(Y 4 1 / Y 3 1), 1, 0,
      -(Y 4 2 - (Y 4 1 / Y 3 1) * Y 3 2)]
    have hc : ∑ i, c i • frameY x 1 0 2 6 i = 0 := by
      rw [← hY_eq]
      ext j
      simp only [Fin.sum_univ_seven, c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, H.hY0, H.hY1, H.hY2, H.hY6]
      fin_cases j <;> simp <;> field_simp <;> ring
    have h := rel_f F c hc 1
    simp only [Fin.sum_univ_seven, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    have z0 := F.zero 1 0 (by decide)
    have z1 := F.zero 1 1 (by decide)
    have z6 := F.zero 1 6 (by decide)
    rw [z0, z1, z6] at h
    field_simp at h ⊢
    linarith
  have n43 := F.neg 4 3 (by decide)
  have n42 := F.neg 4 2 (by decide)
  have n32 := F.neg 3 2 (by decide)
  have n82 := F.neg 8 2 (by decide)
  have n13 := F.neg 1 3 (by decide)
  have hβ : 0 < (Y 4 1 / Y 3 1 - 1) * -F.f 1 (x 3) := by
    have : 0 < Y 4 1 / Y 3 1 - 1 := by
      rw [sub_pos, one_lt_div hq]; exact hqb
    exact mul_pos this (neg_pos.mpr n13)
  obtain ⟨ε, hε, hc1, hc2⟩ := small_eps (-F.f 4 (x 3)) ((Y 4 1 / Y 3 1 - 1) * -F.f 1 (x 3))
    (F.f 4 (x 2)) (-(F.f 1 (x 2) - F.f 1 (x 4))) (neg_pos.mpr n43) hβ
  let u : ℝ³ := (x 4 - x 3) + ε • (x 2 - x 4)
  have hin : ∀ k, ⟪F.N k, u⟫ = (F.f k (x 4) - F.f k (x 3)) + ε * (F.f k (x 2) - F.f k (x 4)) := by
    intro k
    dsimp [u]
    rw [inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub]
  refine ⟨4, u, ?_, fun k hk => ?_⟩
  · rw [hin, F.zero 4 4 (by decide), zero_sub, sub_zero]
    linarith
  · have hk' : k = 3 ∨ k = 8 ∨ k = 1 := by simpa [nb] using hk
    rcases hk' with rfl | rfl | rfl
    · rw [hin, F.zero 3 4 (by decide), F.zero 3 3 (by decide)]
      nlinarith
    · rw [hin, F.zero 8 4 (by decide), F.zero 8 3 (by decide)]
      nlinarith
    · rw [hin, hrel]
      nlinarith

/-- (4) F3: `d0 < d4` gives a facet cell at facet `I = 346` (index 8). -/
theorem facetCellF_of_d0_lt_d4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h : dD (frameY x 1 0 2 6) 0 < dD (frameY x 1 0 2 6) 4) : FacetCellF F := by
  have H := facts_of_fac F hs ht hx3
  apply facetCellF_of_Q_neg F hs ht hx3
  have := dD_sub_Q H
  linarith

theorem flip_abs {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hLam : LamD Y < 0)
    (h2 : Y 4 1 < Y 3 1) (h3 : dD Y 4 < dD Y 0)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det) :
    IsRupert ((Finset.univ.image Y).image (emb E)) :=
  Minimality.TailFlip.tail_flip_rupert H hLam (F1_of_lam H hLam) h2 h3 (F4_of_lam H hLam) E hE

/-- (5) assembly -/
theorem tail_flip_or_facet {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hLam : LamD (frameY x 1 0 2 6) < 0)
    (hbq : frameY x 1 0 2 6 4 1 ≠ frameY x 1 0 2 6 3 1)
    (hdd : dD (frameY x 1 0 2 6) 0 ≠ dD (frameY x 1 0 2 6) 4)
    (hno : ¬ FacetCellF F)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det) :
    IsRupert ((Finset.univ.image (frameY x 1 0 2 6)).image (emb E)) := by
  have H := facts_of_fac F hs ht hx3
  have hA := facetCellF_of_q_lt_b F hs ht hx3
  have hB := facetCellF_of_d0_lt_d4 F hs ht hx3
  generalize frameY x 1 0 2 6 = Y at *
  have h2 : Y 4 1 < Y 3 1 := by
    rcases lt_or_gt_of_ne hbq with h | h
    · exact h
    · exact absurd (hA h) hno
  have h3 : dD Y 4 < dD Y 0 := by
    rcases lt_or_gt_of_ne hdd with h | h
    · exact absurd (hB h) hno
    · exact h
  exact flip_abs H hLam h2 h3 E hE

end Minimality.TailFlipFacet
