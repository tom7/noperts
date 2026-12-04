module

public import Minimality.Type24CorePieces15
public import Minimality.LevelChord
public import Minimality.RimCell

/-!
# Type24OB1Foot

Type 24 OB1: the apex foot view.  F1 (foot facts): m* = (1-s*) x0 + s* x6 - x1, s* = <x0-x6,x0-x1>/|x0-x6|^2 in (0,1) under OB1, <x0-x6,m*> = 0, <x0-x1,m*> = <x6-x1,m*> = |m*|^2 > 0, <x2-x1,m*> <= 0, height identity <x_v-x1,m*> = zeta (oblX0 + oblX6) + oblX2 h2.  F2 (foot letter): isRupert_levelChord on facet 016 (F.N 1) at view u0 = m* for the rims (0,6,2,3,5) (non-crown disjunction) and (0,6,3,5) (LC4).  Rows are explicit det3 sign hypotheses.  Satisfiable (EXACT, C++ BigRat, not Lean): 5-rim at madv.best M_u1_u901_123_C31_D_best (20 rim rows one sign, distinct depths, non-crown); 4-rim at M_fu_u9131_271_orig_-_best (15 rows one sign, distinct depths).  Not claimed: b3 >= 1 implies the foot letter (false, 643 crown shapes).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace

namespace Minimality.T24.Foot

open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC

/-! ## Generic vector core (frame `a, c, b`; `a = x0 - x1`, `c = x2 - x1`, `b = x6 - x1`) -/

/-- Foot parameter `s* = ⟪a - b, a⟫ / ‖a - b‖²`. -/
noncomputable def foot_sv (a b : ℝ³) : ℝ := ⟪a - b, a⟫ / ⟪a - b, a - b⟫

/-- Foot vector `m* = (1 - s*) a + s* b`. -/
noncomputable def foot_mv (a b : ℝ³) : ℝ³ := (1 - foot_sv a b) • a + foot_sv a b • b

theorem foot_vol_a (a b c : ℝ³) (hD : vol3 a c b ≠ 0) : a ≠ 0 := by
  rintro rfl; apply hD; simp [vol3]

theorem foot_vol_b (a b c : ℝ³) (hD : vol3 a c b ≠ 0) : b ≠ 0 := by
  rintro rfl; apply hD; simp [vol3]

theorem foot_vol_ab (a b c : ℝ³) (hD : vol3 a c b ≠ 0) : a - b ≠ 0 := by
  intro h; apply hD; rw [sub_eq_zero] at h; subst h; unfold vol3; ring

theorem foot_sv_pos (a b c : ℝ³) (hD : vol3 a c b ≠ 0) (hab : ⟪a, b⟫ ≤ 0) : 0 < foot_sv a b := by
  have h1 : 0 < ⟪a - b, a - b⟫ := real_inner_self_pos.2 (foot_vol_ab a b c hD)
  have h2 : 0 < ⟪a, a⟫ := real_inner_self_pos.2 (foot_vol_a a b c hD)
  unfold foot_sv
  apply div_pos _ h1
  rw [inner_sub_left, real_inner_comm a b]; linarith

theorem foot_sv_lt (a b c : ℝ³) (hD : vol3 a c b ≠ 0) (hab : ⟪a, b⟫ ≤ 0) : foot_sv a b < 1 := by
  have h1 : 0 < ⟪a - b, a - b⟫ := real_inner_self_pos.2 (foot_vol_ab a b c hD)
  have h2 : 0 < ⟪b, b⟫ := real_inner_self_pos.2 (foot_vol_b a b c hD)
  unfold foot_sv
  rw [div_lt_one h1]
  simp only [inner_sub_left, inner_sub_right, real_inner_comm a b]
  linarith

theorem foot_mv_eq (a b : ℝ³) : foot_mv a b = a - foot_sv a b • (a - b) := by
  unfold foot_mv; module

theorem foot_dm (a b c : ℝ³) (hD : vol3 a c b ≠ 0) : ⟪a - b, foot_mv a b⟫ = 0 := by
  have h1 : ⟪a - b, a - b⟫ ≠ 0 := (real_inner_self_pos.2 (foot_vol_ab a b c hD)).ne'
  rw [foot_mv_eq, inner_sub_right, inner_smul_right]
  unfold foot_sv; field_simp; ring

theorem foot_am (a b c : ℝ³) (hD : vol3 a c b ≠ 0) : ⟪a, foot_mv a b⟫ = ⟪foot_mv a b, foot_mv a b⟫ := by
  have hb : ⟪b, foot_mv a b⟫ = ⟪a, foot_mv a b⟫ := by
    have := foot_dm a b c hD
    rw [inner_sub_left] at this; linarith
  have e : ⟪foot_mv a b, foot_mv a b⟫ =
      (1 - foot_sv a b) * ⟪a, foot_mv a b⟫ + foot_sv a b * ⟪b, foot_mv a b⟫ := by
    show ⟪(1 - foot_sv a b) • a + foot_sv a b • b, foot_mv a b⟫ = _
    rw [inner_add_left, inner_smul_left, inner_smul_left]; simp
  rw [e, hb]; ring

theorem foot_bm (a b c : ℝ³) (hD : vol3 a c b ≠ 0) : ⟪b, foot_mv a b⟫ = ⟪foot_mv a b, foot_mv a b⟫ := by
  have := foot_dm a b c hD
  rw [inner_sub_left] at this
  have := foot_am a b c hD
  linarith

theorem foot_mv_ne (a b c : ℝ³) (hD : vol3 a c b ≠ 0) (hs1 : foot_sv a b < 1) :
    foot_mv a b ≠ 0 := by
  intro h
  have e1 : vol3 (foot_mv a b) c b = (1 - foot_sv a b) * vol3 a c b := by
    unfold foot_mv vol3; simp; ring
  have e2 : vol3 a c (foot_mv a b) = foot_sv a b * vol3 a c b := by
    unfold foot_mv vol3; simp; ring
  rw [h] at e1 e2
  have z1 : vol3 0 c b = 0 := by simp [vol3]
  have z2 : vol3 a c 0 = 0 := by simp [vol3]
  rw [z1] at e1; rw [z2] at e2
  have := mul_eq_zero.1 e1.symm
  rcases this with h1 | h1
  · linarith
  · exact hD h1

theorem foot_cm (a b c : ℝ³) (hs0 : 0 < foot_sv a b) (hs1 : foot_sv a b < 1)
    (hca : ⟪c, a⟫ ≤ 0) (hcb : ⟪c, b⟫ ≤ 0) : ⟪c, foot_mv a b⟫ ≤ 0 := by
  unfold foot_mv
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  nlinarith [mul_nonneg (sub_nonneg.2 hs1.le) (neg_nonneg.2 hca), mul_nonneg hs0.le (neg_nonneg.2 hcb)]

theorem foot_height (a b c w : ℝ³) (hD : vol3 a c b ≠ 0) :
    ⟪w, foot_mv a b⟫ = ⟪foot_mv a b, foot_mv a b⟫ * (vol3 w c b / vol3 a c b + vol3 a c w / vol3 a c b)
      + vol3 a w b / vol3 a c b * ⟪c, foot_mv a b⟫ := by
  have h := vol3_smul_cramer a c b w
  have key := congrArg (fun v => ⟪v, foot_mv a b⟫) h
  simp only [inner_smul_left, inner_add_left, foot_am a b c hD, foot_bm a b c hD] at key
  simp only [conj_trivial] at key
  field_simp
  linear_combination key

/-! ## The foot in the tree (`x : Fin 7 → ℝ³`) -/

/-- `s* = ⟪x0 - x6, x0 - x1⟫ / ‖x0 - x6‖²`. -/
noncomputable def foot_s (x : Fin 7 → ℝ³) : ℝ := ⟪x 0 - x 6, x 0 - x 1⟫ / ⟪x 0 - x 6, x 0 - x 6⟫

/-- `m* = (1 - s*) x0 + s* x6 - x1`. -/
noncomputable def foot_m (x : Fin 7 → ℝ³) : ℝ³ := (1 - foot_s x) • x 0 + foot_s x • x 6 - x 1

theorem foot_s_eq (x : Fin 7 → ℝ³) : foot_s x = foot_sv (x 0 - x 1) (x 6 - x 1) := by
  unfold foot_s foot_sv; rw [show x 0 - x 1 - (x 6 - x 1) = x 0 - x 6 by abel]

theorem foot_m_eq (x : Fin 7 → ℝ³) : foot_m x = foot_mv (x 0 - x 1) (x 6 - x 1) := by
  have := foot_s_eq x
  unfold foot_m foot_mv; rw [this]; module

theorem foot_det (x : Fin 7 → ℝ³) : det24 x = vol3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := rfl

theorem foot_s_pos {x : Fin 7 → ℝ³} (hD : det24 x ≠ 0) (hO : H24K.SAT.OB1 x) : 0 < foot_s x := by
  rw [foot_s_eq]; exact foot_sv_pos _ _ (x 2 - x 1) hD hO.2.1

theorem foot_s_lt {x : Fin 7 → ℝ³} (hD : det24 x ≠ 0) (hO : H24K.SAT.OB1 x) : foot_s x < 1 := by
  rw [foot_s_eq]; exact foot_sv_lt _ _ (x 2 - x 1) hD hO.2.1

/-- The foot is perpendicular to the edge `0-6`. -/
theorem foot_perp {x : Fin 7 → ℝ³} (hD : det24 x ≠ 0) : ⟪x 0 - x 6, foot_m x⟫ = 0 := by
  have := foot_dm (x 0 - x 1) (x 6 - x 1) (x 2 - x 1) hD
  rw [show x 0 - x 1 - (x 6 - x 1) = x 0 - x 6 by abel] at this
  rwa [foot_m_eq]

theorem foot_inner0 {x : Fin 7 → ℝ³} (hD : det24 x ≠ 0) : ⟪x 0 - x 1, foot_m x⟫ = ⟪foot_m x, foot_m x⟫ := by
  rw [foot_m_eq]; exact foot_am _ _ (x 2 - x 1) hD

theorem foot_inner6 {x : Fin 7 → ℝ³} (hD : det24 x ≠ 0) : ⟪x 6 - x 1, foot_m x⟫ = ⟪foot_m x, foot_m x⟫ := by
  rw [foot_m_eq]; exact foot_bm _ _ (x 2 - x 1) hD

/-- `m* ≠ 0`, so `‖m*‖² > 0`. -/
theorem foot_zeta_pos {x : Fin 7 → ℝ³} (hD : det24 x ≠ 0) (hO : H24K.SAT.OB1 x) :
    0 < ⟪foot_m x, foot_m x⟫ := by
  apply real_inner_self_pos.2
  rw [foot_m_eq]
  exact foot_mv_ne _ _ (x 2 - x 1) hD (foot_s_eq x ▸ foot_s_lt hD hO)

theorem foot_h2_nonpos {x : Fin 7 → ℝ³} (hD : det24 x ≠ 0) (hO : H24K.SAT.OB1 x) :
    ⟪x 2 - x 1, foot_m x⟫ ≤ 0 := by
  rw [foot_m_eq]
  refine foot_cm _ _ _ (foot_s_eq x ▸ foot_s_pos hD hO) (foot_s_eq x ▸ foot_s_lt hD hO) ?_ hO.2.2
  rw [real_inner_comm]; exact hO.1

/-- **Height identity**: `⟪x_v - x_1, m*⟫ = ζ (X0 v + X6 v) + X2 v · h2`. -/
theorem foot_height_x {x : Fin 7 → ℝ³} (hD : det24 x ≠ 0) (v : Fin 7) :
    ⟪x v - x 1, foot_m x⟫ = ⟪foot_m x, foot_m x⟫ * (oblX0 x v + oblX6 x v) +
      oblX2 x v * ⟪x 2 - x 1, foot_m x⟫ := by
  rw [foot_m_eq]
  have := foot_height (x 0 - x 1) (x 6 - x 1) (x 2 - x 1) (x v - x 1) hD
  unfold oblX0 oblX2 oblX6
  rw [foot_det]
  rw [this]

/-- Joint 0-6 depth: `⟪x0, m*⟫ = ⟪x6, m*⟫`. -/
theorem foot_depth_tie {x : Fin 7 → ℝ³} (hD : det24 x ≠ 0) : ⟪x 0, foot_m x⟫ = ⟪x 6, foot_m x⟫ := by
  have := foot_perp hD
  rw [inner_sub_left] at this; linarith

/-- Depth of `x6` above `x2` at the foot. -/
theorem foot_x2_lt {x : Fin 7 → ℝ³} (hD : det24 x ≠ 0) (hO : H24K.SAT.OB1 x) :
    ⟪x 2, foot_m x⟫ < ⟪x 6, foot_m x⟫ := by
  have h1 := foot_inner6 hD
  have h2 := foot_h2_nonpos hD hO
  have h3 := foot_zeta_pos hD hO
  rw [inner_sub_left] at h1 h2
  linarith


/-! ## F2: the foot letter (level chord on facet `016`, view `m*`) -/

section letter
variable {x : Fin 7 → ℝ³}

theorem foot_N_ne (F : S0xFac 9 s0x_S24 x) : F.N 1 ≠ 0 := by
  intro h
  have h1 := F.inner_sub 1 2 0
  have h2 := F.zero 1 0 (by simp [s0x_S24])
  have h3 := F.neg 1 2 (by simp [s0x_S24])
  rw [h, inner_zero_left, h2] at h1
  linarith

theorem foot_N_perp (F : S0xFac 9 s0x_S24 x) {i : Fin 7} (hi : i ∈ s0x_S24 1) :
    ⟪F.N 1, x i - x 0⟫ = 0 := by
  rw [F.inner_sub, F.zero 1 i hi, F.zero 1 0 (by simp [s0x_S24])]; ring

theorem foot_N_le (F : S0xFac 9 s0x_S24 x) (j : Fin 7) : ⟪F.N 1, x j⟫ ≤ ⟪F.N 1, x 0⟫ := by
  have := F.inner_sub 1 j 0
  have h2 := F.zero 1 0 (by simp [s0x_S24])
  have h3 := F.le 1 j
  rw [inner_sub_right] at this; linarith

theorem foot_N_plane (F : S0xFac 9 s0x_S24 x) {j : Fin 7} (h : ⟪F.N 1, x j⟫ = ⟪F.N 1, x 0⟫) :
    j = 0 ∨ j = 1 ∨ j = 6 := by
  by_contra hc
  push Not at hc
  have hn : j ∉ s0x_S24 1 := by
    simp only [s0x_S24]; simp [Matrix.cons_val_one, hc.1, hc.2.1, hc.2.2]
  have := F.inner_sub 1 j 0
  have h2 := F.zero 1 0 (by simp [s0x_S24])
  have h3 := F.neg 1 j hn
  rw [inner_sub_right] at this; linarith

/-- **Foot letter (generic rim).**  The level chord `0-6` of facet `016` at the foot view `m*`, for a rim
`r` (`r 0 = 0`, `r 1 = 6`) whose rim rows at `m*` are positive (`hR`) and whose merged cycle is
unimodal (`hU`).  `hdir` and `hF` are the orientation rows of the plane `016`. -/
theorem foot_rupert_gen (F : S0xFac 9 s0x_S24 x) (hD : det24 x ≠ 0) (hO : H24K.SAT.OB1 x)
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) (r : ZMod (N + 1) → Fin 7) (hr0 : r 0 = 0) (hr1 : r 1 = 6)
    (σ s : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hdir : 0 < σ * det3 (F.N 1) (x 6 - x 0) (foot_m x))
    (hF : 0 < s * det3 (x 6 - x 0) (x 1 - x 0) (F.N 1))
    (hR : ∀ i : ZMod (N + 1), i ≠ 0 → ∀ j : Fin 7, j ≠ r i → j ≠ r (i + 1) →
      0 < σ * det3 (x (r (i + 1)) - x (r i)) (x j - x (r i)) (foot_m x))
    (hU : IsCyclicUnimodal (skipAt (fun i => ⟪x (r i), foot_m x⟫) 0)) :
    IsRupert (Finset.univ.image x) := by
  have h0 : (0 : Fin 7) ∈ s0x_S24 1 := by simp [s0x_S24]
  have h6 : (6 : Fin 7) ∈ s0x_S24 1 := by simp [s0x_S24]
  have hu : ⟪F.N 1, foot_m x⟫ = 0 := by
    rw [foot_m_eq, foot_mv]
    have a0 := foot_N_perp F h0
    have a6 := foot_N_perp F h6
    have e0 : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
      have := F.inner_sub 1 0 1; rw [this, F.zero 1 0 h0, F.zero 1 1 (by simp [s0x_S24])]; ring
    have e6 : ⟪F.N 1, x 6 - x 1⟫ = 0 := by
      have := F.inner_sub 1 6 1; rw [this, F.zero 1 6 h6, F.zero 1 1 (by simp [s0x_S24])]; ring
    rw [inner_add_right, inner_smul_right, inner_smul_right, e0, e6]; ring
  have hm : foot_m x ≠ 0 := by
    intro h; have := foot_zeta_pos hD hO; rw [h] at this; simp at this
  refine isRupert_levelChord (Finset.univ.image x) (F.N 1) (foot_m x) (⟪F.N 1, x 0⟫) σ s hσ
    (foot_N_ne F) hm hu ?_ hN (fun i => x (r i)) (fun i => Finset.mem_image_of_mem x (Finset.mem_univ _))
    (by simp [hr0]) ?_ ?_ ?_ ?_ ?_ ?_
  · intro y hy; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy; exact foot_N_le F j
  · simp only [hr1]
    have := F.inner_sub 1 6 0
    rw [inner_sub_right] at this
    rw [F.zero 1 6 h6, F.zero 1 0 h0] at this; linarith
  · simpa [hr0, hr1] using hdir
  · intro y hy hyh h1 h2
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    simp only [hr0, hr1] at h1 h2 ⊢
    rcases foot_N_plane F hyh with rfl | rfl | rfl
    · exact (h1 rfl).elim
    · exact hF
    · exact (h2 rfl).elim
  · intro i hi y hy h1 h2
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact hR i hi j (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))
  · simp only [hr0, hr1]; exact foot_depth_tie hD
  · exact hU

/-- Rim of the 5-case, `(0, 6, 2, 3, 5)`. -/
def foot_r5 : ZMod 5 → Fin 7 := ![0, 6, 2, 3, 5]

/-- Rim of the 4-case, `(0, 6, 3, 5)` (the rim `(0, 5, 3, 6)` read from the chord `0 → 6`). -/
def foot_r4 : ZMod 4 → Fin 7 := ![0, 6, 3, 5]

/-- **Foot letter, 5-rim `(0, 6, 2, 3, 5)`.**  The non-crown disjunction `hnc` and distinct depths. -/
theorem foot_rupert_five (F : S0xFac 9 s0x_S24 x) (hD : det24 x ≠ 0) (hO : H24K.SAT.OB1 x)
    (σ s : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hdir : 0 < σ * det3 (F.N 1) (x 6 - x 0) (foot_m x))
    (hF : 0 < s * det3 (x 6 - x 0) (x 1 - x 0) (F.N 1))
    (hR : ∀ i : ZMod 5, i ≠ 0 → ∀ j : Fin 7, j ≠ foot_r5 i → j ≠ foot_r5 (i + 1) →
      0 < σ * det3 (x (foot_r5 (i + 1)) - x (foot_r5 i)) (x j - x (foot_r5 i)) (foot_m x))
    (d63 : ⟪x 6, foot_m x⟫ ≠ ⟪x 3, foot_m x⟫) (d65 : ⟪x 6, foot_m x⟫ ≠ ⟪x 5, foot_m x⟫)
    (d23 : ⟪x 2, foot_m x⟫ ≠ ⟪x 3, foot_m x⟫) (d25 : ⟪x 2, foot_m x⟫ ≠ ⟪x 5, foot_m x⟫)
    (d35 : ⟪x 3, foot_m x⟫ ≠ ⟪x 5, foot_m x⟫)
    (hnc : ⟪x 6, foot_m x⟫ < ⟪x 5, foot_m x⟫ ∨ ⟪x 3, foot_m x⟫ < ⟪x 2, foot_m x⟫ ∨
      ⟪x 3, foot_m x⟫ < ⟪x 5, foot_m x⟫) :
    IsRupert (Finset.univ.image x) := by
  have h26 := foot_x2_lt hD hO
  refine foot_rupert_gen F hD hO (N := 4) (by norm_num) foot_r5 rfl rfl σ s hσ hdir hF hR ?_
  have hz : skipAt (fun i => ⟪x (foot_r5 i), foot_m x⟫) 0 =
      ![⟪x 6, foot_m x⟫, ⟪x 2, foot_m x⟫, ⟪x 3, foot_m x⟫, ⟪x 5, foot_m x⟫] := by
    funext j; fin_cases j <;> rfl
  have n1 := h26.ne
  rw [hz]
  refine RimCell.isCyclicUnimodal_four _ ?_ ?_ ?_
  · intro p q hpq
    fin_cases p <;> fin_cases q <;> first | rfl | (exfalso; simp [n1, n1.symm, d63, d63.symm, d65, d65.symm,
      d23, d23.symm, d25, d25.symm, d35, d35.symm] at hpq)
  · simp; rcases hnc with h | h | h <;> simp [h]
  · simp [h26]

/-- **Foot letter, 4-rim `(0, 5, 3, 6)`** (read from the chord as `(0, 6, 3, 5)`): distinct merged depths
`6, 3, 5` at the foot suffice (LC4). -/
theorem foot_rupert_four (F : S0xFac 9 s0x_S24 x) (hD : det24 x ≠ 0) (hO : H24K.SAT.OB1 x)
    (σ s : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hdir : 0 < σ * det3 (F.N 1) (x 6 - x 0) (foot_m x))
    (hF : 0 < s * det3 (x 6 - x 0) (x 1 - x 0) (F.N 1))
    (hR : ∀ i : ZMod 4, i ≠ 0 → ∀ j : Fin 7, j ≠ foot_r4 i → j ≠ foot_r4 (i + 1) →
      0 < σ * det3 (x (foot_r4 (i + 1)) - x (foot_r4 i)) (x j - x (foot_r4 i)) (foot_m x))
    (d63 : ⟪x 6, foot_m x⟫ ≠ ⟪x 3, foot_m x⟫) (d65 : ⟪x 6, foot_m x⟫ ≠ ⟪x 5, foot_m x⟫)
    (d35 : ⟪x 3, foot_m x⟫ ≠ ⟪x 5, foot_m x⟫) :
    IsRupert (Finset.univ.image x) := by
  refine foot_rupert_gen F hD hO (N := 3) (by norm_num) foot_r4 rfl rfl σ s hσ hdir hF hR ?_
  have hz : skipAt (fun i => ⟪x (foot_r4 i), foot_m x⟫) 0 =
      ![⟪x 6, foot_m x⟫, ⟪x 3, foot_m x⟫, ⟪x 5, foot_m x⟫] := by
    funext j; fin_cases j <;> rfl
  refine isCyclicUnimodal_three _ ?_
  rw [hz]
  intro p q hpq
  fin_cases p <;> fin_cases q <;> first | rfl | (exfalso; simp [d63, d63.symm, d65, d65.symm,
      d35, d35.symm] at hpq)

end letter

end Minimality.T24.Foot
