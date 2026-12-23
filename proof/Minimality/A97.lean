module

public import Minimality.A95

@[expose] public section

set_option autoImplicit false

/-!
# A97: guard leaf -- tau > 0 and B5 > 0 closures (Astra A95 sec. 1-3)  -- SKELETON + fill
-/

namespace Minimality.A97

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym
open Minimality.B17 Minimality.Res236K
open Minimality.A59 Minimality.A46 Minimality.A88 Minimality.A65 Minimality.A95 Minimality.T24.ViewGen

variable {x : Fin 7 → ℝ³}

/-! ### (0) T facet signs without s < 1 (A95 sec. 1a (2)) and the copied A65 closers with `n8(T) > 0` -/

private theorem T_signs0 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (ht1 : t < 1) :
    ⟪F.N 0, Tv x⟫ < 0 ∧ ⟪F.N 1, Tv x⟫ < 0 ∧ ⟪F.N 2, Tv x⟫ < 0 ∧ ⟪F.N 3, Tv x⟫ = 0 ∧
      ⟪F.N 4, Tv x⟫ < 0 ∧ 0 < ⟪F.N 6, Tv x⟫ ∧ 0 < ⟪F.N 7, Tv x⟫ := by
  have hρ : 0 < rho x := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1
  have hν : 0 < nu x := A46b.nu_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).2
  have hx3 := hCR.2.2.2.2.2.2.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have NT : ∀ k : Fin 9, ⟪F.N k, Tv x⟫ = nu x * ⟪F.N k, x 4 - x 0⟫ + rho x * ⟪F.N k, x 5 - x 0⟫ := by
    intro k; unfold Tv; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have NL : ∀ k : Fin 9, ⟪F.N k, x 3 - x 0⟫ = s * ⟪F.N k, x 4 - x 0⟫ + t * ⟪F.N k, x 5 - x 0⟫ := by
    intro k; rw [hx3, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  -- facet 6
  have h6N : 0 < ⟪F.N 6, x 5 - x 0⟫ := by
    rw [F.inner_sub, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)]
  have e6 : s * ⟪F.N 6, x 4 - x 0⟫ = (1 - t) * ⟪F.N 6, x 5 - x 0⟫ := by
    have h := NL 6
    rw [F.inner_sub, F.zero 6 3 (by decide)] at h
    have h' : ⟪F.N 6, x 5 - x 0⟫ = -F.f 6 (x 0) := by
      rw [F.inner_sub, F.zero 6 5 (by decide)]; ring
    linarith
  have h6M : 0 < ⟪F.N 6, x 4 - x 0⟫ := by
    exact pos_of_mul_pos_right (e6.symm ▸ mul_pos (sub_pos.2 ht1) h6N) hs.le
  have m0 : ⟪F.N 0, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 4 (by decide)]
  have n0 : ⟪F.N 0, x 5 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 5 (by decide)]
  have m1 : ⟪F.N 1, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 0 (by decide)]; linarith [F.neg 1 4 (by decide)]
  have n1 : ⟪F.N 1, x 5 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 0 (by decide)]; linarith [F.neg 1 5 (by decide)]
  have m2 : ⟪F.N 2, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 4 (by decide)]
  have n2 : ⟪F.N 2, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 2 0 (by decide), F.zero 2 5 (by decide)]; ring
  have m3 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 4 (by decide)]; ring
  have n3 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 5 (by decide)]; ring
  have m4 : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]; ring
  have n4 : ⟪F.N 4, x 5 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)]
  obtain ⟨h7M, h7N⟩ := HB.hB_of_core hCR hq hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [NT]; exact add_neg (mul_neg_of_pos_of_neg hν m0) (mul_neg_of_pos_of_neg hρ n0)
  · rw [NT]; exact add_neg (mul_neg_of_pos_of_neg hν m1) (mul_neg_of_pos_of_neg hρ n1)
  · rw [NT, n2, mul_zero, add_zero]; exact mul_neg_of_pos_of_neg hν m2
  · rw [NT, m3, n3]; ring
  · rw [NT, m4, mul_zero, zero_add]; exact mul_neg_of_pos_of_neg hρ n4
  · rw [NT]; exact add_pos (mul_pos hν h6M) (mul_pos hρ h6N)
  · rw [NT]; exact add_pos (mul_pos hν h7M) (mul_pos hρ h7N)

theorem T_signsX (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (h8 : 0 < ⟪F.N 8, Tv x⟫) (ht1 : t < 1) :
    ⟪F.N 0, Tv x⟫ < 0 ∧ ⟪F.N 1, Tv x⟫ < 0 ∧ ⟪F.N 2, Tv x⟫ < 0 ∧ ⟪F.N 3, Tv x⟫ = 0 ∧
      ⟪F.N 4, Tv x⟫ < 0 ∧ 0 < ⟪F.N 6, Tv x⟫ ∧ 0 < ⟪F.N 7, Tv x⟫ ∧ 0 < ⟪F.N 8, Tv x⟫ := by
  obtain ⟨a, b, c, d, e, f, g⟩ := T_signs0 F hCR hq hr hR ht1
  exact ⟨a, b, c, d, e, f, g, h8⟩

private theorem depth_45X (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (h8 : 0 < ⟪F.N 8, Tv x⟫) (ht1 : t < 1) :
    ⟪x 0, Tv x⟫ < ⟪x 4, Tv x⟫ ∧ ⟪x 0, Tv x⟫ < ⟪x 5, Tv x⟫ := by
  obtain ⟨hD0, hW0, hQ0, hDW, hDQ, hWQ⟩ := frame_orth F hCR hq hr hR
  have e4 := O38SubC.orth3_inner (x 2 - x 6) (A65.Wv x) (F.N 7) (x 4 - x 0) (Tv x) hD0 hW0 hQ0 hDW hDQ hWQ
  have e5 := O38SubC.orth3_inner (x 2 - x 6) (A65.Wv x) (F.N 7) (x 5 - x 0) (Tv x) hD0 hW0 hQ0 hDW hDQ hWQ
  have hρ : 0 < rho x := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1
  have hν : 0 < nu x := A46b.nu_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).2
  obtain ⟨-, -, -, -, -, -, s7, -⟩ := T_signsX F hCR hq hr hR h8 ht1
  obtain ⟨hB4, hB5⟩ := HB.hB_of_core hCR hq hr
  obtain ⟨m4, m5⟩ := MW_pos F hCR hR
  have hTD : ⟪Tv x, x 2 - x 6⟫ = 0 := T_perpD
  have hTW : 0 < ⟪Tv x, A65.Wv x⟫ := by
    unfold Tv; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linarith only [mul_pos hν m4, mul_pos hρ m5, hν, m4, hρ, m5]
  have hTQ : 0 < ⟪Tv x, F.N 7⟫ := by rw [real_inner_comm]; exact s7
  have q4 : 0 < ⟪x 4 - x 0, F.N 7⟫ := by rw [real_inner_comm]; exact hB4
  have q5 : 0 < ⟪x 5 - x 0, F.N 7⟫ := by rw [real_inner_comm]; exact hB5
  have wpos := real_inner_self_pos.2 hW0
  have qpos := real_inner_self_pos.2 hQ0
  have p4 : 0 < ⟪x 4 - x 0, Tv x⟫ := by
    rw [e4, hTD, mul_zero, zero_div, zero_add]
    exact add_pos (div_pos (mul_pos m4 hTW) wpos) (div_pos (mul_pos q4 hTQ) qpos)
  have p5 : 0 < ⟪x 5 - x 0, Tv x⟫ := by
    rw [e5, hTD, mul_zero, zero_div, zero_add]
    exact add_pos (div_pos (mul_pos m5 hTW) wpos) (div_pos (mul_pos q5 hTQ) qpos)
  rw [inner_sub_left] at p4 p5
  constructor <;> linarith only [p4, p5]

/-! ## 2b: tilts and the generic closers -/

private theorem upPX (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (h8 : 0 < ⟪F.N 8, Tv x⟫) (ht1 : t < 1)
    (R e : ℝ³) (h3 : 0 < ⟪F.N 3, R⟫) :
    ∀ t ∈ ({3, 6, 7, 8} : Finset (Fin 9)), LexPos3 ⟪F.N t, Tv x⟫ ⟪F.N t, R⟫ ⟪F.N t, e⟫ := by
  obtain ⟨-, -, -, s3, -, s6, s7, s8⟩ := T_signsX F hCR hq hr hR h8 ht1
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact lex_up_tie s3 h3
  · exact Or.inl s6
  · exact Or.inl s7
  · exact Or.inl s8

/-- Facet rows for `rimP` (down `{0,1,2,4,5}`). -/
private theorem dnPX (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (h8 : 0 < ⟪F.N 8, Tv x⟫) (ht1 : t < 1)
    (R e : ℝ³) (h5 : ⟪F.N 5, Tv x⟫ < 0 ∨ (⟪F.N 5, Tv x⟫ = 0 ∧ ⟪F.N 5, R⟫ < 0)) :
    ∀ t ∈ ({0, 1, 2, 4, 5} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, Tv x⟫) (-⟪F.N t, R⟫) (-⟪F.N t, e⟫) := by
  obtain ⟨s0, s1, s2, -, s4, -, -, -⟩ := T_signsX F hCR hq hr hR h8 ht1
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact lp_neg s0
  · exact lp_neg s1
  · exact lp_neg s2
  · exact lp_neg s4
  · rcases h5 with h | ⟨h, h'⟩
    · exact lp_neg h
    · exact lex_dn_tie h h'

/-- Facet rows for `rimN` (up `{6,7,8}`). -/
private theorem upNX (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (h8 : 0 < ⟪F.N 8, Tv x⟫) (ht1 : t < 1)
    (R e : ℝ³) :
    ∀ t ∈ ({6, 7, 8} : Finset (Fin 9)), LexPos3 ⟪F.N t, Tv x⟫ ⟪F.N t, R⟫ ⟪F.N t, e⟫ := by
  obtain ⟨-, -, -, -, -, s6, s7, s8⟩ := T_signsX F hCR hq hr hR h8 ht1
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact Or.inl s6
  · exact Or.inl s7
  · exact Or.inl s8

/-- Facet rows for `rimN` (down `{0,..,5}`; `3` at level 2). -/
private theorem dnNX (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (h8 : 0 < ⟪F.N 8, Tv x⟫) (ht1 : t < 1)
    (R e : ℝ³) (h3 : ⟪F.N 3, R⟫ < 0) (h5 : ⟪F.N 5, Tv x⟫ < 0) :
    ∀ t ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, Tv x⟫) (-⟪F.N t, R⟫) (-⟪F.N t, e⟫) := by
  obtain ⟨s0, s1, s2, s3, s4, -, -, -⟩ := T_signsX F hCR hq hr hR h8 ht1
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lp_neg s0
  · exact lp_neg s1
  · exact lp_neg s2
  · exact lex_dn_tie s3 h3
  · exact lp_neg s4
  · exact lp_neg h5

private theorem close_low4X (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (h8 : 0 < ⟪F.N 8, Tv x⟫) (ht1 : t < 1)
    (R : ℝ³) (h3 : 0 < ⟪F.N 3, R⟫) (hDR : 0 < ⟪x 2 - x 6, R⟫)
    (h5 : ⟪F.N 5, Tv x⟫ < 0 ∨ (⟪F.N 5, Tv x⟫ = 0 ∧ ⟪F.N 5, R⟫ < 0))
    (h46 : LL x (Tv x) R (x 4 - x 6) 4 6) : Gen.LexAny F := by
  obtain ⟨d4, d5⟩ := depth_45X F hCR hq hr hR h8 ht1
  have hDR' : ⟪x 6, R⟫ < ⟪x 2, R⟫ := by rw [inner_sub_left] at hDR; linarith
  refine gen_closer F rimP (by norm_num) rimP_inj {3, 6, 7, 8} {0, 1, 2, 4, 5} rimP_cyc (Tv x) R (x 4 - x 6)
    (upPX F hCR hq hr hR h8 ht1 R _ h3) (dnPX F hCR hq hr hR h8 ht1 R _ h5) prsLow4 ?_ prs_ok.1
  intro p hp
  simp only [prsLow4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ll_of_lt d4
  · exact h46
  · exact ll_of_eq_lt T_z26.symm hDR'
  · exact ll_of_lt d5

private theorem close_low5X (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (h8 : 0 < ⟪F.N 8, Tv x⟫) (ht1 : t < 1)
    (R : ℝ³) (h3 : 0 < ⟪F.N 3, R⟫) (hDR : ⟪x 2 - x 6, R⟫ < 0)
    (h5 : ⟪F.N 5, Tv x⟫ < 0 ∨ (⟪F.N 5, Tv x⟫ = 0 ∧ ⟪F.N 5, R⟫ < 0))
    (h52 : LL x (Tv x) R (x 4 - x 6) 5 2) : Gen.LexAny F := by
  obtain ⟨d4, d5⟩ := depth_45X F hCR hq hr hR h8 ht1
  have hDR' : ⟪x 2, R⟫ < ⟪x 6, R⟫ := by rw [inner_sub_left] at hDR; linarith
  refine gen_closer F rimP (by norm_num) rimP_inj {3, 6, 7, 8} {0, 1, 2, 4, 5} rimP_cyc (Tv x) R (x 4 - x 6)
    (upPX F hCR hq hr hR h8 ht1 R _ h3) (dnPX F hCR hq hr hR h8 ht1 R _ h5) prsLow5 ?_ prs_ok.2.1
  intro p hp
  simp only [prsLow5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ll_of_lt d5
  · exact h52
  · exact ll_of_eq_lt T_z26 hDR'
  · exact ll_of_lt d4

/-- `z3 > z4` or `z3 > z5` (any view `Tv`): `s + t > 1` and `z4, z5 > z0`. -/
private theorem z3_gt_minX (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (h8 : 0 < ⟪F.N 8, Tv x⟫) (ht1 : t < 1) :
    ⟪x 4, Tv x⟫ < ⟪x 3, Tv x⟫ ∨ ⟪x 5, Tv x⟫ < ⟪x 3, Tv x⟫ := by
  have hx3 := hCR.2.2.2.2.2.2.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hst := TailHinge.s_add_t_gt_one F hx3
  obtain ⟨d4, d5⟩ := depth_45X F hCR hq hr hR h8 ht1
  have L := depth3 hx3 (Tv x)
  rw [inner_sub_left, inner_sub_left, inner_sub_left] at L
  rcases le_total ⟪x 4, Tv x⟫ ⟪x 5, Tv x⟫ with h | h
  · left; linarith only [mul_nonneg ht.le (sub_nonneg.2 h), mul_pos hst (sub_pos.2 d4), L, ht, h, hst, d4]
  · right; linarith only [mul_nonneg hs.le (sub_nonneg.2 h), mul_pos hst (sub_pos.2 d5), L, hs, h, hst, d5]

private theorem close_highX (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (h8 : 0 < ⟪F.N 8, Tv x⟫) (ht1 : t < 1)
    (R : ℝ³) (h3 : ⟪F.N 3, R⟫ < 0) (hDR : 0 < ⟪x 2 - x 6, R⟫) (h5 : ⟪F.N 5, Tv x⟫ < 0)
    (h4 : ⟪x 2, Tv x⟫ < ⟪x 4, Tv x⟫) (h5' : ⟪x 2, Tv x⟫ < ⟪x 5, Tv x⟫) : Gen.LexAny F := by
  have hDR' : ⟪x 6, R⟫ < ⟪x 2, R⟫ := by rw [inner_sub_left] at hDR; linarith
  have hU := upNX F hCR hq hr hR h8 ht1 R (x 4 - x 6)
  have hD := dnNX F hCR hq hr hR h8 ht1 R (x 4 - x 6) h3 h5
  rcases z3_gt_minX F hCR hq hr hR h8 ht1 with h | h
  · refine gen_closer F rimN (by norm_num) rimN_inj {6, 7, 8} {0, 1, 2, 3, 4, 5} rimN_cyc (Tv x) R
      (x 4 - x 6) hU hD prsHighA ?_ prs_ok.2.2.1
    intro p hp
    simp only [prsHighA, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ll_of_eq_lt T_z26.symm hDR'
    · exact ll_of_lt h5'
    · exact ll_of_lt (show ⟪x 6, Tv x⟫ < ⟪x 4, Tv x⟫ by rw [← T_z26]; exact h4)
    · exact ll_of_lt h
  · refine gen_closer F rimN (by norm_num) rimN_inj {6, 7, 8} {0, 1, 2, 3, 4, 5} rimN_cyc (Tv x) R
      (x 4 - x 6) hU hD prsHighB ?_ prs_ok.2.2.2.1
    intro p hp
    simp only [prsHighB, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ll_of_eq_lt T_z26.symm hDR'
    · exact ll_of_lt h5'
    · exact ll_of_lt (show ⟪x 6, Tv x⟫ < ⟪x 4, Tv x⟫ by rw [← T_z26]; exact h4)
    · exact ll_of_lt h

private theorem close_tie4X (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (h8 : 0 < ⟪F.N 8, Tv x⟫) (ht1 : t < 1)
    (R : ℝ³) (h3 : ⟪F.N 3, R⟫ < 0) (hDR : 0 < ⟪x 2 - x 6, R⟫) (h5 : ⟪F.N 5, Tv x⟫ < 0)
    (h4 : ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫) (h5' : ⟪x 2, Tv x⟫ < ⟪x 5, Tv x⟫) : Gen.LexAny F := by
  have hx3 := hCR.2.2.2.2.2.2.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hst := TailHinge.s_add_t_gt_one F hx3
  obtain ⟨d4, d5⟩ := depth_45X F hCR hq hr hR h8 ht1
  have hx := H24.SAT.inj_of_fac F
  have h46 : x 4 ≠ x 6 := hx.ne (show (4 : Fin 7) ≠ 6 by decide)
  have hDR' : ⟪x 6, R⟫ < ⟪x 2, R⟫ := by rw [inner_sub_left] at hDR; linarith
  have h43 : ⟪x 4, Tv x⟫ < ⟪x 3, Tv x⟫ := by
    have L := depth3 hx3 (Tv x)
    rw [inner_sub_left, inner_sub_left, inner_sub_left] at L
    linarith only [mul_pos ht (show 0 < ⟪x 5, Tv x⟫ - ⟪x 4, Tv x⟫ by linarith),
      mul_pos hst (sub_pos.2 d4), h4, h5', L, ht, hst, d4]
  have hU := upNX F hCR hq hr hR h8 ht1 R (x 4 - x 6)
  have hD := dnNX F hCR hq hr hR h8 ht1 R (x 4 - x 6) h3 h5
  have t46 : ⟪x 6, Tv x⟫ = ⟪x 4, Tv x⟫ := by rw [← T_z26]; exact h4.symm
  rcases lt_or_ge ⟪x 4, R⟫ ⟪x 6, R⟫ with h | h
  · refine gen_closer F rimN (by norm_num) rimN_inj {6, 7, 8} {0, 1, 2, 3, 4, 5} rimN_cyc (Tv x) R
      (x 4 - x 6) hU hD prsTie4A ?_ prs_ok.2.2.2.2.1
    intro p hp
    simp only [prsTie4A, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ll_of_eq_lt T_z26.symm hDR'
    · exact ll_of_lt h5'
    · exact ll_of_lt h43
    · exact ll_of_eq_lt t46.symm h
  · refine gen_closer F rimN (by norm_num) rimN_inj {6, 7, 8} {0, 1, 2, 3, 4, 5} rimN_cyc (Tv x) R
      (x 4 - x 6) hU hD prsTie4B ?_ prs_ok.2.2.2.2.2.1
    intro p hp
    simp only [prsTie4B, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ll_of_eq_lt T_z26.symm hDR'
    · exact ll_of_lt h5'
    · exact ll_of_lt h43
    · exact ll_64 h46 t46 h

private theorem close_tie5X (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (h8 : 0 < ⟪F.N 8, Tv x⟫) (ht1 : t < 1)
    (R : ℝ³) (h3 : ⟪F.N 3, R⟫ < 0) (hDR : ⟪x 2 - x 6, R⟫ < 0) (h5 : ⟪F.N 5, Tv x⟫ < 0)
    (h5' : ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫) (h4 : ⟪x 2, Tv x⟫ < ⟪x 4, Tv x⟫) : Gen.LexAny F := by
  have hx3 := hCR.2.2.2.2.2.2.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hst := TailHinge.s_add_t_gt_one F hx3
  obtain ⟨d4, d5⟩ := depth_45X F hCR hq hr hR h8 ht1
  have hx := H24.SAT.inj_of_fac F
  have h52 : x 5 ≠ x 2 := hx.ne (show (5 : Fin 7) ≠ 2 by decide)
  have hDR' : ⟪x 2, R⟫ < ⟪x 6, R⟫ := by rw [inner_sub_left] at hDR; linarith
  have h53 : ⟪x 5, Tv x⟫ < ⟪x 3, Tv x⟫ := by
    have L := depth3 hx3 (Tv x)
    rw [inner_sub_left, inner_sub_left, inner_sub_left] at L
    linarith only [mul_pos hs (show 0 < ⟪x 4, Tv x⟫ - ⟪x 5, Tv x⟫ by linarith),
      mul_pos hst (sub_pos.2 d5), h5', h4, L, hs, hst, d5]
  have hU := upNX F hCR hq hr hR h8 ht1 R (x 5 - x 2)
  have hD := dnNX F hCR hq hr hR h8 ht1 R (x 5 - x 2) h3 h5
  have t25 : ⟪x 2, Tv x⟫ = ⟪x 5, Tv x⟫ := h5'.symm
  rcases lt_or_ge ⟪x 5, R⟫ ⟪x 2, R⟫ with h | h
  · refine gen_closer F rimN (by norm_num) rimN_inj {6, 7, 8} {0, 1, 2, 3, 4, 5} rimN_cyc (Tv x) R
      (x 5 - x 2) hU hD prsTie5A ?_ prs_ok.2.2.2.2.2.2.1
    intro p hp
    simp only [prsTie5A, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ll_of_eq_lt T_z26 hDR'
    · exact ll_of_lt (show ⟪x 6, Tv x⟫ < ⟪x 4, Tv x⟫ by rw [← T_z26]; exact h4)
    · exact ll_of_lt h53
    · exact ll_of_eq_lt h5' h
  · refine gen_closer F rimN (by norm_num) rimN_inj {6, 7, 8} {0, 1, 2, 3, 4, 5} rimN_cyc (Tv x) R
      (x 5 - x 2) hU hD prsTie5B ?_ prs_ok.2.2.2.2.2.2.2.1
    intro p hp
    simp only [prsTie5B, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ll_of_eq_lt T_z26 hDR'
    · exact ll_of_lt (show ⟪x 6, Tv x⟫ < ⟪x 4, Tv x⟫ by rw [← T_z26]; exact h4)
    · exact ll_of_lt h53
    · exact ll_25 h52 t25 h

theorem tau_pos_genericX (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (h8 : 0 < ⟪F.N 8, Tv x⟫) (ht1 : t < 1)
    (hτ : 0 < tau x) (hne : ¬ (⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫ ∧ ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫)) : Gen.LexAny F := by
  have hρ : 0 < rho x := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1
  have hA := n3A_pos F
  have h5 : ⟪F.N 5, Tv x⟫ < 0 := by
    rw [n5_T F]; exact mul_neg_of_pos_of_neg hτ (F.neg 5 0 (by decide))
  obtain ⟨Rpp, a1, a2, -⟩ := A65.tilt F hρ 1 1
  obtain ⟨Rpm, b1, b2, -⟩ := A65.tilt F hρ 1 (-1)
  obtain ⟨Rmp, c1, c2, -⟩ := A65.tilt F hρ (-1) 1
  obtain ⟨Rmm, d1, d2, -⟩ := A65.tilt F hρ (-1) (-1)
  rcases lt_trichotomy ⟪x 4, Tv x⟫ ⟪x 2, Tv x⟫ with h4 | h4 | h4
  · -- `z4 < H = z6`
    exact close_low4X F hCR hq hr hR h8 ht1 Rpp (by rw [a1]; linarith) (by rw [a2]; norm_num) (Or.inl h5)
      (ll_of_lt (show ⟪x 4, Tv x⟫ < ⟪x 6, Tv x⟫ by rw [← T_z26]; exact h4))
  · rcases lt_trichotomy ⟪x 5, Tv x⟫ ⟪x 2, Tv x⟫ with h5' | h5' | h5'
    · exact close_low5X F hCR hq hr hR h8 ht1 Rpm (by rw [b1]; linarith) (by rw [b2]; norm_num) (Or.inl h5)
        (ll_of_lt h5')
    · exact absurd ⟨h4, h5'⟩ hne
    · exact close_tie4X F hCR hq hr hR h8 ht1 Rmp (by rw [c1]; linarith) (by rw [c2]; norm_num) h5 h4 h5'
  · rcases lt_trichotomy ⟪x 5, Tv x⟫ ⟪x 2, Tv x⟫ with h5' | h5' | h5'
    · exact close_low5X F hCR hq hr hR h8 ht1 Rpm (by rw [b1]; linarith) (by rw [b2]; norm_num) (Or.inl h5)
        (ll_of_lt h5')
    · exact close_tie5X F hCR hq hr hR h8 ht1 Rmm (by rw [d1]; linarith) (by rw [d2]; norm_num) h5 h5' h4
    · exact close_highX F hCR hq hr hR h8 ht1 Rmp (by rw [c1]; linarith) (by rw [c2]; norm_num) h5 h4 h5'

/-! ### (1) new lemmas -/

def rimQ4 : ZMod 4 → Fin 7 := ![3, 5, 2, 6]
private theorem rimQ4_inj : Function.Injective rimQ4 := by decide
private theorem rimQ4_cyc : S0xCycUD s0x_S24 rimQ4 {6, 7} {0, 1, 2, 3, 4, 5, 8} := by decide +kernel

private theorem prs4_ok : pairsRU 4 [(3, 2), (2, 1), (3, 0)] = true ∧ pairsRU 4 [(1, 2), (2, 3), (3, 0)] = true ∧
    pairsRU 4 [(3, 2), (2, 1), (1, 0)] = true := by decide

private theorem TW_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) :
    0 < ⟪Tv x, A65.Wv x⟫ := by
  have hρ : 0 < rho x := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1
  have hν : 0 < nu x := A46b.nu_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).2
  obtain ⟨m4, m5⟩ := MW_pos F hCR hR
  unfold Tv; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linarith only [mul_pos hν m4, mul_pos hρ m5, hν, m4, hρ, m5]

private theorem z32T (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) :
    ⟪x 2, Tv x⟫ < ⟪x 3, Tv x⟫ := by
  have hTW := TW_pos F hCR hq hr hR
  have hl : WallEdges.lam x = footLam (x 2) (x 6) (x 3) := rfl
  have hv : A65.Wv x = (1 - WallEdges.lam x) • (x 3 - x 2) + WallEdges.lam x • (x 3 - x 6) := by
    unfold A65.Wv; rw [hl]; unfold footVec; module
  have hTD : ⟪Tv x, x 2 - x 6⟫ = 0 := T_perpD
  have e : ⟪Tv x, A65.Wv x⟫ = ⟪Tv x, x 3 - x 2⟫ := by
    have h36 : x 3 - x 6 = (x 3 - x 2) + (x 2 - x 6) := by abel
    rw [hv, h36, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_add_right, hTD]
    ring
  rw [e, real_inner_comm, inner_sub_left] at hTW
  linarith

private theorem Wperp' (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) :
    ⟪x 6, A65.Wv x⟫ = ⟪x 2, A65.Wv x⟫ := by
  have h := (A65.frame_orth F hCR hq hr hR).2.2.2.1
  rw [inner_sub_left] at h; linarith

private theorem tau_n8_nonpos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (ht1 : t < 1)
    (hτ : 0 < tau x) (h8 : ⟪F.N 8, Tv x⟫ ≤ 0) : Gen.LexAny F := by
  obtain ⟨s0, s1, s2, s3, s4, s6, s7⟩ := T_signs0 F hCR hq hr hR ht1
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8⟩ := A84.W_signs F hCR hq hr hR
  have h5 : ⟪F.N 5, Tv x⟫ < 0 := by
    rw [n5_T F]; exact mul_neg_of_pos_of_neg hτ (F.neg 5 0 (by decide))
  have z32 := z32T F hCR hq hr hR
  have hx := H24.SAT.inj_of_fac F
  have h52 : x 5 ≠ x 2 := hx.ne (show (5 : Fin 7) ≠ 2 by decide)
  have uW := A95.uW_pos F hCR hR
  rw [← A84.Wv_eq, inner_sub_left] at uW
  have z62 : ⟪x 6, -A65.Wv x⟫ = ⟪x 2, -A65.Wv x⟫ := by
    rw [inner_neg_right, inner_neg_right, Wperp' F hCR hq hr hR]
  have hU : ∀ e : ℝ³, ∀ k ∈ ({6, 7} : Finset (Fin 9)), FU F (Tv x) (-A65.Wv x) e k := by
    intro e k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact lp_pos s6
    · exact lp_pos s7
  have hn3 : ⟪F.N 3, -A65.Wv x⟫ < 0 := by rw [inner_neg_right]; linarith
  have hn8 : ⟪F.N 8, -A65.Wv x⟫ < 0 := by rw [inner_neg_right]; linarith
  have hD : ∀ e : ℝ³, ∀ k ∈ ({0, 1, 2, 3, 4, 5, 8} : Finset (Fin 9)), FD F (Tv x) (-A65.Wv x) e k := by
    intro e k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lp_neg s0
    · exact lp_neg s1
    · exact lp_neg s2
    · exact lex_dn_tie s3 hn3
    · exact lp_neg s4
    · exact lp_neg h5
    · rcases h8.lt_or_eq with h | h
      · exact lp_neg h
      · exact lex_dn_tie h hn8
  have hEE : ⟪x 6, x 2 - x 6⟫ < ⟪x 2, x 2 - x 6⟫ := by
    rw [← neg_sub (x 6) (x 2), inner_neg_right, inner_neg_right]; linarith [tie_E F]
  have hW5 : ⟪x 5, -A65.Wv x⟫ < ⟪x 2, -A65.Wv x⟫ := by rw [inner_neg_right, inner_neg_right]; linarith
  have d63 : ⟪x 6, Tv x⟫ < ⟪x 3, Tv x⟫ := by rw [← T_z26]; exact z32
  rcases lt_or_ge ⟪x 2, Tv x⟫ ⟪x 5, Tv x⟫ with h | h
  · refine gen_closer F rimQ4 (by norm_num) rimQ4_inj _ _ rimQ4_cyc (Tv x) (-A65.Wv x) (x 2 - x 6) (hU _) (hD _)
      [(3, 2), (2, 1), (3, 0)] ?_ prs4_ok.1
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact A65.ll3 T_z26.symm z62 hEE
    · exact ll_of_lt h
    · exact ll_of_lt d63
  · refine gen_closer F rimQ4 (by norm_num) rimQ4_inj _ _ rimQ4_cyc (Tv x) (-A65.Wv x) (x 6 - x 2) (hU _) (hD _)
      [(1, 2), (2, 3), (3, 0)] ?_ prs4_ok.2.1
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rcases h.lt_or_eq with h' | h'
      · exact ll_of_lt (show ⟪x 5, Tv x⟫ < ⟪x 2, Tv x⟫ from h')
      · exact ll_of_eq_lt h' hW5
    · exact A65.ll3 T_z26 z62.symm (tie_E F)
    · exact ll_of_lt d63

/-! ### (2) A93 transfer `K <= 0` and the simultaneous tie -/

theorem ll_total97 (b d : ℝ³) {v w : Fin 7} (hne : x v ≠ x w) :
    LL x b d (x w - x v) v w ∨ LL x b d (x w - x v) w v := by
  have hp : 0 < ⟪x w - x v, x w - x v⟫ := real_inner_self_pos.2 (sub_ne_zero.2 hne.symm)
  have e3 : ⟪x w - x v, x w - x v⟫ = ⟪x w, x w - x v⟫ - ⟪x v, x w - x v⟫ := inner_sub_left _ _ _
  rcases lt_trichotomy ⟪x v, b⟫ ⟪x w, b⟫ with h | h | h
  · exact Or.inl (ll_of_lt h)
  · rcases lt_trichotomy ⟪x v, d⟫ ⟪x w, d⟫ with h' | h' | h'
    · exact Or.inl (ll_of_eq_lt h h')
    · exact Or.inl (A65.ll3 h h' (by linarith))
    · exact Or.inr (ll_of_eq_lt h.symm h')
  · exact Or.inr (ll_of_lt h)

private theorem n8A_pos97 (F : S0xFac 9 s0x_S24 x) (hr : Yf x 3 2 ≤ 1) (hJ : ⟪F.N 8, x 2 - x 1⟫ < 0) :
    0 < ⟪F.N 8, x 0 - x 1⟫ := by
  have Tt := Minimality.T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  have hq : 0 < oblX2 x 3 := Tt.X2_pos (v := 3) (by decide)
  have hy := TailK1aClose.yf_obl F 3
  have hr' : oblX6 x 3 ≤ 1 := by rw [← hy.2.2]; exact hr
  have d3 := dep_obl F 3 (F.N 8)
  have k3 : ⟪x 3 - x 1, F.N 8⟫ = -F.f 8 (x 1) := by
    rw [real_inner_comm, F.inner_sub, F.zero 8 3 (by decide)]; ring
  have k6 : ⟪x 6 - x 1, F.N 8⟫ = -F.f 8 (x 1) := by
    rw [real_inner_comm, F.inner_sub, F.zero 8 6 (by decide)]; ring
  have kpos : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  have a2 : ⟪x 2 - x 1, F.N 8⟫ = ⟪F.N 8, x 2 - x 1⟫ := real_inner_comm _ _
  have a0 : ⟪x 0 - x 1, F.N 8⟫ = ⟪F.N 8, x 0 - x 1⟫ := real_inner_comm _ _
  rw [k3, k6, a2, a0] at d3
  by_contra h; push Not at h
  linarith only [mul_nonneg hp.le (neg_nonneg.2 h), mul_pos hq (neg_pos.2 hJ),
    mul_nonneg kpos.le (sub_nonneg.2 hr'), d3, hp, h, hq, hJ, kpos, hr']

def rimK : ZMod 5 → Fin 7 := ![1, 2, 5, 3, 6]
private theorem rimK_inj : Function.Injective rimK := by decide
private theorem rimK_cyc : S0xCycUD s0x_S24 rimK {5, 6, 7} {0, 1, 2, 3, 4, 8} := by decide +kernel
private theorem prsK_ok :
    pairsRU 5 [(4, 0), (0, 1), (4, 3), (3, 2), (1, 2)] = true ∧
    pairsRU 5 [(4, 0), (0, 1), (4, 3), (3, 2), (2, 1)] = true ∧
    pairsRU 5 [(0, 4), (0, 1), (4, 3), (3, 2), (1, 2)] = true ∧
    pairsRU 5 [(0, 4), (0, 1), (4, 3), (3, 2), (2, 1)] = true := by decide +kernel

/-- A93 transfer (sec. 1b): `K = D5.S <= 0` where `D5 = x5 - x3`, `S = x2 - x0`, given `k >= j`. -/
theorem K_nonpos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1)
    (hA : ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫) (hJ : J8 F < 0)
    (hkj : Gm x 1 2 ≤ Gm x 0 2) : ⟪x 5 - x 3, x 2 - x 0⟫ ≤ 0 := by
  have hnl : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  by_contra hK; push Not at hK
  refine hnl ?_
  have hO : OB1 x := hCR.1
  have hx := H24.SAT.inj_of_fac F
  have n0 : ⟪F.N 0, x 2 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 0 (by decide)]; ring
  have n2 : ⟪F.N 2, x 2 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
  have n1 : ⟪F.N 1, x 2 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 0 (by decide)]; linarith [F.neg 1 2 (by decide)]
  have n3 : ⟪F.N 3, x 2 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 2 (by decide)]
  have n4 : ⟪F.N 4, x 2 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide)]; linarith [F.neg 4 2 (by decide)]
  have n5 : 0 < ⟪F.N 5, x 2 - x 0⟫ := by
    rw [F.inner_sub, F.zero 5 2 (by decide)]; linarith [F.neg 5 0 (by decide)]
  have n6 : 0 < ⟪F.N 6, x 2 - x 0⟫ := by
    rw [F.inner_sub, F.zero 6 2 (by decide)]; linarith [F.neg 6 0 (by decide)]
  have n7 : 0 < ⟪F.N 7, x 2 - x 0⟫ := by
    rw [F.inner_sub, F.zero 7 2 (by decide)]; linarith [F.neg 7 0 (by decide)]
  have hJ' := (j8_neg_iff F).1 hJ
  have n8 : ⟪F.N 8, x 2 - x 0⟫ < 0 := by
    have h8A := n8A_pos97 F hr hJ'
    have : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
    rw [this, inner_sub_right]; linarith
  have d0 : ⟪F.N 0, x 6 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 6 (by decide)]
  have d2 : ⟪F.N 2, x 6 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 6 (by decide)]
  have g01 := real_inner_comm (x 0 - x 1) (x 2 - x 1)
  have g02 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
  have g12 := real_inner_comm (x 2 - x 1) (x 6 - x 1)
  have hk : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ ⟪x 0 - x 1, x 6 - x 1⟫ := by simpa [Gm, frameGram] using hkj
  have hS : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  have z21 : ⟪x 1, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫ := by
    have hpos : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ :=
      real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
    have e : ⟪x 2 - x 1, x 2 - x 0⟫ = ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 0 - x 1⟫ := by
      rw [hS, inner_sub_right]
    rw [inner_sub_left] at e
    linarith [hO.1, g01]
  have z61 : ⟪x 6, x 2 - x 0⟫ ≤ ⟪x 1, x 2 - x 0⟫ := by
    have e : ⟪x 6 - x 1, x 2 - x 0⟫ = ⟪x 6 - x 1, x 2 - x 1⟫ - ⟪x 6 - x 1, x 0 - x 1⟫ := by
      rw [hS, inner_sub_right]
    rw [inner_sub_left] at e
    have c1 := real_inner_comm (x 2 - x 1) (x 6 - x 1)
    have c2 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
    linarith
  have zu : ⟪x 6, x 2 - x 0⟫ < ⟪x 3, x 2 - x 0⟫ := by
    have h := h02_of F hCR hq hr hA
    simp only [inner_sub_right] at h ⊢
    linarith [real_inner_comm (x 3) (x 2), real_inner_comm (x 3) (x 0),
      real_inner_comm (x 6) (x 2), real_inner_comm (x 6) (x 0)]
  have zK : ⟪x 3, x 2 - x 0⟫ < ⟪x 5, x 2 - x 0⟫ := by
    rw [inner_sub_left] at hK; linarith
  have hU : ∀ t ∈ ({5, 6, 7} : Finset (Fin 9)),
      LexPos3 ⟪F.N t, x 2 - x 0⟫ ⟪F.N t, x 6 - x 0⟫ ⟪F.N t, x 5 - x 2⟫ := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact lp_pos n5
    · exact lp_pos n6
    · exact lp_pos n7
  have hD : ∀ t ∈ ({0, 1, 2, 3, 4, 8} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, x 2 - x 0⟫) (-⟪F.N t, x 6 - x 0⟫) (-⟪F.N t, x 5 - x 2⟫) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact lex_dn_tie n0 d0
    · exact lp_neg n1
    · exact lex_dn_tie n2 d2
    · exact lp_neg n3
    · exact lp_neg n4
    · exact lp_neg n8
  have h25 := ll_total97 (x := x) (x 2 - x 0) (x 6 - x 0) (v := 2) (w := 5) (hx.ne (by decide))
  rcases hkj.lt_or_eq with hlt | heq
  · have z61' : ⟪x 6, x 2 - x 0⟫ < ⟪x 1, x 2 - x 0⟫ := by
      have : ⟪x 2 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 6 - x 1⟫ := by simpa [Gm, frameGram] using hlt
      have e : ⟪x 6 - x 1, x 2 - x 0⟫ = ⟪x 6 - x 1, x 2 - x 1⟫ - ⟪x 6 - x 1, x 0 - x 1⟫ := by
        rw [hS, inner_sub_right]
      rw [inner_sub_left] at e
      linarith [real_inner_comm (x 2 - x 1) (x 6 - x 1), real_inner_comm (x 0 - x 1) (x 6 - x 1)]
    rcases h25 with h | h
    · refine gen_closer F rimK (by norm_num) rimK_inj _ _ rimK_cyc (x 2 - x 0) (x 6 - x 0) (x 5 - x 2)
        hU hD [(4, 0), (0, 1), (4, 3), (3, 2), (1, 2)] ?_ prsK_ok.1
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact ll_of_lt z61'
      · exact ll_of_lt z21
      · exact ll_of_lt zu
      · exact ll_of_lt zK
      · exact h
    · refine gen_closer F rimK (by norm_num) rimK_inj _ _ rimK_cyc (x 2 - x 0) (x 6 - x 0) (x 5 - x 2)
        hU hD [(4, 0), (0, 1), (4, 3), (3, 2), (2, 1)] ?_ prsK_ok.2.1
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact ll_of_lt z61'
      · exact ll_of_lt z21
      · exact ll_of_lt zu
      · exact ll_of_lt zK
      · exact h
  · have z61e : ⟪x 6, x 2 - x 0⟫ = ⟪x 1, x 2 - x 0⟫ := by
      have : ⟪x 2 - x 1, x 6 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := by simpa [Gm, frameGram] using heq
      have e : ⟪x 6 - x 1, x 2 - x 0⟫ = ⟪x 6 - x 1, x 2 - x 1⟫ - ⟪x 6 - x 1, x 0 - x 1⟫ := by
        rw [hS, inner_sub_right]
      rw [inner_sub_left] at e
      linarith [real_inner_comm (x 2 - x 1) (x 6 - x 1), real_inner_comm (x 0 - x 1) (x 6 - x 1)]
    have z16 : ⟪x 1, x 6 - x 0⟫ < ⟪x 6, x 6 - x 0⟫ := by
      have hpos : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ :=
        real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
      have e : ⟪x 6 - x 1, x 6 - x 0⟫ = ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 6 - x 1, x 0 - x 1⟫ := by
        rw [show x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) by abel, inner_sub_right]
      rw [inner_sub_left] at e
      linarith [hO.2.1, real_inner_comm (x 0 - x 1) (x 6 - x 1)]
    rcases h25 with h | h
    · refine gen_closer F rimK (by norm_num) rimK_inj _ _ rimK_cyc (x 2 - x 0) (x 6 - x 0) (x 5 - x 2)
        hU hD [(0, 4), (0, 1), (4, 3), (3, 2), (1, 2)] ?_ prsK_ok.2.2.1
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact ll_of_eq_lt z61e.symm z16
      · exact ll_of_lt z21
      · exact ll_of_lt zu
      · exact ll_of_lt zK
      · exact h
    · refine gen_closer F rimK (by norm_num) rimK_inj _ _ rimK_cyc (x 2 - x 0) (x 6 - x 0) (x 5 - x 2)
        hU hD [(0, 4), (0, 1), (4, 3), (3, 2), (2, 1)] ?_ prsK_ok.2.2.2
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact ll_of_eq_lt z61e.symm z16
      · exact ll_of_lt z21
      · exact ll_of_lt zu
      · exact ll_of_lt zK
      · exact h

/-- `E . L > 0` (`E = x6 - x2`, `L = x3 - x0`), from `L . u <= 0` (not Guard). -/
theorem LE_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hG : ¬ Guard x) :
    0 < ⟪x 6 - x 2, x 3 - x 0⟫ := by
  have hu : ⟪x 3 - x 0, x 3 - x 6⟫ ≤ 0 := by
    by_contra h; push Not at h; exact hG ((A88.guard_iff F hCR hq hr).2 h)
  obtain ⟨m4, m5⟩ := MW_pos F hCR hR
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  have hLW : 0 < ⟪x 3 - x 0, A65.Wv x⟫ := by
    rw [hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linarith only [mul_pos hs m4, mul_pos ht m5, hs, m4, ht, m5]
  obtain ⟨-, -, hl0, hl1⟩ := A84.lam_range F hCR hq hr
  have hv : A65.Wv x = (1 - WallEdges.lam x) • (x 3 - x 2) + WallEdges.lam x • (x 3 - x 6) := by
    have hl : WallEdges.lam x = footLam (x 2) (x 6) (x 3) := rfl
    unfold A65.Wv; rw [hl]; unfold footVec; module
  have hW : A65.Wv x = (x 3 - x 6) + (1 - WallEdges.lam x) • (x 6 - x 2) := by rw [hv]; module
  rw [hW, inner_add_right, real_inner_smul_right] at hLW
  have hc := real_inner_comm (x 3 - x 0) (x 6 - x 2)
  by_contra hn; push Not at hn
  nlinarith only [mul_nonneg (sub_pos.2 hl1).le (neg_nonneg.2 hn), hu, hc, hl1, hn, hLW, hl0]

private theorem low5L (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (h8 : 0 < ⟪F.N 8, Tv x⟫)
    (ht1 : t < 1) (hτ : 0 < tau x) (hLE : 0 < ⟪x 6 - x 2, x 3 - x 0⟫)
    (hRn : ⟪x 5 - x 2, x 3 - x 0⟫ < 0) (h5 : ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫) : Gen.LexAny F := by
  obtain ⟨s0, s1, s2, s3, s4, s6, s7, s8⟩ := T_signsX F hCR hq hr hR h8 ht1
  obtain ⟨d4, d5⟩ := depth_45X F hCR hq hr hR h8 ht1
  have hn5 : ⟪F.N 5, Tv x⟫ < 0 := by
    rw [n5_T F]; exact mul_neg_of_pos_of_neg hτ (F.neg 5 0 (by decide))
  obtain ⟨-, -, -, w3, -, -, -, -, -⟩ := A84.W_signs F hCR hq hr hR
  have n3L : ⟪F.N 3, x 3 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 3 (by decide), F.zero 3 0 (by decide)]; ring
  have hU : ∀ t ∈ ({3, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 ⟪F.N t, Tv x⟫ ⟪F.N t, x 3 - x 0⟫ ⟪F.N t, A65.Wv x⟫ := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact lp_tie2 s3 n3L w3
    · exact Or.inl s6
    · exact Or.inl s7
    · exact Or.inl s8
  have hD : ∀ t ∈ ({0, 1, 2, 4, 5} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, Tv x⟫) (-⟪F.N t, x 3 - x 0⟫) (-⟪F.N t, A65.Wv x⟫) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact lp_neg s0
    · exact lp_neg s1
    · exact lp_neg s2
    · exact lp_neg s4
    · exact lp_neg hn5
  have a52 : ⟪x 5, x 3 - x 0⟫ < ⟪x 2, x 3 - x 0⟫ := by rw [inner_sub_left] at hRn; linarith
  have a26 : ⟪x 2, x 3 - x 0⟫ < ⟪x 6, x 3 - x 0⟫ := by rw [inner_sub_left] at hLE; linarith
  refine gen_closer F rimP (by norm_num) rimP_inj {3, 6, 7, 8} {0, 1, 2, 4, 5} rimP_cyc (Tv x)
    (x 3 - x 0) (A65.Wv x) hU hD prsLow5 ?_ prs_ok.2.1
  intro p hp
  simp only [prsLow5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ll_of_lt d5
  · exact ll_of_eq_lt h5 a52
  · exact ll_of_eq_lt T_z26 a26
  · exact ll_of_lt d4

/-- In `R^3`: two vectors orthogonal to the same independent pair, both pairing positively with `W`,
are positively proportional. -/
theorem par_pos (N F' T L W : ℝ³) (hNT : ⟪N, T⟫ = 0) (hNL : ⟪N, L⟫ = 0) (hFT : ⟪F', T⟫ = 0)
    (hFL : ⟪F', L⟫ = 0) (hG : 0 < ⟪T, T⟫ * ⟪L, L⟫ - ⟪T, L⟫ * ⟪T, L⟫)
    (hNW : 0 < ⟪N, W⟫) (hFW : 0 < ⟪F', W⟫) : ∃ μ : ℝ, 0 < μ ∧ F' = μ • N := by
  have dN : ∀ E : ℝ³, det3 N T L * det3 E T L = ⟪N, E⟫ * (⟪T, T⟫ * ⟪L, L⟫ - ⟪T, L⟫ * ⟪T, L⟫) :=
    fun E => Minimality.A50.det_row E T L N hNT hNL
  have dF : ∀ E : ℝ³, det3 F' T L * det3 E T L = ⟪F', E⟫ * (⟪T, T⟫ * ⟪L, L⟫ - ⟪T, L⟫ * ⟪T, L⟫) :=
    fun E => Minimality.A50.det_row E T L F' hFT hFL
  have h1 := dN W
  have h2 := dF W
  have p1 : 0 < det3 N T L * det3 W T L := by rw [h1]; exact mul_pos hNW hG
  have p2 : 0 < det3 F' T L * det3 W T L := by rw [h2]; exact mul_pos hFW hG
  have hdN : det3 N T L ≠ 0 := fun h => by rw [h, zero_mul] at p1; exact lt_irrefl _ p1
  have hdW : det3 W T L ≠ 0 := fun h => by rw [h, mul_zero] at p1; exact lt_irrefl _ p1
  refine ⟨det3 F' T L / det3 N T L, ?_, ?_⟩
  · have : det3 F' T L / det3 N T L = (det3 F' T L * det3 W T L) / (det3 N T L * det3 W T L) := by
      field_simp
    rw [this]; exact div_pos p2 p1
  · refine ext_inner_right ℝ fun E => ?_
    rw [real_inner_smul_left]
    apply mul_right_cancel₀ hG.ne'
    calc ⟪F', E⟫ * (⟪T, T⟫ * ⟪L, L⟫ - ⟪T, L⟫ * ⟪T, L⟫) = det3 F' T L * det3 E T L := (dF E).symm
      _ = (det3 F' T L / det3 N T L) * (det3 N T L * det3 E T L) := by field_simp
      _ = _ := by rw [dN E]; ring

/-- `0 < tau`, all coordinates of `T`: `n3 . T = 0` forces `n3(B) < 0` when `n3(C) >= 0`. -/
private theorem n3B_neg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hτ : 0 < tau x)
    (hC : 0 ≤ ⟪F.N 3, x 6 - x 1⟫) : ⟪F.N 3, x 2 - x 1⟫ < 0 := by
  have hρ : 0 < rho x := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1
  have hν : 0 < nu x := A46b.nu_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).2
  have Tt := Minimality.T24.M4.type24OfFac F
  have b4 : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
  have b5 : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
  have c4 : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  have c5 : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hA := n3A_pos F
  have e4 := dep_obl F 4 (F.N 3)
  have e5 := dep_obl F 5 (F.N 3)
  have z4 : ⟪x 4 - x 1, F.N 3⟫ = ⟪x 0 - x 1, F.N 3⟫ := by
    rw [real_inner_comm (F.N 3) (x 4 - x 1), real_inner_comm (F.N 3) (x 0 - x 1), F.inner_sub,
      F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]
  have z5 : ⟪x 5 - x 1, F.N 3⟫ = ⟪x 0 - x 1, F.N 3⟫ := by
    rw [real_inner_comm (F.N 3) (x 5 - x 1), real_inner_comm (F.N 3) (x 0 - x 1), F.inner_sub,
      F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]
  have cA : ⟪x 0 - x 1, F.N 3⟫ = ⟪F.N 3, x 0 - x 1⟫ := real_inner_comm _ _
  have cB : ⟪x 2 - x 1, F.N 3⟫ = ⟪F.N 3, x 2 - x 1⟫ := real_inner_comm _ _
  have cC : ⟪x 6 - x 1, F.N 3⟫ = ⟪F.N 3, x 6 - x 1⟫ := real_inner_comm _ _
  rw [z4, cA, cB, cC] at e4
  rw [z5, cA, cB, cC] at e5
  have key : tau x * ⟪F.N 3, x 0 - x 1⟫ + (nu x * oblX2 x 4 + rho x * oblX2 x 5) * ⟪F.N 3, x 2 - x 1⟫ +
      (nu x * oblX6 x 4 + rho x * oblX6 x 5) * ⟪F.N 3, x 6 - x 1⟫ = 0 := by
    unfold tau
    linear_combination (-(nu x)) * e4 - rho x * e5
  by_contra h; push Not at h
  have hβ : 0 < nu x * oblX2 x 4 + rho x * oblX2 x 5 := by linarith only [mul_pos hν b4, mul_pos hρ b5, hν, b4, hρ, b5]
  have hγ : 0 < nu x * oblX6 x 4 + rho x * oblX6 x 5 := by linarith only [mul_pos hν c4, mul_pos hρ c5, hν, c4, hρ, c5]
  linarith only [mul_pos hτ hA, mul_nonneg hβ.le h, mul_nonneg hγ.le hC, key, hτ, hA, hβ, h, hγ,
    hC]

/-- facet-3 sign `U < V` in the `R = 0` case (A95 sec. 1b (4)). -/
private theorem UV_R0 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (ht1 : t < 1)
    (hτ : 0 < tau x) (h5 : ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫) (hLE : 0 < ⟪x 6 - x 2, x 3 - x 0⟫)
    (hJ6 : 0 ≤ ⟪F.N 6, x 6 - x 1⟫) (hkj : Gm x 1 2 ≤ Gm x 0 2) (hP5z : P5 x = 0)
    (hR0 : ⟪x 5 - x 2, x 3 - x 0⟫ = 0) :
    ⟪F.N 3, x 2 - x 1⟫ < ⟪F.N 3, x 6 - x 1⟫ := by
  have hx := H24.SAT.inj_of_fac F
  have hTn := z32T F hCR hq hr hR
  have hT0 : Tv x ≠ 0 := fun h => by rw [h] at hTn; simp at hTn
  have hTE : ⟪x 6 - x 2, Tv x⟫ = 0 := by
    have := T_perpD (x := x)
    rw [← neg_sub (x 6) (x 2), inner_neg_right] at this
    rw [real_inner_comm]; linarith
  have hG1 : 0 < ⟪Tv x, Tv x⟫ * ⟪x 3 - x 0, x 3 - x 0⟫ - ⟪Tv x, x 3 - x 0⟫ * ⟪Tv x, x 3 - x 0⟫ := by
    have := Minimality.A50.gamma_pos (x 3 - x 0) (Tv x) (x 6 - x 2) hTE hLE.ne'
      (real_inner_self_pos.2 hT0)
    rw [← real_inner_comm (x 3 - x 0) (Tv x)] at this
    linarith only [this]
  obtain ⟨-, -, -, w3, -, -, -, -, -⟩ := A84.W_signs F hCR hq hr hR
  have uW' : 0 < ⟪x 5 - x 2, A65.Wv x⟫ := by
    have := A95.uW_pos F hCR hR; rwa [← A84.Wv_eq] at this
  obtain ⟨-, -, -, s3, -, -, -⟩ := T_signs0 F hCR hq hr hR ht1
  have n3L : ⟪F.N 3, x 3 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 3 (by decide), F.zero 3 0 (by decide)]; ring
  have h5T : ⟪x 5 - x 2, Tv x⟫ = 0 := by rw [inner_sub_left]; linarith
  obtain ⟨μ, hμ, hFμ⟩ := par_pos (F.N 3) (x 5 - x 2) (Tv x) (x 3 - x 0) (A65.Wv x) s3 n3L h5T hR0 hG1
    w3 uW'
  have n3N : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  have hNF : ⟪x 5 - x 0, x 5 - x 2⟫ = 0 := by
    rw [hFμ, real_inner_smul_right, real_inner_comm (F.N 3) (x 5 - x 0), n3N]; ring
  have hNv : ⟪x 5 - x 0, x 3 - x 2⟫ = 0 := hP5z
  have n6F : ⟪F.N 6, x 5 - x 2⟫ = 0 := by
    rw [F.inner_sub, F.zero 6 5 (by decide), F.zero 6 2 (by decide)]; ring
  have n6v : ⟪F.N 6, x 3 - x 2⟫ = 0 := by
    rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 2 (by decide)]; ring
  have h6N : 0 < ⟪F.N 6, x 5 - x 0⟫ := by
    rw [F.inner_sub, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)]
  have hv0 : ⟪Tv x, x 3 - x 2⟫ ≠ 0 := by
    have c := real_inner_comm (Tv x) (x 3 - x 2)
    rw [inner_sub_left] at c
    intro h; linarith
  have hF0 : 0 < ⟪x 5 - x 2, x 5 - x 2⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hG2 : 0 < ⟪x 5 - x 2, x 5 - x 2⟫ * ⟪x 3 - x 2, x 3 - x 2⟫ -
      ⟪x 5 - x 2, x 3 - x 2⟫ * ⟪x 5 - x 2, x 3 - x 2⟫ := by
    have := Minimality.A50.gamma_pos (x 3 - x 2) (x 5 - x 2) (Tv x)
      (by rw [real_inner_comm]; exact h5T) hv0 hF0
    rw [real_inner_comm (x 3 - x 2) (x 5 - x 2)]
    linarith only [this]
  obtain ⟨μ', hμ', hNμ⟩ := par_pos (F.N 6) (x 5 - x 0) (x 5 - x 2) (x 3 - x 2) (x 5 - x 0) n6F n6v hNF
    hNv hG2 h6N (real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide))))
  have hNC : 0 ≤ ⟪x 5 - x 0, x 6 - x 1⟫ := by
    rw [hNμ, real_inner_smul_left]; exact mul_nonneg hμ'.le hJ6
  have hSC : ⟪x 2 - x 0, x 6 - x 1⟫ ≤ 0 := by
    have hk : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ ⟪x 0 - x 1, x 6 - x 1⟫ := by simpa [Gm, frameGram] using hkj
    have : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
    rw [this, inner_sub_left]; linarith
  have hFC : 0 ≤ ⟪x 5 - x 2, x 6 - x 1⟫ := by
    have : x 5 - x 2 = (x 5 - x 0) - (x 2 - x 0) := by abel
    rw [this, inner_sub_left]; linarith
  have hC : 0 ≤ ⟪F.N 3, x 6 - x 1⟫ := by
    rw [hFμ, real_inner_smul_left] at hFC
    exact nonneg_of_mul_nonneg_right hFC hμ
  have := n3B_neg F hCR hq hr hR hτ hC
  linarith

theorem split_gen (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F)
    (hUV : ⟪F.N 3, x 2 - x 1⟫ < ⟪F.N 3, x 6 - x 1⟫) (R e : ℝ³)
    (hR3 : 0 < ⟪F.N 3, R⟫ ∨ (⟪F.N 3, R⟫ = 0 ∧ 0 < ⟪F.N 3, e⟫))
    (hU : ∀ t ∈ ({3, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 ⟪F.N t, Tv x⟫ ⟪F.N t, R⟫ ⟪F.N t, e⟫)
    (hD : ∀ t ∈ ({0, 1, 2, 4, 5} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, Tv x⟫) (-⟪F.N t, R⟫) (-⟪F.N t, e⟫))
    (dep5 : LexPos3 (1 * ⟪x 5 - x 2, Tv x⟫) (1 * ⟪x 5 - x 2, R⟫) (1 * ⟪x 5 - x 2, e⟫))
    (dep6 : LexPos3 (-1 * ⟪x 6 - x 2, Tv x⟫) (-1 * ⟪x 6 - x 2, R⟫) (-1 * ⟪x 6 - x 2, e⟫))
    (dep4 : LexPos3 (-1 * ⟪x 4 - x 2, Tv x⟫) (-1 * ⟪x 4 - x 2, R⟫) (-1 * ⟪x 4 - x 2, e⟫))
    (dep0 : LexPos3 (-1 * ⟪x 0 - x 2, Tv x⟫) (-1 * ⟪x 0 - x 2, R⟫) (-1 * ⟪x 0 - x 2, e⟫)) :
    Gen.SplitAny F := by
  have hν : 0 < nu x := A46b.nu_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).2
  have nf2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have nf6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have hUV' : F.f 3 (x 2) < F.f 3 (x 6) := by
    rw [F.inner_sub, F.inner_sub] at hUV; linarith
  have nE1 : ⟪F.N 3, x 2 - x 5⟫ = F.f 3 (x 2) := by
    rw [F.inner_sub, F.zero 3 5 (by decide)]; ring
  have nE2 : ⟪F.N 3, x 6 - x 2⟫ = F.f 3 (x 6) - F.f 3 (x 2) := by rw [F.inner_sub]
  have nE3 : ⟪F.N 3, x 4 - x 6⟫ = -F.f 3 (x 6) := by
    rw [F.inner_sub, F.zero 3 4 (by decide)]; ring
  have hN3N : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  have hN3M : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have hN2N : ⟪F.N 2, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring
  have hN2M : ⟪F.N 2, x 4 - x 0⟫ ≠ 0 := by
    rw [F.inner_sub, F.zero 2 0 (by decide)]
    have := F.neg 2 4 (by decide); linarith
  have hb0 : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 ((H24.SAT.inj_of_fac F).ne (by decide)))
  have hG0 := Minimality.A50.gamma_pos (x 4 - x 0) (x 5 - x 0) (F.N 2) hN2N hN2M hb0
  have hGp : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ * ⟪x 4 - x 0, x 4 - x 0⟫ -
      ⟪x 5 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 4 - x 0⟫ := by
    have := real_inner_comm (x 5 - x 0) (x 4 - x 0)
    rw [this] at hG0; linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = -det3 (F.N 3) (x 5 - x 0) (x 4 - x 0) := ⟨_, rfl⟩
  have rowdet : ∀ (E : ℝ³) (s0 : ℝ), 0 < s0 * (-⟪F.N 3, E⟫) →
      0 < σ * s0 * det3 E (x 5 - x 0) (x 4 - x 0) := by
    intro E s0 hs
    rw [hσ]
    exact Minimality.A50.det_pos _ _ _ _ s0 hGp
      (Minimality.A50.det_row E (x 5 - x 0) (x 4 - x 0) (F.N 3) hN3N hN3M) hs
  have hdetT : ∀ (E : ℝ³) (s0 : ℝ), 0 < s0 * (-⟪F.N 3, E⟫) →
      0 < σ * s0 * det3 E (x 5 - x 0) (Tv x) := by
    intro E s0 hs
    rw [det3_T_N]
    have : σ * s0 * (nu x * det3 E (x 5 - x 0) (x 4 - x 0)) =
        nu x * (σ * s0 * det3 E (x 5 - x 0) (x 4 - x 0)) := by ring
    rw [this]; exact mul_pos hν (rowdet E s0 hs)
  have hfac : ∀ t : Fin 9, LexPos3 (if patP t then ⟪F.N t, Tv x⟫ else -⟪F.N t, Tv x⟫)
      (if patP t then ⟪F.N t, R⟫ else -⟪F.N t, R⟫)
      (if patP t then ⟪F.N t, e⟫ else -⟪F.N t, e⟫) := by
    intro t
    fin_cases t
    · simpa [patP] using hD 0 (by decide)
    · simpa [patP] using hD 1 (by decide)
    · simpa [patP] using hD 2 (by decide)
    · simpa [patP] using hU 3 (by decide)
    · simpa [patP] using hD 4 (by decide)
    · simpa [patP] using hD 5 (by decide)
    · simpa [patP] using hU 6 (by decide)
    · simpa [patP] using hU 7 (by decide)
    · simpa [patP] using hU 8 (by decide)
  have det1 := hdetT (x 2 - x 5) 1 (by rw [nE1]; linarith)
  have det2 := hdetT (x 6 - x 2) (-1) (by rw [nE2]; linarith)
  have det3' := hdetT (x 4 - x 6) (-1) (by rw [nE3]; linarith)
  obtain ⟨eR, eM⟩ := det3_E4 (x := x) R
  obtain ⟨eR', -⟩ := det3_E4 (x := x) e
  have hn : F.N 3 ≠ 0 := fun h0 => by
    have := n3A_pos F; rw [h0, inner_zero_left] at this; exact lt_irrefl _ this
  have det4a : LexPos3 (σ * -1 * det3 (x 0 - x 4) (x 5 - x 0) (Tv x))
      (σ * -1 * det3 (x 0 - x 4) (x 5 - x 0) R) (σ * -1 * det3 (x 0 - x 4) (x 5 - x 0) e) := by
    rcases hR3 with h3 | ⟨h3, he⟩
    · exact Or.inr ⟨by rw [det3_T_N, eM]; ring, Or.inl (by rw [eR]; exact rowdet R (-1) (by linarith))⟩
    · have hd0 : det3 (F.N 3) (x 5 - x 0) (x 4 - x 0) ≠ 0 := by
        intro h
        have := Minimality.A50.det_row (F.N 3) (x 5 - x 0) (x 4 - x 0) (F.N 3) hN3N hN3M
        rw [h, zero_mul] at this
        have := mul_pos (real_inner_self_pos.2 hn) hGp
        linarith
      have hz : det3 R (x 5 - x 0) (x 4 - x 0) = 0 := by
        have := Minimality.A50.det_row R (x 5 - x 0) (x 4 - x 0) (F.N 3) hN3N hN3M
        rw [h3, zero_mul] at this
        exact (mul_eq_zero.1 this).resolve_left hd0
      exact Or.inr ⟨by rw [det3_T_N, eM]; ring,
        Or.inr ⟨by rw [eR, hz]; ring, by rw [eR']; exact rowdet e (-1) (by linarith)⟩⟩
  refine Gen.splitAny_of_lex3 F (by norm_num) rimP rimP_inj patP patP_cyc (Tv x) R e hfac
    0 2 (by decide) (by decide) σ ?_
  intro i hi j hj hjc
  rcases rowsP i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact Minimality.A50.row_mk3 _ _ _ _ σ 1 dep5 (Or.inl det1)
  · exact Minimality.A50.row_mk3 _ _ _ _ σ (-1) dep6 (Or.inl det2)
  · exact Minimality.A50.row_mk3 _ _ _ _ σ (-1) dep6 (Or.inl det3')
  · exact Minimality.A50.row_mk3 _ _ _ _ σ (-1) dep4 (Or.inl det3')
  · exact Minimality.A50.row_mk3 _ _ _ _ σ (-1) dep4 det4a
  · exact Minimality.A50.row_mk3 _ _ _ _ σ (-1) dep0 det4a

private theorem dep4_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (h8 : 0 < ⟪F.N 8, Tv x⟫)
    (ht1 : t < 1) (h4 : ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫) (h5 : ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫)
    (hLE : 0 < ⟪x 6 - x 2, x 3 - x 0⟫) (hR0 : ⟪x 5 - x 2, x 3 - x 0⟫ = 0) :
    0 < ⟪x 4 - x 2, x 3 - x 0⟫ := by
  obtain ⟨d4, d5⟩ := depth_45X F hCR hq hr hR h8 ht1
  have hh : ⟪x 0 - x 1, Tv x⟫ < ⟪x 2 - x 1, Tv x⟫ := by
    rw [inner_sub_left, inner_sub_left]; linarith
  have hρ : 0 < rho x := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1
  have hν : 0 < nu x := A46b.nu_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).2
  have hH : 0 < ⟪x 2 - x 1, Tv x⟫ := by
    obtain ⟨m4, m5⟩ := MW_pos F hCR hR
    have hTW : 0 < ⟪Tv x, A65.Wv x⟫ := by
      unfold Tv; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      exact add_pos (mul_pos hν m4) (mul_pos hρ m5)
    have hTD := T_perpD (x := x)
    have eW : ⟪Tv x, A65.Wv x⟫ = ⟪x 3 - x 2, Tv x⟫ := by
      have : A65.Wv x = (x 3 - x 2) + Kenobi.footLam (x 2) (x 6) (x 3) • (x 2 - x 6) := by
        unfold A65.Wv; rw [Kenobi.footVec_eq]; module
      rw [this, inner_add_right, real_inner_smul_right, hTD, real_inner_comm]; ring
    have e32 : ⟪x 3 - x 2, Tv x⟫ = ⟪x 3 - x 1, Tv x⟫ - ⟪x 2 - x 1, Tv x⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    have d3 := dep_obl F 3 (Tv x)
    have z26 := T_z26 (x := x)
    have z6H : ⟪x 6 - x 1, Tv x⟫ = ⟪x 2 - x 1, Tv x⟫ := by
      rw [inner_sub_left, inner_sub_left, z26]
    have hp : 0 < oblX0 x 3 := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
    have ho := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
    have hqr : 0 < oblX2 x 3 + oblX6 x 3 - 1 := by
      unfold omega3 at ho; exact (div_pos_iff_of_pos_right hp).1 ho
    rw [eW, e32, d3, z6H] at hTW
    by_contra h; push Not at h
    linarith only [hTW, mul_pos hp (sub_pos.2 hh),
      mul_nonneg (show 0 ≤ oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1 by linarith) (neg_nonneg.2 h)]
  have Tt := Minimality.T24.M4.type24OfFac F
  have hd : 0 < oblX0 x 5 := Tt.X0_pos (v := 5) (by decide)
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  obtain ⟨e4h, e5h⟩ := simTie_e45 F h4 h5
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = ⟪x 0 - x 1, Tv x⟫ / ⟪x 2 - x 1, Tv x⟫ := ⟨_, rfl⟩
  have hA : ⟪x 0 - x 1, Tv x⟫ = h * ⟪x 2 - x 1, Tv x⟫ := by rw [hhdef]; field_simp
  have h1 : h < 1 := by rw [hhdef]; exact (div_lt_one hH).2 hh
  have e4 : oblX0 x 4 * h + oblX2 x 4 + oblX6 x 4 = 1 := by
    rw [hA] at e4h
    have : (oblX0 x 4 * h + oblX2 x 4 + oblX6 x 4 - 1) * ⟪x 2 - x 1, Tv x⟫ = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_right hH.ne'
    linarith
  have e5 : oblX0 x 5 * h + oblX2 x 5 + oblX6 x 5 = 1 := by
    rw [hA] at e5h
    have : (oblX0 x 5 * h + oblX2 x 5 + oblX6 x 5 - 1) * ⟪x 2 - x 1, Tv x⟫ = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_right hH.ne'
    linarith
  have hP1 := P1_025 F hf
  have hcd : oblX6 x 5 * oblX0 x 4 < oblX6 x 4 * oblX0 x 5 := by
    have key : (1 - h) * (oblX6 x 4 * oblX0 x 5 - oblX6 x 5 * oblX0 x 4) =
        oblX6 x 5 * (1 - oblX0 x 4 - oblX2 x 4) + oblX6 x 4 * (oblX0 x 5 + oblX2 x 5 - 1) := by
      linear_combination (oblX6 x 5) * e4 - (oblX6 x 4) * e5
    rw [← key] at hP1
    have := (mul_pos_iff_of_pos_left (sub_pos.2 h1)).1 hP1
    linarith
  have hI : oblX0 x 5 * (oblX2 x 4 + oblX6 x 4 - 1) = oblX0 x 4 * (oblX2 x 5 + oblX6 x 5 - 1) := by
    linear_combination (oblX0 x 5) * e4 - (oblX0 x 4) * e5
  have dl4 := dep_obl F 4 (x 3 - x 0)
  have dl5 := dep_obl F 5 (x 3 - x 0)
  have s5 : ⟪x 5 - x 2, x 3 - x 0⟫ = ⟪x 5 - x 1, x 3 - x 0⟫ - ⟪x 2 - x 1, x 3 - x 0⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have s4 : ⟪x 4 - x 2, x 3 - x 0⟫ = ⟪x 4 - x 1, x 3 - x 0⟫ - ⟪x 2 - x 1, x 3 - x 0⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have s6 : ⟪x 6 - x 2, x 3 - x 0⟫ = ⟪x 6 - x 1, x 3 - x 0⟫ - ⟪x 2 - x 1, x 3 - x 0⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  rw [s5, dl5] at hR0
  rw [s6] at hLE
  rw [s4, dl4]
  by_contra hn; push Not at hn
  have key : oblX0 x 5 * (oblX0 x 4 * ⟪x 0 - x 1, x 3 - x 0⟫ + oblX2 x 4 * ⟪x 2 - x 1, x 3 - x 0⟫ +
      oblX6 x 4 * ⟪x 6 - x 1, x 3 - x 0⟫ - ⟪x 2 - x 1, x 3 - x 0⟫) =
      (oblX6 x 4 * oblX0 x 5 - oblX6 x 5 * oblX0 x 4) *
        (⟪x 6 - x 1, x 3 - x 0⟫ - ⟪x 2 - x 1, x 3 - x 0⟫) := by
    linear_combination (oblX0 x 4) * hR0 + ⟪x 2 - x 1, x 3 - x 0⟫ * hI
  linarith only [key, mul_nonneg hd.le (neg_nonneg.2 hn), mul_pos (sub_pos.2 hcd) hLE]

private theorem tie_R0 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (ht1 : t < 1)
    (h8 : 0 < ⟪F.N 8, Tv x⟫) (hτ : 0 < tau x)
    (h4 : ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫) (h5 : ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫)
    (hLE : 0 < ⟪x 6 - x 2, x 3 - x 0⟫) (hJ6 : 0 ≤ ⟪F.N 6, x 6 - x 1⟫)
    (hkj : Gm x 1 2 ≤ Gm x 0 2) (hP5z : P5 x = 0) (hR0 : ⟪x 5 - x 2, x 3 - x 0⟫ = 0) :
    Gen.SplitAny F := by
  have hUV := UV_R0 F hCR hq hr hR ht1 hτ h5 hLE hJ6 hkj hP5z hR0
  obtain ⟨s0, s1, s2, s3, s4, s6, s7, s8⟩ := T_signsX F hCR hq hr hR h8 ht1
  obtain ⟨d4, d5⟩ := depth_45X F hCR hq hr hR h8 ht1
  have hn5 : ⟪F.N 5, Tv x⟫ < 0 := by
    rw [n5_T F]; exact mul_neg_of_pos_of_neg hτ (F.neg 5 0 (by decide))
  obtain ⟨-, -, -, w3, -, -, -, -, -⟩ := A84.W_signs F hCR hq hr hR
  have uW' : 0 < ⟪x 5 - x 2, A65.Wv x⟫ := by
    have := A95.uW_pos F hCR hR; rwa [← A84.Wv_eq] at this
  have dL := dep4_pos F hCR hq hr hR h8 ht1 h4 h5 hLE hR0
  have n3L : ⟪F.N 3, -(x 3 - x 0)⟫ = 0 := by
    rw [inner_neg_right, F.inner_sub, F.zero 3 3 (by decide), F.zero 3 0 (by decide)]; ring
  have z26 := T_z26 (x := x)
  refine split_gen F hCR hq hr hR hUV (-(x 3 - x 0)) (A65.Wv x) (Or.inr ⟨n3L, w3⟩) ?_ ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact lp_tie2 s3 n3L w3
    · exact Or.inl s6
    · exact Or.inl s7
    · exact Or.inl s8
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact lp_neg s0
    · exact lp_neg s1
    · exact lp_neg s2
    · exact lp_neg s4
    · exact lp_neg hn5
  · exact lp_tie2 (by rw [inner_sub_left]; linarith only [h5, uW']) (by rw [inner_neg_right, hR0]; ring) (by linarith only [h5, uW'])
  · exact Or.inr ⟨by rw [inner_sub_left]; linarith only [z26, hLE], Or.inl (by rw [inner_neg_right]; linarith only [z26, hLE])⟩
  · exact Or.inr ⟨by rw [inner_sub_left]; linarith only [h4, dL], Or.inl (by rw [inner_neg_right]; linarith only [h4, dL])⟩
  · exact Or.inl (by rw [inner_sub_left]; linarith)

theorem tau_tie_closed (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (ht1 : t < 1)
    (hA : ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫) (hJ : J8 F < 0)
    (hJ' : 0 ≤ J8 (Sym.sym24 F)) (hG : ¬ Guard x)
    (hP5 : P5 x ≤ 0) (hkj : Gm x 1 2 ≤ Gm x 0 2)
    (hτ : 0 < tau x) (h8 : 0 < ⟪F.N 8, Tv x⟫)
    (h4 : ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫) (h5 : ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫) :
    Gen.SplitAny F ∨ Gen.LexAny F := by
  have hK := K_nonpos F hCR hq hr hA hJ hkj
  have hLE := LE_pos F hCR hq hr hR hG
  have hid : ⟪x 5 - x 2, x 3 - x 0⟫ = P5 x + ⟪x 5 - x 3, x 2 - x 0⟫ := by
    unfold P5
    simp only [inner_sub_left, inner_sub_right]
    linarith only [real_inner_comm (x 5) (x 3), real_inner_comm (x 5) (x 0),
      real_inner_comm (x 5) (x 2), real_inner_comm (x 2) (x 3), real_inner_comm (x 2) (x 0),
      real_inner_comm (x 3) (x 0)]
  have hRle : ⟪x 5 - x 2, x 3 - x 0⟫ ≤ 0 := by rw [hid]; linarith
  rcases hRle.lt_or_eq with hlt | heq
  · exact Or.inr (low5L F hCR hq hr hR h8 ht1 hτ hLE hlt h5)
  · refine Or.inl (tie_R0 F hCR hq hr hR ht1 h8 hτ h4 h5 hLE (j6_of_j8mirror F hJ') hkj ?_ heq)
    linarith

theorem tau_pos_closed (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (ht1 : t < 1)
    (hA : ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫) (hJ : J8 F < 0)
    (hJ' : 0 ≤ J8 (Sym.sym24 F)) (hG : ¬ Guard x)
    (hP5 : P5 x ≤ 0) (hkj : Gm x 1 2 ≤ Gm x 0 2) (hτ : 0 < tau x) : False := by
  have hnl : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have hns : ¬ Gen.SplitAny F := A48b.noSplit_of_dom F hCR
  by_cases h8 : 0 < ⟪F.N 8, Tv x⟫
  · by_cases hne : ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫ ∧ ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫
    · rcases tau_tie_closed F hCR hq hr hR ht1 hA hJ hJ' hG hP5 hkj hτ h8 hne.1 hne.2 with h | h
      · exact hns h
      · exact hnl h
    · exact hnl (tau_pos_genericX F hCR hq hr hR h8 ht1 hτ hne)
  · exact hnl (tau_n8_nonpos F hCR hq hr hR ht1 hτ (not_lt.1 h8))


theorem b5_n3neg_n8neg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F)
    (hB5 : 0 < B5x x) (hJ6 : 0 ≤ ⟪F.N 6, x 6 - x 1⟫)
    (hn3 : ⟪F.N 3, w0 x⟫ < 0) (hn8 : ⟪F.N 8, w0 x⟫ < 0) : Gen.LexAny F := by
  have hd := hd5 F
  obtain ⟨y0, κ, hy0, hyp, hκ, hw⟩ := w0_pencil F hCR hq hr hR hB5
  obtain ⟨p0, p1, p2, p4, p5, p6, p7⟩ := pencil_signs F hCR hq hr hR hJ6 hy0 hyp
  have key : ∀ k : Fin 9, ⟪F.N k, w0 x⟫ = κ * ⟪F.N k, WallEdges.Wv x - y0 • Jv x⟫ := by
    intro k; rw [hw, real_inner_smul_right]
  have n0 : ⟪F.N 0, w0 x⟫ < 0 := by rw [key]; exact mul_neg_of_pos_of_neg hκ p0
  have n1 : ⟪F.N 1, w0 x⟫ < 0 := by rw [key]; exact mul_neg_of_pos_of_neg hκ p1
  have n2 : ⟪F.N 2, w0 x⟫ < 0 := by rw [key]; exact mul_neg_of_pos_of_neg hκ p2
  have n4 : ⟪F.N 4, w0 x⟫ < 0 := by rw [key]; exact mul_neg_of_pos_of_neg hκ p4
  have n5 : ⟪F.N 5, w0 x⟫ < 0 := by rw [key]; exact mul_neg_of_pos_of_neg hκ p5
  have n6 : 0 < ⟪F.N 6, w0 x⟫ := by rw [key]; exact mul_pos hκ p6
  have n7 : 0 < ⟪F.N 7, w0 x⟫ := by rw [key]; exact mul_pos hκ p7
  obtain ⟨d52, d26, -⟩ := w0_depths F hd
  have hJ := tie_J F hCR hq hr hR hB5
  have hEE : ⟪x 6, x 2 - x 6⟫ < ⟪x 2, x 2 - x 6⟫ := by
    rw [← neg_sub (x 6) (x 2), inner_neg_right, inner_neg_right]; linarith [tie_E F]
  have hDJ : ⟪x 6, Jv x⟫ = ⟪x 2, Jv x⟫ := by
    have := Jv_perp F
    rw [inner_sub_left] at this; linarith
  have hJ' : ⟪x 2, Jv x⟫ < ⟪x 5, Jv x⟫ := by
    rw [inner_neg_right, inner_neg_right] at hJ; linarith
  have z32 := w0_z32 F hCR
  refine gen_closer F rimQ4 (by norm_num) rimQ4_inj {6, 7} {0, 1, 2, 3, 4, 5, 8} rimQ4_cyc
    (w0 x) (Jv x) (x 2 - x 6) ?_ ?_ [(3, 2), (2, 1), (1, 0)] ?_ prs4_ok.2.2
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact lp_pos n6
    · exact lp_pos n7
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lp_neg n0
    · exact lp_neg n1
    · exact lp_neg n2
    · exact lp_neg hn3
    · exact lp_neg n4
    · exact lp_neg n5
    · exact lp_neg hn8
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact A35.ll3 d26.symm hDJ hEE
    · exact ll_of_eq_lt d52 hJ'
    · exact ll_of_lt (show ⟪x 5, w0 x⟫ < ⟪x 3, w0 x⟫ by linarith)

/-! ### (3) the `B5 > 0` closures: pencil helpers -/

private theorem w0_nsigns (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F)
    (hB5 : 0 < B5x x) (hJ6 : 0 ≤ ⟪F.N 6, x 6 - x 1⟫) :
    ⟪F.N 0, w0 x⟫ < 0 ∧ ⟪F.N 1, w0 x⟫ < 0 ∧ ⟪F.N 2, w0 x⟫ < 0 ∧ ⟪F.N 4, w0 x⟫ < 0 ∧
      ⟪F.N 5, w0 x⟫ < 0 ∧ 0 < ⟪F.N 6, w0 x⟫ ∧ 0 < ⟪F.N 7, w0 x⟫ := by
  obtain ⟨y0, κ, hy0, hyp, hκ, hw⟩ := w0_pencil F hCR hq hr hR hB5
  obtain ⟨p0, p1, p2, p4, p5, p6, p7⟩ := pencil_signs F hCR hq hr hR hJ6 hy0 hyp
  have key : ∀ k : Fin 9, ⟪F.N k, w0 x⟫ = κ * ⟪F.N k, WallEdges.Wv x - y0 • Jv x⟫ := by
    intro k; rw [hw, real_inner_smul_right]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [key]; exact mul_neg_of_pos_of_neg hκ p0
  · rw [key]; exact mul_neg_of_pos_of_neg hκ p1
  · rw [key]; exact mul_neg_of_pos_of_neg hκ p2
  · rw [key]; exact mul_neg_of_pos_of_neg hκ p4
  · rw [key]; exact mul_neg_of_pos_of_neg hκ p5
  · rw [key]; exact mul_pos hκ p6
  · rw [key]; exact mul_pos hκ p7

/-- orthogonal expansion on `E-perp` (`E = x2 - x6`, basis `W, N7`). -/
private theorem exp3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (k : Fin 9) (v : ℝ³)
    (hv : ⟪v, x 2 - x 6⟫ = 0) :
    ⟪F.N k, v⟫ = ⟪F.N k, A65.Wv x⟫ * (⟪v, A65.Wv x⟫ / ⟪A65.Wv x, A65.Wv x⟫) +
      ⟪F.N k, F.N 7⟫ * (⟪v, F.N 7⟫ / ⟪F.N 7, F.N 7⟫) := by
  obtain ⟨hE, hW, hN, hEW, hEN, hWN⟩ := A65.frame_orth F hCR hq hr hR
  have := O38SubC.orth3_inner (x 2 - x 6) (A65.Wv x) (F.N 7) (F.N k) v hE hW hN hEW hEN hWN
  rw [hv] at this
  rw [this]; ring

private theorem core1 {A3 A8 B3 B8 pw qw pT qT n3w n8w n8T : ℝ} (h3w : n3w = A3 * pw + B3 * qw)
    (h3T : 0 = A3 * pT + B3 * qT) (h8w : n8w = A8 * pw + B8 * qw) (h8T : n8T = A8 * pT + B8 * qT)
    (hA3 : 0 < A3) (hA8 : 0 < A8) (hqT : 0 < qT) (hqw : 0 < qw) (hn3 : 0 < n3w) (hn8T : 0 < n8T) :
    0 < n8w := by
  have e1 : A3 * (qT * pw - qw * pT) = qT * n3w := by linear_combination (-qT) * h3w + qw * h3T
  have hD : 0 < qT * pw - qw * pT := by
    by_contra h; push Not at h
    linarith only [mul_nonneg hA3.le (neg_nonneg.2 h), mul_pos hqT hn3, e1, hA3, h, hqT, hn3]
  have e2 : qT * n8w = qw * n8T + A8 * (qT * pw - qw * pT) := by
    linear_combination qT * h8w - qw * h8T
  by_contra h; push Not at h
  linarith only [mul_nonneg hqT.le (neg_nonneg.2 h), mul_pos hqw hn8T, mul_pos hA8 hD, e2, hqT, h,
    hqw, hn8T, hA8, hD]

private theorem core2 {A3 A5 B3 B5 pw qw pT qT n5w n5T : ℝ} (h3w : 0 = A3 * pw + B3 * qw)
    (h3T : 0 = A3 * pT + B3 * qT) (h5w : n5w = A5 * pw + B5 * qw) (h5T : n5T = A5 * pT + B5 * qT)
    (hA3 : 0 < A3) (hqT : 0 < qT) (hqw : 0 < qw) (hn5 : n5w < 0) : n5T < 0 := by
  have e1 : A3 * (qT * pw - qw * pT) = 0 := by linear_combination (-qT) * h3w + qw * h3T
  have e1' : qT * pw - qw * pT = 0 := by
    rcases mul_eq_zero.1 e1 with h | h
    · exact absurd h hA3.ne'
    · exact h
  have e2 : qw * n5T = qT * n5w := by
    linear_combination qw * h5T - qT * h5w - A5 * e1'
  by_contra h; push Not at h
  linarith only [mul_nonneg hqw.le h, mul_neg_of_pos_of_neg hqT hn5, e2, hqw, h, hqT, hn5]

private theorem w0_perpE (F : S0xFac 9 s0x_S24 x) : ⟪w0 x, x 2 - x 6⟫ = 0 := by
  obtain ⟨-, d26, -⟩ := w0_depths F (hd5 F)
  rw [real_inner_comm (x 2 - x 6) (w0 x), inner_sub_left]; linarith

/-- 3a: `n3(w0) > 0`, `n8(w0) <= 0` force `s > 1`. -/
theorem s_gt_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F)
    (hB5 : 0 < B5x x) (hJ6 : 0 ≤ ⟪F.N 6, x 6 - x 1⟫) (ht1 : t < 1)
    (hn3 : 0 < ⟪F.N 3, w0 x⟫) (hn8 : ⟪F.N 8, w0 x⟫ ≤ 0) : 1 < s := by
  by_contra hs1; push Not at hs1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  have hρ : 0 < rho x := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1
  have hν : 0 < nu x := A46b.nu_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).2
  have m8 : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
    rw [F.inner_sub, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)]
  have e8 : ⟪F.N 8, x 3 - x 0⟫ = ⟪F.N 8, x 4 - x 0⟫ := by
    rw [F.inner_sub, F.inner_sub, F.zero 8 3 (by decide), F.zero 8 4 (by decide)]
  have e8' : ⟪F.N 8, x 3 - x 0⟫ = s * ⟪F.N 8, x 4 - x 0⟫ + t * ⟪F.N 8, x 5 - x 0⟫ := by
    rw [hx3, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have n8N : 0 ≤ ⟪F.N 8, x 5 - x 0⟫ := by
    by_contra h; push Not at h
    linarith only [mul_pos ht (neg_pos.2 h), mul_nonneg (sub_nonneg.2 hs1) m8.le, e8, e8', ht, h,
      hs1, m8]
  have n8T : 0 < ⟪F.N 8, Tv x⟫ := by
    have : ⟪F.N 8, Tv x⟫ = nu x * ⟪F.N 8, x 4 - x 0⟫ + rho x * ⟪F.N 8, x 5 - x 0⟫ := by
      unfold Tv; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [this]; linarith only [mul_pos hν m8, mul_nonneg hρ.le n8N, hν, m8, hρ, n8N]
  obtain ⟨-, -, -, hT3, -, -, hT7⟩ := T_signs0 F hCR hq hr hR ht1
  obtain ⟨-, -, -, w3, -, -, -, -, w8⟩ := A84.W_signs F hCR hq hr hR
  obtain ⟨-, -, -, -, -, -, n7w⟩ := w0_nsigns F hCR hq hr hR hB5 hJ6
  have hN7 : 0 < ⟪F.N 7, F.N 7⟫ := by
    have := (A65.frame_orth F hCR hq hr hR).2.2.1
    exact real_inner_self_pos.2 this
  have hWW : 0 < ⟪A65.Wv x, A65.Wv x⟫ := real_inner_self_pos.2 (A65.frame_orth F hCR hq hr hR).2.1
  have xw := fun k => exp3 F hCR hq hr hR k (w0 x) (w0_perpE F)
  have xT := fun k => exp3 F hCR hq hr hR k (Tv x) T_perpD
  have qT : 0 < ⟪Tv x, F.N 7⟫ / ⟪F.N 7, F.N 7⟫ := by
    rw [real_inner_comm]; exact div_pos hT7 hN7
  have qw : 0 < ⟪w0 x, F.N 7⟫ / ⟪F.N 7, F.N 7⟫ := by
    rw [real_inner_comm]; exact div_pos n7w hN7
  have := core1 (A3 := ⟪F.N 3, A65.Wv x⟫) (A8 := ⟪F.N 8, A65.Wv x⟫) (B3 := ⟪F.N 3, F.N 7⟫)
    (B8 := ⟪F.N 8, F.N 7⟫) (pw := ⟪w0 x, A65.Wv x⟫ / ⟪A65.Wv x, A65.Wv x⟫)
    (qw := ⟪w0 x, F.N 7⟫ / ⟪F.N 7, F.N 7⟫) (pT := ⟪Tv x, A65.Wv x⟫ / ⟪A65.Wv x, A65.Wv x⟫)
    (qT := ⟪Tv x, F.N 7⟫ / ⟪F.N 7, F.N 7⟫) (xw 3) (hT3.symm.trans (xT 3)) (xw 8) (xT 8) w3 w8 qT qw hn3 n8T
  linarith

def rimR6 : ZMod 6 → Fin 7 := ![0, 4, 3, 6, 2, 5]
private theorem rimR6_inj : Function.Injective rimR6 := by decide
private theorem rimR6_cyc : S0xCycUD s0x_S24 rimR6 {3, 6, 7} {0, 1, 2, 4, 5, 8} := by decide +kernel
private theorem prsR6_ok : pairsRU 6 [(0, 1), (1, 2), (0, 5), (5, 4), (4, 3), (3, 2)] = true := by decide

/-- 3a, `n3(w0) > 0`, `n8(w0) <= 0`: `s > 1` (W, T span E-perp; `w0` a positive combination), then rim
`0-4-3-6-2-5` with paths `0<4<3`, `0<5<2<6<3`. -/
theorem b5_n3pos_n8nonpos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F)
    (hB5 : 0 < B5x x) (hJ6 : 0 ≤ ⟪F.N 6, x 6 - x 1⟫) (ht1 : t < 1)
    (hn3 : 0 < ⟪F.N 3, w0 x⟫) (hn8 : ⟪F.N 8, w0 x⟫ ≤ 0) : Gen.LexAny F := by
  have hs1 := s_gt_one F hCR hq hr hR hB5 hJ6 ht1 hn3 hn8
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  obtain ⟨n0, n1, n2, n4, n5, n6, n7⟩ := w0_nsigns F hCR hq hr hR hB5 hJ6
  obtain ⟨-, -, -, -, -, -, -, -, w8⟩ := A84.W_signs F hCR hq hr hR
  have hd := hd5 F
  obtain ⟨d52, d26, -⟩ := w0_depths F hd
  obtain ⟨z02, z04⟩ := w0_z60 F hCR ht1
  have z32 := w0_z32 F hCR
  have uW := A95.uW_pos F hCR hR
  rw [← A84.Wv_eq, inner_sub_left] at uW
  have z62 : ⟪x 6, -A65.Wv x⟫ = ⟪x 2, -A65.Wv x⟫ := by
    rw [inner_neg_right, inner_neg_right, Wperp' F hCR hq hr hR]
  have hW5 : ⟪x 5, -A65.Wv x⟫ < ⟪x 2, -A65.Wv x⟫ := by rw [inner_neg_right, inner_neg_right]; linarith
  have hn8W : ⟪F.N 8, -A65.Wv x⟫ < 0 := by rw [inner_neg_right]; linarith
  have hEE := tie_E F
  have q : ⟪x 3, w0 x⟫ - ⟪x 0, w0 x⟫ =
      s * (⟪x 4, w0 x⟫ - ⟪x 0, w0 x⟫) + t * (⟪x 5, w0 x⟫ - ⟪x 0, w0 x⟫) := by
    have h := congrArg (fun v => ⟪v, w0 x⟫) hx3
    simp only [inner_add_left, real_inner_smul_left, inner_sub_left] at h
    exact h
  have z43 : ⟪x 4, w0 x⟫ < ⟪x 3, w0 x⟫ := by
    linarith only [mul_pos (sub_pos.2 hs1) (sub_pos.2 z04),
      mul_pos ht (show 0 < ⟪x 5, w0 x⟫ - ⟪x 0, w0 x⟫ by linarith), d52, z02, q, hs1, z04, ht]
  refine gen_closer F rimR6 (by norm_num) rimR6_inj {3, 6, 7} {0, 1, 2, 4, 5, 8} rimR6_cyc
    (w0 x) (-A65.Wv x) (x 6 - x 2) ?_ ?_ [(0, 1), (1, 2), (0, 5), (5, 4), (4, 3), (3, 2)] ?_ prsR6_ok
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact lp_pos hn3
    · exact lp_pos n6
    · exact lp_pos n7
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact lp_neg n0
    · exact lp_neg n1
    · exact lp_neg n2
    · exact lp_neg n4
    · exact lp_neg n5
    · rcases hn8.lt_or_eq with h | h
      · exact lp_neg h
      · exact lex_dn_tie h hn8W
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ll_of_lt z04
    · exact ll_of_lt z43
    · exact ll_of_lt (show ⟪x 0, w0 x⟫ < ⟪x 5, w0 x⟫ by linarith)
    · exact ll_of_eq_lt d52.symm hW5
    · exact A35.ll3 d26 z62.symm hEE
    · exact ll_of_lt (show ⟪x 6, w0 x⟫ < ⟪x 3, w0 x⟫ by linarith)

/-- 3a/3b, `n8(w0) = 0` ties: the tie resolves positively at `J` (`n8(J) = n8(W)/y > 0`). -/
theorem b5_n8_tie (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F)
    (hB5 : 0 < B5x x) (hJ6 : 0 ≤ ⟪F.N 6, x 6 - x 1⟫) (ht1 : t < 1)
    (hn3 : ⟪F.N 3, w0 x⟫ ≠ 0) (hn8 : ⟪F.N 8, w0 x⟫ = 0) : Gen.LexAny F := by
  rcases lt_or_gt_of_ne hn3 with hn3 | hn3
  swap
  · exact b5_n3pos_n8nonpos F hCR hq hr hR hB5 hJ6 ht1 hn3 hn8.le
  have hd := hd5 F
  obtain ⟨y0, κ, hy0, hyp, hκ, hw⟩ := w0_pencil F hCR hq hr hR hB5
  obtain ⟨n0, n1, n2, n4, n5, n6, n7⟩ := w0_nsigns F hCR hq hr hR hB5 hJ6
  obtain ⟨-, -, -, -, -, -, -, -, w8⟩ := A84.W_signs F hCR hq hr hR
  rw [A84.Wv_eq] at w8
  have hJ8 : 0 < ⟪F.N 8, Jv x⟫ := by
    have h := hn8
    rw [hw, real_inner_smul_right, inner_sub_right, real_inner_smul_right] at h
    have h' : ⟪F.N 8, WallEdges.Wv x⟫ = y0 * ⟪F.N 8, Jv x⟫ := by
      rcases mul_eq_zero.1 h with h1 | h1
      · exact absurd h1 hκ.ne'
      · linarith
    by_contra hn; push Not at hn
    linarith only [mul_nonneg hy0.le (neg_nonneg.2 hn), w8, h', hy0, hn]
  obtain ⟨d52, d26, -⟩ := w0_depths F hd
  have hJ := tie_J F hCR hq hr hR hB5
  have hEE : ⟪x 6, x 2 - x 6⟫ < ⟪x 2, x 2 - x 6⟫ := by
    rw [← neg_sub (x 6) (x 2), inner_neg_right, inner_neg_right]; linarith [tie_E F]
  have hDJ : ⟪x 6, Jv x⟫ = ⟪x 2, Jv x⟫ := by
    have := Jv_perp F
    rw [inner_sub_left] at this; linarith
  have hJ' : ⟪x 2, Jv x⟫ < ⟪x 5, Jv x⟫ := by
    rw [inner_neg_right, inner_neg_right] at hJ; linarith
  have z32 := w0_z32 F hCR
  refine gen_closer F A65.rimN (by norm_num) A65.rimN_inj {6, 7, 8} {0, 1, 2, 3, 4, 5} A65.rimN_cyc
    (w0 x) (Jv x) (x 2 - x 6) ?_ ?_ [(3, 2), (2, 1), (1, 0)] ?_ (by decide)
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact lp_pos n6
    · exact lp_pos n7
    · exact lp_tie hn8 hJ8
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact lp_neg n0
    · exact lp_neg n1
    · exact lp_neg n2
    · exact lp_neg hn3
    · exact lp_neg n4
    · exact lp_neg n5
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact A35.ll3 d26.symm hDJ hEE
    · exact ll_of_eq_lt d52 hJ'
    · exact ll_of_lt (show ⟪x 5, w0 x⟫ < ⟪x 3, w0 x⟫ by linarith)

/-- 3b: `n3(w0) = 0`: `w0` is a positive multiple of `T`, so `tau > 0` and `tau_pos_closed` applies
(its `z4 = z2` tie is the `tau_tie_closed` call). -/
theorem b5_n3zero (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F)
    (hB5 : 0 < B5x x) (hJ6 : 0 ≤ ⟪F.N 6, x 6 - x 1⟫) (ht1 : t < 1)
    (hA : ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫) (hJ : J8 F < 0)
    (hJ' : 0 ≤ J8 (Sym.sym24 F)) (hG : ¬ Guard x) (hP5 : P5 x ≤ 0)
    (hkj : Gm x 1 2 ≤ Gm x 0 2) (hn3 : ⟪F.N 3, w0 x⟫ = 0) : False := by
  obtain ⟨-, -, -, -, n5, -, n7⟩ := w0_nsigns F hCR hq hr hR hB5 hJ6
  obtain ⟨-, -, -, -, -, -, hT7⟩ := T_signs0 F hCR hq hr hR ht1
  have hT3 := (T_signs0 F hCR hq hr hR ht1).2.2.2.1
  obtain ⟨-, -, -, w3, -⟩ := A84.W_signs F hCR hq hr hR
  have hN7 : 0 < ⟪F.N 7, F.N 7⟫ := real_inner_self_pos.2 (A65.frame_orth F hCR hq hr hR).2.2.1
  have xw := fun k => exp3 F hCR hq hr hR k (w0 x) (w0_perpE F)
  have xT := fun k => exp3 F hCR hq hr hR k (Tv x) T_perpD
  have qT : 0 < ⟪Tv x, F.N 7⟫ / ⟪F.N 7, F.N 7⟫ := by
    rw [real_inner_comm]; exact div_pos hT7 hN7
  have qw : 0 < ⟪w0 x, F.N 7⟫ / ⟪F.N 7, F.N 7⟫ := by
    rw [real_inner_comm]; exact div_pos n7 hN7
  have n5T := core2 (A3 := ⟪F.N 3, A65.Wv x⟫) (A5 := ⟪F.N 5, A65.Wv x⟫) (B3 := ⟪F.N 3, F.N 7⟫)
    (B5 := ⟪F.N 5, F.N 7⟫) (pw := ⟪w0 x, A65.Wv x⟫ / ⟪A65.Wv x, A65.Wv x⟫)
    (qw := ⟪w0 x, F.N 7⟫ / ⟪F.N 7, F.N 7⟫) (pT := ⟪Tv x, A65.Wv x⟫ / ⟪A65.Wv x, A65.Wv x⟫)
    (qT := ⟪Tv x, F.N 7⟫ / ⟪F.N 7, F.N 7⟫) (hn3 ▸ xw 3) (hT3.symm.trans (xT 3)) (xw 5) (xT 5)
    w3 qT qw n5
  have hτ : 0 < tau x := by
    rw [n5_T F] at n5T
    by_contra h; push Not at h
    linarith only [mul_nonneg (neg_nonneg.2 h) (neg_pos.2 (F.neg 5 0 (by decide))).le, n5T, h]
  exact tau_pos_closed F hCR hq hr hR ht1 hA hJ hJ' hG hP5 hkj hτ

def rimKJ : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
private theorem rimKJ_inj : Function.Injective rimKJ := by decide
private theorem rimKJ_cyc : S0xCycUD s0x_S24 rimKJ {1, 3, 4, 8} {0, 2, 5, 6, 7} := by decide +kernel

private theorem a98_inner_AB (x : Fin 7 → ℝ³) (b0 b1 b2 : ℝ) :
    ⟪b0 • (x 0 - x 1) + b1 • (x 2 - x 1) + b2 • (x 6 - x 1), x 0 - x 2⟫ =
      b0 * (Gm x 0 0 - Gm x 0 1) + b1 * (Gm x 0 1 - Gm x 1 1) + b2 * (Gm x 0 2 - Gm x 1 2) := by
  have e : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  obtain ⟨g00, g01, g02, g11, g12, g22⟩ := gm_inner x
  rw [e, g00, g01, g02, g11, g12]
  generalize x 0 - x 1 = A
  generalize x 2 - x 1 = B
  generalize x 6 - x 1 = C
  simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_comm A B,
    real_inner_comm A C, real_inner_comm B C]
  ring

/-- facet 8: `N8 . (x0 - x2) > 0` -/
theorem n8_posb (F : S0xFac 9 s0x_S24 x) (hq : 0 < Yf x 3 1) (hr : Yf x 3 2 ≤ 1)
    (hJ : J8 F < 0) (hp : 0 < Yf x 3 0) : 0 < ⟪F.N 8, x 0 - x 2⟫ := by
  have c8 : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  have h3 := F.inner_sub 8 3 1
  have h6 := F.inner_sub 8 6 1
  rw [F.zero 8 3 (by decide), zero_sub] at h3
  rw [F.zero 8 6 (by decide), zero_sub] at h6
  have hB : ⟪F.N 8, x 2 - x 1⟫ = J8 F * (-F.f 8 (x 1)) := by
    unfold J8; rw [div_mul_cancel₀ _ c8.ne']
  have hxi := a88_xi_eq F 3
  have e3 : ⟪F.N 8, x 3 - x 1⟫ = Yf x 3 0 * ⟪F.N 8, x 0 - x 1⟫ + Yf x 3 1 * ⟪F.N 8, x 2 - x 1⟫ +
      Yf x 3 2 * ⟪F.N 8, x 6 - x 1⟫ := by
    rw [hxi]; simp only [inner_add_right, real_inner_smul_right]
  have e0 : ⟪F.N 8, x 0 - x 2⟫ = ⟪F.N 8, x 0 - x 1⟫ - ⟪F.N 8, x 2 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [e0]
  rw [hB] at e3 ⊢
  have hA : 0 < ⟪F.N 8, x 0 - x 1⟫ := by
    by_contra hneg; push Not at hneg
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hp.le hneg,
      mul_pos hq (mul_pos (neg_pos.2 hJ) c8), mul_nonneg (sub_nonneg.2 hr) c8.le, h3, h6, e3, hp,
      hneg, hq, hJ, c8, hr]
  linarith only [mul_pos (neg_pos.2 hJ) c8, hA, hJ, c8]

/-- facet 2 tie at the C level: `N2 . (C) < 0` -/
theorem n2_C_neg (F : S0xFac 9 s0x_S24 x) (hd : 1 < Yf x 5 0 + Yf x 5 1) (hf : 0 < Yf x 5 2) :
    ⟪F.N 2, x 6 - x 1⟫ < 0 := by
  have c2 : 0 < -F.f 2 (x 1) := neg_pos.2 (F.neg 2 1 (by decide))
  have h5 := F.inner_sub 2 5 1
  have h0 := F.inner_sub 2 0 1
  have h2 := F.inner_sub 2 2 1
  rw [F.zero 2 5 (by decide), zero_sub] at h5
  rw [F.zero 2 0 (by decide), zero_sub] at h0
  rw [F.zero 2 2 (by decide), zero_sub] at h2
  have hxi := a88_xi_eq F 5
  have e5 : ⟪F.N 2, x 5 - x 1⟫ = Yf x 5 0 * ⟪F.N 2, x 0 - x 1⟫ + Yf x 5 1 * ⟪F.N 2, x 2 - x 1⟫ +
      Yf x 5 2 * ⟪F.N 2, x 6 - x 1⟫ := by
    rw [hxi]; simp only [inner_add_right, real_inner_smul_right]
  rw [h5, h0, h2] at e5
  by_contra hneg; push Not at hneg
  linarith only [mul_nonneg hf.le hneg, mul_pos (sub_pos.2 hd) c2, e5, hf, hneg, hd, c2]

/-- the 'j > k' view `A - B`, tilt `C`: closes by LexAny -/
theorem kj_of_guard (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1)
    (hA : ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫) (hJ : J8 F < 0) :
    Gm x 1 2 ≤ Gm x 0 2 := by
  by_contra hjk
  push Not at hjk
  have hO : OB1 x := hCR.1
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F hO
  have hq0 : 0 < Yf x 3 1 := by
    have y := TailK1aClose.yf_obl F 3
    rw [y.2.1]; exact (M4.type24OfFac F).X2_pos (v := 3) (by decide)
  have hp : 0 < Yf x 3 0 := A95.hp3 F
  have hf : 0 < Yf x 5 2 := by
    have y := TailK1aClose.yf_obl F 5
    rw [y.2.2]; exact (M4.type24OfFac F).X6_pos (v := 5) (by decide)
  obtain ⟨-, -, hM, -⟩ := FootView012b.v012_pos_of_ob1 F hO
  have hM22 : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hM.ne'
  have h5 := (A8.pkg2 hCR hr).2.2.2
  rw [h012_eq F hM22] at h5
  have hmu : 0 ≤ mu012 x := by
    rw [mu012_eq]
    have : 0 < Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 := hM
    have gs := (A46b.gram_strict F hCR hq hr)
    apply div_nonneg _ this.le
    linarith only [mul_nonneg (by linarith : 0 ≤ Gm x 1 1 - Gm x 0 1) (neg_nonneg.2 g02),
      mul_nonneg (by linarith : 0 ≤ Gm x 0 0 - Gm x 0 1) (neg_nonneg.2 g12), hjk, g12, g02,
      g00, g01]
  have hd1 : 1 < Yf x 5 0 + Yf x 5 1 := by linarith only [mul_nonneg hf.le hmu, h5, hf, hmu]
  have n2C := n2_C_neg F hd1 hf
  have n8 := n8_posb F hq0 hr hJ hp
  have hu := h02_of F hCR hq hr hA
  have fpos : ∀ t : Fin 9, (0 ∈ s0x_S24 t) → (2 ∉ s0x_S24 t) → 0 < ⟪F.N t, x 0 - x 2⟫ := by
    intro t h0 h2
    rw [F.inner_sub, F.zero t 0 h0]; linarith [F.neg t 2 h2]
  have fneg : ∀ t : Fin 9, (2 ∈ s0x_S24 t) → (0 ∉ s0x_S24 t) → ⟪F.N t, x 0 - x 2⟫ < 0 := by
    intro t h2 h0
    rw [F.inner_sub, F.zero t 2 h2]; linarith [F.neg t 0 h0]
  have fz : ∀ t : Fin 9, (2 ∈ s0x_S24 t) → (0 ∈ s0x_S24 t) → ⟪F.N t, x 0 - x 2⟫ = 0 := by
    intro t h2 h0
    rw [F.inner_sub, F.zero t 2 h2, F.zero t 0 h0]; ring
  have hC : ∀ t : Fin 9, (1 ∈ s0x_S24 t) → (6 ∉ s0x_S24 t) → 0 < -⟪F.N t, x 6 - x 1⟫ := by
    intro t h1 h6
    rw [F.inner_sub, F.zero t 1 h1]; linarith [F.neg t 6 h6]
  have z01 : ⟪x 1, x 0 - x 2⟫ < ⟪x 0, x 0 - x 2⟫ := by
    have : ⟪x 0 - x 1, x 0 - x 2⟫ = Gm x 0 0 - Gm x 0 1 := by
      have := a98_inner_AB x 1 0 0; simpa using this
    rw [inner_sub_left] at this; linarith
  have z61 : ⟪x 6, x 0 - x 2⟫ < ⟪x 1, x 0 - x 2⟫ := by
    have : ⟪x 6 - x 1, x 0 - x 2⟫ = Gm x 0 2 - Gm x 1 2 := by
      have := a98_inner_AB x 0 0 1; simpa using this
    rw [inner_sub_left] at this; linarith
  have z36 : ⟪x 3, x 0 - x 2⟫ < ⟪x 6, x 0 - x 2⟫ := by
    have e : ⟪x 3 - x 6, x 0 - x 2⟫ = ⟪x 0, x 3 - x 6⟫ - ⟪x 2, x 3 - x 6⟫ := by
      rw [← inner_sub_left]; exact real_inner_comm _ _
    rw [inner_sub_left] at e; linarith
  have hcl := gen_closer F rimKJ (by norm_num) rimKJ_inj {1, 3, 4, 8} {0, 2, 5, 6, 7} rimKJ_cyc
    (x 0 - x 2) (x 6 - x 1) 0 ?_ ?_ [(3, 2), (2, 1), (1, 0)] ?_ (by decide)
  · exact hCR.2.1.1.2.2.2.1 hcl
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact lp_pos (fpos _ (by decide) (by decide))
    · exact lp_pos (fpos _ (by decide) (by decide))
    · exact lp_pos (fpos _ (by decide) (by decide))
    · exact lp_pos n8
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact lp_tie (by rw [fz _ (by decide) (by decide)]; simp) (by simpa using hC _ (by decide) (by decide))
    · exact lp_tie (by rw [fz _ (by decide) (by decide)]; simp) (by simpa using neg_pos.2 n2C)
    · exact lp_neg (fneg _ (by decide) (by decide))
    · exact lp_neg (fneg _ (by decide) (by decide))
    · exact lp_neg (fneg _ (by decide) (by decide))
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ll_of_lt z36
    · exact ll_of_lt z61
    · exact ll_of_lt z01

theorem b5_pos_closed (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hP5 : P5 x ≤ 0)
    (hA : ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫) (hJ : J8 F < 0) (hG : ¬ Guard x)
    (hJ' : 0 ≤ J8 (Sym.sym24 F)) (ht1 : t < 1) (hB5 : 0 < B5x x) : False := by
  have hnl : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have hJ6 := j6_of_j8mirror F hJ'
  rcases lt_trichotomy ⟪F.N 3, w0 x⟫ 0 with h3 | h3 | h3
  · rcases lt_trichotomy ⟪F.N 8, w0 x⟫ 0 with h8 | h8 | h8
    · exact hnl (b5_n3neg_n8neg F hCR hq hr hR hB5 hJ6 h3 h8)
    · exact hnl (b5_n8_tie F hCR hq hr hR hB5 hJ6 ht1 h3.ne h8)
    · exact hnl (guard_lex_n3neg F hCR hq hr hR hB5 hJ6 h3 h8)
  · exact b5_n3zero F hCR hq hr hR hB5 hJ6 ht1 hA hJ hJ' hG hP5 (kj_of_guard F hCR hq hr hA hJ) h3
  · by_cases h8 : 0 < ⟪F.N 8, w0 x⟫
    · exact hnl (guard_lex_n3pos F hCR hq hr hR hB5 hJ6 ht1 h3 h8)
    · exact hnl (b5_n3pos_n8nonpos F hCR hq hr hR hB5 hJ6 ht1 h3 (not_lt.1 h8))

private theorem tau_pos_closed' (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hP5 : P5 x ≤ 0)
    (hA : ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫) (hJ : J8 F < 0) (hG : ¬ Guard x)
    (hJ' : 0 ≤ J8 (Sym.sym24 F)) (ht1 : t < 1) (hτ : 0 < tau x) : False :=
  tau_pos_closed F hCR hq hr hR ht1 hA hJ hJ' hG hP5 (kj_of_guard F hCR hq hr hA hJ) hτ

def Guard1bR4 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F → P5 x ≤ 0 →
    ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫ →
    ¬ ⟪x 6, A20Mirror.a20ViewMirror F⟫ < ⟪x 0, A20Mirror.a20ViewMirror F⟫ →
    P4 x ≤ 0 → J8 F < 0 → ⟪x 3 - x 2, x 3 - x 6⟫ ≤ 0 →
    ¬ EdgeOrbitMirror.OrientA x s → ¬ EdgeOrbitMirror.OrientB x t →
    0 ≤ J8 (Sym.sym24 F) → t < 1 → Yf x 3 2 < 1 → ¬ Guard x →
    B5x x ≤ 0 → tau x ≤ 0 → False

theorem guard1bR3_of (h : Guard1bR4) : A95.Guard1bR3 := by
  intro x F s t hCR hq hr hR hP5 e3 e4 hP4 hJ huv oA oB hJ' ht1 hr1 hG hc
  by_cases hB : 0 < B5x x
  · exact b5_pos_closed F hCR hq hr hR hP5 e3 hJ hG hJ' ht1 hB
  · by_cases ht : 0 < tau x
    · exact tau_pos_closed' F hCR hq hr hR hP5 e3 hJ hG hJ' ht1 ht
    · exact h x F s t hCR hq hr hR hP5 e3 e4 hP4 hJ huv oA oB hJ' ht1 hr1 hG (not_lt.1 hB) (not_lt.1 ht)

end Minimality.A97
