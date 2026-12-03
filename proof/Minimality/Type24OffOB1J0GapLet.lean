module

public import Minimality.Type24ViewCell
public import Minimality.Type24OffOB1J0VB

/-!
# Type24OffOB1J0GapLet

J0 regime III residual gap letters (RISK-OFFOB1-1201 J0 REGIME III RESIDUAL GAP LETTERS), all by lexAny_of_cells: j0g_v50I / v50II (view lex(x5 - x0, x6 - x4, x0 - x4); clause hr; class II at a5 = 1), j0g_v01Z (lex(x0 - x1, e_A, e_C); needs 1 < be + ga at the f7 tie) and j0g_v01Z_s (strict hf7), j0g_v03L (lex(x0 - x3, e_A, e_C)); _gen forms drop unused hypotheses.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer Minimality.T24.ViewCell

/-! J0 REGIME III RESIDUAL GAP LETTERS (2026-12-02): proofs; hand proofs in RISK-OFFOB1-1201.md. -/

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-! ### Frame inner products -/

/-- Frame coordinates (times the norm): `IA v = <x v - x4, e_A>` etc. -/
noncomputable def gIA (x : Fin 7 → ℝ³) (v : Fin 7) : ℝ := ⟪x v - x 4, x 0 - x 4⟫
noncomputable def gIB (x : Fin 7 → ℝ³) (v : Fin 7) : ℝ := ⟪x v - x 4, x 3 - x 4⟫
noncomputable def gIC (x : Fin 7 → ℝ³) (v : Fin 7) : ℝ := ⟪x v - x 4, x 6 - x 4⟫

theorem gI_tab (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    gIA x 0 = vmA x ∧ gIB x 0 = 0 ∧ gIC x 0 = 0 ∧ gIA x 3 = 0 ∧ gIB x 3 = vmB x ∧ gIC x 3 = 0 ∧
    gIA x 6 = 0 ∧ gIB x 6 = 0 ∧ gIC x 6 = vmC x ∧ gIA x 4 = 0 ∧ gIB x 4 = 0 ∧ gIC x 4 = 0 ∧
    gIA x 2 = vmAl x * vmA x ∧ gIB x 2 = vmBe x * vmB x ∧ gIC x 2 = vmGa x * vmC x ∧
    gIA x 1 = a131Al1 x * vmA x ∧ gIB x 1 = a131Be1 x * vmB x ∧ gIC x 1 = a131Ga1 x * vmC x ∧
    t * gIA x 5 = (s + t - 1) * vmA x ∧ t * gIB x 5 = vmB x ∧ t * gIC x 5 = 0 := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hCA, hCB⟩ := vm_orth hc hd
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hBA : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h3
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  have t5 := w_t5 hd
  have e5 : ∀ y : ℝ³, t * ⟪x 5 - x 4, y⟫ = ⟪x 3 - x 4, y⟫ + (s + t - 1) * ⟪x 0 - x 4, y⟫ := by
    intro y
    have := congrArg (fun w => ⟪w, y⟫) t5
    simpa only [inner_add_left, real_inner_smul_left] using this
  refine ⟨rfl, h3, ?_, hBA, rfl, hBC, hCA, hCB, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hAC
  · simp [gIA]
  · simp [gIB]
  · simp [gIC]
  · unfold gIA vmAl; field_simp
  · unfold gIB vmBe; field_simp
  · unfold gIC vmGa; field_simp
  · unfold gIA a131Al1; field_simp
  · unfold gIB a131Be1; field_simp
  · unfold gIC a131Ga1; field_simp
  · unfold gIA; rw [e5, hBA]; unfold vmA; ring
  · unfold gIB; rw [e5, h3]; unfold vmB; ring
  · unfold gIC; rw [e5, hBC, hAC]; ring

/-- Rim difference of a level vector with `t W = a e_A + b e_B + c e_C`. -/
theorem rim_t {t a b c : ℝ} {W : ℝ³} (hW : t • W = a • (x 0 - x 4) + b • (x 3 - x 4) + c • (x 6 - x 4))
    (v w : Fin 7) :
    t * (⟪x v, W⟫ - ⟪x w, W⟫) = a * (gIA x v - gIA x w) + b * (gIB x v - gIB x w) + c * (gIC x v - gIC x w) := by
  have e : t * (⟪x v, W⟫ - ⟪x w, W⟫) = ⟪x v - x w, t • W⟫ := by
    rw [real_inner_smul_right, inner_sub_left]
  have s1 : ∀ y : ℝ³, ⟪x v - x w, y⟫ = ⟪x v - x 4, y⟫ - ⟪x w - x 4, y⟫ := by
    intro y; rw [← inner_sub_left]; congr 1; abel
  rw [e, hW]
  simp only [inner_add_right, real_inner_smul_right, s1, gIA, gIB, gIC]
  ring

theorem j0g_lp3 {a b c : ℝ} (ha : 0 ≤ a) (hb : a = 0 → 0 < b ∨ (b = 0 ∧ 0 < c)) : LexPos3 a b c := by
  rcases ha.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.symm, hb h.symm⟩

theorem pos_of_t_mul {t a : ℝ} (ht : 0 < t) (h : 0 < t * a) : 0 < a := (mul_pos_iff_of_pos_left ht).1 h
theorem neg_of_t_mul {t a : ℝ} (ht : 0 < t) (h : t * a < 0) : a < 0 := by
  by_contra hn; push Not at hn; nlinarith [mul_nonneg ht.le hn]

/-! ### V50 -/

def LV50 : Fin 3 → Lev := ![.pair 5 0, .pair 6 4, .pair 0 4]

theorem v50_W {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    t • (x 5 - x 0) = (s - 1) • (x 0 - x 4) + (1 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
  have h : t • (x 5 - x 0) = (x 3 - x 0) - s • (x 4 - x 0) := by rw [hd]; abel
  rw [h]; module

/-- facet 8 up: `s < 1`. -/
theorem v50_f8 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht0 : 0 < t) (hs1 : s < 1) : 0 < ⟪F.N 8, x 5 - x 0⟫ := by
  have e5 := w_e5 F hd 8
  rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at e5
  have h0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  rw [F.inner_sub]
  have : 0 < t * (F.f 8 (x 5) - F.f 8 (x 0)) := by nlinarith
  exact pos_of_t_mul ht0 this

/-- facet 7 up: `be + ga > 1`, `al > 0`, `s < 1`. -/
theorem v50_f7 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hs1 : s < 1)
    (hbg : 1 < vmBe x + vmGa x) : 0 < ⟪F.N 7, x 5 - x 0⟫ := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  have hal := vm_alpha_pos F hc h3 hd
  have e5 := w_e5 F hd 7
  have e2 := w_e2 F hc h3 hd 7
  rw [F.zero 7 3 (by decide)] at e5
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at e2
  have hP : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have k1 : vmAl x * (F.f 7 (x 0) - F.f 7 (x 4)) = F.f 7 (x 4) * (vmBe x + vmGa x - 1) := by
    linear_combination (-1) * e2
  have ha : F.f 7 (x 0) - F.f 7 (x 4) < 0 := by
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hal.le hn, mul_pos (neg_pos.2 hP) (sub_pos.2 hbg)]
  have k2 : t * (F.f 7 (x 5) - F.f 7 (x 0)) = -F.f 7 (x 4) + (s - 1) * (F.f 7 (x 0) - F.f 7 (x 4)) := by
    linear_combination e5
  rw [F.inner_sub]
  apply pos_of_t_mul ht0
  rw [k2]
  nlinarith [mul_pos_of_neg_of_neg (sub_neg.2 hs1) ha]

/-- facet 2 down at level 1: `nC2 < 0`. -/
theorem v50_f2 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hf2 : a131nC2 x s < 0) :
    ⟪F.N 2, x 6 - x 4⟫ < 0 := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  have hga := vm_gamma_pos F hc h3 hd
  have f4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have e5 := w_e5 F hd 2
  have e2 := w_e2 F hc h3 hd 2
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide)] at e5
  rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide)] at e2
  have hB' : F.f 2 (x 3) - F.f 2 (x 4) = (1 - s) * (-F.f 2 (x 4)) := by linarith
  have hh : vmGa x * (F.f 2 (x 6) - F.f 2 (x 4)) = (-F.f 2 (x 4)) * a131nC2 x s := by
    unfold a131nC2
    linear_combination (-1) * e2 - vmBe x * hB'
  rw [F.inner_sub]
  have : vmGa x * (F.f 2 (x 6) - F.f 2 (x 4)) < 0 := by
    rw [hh]; exact mul_neg_of_pos_of_neg (neg_pos.2 f4) hf2
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg hga.le hn]

/-- facet 5: `<N5, x5 - x0> = (a5 - 1) f5(x0)`. -/
theorem v50_f5eq (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, x 5 - x 0⟫ = (oblX0 x 5 - 1) * F.f 5 (x 0) := by
  have e := fac_eval F 5 5
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
  rw [F.inner_sub, e]; ring

theorem v50_f5I (F : S0xFac 9 s0x_S24 x) (ha5 : 1 < oblX0 x 5) : ⟪F.N 5, x 5 - x 0⟫ < 0 := by
  rw [v50_f5eq F]
  exact mul_neg_of_pos_of_neg (sub_pos.2 ha5) (F.neg 5 0 (by decide))

theorem v50_f5II (F : S0xFac 9 s0x_S24 x) (ha5 : oblX0 x 5 = 1) : ⟪F.N 5, x 5 - x 0⟫ = 0 := by
  rw [v50_f5eq F, ha5]; ring

/-- rim: `z4 = z6` at level 0. -/
theorem v50_r46 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) :
    ⟪x 4, x 5 - x 0⟫ = ⟪x 6, x 5 - x 0⟫ := by
  obtain ⟨a0, b0, c0, a3, b3, c3, a6, b6, c6, a4, b4, c4, -⟩ := gI_tab F hRA hd
  have := rim_t (v50_W hd) 4 6
  rw [a4, b4, a6, b6] at this
  have h : t * (⟪x 4, x 5 - x 0⟫ - ⟪x 6, x 5 - x 0⟫) = 0 := by rw [this]; ring
  have := (mul_eq_zero.1 h).resolve_left ht0.ne'
  linarith

/-- rim: `z6 < z2` at level 0 (class I). -/
theorem v50_r62 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hs1 : s < 1) (hst : 1 < s + t)
    (hD : vmAl x < (s + t - 1) * vmBe x) (hbt : 1 < t * vmBe x)
    (hr : (1 - s) * ((s + t - 1) * vmA x) ≤ (1 - t) * vmB x) :
    ⟪x 6, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫ := by
  obtain ⟨a0, b0, c0, a3, b3, c3, a6, b6, c6, a4, b4, c4, a2, b2, c2, -⟩ := gI_tab F hRA hd
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have := rim_t (v50_W hd) 2 6
  rw [a2, b2, a6, b6] at this
  have hbe : 0 < vmBe x := by nlinarith
  have hm0 : 0 < s + t - 1 := by linarith
  have h1 : (1 - s) * vmAl x * vmA x < (1 - s) * ((s + t - 1) * vmBe x) * vmA x := by
    have := mul_pos (mul_pos (sub_pos.2 hs1) hA) (sub_pos.2 hD)
    nlinarith
  have h2 : (1 - s) * ((s + t - 1) * vmA x) * vmBe x ≤ (1 - t) * vmB x * vmBe x :=
    mul_le_mul_of_nonneg_right hr hbe.le
  have h3 : (1 - t) * vmB x * vmBe x ≤ vmB x * vmBe x := by nlinarith [mul_pos ht0 (mul_pos hB hbe)]
  have : 0 < t * (⟪x 2, x 5 - x 0⟫ - ⟪x 6, x 5 - x 0⟫) := by rw [this]; nlinarith
  have := pos_of_t_mul ht0 this
  linarith

/-- rim: `z6 < z1` at level 0 (class II). -/
theorem v50_r61 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hz1 : (1 - s) * (a131Al1 x * vmA x) < a131Be1 x * vmB x) :
    ⟪x 6, x 5 - x 0⟫ < ⟪x 1, x 5 - x 0⟫ := by
  obtain ⟨a0, b0, c0, a3, b3, c3, a6, b6, c6, a4, b4, c4, a2, b2, c2, a1, b1, c1, -⟩ := gI_tab F hRA hd
  have := rim_t (v50_W hd) 1 6
  rw [a1, b1, a6, b6] at this
  have : 0 < t * (⟪x 1, x 5 - x 0⟫ - ⟪x 6, x 5 - x 0⟫) := by rw [this]; nlinarith
  have := pos_of_t_mul ht0 this
  linarith

/-- the pure real inequality (i): `z5 < z2`. -/
theorem v50_i {s t A B al be : ℝ} (hs1 : s < 1) (ht0 : 0 < t) (hst : 1 < s + t) (hA : 0 < A) (hB : 0 < B)
    (hm : s + t - 1 < al * t) (hD : al < (s + t - 1) * be) (hbt : 1 < t * be)
    (hr : (1 - s) * ((s + t - 1) * A) ≤ (1 - t) * B) :
    (1 - s) * (t * al - (s + t - 1)) * A < (t * be - 1) * B := by
  have hm0 : 0 < s + t - 1 := by linarith
  have hs0 : 0 < 1 - s := by linarith
  have hpos : 0 < (1 - s) * ((s + t - 1) * A) := mul_pos hs0 (mul_pos hm0 hA)
  have ht1 : t < 1 := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) hB.le]
  have h1t : 0 < 1 - t := by linarith
  have hu : 0 < t * be - 1 := by linarith
  have hv : 0 < t * al - (s + t - 1) := by linarith
  have key := mul_le_mul_of_nonneg_right hr hu.le
  have idn : (t * be - 1) * (s + t - 1) - (1 - t) * (t * al - (s + t - 1)) =
      t * (((s + t - 1) * be - al) + (t * al - (s + t - 1))) := by ring
  have hq : 0 < (1 - s) * A * (t * (((s + t - 1) * be - al) + (t * al - (s + t - 1)))) :=
    mul_pos (mul_pos hs0 hA) (mul_pos ht0 (add_pos (sub_pos.2 hD) hv))
  have : 0 < (1 - t) * ((t * be - 1) * B - (1 - s) * (t * al - (s + t - 1)) * A) := by
    nlinarith
  exact sub_pos.1 (pos_of_t_mul h1t this)

/-- rim: `z5 < z2` at level 0 (class II). -/
theorem v50_r52 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hs1 : s < 1) (hst : 1 < s + t)
    (hm : s + t - 1 < vmAl x * t) (hD : vmAl x < (s + t - 1) * vmBe x) (hbt : 1 < t * vmBe x)
    (hr : (1 - s) * ((s + t - 1) * vmA x) ≤ (1 - t) * vmB x) :
    ⟪x 5, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫ := by
  obtain ⟨a0, b0, c0, a3, b3, c3, a6, b6, c6, a4, b4, c4, a2, b2, c2, a1, b1, c1, a5, b5, c5⟩ :=
    gI_tab F hRA hd
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have e := rim_t (v50_W hd) 2 5
  rw [a2, b2] at e
  have hi := v50_i hs1 ht0 hst hA hB hm hD hbt hr
  have : 0 < t * (t * (⟪x 2, x 5 - x 0⟫ - ⟪x 5, x 5 - x 0⟫)) := by
    rw [e]
    nlinarith
  exact sub_pos.1 (pos_of_t_mul ht0 (pos_of_t_mul ht0 this))

/-- lex: `z3 < z5`. -/
theorem v50_l35 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (hr : (1 - s) * ((s + t - 1) * vmA x) ≤ (1 - t) * vmB x) :
    LexLt3 (lexZ F LV50 (0 : Fin 3 → ℝ³) 3) (lexZ F LV50 (0 : Fin 3 → ℝ³) 5) := by
  obtain ⟨a0, b0, c0, a3, b3, c3, a6, b6, c6, a4, b4, c4, a2, b2, c2, a1, b1, c1, a5, b5, c5⟩ :=
    gI_tab F hRA hd
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have e := rim_t (v50_W hd) 5 3
  rw [a3, b3] at e
  have e0 := rim_t (t := 1) (a := 0) (b := 0) (c := 1) (W := x 6 - x 4) (by module) 5 3
  have e2 := rim_t (t := 1) (a := 1) (b := 0) (c := 0) (W := x 0 - x 4) (by module) 5 3
  rw [a3, c3] at e0
  rw [a3] at e2
  have hc5 : gIC x 5 = 0 := by
    have : t * gIC x 5 = 0 := c5
    exact (mul_eq_zero.1 this).resolve_left ht0.ne'
  have hm0 : 0 < s + t - 1 := by linarith
  have hq : t * (t * (⟪x 5, x 5 - x 0⟫ - ⟪x 3, x 5 - x 0⟫)) = (1 - t) * vmB x - (1 - s) * ((s + t - 1) * vmA x) := by
    rw [e]
    linear_combination (s - 1) * a5 + b5
  have hge : 0 ≤ ⟪x 5, x 5 - x 0⟫ - ⟪x 3, x 5 - x 0⟫ := by
    by_contra hn; push Not at hn
    nlinarith [mul_pos ht0 ht0, mul_neg_of_pos_of_neg (mul_pos ht0 ht0) hn]
  show LexPos3 _ _ _
  refine j0g_lp3 hge ?_
  intro _
  right
  refine ⟨?_, ?_⟩
  · show ⟪x 5, x 6 - x 4⟫ - ⟪x 3, x 6 - x 4⟫ = 0
    linarith
  · show 0 < ⟪x 5, x 0 - x 4⟫ - ⟪x 3, x 0 - x 4⟫
    have h5 : ⟪x 5, x 0 - x 4⟫ - ⟪x 3, x 0 - x 4⟫ = gIA x 5 := by linarith
    have : t * (⟪x 5, x 0 - x 4⟫ - ⟪x 3, x 0 - x 4⟫) = (s + t - 1) * vmA x := by
      rw [h5]; exact a5
    exact pos_of_t_mul ht0 (by rw [this]; positivity)

/-- V50 class I, general form: no `0 < s`, no `m < al t`. -/
theorem j0g_v50I_gen (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (ht1 : t ≤ 1) (hs1 : s < 1) (hD : vmAl x < (s + t - 1) * vmBe x)
    (hbt : 1 < t * vmBe x) (hf2 : a131nC2 x s < 0) (ha5 : 1 < oblX0 x 5)
    (hr : (1 - s) * ((s + t - 1) * vmA x) ≤ (1 - t) * vmB x) : Gen.LexAny F := by
  have hbg : 1 < vmBe x + vmGa x := by
    have hga := vm_gamma_pos F ⟨hRA.1, hRA.2.1⟩ hRA.2.2 hd
    nlinarith
  exact lexAny_of_cells F LV50 0
    [[[(8, 0, .pos)]], [[(7, 0, .pos)]], [[(2, 1, .neg)]], [[(5, 0, .neg)]]]
    ⟨v50_f8 F hd ht0 hs1, v50_f7 F hRA hd ht0 hs1 hbg, v50_f2 F hRA hd hf2, v50_f5I F ha5⟩
    [[(4, 6, 0, .zero)], [(6, 2, 0, .neg)]]
    ⟨v50_r46 F hRA hd ht0, v50_r62 F hRA hd ht0 hs1 hst hD hbt hr⟩ [] trivial [[(3, 5)]]
    (v50_l35 F hRA hd ht0 hst hr) (by decide)

/-- V50 class II, general form: no `0 < s`, no `t ≤ 1`. -/
theorem j0g_v50II_gen (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (hs1 : s < 1) (hm : s + t - 1 < vmAl x * t) (hD : vmAl x < (s + t - 1) * vmBe x)
    (hbt : 1 < t * vmBe x) (hf2 : a131nC2 x s < 0) (ha5 : oblX0 x 5 = 1)
    (hr : (1 - s) * ((s + t - 1) * vmA x) ≤ (1 - t) * vmB x)
    (hz1 : (1 - s) * (a131Al1 x * vmA x) < a131Be1 x * vmB x) : Gen.LexAny F :=
  lexAny_of_cells F LV50 0
    [[[(8, 0, .pos)]], [[(2, 1, .neg)]], [[(5, 0, .zero)]]]
    ⟨v50_f8 F hd ht0 hs1, v50_f2 F hRA hd hf2, v50_f5II F ha5⟩
    [[(5, 2, 0, .neg)], [(4, 6, 0, .zero)], [(6, 1, 0, .neg)]]
    ⟨v50_r52 F hRA hd ht0 hs1 hst hm hD hbt hr, v50_r46 F hRA hd ht0, v50_r61 F hRA hd ht0 hz1⟩
    [] trivial [[(3, 5)]] (v50_l35 F hRA hd ht0 hst hr) (by decide)


theorem j0g_v50I (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (_hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (ht1 : t ≤ 1) (hs1 : s < 1) (_hm : s + t - 1 < vmAl x * t) (hD : vmAl x < (s + t - 1) * vmBe x)
    (hbt : 1 < t * vmBe x) (hf2 : a131nC2 x s < 0) (ha5 : 1 < oblX0 x 5)
    (hr : (1 - s) * ((s + t - 1) * vmA x) ≤ (1 - t) * vmB x) : Gen.LexAny F :=
  j0g_v50I_gen F hRA hd ht0 hst ht1 hs1 hD hbt hf2 ha5 hr

theorem j0g_v50II (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (_hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (_ht1 : t ≤ 1) (hs1 : s < 1) (hm : s + t - 1 < vmAl x * t) (hD : vmAl x < (s + t - 1) * vmBe x)
    (hbt : 1 < t * vmBe x) (hf2 : a131nC2 x s < 0) (ha5 : oblX0 x 5 = 1)
    (hr : (1 - s) * ((s + t - 1) * vmA x) ≤ (1 - t) * vmB x)
    (hz1 : (1 - s) * (a131Al1 x * vmA x) < a131Be1 x * vmB x) : Gen.LexAny F :=
  j0g_v50II_gen F hRA hd ht0 hst hs1 hm hD hbt hf2 ha5 hr hz1

/-! ### V01Z -/

def LV01 : Fin 3 → Lev := ![.pair 0 1, .pair 0 4, .pair 6 4]

theorem v01_W (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    (1 : ℝ) • (x 0 - x 1) = (1 - a131Al1 x) • (x 0 - x 4) + (-a131Be1 x) • (x 3 - x 4) +
      (-a131Ga1 x) • (x 6 - x 4) := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have sp := vm_span F hc hRA.2.2 hd (x 1 - x 4)
  have e : x 0 - x 1 = (x 0 - x 4) - (x 1 - x 4) := by abel
  rw [one_smul, e]
  conv_lhs => rw [sp]
  change _ - ((a131Al1 x) • _ + (a131Be1 x) • _ + (a131Ga1 x) • _) = _
  module

theorem v01_f8 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < ⟪F.N 8, x 0 - x 1⟫ ∨ ⟪F.N 8, x 0 - x 1⟫ < 0 ∨ ⟪F.N 8, x 0 - x 1⟫ = 0 := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have e := vm_expand F hc hRA.2.2 hd 8 1
  rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e
  have h0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have eA : ⟪x 1 - x 4, x 0 - x 4⟫ / vmA x = a131Al1 x := rfl
  rw [eA] at e
  have key : ⟪F.N 8, x 0 - x 1⟫ = (1 - a131Al1 x) * F.f 8 (x 0) := by
    rw [F.inner_sub]; linarith
  rw [key]
  rcases lt_trichotomy (a131Al1 x) 1 with h | h | h
  · exact Or.inr (Or.inl (mul_neg_of_pos_of_neg (sub_pos.2 h) h0))
  · exact Or.inr (Or.inr (by rw [h]; ring))
  · exact Or.inl (mul_pos_of_neg_of_neg (sub_neg.2 h) h0)

theorem v01_f6 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hst : 1 < s + t)
    (hf6 : vmGa x * (1 - t) * (1 - a131Al1 x) + (s + t - 1) * vmGa x * a131Be1 x +
      a131nC6 x s t * a131Ga1 x < 0) : 0 < ⟪F.N 6, x 0 - x 1⟫ := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hga := vm_gamma_pos F hc hRA.2.2 hd
  have hm0 : 0 < s + t - 1 := by linarith
  have hP : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  have e5 := w_e5 F hd 6
  have e2 := w_e2 F hc hRA.2.2 hd 6
  have e1 := vm_expand F hc hRA.2.2 hd 6 1
  rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at e5
  rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e2
  rw [F.zero 6 3 (by decide)] at e1
  have eA : ⟪x 1 - x 4, x 0 - x 4⟫ / vmA x = a131Al1 x := rfl
  have eB : ⟪x 1 - x 4, x 3 - x 4⟫ / vmB x = a131Be1 x := rfl
  have eC : ⟪x 1 - x 4, x 6 - x 4⟫ / vmC x = a131Ga1 x := rfl
  rw [eA, eB, eC] at e1
  have ha : (s + t - 1) * (F.f 6 (x 0) - F.f 6 (x 4)) = F.f 6 (x 4) * (1 - t) := by
    linear_combination (-1) * e5
  have hc' : vmGa x * (F.f 6 (x 6) - F.f 6 (x 4)) =
      -F.f 6 (x 4) * (1 - vmBe x) - vmAl x * (F.f 6 (x 0) - F.f 6 (x 4)) := by
    linear_combination (-1) * e2
  have key : (s + t - 1) * vmGa x * ⟪F.N 6, x 0 - x 1⟫ =
      F.f 6 (x 4) * (vmGa x * (1 - t) * (1 - a131Al1 x) + (s + t - 1) * vmGa x * a131Be1 x +
        a131nC6 x s t * a131Ga1 x) := by
    rw [F.inner_sub]
    unfold a131nC6
    linear_combination (-((s + t - 1) * vmGa x)) * e1 +
      (vmGa x * (1 - a131Al1 x) + a131Ga1 x * vmAl x) * ha + (-((s + t - 1) * a131Ga1 x)) * hc'
  have : 0 < (s + t - 1) * vmGa x * ⟪F.N 6, x 0 - x 1⟫ := by
    rw [key]; exact mul_pos_of_neg_of_neg hP hf6
  exact (mul_pos_iff_of_pos_left (mul_pos hm0 hga)).1 this

/-- facet 7: the weak sign, in the two alternatives. -/
theorem v01_f7 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbg : 1 < vmBe x + vmGa x)
    (hf7 : (vmBe x + vmGa x - 1) * (a131Al1 x - 1) ≤ vmAl x * (a131Be1 x + a131Ga1 x)) :
    ⟪F.N 7, x 0 - x 1⟫ < 0 ∨ (⟪F.N 7, x 0 - x 1⟫ = 0 ∧ ⟪F.N 7, x 0 - x 4⟫ < 0) := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hal := vm_alpha_pos F hc hRA.2.2 hd
  have hP : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have e2 := w_e2 F hc hRA.2.2 hd 7
  have e1 := vm_expand F hc hRA.2.2 hd 7 1
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at e2
  rw [F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at e1
  have eA : ⟪x 1 - x 4, x 0 - x 4⟫ / vmA x = a131Al1 x := rfl
  have eB : ⟪x 1 - x 4, x 3 - x 4⟫ / vmB x = a131Be1 x := rfl
  have eC : ⟪x 1 - x 4, x 6 - x 4⟫ / vmC x = a131Ga1 x := rfl
  rw [eA, eB, eC] at e1
  have k1 : vmAl x * (F.f 7 (x 0) - F.f 7 (x 4)) = F.f 7 (x 4) * (vmBe x + vmGa x - 1) := by
    linear_combination (-1) * e2
  have ha : F.f 7 (x 0) - F.f 7 (x 4) < 0 := by
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hal.le hn, mul_pos (neg_pos.2 hP) (sub_pos.2 hbg)]
  have key : vmAl x * ⟪F.N 7, x 0 - x 1⟫ = F.f 7 (x 4) *
      (vmAl x * (a131Be1 x + a131Ga1 x) - (vmBe x + vmGa x - 1) * (a131Al1 x - 1)) := by
    rw [F.inner_sub]
    linear_combination (-vmAl x) * e1 + (1 - a131Al1 x) * k1
  rw [F.inner_sub] at key ⊢
  rw [F.inner_sub]
  rcases (sub_nonneg.2 hf7).lt_or_eq with h | h
  · left
    have : vmAl x * (F.f 7 (x 0) - F.f 7 (x 1)) < 0 := by rw [key]; exact mul_neg_of_neg_of_pos hP h
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hal.le hn]
  · right
    refine ⟨?_, ha⟩
    have : vmAl x * (F.f 7 (x 0) - F.f 7 (x 1)) = 0 := by rw [key, ← h]; ring
    exact (mul_eq_zero.1 this).resolve_left hal.ne'

theorem v01_r12 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hz12 : vmA x * a131Al1 x * (1 - a131Al1 x) - vmB x * a131Be1 x ^ 2 - vmC x * a131Ga1 x ^ 2 <
      vmA x * vmAl x * (1 - a131Al1 x) - vmB x * a131Be1 x * vmBe x - vmC x * a131Ga1 x * vmGa x) :
    ⟪x 1, x 0 - x 1⟫ < ⟪x 2, x 0 - x 1⟫ := by
  obtain ⟨a0, b0, c0, a3, b3, c3, a6, b6, c6, a4, b4, c4, a2, b2, c2, a1, b1, c1, -⟩ := gI_tab F hRA hd
  have e := rim_t (v01_W F hRA hd) 1 2
  rw [a2, b2, c2, a1, b1, c1] at e
  rw [one_mul] at e
  nlinarith

theorem v01_r23 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hz23 : vmA x * vmAl x * (1 - a131Al1 x) - vmB x * a131Be1 x * vmBe x - vmC x * a131Ga1 x * vmGa x <
      -(vmB x * a131Be1 x)) :
    ⟪x 2, x 0 - x 1⟫ < ⟪x 3, x 0 - x 1⟫ := by
  obtain ⟨a0, b0, c0, a3, b3, c3, a6, b6, c6, a4, b4, c4, a2, b2, c2, -⟩ := gI_tab F hRA hd
  have e := rim_t (v01_W F hRA hd) 2 3
  rw [a2, b2, c2, a3, b3, c3] at e
  rw [one_mul] at e
  nlinarith

theorem v01_r64 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 6, x 0 - x 1⟫ < ⟪x 4, x 0 - x 1⟫ := by
  obtain ⟨a0, b0, c0, a3, b3, c3, a6, b6, c6, a4, b4, c4, -⟩ := gI_tab F hRA hd
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hr := j0vb_g1pos F hRA hd
  have e := rim_t (v01_W F hRA hd) 6 4
  rw [a6, b6, c6, a4, b4, c4] at e
  rw [one_mul] at e
  nlinarith [mul_pos hr hC]

/-- facet 7 strictly down from the strict `hf7` (no `1 < be + ga`). -/
theorem v01_f7s (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hf7 : (vmBe x + vmGa x - 1) * (a131Al1 x - 1) < vmAl x * (a131Be1 x + a131Ga1 x)) :
    ⟪F.N 7, x 0 - x 1⟫ < 0 := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hal := vm_alpha_pos F hc hRA.2.2 hd
  have hP : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have e2 := w_e2 F hc hRA.2.2 hd 7
  have e1 := vm_expand F hc hRA.2.2 hd 7 1
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at e2
  rw [F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at e1
  have eA : ⟪x 1 - x 4, x 0 - x 4⟫ / vmA x = a131Al1 x := rfl
  have eB : ⟪x 1 - x 4, x 3 - x 4⟫ / vmB x = a131Be1 x := rfl
  have eC : ⟪x 1 - x 4, x 6 - x 4⟫ / vmC x = a131Ga1 x := rfl
  rw [eA, eB, eC] at e1
  have k1 : vmAl x * (F.f 7 (x 0) - F.f 7 (x 4)) = F.f 7 (x 4) * (vmBe x + vmGa x - 1) := by
    linear_combination (-1) * e2
  have key : vmAl x * ⟪F.N 7, x 0 - x 1⟫ = F.f 7 (x 4) *
      (vmAl x * (a131Be1 x + a131Ga1 x) - (vmBe x + vmGa x - 1) * (a131Al1 x - 1)) := by
    rw [F.inner_sub]
    linear_combination (-vmAl x) * e1 + (1 - a131Al1 x) * k1
  have : vmAl x * ⟪F.N 7, x 0 - x 1⟫ < 0 := by
    rw [key]; exact mul_neg_of_neg_of_pos hP (sub_pos.2 hf7)
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg hal.le hn]

/-- **V01Z** with the tie `hf7` (non-strict) closed using `1 < be + ga`. -/
theorem j0g_v01Z (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hst : 1 < s + t)
    (hbg : 1 < vmBe x + vmGa x)
    (hf6 : vmGa x * (1 - t) * (1 - a131Al1 x) + (s + t - 1) * vmGa x * a131Be1 x + a131nC6 x s t * a131Ga1 x < 0)
    (hf7 : (vmBe x + vmGa x - 1) * (a131Al1 x - 1) ≤ vmAl x * (a131Be1 x + a131Ga1 x))
    (hz12 : vmA x * a131Al1 x * (1 - a131Al1 x) - vmB x * a131Be1 x ^ 2 - vmC x * a131Ga1 x ^ 2 <
      vmA x * vmAl x * (1 - a131Al1 x) - vmB x * a131Be1 x * vmBe x - vmC x * a131Ga1 x * vmGa x)
    (hz23 : vmA x * vmAl x * (1 - a131Al1 x) - vmB x * a131Be1 x * vmBe x - vmC x * a131Ga1 x * vmGa x <
      -(vmB x * a131Be1 x)) : Gen.LexAny F :=
  lexAny_of_cells F LV01 0
    [[[(8, 0, .pos)], [(8, 0, .neg)], [(8, 0, .zero)]], [[(6, 0, .pos)]],
      [[(7, 0, .neg)], [(7, 0, .zero), (7, 1, .neg)]]]
    ⟨v01_f8 F hRA hd, v01_f6 F hRA hd hst hf6, v01_f7 F hRA hd hbg hf7⟩
    [[(1, 2, 0, .neg)], [(2, 3, 0, .neg)], [(6, 4, 0, .neg)]]
    ⟨v01_r12 F hRA hd hz12, v01_r23 F hRA hd hz23, v01_r64 F hRA hd⟩ [] trivial [] trivial (by decide)

/-- **V01Z**, strict `hf7`: the stub's statement with `<` in `hf7`, no extra hypothesis. -/
theorem j0g_v01Z_s (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (_hs : 0 < s) (_ht0 : 0 < t) (hst : 1 < s + t)
    (hf6 : vmGa x * (1 - t) * (1 - a131Al1 x) + (s + t - 1) * vmGa x * a131Be1 x + a131nC6 x s t * a131Ga1 x < 0)
    (hf7 : (vmBe x + vmGa x - 1) * (a131Al1 x - 1) < vmAl x * (a131Be1 x + a131Ga1 x))
    (hz12 : vmA x * a131Al1 x * (1 - a131Al1 x) - vmB x * a131Be1 x ^ 2 - vmC x * a131Ga1 x ^ 2 <
      vmA x * vmAl x * (1 - a131Al1 x) - vmB x * a131Be1 x * vmBe x - vmC x * a131Ga1 x * vmGa x)
    (hz23 : vmA x * vmAl x * (1 - a131Al1 x) - vmB x * a131Be1 x * vmBe x - vmC x * a131Ga1 x * vmGa x <
      -(vmB x * a131Be1 x)) : Gen.LexAny F :=
  lexAny_of_cells F LV01 0
    [[[(8, 0, .pos)], [(8, 0, .neg)], [(8, 0, .zero)]], [[(6, 0, .pos)]], [[(7, 0, .neg)]]]
    ⟨v01_f8 F hRA hd, v01_f6 F hRA hd hst hf6, v01_f7s F hRA hd hf7⟩
    [[(1, 2, 0, .neg)], [(2, 3, 0, .neg)], [(6, 4, 0, .neg)]]
    ⟨v01_r12 F hRA hd hz12, v01_r23 F hRA hd hz23, v01_r64 F hRA hd⟩ [] trivial [] trivial (by decide)

/-! ### V03L -/

def LV03 : Fin 3 → Lev := ![.pair 0 3, .pair 0 4, .pair 6 4]

theorem v03_W :
    (1 : ℝ) • (x 0 - x 3) = (1 : ℝ) • (x 0 - x 4) + (-1 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
  module

theorem v03_f5 (F : S0xFac 9 s0x_S24 x) (ha3 : 1 < oblX0 x 3) : 0 < ⟪F.N 5, x 0 - x 3⟫ := by
  have e := fac_eval F 5 3
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
  have h0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  rw [F.inner_sub, e]
  nlinarith [mul_pos_of_neg_of_neg (sub_neg.2 ha3) h0]

theorem v03_r50 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hs1 : s ≤ 1) :
    ⟪x 5, x 0 - x 3⟫ < ⟪x 0, x 0 - x 3⟫ := by
  obtain ⟨a0, b0, c0, a3, b3, c3, a6, b6, c6, a4, b4, c4, a2, b2, c2, a1, b1, c1, a5, b5, c5⟩ :=
    gI_tab F hRA hd
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have e := rim_t (v03_W (x := x)) 0 5
  rw [a0, b0, c0] at e
  rw [one_mul] at e
  have h : ⟪x 0, x 0 - x 3⟫ - ⟪x 5, x 0 - x 3⟫ = vmA x - gIA x 5 + gIB x 5 := by linarith
  have : 0 < t * (⟪x 0, x 0 - x 3⟫ - ⟪x 5, x 0 - x 3⟫) := by
    rw [h, mul_add, mul_sub, a5, b5]
    nlinarith
  have := pos_of_t_mul ht0 this
  linarith

theorem v03_r25 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hk1 : (t * vmAl x - (s + t - 1)) * vmA x < (t * vmBe x - 1) * vmB x) :
    ⟪x 2, x 0 - x 3⟫ < ⟪x 5, x 0 - x 3⟫ := by
  obtain ⟨a0, b0, c0, a3, b3, c3, a6, b6, c6, a4, b4, c4, a2, b2, c2, a1, b1, c1, a5, b5, c5⟩ :=
    gI_tab F hRA hd
  have e := rim_t (v03_W (x := x)) 5 2
  rw [a2, b2, c2] at e
  rw [one_mul] at e
  have : 0 < t * (⟪x 5, x 0 - x 3⟫ - ⟪x 2, x 0 - x 3⟫) := by
    nlinarith
  have := pos_of_t_mul ht0 this
  linarith

theorem v03_l62 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hk2 : vmBe x * vmB x ≤ vmAl x * vmA x) :
    LexLt3 (lexZ F LV03 (0 : Fin 3 → ℝ³) 6) (lexZ F LV03 (0 : Fin 3 → ℝ³) 2) := by
  obtain ⟨a0, b0, c0, a3, b3, c3, a6, b6, c6, a4, b4, c4, a2, b2, c2, -⟩ := gI_tab F hRA hd
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hal := vm_alpha_pos F hc hRA.2.2 hd
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have e := rim_t (v03_W (x := x)) 2 6
  have e1 := rim_t (t := 1) (a := 1) (b := 0) (c := 0) (W := x 0 - x 4) (by module) 2 6
  rw [a2, b2, c2, a6, b6, c6] at e
  rw [a2, a6, one_mul] at e1
  rw [one_mul] at e
  show LexPos3 _ _ _
  refine j0g_lp3 (show (0:ℝ) ≤ ⟪x 2, x 0 - x 3⟫ - ⟪x 6, x 0 - x 3⟫ by linarith) ?_
  intro h0
  left
  show 0 < ⟪x 2, x 0 - x 4⟫ - ⟪x 6, x 0 - x 4⟫
  nlinarith [mul_pos hal hA]

/-- V03L, general form: no `0 < s`, no `1 < s + t`. -/
theorem j0g_v03L_gen (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hs1 : s ≤ 1) (ha3 : 1 < oblX0 x 3)
    (hk1 : (t * vmAl x - (s + t - 1)) * vmA x < (t * vmBe x - 1) * vmB x)
    (hk2 : vmBe x * vmB x ≤ vmAl x * vmA x) : Gen.LexAny F :=
  lexAny_of_cells F LV03 0 [[[(5, 0, .pos)]]] (v03_f5 F ha3)
    [[(5, 0, 0, .neg)], [(2, 5, 0, .neg)]] ⟨v03_r50 F hRA hd ht0 hs1, v03_r25 F hRA hd ht0 hk1⟩
    [] trivial [[(6, 2)]] (v03_l62 F hRA hd hk2) (by decide)

theorem j0g_v03L (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (_hs : 0 < s) (ht0 : 0 < t) (_hst : 1 < s + t)
    (hs1 : s ≤ 1) (ha3 : 1 < oblX0 x 3)
    (hk1 : (t * vmAl x - (s + t - 1)) * vmA x < (t * vmBe x - 1) * vmB x)
    (hk2 : vmBe x * vmB x ≤ vmAl x * vmA x) : Gen.LexAny F :=
  j0g_v03L_gen F hRA hd ht0 hs1 ha3 hk1 hk2

end Minimality.T24.OSpec
