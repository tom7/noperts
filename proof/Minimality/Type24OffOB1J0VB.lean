module

public import Minimality.Type24OffOB1J0Pieces

/-!
# Type24OffOB1J0VB

J0 regime III VB letters (view VBCp = (dual(0,1,1), x0 - x4, x3 - x4), Theorem VB classes; RISK-OFFOB1-1201 J0 REGIME III VB LETTERS: COVERAGE AND GAPS): j0vb_a, j0vb_b, j0vb_d, j0vb_c_x (j0vb_c needs hx: the all-down pattern f0 f1 f2 f5 f6 down leaves only facet 7 up, silhouette triangle 2 3 6, not closable by this view; float example in the j0vbL REPORT), and j0r3_E26mD (view (x6 - x2, x6 - x4, x0 - x4), any F with ga <= 1, E1, E3).  Helpers j0vb_hbt, j0vb_f6f2, j0vb_f6pos, j0vb_g1pos, j0vb_b4pos.  TODO lint: h4, h5 unused in a, b, d; h5 in c_x; hs ht0 hst h4 h5 ht1 in E26mD.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

/-! J0 REGIME III VB LETTERS (2026-12-02, scratch spec; nopert229/notes/RISK-OFFOB1-1201.md, last section "J0 REGIME III VB LETTERS: COVERAGE AND GAPS").
Helper facts j0vb_hbt, j0vb_f6f2, j0vb_f6pos, j0vb_g1pos, j0vb_b4pos are PROVED here (derived); j0vb_a, j0vb_b, j0vb_d, j0vb_c_x, j0r3_E26mD are proved; j0vb_c without hx is NOT provable (all-down pattern, triangle silhouette). -/

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- `1 < t (beta + gamma)` from `Delta < 0` (regime III) and `m <= alpha t` (J0AsmRestIII), `gamma > 0`. -/
theorem j0vb_hbt {s t : ℝ} (hst : 1 < s + t) (ht0 : 0 < t) (hga : 0 < vmGa x) (hD : vmAl x < (s + t - 1) * vmBe x)
    (hm : s + t - 1 ≤ vmAl x * t) : 1 < t * (vmBe x + vmGa x) := by
  have hm0 : 0 < s + t - 1 := by linarith
  have h1 : 1 < t * vmBe x := by
    by_contra hn
    push Not at hn
    have h2 : (s + t - 1) * (t * vmBe x) ≤ (s + t - 1) * 1 := mul_le_mul_of_nonneg_left hn hm0.le
    nlinarith [mul_lt_mul_of_pos_right hD ht0]
  nlinarith [mul_pos ht0 hga]

/-- Identity linking the level-1 forms of facets 6 and 2 at the view VBCp: `(1-s) hf6 = m hf2 + s B (t alpha - m)`. -/
theorem j0vb_f6f2 {s t : ℝ} :
    (1 - s) * (vmC x * (s + t - 1) * vmGa x + vmB x * a131nC6 x s t) =
      (s + t - 1) * (vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s) + s * vmB x * (t * vmAl x - (s + t - 1)) := by
  unfold a131nC6 a131nC2
  ring

/-- Facet 2 up (`hf2 >= 0`) forces facet 6 strictly up (`hf6 > 0`), given `m < alpha t` (the piece fact `j0r3_tilt`). -/
theorem j0vb_f6pos {s t : ℝ} (hs : 0 < s) (hs1 : s < 1) (hst : 1 < s + t) (hB : 0 < vmB x)
    (hm : s + t - 1 < vmAl x * t) (hf2 : 0 ≤ vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s) :
    0 < vmC x * (s + t - 1) * vmGa x + vmB x * a131nC6 x s t := by
  have e := j0vb_f6f2 (x := x) (s := s) (t := t)
  have h1 : 0 < 1 - s := by linarith
  have h2 : 0 < s * vmB x * (t * vmAl x - (s + t - 1)) := mul_pos (mul_pos hs hB) (by nlinarith)
  by_contra hn
  push Not at hn
  have hm0 : 0 ≤ s + t - 1 := by linarith
  nlinarith [mul_nonneg h1.le (neg_nonneg.2 hn), mul_nonneg hm0 hf2]

/-- `r = a131Ga1 > 0` (vertex 1 off the plane `c = 0`): the proof of `vm_gamma_pos` with `v = 1`. -/
theorem j0vb_g1pos (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : 0 < a131Ga1 x := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  have e := vm_expand F hc h3 hd 3 1
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide), F.zero 3 3 (by decide)] at e
  have g1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have g6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have hg : a131Ga1 x = ⟪x 1 - x 4, x 6 - x 4⟫ / vmC x := rfl
  rw [← hg] at e
  by_contra hn
  nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (neg_nonneg.2 g6.le)]

/-- `b4 = oblX2 x 4 > 0` (facet 1: `f1(x4) = b4 f1(x2)`, both negative). -/
theorem j0vb_b4pos (F : S0xFac 9 s0x_S24 x) : 0 < oblX2 x 4 := by
  have g : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
  have g4 : F.f 1 (x 4) < 0 := F.neg 1 4 (by decide)
  have c4 : F.f 1 (x 4) = oblX2 x 4 * F.f 1 (x 2) := by
    have e := fac_eval F 1 4
    rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e
    rw [e]; ring
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg (neg_nonneg.2 hn) (neg_nonneg.2 g.le)]

/-! ## VB infrastructure: view `j0ldL`, `j0ldFr`, facet lex letters, keys -/

theorem vb_sg (F : S0xFac 9 s0x_S24 x) (k : Fin 9) {P : ℝ}
    (hP : P = vmC x * (F.f k (x 3) - F.f k (x 4)) + vmB x * (F.f k (x 6) - F.f k (x 4))) :
    (P < 0 → ⟪F.N k, j0lbV x⟫ < 0) ∧ (P = 0 → ⟪F.N k, j0lbV x⟫ = 0) ∧ (0 < P → 0 < ⟪F.N k, j0lbV x⟫) := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have e := j0lb_vpair F k
  rw [← hP] at e
  have hBC : 0 < vmB x * vmC x := mul_pos hB hC
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_contra hn; push Not at hn; nlinarith [mul_nonneg hn hBC.le]
  · rw [h] at e; exact (mul_eq_zero.1 e).resolve_right hBC.ne'
  · by_contra hn; push Not at hn; nlinarith [mul_nonneg (neg_nonneg.2 hn) hBC.le]

theorem vb_ni (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (a b : Fin 7) :
    ⟪F.N k, x a - x b⟫ = F.f k (x a) - F.f k (x b) := F.inner_sub k a b

theorem vb_up0 (F : S0xFac 9 s0x_S24 x) {k : Fin 9} (h : 0 < ⟪F.N k, j0lbV x⟫) :
    FacLex F j0ldL (j0ldFr x) k true := Or.inl h
theorem vb_up1 (F : S0xFac 9 s0x_S24 x) {k : Fin 9} (h0 : ⟪F.N k, j0lbV x⟫ = 0)
    (h1 : 0 < ⟪F.N k, x 0 - x 4⟫) : FacLex F j0ldL (j0ldFr x) k true := Or.inr ⟨h0, Or.inl h1⟩
theorem vb_up2 (F : S0xFac 9 s0x_S24 x) {k : Fin 9} (h0 : ⟪F.N k, j0lbV x⟫ = 0)
    (h1 : ⟪F.N k, x 0 - x 4⟫ = 0) (h2 : 0 < ⟪F.N k, x 3 - x 4⟫) : FacLex F j0ldL (j0ldFr x) k true :=
  Or.inr ⟨h0, Or.inr ⟨h1, h2⟩⟩
theorem vb_dn0 (F : S0xFac 9 s0x_S24 x) {k : Fin 9} (h : ⟪F.N k, j0lbV x⟫ < 0) :
    FacLex F j0ldL (j0ldFr x) k false := neg_pos.2 h |> Or.inl
theorem vb_dn1 (F : S0xFac 9 s0x_S24 x) {k : Fin 9} (h0 : ⟪F.N k, j0lbV x⟫ = 0)
    (h1 : ⟪F.N k, x 0 - x 4⟫ < 0) : FacLex F j0ldL (j0ldFr x) k false :=
  Or.inr ⟨by show -⟪F.N k, j0lbV x⟫ = 0; rw [h0, neg_zero], Or.inl (neg_pos.2 h1)⟩
theorem vb_dn2 (F : S0xFac 9 s0x_S24 x) {k : Fin 9} (h0 : ⟪F.N k, j0lbV x⟫ = 0)
    (h1 : ⟪F.N k, x 0 - x 4⟫ = 0) (h2 : ⟪F.N k, x 3 - x 4⟫ < 0) : FacLex F j0ldL (j0ldFr x) k false :=
  Or.inr ⟨by show -⟪F.N k, j0lbV x⟫ = 0; rw [h0, neg_zero],
    Or.inr ⟨by show -⟪F.N k, x 0 - x 4⟫ = 0; rw [h1, neg_zero], neg_pos.2 h2⟩⟩

/-- Fixed facets: `f3`, `f4` down, `f7` up, `f8` edge-on at level 0 (the other levels come from membership). -/
theorem vb_fixed (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 3, j0lbV x⟫ < 0 ∧ ⟪F.N 4, j0lbV x⟫ < 0 ∧ 0 < ⟪F.N 7, j0lbV x⟫ ∧ ⟪F.N 8, j0lbV x⟫ = 0 := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  refine ⟨?_, ?_, ?_, ?_⟩
  · have g : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
    apply j0lb_vneg F
    rw [F.zero 3 3 (by decide), F.zero 3 4 (by decide)]
    nlinarith [mul_pos hB (neg_pos.2 g)]
  · have g : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
    apply j0lb_vneg F
    rw [F.zero 4 6 (by decide), F.zero 4 4 (by decide)]
    nlinarith [mul_pos hC (neg_pos.2 g)]
  · have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
    apply j0lb_vpos F
    rw [F.zero 7 3 (by decide), F.zero 7 6 (by decide)]
    nlinarith [mul_pos hB (neg_pos.2 f4), mul_pos hC (neg_pos.2 f4)]
  · have e := j0lb_vpair F 8
    rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e
    have : ⟪F.N 8, j0lbV x⟫ * (vmB x * vmC x) = 0 := by rw [e]; ring
    exact (mul_eq_zero.1 this).resolve_right (mul_pos hB hC).ne'

/-! ### Facet 0 -/
theorem vb_P0 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    vmC x * (F.f 0 (x 3) - F.f 0 (x 4)) + vmB x * (F.f 0 (x 6) - F.f 0 (x 4)) =
      F.f 0 (x 6) * (vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) - (oblX6 x 4 - 1) * vmB x) := by
  have c4 : F.f 0 (x 4) = oblX6 x 4 * F.f 0 (x 6) := by
    have e := fac_eval F 0 4
    rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e; rw [e]; ring
  have c5 : F.f 0 (x 5) = oblX6 x 5 * F.f 0 (x 6) := by
    have e := fac_eval F 0 5
    rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e; rw [e]; ring
  have e5 := w_e5 F hd 0
  rw [F.zero 0 0 (by decide), c4, c5] at e5
  have hB' : F.f 0 (x 3) - F.f 0 (x 4) = F.f 0 (x 6) * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) := by
    rw [c4]; linear_combination (-1) * e5
  rw [c4] at hB' ⊢
  linear_combination vmC x * hB'

theorem vb_L0u (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h : vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) ≤ (oblX6 x 4 - 1) * vmB x) :
    FacLex F j0ldL (j0ldFr x) 0 true := by
  have g : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have sg := vb_sg F 0 (vb_P0 F hd).symm
  rcases h.lt_or_eq with h | h
  · exact vb_up0 F (sg.2.2 (mul_pos_of_neg_of_neg g (by linarith)))
  · refine vb_up1 F (sg.2.1 (by rw [h]; ring)) ?_
    rw [vb_ni, F.zero 0 0 (by decide)]
    have c4 : F.f 0 (x 4) = oblX6 x 4 * F.f 0 (x 6) := by
      have e := fac_eval F 0 4
      rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e; rw [e]; ring
    rw [c4]; nlinarith [lac_c4pos F]

theorem vb_L0d (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h : (oblX6 x 4 - 1) * vmB x < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4)) :
    FacLex F j0ldL (j0ldFr x) 0 false := by
  have g : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have sg := vb_sg F 0 (vb_P0 F hd).symm
  exact vb_dn0 F (sg.1 (mul_neg_of_neg_of_pos g (by linarith)))

/-! ### Facet 1 -/
theorem vb_P1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    vmC x * (F.f 1 (x 3) - F.f 1 (x 4)) + vmB x * (F.f 1 (x 6) - F.f 1 (x 4)) =
      F.f 1 (x 2) * (vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) - oblX2 x 4 * vmB x) := by
  have c4 : F.f 1 (x 4) = oblX2 x 4 * F.f 1 (x 2) := by
    have e := fac_eval F 1 4
    rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e; rw [e]; ring
  have c5 : F.f 1 (x 5) = oblX2 x 5 * F.f 1 (x 2) := by
    have e := fac_eval F 1 5
    rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e; rw [e]; ring
  have e5 := w_e5 F hd 1
  rw [F.zero 1 0 (by decide), c4, c5] at e5
  have hB' : F.f 1 (x 3) - F.f 1 (x 4) = F.f 1 (x 2) * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) := by
    rw [c4]; linear_combination (-1) * e5
  rw [F.zero 1 6 (by decide)]
  rw [c4] at hB' ⊢
  linear_combination vmC x * hB'

theorem vb_L1u (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h : vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) ≤ oblX2 x 4 * vmB x) :
    FacLex F j0ldL (j0ldFr x) 1 true := by
  have g : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
  have sg := vb_sg F 1 (vb_P1 F hd).symm
  rcases h.lt_or_eq with h | h
  · exact vb_up0 F (sg.2.2 (mul_pos_of_neg_of_neg g (by linarith)))
  · refine vb_up1 F (sg.2.1 (by rw [h]; ring)) ?_
    rw [vb_ni, F.zero 1 0 (by decide)]
    linarith [F.neg 1 4 (by decide : (4 : Fin 7) ∉ s0x_S24 1)]

theorem vb_L1d (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h : oblX2 x 4 * vmB x < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4)) :
    FacLex F j0ldL (j0ldFr x) 1 false := by
  have g : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
  have sg := vb_sg F 1 (vb_P1 F hd).symm
  exact vb_dn0 F (sg.1 (mul_neg_of_neg_of_pos g (by linarith)))

/-! ### Facet 5 -/
theorem vb_P5 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    vmC x * (F.f 5 (x 3) - F.f 5 (x 4)) + vmB x * (F.f 5 (x 6) - F.f 5 (x 4)) =
      F.f 5 (x 0) * (vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) - oblX0 x 4 * vmB x) := by
  have c4 : F.f 5 (x 4) = oblX0 x 4 * F.f 5 (x 0) := by
    have e := fac_eval F 5 4
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e; rw [e]; ring
  have c5 : F.f 5 (x 5) = oblX0 x 5 * F.f 5 (x 0) := by
    have e := fac_eval F 5 5
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e; rw [e]; ring
  have e5 := w_e5 F hd 5
  rw [c4, c5] at e5
  have hB' : F.f 5 (x 3) - F.f 5 (x 4) =
      F.f 5 (x 0) * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) := by
    rw [c4]; linear_combination (-1) * e5
  rw [F.zero 5 6 (by decide)]
  rw [c4] at hB' ⊢
  linear_combination vmC x * hB'

theorem vb_L5u (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h : vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) < oblX0 x 4 * vmB x ∨
      (vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) = oblX0 x 4 * vmB x ∧ 1 < oblX0 x 4)) :
    FacLex F j0ldL (j0ldFr x) 5 true := by
  have g : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have sg := vb_sg F 5 (vb_P5 F hd).symm
  rcases h with h | ⟨h, h4⟩
  · exact vb_up0 F (sg.2.2 (mul_pos_of_neg_of_neg g (by linarith)))
  · refine vb_up1 F (sg.2.1 (by rw [h]; ring)) ?_
    have c4 : F.f 5 (x 4) = oblX0 x 4 * F.f 5 (x 0) := by
      have e := fac_eval F 5 4
      rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e; rw [e]; ring
    rw [vb_ni, c4]; nlinarith

theorem vb_L5d (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h : oblX0 x 4 * vmB x < vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1))) :
    FacLex F j0ldL (j0ldFr x) 5 false := by
  have g : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have sg := vb_sg F 5 (vb_P5 F hd).symm
  exact vb_dn0 F (sg.1 (mul_neg_of_neg_of_pos g (by linarith)))

/-- Tie `ha5 = 0` with `a4 = 1`: level 3 decides, facet 5 is down. -/
theorem vb_L5dt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h : vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) = oblX0 x 4 * vmB x)
    (h4 : oblX0 x 4 = 1) : FacLex F j0ldL (j0ldFr x) 5 false := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have g : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have sg := vb_sg F 5 (vb_P5 F hd).symm
  have c4 : F.f 5 (x 4) = oblX0 x 4 * F.f 5 (x 0) := by
    have e := fac_eval F 5 4
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e; rw [e]; ring
  have c5 : F.f 5 (x 5) = oblX0 x 5 * F.f 5 (x 0) := by
    have e := fac_eval F 5 5
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e; rw [e]; ring
  have e5 := w_e5 F hd 5
  rw [c4, c5] at e5
  have hB' : F.f 5 (x 3) - F.f 5 (x 4) =
      F.f 5 (x 0) * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) := by
    rw [c4]; linear_combination (-1) * e5
  refine vb_dn2 F (sg.2.1 (by rw [h]; ring)) ?_ ?_
  · rw [vb_ni, c4, h4]; ring
  · rw [vb_ni, hB']
    have hq : 0 < vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) := by rw [h, h4]; linarith
    have hq' : 0 < (s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := pos_of_mul_pos_right hq hC.le
    nlinarith

/-- Facet 5 trichotomy (needs `1 ≤ a4`). -/
theorem vb_L5 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h4 : 1 ≤ oblX0 x 4) :
    FacLex F j0ldL (j0ldFr x) 5 true ∨ FacLex F j0ldL (j0ldFr x) 5 false := by
  rcases lt_trichotomy (vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1))) (oblX0 x 4 * vmB x) with h | h | h
  · exact Or.inl (vb_L5u F hd (Or.inl h))
  · rcases h4.lt_or_eq with h4 | h4
    · exact Or.inl (vb_L5u F hd (Or.inr ⟨h, h4⟩))
    · exact Or.inr (vb_L5dt F hd h h4.symm)
  · exact Or.inr (vb_L5d F hd h)

/-! ### Facet 2 -/
theorem vb_K2 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    vmGa x * (vmC x * (F.f 2 (x 3) - F.f 2 (x 4)) + vmB x * (F.f 2 (x 6) - F.f 2 (x 4))) =
      (-F.f 2 (x 4)) * (vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s) := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  have e5 := w_e5 F hd 2
  have e2 := w_e2 F hc h3 hd 2
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide)] at e5
  rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide)] at e2
  have hB' : F.f 2 (x 3) - F.f 2 (x 4) = (1 - s) * (-F.f 2 (x 4)) := by linarith
  have hh : vmGa x * (F.f 2 (x 6) - F.f 2 (x 4)) = (-F.f 2 (x 4)) * a131nC2 x s := by
    unfold a131nC2
    linear_combination (-1) * e2 - vmBe x * hB'
  linear_combination vmC x * vmGa x * hB' + vmB x * hh

theorem vb_L2u (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h : 0 ≤ vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s) : FacLex F j0ldL (j0ldFr x) 2 true := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hga := vm_gamma_pos F ⟨h1, h2⟩ h3 hd
  have f4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have key := vb_K2 F ⟨h1, h2, h3⟩ hd
  have sg := vb_sg F 2 rfl
  rcases h.lt_or_eq with h | h
  · refine vb_up0 F (sg.2.2 ?_)
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hga.le (neg_nonneg.2 hn), mul_pos (neg_pos.2 f4) h]
  · refine vb_up1 F (sg.2.1 ?_) ?_
    · rw [← h] at key
      have : vmGa x * (vmC x * (F.f 2 (x 3) - F.f 2 (x 4)) + vmB x * (F.f 2 (x 6) - F.f 2 (x 4))) = 0 := by
        rw [key]; ring
      exact (mul_eq_zero.1 this).resolve_left hga.ne'
    · rw [vb_ni, F.zero 2 0 (by decide)]; linarith

theorem vb_L2d (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h : vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s < 0) : FacLex F j0ldL (j0ldFr x) 2 false := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hga := vm_gamma_pos F ⟨h1, h2⟩ h3 hd
  have f4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have key := vb_K2 F ⟨h1, h2, h3⟩ hd
  have sg := vb_sg F 2 rfl
  refine vb_dn0 F (sg.1 ?_)
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg hga.le hn, mul_pos (neg_pos.2 f4) (neg_pos.2 h)]

/-! ### Facet 6 -/
theorem vb_K6 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    (s + t - 1) * vmGa x * (vmC x * (F.f 6 (x 3) - F.f 6 (x 4)) + vmB x * (F.f 6 (x 6) - F.f 6 (x 4))) =
      (-F.f 6 (x 4)) * (vmC x * (s + t - 1) * vmGa x + vmB x * a131nC6 x s t) := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  have e5 := w_e5 F hd 6
  have e2 := w_e2 F hc h3 hd 6
  rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at e5
  rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e2
  have hn := j0lb_f6nC (P := -F.f 6 (x 4)) (α := vmAl x) (β := vmBe x) (γ := vmGa x) (s := s) (t := t)
    (nA := F.f 6 (x 0) - F.f 6 (x 4)) (nC := F.f 6 (x 6) - F.f 6 (x 4))
    (by linear_combination e5) (by linear_combination e2)
  rw [F.zero 6 3 (by decide)]
  unfold a131nC6
  linear_combination vmB x * hn

theorem vb_L6pos (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1)
    (h : 0 < vmC x * (s + t - 1) * vmGa x + vmB x * a131nC6 x s t) :
    FacLex F j0ldL (j0ldFr x) 6 true := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hga := vm_gamma_pos F ⟨h1, h2⟩ h3 hd
  have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  have key := vb_K6 F ⟨h1, h2, h3⟩ hd
  have sg := vb_sg F 6 rfl
  refine vb_up0 F (sg.2.2 ?_)
  have hmg : 0 < (s + t - 1) * vmGa x := mul_pos hm hga
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg hmg.le (neg_nonneg.2 hn), mul_pos (neg_pos.2 f4) h]

theorem vb_L6 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1) (ht1 : t ≤ 1) :
    FacLex F j0ldL (j0ldFr x) 6 true ∨ FacLex F j0ldL (j0ldFr x) 6 false := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hga := vm_gamma_pos F ⟨h1, h2⟩ h3 hd
  have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  have key := vb_K6 F ⟨h1, h2, h3⟩ hd
  have sg := vb_sg F 6 rfl
  have hmg : 0 < (s + t - 1) * vmGa x := mul_pos hm hga
  rcases lt_trichotomy (vmC x * (s + t - 1) * vmGa x + vmB x * a131nC6 x s t) 0 with h | h | h
  · right
    refine vb_dn0 F (sg.1 ?_)
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hmg.le hn, mul_pos (neg_pos.2 f4) (neg_pos.2 h)]
  · have h0 : ⟪F.N 6, j0lbV x⟫ = 0 := by
      refine sg.2.1 ?_
      rw [h] at key
      have : (s + t - 1) * vmGa x * (vmC x * (F.f 6 (x 3) - F.f 6 (x 4)) + vmB x * (F.f 6 (x 6) - F.f 6 (x 4))) = 0 := by
        rw [key]; ring
      exact (mul_eq_zero.1 this).resolve_left hmg.ne'
    have e5 := w_e5 F hd 6
    rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at e5
    have hnA : (s + t - 1) * (F.f 6 (x 0) - F.f 6 (x 4)) = (t - 1) * (-F.f 6 (x 4)) := by linarith
    rcases ht1.lt_or_eq with ht | ht
    · right
      refine vb_dn1 F h0 ?_
      rw [vb_ni]
      by_contra hn; push Not at hn
      nlinarith [mul_nonneg hm.le hn, mul_pos (sub_pos.2 ht) (neg_pos.2 f4)]
    · left
      subst ht
      refine vb_up2 F h0 ?_ ?_
      · rw [vb_ni]
        have : (s + 1 - 1) * (F.f 6 (x 0) - F.f 6 (x 4)) = 0 := by linarith
        rcases mul_eq_zero.1 this with h' | h'
        · exfalso; linarith
        · exact h'
      · rw [vb_ni, F.zero 6 3 (by decide)]; linarith
  · exact Or.inl (vb_L6pos F ⟨h1, h2, h3⟩ hd hm h)


/-- Tie `hf6 = 0` with `t = 1`: facet 6 is lex-up (level 3). -/
theorem vb_L6t2 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1)
    (h : vmC x * (s + t - 1) * vmGa x + vmB x * a131nC6 x s t = 0) (ht : t = 1) :
    FacLex F j0ldL (j0ldFr x) 6 true := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hga := vm_gamma_pos F ⟨h1, h2⟩ h3 hd
  have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  have key := vb_K6 F ⟨h1, h2, h3⟩ hd
  have sg := vb_sg F 6 rfl
  have hmg : 0 < (s + t - 1) * vmGa x := mul_pos hm hga
  have h0 : ⟪F.N 6, j0lbV x⟫ = 0 := by
    refine sg.2.1 ?_
    rw [h] at key
    have : (s + t - 1) * vmGa x * (vmC x * (F.f 6 (x 3) - F.f 6 (x 4)) + vmB x * (F.f 6 (x 6) - F.f 6 (x 4))) = 0 := by
      rw [key]; ring
    exact (mul_eq_zero.1 this).resolve_left hmg.ne'
  have e5 := w_e5 F hd 6
  rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at e5
  subst ht
  refine vb_up2 F h0 ?_ ?_
  · rw [vb_ni]
    have : (s + 1 - 1) * (F.f 6 (x 0) - F.f 6 (x 4)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exfalso; linarith
    · exact h'
  · rw [vb_ni, F.zero 6 3 (by decide)]; linarith

theorem vb_not_both (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    FacLex F j0ldL (j0ldFr x) k true → FacLex F j0ldL (j0ldFr x) k false → False := by
  intro h1 h2
  change LexPos3 ⟪F.N k, j0lbV x⟫ ⟪F.N k, x 0 - x 4⟫ ⟪F.N k, x 3 - x 4⟫ at h1
  change LexPos3 (-⟪F.N k, j0lbV x⟫) (-⟪F.N k, x 0 - x 4⟫) (-⟪F.N k, x 3 - x 4⟫) at h2
  unfold LexPos3 at h1 h2
  rcases h1 with h1 | ⟨h1, h1' | ⟨h1', h1''⟩⟩ <;> rcases h2 with h2 | ⟨h2, h2' | ⟨h2', h2''⟩⟩ <;> linarith

/-! ### Keys -/
noncomputable def vz (F : S0xFac 9 s0x_S24 x) (v : Fin 7) : ℝ × ℝ × ℝ := lexZ F j0ldL (j0ldFr x) v

theorem vb_lt1 (F : S0xFac 9 s0x_S24 x) {v w : Fin 7}
    (h : ⟪x v - x 4, j0lbV x⟫ < ⟪x w - x 4, j0lbV x⟫) : LexLt3 (vz F v) (vz F w) := by
  show LexLt3 (⟪x v, j0lbV x⟫, ⟪x v, x 0 - x 4⟫, ⟪x v, x 3 - x 4⟫) (⟪x w, j0lbV x⟫, ⟪x w, x 0 - x 4⟫, ⟪x w, x 3 - x 4⟫)
  unfold LexLt3 LexPos3
  dsimp only
  left
  rw [inner_sub_left, inner_sub_left] at h
  linarith

def vblr : List (List (Fin 7 × Fin 7)) :=
  [[(6, 3)], [(3, 5)], [(3, 2)], [(6, 2)], [(5, 2)], [(0, 1)], [(0, 6)], [(0, 3)], [(0, 5)], [(0, 2)]]
def vblrb : List (List (Fin 7 × Fin 7)) :=
  [[(6, 3)], [(3, 5)], [(3, 2)], [(6, 2)], [(5, 2)], [(0, 1)], [(0, 6)], [(0, 3)], [(0, 5)], [(0, 2)], [(1, 6)]]
def vbff : List FacFact := [(3, 0, .neg), (4, 0, .neg), (7, 0, .pos), (8, 0, .zero)]

theorem vb_ips (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 3 - x 4, j0lbV x⟫ = 1 ∧ ⟪x 6 - x 4, j0lbV x⟫ = 1 ∧ ⟪x 2 - x 4, j0lbV x⟫ = vmBe x + vmGa x ∧
    ⟪x 0 - x 4, j0lbV x⟫ = 0 ∧ t * ⟪x 5 - x 4, j0lbV x⟫ = 1 ∧
    ⟪x 1 - x 4, j0lbV x⟫ = a131Be1 x + a131Ga1 x := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hd
  have hBB : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
  have hC' : ⟪x 6 - x 4, x 6 - x 4⟫ = vmC x := rfl
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have v3 : ⟪x 3 - x 4, j0lbV x⟫ = 1 := by
    unfold j0lbV; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hBB, hBC]; field_simp; ring
  have v0 : ⟪x 0 - x 4, j0lbV x⟫ = 0 := by
    unfold j0lbV; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h3, hAC]; ring
  refine ⟨v3, ?_, ?_, v0, ?_, ?_⟩
  · unfold j0lbV; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hCB, hC']; field_simp; ring
  · unfold j0lbV; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have e1 : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x := by unfold vmBe; field_simp
    have e2 : ⟪x 2 - x 4, x 6 - x 4⟫ = vmGa x * vmC x := by unfold vmGa; field_simp
    rw [e1, e2]; field_simp
  · have e := congrArg (fun w => ⟪w, j0lbV x⟫) (w_t5 hd)
    simp only [inner_add_left, real_inner_smul_left] at e
    rw [v3, v0] at e; linarith
  · unfold j0lbV; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have e1 : ⟪x 1 - x 4, x 3 - x 4⟫ = a131Be1 x * vmB x := by unfold a131Be1; field_simp
    have e2 : ⟪x 1 - x 4, x 6 - x 4⟫ = a131Ga1 x * vmC x := by unfold a131Ga1; field_simp
    rw [e1, e2]; field_simp

theorem vb_keys (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (ht1 : t ≤ 1) (hbt : 1 < t * (vmBe x + vmGa x)) :
    LexRimFacts F j0ldL (j0ldFr x) vblr := by
  obtain ⟨l63, l35, l62⟩ := j0ld_vlex F hRA hd hs ht0 hst ht1
  obtain ⟨v3, v6, v2, v0, v5, v1⟩ := vb_ips F hRA hd
  have hbg := j0ld_bg F hRA hd hs ht0 hst ht1
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hq := lac_b1pos F hc hRA.2.2 hd
  have hr := j0vb_g1pos F hRA hd
  have z5 : 0 < ⟪x 5 - x 4, j0lbV x⟫ := by
    by_contra hn; push Not at hn; nlinarith [mul_nonneg ht0.le (neg_nonneg.2 hn)]
  have z52 : ⟪x 5 - x 4, j0lbV x⟫ < vmBe x + vmGa x := by
    by_contra hn; push Not at hn; nlinarith [mul_nonneg ht0.le (sub_nonneg.2 hn)]
  refine ⟨l63, l35, vb_lt1 F (v := 3) (w := 2) (by rw [v3, v2]; exact hbg), l62, vb_lt1 F (v := 5) (w := 2) (by rw [v2]; exact z52), vb_lt1 F (v := 0) (w := 1) (by rw [v0, v1]; linarith),
    vb_lt1 F (v := 0) (w := 6) (by rw [v0, v6]; norm_num), vb_lt1 F (v := 0) (w := 3) (by rw [v0, v3]; norm_num), vb_lt1 F (v := 0) (w := 5) (by rw [v0]; exact z5),
    vb_lt1 F (v := 0) (w := 2) (by rw [v0, v2]; linarith)⟩

theorem vb_keysb (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (ht1 : t ≤ 1) (hbt : 1 < t * (vmBe x + vmGa x)) (hz : a131Be1 x + a131Ga1 x < 1) :
    LexRimFacts F j0ldL (j0ldFr x) vblrb := by
  have K := vb_keys F hRA hd hs ht0 hst ht1 hbt
  obtain ⟨v3, v6, v2, v0, v5, v1⟩ := vb_ips F hRA hd
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := K
  exact ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, vb_lt1 F (v := 1) (w := 6) (by rw [v1, v6]; exact hz)⟩

/-! ### Patterns -/
def vbc_a1 : ZMod 4 → Fin 7 := ![0, 6, 3, 5]
theorem vbp_a1 (F : S0xFac 9 s0x_S24 x)
    (hFix : ⟪F.N 3, j0lbV x⟫ < 0 ∧ ⟪F.N 4, j0lbV x⟫ < 0 ∧ 0 < ⟪F.N 7, j0lbV x⟫ ∧ ⟪F.N 8, j0lbV x⟫ = 0)
    (hK : LexRimFacts F j0ldL (j0ldFr x) vblr) (h0 : FacLex F j0ldL (j0ldFr x) 0 true) (h1 : FacLex F j0ldL (j0ldFr x) 1 true) (h2 : FacLex F j0ldL (j0ldFr x) 2 true) (h5 : FacLex F j0ldL (j0ldFr x) 5 true) (h6 : FacLex F j0ldL (j0ldFr x) 6 true) : Gen.LexAny F :=
  lexAny_of_view F j0ldL (j0ldFr x) vbc_a1 ({0,1,2,5,6,7} : Finset (Fin 9)) ({3,4,8} : Finset (Fin 9))
    vbff hFix [] trivial [(0, true), (1, true), (2, true), (5, true), (6, true)] ⟨h0, h1, h2, h5, h6⟩ vblr hK (by decide)

def vbc_a2 : ZMod 5 → Fin 7 := ![0, 2, 5, 3, 6]
theorem vbp_a2 (F : S0xFac 9 s0x_S24 x)
    (hFix : ⟪F.N 3, j0lbV x⟫ < 0 ∧ ⟪F.N 4, j0lbV x⟫ < 0 ∧ 0 < ⟪F.N 7, j0lbV x⟫ ∧ ⟪F.N 8, j0lbV x⟫ = 0)
    (hK : LexRimFacts F j0ldL (j0ldFr x) vblr) (h0 : FacLex F j0ldL (j0ldFr x) 0 true) (h1 : FacLex F j0ldL (j0ldFr x) 1 true) (h2 : FacLex F j0ldL (j0ldFr x) 2 false) (h5 : FacLex F j0ldL (j0ldFr x) 5 true) (h6 : FacLex F j0ldL (j0ldFr x) 6 true) : Gen.LexAny F :=
  lexAny_of_view F j0ldL (j0ldFr x) vbc_a2 ({0,1,5,6,7} : Finset (Fin 9)) ({2,3,4,8} : Finset (Fin 9))
    vbff hFix [] trivial [(0, true), (1, true), (2, false), (5, true), (6, true)] ⟨h0, h1, h2, h5, h6⟩ vblr hK (by decide)

def vbc_a3 : ZMod 4 → Fin 7 := ![0, 2, 3, 6]
theorem vbp_a3 (F : S0xFac 9 s0x_S24 x)
    (hFix : ⟪F.N 3, j0lbV x⟫ < 0 ∧ ⟪F.N 4, j0lbV x⟫ < 0 ∧ 0 < ⟪F.N 7, j0lbV x⟫ ∧ ⟪F.N 8, j0lbV x⟫ = 0)
    (hK : LexRimFacts F j0ldL (j0ldFr x) vblr) (h0 : FacLex F j0ldL (j0ldFr x) 0 true) (h1 : FacLex F j0ldL (j0ldFr x) 1 true) (h2 : FacLex F j0ldL (j0ldFr x) 2 false) (h5 : FacLex F j0ldL (j0ldFr x) 5 true) (h6 : FacLex F j0ldL (j0ldFr x) 6 false) : Gen.LexAny F :=
  lexAny_of_view F j0ldL (j0ldFr x) vbc_a3 ({0,1,5,7} : Finset (Fin 9)) ({2,3,4,6,8} : Finset (Fin 9))
    vbff hFix [] trivial [(0, true), (1, true), (2, false), (5, true), (6, false)] ⟨h0, h1, h2, h5, h6⟩ vblr hK (by decide)

def vbc_b1 : ZMod 6 → Fin 7 := ![0, 1, 6, 3, 5, 2]
theorem vbp_b1 (F : S0xFac 9 s0x_S24 x)
    (hFix : ⟪F.N 3, j0lbV x⟫ < 0 ∧ ⟪F.N 4, j0lbV x⟫ < 0 ∧ 0 < ⟪F.N 7, j0lbV x⟫ ∧ ⟪F.N 8, j0lbV x⟫ = 0)
    (hK : LexRimFacts F j0ldL (j0ldFr x) vblrb) (h0 : FacLex F j0ldL (j0ldFr x) 0 true) (h1 : FacLex F j0ldL (j0ldFr x) 1 false) (h2 : FacLex F j0ldL (j0ldFr x) 2 false) (h5 : FacLex F j0ldL (j0ldFr x) 5 true) (h6 : FacLex F j0ldL (j0ldFr x) 6 true) : Gen.LexAny F :=
  lexAny_of_view F j0ldL (j0ldFr x) vbc_b1 ({0,5,6,7} : Finset (Fin 9)) ({1,2,3,4,8} : Finset (Fin 9))
    vbff hFix [] trivial [(0, true), (1, false), (2, false), (5, true), (6, true)] ⟨h0, h1, h2, h5, h6⟩ vblrb hK (by decide)

def vbc_b2 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 2]
theorem vbp_b2 (F : S0xFac 9 s0x_S24 x)
    (hFix : ⟪F.N 3, j0lbV x⟫ < 0 ∧ ⟪F.N 4, j0lbV x⟫ < 0 ∧ 0 < ⟪F.N 7, j0lbV x⟫ ∧ ⟪F.N 8, j0lbV x⟫ = 0)
    (hK : LexRimFacts F j0ldL (j0ldFr x) vblrb) (h0 : FacLex F j0ldL (j0ldFr x) 0 true) (h1 : FacLex F j0ldL (j0ldFr x) 1 false) (h2 : FacLex F j0ldL (j0ldFr x) 2 false) (h5 : FacLex F j0ldL (j0ldFr x) 5 true) (h6 : FacLex F j0ldL (j0ldFr x) 6 false) : Gen.LexAny F :=
  lexAny_of_view F j0ldL (j0ldFr x) vbc_b2 ({0,5,7} : Finset (Fin 9)) ({1,2,3,4,6,8} : Finset (Fin 9))
    vbff hFix [] trivial [(0, true), (1, false), (2, false), (5, true), (6, false)] ⟨h0, h1, h2, h5, h6⟩ vblrb hK (by decide)

def vbc_b3 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
theorem vbp_b3 (F : S0xFac 9 s0x_S24 x)
    (hFix : ⟪F.N 3, j0lbV x⟫ < 0 ∧ ⟪F.N 4, j0lbV x⟫ < 0 ∧ 0 < ⟪F.N 7, j0lbV x⟫ ∧ ⟪F.N 8, j0lbV x⟫ = 0)
    (hK : LexRimFacts F j0ldL (j0ldFr x) vblrb) (h0 : FacLex F j0ldL (j0ldFr x) 0 true) (h1 : FacLex F j0ldL (j0ldFr x) 1 false) (h2 : FacLex F j0ldL (j0ldFr x) 2 true) (h5 : FacLex F j0ldL (j0ldFr x) 5 true) (h6 : FacLex F j0ldL (j0ldFr x) 6 true) : Gen.LexAny F :=
  lexAny_of_view F j0ldL (j0ldFr x) vbc_b3 ({0,2,5,6,7} : Finset (Fin 9)) ({1,3,4,8} : Finset (Fin 9))
    vbff hFix [] trivial [(0, true), (1, false), (2, true), (5, true), (6, true)] ⟨h0, h1, h2, h5, h6⟩ vblrb hK (by decide)

def vbc_c1 : ZMod 5 → Fin 7 := ![1, 2, 5, 3, 6]
theorem vbp_c1 (F : S0xFac 9 s0x_S24 x)
    (hFix : ⟪F.N 3, j0lbV x⟫ < 0 ∧ ⟪F.N 4, j0lbV x⟫ < 0 ∧ 0 < ⟪F.N 7, j0lbV x⟫ ∧ ⟪F.N 8, j0lbV x⟫ = 0)
    (hK : LexRimFacts F j0ldL (j0ldFr x) vblr) (h0 : FacLex F j0ldL (j0ldFr x) 0 false) (h1 : FacLex F j0ldL (j0ldFr x) 1 false) (h2 : FacLex F j0ldL (j0ldFr x) 2 false) (h5 : FacLex F j0ldL (j0ldFr x) 5 true) (h6 : FacLex F j0ldL (j0ldFr x) 6 true) : Gen.LexAny F :=
  lexAny_of_view F j0ldL (j0ldFr x) vbc_c1 ({5,6,7} : Finset (Fin 9)) ({0,1,2,3,4,8} : Finset (Fin 9))
    vbff hFix [] trivial [(0, false), (1, false), (2, false), (5, true), (6, true)] ⟨h0, h1, h2, h5, h6⟩ vblr hK (by decide)

def vbc_c2 : ZMod 4 → Fin 7 := ![1, 2, 3, 6]
theorem vbp_c2 (F : S0xFac 9 s0x_S24 x)
    (hFix : ⟪F.N 3, j0lbV x⟫ < 0 ∧ ⟪F.N 4, j0lbV x⟫ < 0 ∧ 0 < ⟪F.N 7, j0lbV x⟫ ∧ ⟪F.N 8, j0lbV x⟫ = 0)
    (hK : LexRimFacts F j0ldL (j0ldFr x) vblr) (h0 : FacLex F j0ldL (j0ldFr x) 0 false) (h1 : FacLex F j0ldL (j0ldFr x) 1 false) (h2 : FacLex F j0ldL (j0ldFr x) 2 false) (h5 : FacLex F j0ldL (j0ldFr x) 5 true) (h6 : FacLex F j0ldL (j0ldFr x) 6 false) : Gen.LexAny F :=
  lexAny_of_view F j0ldL (j0ldFr x) vbc_c2 ({5,7} : Finset (Fin 9)) ({0,1,2,3,4,6,8} : Finset (Fin 9))
    vbff hFix [] trivial [(0, false), (1, false), (2, false), (5, true), (6, false)] ⟨h0, h1, h2, h5, h6⟩ vblr hK (by decide)

def vbc_c3 : ZMod 4 → Fin 7 := ![2, 5, 3, 6]
theorem vbp_c3 (F : S0xFac 9 s0x_S24 x)
    (hFix : ⟪F.N 3, j0lbV x⟫ < 0 ∧ ⟪F.N 4, j0lbV x⟫ < 0 ∧ 0 < ⟪F.N 7, j0lbV x⟫ ∧ ⟪F.N 8, j0lbV x⟫ = 0)
    (hK : LexRimFacts F j0ldL (j0ldFr x) vblr) (h0 : FacLex F j0ldL (j0ldFr x) 0 false) (h1 : FacLex F j0ldL (j0ldFr x) 1 false) (h2 : FacLex F j0ldL (j0ldFr x) 2 false) (h5 : FacLex F j0ldL (j0ldFr x) 5 false) (h6 : FacLex F j0ldL (j0ldFr x) 6 true) : Gen.LexAny F :=
  lexAny_of_view F j0ldL (j0ldFr x) vbc_c3 ({6,7} : Finset (Fin 9)) ({0,1,2,3,4,5,8} : Finset (Fin 9))
    vbff hFix [] trivial [(0, false), (1, false), (2, false), (5, false), (6, true)] ⟨h0, h1, h2, h5, h6⟩ vblr hK (by decide)

def vbc_d1 : ZMod 6 → Fin 7 := ![0, 1, 2, 5, 3, 6]
theorem vbp_d1 (F : S0xFac 9 s0x_S24 x)
    (hFix : ⟪F.N 3, j0lbV x⟫ < 0 ∧ ⟪F.N 4, j0lbV x⟫ < 0 ∧ 0 < ⟪F.N 7, j0lbV x⟫ ∧ ⟪F.N 8, j0lbV x⟫ = 0)
    (hK : LexRimFacts F j0ldL (j0ldFr x) vblr) (h0 : FacLex F j0ldL (j0ldFr x) 0 false) (h1 : FacLex F j0ldL (j0ldFr x) 1 true) (h2 : FacLex F j0ldL (j0ldFr x) 2 false) (h5 : FacLex F j0ldL (j0ldFr x) 5 true) (h6 : FacLex F j0ldL (j0ldFr x) 6 true) : Gen.LexAny F :=
  lexAny_of_view F j0ldL (j0ldFr x) vbc_d1 ({1,5,6,7} : Finset (Fin 9)) ({0,2,3,4,8} : Finset (Fin 9))
    vbff hFix [] trivial [(0, false), (1, true), (2, false), (5, true), (6, true)] ⟨h0, h1, h2, h5, h6⟩ vblr hK (by decide)

def vbc_d2 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 6]
theorem vbp_d2 (F : S0xFac 9 s0x_S24 x)
    (hFix : ⟪F.N 3, j0lbV x⟫ < 0 ∧ ⟪F.N 4, j0lbV x⟫ < 0 ∧ 0 < ⟪F.N 7, j0lbV x⟫ ∧ ⟪F.N 8, j0lbV x⟫ = 0)
    (hK : LexRimFacts F j0ldL (j0ldFr x) vblr) (h0 : FacLex F j0ldL (j0ldFr x) 0 false) (h1 : FacLex F j0ldL (j0ldFr x) 1 true) (h2 : FacLex F j0ldL (j0ldFr x) 2 false) (h5 : FacLex F j0ldL (j0ldFr x) 5 true) (h6 : FacLex F j0ldL (j0ldFr x) 6 false) : Gen.LexAny F :=
  lexAny_of_view F j0ldL (j0ldFr x) vbc_d2 ({1,5,7} : Finset (Fin 9)) ({0,2,3,4,6,8} : Finset (Fin 9))
    vbff hFix [] trivial [(0, false), (1, true), (2, false), (5, true), (6, false)] ⟨h0, h1, h2, h5, h6⟩ vblr hK (by decide)

/-! ### Letters -/
theorem j0vb_a (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (ht1 : t ≤ 1) (hbt : 1 < t * (vmBe x + vmGa x))
    (hs1 : s < 1) (hm : s + t - 1 < vmAl x * t)
    (hc0 : vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) ≤ (oblX6 x 4 - 1) * vmB x)
    (hb1 : vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) ≤ oblX2 x 4 * vmB x)
    (ha5 : vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) < oblX0 x 4 * vmB x ∨
           (vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) = oblX0 x 4 * vmB x ∧ 1 < oblX0 x 4)) : Gen.LexAny F := by
  have hm0 : 0 < s + t - 1 := by linarith
  obtain ⟨-, hB, -⟩ := vm_ABC_pos F
  have K := vb_keys F hRA hd hs ht0 hst ht1 hbt
  have fx := vb_fixed F
  have L0 := vb_L0u F hd hc0
  have L1 := vb_L1u F hd hb1
  have L5 := vb_L5u F hd ha5
  rcases lt_or_ge (vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s) 0 with h2 | h2
  · have L2 := vb_L2d F hRA hd h2
    rcases vb_L6 F hRA hd hm0 ht1 with L6 | L6
    · exact vbp_a2 F fx K L0 L1 L2 L5 L6
    · exact vbp_a3 F fx K L0 L1 L2 L5 L6
  · have L2 := vb_L2u F hRA hd h2
    have L6 := vb_L6pos F hRA hd hm0 (j0vb_f6pos hs hs1 hst hB hm h2)
    exact vbp_a1 F fx K L0 L1 L2 L5 L6

theorem j0vb_b (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (ht1 : t ≤ 1) (hbt : 1 < t * (vmBe x + vmGa x))
    (hs1 : s < 1) (hm : s + t - 1 < vmAl x * t)
    (hc0 : vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) ≤ (oblX6 x 4 - 1) * vmB x)
    (hb1 : oblX2 x 4 * vmB x < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4))
    (ha5 : vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) < oblX0 x 4 * vmB x ∨
           (vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) = oblX0 x 4 * vmB x ∧ 1 < oblX0 x 4))
    (hz : a131Be1 x + a131Ga1 x < 1) : Gen.LexAny F := by
  have hm0 : 0 < s + t - 1 := by linarith
  obtain ⟨-, hB, -⟩ := vm_ABC_pos F
  have K := vb_keysb F hRA hd hs ht0 hst ht1 hbt hz
  have fx := vb_fixed F
  have L0 := vb_L0u F hd hc0
  have L1 := vb_L1d F hd hb1
  have L5 := vb_L5u F hd ha5
  rcases lt_or_ge (vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s) 0 with h2 | h2
  · have L2 := vb_L2d F hRA hd h2
    rcases vb_L6 F hRA hd hm0 ht1 with L6 | L6
    · exact vbp_b1 F fx K L0 L1 L2 L5 L6
    · exact vbp_b2 F fx K L0 L1 L2 L5 L6
  · have L2 := vb_L2u F hRA hd h2
    have L6 := vb_L6pos F hRA hd hm0 (j0vb_f6pos hs hs1 hst hB hm h2)
    exact vbp_b3 F fx K L0 L1 L2 L5 L6

/-- VB-c with the extra clause `hx` (facet 5 lex-up or facet 6 lex-up) that excludes the triangle rim (f5, f6 both down). -/
theorem j0vb_c_x (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (ht1 : t ≤ 1) (hbt : 1 < t * (vmBe x + vmGa x))
    (hc0 : (oblX6 x 4 - 1) * vmB x < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4))
    (hb1 : oblX2 x 4 * vmB x < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4))
    (hf2 : vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s < 0)
    (hx : (vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) < oblX0 x 4 * vmB x ∨
        (vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) = oblX0 x 4 * vmB x ∧ 1 < oblX0 x 4)) ∨
      0 < vmC x * (s + t - 1) * vmGa x + vmB x * a131nC6 x s t ∨
      (vmC x * (s + t - 1) * vmGa x + vmB x * a131nC6 x s t = 0 ∧ t = 1)) : Gen.LexAny F := by
  have hm0 : 0 < s + t - 1 := by linarith
  have K := vb_keys F hRA hd hs ht0 hst ht1 hbt
  have fx := vb_fixed F
  have L0 := vb_L0d F hd hc0
  have L1 := vb_L1d F hd hb1
  have L2 := vb_L2d F hRA hd hf2
  rcases vb_L5 F hd h4 with L5 | L5 <;> rcases vb_L6 F hRA hd hm0 ht1 with L6 | L6
  · exact vbp_c1 F fx K L0 L1 L2 L5 L6
  · exact vbp_c2 F fx K L0 L1 L2 L5 L6
  · exact vbp_c3 F fx K L0 L1 L2 L5 L6
  · exfalso
    rcases hx with h | h | h
    · exact vb_not_both F 5 (vb_L5u F hd h) L5
    · exact vb_not_both F 6 (vb_L6pos F hRA hd hm0 h) L6
    · exact vb_not_both F 6 (vb_L6t2 F hRA hd hm0 h.1 h.2) L6

theorem j0vb_d (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (ht1 : t ≤ 1) (hbt : 1 < t * (vmBe x + vmGa x))
    (hc0 : (oblX6 x 4 - 1) * vmB x < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4))
    (hb1 : vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) ≤ oblX2 x 4 * vmB x)
    (ha5 : vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) < oblX0 x 4 * vmB x ∨
           (vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) = oblX0 x 4 * vmB x ∧ 1 < oblX0 x 4))
    (hf2 : vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s < 0) : Gen.LexAny F := by
  have hm0 : 0 < s + t - 1 := by linarith
  have K := vb_keys F hRA hd hs ht0 hst ht1 hbt
  have fx := vb_fixed F
  have L0 := vb_L0d F hd hc0
  have L1 := vb_L1u F hd hb1
  have L2 := vb_L2d F hRA hd hf2
  have L5 := vb_L5u F hd ha5
  rcases vb_L6 F hRA hd hm0 ht1 with L6 | L6
  · exact vbp_d1 F fx K L0 L1 L2 L5 L6
  · exact vbp_d2 F fx K L0 L1 L2 L5 L6

/-! ### E26m -/
def vbeL : Fin 3 → Lev := ![.pair 6 2, .pair 6 4, .pair 0 4]
def vbeC : ZMod 5 → Fin 7 := ![4, 0, 1, 2, 3]

theorem vbx_be_pos (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < vmBe x := by
  have e := vm_expand F hc hRA hd 4 2
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e
  have f2 : F.f 4 (x 2) < 0 := F.neg 4 2 (by decide)
  have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  have hg : vmBe x = ⟪x 2 - x 4, x 3 - x 4⟫ / vmB x := rfl
  rw [← hg] at e
  by_contra hn
  nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (neg_nonneg.2 f3.le)]

theorem vb_lt1e (F : S0xFac 9 s0x_S24 x) {v w : Fin 7}
    (h : ⟪x v - x 4, x 6 - x 2⟫ < ⟪x w - x 4, x 6 - x 2⟫) :
    LexLt3 (lexZ F vbeL (![0, 0, 0] : Fin 3 → ℝ³) v) (lexZ F vbeL (![0, 0, 0] : Fin 3 → ℝ³) w) := by
  show LexLt3 (⟪x v, x 6 - x 2⟫, ⟪x v, x 6 - x 4⟫, ⟪x v, x 0 - x 4⟫) (⟪x w, x 6 - x 2⟫, ⟪x w, x 6 - x 4⟫, ⟪x w, x 0 - x 4⟫)
  unfold LexLt3 LexPos3
  dsimp only
  left
  rw [inner_sub_left, inner_sub_left] at h
  linarith

theorem vb_e26y (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 0 - x 4, x 6 - x 2⟫ = -(vmAl x * vmA x) ∧ ⟪x 3 - x 4, x 6 - x 2⟫ = -(vmBe x * vmB x) ∧
    ⟪x 2 - x 4, x 6 - x 2⟫ = vmGa x * vmC x - (vmAl x ^ 2 * vmA x + vmBe x ^ 2 * vmB x + vmGa x ^ 2 * vmC x) ∧
    ⟪x 1 - x 4, x 6 - x 2⟫ = a131Ga1 x * vmC x -
      (vmAl x * (a131Al1 x * vmA x) + vmBe x * (a131Be1 x * vmB x) + vmGa x * (a131Ga1 x * vmC x)) := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hd
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  have hBA : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h3
  have u : ∀ w : ℝ³, ⟪w, x 6 - x 2⟫ = ⟪w, x 6 - x 4⟫ -
      (vmAl x * ⟪w, x 0 - x 4⟫ + vmBe x * ⟪w, x 3 - x 4⟫ + vmGa x * ⟪w, x 6 - x 4⟫) := by
    intro w
    have e := congrArg (fun z => ⟪w, z⟫) (vm_span F hc h3 hd (x 2 - x 4))
    simp only [inner_add_right, real_inner_smul_right] at e
    rw [show x 6 - x 2 = (x 6 - x 4) - (x 2 - x 4) by abel, inner_sub_right]
    have e' : ⟪w, x 2 - x 4⟫ = vmAl x * ⟪w, x 0 - x 4⟫ + vmBe x * ⟪w, x 3 - x 4⟫ + vmGa x * ⟪w, x 6 - x 4⟫ := e
    rw [e']
  have hAA : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
  have hBB : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
  have hCC : ⟪x 6 - x 4, x 6 - x 4⟫ = vmC x := rfl
  have a2 : ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x := by unfold vmAl; field_simp
  have b2 : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x := by unfold vmBe; field_simp
  have c2 : ⟪x 2 - x 4, x 6 - x 4⟫ = vmGa x * vmC x := by unfold vmGa; field_simp
  have a1 : ⟪x 1 - x 4, x 0 - x 4⟫ = a131Al1 x * vmA x := by unfold a131Al1; field_simp
  have b1 : ⟪x 1 - x 4, x 3 - x 4⟫ = a131Be1 x * vmB x := by unfold a131Be1; field_simp
  have c1 : ⟪x 1 - x 4, x 6 - x 4⟫ = a131Ga1 x * vmC x := by unfold a131Ga1; field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [u, hAA, h3, hAC]; ring
  · rw [u, hBA, hBB, hBC]; ring
  · rw [u, a2, b2, c2]; ring
  · rw [u, a1, b1, c1]

theorem vb_f3e (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪F.N 3, x 6 - x 2⟫ = F.f 3 (x 6) * (1 - vmGa x) := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have e := vm_expand F ⟨h1, h2⟩ h3 hd 3 2
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide), F.zero 3 3 (by decide)] at e
  have hg : vmGa x = ⟪x 2 - x 4, x 6 - x 4⟫ / vmC x := rfl
  rw [← hg] at e
  rw [F.inner_sub]
  linarith

/-- E26m = lex(x6 - x2, e_C, e_A): `ga <= 1`, E1, E3 (replaces L3). -/
theorem j0r3_E26mD (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (ht1 : t ≤ 1) (hga1 : vmGa x ≤ 1)
    (E1 : vmC x * vmGa x * (1 - vmGa x) < vmA x * vmAl x ^ 2 + vmB x * vmBe x * (vmBe x - 1))
    (E3 : vmC x * a131Ga1 x * (1 - vmGa x) < vmA x * vmAl x * (a131Al1 x - 1) + vmB x * vmBe x * a131Be1 x) :
    Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hal := vm_alpha_pos F hc hRA.2.2 hd
  have hbe := vbx_be_pos F hc hRA.2.2 hd
  obtain ⟨y0, y3, y2, y1⟩ := vb_e26y F hRA hd
  have y4 : ⟪x 4 - x 4, x 6 - x 2⟫ = 0 := by rw [sub_self, inner_zero_left]
  have k04 := vb_lt1e F (v := 0) (w := 4) (by rw [y0, y4]; nlinarith [mul_pos hal hA])
  have k10 := vb_lt1e F (v := 1) (w := 0) (by rw [y1, y0]; nlinarith [E3])
  have k23 := vb_lt1e F (v := 2) (w := 3) (by rw [y2, y3]; nlinarith [E1])
  have k34 := vb_lt1e F (v := 3) (w := 4) (by rw [y3, y4]; nlinarith [mul_pos hbe hB])
  have g3 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have e3 := vb_f3e F hRA hd
  rcases hga1.lt_or_eq with hg | hg
  · exact lexAny_of_view F vbeL (![0, 0, 0] : Fin 3 → ℝ³) vbeC ({1, 4, 5, 7, 8} : Finset (Fin 9))
      ({0, 2, 3, 6} : Finset (Fin 9)) [(3, 0, .neg)] (by
        show ⟪F.N 3, x 6 - x 2⟫ < 0
        rw [e3]; exact mul_neg_of_neg_of_pos g3 (by linarith)) [] trivial [] trivial
      [[(0, 4)], [(1, 0)], [(2, 3)], [(3, 4)]] ⟨k04, k10, k23, k34⟩ (by decide)
  · exact lexAny_of_view F vbeL (![0, 0, 0] : Fin 3 → ℝ³) vbeC ({1, 4, 5, 7, 8} : Finset (Fin 9))
      ({0, 2, 3, 6} : Finset (Fin 9)) [(3, 0, .zero)] (by
        show ⟪F.N 3, x 6 - x 2⟫ = 0
        rw [e3, hg]; ring) [] trivial [] trivial
      [[(0, 4)], [(1, 0)], [(2, 3)], [(3, 4)]] ⟨k04, k10, k23, k34⟩ (by decide)

end Minimality.T24.OSpec
