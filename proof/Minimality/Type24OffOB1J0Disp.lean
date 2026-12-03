module

public import Minimality.Type24OffOB1J0AsmIII
public import Minimality.Type24OffOB1J0AsmIV
public import Minimality.Type24OffOB1J0Pencil

/-!
# Type24OffOB1J0Disp

J0 regimes III and IV by one pencil cell + dispatch (RISK-OFFOB1-1201 J0 ONE-CELL DISPATCH): j0disp_III / j0disp_IV -> LexAny.  Explicit view u(w) = e_A/A - (w/B) e_B, w the midpoint of the feasible interval (j0w_exists); facets 0, 1, 5 follow from facet 2 (identity b_k = (1 - s) a_k + t (f_k(x5) - f_k(x0))); (P2) fails -> a131_D05, (P6) fails -> a132_D35p_w, else j0pc_C04625.  IV keeps hlam (m <= al t) and hnotie (m al A /= (t - 1) be B) as hypotheses.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- The explicit view `u w = e_A / A - (w / B) e_B`. -/
noncomputable def j0u (x : Fin 7 → ℝ³) (w : ℝ) : ℝ³ := (vmA x)⁻¹ • (x 0 - x 4) - (w / vmB x) • (x 3 - x 4)

theorem j0u_inner (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (w : ℝ) :
    ⟪F.N k, j0u x w⟫ = (vmA x)⁻¹ * (F.f k (x 0) - F.f k (x 4)) - (w / vmB x) * (F.f k (x 3) - F.f k (x 4)) := by
  unfold j0u
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

theorem j0u_mul (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (k : Fin 9) (w : ℝ) :
    ⟪F.N k, j0u x w⟫ * (vmA x * vmB x) =
      (F.f k (x 0) - F.f k (x 4)) * (vmB x - w * (1 - s) * vmA x) + w * t * vmA x * (F.f k (x 0) - F.f k (x 5)) := by
  obtain ⟨hA, hB, -⟩ := vm_ABC_pos F
  have R5 := j0la_R5 F hd k
  have hb : F.f k (x 3) - F.f k (x 4) = (1 - s) * (F.f k (x 0) - F.f k (x 4)) + t * (F.f k (x 5) - F.f k (x 0)) := by
    linear_combination R5
  rw [j0u_inner, hb]
  field_simp
  ring

theorem j0u_pos_iff (X c : ℝ) (hc : 0 < c) : 0 < X ↔ 0 < X * c := (mul_pos_iff_of_pos_right hc).symm
theorem j0u_neg_iff (X c : ℝ) (hc : 0 < c) : X < 0 ↔ X * c < 0 := by
  constructor
  · intro h; nlinarith
  · intro h; by_contra h'; push Not at h'; nlinarith [mul_nonneg h' hc.le]

theorem j0disp_f2_gen (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (w : ℝ) :
    0 < ⟪F.N 2, j0u x w⟫ ↔ w * (1 - s) * vmA x < vmB x := by
  obtain ⟨hA, hB, -⟩ := vm_ABC_pos F
  have key := j0u_mul F hd 2 w
  rw [F.zero 2 0 (by decide), F.zero 2 5 (by decide)] at key
  have a2 : 0 < -F.f 2 (x 4) := by linarith [F.neg 2 4 (by decide)]
  rw [j0u_pos_iff _ _ (mul_pos hA hB), key]
  constructor
  · intro h
    have : 0 < vmB x - w * (1 - s) * vmA x := by
      by_contra h'; push Not at h'; nlinarith [mul_nonneg a2.le (neg_nonneg.2 h')]
    linarith
  · intro h
    have : 0 < vmB x - w * (1 - s) * vmA x := by linarith
    nlinarith [mul_pos a2 this]

theorem j0disp_fk_gen (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht0 : 0 < t) {w : ℝ} (hw : 0 < w)
    (h2 : 0 < ⟪F.N 2, j0u x w⟫) (k : Fin 9) (hk0 : F.f k (x 0) = 0) (hk5 : F.f k (x 5) < 0) (hk4 : F.f k (x 4) < 0) :
    0 < ⟪F.N k, j0u x w⟫ := by
  obtain ⟨hA, hB, -⟩ := vm_ABC_pos F
  have hP := (j0disp_f2_gen F hd w).1 h2
  have hP' : 0 < vmB x - w * (1 - s) * vmA x := by linarith
  have key := j0u_mul F hd k w
  rw [j0u_pos_iff _ _ (mul_pos hA hB), key, hk0]
  nlinarith [mul_pos (neg_pos.2 hk4) hP', mul_pos (mul_pos (mul_pos hw ht0) hA) (neg_pos.2 hk5)]

theorem j0disp_f0_gen (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht0 : 0 < t) {w : ℝ} (hw : 0 < w) (h2 : 0 < ⟪F.N 2, j0u x w⟫) : 0 < ⟪F.N 0, j0u x w⟫ :=
  j0disp_fk_gen F hd ht0 hw h2 0 (F.zero 0 0 (by decide)) (F.neg 0 5 (by decide)) (F.neg 0 4 (by decide))

theorem j0disp_f1_gen (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht0 : 0 < t) {w : ℝ} (hw : 0 < w) (h2 : 0 < ⟪F.N 2, j0u x w⟫) : 0 < ⟪F.N 1, j0u x w⟫ :=
  j0disp_fk_gen F hd ht0 hw h2 1 (F.zero 1 0 (by decide)) (F.neg 1 5 (by decide)) (F.neg 1 4 (by decide))

theorem j0disp_f5_gen (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht0 : 0 < t) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hcor : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    {w : ℝ} (hw : 0 < w) (h2 : 0 < ⟪F.N 2, j0u x w⟫) : 0 < ⟪F.N 5, j0u x w⟫ := by
  obtain ⟨hA, hB, -⟩ := vm_ABC_pos F
  have hP := (j0disp_f2_gen F hd w).1 h2
  have hP' : 0 < vmB x - w * (1 - s) * vmA x := by linarith
  have key := j0u_mul F hd 5 w
  have e4 := j0la_f5v F 4
  have e5 := j0la_f5v F 5
  have hg : 0 < -F.f 5 (x 0) := by linarith [F.neg 5 0 (by decide)]
  rw [j0u_pos_iff _ _ (mul_pos hA hB), key, e4, e5]
  have t2 : 0 ≤ w * t * vmA x * (-F.f 5 (x 0) * (oblX0 x 5 - 1)) :=
    mul_nonneg (by positivity) (mul_nonneg hg.le (sub_nonneg.2 h5))
  have t1 : 0 ≤ (-F.f 5 (x 0)) * (oblX0 x 4 - 1) * (vmB x - w * (1 - s) * vmA x) :=
    mul_nonneg (mul_nonneg hg.le (sub_nonneg.2 h4)) hP'.le
  rcases hcor with h | h
  · have := mul_pos (mul_pos hg (sub_pos.2 h)) hP'
    nlinarith
  · have := mul_pos (mul_pos (mul_pos hw ht0) hA) (mul_pos hg (sub_pos.2 h))
    nlinarith

theorem j0disp_f6_gen (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    {w : ℝ} (hD : 0 < s + t - 1) :
    ⟪F.N 6, j0u x w⟫ < 0 ↔ (t - 1) * vmB x < (s + t - 1) * vmA x * w := by
  obtain ⟨hA, hB, -⟩ := vm_ABC_pos F
  have n6 := j0la_n6 F hd
  have b6 : 0 < -F.f 6 (x 4) := by linarith [F.neg 6 4 (by decide)]
  have hmAB : 0 < (s + t - 1) * (vmA x * vmB x) := mul_pos hD (mul_pos hA hB)
  have key : ⟪F.N 6, j0u x w⟫ * ((s + t - 1) * (vmA x * vmB x)) =
      (-F.f 6 (x 4)) * ((t - 1) * vmB x - (s + t - 1) * vmA x * w) := by
    rw [j0u_inner, F.zero 6 3 (by decide)]
    have : (s + t - 1) * (F.f 6 (x 0) - F.f 6 (x 4)) = (t - 1) * (-F.f 6 (x 4)) := n6
    field_simp
    linear_combination (vmB x) * this
  rw [j0u_neg_iff _ _ hmAB, key]
  constructor
  · intro h
    by_contra h'; push Not at h'
    nlinarith [mul_nonneg b6.le (sub_nonneg.2 h')]
  · intro h
    nlinarith [mul_pos b6 (sub_pos.2 h)]

theorem j0disp_f7_gen (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) {w : ℝ} (hw : 0 < w)
    (hbg : 1 ≤ vmBe x + vmGa x) : ⟪F.N 7, j0u x w⟫ < 0 := by
  obtain ⟨hA, hB, -⟩ := vm_ABC_pos F
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hal := vm_alpha_pos F hc hRA.2.2 hd
  have n7 := j0la_n7 F hc hRA.2.2 hd
  have b7 : 0 < -F.f 7 (x 4) := by linarith [F.neg 7 4 (by decide)]
  have a7 : F.f 7 (x 0) - F.f 7 (x 4) ≤ 0 := by
    by_contra h; push Not at h
    nlinarith [mul_pos hal h, mul_nonneg b7.le (sub_nonneg.2 hbg)]
  rw [j0u_inner, F.zero 7 3 (by decide)]
  have h1 : (vmA x)⁻¹ * (F.f 7 (x 0) - F.f 7 (x 4)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hA.le) a7
  have h2 : 0 < (w / vmB x) * (0 - F.f 7 (x 4)) := mul_pos (div_pos hw hB) (by linarith)
  linarith


theorem j0u_eA (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) (w : ℝ) : ⟪j0u x w, x 0 - x 4⟫ = 1 := by
  obtain ⟨hA, hB, -⟩ := vm_ABC_pos F
  have h : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hRA.2.2
  unfold j0u
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, h]
  have : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
  rw [this]; field_simp; ring

theorem j0u_eB (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) (w : ℝ) : ⟪j0u x w, x 3 - x 4⟫ = -w := by
  obtain ⟨hA, hB, -⟩ := vm_ABC_pos F
  unfold j0u
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hRA.2.2]
  have : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
  rw [this]; field_simp; ring

theorem j0u_e6 (hRA : J64RA64w x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (w : ℝ) : ⟪j0u x w, x 6 - x 4⟫ = 0 := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  obtain ⟨h1, h2⟩ := vm_orth hc hd
  unfold j0u
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm, h1, real_inner_comm, h2]
  simp

theorem j0u_e2 (F : S0xFac 9 s0x_S24 x) (w : ℝ) : ⟪j0u x w, x 2 - x 4⟫ = vmAl x - w * vmBe x := by
  obtain ⟨hA, hB, -⟩ := vm_ABC_pos F
  have hAl : ⟪x 0 - x 4, x 2 - x 4⟫ = vmAl x * vmA x := by
    have h := real_inner_comm (x 0 - x 4) (x 2 - x 4)
    unfold vmAl; rw [← h]; field_simp
  have hBe : ⟪x 3 - x 4, x 2 - x 4⟫ = vmBe x * vmB x := by
    have h := real_inner_comm (x 3 - x 4) (x 2 - x 4)
    unfold vmBe; rw [← h]; field_simp
  unfold j0u
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hAl, hBe]
  field_simp

theorem j0u_e5 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (w : ℝ) : t * ⟪j0u x w, x 5 - x 4⟫ = (s + t - 1) - w := by
  have hv : t • (x 5 - x 4) = (s + t - 1) • (x 0 - x 4) + (x 3 - x 4) := by
    rw [v4063_vec1 hd]; module
  calc t * ⟪j0u x w, x 5 - x 4⟫ = ⟪j0u x w, t • (x 5 - x 4)⟫ := (real_inner_smul_right _ _ _).symm
    _ = _ := by
      rw [hv, inner_add_right, real_inner_smul_right, j0u_eA F hRA, j0u_eB F hRA]
      ring

theorem j0disp_z62_gen (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (w : ℝ) :
    ⟪j0u x w, x 6 - x 2⟫ < 0 ↔ w * vmBe x < vmAl x := by
  rw [show x 6 - x 2 = (x 6 - x 4) - (x 2 - x 4) by abel, inner_sub_right, j0u_e6 hRA hd, j0u_e2 F]
  constructor <;> intro h <;> linarith

theorem j0disp_z25_gen (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (w : ℝ) :
    ⟪j0u x w, x 2 - x 5⟫ < 0 ↔ t * vmAl x - (s + t - 1) < w * (t * vmBe x - 1) := by
  have h5 := j0u_e5 F hRA hd w
  have e2 := j0u_e2 F w
  have key : t * ⟪j0u x w, x 2 - x 5⟫ = t * vmAl x - t * w * vmBe x - ((s + t - 1) - w) := by
    rw [show x 2 - x 5 = (x 2 - x 4) - (x 5 - x 4) by abel, inner_sub_right, e2]
    linear_combination (-1) * h5
  rw [j0u_neg_iff _ _ ht0, mul_comm, key]
  constructor <;> intro h <;> nlinarith

/-! ### Drafted statements (common block B0) as wrappers of the minimal `_gen` forms. -/

theorem j0disp_f2 (F : S0xFac 9 s0x_S24 x) (_hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (_hs : 0 < s) (_ht0 : 0 < t) (_hst : 1 < s + t) (w : ℝ) :
    0 < ⟪F.N 2, (vmA x)⁻¹ • (x 0 - x 4) - (w / vmB x) • (x 3 - x 4)⟫ ↔ w * (1 - s) * vmA x < vmB x :=
  j0disp_f2_gen F hd w

theorem j0disp_f0 (F : S0xFac 9 s0x_S24 x) (_hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (_hs : 0 < s) (ht0 : 0 < t) (_hst : 1 < s + t)
    {w : ℝ} (hw : 0 < w)
    (h2 : 0 < ⟪F.N 2, (vmA x)⁻¹ • (x 0 - x 4) - (w / vmB x) • (x 3 - x 4)⟫) :
    0 < ⟪F.N 0, (vmA x)⁻¹ • (x 0 - x 4) - (w / vmB x) • (x 3 - x 4)⟫ :=
  j0disp_f0_gen F hd ht0 hw h2

theorem j0disp_f1 (F : S0xFac 9 s0x_S24 x) (_hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (_hs : 0 < s) (ht0 : 0 < t) (_hst : 1 < s + t)
    {w : ℝ} (hw : 0 < w)
    (h2 : 0 < ⟪F.N 2, (vmA x)⁻¹ • (x 0 - x 4) - (w / vmB x) • (x 3 - x 4)⟫) :
    0 < ⟪F.N 1, (vmA x)⁻¹ • (x 0 - x 4) - (w / vmB x) • (x 3 - x 4)⟫ :=
  j0disp_f1_gen F hd ht0 hw h2

/-- CHANGE vs the draft: extra hypothesis `h4 : 1 ≤ oblX0 x 4` (needed when only `1 < oblX0 x 5`). -/
theorem j0disp_f5 (F : S0xFac 9 s0x_S24 x) (_hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (_hs : 0 < s) (ht0 : 0 < t) (_hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hcor : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5) {w : ℝ} (hw : 0 < w)
    (h2 : 0 < ⟪F.N 2, (vmA x)⁻¹ • (x 0 - x 4) - (w / vmB x) • (x 3 - x 4)⟫) :
    0 < ⟪F.N 5, (vmA x)⁻¹ • (x 0 - x 4) - (w / vmB x) • (x 3 - x 4)⟫ :=
  j0disp_f5_gen F hd ht0 h4 h5 hcor hw h2

theorem j0disp_f6 (F : S0xFac 9 s0x_S24 x) (_hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (_hs : 0 < s) (_ht0 : 0 < t) (_hst : 1 < s + t)
    {w : ℝ} (_hw : 0 < w) (hD : 0 < s + t - 1) :
    ⟪F.N 6, (vmA x)⁻¹ • (x 0 - x 4) - (w / vmB x) • (x 3 - x 4)⟫ < 0 ↔
      (t - 1) * vmB x < (s + t - 1) * vmA x * w :=
  j0disp_f6_gen F hd hD

theorem j0disp_f7 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (_hs : 0 < s) (_ht0 : 0 < t) (_hst : 1 < s + t)
    {w : ℝ} (hw : 0 < w) (hbg : 1 ≤ vmBe x + vmGa x) :
    ⟪F.N 7, (vmA x)⁻¹ • (x 0 - x 4) - (w / vmB x) • (x 3 - x 4)⟫ < 0 :=
  j0disp_f7_gen F hRA hd hw hbg

theorem j0disp_z62 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (_hs : 0 < s) (_ht0 : 0 < t) (_hst : 1 < s + t) (w : ℝ) :
    ⟪(vmA x)⁻¹ • (x 0 - x 4) - (w / vmB x) • (x 3 - x 4), x 6 - x 2⟫ < 0 ↔ w * vmBe x < vmAl x :=
  j0disp_z62_gen F hRA hd w

theorem j0disp_z25 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (_hs : 0 < s) (ht0 : 0 < t) (_hst : 1 < s + t) (w : ℝ) :
    ⟪(vmA x)⁻¹ • (x 0 - x 4) - (w / vmB x) • (x 3 - x 4), x 2 - x 5⟫ < 0 ↔
      t * vmAl x - (s + t - 1) < w * (t * vmBe x - 1) :=
  j0disp_z25_gen F hRA hd ht0 w

/-- The explicit-view cell theorem.  CHANGE vs the draft: extra hypothesis `h4 : 1 ≤ oblX0 x 4` (from f5). -/
theorem j0disp_cell (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (_hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hcor : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5) {w : ℝ} (hw : 0 < w)
    (h2 : w * (1 - s) * vmA x < vmB x) (hf6 : (t - 1) * vmB x < (s + t - 1) * vmA x * w)
    (hbg : 1 ≤ vmBe x + vmGa x)
    (hp : w * vmBe x < vmAl x) (hq : t * vmAl x - (s + t - 1) < w * (t * vmBe x - 1)) : Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have f2 := (j0disp_f2_gen F hd w).2 h2
  exact j0pc_C04625_gen F hc hRA.2.2 hd (j0u x w) (j0u_e6 hRA hd w)
    (by rw [j0u_eA F hRA]; exact one_pos) (by rw [j0u_eB F hRA]; linarith)
    f2 (j0disp_f5_gen F hd ht0 h4 h5 hcor hw f2)
    ((j0disp_f6_gen F hd (by linarith)).2 hf6) (j0disp_f7_gen F hRA hd hw hbg)
    ((j0disp_z62_gen F hRA hd w).2 hp) ((j0disp_z25_gen F hRA hd ht0 w).2 hq)

/-! ### Failure implications -/

theorem j0disp_D05_hyps_IV_gen (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hD : vmAl x < (s + t - 1) * vmBe x) (hlam : s + t - 1 ≤ vmAl x * t)
    (hs1 : s < 1) (hfail : vmB x * (t * vmBe x - 1) ≤ (1 - s) * vmA x * (t * vmAl x - (s + t - 1))) :
    a131nC2 x s < 0 ∧ (1 - s) * (1 - vmBe x - vmGa x) < vmAl x ∧ vmBe x * vmB x < (1 - s) * vmAl x * vmA x := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  obtain ⟨hA, hB, -⟩ := vm_ABC_pos F
  have hbe := j0la_beta_pos F hc hRA.2.2 hd
  have hga := j0lc_ga_pos F hc hRA.2.2 hd
  have tbe := j0asm3_tbe ht0 hst hD hlam
  have h1s : 0 < 1 - s := by linarith
  have hn2 : a131nC2 x s < 0 := by
    unfold a131nC2
    have : 0 < t * (vmAl x + (1 - s) * vmBe x - 1) := by
      nlinarith [mul_pos h1s (sub_pos.2 tbe)]
    have := (mul_pos_iff_of_pos_left ht0).1 this
    nlinarith
  refine ⟨hn2, ?_, ?_⟩
  · unfold a131nC2 at hn2
    nlinarith [mul_pos h1s hga]
  · have hq : 0 < (1 - s) * vmA x := mul_pos h1s hA
    have htb : 0 < t * vmBe x - 1 := by linarith
    have e1 : vmBe x * (vmB x * (t * vmBe x - 1)) ≤ vmBe x * ((1 - s) * vmA x * (t * vmAl x - (s + t - 1))) :=
      mul_le_mul_of_nonneg_left hfail hbe.le
    have e2 : ((1 - s) * vmA x) * ((t * vmAl x - (s + t - 1)) * vmBe x) <
        ((1 - s) * vmA x) * (vmAl x * (t * vmBe x - 1)) := by
      apply mul_lt_mul_of_pos_left _ hq
      nlinarith
    have e3 : (vmBe x * vmB x) * (t * vmBe x - 1) < ((1 - s) * vmAl x * vmA x) * (t * vmBe x - 1) := by
      nlinarith
    exact lt_of_mul_lt_mul_right e3 htb.le

theorem j0disp_D05_hyps_IV (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hD : vmAl x < (s + t - 1) * vmBe x) (hlam : s + t - 1 ≤ vmAl x * t)
    (hs1 : s < 1) (hfail : vmB x * (t * vmBe x - 1) ≤ (1 - s) * vmA x * (t * vmAl x - (s + t - 1))) :
    a131nC2 x s < 0 ∧ (1 - s) * (1 - vmBe x - vmGa x) < vmAl x ∧ vmBe x * vmB x < (1 - s) * vmAl x * vmA x :=
  j0disp_D05_hyps_IV_gen F hRA hd hs ht0 hst hD hlam hs1 hfail

/-- The draft's `ht1 : t ≤ 1` is not used (see `j0disp_D05_hyps_IV`). -/
theorem j0disp_D05_hyps (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (_ht1 : t ≤ 1) (hD : vmAl x < (s + t - 1) * vmBe x) (hlam : s + t - 1 ≤ vmAl x * t)
    (hs1 : s < 1) (hfail : vmB x * (t * vmBe x - 1) ≤ (1 - s) * vmA x * (t * vmAl x - (s + t - 1))) :
    a131nC2 x s < 0 ∧ (1 - s) * (1 - vmBe x - vmGa x) < vmAl x ∧ vmBe x * vmB x < (1 - s) * vmAl x * vmA x :=
  j0disp_D05_hyps_IV F hRA hd hs ht0 hst hD hlam hs1 hfail

theorem j0disp_D35p_n6_gen {s t : ℝ} (ht0 : 0 < t) (hst : 1 < s + t) (ht1 : 1 < t)
    (hD : vmAl x < (s + t - 1) * vmBe x) (hlam : s + t - 1 ≤ vmAl x * t) : a131nC6 x s t < 0 := by
  have tbe := j0asm3_tbe ht0 hst hD hlam
  have hm : 0 < s + t - 1 := by linarith
  unfold a131nC6
  have key : t * ((s + t - 1) * (vmBe x - 1) + (t - 1) * vmAl x) =
      (s + t - 1) * (t * vmBe x - 1) + (t - 1) * (vmAl x * t - (s + t - 1)) := by ring
  have h1 : 0 < (s + t - 1) * (t * vmBe x - 1) := mul_pos hm (by linarith)
  have h2 : 0 ≤ (t - 1) * (vmAl x * t - (s + t - 1)) := mul_nonneg (by linarith) (by linarith)
  have : 0 < t * ((s + t - 1) * (vmBe x - 1) + (t - 1) * vmAl x) := by rw [key]; linarith
  have := (mul_pos_iff_of_pos_left ht0).1 this
  nlinarith

theorem j0disp_D35p_n6 (_F : S0xFac 9 s0x_S24 x) (_hRA : J64RA64w x) {s t : ℝ}
    (_hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (_hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (ht1 : 1 < t) (hD : vmAl x < (s + t - 1) * vmBe x) (hlam : s + t - 1 ≤ vmAl x * t) :
    a131nC6 x s t < 0 :=
  j0disp_D35p_n6_gen ht0 hst ht1 hD hlam

/-! ### Existence of the view parameter -/

theorem j0w_exists {A B al be s t : ℝ} (hA : 0 < A) (hB : 0 < B) (hal : 0 < al) (hbe : 0 < be) (hs : 0 < s)
    (hm : 0 < s + t - 1) (htb : 1 < t * be) (hD : al < (s + t - 1) * be)
    (hP2 : s < 1 → (1 - s) * A * (t * al - (s + t - 1)) < B * (t * be - 1))
    (hP6 : (t - 1) * B * be < (s + t - 1) * A * al) :
    ∃ w : ℝ, 0 < w ∧ w * (1 - s) * A < B ∧ (t - 1) * B < (s + t - 1) * A * w ∧ w * be < al ∧
      t * al - (s + t - 1) < w * (t * be - 1) := by
  have htb' : 0 < t * be - 1 := by linarith
  have hmA : 0 < (s + t - 1) * A := mul_pos hm hA
  have h0p : 0 < al / be := div_pos hal hbe
  have hqp : (t * al - (s + t - 1)) / (t * be - 1) < al / be := by
    rw [div_lt_div_iff₀ htb' hbe]; nlinarith
  have hrp : (t - 1) * B / ((s + t - 1) * A) < al / be := by
    rw [div_lt_div_iff₀ hmA hbe]; nlinarith
  have hlop : max (max 0 ((t * al - (s + t - 1)) / (t * be - 1))) ((t - 1) * B / ((s + t - 1) * A)) < al / be :=
    max_lt (max_lt h0p hqp) hrp
  have hlos : s < 1 → max (max 0 ((t * al - (s + t - 1)) / (t * be - 1))) ((t - 1) * B / ((s + t - 1) * A))
      < B / ((1 - s) * A) := by
    intro h1
    have h1s : 0 < 1 - s := by linarith
    have hsA : 0 < (1 - s) * A := mul_pos h1s hA
    refine max_lt (max_lt (div_pos hB hsA) ?_) ?_
    · rw [div_lt_div_iff₀ htb' hsA]; have := hP2 h1; nlinarith
    · rw [div_lt_div_iff₀ hmA hsA]
      have : 0 < B * A * (s * t) := mul_pos (mul_pos hB hA) (mul_pos hs (by linarith))
      nlinarith
  set lo := max (max 0 ((t * al - (s + t - 1)) / (t * be - 1))) ((t - 1) * B / ((s + t - 1) * A)) with hlo
  have hU : ∃ U : ℝ, U ≤ al / be ∧ (s < 1 → U ≤ B / ((1 - s) * A)) ∧ lo < U := by
    by_cases h1 : s < 1
    · exact ⟨min (al / be) (B / ((1 - s) * A)), min_le_left _ _, fun _ => min_le_right _ _,
        lt_min hlop (hlos h1)⟩
    · exact ⟨al / be, le_refl _, fun h => absurd h h1, hlop⟩
  obtain ⟨U, hU1, hU2, hU3⟩ := hU
  have hlo0 : 0 ≤ lo := le_trans (le_max_left _ _) (le_max_left _ _)
  have hloq : (t * al - (s + t - 1)) / (t * be - 1) ≤ lo := le_trans (le_max_right _ _) (le_max_left _ _)
  have hlor : (t - 1) * B / ((s + t - 1) * A) ≤ lo := le_max_right _ _
  refine ⟨(lo + U) / 2, by linarith, ?_, ?_, ?_, ?_⟩
  · by_cases h1 : s < 1
    · have h1s : 0 < 1 - s := by linarith
      have hsA : 0 < (1 - s) * A := mul_pos h1s hA
      have : (lo + U) / 2 < B / ((1 - s) * A) := by linarith [hU2 h1]
      have := (lt_div_iff₀ hsA).1 this
      nlinarith
    · have : 0 ≤ (lo + U) / 2 := by linarith
      nlinarith [mul_nonneg this (sub_nonneg.2 (not_lt.1 h1)), mul_nonneg (mul_nonneg this (sub_nonneg.2 (not_lt.1 h1))) hA.le]
  · have : (t - 1) * B / ((s + t - 1) * A) < (lo + U) / 2 := by linarith
    have := (div_lt_iff₀ hmA).1 this
    nlinarith
  · have : (lo + U) / 2 < al / be := by linarith
    have := (lt_div_iff₀ hbe).1 this
    linarith
  · have : (t * al - (s + t - 1)) / (t * be - 1) < (lo + U) / 2 := by linarith
    have := (div_lt_iff₀ htb').1 this
    linarith

/-! ### The regime theorems -/

theorem j0disp_III (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hcor : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (hD : vmAl x < (s + t - 1) * vmBe x) (ht1 : t ≤ 1) (hR : J0AsmRestIII x s t) : Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  obtain ⟨hA, hB, -⟩ := vm_ABC_pos F
  have hal0 := vm_alpha_pos F hc hRA.2.2 hd
  have hbe := j0la_beta_pos F hc hRA.2.2 hd
  have hga := j0lc_ga_pos F hc hRA.2.2 hd
  have hlam : s + t - 1 ≤ vmAl x * t := hR.2.1
  have hm : 0 < s + t - 1 := by linarith
  have tbe := j0asm3_tbe ht0 hst hD hlam
  by_cases hf : s < 1 ∧ vmB x * (t * vmBe x - 1) ≤ (1 - s) * vmA x * (t * vmAl x - (s + t - 1))
  · obtain ⟨hn2, hn7, hz⟩ := j0disp_D05_hyps_IV_gen F hRA hd hs ht0 hst hD hlam hf.1 hf.2
    exact a131_D05 F hRA hd hs ht0 hst h4 h5 hf.1 hn2 hn7 hz
  · have hP2 : s < 1 → (1 - s) * vmA x * (t * vmAl x - (s + t - 1)) < vmB x * (t * vmBe x - 1) :=
      fun h => not_le.1 (fun h' => hf ⟨h, h'⟩)
    have hP6 : (t - 1) * vmB x * vmBe x < (s + t - 1) * vmA x * vmAl x := by
      have : (t - 1) * (vmB x * vmBe x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos hB hbe).le
      have := mul_pos (mul_pos hm hA) hal0
      nlinarith
    obtain ⟨w, hw, h2, hf6, hp, hq⟩ := j0w_exists hA hB hal0 hbe hs hm tbe hD hP2 hP6
    have hbe1 : 1 < vmBe x := by
      by_contra h; push Not at h; nlinarith
    exact j0disp_cell F hRA hd hs ht0 hst h4 h5 hcor hw h2 hf6 (by linarith) hp hq

theorem j0disp_IV (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hcor : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (hD : vmAl x < (s + t - 1) * vmBe x) (hlam : s + t - 1 ≤ vmAl x * t) (hR : J0AsmRestIV F s t)
    (hnotie : (s + t - 1) * vmAl x * vmA x ≠ (t - 1) * vmBe x * vmB x) : Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  obtain ⟨hA, hB, -⟩ := vm_ABC_pos F
  have hal0 := vm_alpha_pos F hc hRA.2.2 hd
  have hbe := j0la_beta_pos F hc hRA.2.2 hd
  have ht1 : 1 < t := hR.1
  have hbg : 1 ≤ vmBe x + vmGa x := hR.2.1.le
  have hm : 0 < s + t - 1 := by linarith
  have tbe := j0asm3_tbe ht0 hst hD hlam
  by_cases hf : s < 1 ∧ vmB x * (t * vmBe x - 1) ≤ (1 - s) * vmA x * (t * vmAl x - (s + t - 1))
  · obtain ⟨hn2, hn7, hz⟩ := j0disp_D05_hyps_IV_gen F hRA hd hs ht0 hst hD hlam hf.1 hf.2
    exact a131_D05 F hRA hd hs ht0 hst h4 h5 hf.1 hn2 hn7 hz
  · have hP2 : s < 1 → (1 - s) * vmA x * (t * vmAl x - (s + t - 1)) < vmB x * (t * vmBe x - 1) :=
      fun h => not_le.1 (fun h' => hf ⟨h, h'⟩)
    by_cases hz : (s + t - 1) * vmAl x * vmA x < (t - 1) * vmBe x * vmB x
    · exact a132_D35p_w F hRA hd hs ht0 hst h4 h5 hcor ht1 (j0disp_D35p_n6_gen ht0 hst ht1 hD hlam) hz
    · have hz' : (t - 1) * vmBe x * vmB x < (s + t - 1) * vmAl x * vmA x :=
        lt_of_le_of_ne (not_lt.1 hz) (fun h => hnotie h.symm)
      have hP6 : (t - 1) * vmB x * vmBe x < (s + t - 1) * vmA x * vmAl x := by nlinarith
      obtain ⟨w, hw, h2, hf6, hp, hq⟩ := j0w_exists hA hB hal0 hbe hs hm tbe hD hP2 hP6
      exact j0disp_cell F hRA hd hs ht0 hst h4 h5 hcor hw h2 hf6 hbg hp hq

end Minimality.T24.OSpec
