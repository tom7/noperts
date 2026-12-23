module

public import Minimality.Type24OffOB1J0II2Slab

/-!
# Type24OffOB1J0II2GL

J0 regime II chord-64 slab: J64GL F holds only on three strata (j0close_gl): S1 m(s-1)A > (t-1)B (valley premise fails), k = 0 (tie 2~5), S3 k < 0 and al A = be B; the disjuncts D3, D4 are identically false (X = -s Delta AB/t^2 < 0, Y = -AB Delta/t < 0, n7 . w25 < 0 when k > 0 by gamma <= 1), P > 0 kills the tie branch.  Elsewhere R43 (j0close_R43) applies.  TODO lint: hst unused (kept for the II2 tree's call sites).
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

private theorem jg_ip (a b c : ℝ³) (hab : ⟪a, b⟫ = 0) (hac : ⟪a, c⟫ = 0) (hbc : ⟪b, c⟫ = 0)
    (α β γ α' β' γ' : ℝ) :
    ⟪α • a + β • b + γ • c, α' • a + β' • b + γ' • c⟫ =
      α * α' * ⟪a, a⟫ + β * β' * ⟪b, b⟫ + γ * γ' * ⟪c, c⟫ := by
  have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm]; exact hab
  have hca : ⟪c, a⟫ = 0 := by rw [real_inner_comm]; exact hac
  have hcb : ⟪c, b⟫ = 0 := by rw [real_inner_comm]; exact hbc
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hab, hac,
    hbc, hba, hca, hcb]
  ring

/-- All the inner products of the chord-64 frame that `j0close_gl` needs. -/
theorem jg_coords (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hRA : J64RA64w x)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) :
    ⟪x 2 - x 5, x 5 - x 0⟫ = ((t * vmAl x - (s + t - 1)) * (s - 1) * vmA x + (t * vmBe x - 1) * vmB x) / t ^ 2 ∧
    ⟪x 2 - x 5, x 0 - x 3⟫ = ((t * vmAl x - (s + t - 1)) * vmA x - (t * vmBe x - 1) * vmB x) / t ∧
    ⟪x 3 - x 5, x 5 - x 0⟫ = ((t - 1) * vmB x - (s + t - 1) * (s - 1) * vmA x) / t ^ 2 ∧
    ⟪x 5 - x 4, x 0 - x 5⟫ = -((s + t - 1) * (s - 1) * vmA x + vmB x) / t ^ 2 ∧
    ⟪x 5 - x 4, x 0 - x 3⟫ = ((s + t - 1) * vmA x - vmB x) / t ∧
    ⟪x 5 - x 4, x 0 - x 4⟫ = (s + t - 1) * vmA x / t ∧
    ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x ∧
    ⟪x 2 - x 4, x 3 - x 0⟫ = vmBe x * vmB x - vmAl x * vmA x := by
  obtain ⟨hab, hac, hbc⟩ := jc_orth hRA hd
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have h5 := jc_x5 (x := x) ht0 hd
  have h2 := jc_x2 F hRA hd
  have ht : t ≠ 0 := ht0.ne'
  have e1 : x 2 - x 5 = (vmAl x - (s + t - 1) / t) • (x 0 - x 4) + (vmBe x - 1 / t) • (x 3 - x 4)
      + vmGa x • (x 6 - x 4) := by
    rw [show x 2 - x 5 = (x 2 - x 4) - (x 5 - x 4) by abel, h2, h5]; module
  have e2 : x 5 - x 0 = ((s - 1) / t) • (x 0 - x 4) + (1 / t) • (x 3 - x 4) + (0:ℝ) • (x 6 - x 4) := by
    have : x 5 - x 0 = (x 5 - x 4) - (x 0 - x 4) := by abel
    rw [this, h5]
    match_scalars <;> field_simp <;> ring
  have e3 : x 0 - x 3 = (1:ℝ) • (x 0 - x 4) + (-1:ℝ) • (x 3 - x 4) + (0:ℝ) • (x 6 - x 4) := by
    rw [show x 0 - x 3 = (x 0 - x 4) - (x 3 - x 4) by abel]; module
  have e4 : x 3 - x 5 = (-(s + t - 1) / t) • (x 0 - x 4) + (1 - 1 / t) • (x 3 - x 4)
      + (0:ℝ) • (x 6 - x 4) := by
    rw [show x 3 - x 5 = (x 3 - x 4) - (x 5 - x 4) by abel, h5]
    match_scalars <;> field_simp; ring
  have e5 : x 5 - x 4 = ((s + t - 1) / t) • (x 0 - x 4) + (1 / t) • (x 3 - x 4) + (0:ℝ) • (x 6 - x 4) := by
    rw [h5]; module
  have e6 : x 0 - x 5 = (-((s - 1) / t)) • (x 0 - x 4) + (-(1 / t)) • (x 3 - x 4) + (-(0:ℝ)) • (x 6 - x 4) := by
    rw [show x 0 - x 5 = -(x 5 - x 0) by abel, e2]; module
  have e7 : x 2 - x 4 = vmAl x • (x 0 - x 4) + vmBe x • (x 3 - x 4) + vmGa x • (x 6 - x 4) := h2
  have e8 : x 3 - x 0 = (-1:ℝ) • (x 0 - x 4) + (1:ℝ) • (x 3 - x 4) + (0:ℝ) • (x 6 - x 4) := by
    rw [show x 3 - x 0 = (x 3 - x 4) - (x 0 - x 4) by abel]; module
  have e9 : x 0 - x 4 = (1:ℝ) • (x 0 - x 4) + (0:ℝ) • (x 3 - x 4) + (0:ℝ) • (x 6 - x 4) := by module
  have hAA : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
  have hBB : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
  have key : ∀ y z : ℝ³, ∀ α β γ α' β' γ' : ℝ, y = α • (x 0 - x 4) + β • (x 3 - x 4) + γ • (x 6 - x 4) →
      z = α' • (x 0 - x 4) + β' • (x 3 - x 4) + γ' • (x 6 - x 4) →
      ⟪y, z⟫ = α * α' * vmA x + β * β' * vmB x + γ * γ' * vmC x := by
    intro y z α β γ α' β' γ' hy hz
    rw [hy, hz, jg_ip _ _ _ hab hac hbc]; rfl
  have hAl : ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x := by unfold vmAl; field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hAl, ?_⟩
  · rw [key _ _ _ _ _ _ _ _ e1 e2]; field_simp; ring
  · rw [key _ _ _ _ _ _ _ _ e1 e3]; field_simp; ring
  · rw [key _ _ _ _ _ _ _ _ e4 e2]; field_simp; ring
  · rw [key _ _ _ _ _ _ _ _ e5 e6]; field_simp; ring
  · rw [key _ _ _ _ _ _ _ _ e5 e3]; field_simp; ring
  · rw [key _ _ _ _ _ _ _ _ e5 e9]; field_simp; ring
  · rw [key _ _ _ _ _ _ _ _ e7 e8]; ring

/-- The facet `7` (`236`) in the frame. -/
private theorem jg_n7 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hRA : J64RA64w x)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) :
    ∃ g fa : ℝ, 0 < g ∧ vmAl x * fa = -(g * (vmBe x + vmGa x - 1)) ∧
      ⟪F.N 7, x 0 - x 5⟫ = -((s - 1) * fa + g) / t ∧ ⟪F.N 7, x 0 - x 3⟫ = fa - g := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have z2 : F.f 7 (x 2) = 0 := F.zero 7 2 (by decide)
  have z3 : F.f 7 (x 3) = 0 := F.zero 7 3 (by decide)
  have z6 : F.f 7 (x 6) = 0 := F.zero 7 6 (by decide)
  have ve := vm_expand F hc hRA.2.2 hd 7 2
  have hAl : ⟪x 2 - x 4, x 0 - x 4⟫ / vmA x = vmAl x := rfl
  have hBe : ⟪x 2 - x 4, x 3 - x 4⟫ / vmB x = vmBe x := rfl
  have hGa : ⟪x 2 - x 4, x 6 - x 4⟫ / vmC x = vmGa x := rfl
  rw [hAl, hBe, hGa, z2, z3, z6] at ve
  have h5 := jc_x5 (x := x) ht0 hd
  have ht : t ≠ 0 := ht0.ne'
  have i0 : ⟪F.N 7, x 0 - x 4⟫ = F.f 7 (x 0) - F.f 7 (x 4) := F.inner_sub 7 0 4
  have i3 : ⟪F.N 7, x 3 - x 4⟫ = -F.f 7 (x 4) := by rw [F.inner_sub, z3]; ring
  have i5 : ⟪F.N 7, x 5 - x 4⟫ = (s + t - 1) / t * (F.f 7 (x 0) - F.f 7 (x 4)) + 1 / t * (-F.f 7 (x 4)) := by
    rw [h5, inner_add_right, real_inner_smul_right, real_inner_smul_right, i0, i3]
  refine ⟨-F.f 7 (x 4), F.f 7 (x 0) - F.f 7 (x 4), by linarith, by linarith, ?_, ?_⟩
  · rw [show x 0 - x 5 = (x 0 - x 4) - (x 5 - x 4) by abel, inner_sub_right, i0, i5]
    field_simp; ring
  · rw [show x 0 - x 3 = (x 0 - x 4) - (x 3 - x 4) by abel, inner_sub_right, i0, i3]

private theorem jg_w25 (N : ℝ³) (P Q : ℝ) (hP : ⟪x 2 - x 5, x 5 - x 0⟫ = P) (hQ : ⟪x 2 - x 5, x 0 - x 3⟫ = Q) :
    ⟪N, w25 x⟫ = Q * ⟪N, x 0 - x 5⟫ + P * ⟪N, x 0 - x 3⟫ := by
  rw [j64g_iw25, hP, hQ]

/-- `X < 0` (handproofs C3). -/
private theorem jg_X {s t A B al be P Q : ℝ} (ht0 : 0 < t)
    (hP : P = ((t * al - (s + t - 1)) * (s - 1) * A + (t * be - 1) * B) / t ^ 2)
    (hQ : Q = ((t * al - (s + t - 1)) * A - (t * be - 1) * B) / t) :
    Q * (-((s + t - 1) * (s - 1) * A + B) / t ^ 2) + P * (((s + t - 1) * A - B) / t) =
      -(s * (al - (s + t - 1) * be) * A * B / t ^ 2) := by
  subst hP hQ
  field_simp
  ring

private theorem jg_Xneg {s t A B al be : ℝ} (ht0 : 0 < t) (hA : 0 < A) (hB : 0 < B) (hs : 0 < s)
    (hD : (s + t - 1) * be < al) : -(s * (al - (s + t - 1) * be) * A * B / t ^ 2) < 0 := by
  have : 0 < s * (al - (s + t - 1) * be) * A * B / t ^ 2 := by
    apply div_pos _ (by positivity)
    have : 0 < al - (s + t - 1) * be := by linarith
    positivity
  linarith

/-- `P > 0` (handproofs C1). -/
private theorem jg_Ppos {s t A B al be : ℝ} (ht1 : 1 < t) (hA : 0 < A) (hB : 0 < B) (hs1 : 1 < s)
    (hD : (s + t - 1) * be < al) (htb : 1 < t * be) :
    0 < ((t * al - (s + t - 1)) * (s - 1) * A + (t * be - 1) * B) / t ^ 2 := by
  have hm : 0 < s + t - 1 := by linarith
  have hbe : 0 < be := by nlinarith
  have hlam : 0 < t * al - (s + t - 1) := by nlinarith [mul_pos hm hbe]
  have : 0 < (t * al - (s + t - 1)) * (s - 1) * A + (t * be - 1) * B := by
    have h1 : 0 < s - 1 := by linarith
    have h2 : 0 < t * be - 1 := by linarith
    positivity
  positivity

/-- `Y < 0` (handproofs C2). -/
private theorem jg_Y {s t A B al be : ℝ} (ht0 : 0 < t) (hA : 0 < A) (hB : 0 < B)
    (hD : (s + t - 1) * be < al) :
    al * A * (((s + t - 1) * A - B) / t) + (be * B - al * A) * ((s + t - 1) * A / t) < 0 := by
  have : al * A * (((s + t - 1) * A - B) / t) + (be * B - al * A) * ((s + t - 1) * A / t) =
      -(A * B * (al - (s + t - 1) * be) / t) := by field_simp; ring
  rw [this]
  have : 0 < A * B * (al - (s + t - 1) * be) / t := by
    have : 0 < al - (s + t - 1) * be := by linarith
    positivity
  linarith

/-- `n7 . w25 < 0` for `k > 0` (handproofs C3), polynomial core. -/
private theorem jg_n7neg {s t al be ga P Q g fa : ℝ} (ht1 : 1 < t) (hs1 : 1 < s)
    (hD : (s + t - 1) * be < al) (htb : 1 < t * be) (hga : ga ≤ 1) (hbg : 1 < be + ga)
    (hP : 0 < P) (hg : 0 < g) (hfa : al * fa = -(g * (be + ga - 1))) (hk : 0 < Q) :
    Q * (-((s - 1) * fa + g) / t) + P * (fa - g) < 0 := by
  have ht0 : 0 < t := by linarith
  have hbe : 0 < be := by nlinarith
  have hm : 0 < s + t - 1 := by linarith
  have hal : 0 < al := by nlinarith
  have hr : 0 < be + ga - 1 := by linarith
  have hs' : (s - 1) * (be + ga - 1) < al := by nlinarith
  have h1 : al * (-((s - 1) * fa + g)) = g * ((s - 1) * (be + ga - 1) - al) := by
    linear_combination (-(s - 1)) * hfa
  have h2 : al * (fa - g) = -(g * (be + ga - 1 + al)) := by linear_combination hfa
  have h3 : al * (Q * (-((s - 1) * fa + g) / t) + P * (fa - g)) < 0 := by
    have : al * (Q * (-((s - 1) * fa + g) / t) + P * (fa - g)) =
        Q * (g * ((s - 1) * (be + ga - 1) - al)) / t + P * (-(g * (be + ga - 1 + al))) := by
      rw [← h1, ← h2]; ring
    rw [this]
    have a1 : Q * (g * ((s - 1) * (be + ga - 1) - al)) / t < 0 := by
      apply div_neg_of_neg_of_pos _ ht0
      have : g * ((s - 1) * (be + ga - 1) - al) < 0 := mul_neg_of_pos_of_neg hg (by linarith)
      exact mul_neg_of_pos_of_neg hk this
    have a2 : 0 < P * (g * (be + ga - 1 + al)) := by positivity
    linarith
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg hal.le hc]

theorem j0close_gl (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hcor : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (hD : (s + t - 1) * vmBe x < vmAl x) (hs1 : 1 < s) (ht1 : 1 < t) (htb : 1 < t * vmBe x) (hga : vmGa x ≤ 1)
    (hbg : 1 < vmBe x + vmGa x)
    (hG : J64GL F) : ¬ (⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) ∨ ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫ ∨ (⟪x 2, x 0 - x 3⟫ < ⟪x 5, x 0 - x 3⟫ ∧ ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) := by
  by_contra hN
  push Not at hN
  obtain ⟨hV3, hk0, hk1⟩ := hN
  obtain ⟨hA, hB, -⟩ := vm_ABC_pos F
  obtain ⟨cP, cQ, cV3, cX1, cX2, cY1, cY2, cY3⟩ := jg_coords F hRA hd ht0
  have hP : 0 < ⟪x 2 - x 5, x 5 - x 0⟫ := by
    rw [cP]; exact jg_Ppos ht1 hA hB hs1 hD htb
  have hV2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ := by
    have := inner_sub_left (x 2) (x 5) (x 5 - x 0) (𝕜 := ℝ)
    linarith
  have hQeq : ⟪x 2 - x 5, x 0 - x 3⟫ = ⟪x 2, x 0 - x 3⟫ - ⟪x 5, x 0 - x 3⟫ := inner_sub_left _ _ _
  have hX : ⟪x 5 - x 4, w25 x⟫ < 0 := by
    rw [j64g_iw25, cX1, cX2, cP, cQ, jg_X ht0 rfl rfl]
    exact jg_Xneg ht0 hA hB hs hD
  have hY : ⟪x 5 - x 4, w24 x⟫ < 0 := by
    rw [j64g_iw24, cY3, cY2, cY1, cX2]
    have := jg_Y (s := s) ht0 hA hB hD
    rw [cY2] at *
    linarith
  rcases hG hRA.1 hRA.2.1 hRA.2.2 h4 h5 hcor hV2 hV3 with h | h | h | h
  · exact hk0 h
  · exact hk1 h.1 h.2
  · obtain ⟨h25, h26, hh⟩ := h
    have hQ : 0 < ⟪x 2 - x 5, x 0 - x 3⟫ := by linarith
    rcases hh with hh | hh | hh
    · linarith
    · linarith [hh.1]
    · rcases hh.2 with hh | hh
      · obtain ⟨g, fa, hg, hfa, i5, i3⟩ := jg_n7 F hRA hd ht0
        rw [jg_w25 (F.N 7) _ _ rfl rfl, i5, i3] at hh
        have := jg_n7neg ht1 hs1 hD htb hga hbg hP hg hfa hQ
        linarith
      · linarith [hh.1]
  · rcases h.2.2.2 with hh | hh
    · linarith
    · linarith [hh.2]

end Minimality.T24.OSpec
