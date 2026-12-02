module

public import Minimality.Type24OffOB1K0PR

/-!
# Type24OffOB1K0VS

Right-angle chord-64 residue of ResK0K (Carbon A126 items 1-2, exact-checked in nopert229 notes/RISK-OFFOB1-1201.md A126 CHECK 1: 166212 / 41306 fresh points, every step): lexAny_of_vacstar (V_AC-star = lex(C e_A - mu_* A e_C, +e_B, e_A), mu_* strictly between C/A and alpha_2/gamma_2 by Id-B1-ag) and lexAny_of_vbc5 (V_BC with only its five level-1 facet signs as hypotheses). vs_idB1 is now proved by pure algebra. Let u = x1-x4, v = x2-x4, q = x3-x4, V = det3(x0-x4, x3-x4, x6-x4), D4 = b4(1-a5-c5) + b5(a4+c4-1), and X = alpha2 gamma1 - alpha1 gamma2. In the orthogonal frame (x0-x4, x3-x4, x6-x4), vm_span gives det3(u, v, q) = X * V (via det3_comb). The oblique frame at x1 gives det3(u, v, q) = -beta * det24 with beta = a4 c3 - a3 c4 (this is the B1 quantity). It also gives det3(x0-x4, x5-x4, x6-x4) = -D4 * det24 (a 3x3 minor). hdec gives V = t * det3(x0-x4, x5-x4, x6-x4). So X t D4 = beta, and X < 0 because beta < 0 (B1), t > 0 and D4 > 0, with det24 nonzero (T.det_ne). D4 > 0 comes from facet 046: T.side046 and T.t046.neg at vertices 5 and 1, plus T.eq4 and X2_pos at vertex 4. New lemmas: vs_fr, vs_p, vs_r, vs_v1, vs_v2, vs_vol_det, vs_V5, vs_T, vs_D4_pos. (workflow ra-vs-v4: haiku:PARTIAL -> sonnet:PROVED).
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

/-- `alpha_1 = <x1 - x4, e_A> / A`. -/
noncomputable def vsAl1 (x : Fin 7 → ℝ³) : ℝ := ⟪x 1 - x 4, x 0 - x 4⟫ / vmA x
/-- `gamma_1 = <x1 - x4, e_C> / C`. -/
noncomputable def vsGa1 (x : Fin 7 → ℝ³) : ℝ := ⟪x 1 - x 4, x 6 - x 4⟫ / vmC x
/-- `mu_*` of A126 (two cases `gamma_2 <= gamma_1`, `gamma_2 > gamma_1`); lies in `(C/A, alpha_2/gamma_2)` by Id-B1-ag. -/
noncomputable def vsMu (x : Fin 7 → ℝ³) : ℝ :=
  if vmGa x ≤ vsGa1 x then (vmC x / vmA x + vmAl x / vmGa x) / 2
  else (max (vmC x / vmA x) ((vmAl x - vsAl1 x) / (vmGa x - vsGa1 x)) + vmAl x / vmGa x) / 2
/-- Level-1 vector `C e_A - mu_* A e_C`. -/
noncomputable def vsU (x : Fin 7 → ℝ³) : ℝ³ := vmC x • (x 0 - x 4) - (vsMu x * vmA x) • (x 6 - x 4)
/-- Levels `lex(vsU, +e_B, +e_A)`. -/
def vsL : Fin 3 → Lev := ![.free, .pair 3 4, .pair 0 4]
noncomputable def vsFr (x : Fin 7 → ℝ³) : Fin 3 → ℝ³ := ![vsU x, 0, 0]
def vsRim4 : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
def vsRim5 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]

theorem vs_fr (F : S0xFac 9 s0x_S24 x) (v w : Fin 7) :
    x v - x w = (oblX0 x v - oblX0 x w) • (x 0 - x 1) + (oblX2 x v - oblX2 x w) • (x 2 - x 1) +
      (oblX6 x v - oblX6 x w) • (x 6 - x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have h := T.rep v
  have h' := T.rep w
  rw [h, h']
  module

theorem vs_p (F : S0xFac 9 s0x_S24 x) :
    x 0 - x 4 = (1 - oblX0 x 4) • (x 0 - x 1) + (-oblX2 x 4) • (x 2 - x 1) + (-oblX6 x 4) • (x 6 - x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have h := T.rep 4
  rw [h]
  module

theorem vs_r (F : S0xFac 9 s0x_S24 x) :
    x 6 - x 4 = (-oblX0 x 4) • (x 0 - x 1) + (-oblX2 x 4) • (x 2 - x 1) + (1 - oblX6 x 4) • (x 6 - x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have h := T.rep 4
  rw [h]
  module

theorem vs_v1 (F : S0xFac 9 s0x_S24 x) :
    x 1 - x 4 = (-oblX0 x 4) • (x 0 - x 1) + (-oblX2 x 4) • (x 2 - x 1) + (-oblX6 x 4) • (x 6 - x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have h := T.rep 4
  rw [h]
  module

theorem vs_v2 (F : S0xFac 9 s0x_S24 x) :
    x 2 - x 4 = (-oblX0 x 4) • (x 0 - x 1) + (1 - oblX2 x 4) • (x 2 - x 1) + (-oblX6 x 4) • (x 6 - x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have h := T.rep 4
  rw [h]
  module

theorem vs_vol_det (a b c : ℝ³) : vol3 a b c = det3 a b c := by
  simp only [det3_expand, vol3]; ring

/-- `vol(x0-x4, x5-x4, x6-x4) = -D4 det24`. -/
theorem vs_V5 (F : S0xFac 9 s0x_S24 x) :
    det3 (x 0 - x 4) (x 5 - x 4) (x 6 - x 4) =
      -(oblX2 x 4 * (1 - oblX0 x 5 - oblX6 x 5) + oblX2 x 5 * (oblX0 x 4 + oblX6 x 4 - 1)) * det24 x := by
  rw [vs_p F, vs_fr F 5 4, vs_r F, Minimality.T24.M4.det3_frame]
  ring

/-- `vol(x1-x4, x2-x4, x3-x4) = -beta det24`. -/
theorem vs_T (F : S0xFac 9 s0x_S24 x) :
    det3 (x 1 - x 4) (x 2 - x 4) (x 3 - x 4) =
      -(oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4) * det24 x := by
  rw [vs_v1 F, vs_v2 F, vs_fr F 3 4, Minimality.T24.M4.det3_frame]
  ring

theorem vs_D4_pos (F : S0xFac 9 s0x_S24 x) :
    0 < oblX2 x 4 * (1 - oblX0 x 5 - oblX6 x 5) + oblX2 x 5 * (oblX0 x 4 + oblX6 x 4 - 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have b4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have s5 := T.side046 5
  have f5 := T.t046.neg 5 (by decide)
  have f1 := T.t046.neg 1 (by decide)
  have e4 := T.eq4
  have hk : 0 < 1 - (oblX0 x 5 + oblX6 x 5 - omega4 x * oblX2 x 5) := by
    by_contra hn
    push Not at hn
    rw [s5] at f5
    nlinarith
  have : omega4 x * oblX2 x 5 > oblX0 x 5 + oblX6 x 5 - 1 := by linarith
  have e4' : omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1 := by linarith
  have h6 := mul_pos b4 (sub_pos.2 this)
  have h7 : oblX2 x 4 * (1 - oblX0 x 5 - oblX6 x 5) + oblX2 x 5 * (oblX0 x 4 + oblX6 x 4 - 1) =
      oblX2 x 4 * (omega4 x * oblX2 x 5 - (oblX0 x 5 + oblX6 x 5 - 1)) := by
    linear_combination (-oblX2 x 5) * e4'
  rw [h7]; exact h6


theorem vs_idB1 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) :
    vmAl x * vsGa1 x < vsAl1 x * vmGa x := by
  have T := Minimality.T24.M4.type24OfFac F
  have hD := T.det_ne
  have hq : x 3 - x 4 = t • (x 5 - x 4) + (1 - s - t) • (x 0 - x 4) := by
    linear_combination (norm := module) hdec
  have hV : det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) = t * det3 (x 0 - x 4) (x 5 - x 4) (x 6 - x 4) := by
    rw [hq]
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have key := det3_comb (x 0 - x 4) (x 3 - x 4) (x 6 - x 4)
    (⟪x 1 - x 4, x 0 - x 4⟫ / vmA x) (⟪x 1 - x 4, x 3 - x 4⟫ / vmB x) (⟪x 1 - x 4, x 6 - x 4⟫ / vmC x)
    (⟪x 2 - x 4, x 0 - x 4⟫ / vmA x) (⟪x 2 - x 4, x 3 - x 4⟫ / vmB x) (⟪x 2 - x 4, x 6 - x 4⟫ / vmC x)
    0 1 0
  have e1 := vm_span F hc hRA hdec (x 1 - x 4)
  have e2 := vm_span F hc hRA hdec (x 2 - x 4)
  have e3 : x 3 - x 4 = (0:ℝ) • (x 0 - x 4) + (1:ℝ) • (x 3 - x 4) + (0:ℝ) • (x 6 - x 4) := by module
  rw [← e1, ← e2, ← e3] at key
  rw [vs_vol_det] at key
  have hX : det3 (x 1 - x 4) (x 2 - x 4) (x 3 - x 4) =
      (vmAl x * vsGa1 x - vsAl1 x * vmGa x) * det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) := by
    rw [key]; unfold vmAl vmGa vsAl1 vsGa1; ring
  rw [vs_T F, hV, vs_V5 F] at hX
  have hD4 := vs_D4_pos F
  set X := vmAl x * vsGa1 x - vsAl1 x * vmGa x with hXdef
  have h2 : (X * (t * (oblX2 x 4 * (1 - oblX0 x 5 - oblX6 x 5) + oblX2 x 5 * (oblX0 x 4 + oblX6 x 4 - 1))) -
      (oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4)) * det24 x = 0 := by linear_combination hX
  have h3 := (mul_eq_zero.mp h2).resolve_right hD
  have h4 : 0 < t * (oblX2 x 4 * (1 - oblX0 x 5 - oblX6 x 5) + oblX2 x 5 * (oblX0 x 4 + oblX6 x 4 - 1)) :=
    mul_pos ht0 hD4
  have : X < 0 := by
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hn h4.le]
  linarith

/-! ### Basic expansions -/

theorem vs_inner (y : ℝ³) :
    ⟪y, vsU x⟫ = vmC x * ⟪y, x 0 - x 4⟫ - (vsMu x * vmA x) * ⟪y, x 6 - x 4⟫ := by
  unfold vsU
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]

theorem vs_g3 {s t : ℝ} (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : ⟪x 3 - x 4, vsU x⟫ = 0 := by
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  have hBA : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hRA
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  rw [vs_inner, hBA, hBC]; ring

theorem vs_g0 {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 0 - x 4, vsU x⟫ = vmC x * vmA x := by
  obtain ⟨hCA, -⟩ := vm_orth hc hdec
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  rw [vs_inner, hAC]; unfold vmA; ring

theorem vs_g1 (F : S0xFac 9 s0x_S24 x) :
    ⟪x 1 - x 4, vsU x⟫ = vmC x * (vsAl1 x * vmA x) - (vsMu x * vmA x) * (vsGa1 x * vmC x) := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have h1 : ⟪x 1 - x 4, x 0 - x 4⟫ = vsAl1 x * vmA x := by
    unfold vsAl1; exact (div_mul_cancel₀ _ hA.ne').symm
  have h2 : ⟪x 1 - x 4, x 6 - x 4⟫ = vsGa1 x * vmC x := by
    unfold vsGa1; exact (div_mul_cancel₀ _ hC.ne').symm
  rw [vs_inner, h1, h2]

theorem vs_g2 (F : S0xFac 9 s0x_S24 x) :
    ⟪x 2 - x 4, vsU x⟫ = vmC x * (vmAl x * vmA x) - (vsMu x * vmA x) * (vmGa x * vmC x) := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have h1 : ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x := by
    unfold vmAl; exact (div_mul_cancel₀ _ hA.ne').symm
  have h2 : ⟪x 2 - x 4, x 6 - x 4⟫ = vmGa x * vmC x := by
    unfold vmGa; exact (div_mul_cancel₀ _ hC.ne').symm
  rw [vs_inner, h1, h2]

/-! ### mu_* -/

theorem vs_mu_case1 (h : vmGa x ≤ vsGa1 x) :
    vsMu x = (vmC x / vmA x + vmAl x / vmGa x) / 2 := by
  unfold vsMu; rw [if_pos h]

theorem vs_mu_case2 (h : ¬ vmGa x ≤ vsGa1 x) :
    vsMu x = (max (vmC x / vmA x) ((vmAl x - vsAl1 x) / (vmGa x - vsGa1 x)) + vmAl x / vmGa x) / 2 := by
  unfold vsMu; rw [if_neg h]

theorem vs_mu_props (hid : vmAl x * vsGa1 x < vsAl1 x * vmGa x) (hreg : vmC x / vmA x < vmAl x / vmGa x)
    (hga : 0 < vmGa x) :
    vmC x / vmA x < vsMu x ∧ vsMu x * vmGa x < vmAl x ∧
      0 < vsAl1 x - vmAl x + vsMu x * (vmGa x - vsGa1 x) := by
  by_cases h : vmGa x ≤ vsGa1 x
  · rw [vs_mu_case1 h]
    set r := vmAl x / vmGa x with hr
    have hr' : r * vmGa x = vmAl x := div_mul_cancel₀ _ hga.ne'
    have e : r * vsGa1 x * vmGa x = vmAl x * vsGa1 x := by rw [mul_right_comm, hr']
    have h2 : r * vsGa1 x < vsAl1 x := lt_of_mul_lt_mul_right (by linarith) hga.le
    have hm1 : (vmC x / vmA x + r) / 2 < r := by linarith
    refine ⟨by linarith, ?_, ?_⟩
    · have := mul_lt_mul_of_pos_right hm1 hga
      linarith
    · have hm2 : 0 ≤ (r - (vmC x / vmA x + r) / 2) * (vsGa1 x - vmGa x) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [hm2, hr', h2]
  · rw [vs_mu_case2 h]
    have hlt : vsGa1 x < vmGa x := not_le.1 h
    set r := vmAl x / vmGa x with hr
    set q := (vmAl x - vsAl1 x) / (vmGa x - vsGa1 x) with hq
    have hr' : r * vmGa x = vmAl x := div_mul_cancel₀ _ hga.ne'
    have hqg : q * (vmGa x - vsGa1 x) = vmAl x - vsAl1 x := div_mul_cancel₀ _ (sub_pos.2 hlt).ne'
    have hqr : q < r := by
      rw [hq, hr, div_lt_div_iff₀ (sub_pos.2 hlt) hga]
      nlinarith [hid]
    have hM2 : max (vmC x / vmA x) q < r := max_lt hreg hqr
    have hM1 : vmC x / vmA x ≤ max (vmC x / vmA x) q := le_max_left _ _
    have hM3 : q ≤ max (vmC x / vmA x) q := le_max_right _ _
    set M := max (vmC x / vmA x) q with hM
    refine ⟨by linarith, ?_, ?_⟩
    · have hm1 : (M + r) / 2 < r := by linarith
      have := mul_lt_mul_of_pos_right hm1 hga
      linarith
    · have hmq : q < (M + r) / 2 := by linarith
      have := mul_pos (sub_pos.2 hmq) (sub_pos.2 hlt)
      nlinarith [hqg]

/-! ### Facet values of the level-1 vector -/

theorem vs_f1 (F : S0xFac 9 s0x_S24 x) (hmu : vmC x < vsMu x * vmA x) : ⟪F.N 1, vsU x⟫ < 0 := by
  rw [vs_inner, F.inner_sub 1 0 4, F.inner_sub 1 6 4, F.zero 1 0 (by decide), F.zero 1 6 (by decide)]
  have f4 : F.f 1 (x 4) < 0 := F.neg 1 4 (by decide)
  nlinarith [mul_pos (neg_pos.2 f4) (sub_pos.2 hmu)]

theorem vs_f2_g (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hDK : k0DK x ≤ 0) (hmu0 : 0 < vsMu x) (hA : 0 < vmA x) (hC : 0 < vmC x) :
    0 < ⟪F.N 2, vsU x⟫ := by
  have f4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have f6 : F.f 2 (x 6) < 0 := F.neg 2 6 (by decide)
  have S := k0_S48_2 F hkJ
  have hcn : F.f 2 (x 6) - F.f 2 (x 4) ≤ 0 := by
    rw [← F.inner_sub]
    by_contra hn
    nlinarith [mul_pos (vm_a5_pos F) (not_le.1 hn), mul_nonneg (neg_nonneg.2 hDK) (neg_pos.2 f6).le]
  rw [vs_inner, F.inner_sub 2 0 4, F.inner_sub 2 6 4, F.zero 2 0 (by decide)]
  nlinarith [mul_pos hC (neg_pos.2 f4), mul_nonneg (mul_pos hmu0 hA).le (neg_nonneg.2 hcn)]

theorem vs_f2 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hDK : k0DK x < 0) (hmu0 : 0 < vsMu x) (hA : 0 < vmA x) (hC : 0 < vmC x) :
    0 < ⟪F.N 2, vsU x⟫ := vs_f2_g F hkJ hDK.le hmu0 hA hC

theorem vs_f3 (F : S0xFac 9 s0x_S24 x) (hmu0 : 0 < vsMu x) (hA : 0 < vmA x) :
    0 < ⟪F.N 3, vsU x⟫ := by
  have f6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  rw [vs_inner, F.inner_sub 3 0 4, F.inner_sub 3 6 4, F.zero 3 0 (by decide), F.zero 3 4 (by decide)]
  nlinarith [mul_pos (mul_pos hmu0 hA) (neg_pos.2 f6)]

theorem vs_f4 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 4, vsU x⟫ = 0 := by
  rw [vs_inner, F.inner_sub 4 0 4, F.inner_sub 4 6 4, F.zero 4 0 (by decide), F.zero 4 4 (by decide),
    F.zero 4 6 (by decide)]
  ring

theorem vs_f5 (F : S0xFac 9 s0x_S24 x) (hmuA : vmC x < vsMu x * vmA x) (ha4 : 0 < oblX0 x 4) (hC : 0 < vmC x) :
    ⟪F.N 5, vsU x⟫ < 0 := by
  have e := fac_eval F 5 4
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
  have c4 : F.f 5 (x 4) = oblX0 x 4 * F.f 5 (x 0) := by rw [e]; ring
  have f0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  rw [vs_inner, F.inner_sub 5 0 4, F.inner_sub 5 6 4, F.zero 5 6 (by decide), c4]
  have hX : 0 < (vsMu x * vmA x - vmC x) * oblX0 x 4 + vmC x := by
    nlinarith [mul_pos (sub_pos.2 hmuA) ha4]
  nlinarith [mul_neg_of_neg_of_pos f0 hX]

theorem vs_f6_g (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    {s t : ℝ} (hs : 0 < s) (ht1 : 1 ≤ t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hDK : k0DK x ≤ 0) (hstr : 1 < t ∨ k0DK x < 0) (hmu0 : 0 < vsMu x) (hA : 0 < vmA x) (hC : 0 < vmC x) :
    0 < ⟪F.N 6, vsU x⟫ := by
  have f6 : F.f 6 (x 6) < 0 := F.neg 6 6 (by decide)
  have f0 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  have S := k0_S48_6 F hkJ
  have hcn : ⟪F.N 6, x 6 - x 4⟫ ≤ 0 := by
    by_contra hn
    nlinarith [mul_pos (vm_a5_pos F) (not_le.1 hn), mul_nonneg (neg_nonneg.2 hDK) (neg_pos.2 f6).le]
  have hv := v4063_vec5 (x := x) hdec
  have e3 : ⟪F.N 6, x 3 - x 5⟫ = 0 := by
    rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring
  have e1 : ⟪F.N 6, x 0 - x 5⟫ = F.f 6 (x 0) := by
    rw [F.inner_sub, F.zero 6 5 (by decide)]; ring
  have e2 : ⟪F.N 6, x 4 - x 0⟫ = -⟪F.N 6, x 0 - x 4⟫ := by
    rw [← inner_neg_right, neg_sub]
  have e5 : ⟪F.N 6, x 3 - x 5⟫ = (1 - t) * ⟪F.N 6, x 0 - x 5⟫ + s * ⟪F.N 6, x 4 - x 0⟫ := by
    rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [e1, e3, e2] at e5
  have key : s * ⟪F.N 6, x 0 - x 4⟫ = (t - 1) * (-F.f 6 (x 0)) := by linear_combination e5
  have hge : 0 ≤ ⟪F.N 6, x 0 - x 4⟫ := by
    have : 0 ≤ s * ⟪F.N 6, x 0 - x 4⟫ := by
      rw [key]; exact mul_nonneg (sub_nonneg.2 ht1) (neg_nonneg.2 f0.le)
    by_contra hn
    nlinarith [mul_pos hs (neg_pos.2 (not_le.1 hn))]
  rw [vs_inner]
  rcases hstr with h1 | h1
  · have hgt : 0 < ⟪F.N 6, x 0 - x 4⟫ := by
      have : 0 < s * ⟪F.N 6, x 0 - x 4⟫ := by
        rw [key]; exact mul_pos (sub_pos.2 h1) (neg_pos.2 f0)
      by_contra hn
      nlinarith [mul_nonneg hs.le (neg_nonneg.2 (not_lt.1 hn))]
    nlinarith [mul_pos hC hgt, mul_nonneg (mul_pos hmu0 hA).le (neg_nonneg.2 hcn)]
  · have hcn' : ⟪F.N 6, x 6 - x 4⟫ < 0 := by
      by_contra hn
      nlinarith [mul_nonneg (vm_a5_pos F).le (not_lt.1 hn), mul_pos (neg_pos.2 h1) (neg_pos.2 f6)]
    nlinarith [mul_nonneg hC.le hge, mul_pos (mul_pos hmu0 hA) (neg_pos.2 hcn')]

theorem vs_f6 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    {s t : ℝ} (hs : 0 < s) (ht1 : 1 ≤ t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hDK : k0DK x < 0) (hmu0 : 0 < vsMu x) (hA : 0 < vmA x) (hC : 0 < vmC x) :
    0 < ⟪F.N 6, vsU x⟫ := vs_f6_g F hkJ hs ht1 hdec hDK.le (Or.inr hDK) hmu0 hA hC

theorem vs_f7 (F : S0xFac 9 s0x_S24 x) (h7 : F.f 7 (x 0) < F.f 7 (x 4)) (hmuA0 : 0 < vsMu x * vmA x)
    (hC : 0 < vmC x) : ⟪F.N 7, vsU x⟫ < 0 := by
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  rw [vs_inner, F.inner_sub 7 0 4, F.inner_sub 7 6 4, F.zero 7 6 (by decide)]
  nlinarith [mul_pos hC (sub_pos.2 h7), mul_pos hmuA0 (neg_pos.2 f4)]

theorem vs_f8 (F : S0xFac 9 s0x_S24 x) (hC : 0 < vmC x) : ⟪F.N 8, vsU x⟫ < 0 := by
  have f0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  rw [vs_inner, F.inner_sub 8 0 4, F.inner_sub 8 6 4, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]
  nlinarith [mul_pos hC (neg_pos.2 f0)]

theorem vs_f0pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 0, x 0 - x 4⟫ := by
  rw [F.inner_sub 0 0 4, F.zero 0 0 (by decide)]
  have := F.neg 0 4 (by decide)
  linarith

/-- Lex sign of a triple with positive last entry: the triple or its negation is lex-positive. -/
theorem vs_lex_split (a b c : ℝ) (hc : 0 < c) : LexPos3 a b c ∨ LexPos3 (-a) (-b) (-c) := by
  unfold LexPos3
  rcases lt_trichotomy a 0 with ha | ha | ha
  · right; left; linarith
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · right; right; exact ⟨by linarith, Or.inl (by linarith)⟩
    · left; right; exact ⟨ha, Or.inr ⟨hb, hc⟩⟩
    · left; right; exact ⟨ha, Or.inl hb⟩
  · left; left; exact ha

/-! ### Depth chain -/

theorem vs_dep43 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    LexLt3 (lexZ F vsL (vsFr x) 4) (lexZ F vsL (vsFr x) 3) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have e3 := vs_g3 (s := s) (t := t) hc hRA hdec
  have r3 : ⟪x 3, vsU x⟫ - ⟪x 4, vsU x⟫ = 0 := by rw [← inner_sub_left]; exact e3
  have rB : ⟪x 3, x 3 - x 4⟫ - ⟪x 4, x 3 - x 4⟫ = vmB x := by rw [← inner_sub_left]; rfl
  show LexLt3 (⟪x 4, vsU x⟫, ⟪x 4, x 3 - x 4⟫, ⟪x 4, x 0 - x 4⟫)
    (⟪x 3, vsU x⟫, ⟪x 3, x 3 - x 4⟫, ⟪x 3, x 0 - x 4⟫)
  unfold LexLt3 LexPos3
  dsimp only
  right
  exact ⟨by linarith, Or.inl (by linarith)⟩

theorem vs_dep32 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hmhi : vsMu x * vmGa x < vmAl x) :
    LexLt3 (lexZ F vsL (vsFr x) 3) (lexZ F vsL (vsFr x) 2) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have e3 := vs_g3 (s := s) (t := t) hc hRA hdec
  have e2 := vs_g2 F
  have r2 : ⟪x 2, vsU x⟫ - ⟪x 4, vsU x⟫ = vmC x * (vmAl x * vmA x) - (vsMu x * vmA x) * (vmGa x * vmC x) := by
    rw [← inner_sub_left]; exact e2
  have r3 : ⟪x 3, vsU x⟫ - ⟪x 4, vsU x⟫ = 0 := by rw [← inner_sub_left]; exact e3
  have key : vmC x * (vmAl x * vmA x) - (vsMu x * vmA x) * (vmGa x * vmC x)
      = (vmA x * vmC x) * (vmAl x - vsMu x * vmGa x) := by ring
  have pos : 0 < (vmA x * vmC x) * (vmAl x - vsMu x * vmGa x) := mul_pos (mul_pos hA hC) (sub_pos.2 hmhi)
  show LexLt3 (⟪x 3, vsU x⟫, ⟪x 3, x 3 - x 4⟫, ⟪x 3, x 0 - x 4⟫)
    (⟪x 2, vsU x⟫, ⟪x 2, x 3 - x 4⟫, ⟪x 2, x 0 - x 4⟫)
  unfold LexLt3 LexPos3
  dsimp only
  left
  linarith

theorem vs_dep30 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    LexLt3 (lexZ F vsL (vsFr x) 3) (lexZ F vsL (vsFr x) 0) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have e3 := vs_g3 (s := s) (t := t) hc hRA hdec
  have e0 := vs_g0 (s := s) (t := t) F hc hdec
  have r0 : ⟪x 0, vsU x⟫ - ⟪x 4, vsU x⟫ = vmC x * vmA x := by rw [← inner_sub_left]; exact e0
  have r3 : ⟪x 3, vsU x⟫ - ⟪x 4, vsU x⟫ = 0 := by rw [← inner_sub_left]; exact e3
  have pos : 0 < vmC x * vmA x := mul_pos hC hA
  show LexLt3 (⟪x 3, vsU x⟫, ⟪x 3, x 3 - x 4⟫, ⟪x 3, x 0 - x 4⟫)
    (⟪x 0, vsU x⟫, ⟪x 0, x 3 - x 4⟫, ⟪x 0, x 0 - x 4⟫)
  unfold LexLt3 LexPos3
  dsimp only
  left
  linarith

theorem vs_dep40 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    LexLt3 (lexZ F vsL (vsFr x) 4) (lexZ F vsL (vsFr x) 0) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have e0 := vs_g0 (s := s) (t := t) F hc hdec
  have r0 : ⟪x 0, vsU x⟫ - ⟪x 4, vsU x⟫ = vmC x * vmA x := by rw [← inner_sub_left]; exact e0
  have pos : 0 < vmC x * vmA x := mul_pos hC hA
  show LexLt3 (⟪x 4, vsU x⟫, ⟪x 4, x 3 - x 4⟫, ⟪x 4, x 0 - x 4⟫)
    (⟪x 0, vsU x⟫, ⟪x 0, x 3 - x 4⟫, ⟪x 0, x 0 - x 4⟫)
  unfold LexLt3 LexPos3
  dsimp only
  left
  linarith

theorem vs_dep21 (F : S0xFac 9 s0x_S24 x) (hmhi : vsMu x * vmGa x < vmAl x)
    (hE : 0 < vsAl1 x - vmAl x + vsMu x * (vmGa x - vsGa1 x)) :
    LexLt3 (lexZ F vsL (vsFr x) 2) (lexZ F vsL (vsFr x) 1) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have e1 := vs_g1 F
  have e2 := vs_g2 F
  have r1 : ⟪x 1, vsU x⟫ - ⟪x 4, vsU x⟫ =
      vmC x * (vsAl1 x * vmA x) - (vsMu x * vmA x) * (vsGa1 x * vmC x) := by
    rw [← inner_sub_left]; exact e1
  have r2 : ⟪x 2, vsU x⟫ - ⟪x 4, vsU x⟫ = vmC x * (vmAl x * vmA x) - (vsMu x * vmA x) * (vmGa x * vmC x) := by
    rw [← inner_sub_left]; exact e2
  have key : (vmC x * (vsAl1 x * vmA x) - (vsMu x * vmA x) * (vsGa1 x * vmC x))
      - (vmC x * (vmAl x * vmA x) - (vsMu x * vmA x) * (vmGa x * vmC x))
      = (vmA x * vmC x) * (vsAl1 x - vmAl x + vsMu x * (vmGa x - vsGa1 x)) := by ring
  have pos := mul_pos (mul_pos hA hC) hE
  show LexLt3 (⟪x 2, vsU x⟫, ⟪x 2, x 3 - x 4⟫, ⟪x 2, x 0 - x 4⟫)
    (⟪x 1, vsU x⟫, ⟪x 1, x 3 - x 4⟫, ⟪x 1, x 0 - x 4⟫)
  unfold LexLt3 LexPos3
  dsimp only
  left
  linarith

/-! ### The view `lex(vsU, +e_B, +e_A)` closes `V_AC-star` (without Id-B1-ag as a hypothesis) -/

/-- `V_AC-star` with the Id-B1-ag inequality as a hypothesis (`_w` variant; `hB1`, `hB3`, `ht0`, `hst` dropped:
used only through `vs_idB1`, or not at all). -/
theorem lexAny_of_vacstar_w_g (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s)
    (hDK : k0DK x ≤ 0) (ht1 : 1 ≤ t) (hstr : 1 < t ∨ k0DK x < 0)
    (h7 : F.f 7 (x 0) < F.f 7 (x 4))
    (hreg : vmC x / vmA x < vmAl x / vmGa x)
    (hid : vmAl x * vsGa1 x < vsAl1 x * vmGa x) : Gen.LexAny F := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hga := vm_gamma_pos F hc hRA hdec
  have ha4 := vm_a4_pos F
  obtain ⟨hmlo, hmhi, hE⟩ := vs_mu_props hid hreg hga
  have hmuA : vmC x < vsMu x * vmA x := by rwa [div_lt_iff₀ hA] at hmlo
  have hmu0 : 0 < vsMu x := lt_trans (div_pos hC hA) hmlo
  have hmuA0 : 0 < vsMu x * vmA x := mul_pos hmu0 hA
  have f1 := vs_f1 F hmuA
  have f2 := vs_f2_g F hkJ hDK hmu0 hA hC
  have f3 := vs_f3 F hmu0 hA
  have f4 := vs_f4 F
  have f4b := vm_f4b F
  have f5 := vs_f5 F hmuA ha4 hC
  have f6 := vs_f6_g F hkJ hs ht1 hdec hDK hstr hmu0 hA hC
  have f7 := vs_f7 F h7 hmuA0 hC
  have f8 := vs_f8 F hC
  have f0pos := vs_f0pos F
  have d43 := vs_dep43 F hc hRA hdec
  have d32 := vs_dep32 F hc hRA hdec hmhi
  have d30 := vs_dep30 F hc hRA hdec
  have d21 := vs_dep21 F hmhi hE
  have d40 := vs_dep40 F hc hdec
  have l4 : LexPos3 (-⟪F.N 4, vsU x⟫) (-⟪F.N 4, x 3 - x 4⟫) (-⟪F.N 4, x 0 - x 4⟫) :=
    Or.inr ⟨by rw [f4]; ring, Or.inl (by linarith)⟩
  rcases vs_lex_split _ _ _ f0pos with hP | hN
  · refine lexAny_of_view F vsL (vsFr x) vsRim5 ({0, 2, 3, 6} : Finset (Fin 9)) ({1, 4, 5, 7, 8} : Finset (Fin 9))
      [(1, 0, .neg), (2, 0, .pos), (3, 0, .pos), (4, 0, .zero), (5, 0, .neg), (6, 0, .pos), (7, 0, .neg),
        (8, 0, .neg)]
      ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ [] trivial [(0, true), (4, false)] ⟨hP, l4⟩
      [[(4, 3)], [(3, 2)], [(2, 1)], [(4, 0)]] ⟨d43, d32, d21, d40⟩ (by decide)
  · refine lexAny_of_view F vsL (vsFr x) vsRim4 ({2, 3, 6} : Finset (Fin 9)) ({0, 1, 4, 5, 7, 8} : Finset (Fin 9))
      [(1, 0, .neg), (2, 0, .pos), (3, 0, .pos), (4, 0, .zero), (5, 0, .neg), (6, 0, .pos), (7, 0, .neg),
        (8, 0, .neg)]
      ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ [] trivial [(0, false), (4, false)] ⟨hN, l4⟩
      [[(4, 3)], [(3, 2)], [(3, 0)]] ⟨d43, d32, d30⟩ (by decide)

theorem lexAny_of_vacstar_w (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s)
    (hDK : k0DK x < 0) (ht1 : 1 ≤ t)
    (h7 : F.f 7 (x 0) < F.f 7 (x 4))
    (hreg : vmC x / vmA x < vmAl x / vmGa x)
    (hid : vmAl x * vsGa1 x < vsAl1 x * vmGa x) : Gen.LexAny F :=
  lexAny_of_vacstar_w_g F hkJ hc hRA hdec hs hDK.le ht1 (Or.inr hDK) h7 hreg hid

/-- `V_AC-star`, general: `hst`, `hB3` dropped (not used), `DK <= 0` with `1 < t` or `DK < 0`. -/
theorem lexAny_of_vacstar_g (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t)
    (hDK : k0DK x ≤ 0) (ht1 : 1 ≤ t) (hstr : 1 < t ∨ k0DK x < 0)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (h7 : F.f 7 (x 0) < F.f 7 (x 4))
    (hreg : vmC x / vmA x < vmAl x / vmGa x) : Gen.LexAny F :=
  lexAny_of_vacstar_w_g F hkJ hc hRA hdec hs hDK ht1 hstr h7 hreg (vs_idB1 F hkJ hc hRA hdec hs ht0 hB1)

/-- **V_AC-star** (A126 Section 1; A126 CHECK 1): statement as in the brief; Id-B1-ag is `vs_idB1` (NOT PROVED). -/
theorem lexAny_of_vacstar (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (ht1 : 1 ≤ t)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (h7 : F.f 7 (x 0) < F.f 7 (x 4))
    (hreg : vmC x / vmA x < vmAl x / vmGa x) : Gen.LexAny F :=
  lexAny_of_vacstar_w F hkJ hc hRA hdec hs hDK ht1 h7 hreg (vs_idB1 F hkJ hc hRA hdec hs ht0 hB1)

/-! ### 5-sign V_BC -/

theorem lexAny_of_vbc5_lt_g (F : S0xFac 9 s0x_S24 x)
    (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h0 : ⟪F.N 0, vbU x⟫ < 0) (h1 : ⟪F.N 1, vbU x⟫ < 0) (h5 : ⟪F.N 5, vbU x⟫ < 0)
    (h2 : 0 < ⟪F.N 2, vbU x⟫) (h6 : 0 < ⟪F.N 6, vbU x⟫)
    (hl : vmC x / vmB x < vmBe x / vmGa x) : Gen.LexAny F := by
  have hl0 := vb_lam_pos F hc hRA hdec
  obtain ⟨hlC, hlg⟩ := vb_lam_gt hl
  obtain ⟨l40, l02, l03⟩ := vb_lex2 F hc hRA hdec hlg
  refine lexAny_of_view F vbL2 (vbFr x) vbRim2 ({2, 3, 6} : Finset (Fin 9)) ({0, 1, 4, 5, 7, 8} : Finset (Fin 9))
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .pos), (3, 0, .pos), (4, 0, .neg), (5, 0, .neg), (6, 0, .pos),
      (7, 0, .neg), (8, 0, .zero), (8, 1, .neg)]
    ⟨h0, h1, h2, vb_f3 F hl0, vb_f4 F, h5, h6, vb_f7_neg F hlC, vb_f8 F, ?_⟩
    [] trivial [] trivial [[(4, 0)], [(0, 2)], [(0, 3)]] ⟨l40, l02, l03⟩ (by decide)
  show ⟪F.N 8, x 0 - x 4⟫ < 0
  rw [F.inner_sub, F.zero 8 4 (by decide)]
  have : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  linarith

theorem lexAny_of_vbc5_gt_g (F : S0xFac 9 s0x_S24 x)
    (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h0 : ⟪F.N 0, vbU x⟫ < 0) (h1 : ⟪F.N 1, vbU x⟫ < 0) (h5 : ⟪F.N 5, vbU x⟫ < 0)
    (h2 : 0 < ⟪F.N 2, vbU x⟫) (h6 : 0 < ⟪F.N 6, vbU x⟫)
    (hg : vmBe x / vmGa x < vmC x / vmB x) : Gen.LexAny F := by
  have hl0 := vb_lam_pos F hc hRA hdec
  obtain ⟨hlg, hlC⟩ := vb_lam_lt hg
  obtain ⟨l04, l20, l60⟩ := vb_lex1 F hc hRA hdec hlg
  refine lexAny_of_view F vbL1 (vbFr x) vbRim1 ({2, 3, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 4, 5} : Finset (Fin 9))
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .pos), (3, 0, .pos), (4, 0, .neg), (5, 0, .neg), (6, 0, .pos),
      (7, 0, .pos), (8, 0, .zero), (8, 1, .pos)]
    ⟨h0, h1, h2, vb_f3 F hl0, vb_f4 F, h5, h6, vb_f7_pos F hlC, vb_f8 F, ?_⟩
    [] trivial [] trivial [[(0, 4)], [(2, 0)], [(6, 0)]] ⟨l04, l20, l60⟩ (by decide)
  show 0 < ⟪F.N 8, x 4 - x 0⟫
  rw [F.inner_sub, F.zero 8 4 (by decide)]
  have : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  linarith

/-- **5-sign V_BC** (A126 Section 3 remark): only the five level-1 signs of `vbU` are used. -/
theorem lexAny_of_vbc5_g (F : S0xFac 9 s0x_S24 x)
    (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h0 : ⟪F.N 0, vbU x⟫ < 0) (h1 : ⟪F.N 1, vbU x⟫ < 0) (h5 : ⟪F.N 5, vbU x⟫ < 0)
    (h2 : 0 < ⟪F.N 2, vbU x⟫) (h6 : 0 < ⟪F.N 6, vbU x⟫)
    (hne : vmC x / vmB x ≠ vmBe x / vmGa x) : Gen.LexAny F := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact lexAny_of_vbc5_lt_g F hc hRA hdec h0 h1 h5 h2 h6 h
  · exact lexAny_of_vbc5_gt_g F hc hRA hdec h0 h1 h5 h2 h6 h


theorem lexAny_of_vbc5_lt (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h0 : ⟪F.N 0, vbU x⟫ < 0) (h1 : ⟪F.N 1, vbU x⟫ < 0) (h5 : ⟪F.N 5, vbU x⟫ < 0)
    (h2 : 0 < ⟪F.N 2, vbU x⟫) (h6 : 0 < ⟪F.N 6, vbU x⟫)
    (hl : vmC x / vmB x < vmBe x / vmGa x) : Gen.LexAny F :=
  lexAny_of_vbc5_lt_g F hc hRA hdec h0 h1 h5 h2 h6 hl

theorem lexAny_of_vbc5_gt (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h0 : ⟪F.N 0, vbU x⟫ < 0) (h1 : ⟪F.N 1, vbU x⟫ < 0) (h5 : ⟪F.N 5, vbU x⟫ < 0)
    (h2 : 0 < ⟪F.N 2, vbU x⟫) (h6 : 0 < ⟪F.N 6, vbU x⟫)
    (hg : vmBe x / vmGa x < vmC x / vmB x) : Gen.LexAny F :=
  lexAny_of_vbc5_gt_g F hc hRA hdec h0 h1 h5 h2 h6 hg

theorem lexAny_of_vbc5 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (h0 : ⟪F.N 0, vbU x⟫ < 0) (h1 : ⟪F.N 1, vbU x⟫ < 0) (h5 : ⟪F.N 5, vbU x⟫ < 0)
    (h2 : 0 < ⟪F.N 2, vbU x⟫) (h6 : 0 < ⟪F.N 6, vbU x⟫)
    (hne : vmC x / vmB x ≠ vmBe x / vmGa x) : Gen.LexAny F :=
  lexAny_of_vbc5_g F hc hRA hdec h0 h1 h5 h2 h6 hne

end Minimality.T24.OSpec
