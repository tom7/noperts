module

public import Minimality.Type24OffOB1K0Close3
public import Minimality.Type24OffOB1K0W
public import Minimality.Type24OffOB1K0VmAC

/-!
# Type24OffOB1K0A130P

Right-angle residue letters from Carbon A130 (exact-checked: nopert229 notes/RISK-OFFOB1-1201.md A130 CHECK): the edge view P23 = lex(x2 - x3, -e_A, +e_B) on DK <= 0, t <= 1, beta_2 > 1 with its metric-free facet signs (a130_P23b, a130_P23a, a130_P23a_core). a130_P23a_core splits on b3. For b3 > 1 it uses the 4-rim (0,5,3,6) with the P23b facet data. Clause 1 is z6<z0, z6<z3 or z5<z0, which follows from hCa and hCb by linarith in every case. Clause 2 is z3<z5. For b3 <= 1 it uses the 5-rim (0,1,6,3,5) with the whole-facet letters lf1 and lf6. It splits into the four cases of hCa and hCb and gives the clause lists [(3,5)],[case atom],[case atom] (for example [(3,5)],[(1,0)],[(6,1)]). The z6<z0 atom is dropped. decide accepted all four cases. (workflow lean-batch: haiku:PARTIAL -> sonnet:PROVED).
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

theorem a130p_L (a b c d e f : ℝ) (h : a < d) : LexLt3 (a, b, c) (d, e, f) := by
  unfold LexLt3 LexPos3; dsimp only; left; linarith

theorem a130p_x5 {s t : ℝ} (ht : 0 < t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    x 5 - x 4 = (1 / t) • (x 3 - x 4) + ((s + t - 1) / t) • (x 0 - x 4) := by
  have h : t • (x 5 - x 4) = (x 3 - x 4) + (s + t - 1) • (x 0 - x 4) := by
    linear_combination (norm := module) (-1 : ℝ) • hdec
  have h2 : x 5 - x 4 = (1 / t) • (t • (x 5 - x 4)) := by
    rw [smul_smul, one_div, inv_mul_cancel₀ ht.ne', one_smul]
  have e : 1 / t * (s + t - 1) = (s + t - 1) / t := by ring
  rw [h2, h, smul_add, smul_smul, e]

theorem a130p_v5 {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    x 3 - x 5 = (1 - t) • (x 0 - x 5) + s • (x 4 - x 0) := by
  rw [show x 3 - x 5 = (x 3 - x 0) + (x 0 - x 5) by abel, hdec]; module

/-- Facet 1 at level 0: `b3 > 1` gives `<N1, x2 - x3> > 0`. -/
theorem a130p_f1 (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) : 0 < ⟪F.N 1, x 2 - x 3⟫ := by
  have T := type24OfFac F
  have hrep := T.rep 3
  have h1 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [hrep]; abel
  have e := congrArg (fun w => ⟪F.N 1, w⟫) h1
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [F.inner_sub 1 3 1, F.inner_sub 1 0 1, F.inner_sub 1 2 1, F.inner_sub 1 6 1] at e
  rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e
  rw [F.inner_sub 1 2 3]
  have f12 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
  nlinarith [mul_pos (sub_pos.2 hb3) (neg_pos.2 f12)]

/-- Facet 4 at level 0: `beta2 > 1` gives `<N4, x2 - x3> < 0`. -/
theorem a130p_f4 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hbe : 1 < vmBe x) :
    ⟪F.N 4, x 2 - x 3⟫ < 0 := by
  have e := w_e2 F hc hRA hdec 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e
  have f43 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  rw [F.inner_sub 4 2 3]
  nlinarith [mul_pos (sub_pos.2 hbe) (neg_pos.2 f43)]

/-- `gamma2 > 0` from facet 3 (vertices 0, 3, 4 on it; 2 and 6 off it). -/
theorem a130p_gam (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : 0 < vmGa x := by
  have e := w_e2 F hc hRA hdec 3
  rw [F.zero 3 0 (by decide), F.zero 3 3 (by decide), F.zero 3 4 (by decide)] at e
  have f32 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have f36 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  by_contra h
  push Not at h
  nlinarith [mul_nonneg (neg_nonneg.2 h) (neg_nonneg.2 f36.le)]

/-- Facet 7 at level 1 (`x4 - x0`): needs `alpha2 > 0`, `gamma2 > 0`, `beta2 > 1`. -/
theorem a130p_f7 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hα : 0 < vmAl x) (hγ : 0 < vmGa x) (hbe : 1 < vmBe x) : 0 < ⟪F.N 7, x 4 - x 0⟫ := by
  have e := w_e2 F hc hRA hdec 7
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at e
  have f74 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  rw [F.inner_sub 7 4 0]
  by_contra h
  push Not at h
  nlinarith [mul_nonneg hα.le (show (0:ℝ) ≤ F.f 7 (x 0) - F.f 7 (x 4) by linarith),
    mul_pos (show (0:ℝ) < vmBe x + vmGa x - 1 by linarith) (show (0:ℝ) < -F.f 7 (x 4) by linarith)]

/-- Facet 6 as a whole-facet letter (levels `x2 - x3`, `x4 - x0`, `x3 - x4`); needs `t <= 1`. -/
theorem a130p_lf6 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht1 : t ≤ 1)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    LexPos3 ⟪F.N 6, x 2 - x 3⟫ ⟪F.N 6, x 4 - x 0⟫ ⟪F.N 6, x 3 - x 4⟫ := by
  have ha : ⟪F.N 6, x 2 - x 3⟫ = 0 := by
    rw [F.inner_sub 6 2 3, F.zero 6 2 (by decide), F.zero 6 3 (by decide)]; ring
  have hv := a130p_v5 (x := x) hdec
  have e1 : ⟪F.N 6, x 3 - x 5⟫ = 0 := by
    rw [F.inner_sub 6 3 5, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring
  rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub 6 0 5,
    F.zero 6 5 (by decide)] at e1
  have h6 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  have h64 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  have hc3 : ⟪F.N 6, x 3 - x 4⟫ = -F.f 6 (x 4) := by
    rw [F.inner_sub 6 3 4, F.zero 6 3 (by decide)]; ring
  have hb0 : 0 ≤ ⟪F.N 6, x 4 - x 0⟫ := by
    rw [F.inner_sub 6 4 0] at *
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 ht1) (neg_nonneg.2 h6.le), mul_pos hs (neg_pos.2 h)]
  unfold LexPos3
  refine Or.inr ⟨ha, ?_⟩
  by_cases hb : 0 < ⟪F.N 6, x 4 - x 0⟫
  · exact Or.inl hb
  · have hb0' : ⟪F.N 6, x 4 - x 0⟫ = 0 := le_antisymm (not_lt.1 hb) hb0
    exact Or.inr ⟨hb0', by rw [hc3]; linarith⟩

/-- Level-0 comparison `z6 < z0` from `C gamma2 < A alpha2`. -/
theorem a130p_z60 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hxV : vmC x * vmGa x < vmA x * vmAl x) : ⟪x 6, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫ := by
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  obtain ⟨hA0, hB0, hC0⟩ := vm_ABC_pos F
  have hCne : vmC x ≠ 0 := hC0.ne'
  have hAne : vmA x ≠ 0 := hA0.ne'
  have hAB' : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hRA
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  have hGa : ⟪x 2 - x 4, x 6 - x 4⟫ = vmGa x * vmC x := by unfold vmGa; rw [div_mul_cancel₀ _ hCne]
  have hAl : ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x := by unfold vmAl; rw [div_mul_cancel₀ _ hAne]
  have hGa' : ⟪x 6 - x 4, x 2 - x 4⟫ = vmGa x * vmC x := by rw [real_inner_comm]; exact hGa
  have hAl' : ⟪x 0 - x 4, x 2 - x 4⟫ = vmAl x * vmA x := by rw [real_inner_comm]; exact hAl
  have hu : ⟪x 6 - x 0, x 2 - x 3⟫ = vmGa x * vmC x - vmAl x * vmA x := by
    have e1 : x 6 - x 0 = (x 6 - x 4) - (x 0 - x 4) := by abel
    have e2 : x 2 - x 3 = (x 2 - x 4) - (x 3 - x 4) := by abel
    rw [e1, e2, inner_sub_left, inner_sub_right (x 6 - x 4) (x 2 - x 4) (x 3 - x 4),
      inner_sub_right (x 0 - x 4) (x 2 - x 4) (x 3 - x 4), hGa', hAl', hCB, hRA]
    ring
  rw [inner_sub_left] at hu
  linarith [mul_comm (vmC x) (vmGa x), mul_comm (vmA x) (vmAl x)]

/-- Level-0 comparison `z3 < z5` (needs `t <= 1`, `s + t > 1`, `beta2 > 1`, `alpha2 > 0`). -/
theorem a130p_z35 (F : S0xFac 9 s0x_S24 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hst : 1 < s + t) (hbe : 1 < vmBe x) (hα : 0 < vmAl x) :
    ⟪x 3, x 2 - x 3⟫ < ⟪x 5, x 2 - x 3⟫ := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hBne : vmB x ≠ 0 := hB.ne'
  have hAne : vmA x ≠ 0 := hA.ne'
  have hEB : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x := by unfold vmBe; rw [div_mul_cancel₀ _ hBne]
  have hEA : ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x := by unfold vmAl; rw [div_mul_cancel₀ _ hAne]
  have hBB : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
  have hEBu : ⟪x 3 - x 4, x 2 - x 3⟫ = (vmBe x - 1) * vmB x := by
    rw [show x 2 - x 3 = (x 2 - x 4) - (x 3 - x 4) by abel, inner_sub_right,
      real_inner_comm (x 2 - x 4) (x 3 - x 4), hEB, hBB]
    ring
  have hEAu : ⟪x 0 - x 4, x 2 - x 3⟫ = vmAl x * vmA x := by
    rw [show x 2 - x 3 = (x 2 - x 4) - (x 3 - x 4) by abel, inner_sub_right,
      real_inner_comm (x 2 - x 4) (x 0 - x 4), hEA, hRA]
    ring
  have h5 : ⟪x 5 - x 4, x 2 - x 3⟫ = (1 / t) * ⟪x 3 - x 4, x 2 - x 3⟫ +
      ((s + t - 1) / t) * ⟪x 0 - x 4, x 2 - x 3⟫ := by
    rw [a130p_x5 ht0 hdec, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hD : ⟪x 3 - x 5, x 2 - x 3⟫ = ⟪x 3 - x 4, x 2 - x 3⟫ - ⟪x 5 - x 4, x 2 - x 3⟫ := by
    rw [show x 3 - x 5 = (x 3 - x 4) - (x 5 - x 4) by abel, inner_sub_left]
  have hinv : 1 ≤ 1 / t := by rw [le_div_iff₀ ht0]; linarith
  have hm : 0 < (s + t - 1) / t * (vmAl x * vmA x) :=
    mul_pos (div_pos (by linarith) ht0) (mul_pos hα hA)
  have hp : 0 < (vmBe x - 1) * vmB x := mul_pos (by linarith) hB
  have hneg : ⟪x 3 - x 5, x 2 - x 3⟫ < 0 := by
    rw [hD, h5, hEBu, hEAu]
    nlinarith [mul_nonneg (sub_nonneg.2 hinv) hp.le, hm]
  rw [inner_sub_left] at hneg
  linarith

/-- The rim `0, 5, 3, 6` of the P23 view. -/
def a130p_p23L : Fin 3 → Lev := ![.pair 2 3, .pair 4 0, .pair 3 4]

def a130p_rim4 : ZMod 4 → Fin 7 := ![0, 5, 3, 6]

/-- WEAKENED-free statement; see the file header. -/
theorem a130_P23b (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (ht1 : t ≤ 1) (hbe : 1 < vmBe x) (hxV : vmC x * vmGa x < vmA x * vmAl x) (hb3 : 1 < oblX2 x 3) : Gen.LexAny F := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have ha4 := vm_a4_pos F
  have hk0 : 0 < k0c2 x := hB3
  have hkt : 0 < k0c2 x * t := mul_pos hk0 ht0
  have hα : 0 < vmAl x := by
    have hw := (w_rel F hkJ hc hRA hdec ht0).1
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (neg_nonneg.2 h) hkt.le, mul_pos ha4 (show (0:ℝ) < s + t - 1 by linarith)]
  have hγ := a130p_gam F hc hRA hdec
  have hf1 := a130p_f1 F hb3
  have hf4 := a130p_f4 F hc hRA hdec hbe
  have hg7 := a130p_f7 F hc hRA hdec hα hγ hbe
  have hlf6 := a130p_lf6 F hs ht1 hdec
  have hz60 := a130p_z60 F hc hRA hdec hxV
  have hz35 := a130p_z35 F hRA hdec ht0 ht1 hst hbe hα
  exact lexAny_of_view F a130p_p23L (fun _ => 0) a130p_rim4 ({0, 1, 2, 5, 6, 7} : Finset (Fin 9))
    ({3, 4, 8} : Finset (Fin 9)) [(1, 0, .pos), (4, 0, .neg), (7, 1, .pos)]
    ⟨hf1, hf4, hg7⟩ [] trivial [(6, true)] hlf6
    [[(6, 0), (6, 3), (5, 0), (5, 3)], [(0, 6), (0, 5), (3, 6), (3, 5)]]
    ⟨Or.inl (a130p_L _ _ _ _ _ _ hz60), Or.inr (Or.inr (Or.inr (a130p_L _ _ _ _ _ _ hz35)))⟩
    (by decide)

theorem a130p_f1id (F : S0xFac 9 s0x_S24 x) : ⟪F.N 1, x 2 - x 3⟫ = (1 - oblX2 x 3) * F.f 1 (x 2) := by
  have T := type24OfFac F
  have hrep := T.rep 3
  have h1 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [hrep]; abel
  have e := congrArg (fun w => ⟪F.N 1, w⟫) h1
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [F.inner_sub 1 3 1, F.inner_sub 1 0 1, F.inner_sub 1 2 1, F.inner_sub 1 6 1] at e
  rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e
  rw [F.inner_sub 1 2 3]
  linear_combination (-1 : ℝ) * e

/-- Facet 1 as a whole-facet letter for the negated P23 levels, `b3 <= 1`. -/
theorem a130p_lf1 (F : S0xFac 9 s0x_S24 x) (hb3 : oblX2 x 3 ≤ 1) :
    LexPos3 (-⟪F.N 1, x 2 - x 3⟫) (-⟪F.N 1, x 4 - x 0⟫) (-⟪F.N 1, x 3 - x 4⟫) := by
  have key := a130p_f1id F
  have f12 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
  have f14 : F.f 1 (x 4) < 0 := F.neg 1 4 (by decide)
  have h40 : ⟪F.N 1, x 4 - x 0⟫ = F.f 1 (x 4) := by
    rw [F.inner_sub 1 4 0, F.zero 1 0 (by decide)]; ring
  have h0 : 0 ≤ -⟪F.N 1, x 2 - x 3⟫ := by
    rw [key]; nlinarith [mul_nonneg (sub_nonneg.2 hb3) (neg_nonneg.2 f12.le)]
  unfold LexPos3
  by_cases hp : 0 < -⟪F.N 1, x 2 - x 3⟫
  · exact Or.inl hp
  · have h0' : -⟪F.N 1, x 2 - x 3⟫ = 0 := le_antisymm (not_lt.1 hp) h0
    refine Or.inr ⟨h0', Or.inl ?_⟩
    rw [h40]; linarith

def a130p_rim5 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]

/-- P23a: rim `0,1,6,3,5`; the four cases of the two clauses each give singleton rim atoms. -/
theorem a130_P23a (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (ht1 : t ≤ 1) (hbe : 1 < vmBe x) (hxV : vmC x * vmGa x < vmA x * vmAl x) (hb3 : oblX2 x 3 ≤ 1)
    (hCa : ⟪x 1 - x 0, x 2 - x 3⟫ < 0 ∨ ⟪x 5 - x 0, x 2 - x 3⟫ < 0)
    (hCb : ⟪x 6 - x 1, x 2 - x 3⟫ < 0 ∨ ⟪x 6 - x 3, x 2 - x 3⟫ < 0) : Gen.LexAny F := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have ha4 := vm_a4_pos F
  have hk0 : 0 < k0c2 x := hB3
  have hkt : 0 < k0c2 x * t := mul_pos hk0 ht0
  have hα : 0 < vmAl x := by
    have hw := (w_rel F hkJ hc hRA hdec ht0).1
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (neg_nonneg.2 h) hkt.le, mul_pos ha4 (show (0:ℝ) < s + t - 1 by linarith)]
  have hγ := a130p_gam F hc hRA hdec
  have hf4 := a130p_f4 F hc hRA hdec hbe
  have hg7 := a130p_f7 F hc hRA hdec hα hγ hbe
  have hlf6 := a130p_lf6 F hs ht1 hdec
  have hlf1 := a130p_lf1 F hb3
  have hz60 := a130p_z60 F hc hRA hdec hxV
  have hz35 := a130p_z35 F hRA hdec ht0 ht1 hst hbe hα
  rcases hCa with h1 | h1 <;> rcases hCb with h2 | h2 <;> rw [inner_sub_left] at h1 h2
  · have e1 : ⟪x 1, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫ := by linarith
    have e2 : ⟪x 6, x 2 - x 3⟫ < ⟪x 1, x 2 - x 3⟫ := by linarith
    exact lexAny_of_view F a130p_p23L (fun _ => 0) a130p_rim5 ({0, 2, 5, 6, 7} : Finset (Fin 9))
      ({1, 3, 4, 8} : Finset (Fin 9)) [(4, 0, .neg), (7, 1, .pos)] ⟨hf4, hg7⟩ [] trivial
      [(1, false), (6, true)] ⟨hlf1, hlf6⟩ [[(3, 5)], [(6, 0)], [(1, 0)], [(6, 1)]]
      ⟨a130p_L _ _ _ _ _ _ hz35, a130p_L _ _ _ _ _ _ hz60, a130p_L _ _ _ _ _ _ e1, a130p_L _ _ _ _ _ _ e2⟩
      (by decide)
  · have e1 : ⟪x 1, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫ := by linarith
    have e2 : ⟪x 6, x 2 - x 3⟫ < ⟪x 3, x 2 - x 3⟫ := by linarith
    exact lexAny_of_view F a130p_p23L (fun _ => 0) a130p_rim5 ({0, 2, 5, 6, 7} : Finset (Fin 9))
      ({1, 3, 4, 8} : Finset (Fin 9)) [(4, 0, .neg), (7, 1, .pos)] ⟨hf4, hg7⟩ [] trivial
      [(1, false), (6, true)] ⟨hlf1, hlf6⟩ [[(3, 5)], [(6, 0)], [(1, 0)], [(6, 3)]]
      ⟨a130p_L _ _ _ _ _ _ hz35, a130p_L _ _ _ _ _ _ hz60, a130p_L _ _ _ _ _ _ e1, a130p_L _ _ _ _ _ _ e2⟩
      (by decide)
  · have e1 : ⟪x 5, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫ := by linarith
    have e2 : ⟪x 6, x 2 - x 3⟫ < ⟪x 1, x 2 - x 3⟫ := by linarith
    exact lexAny_of_view F a130p_p23L (fun _ => 0) a130p_rim5 ({0, 2, 5, 6, 7} : Finset (Fin 9))
      ({1, 3, 4, 8} : Finset (Fin 9)) [(4, 0, .neg), (7, 1, .pos)] ⟨hf4, hg7⟩ [] trivial
      [(1, false), (6, true)] ⟨hlf1, hlf6⟩ [[(3, 5)], [(6, 0)], [(5, 0)], [(6, 1)]]
      ⟨a130p_L _ _ _ _ _ _ hz35, a130p_L _ _ _ _ _ _ hz60, a130p_L _ _ _ _ _ _ e1, a130p_L _ _ _ _ _ _ e2⟩
      (by decide)
  · have e1 : ⟪x 5, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫ := by linarith
    have e2 : ⟪x 6, x 2 - x 3⟫ < ⟪x 3, x 2 - x 3⟫ := by linarith
    exact lexAny_of_view F a130p_p23L (fun _ => 0) a130p_rim5 ({0, 2, 5, 6, 7} : Finset (Fin 9))
      ({1, 3, 4, 8} : Finset (Fin 9)) [(4, 0, .neg), (7, 1, .pos)] ⟨hf4, hg7⟩ [] trivial
      [(1, false), (6, true)] ⟨hlf1, hlf6⟩ [[(3, 5)], [(6, 0)], [(5, 0)], [(6, 3)]]
      ⟨a130p_L _ _ _ _ _ _ hz35, a130p_L _ _ _ _ _ _ hz60, a130p_L _ _ _ _ _ _ e1, a130p_L _ _ _ _ _ _ e2⟩
      (by decide)


theorem a130_P23a_core (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (ht1 : t ≤ 1) (hbe : 1 < vmBe x)
    (hCa : ⟪x 1 - x 0, x 2 - x 3⟫ < 0 ∨ ⟪x 5 - x 0, x 2 - x 3⟫ < 0)
    (hCb : ⟪x 6 - x 1, x 2 - x 3⟫ < 0 ∨ ⟪x 6 - x 3, x 2 - x 3⟫ < 0) : Gen.LexAny F := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have ha4 := vm_a4_pos F
  have hk0 : 0 < k0c2 x := hB3
  have hkt : 0 < k0c2 x * t := mul_pos hk0 ht0
  have hα : 0 < vmAl x := by
    have hw := (w_rel F hkJ hc hRA hdec ht0).1
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (neg_nonneg.2 h) hkt.le, mul_pos ha4 (show (0:ℝ) < s + t - 1 by linarith)]
  have hγ := a130p_gam F hc hRA hdec
  have hf4 := a130p_f4 F hc hRA hdec hbe
  have hg7 := a130p_f7 F hc hRA hdec hα hγ hbe
  have hlf6 := a130p_lf6 F hs ht1 hdec
  have hz35 := a130p_z35 F hRA hdec ht0 ht1 hst hbe hα
  by_cases hb3 : 1 < oblX2 x 3
  · have hf1 := a130p_f1 F hb3
    have hcl : ⟪x 6, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫ ∨ ⟪x 6, x 2 - x 3⟫ < ⟪x 3, x 2 - x 3⟫ ∨
        ⟪x 5, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫ := by
      rcases hCa with h1 | h1 <;> rcases hCb with h2 | h2 <;> rw [inner_sub_left] at h1 h2
      · left; linarith
      · right; left; linarith
      · right; right; linarith
      · right; right; linarith
    exact lexAny_of_view F a130p_p23L (fun _ => 0) a130p_rim4 ({0, 1, 2, 5, 6, 7} : Finset (Fin 9))
      ({3, 4, 8} : Finset (Fin 9)) [(1, 0, .pos), (4, 0, .neg), (7, 1, .pos)]
      ⟨hf1, hf4, hg7⟩ [] trivial [(6, true)] hlf6
      [[(6, 0), (6, 3), (5, 0), (5, 3)], [(0, 6), (0, 5), (3, 6), (3, 5)]]
      ⟨by rcases hcl with h | h | h
          · exact Or.inl (a130p_L _ _ _ _ _ _ h)
          · exact Or.inr (Or.inl (a130p_L _ _ _ _ _ _ h))
          · exact Or.inr (Or.inr (Or.inl (a130p_L _ _ _ _ _ _ h))),
       Or.inr (Or.inr (Or.inr (a130p_L _ _ _ _ _ _ hz35)))⟩
      (by decide)
  · have hb3' : oblX2 x 3 ≤ 1 := not_lt.1 hb3
    have hlf1 := a130p_lf1 F hb3'
    rcases hCa with h1 | h1 <;> rcases hCb with h2 | h2 <;> rw [inner_sub_left] at h1 h2
    · have e1 : ⟪x 1, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫ := by linarith
      have e2 : ⟪x 6, x 2 - x 3⟫ < ⟪x 1, x 2 - x 3⟫ := by linarith
      exact lexAny_of_view F a130p_p23L (fun _ => 0) a130p_rim5 ({0, 2, 5, 6, 7} : Finset (Fin 9))
        ({1, 3, 4, 8} : Finset (Fin 9)) [(4, 0, .neg), (7, 1, .pos)] ⟨hf4, hg7⟩ [] trivial
        [(1, false), (6, true)] ⟨hlf1, hlf6⟩ [[(3, 5)], [(1, 0)], [(6, 1)]]
        ⟨a130p_L _ _ _ _ _ _ hz35, a130p_L _ _ _ _ _ _ e1, a130p_L _ _ _ _ _ _ e2⟩
        (by decide)
    · have e1 : ⟪x 1, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫ := by linarith
      have e2 : ⟪x 6, x 2 - x 3⟫ < ⟪x 3, x 2 - x 3⟫ := by linarith
      exact lexAny_of_view F a130p_p23L (fun _ => 0) a130p_rim5 ({0, 2, 5, 6, 7} : Finset (Fin 9))
        ({1, 3, 4, 8} : Finset (Fin 9)) [(4, 0, .neg), (7, 1, .pos)] ⟨hf4, hg7⟩ [] trivial
        [(1, false), (6, true)] ⟨hlf1, hlf6⟩ [[(3, 5)], [(1, 0)], [(6, 3)]]
        ⟨a130p_L _ _ _ _ _ _ hz35, a130p_L _ _ _ _ _ _ e1, a130p_L _ _ _ _ _ _ e2⟩
        (by decide)
    · have e1 : ⟪x 5, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫ := by linarith
      have e2 : ⟪x 6, x 2 - x 3⟫ < ⟪x 1, x 2 - x 3⟫ := by linarith
      exact lexAny_of_view F a130p_p23L (fun _ => 0) a130p_rim5 ({0, 2, 5, 6, 7} : Finset (Fin 9))
        ({1, 3, 4, 8} : Finset (Fin 9)) [(4, 0, .neg), (7, 1, .pos)] ⟨hf4, hg7⟩ [] trivial
        [(1, false), (6, true)] ⟨hlf1, hlf6⟩ [[(3, 5)], [(5, 0)], [(6, 1)]]
        ⟨a130p_L _ _ _ _ _ _ hz35, a130p_L _ _ _ _ _ _ e1, a130p_L _ _ _ _ _ _ e2⟩
        (by decide)
    · have e1 : ⟪x 5, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫ := by linarith
      have e2 : ⟪x 6, x 2 - x 3⟫ < ⟪x 3, x 2 - x 3⟫ := by linarith
      exact lexAny_of_view F a130p_p23L (fun _ => 0) a130p_rim5 ({0, 2, 5, 6, 7} : Finset (Fin 9))
        ({1, 3, 4, 8} : Finset (Fin 9)) [(4, 0, .neg), (7, 1, .pos)] ⟨hf4, hg7⟩ [] trivial
        [(1, false), (6, true)] ⟨hlf1, hlf6⟩ [[(3, 5)], [(5, 0)], [(6, 3)]]
        ⟨a130p_L _ _ _ _ _ _ hz35, a130p_L _ _ _ _ _ _ e1, a130p_L _ _ _ _ _ _ e2⟩
        (by decide)

end Minimality.T24.OSpec
