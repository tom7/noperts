module

public import Minimality.A61
public import Minimality.O38SubC
public import Minimality.GenericFree
public import Minimality.GenericCovector
public import Minimality.EdgePlane
public import Minimality.A50
import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

set_option autoImplicit false

/-!
# A65: Astra A65 sec. 2 -- the replacement view closes the `p >= 1` part of `A61.LeafBRest'` (SKELETON)

Frame (A65 sec. 1): `A = x0 - x1`, `B = x2 - x1`, `C = x6 - x1`, `D = B - C = x2 - x6`;
`(p,q,r)`, `(a,b,c)`, `(d,e,f)` = `oblX0/oblX2/oblX6` of `x3, x4, x5`; `M = x4 - x0`, `N = x5 - x0`,
`L = x3 - x0 = s M + t N` (`CoreRestDomain`), `w = omega3 x`.  Facets (`s0x_S24`):
`0:012 1:016 2:025 3:0345 4:046 5:126 6:235 7:236 8:346`.  A comparison `i < j` of vertex labels is
`⟪x i, view⟫ < ⟪x j, view⟫` (or lexicographic `LL`).

* `rho = -M.D > 0`, `nu = N.D > 0` (`A46b.rho_pos`, `A46b.nu_pos` with `HB.hB_of_core`);
  replacement view `Tv = nu M + rho N` (`Tv . D = 0`), `tau = nu (a - 1) + rho (d - 1)` = its `A` coordinate.
* 2a (6): `n0,n1,n2,n4 < 0`, `n3 = 0`, `n6,n7,n8 > 0`, `n5 = tau * f5(x0)`; `z2 = z6`, `z0 < z4`, `z0 < z5`
  (orthogonal decomposition in the frame `D, W, F.N 7`, `O38SubC.orth3_inner`; `W = -footVec x2 x6 x3`).
* 2b: lex views `(Tv, R, x4 - x6)` with a tilt `R` (`tilt`): rims `rimP = 0-5-2-6-4` (`n3(R) > 0`),
  `rimN = 3-5-2-6-4` (`n3(R) < 0`), and at `a = d = 1` the six-rim `rim6 = 1-2-5-3-4-6`.
* 2c: simultaneous tie `z4 = z5 = z2 = z6`: `SplitAny` (rim `rimP`, base `05`, corner `2`) or `a = d > 1`.
* 2d: `tau <= 0`, `p >= 1`, `a < 1 < d`: `A61.closeA` with A65 (8) (`h40c_of_WB`) and `K >= 0`.
* 2e: `a = d = 1`: strict cases by 2b / `rim6`; simultaneous tie by `b0, f0` (spin case `EdgePlaneAny`).
  The single-equality subcase (`SingleEq`) is NOT proved (A65 2e [hypothesis]) and is kept in `LeafBRest''`.
-/

namespace Minimality.A65

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen

variable {x : Fin 7 → ℝ³}

/-! ## Definitions -/

/-- `rho = -M . D` (A65 sec. 2). -/
noncomputable def rho (x : Fin 7 → ℝ³) : ℝ := -⟪x 4 - x 0, x 2 - x 6⟫
/-- `nu = N . D`. -/
noncomputable def nu (x : Fin 7 → ℝ³) : ℝ := ⟪x 5 - x 0, x 2 - x 6⟫
/-- The replacement view `T = nu M + rho N` (equal depths of `2` and `6`). -/
noncomputable def Tv (x : Fin 7 → ℝ³) : ℝ³ := nu x • (x 4 - x 0) + rho x • (x 5 - x 0)
/-- `tau = nu (a - 1) + rho (d - 1)`, the `A` coordinate of `Tv`. -/
noncomputable def tau (x : Fin 7 → ℝ³) : ℝ := nu x * (oblX0 x 4 - 1) + rho x * (oblX0 x 5 - 1)
/-- Astra's `W = v + λ D = -footVec x2 x6 x3` (`W . D = 0`, `n7(W) = 0`). -/
noncomputable def Wv (x : Fin 7 → ℝ³) : ℝ³ := -footVec (x 2) (x 6) (x 3)

/-- The `a = d = 1` single-equality subcase of A65 2e (both orientations): left OPEN. -/
def SingleEq (x : Fin 7 → ℝ³) : Prop :=
  oblX0 x 4 = 1 ∧ oblX0 x 5 = 1 ∧
    ((⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫ ∧ ⟪x 2, Tv x⟫ < ⟪x 5, Tv x⟫) ∨
      (⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫ ∧ ⟪x 2, Tv x⟫ < ⟪x 4, Tv x⟫))

/-- `A61.LeafBRest'` restricted to what A65 sec. 2 leaves open: `p < 1` or `SingleEq x`. -/
def LeafBRest'' : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F → P4 x ≤ 0 → P5 x ≤ 0 →
    0 ≤ A59.J8 F → 0 ≤ A59.J8 (Sym.sym24 F) → s < 1 → t < 1 →
    ¬ EdgeOrbitMirror.OrientA x s → ¬ EdgeOrbitMirror.OrientB x t →
    oblX0 x 3 ≤ max (oblX0 x 4) (oblX0 x 5) → (oblX0 x 3 < 1 ∨ SingleEq x) → False

/-! ## Rims (decidable facts, checked here) -/

def rimP : ZMod 5 → Fin 7 := ![0, 5, 2, 6, 4]
def rimN : ZMod 5 → Fin 7 := ![3, 5, 2, 6, 4]
def rim6 : ZMod 6 → Fin 7 := ![1, 2, 5, 3, 4, 6]

theorem rimP_inj : Function.Injective rimP := by decide
theorem rimN_inj : Function.Injective rimN := by decide
theorem rim6_inj : Function.Injective rim6 := by decide
/-- `n3` up (`n5` down): up `{3,6,7,8}`, down `{0,1,2,4,5}`. -/
theorem rimP_cyc : S0xCycUD s0x_S24 rimP {3, 6, 7, 8} {0, 1, 2, 4, 5} := by decide +kernel
/-- `n3` down (`n5` down): up `{6,7,8}`, down `{0,1,2,3,4,5}`. -/
theorem rimN_cyc : S0xCycUD s0x_S24 rimN {6, 7, 8} {0, 1, 2, 3, 4, 5} := by decide +kernel
/-- `a = d = 1`, `n3` down, `n5` up: up `{5,6,7,8}`, down `{0,1,2,3,4}`. -/
theorem rim6_cyc : S0xCycUD s0x_S24 rim6 {5, 6, 7, 8} {0, 1, 2, 3, 4} := by decide +kernel

/-- `rimP`, `z4 < z6`: `0<4`, `4<6`, `6<2`, `0<5` (indices `0 5 2 6 4` = `0..4`). -/
def prsLow4 : List (ℕ × ℕ) := [(0, 4), (4, 3), (3, 2), (0, 1)]
/-- `rimP`, `z5 < z2`: `0<5<2<6`, `0<4`. -/
def prsLow5 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (0, 4)]
/-- `rimN`, `6<2<5`, `6<4`, and `4<3` (`A`) or `5<3` (`B`). -/
def prsHighA : List (ℕ × ℕ) := [(3, 2), (2, 1), (3, 4), (4, 0)]
def prsHighB : List (ℕ × ℕ) := [(3, 2), (2, 1), (3, 4), (1, 0)]
/-- `rimN`, `z4 = H < z5`, `6<2<5`, `4<3`, and `4<6` (`A`) or `6<4` (`B`). -/
def prsTie4A : List (ℕ × ℕ) := [(3, 2), (2, 1), (4, 0), (4, 3)]
def prsTie4B : List (ℕ × ℕ) := [(3, 2), (2, 1), (4, 0), (3, 4)]
/-- `rimN`, `z5 = H < z4`, `2<6<4`, `5<3`, and `5<2` (`A`) or `2<5` (`B`). -/
def prsTie5A : List (ℕ × ℕ) := [(2, 3), (3, 4), (1, 0), (1, 2)]
def prsTie5B : List (ℕ × ℕ) := [(2, 3), (3, 4), (1, 0), (2, 1)]
/-- `rim6` (`1 2 5 3 4 6`): `1<2<5`, `1<6<4`, and `4<3` (`A`) or `5<3` (`B`). -/
def prsSixA : List (ℕ × ℕ) := [(0, 1), (1, 2), (0, 5), (5, 4), (4, 3)]
def prsSixB : List (ℕ × ℕ) := [(0, 1), (1, 2), (0, 5), (5, 4), (2, 3)]

theorem prs_ok : pairsRU 5 prsLow4 = true ∧ pairsRU 5 prsLow5 = true ∧ pairsRU 5 prsHighA = true ∧
    pairsRU 5 prsHighB = true ∧ pairsRU 5 prsTie4A = true ∧ pairsRU 5 prsTie4B = true ∧
    pairsRU 5 prsTie5A = true ∧ pairsRU 5 prsTie5B = true ∧ pairsRU 6 prsSixA = true ∧
    pairsRU 6 prsSixB = true := by
  decide

/-! ## 2a: signs and the two automatic depth inequalities -/

/-- `T . D = nu (M.D) + rho (N.D) = -nu rho + rho nu = 0`. -/
theorem T_perpD : ⟪Tv x, x 2 - x 6⟫ = 0 := by
  unfold Tv rho nu
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring

/-- `z2 = z6` at `T`. -/
theorem T_z26 : ⟪x 2, Tv x⟫ = ⟪x 6, Tv x⟫ := by
  have h := T_perpD (x := x)
  rw [inner_sub_right] at h
  have h1 := real_inner_comm (Tv x) (x 2)
  have h2 := real_inner_comm (Tv x) (x 6)
  linarith

/-- Depth of `3` via the quad relation (any view): `z3 - z0 = s (z4 - z0) + t (z5 - z0)`. -/
theorem depth3 {s t : ℝ} (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (R : ℝ³) :
    ⟪x 3 - x 0, R⟫ = s * ⟪x 4 - x 0, R⟫ + t * ⟪x 5 - x 0, R⟫ := by
  rw [hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left]

/-- `n3(A) = -f3(x1) > 0`. -/
theorem n3A_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, x 0 - x 1⟫ := by
  rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]

/-- `f5(x v) = oblX0 x v * f5(x0)` (`x1, x2, x6` on `126`). -/
theorem f5_obl (F : S0xFac 9 s0x_S24 x) (v : Fin 7) : F.f 5 (x v) = oblX0 x v * F.f 5 (x 0) := by
  have h := B17.b17_frep F 5 v
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at h
  linarith

/-- `n5(T) = tau * f5(x0)`. -/
theorem n5_T (F : S0xFac 9 s0x_S24 x) : ⟪F.N 5, Tv x⟫ = tau x * F.f 5 (x 0) := by
  have hM : ⟪F.N 5, x 4 - x 0⟫ = (oblX0 x 4 - 1) * F.f 5 (x 0) := by
    rw [F.inner_sub, f5_obl F 4]; ring
  have hN : ⟪F.N 5, x 5 - x 0⟫ = (oblX0 x 5 - 1) * F.f 5 (x 0) := by
    rw [F.inner_sub, f5_obl F 5]; ring
  unfold Tv tau
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hM, hN]; ring

theorem T_signs (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1) :
    ⟪F.N 0, Tv x⟫ < 0 ∧ ⟪F.N 1, Tv x⟫ < 0 ∧ ⟪F.N 2, Tv x⟫ < 0 ∧ ⟪F.N 3, Tv x⟫ = 0 ∧
      ⟪F.N 4, Tv x⟫ < 0 ∧ 0 < ⟪F.N 6, Tv x⟫ ∧ 0 < ⟪F.N 7, Tv x⟫ ∧ 0 < ⟪F.N 8, Tv x⟫ := by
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
    by_contra h; push Not at h
    linarith only [mul_nonneg hs.le (neg_nonneg.2 h), mul_pos (sub_pos.2 ht1) h6N, e6, hs, h, ht1,
      h6N]
  -- facet 8
  have h8M : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
    rw [F.inner_sub, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)]
  have e8 : t * ⟪F.N 8, x 5 - x 0⟫ = (1 - s) * ⟪F.N 8, x 4 - x 0⟫ := by
    have h := NL 8
    rw [F.inner_sub, F.zero 8 3 (by decide)] at h
    have h' : ⟪F.N 8, x 4 - x 0⟫ = -F.f 8 (x 0) := by
      rw [F.inner_sub, F.zero 8 4 (by decide)]; ring
    linarith
  have h8N : 0 < ⟪F.N 8, x 5 - x 0⟫ := by
    by_contra h; push Not at h
    linarith only [mul_nonneg ht.le (neg_nonneg.2 h), mul_pos (sub_pos.2 hs1) h8M, e8, ht, h, hs1,
      h8M]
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [NT]; linarith only [mul_pos hν (neg_pos.2 m0), mul_pos hρ (neg_pos.2 n0), hν, m0, hρ, n0]
  · rw [NT]; linarith only [mul_pos hν (neg_pos.2 m1), mul_pos hρ (neg_pos.2 n1), hν, m1, hρ, n1]
  · rw [NT, n2]; linarith only [mul_pos hν (neg_pos.2 m2), hν, m2]
  · rw [NT, m3, n3]; ring
  · rw [NT, m4]; linarith only [mul_pos hρ (neg_pos.2 n4), hρ, n4]
  · rw [NT]; linarith only [mul_pos hν h6M, mul_pos hρ h6N, hν, h6M, hρ, h6N]
  · rw [NT]; linarith only [mul_pos hν h7M, mul_pos hρ h7N, hν, h7M, hρ, h7N]
  · rw [NT]; linarith only [mul_pos hν h8M, mul_pos hρ h8N, hν, h8M, hρ, h8N]

/-- `M . W > 0`, `N . W > 0` (`R236comp.rs_pos`). -/
theorem MW_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) (hR : U36g.Residue236 F) :
    0 < ⟪x 4 - x 0, Wv x⟫ ∧ 0 < ⟪x 5 - x 0, Wv x⟫ := by
  obtain ⟨r4, r5⟩ := R236comp.rs_pos F hCR hR
  unfold Wv
  rw [inner_neg_right, inner_neg_right, inner_sub_left, inner_sub_left]
  constructor <;> linarith

theorem frame_orth (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) :
    x 2 - x 6 ≠ 0 ∧ Wv x ≠ 0 ∧ F.N 7 ≠ 0 ∧ ⟪x 2 - x 6, Wv x⟫ = 0 ∧ ⟪x 2 - x 6, F.N 7⟫ = 0 ∧
      ⟪Wv x, F.N 7⟫ = 0 := by
  have hx := H24.SAT.inj_of_fac F
  have h26 : x 2 ≠ x 6 := hx.ne (show (2 : Fin 7) ≠ 6 by decide)
  have hD0 : x 2 - x 6 ≠ 0 := sub_ne_zero.2 h26
  obtain ⟨hB4, hB5⟩ := HB.hB_of_core hCR hq hr
  obtain ⟨m4, m5⟩ := MW_pos F hCR hR
  have hW0 : Wv x ≠ 0 := fun h => by rw [h, inner_zero_right] at m4; exact lt_irrefl _ m4
  have hQ0 : F.N 7 ≠ 0 := fun h => by rw [h, inner_zero_left] at hB4; exact lt_irrefl _ hB4
  have tie := Kenobi.footVec_tie (C := x 3) h26
  have hDW : ⟪x 2 - x 6, Wv x⟫ = 0 := by
    unfold Wv; rw [inner_neg_right, inner_sub_left]; linarith
  have hDQ : ⟪x 2 - x 6, F.N 7⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]; ring
  have h1 : ⟪x 2 - x 3, F.N 7⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 7 2 (by decide), F.zero 7 3 (by decide)]; ring
  have hWQ : ⟪Wv x, F.N 7⟫ = 0 := by
    unfold Wv
    rw [Kenobi.footVec_eq, inner_neg_left, inner_sub_left, real_inner_smul_left, h1, hDQ]; ring
  exact ⟨hD0, hW0, hQ0, hDW, hDQ, hWQ⟩

theorem depth_45 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1) :
    ⟪x 0, Tv x⟫ < ⟪x 4, Tv x⟫ ∧ ⟪x 0, Tv x⟫ < ⟪x 5, Tv x⟫ := by
  obtain ⟨hD0, hW0, hQ0, hDW, hDQ, hWQ⟩ := frame_orth F hCR hq hr hR
  have e4 := O38SubC.orth3_inner (x 2 - x 6) (Wv x) (F.N 7) (x 4 - x 0) (Tv x) hD0 hW0 hQ0 hDW hDQ hWQ
  have e5 := O38SubC.orth3_inner (x 2 - x 6) (Wv x) (F.N 7) (x 5 - x 0) (Tv x) hD0 hW0 hQ0 hDW hDQ hWQ
  have hρ : 0 < rho x := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1
  have hν : 0 < nu x := A46b.nu_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).2
  obtain ⟨-, -, -, -, -, -, s7, -⟩ := T_signs F hCR hq hr hR hs1 ht1
  obtain ⟨hB4, hB5⟩ := HB.hB_of_core hCR hq hr
  obtain ⟨m4, m5⟩ := MW_pos F hCR hR
  have hTD : ⟪Tv x, x 2 - x 6⟫ = 0 := T_perpD
  have hTW : 0 < ⟪Tv x, Wv x⟫ := by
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

theorem tilt (F : S0xFac 9 s0x_S24 x) (hρ : 0 < rho x) (e3 eD : ℝ) :
    ∃ R : ℝ³, ⟪F.N 3, R⟫ = e3 * ⟪F.N 3, x 0 - x 1⟫ ∧ ⟪x 2 - x 6, R⟫ = eD ∧
      ∃ μ : ℝ, R = e3 • (x 0 - x 1) + μ • (x 4 - x 0) := by
  refine ⟨e3 • (x 0 - x 1) + ((e3 * ⟪x 2 - x 6, x 0 - x 1⟫ - eD) / rho x) • (x 4 - x 0), ?_, ?_,
    _, rfl⟩
  · have m3 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
      rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 4 (by decide)]; ring
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, m3]; ring
  · have hM : ⟪x 2 - x 6, x 4 - x 0⟫ = -rho x := by
      unfold rho; rw [real_inner_comm]; ring
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hM]
    field_simp; ring

theorem lex_up_tie {b d e : ℝ} (h0 : b = 0) (h : 0 < d) : LexPos3 b d e := Or.inr ⟨h0, Or.inl h⟩
theorem lex_dn_tie {b d e : ℝ} (h0 : b = 0) (h : d < 0) : LexPos3 (-b) (-d) (-e) :=
  Or.inr ⟨by rw [h0, neg_zero], Or.inl (neg_pos.2 h)⟩

/-- Row helper: three levels, third level breaks the tie. -/
theorem ll3 {b d e : ℝ³} {v w : Fin 7} (h0 : ⟪x v, b⟫ = ⟪x w, b⟫) (h1 : ⟪x v, d⟫ = ⟪x w, d⟫)
    (h2 : ⟪x v, e⟫ < ⟪x w, e⟫) : LL x b d e v w :=
  Or.inr ⟨by simpa [sub_eq_zero] using h0.symm, Or.inr ⟨by simpa [sub_eq_zero] using h1.symm, by simpa using h2⟩⟩

/-- `6 < 4` given a tie at level 1 and `z6 <= z4` at level 2 (third level `x4 - x6`). -/
theorem ll_64 {b d : ℝ³} (hx : x 4 ≠ x 6) (h0 : ⟪x 6, b⟫ = ⟪x 4, b⟫) (h1 : ⟪x 6, d⟫ ≤ ⟪x 4, d⟫) :
    LL x b d (x 4 - x 6) 6 4 := by
  rcases h1.lt_or_eq with h | h
  · exact ll_of_eq_lt h0 h
  · refine ll3 h0 h ?_
    have := real_inner_self_pos.2 (sub_ne_zero.2 hx)
    rw [inner_sub_left] at this; linarith

/-- `2 < 5` given a tie at level 1 and `z2 <= z5` at level 2 (third level `x5 - x2`). -/
theorem ll_25 {b d : ℝ³} (hx : x 5 ≠ x 2) (h0 : ⟪x 2, b⟫ = ⟪x 5, b⟫) (h1 : ⟪x 2, d⟫ ≤ ⟪x 5, d⟫) :
    LL x b d (x 5 - x 2) 2 5 := by
  rcases h1.lt_or_eq with h | h
  · exact ll_of_eq_lt h0 h
  · refine ll3 h0 h ?_
    have := real_inner_self_pos.2 (sub_ne_zero.2 hx)
    rw [inner_sub_left] at this; linarith

/-- Facet rows for the rim `rimP` (up `{3,6,7,8}`). -/
private theorem upP (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (R e : ℝ³) (h3 : 0 < ⟪F.N 3, R⟫) :
    ∀ t ∈ ({3, 6, 7, 8} : Finset (Fin 9)), LexPos3 ⟪F.N t, Tv x⟫ ⟪F.N t, R⟫ ⟪F.N t, e⟫ := by
  obtain ⟨-, -, -, s3, -, s6, s7, s8⟩ := T_signs F hCR hq hr hR hs1 ht1
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact lex_up_tie s3 h3
  · exact Or.inl s6
  · exact Or.inl s7
  · exact Or.inl s8

/-- Facet rows for `rimP` (down `{0,1,2,4,5}`). -/
private theorem dnP (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (R e : ℝ³) (h5 : ⟪F.N 5, Tv x⟫ < 0 ∨ (⟪F.N 5, Tv x⟫ = 0 ∧ ⟪F.N 5, R⟫ < 0)) :
    ∀ t ∈ ({0, 1, 2, 4, 5} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, Tv x⟫) (-⟪F.N t, R⟫) (-⟪F.N t, e⟫) := by
  obtain ⟨s0, s1, s2, -, s4, -, -, -⟩ := T_signs F hCR hq hr hR hs1 ht1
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
private theorem upN (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (R e : ℝ³) :
    ∀ t ∈ ({6, 7, 8} : Finset (Fin 9)), LexPos3 ⟪F.N t, Tv x⟫ ⟪F.N t, R⟫ ⟪F.N t, e⟫ := by
  obtain ⟨-, -, -, -, -, s6, s7, s8⟩ := T_signs F hCR hq hr hR hs1 ht1
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact Or.inl s6
  · exact Or.inl s7
  · exact Or.inl s8

/-- Facet rows for `rimN` (down `{0,..,5}`; `3` at level 2). -/
private theorem dnN (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (R e : ℝ³) (h3 : ⟪F.N 3, R⟫ < 0) (h5 : ⟪F.N 5, Tv x⟫ < 0) :
    ∀ t ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, Tv x⟫) (-⟪F.N t, R⟫) (-⟪F.N t, e⟫) := by
  obtain ⟨s0, s1, s2, s3, s4, -, -, -⟩ := T_signs F hCR hq hr hR hs1 ht1
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lp_neg s0
  · exact lp_neg s1
  · exact lp_neg s2
  · exact lex_dn_tie s3 h3
  · exact lp_neg s4
  · exact lp_neg h5

theorem close_low4 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (R : ℝ³) (h3 : 0 < ⟪F.N 3, R⟫) (hDR : 0 < ⟪x 2 - x 6, R⟫)
    (h5 : ⟪F.N 5, Tv x⟫ < 0 ∨ (⟪F.N 5, Tv x⟫ = 0 ∧ ⟪F.N 5, R⟫ < 0))
    (h46 : LL x (Tv x) R (x 4 - x 6) 4 6) : Gen.LexAny F := by
  obtain ⟨d4, d5⟩ := depth_45 F hCR hq hr hR hs1 ht1
  have hDR' : ⟪x 6, R⟫ < ⟪x 2, R⟫ := by rw [inner_sub_left] at hDR; linarith
  refine gen_closer F rimP (by norm_num) rimP_inj {3, 6, 7, 8} {0, 1, 2, 4, 5} rimP_cyc (Tv x) R (x 4 - x 6)
    (upP F hCR hq hr hR hs1 ht1 R _ h3) (dnP F hCR hq hr hR hs1 ht1 R _ h5) prsLow4 ?_ prs_ok.1
  intro p hp
  simp only [prsLow4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ll_of_lt d4
  · exact h46
  · exact ll_of_eq_lt T_z26.symm hDR'
  · exact ll_of_lt d5

theorem close_low5 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (R : ℝ³) (h3 : 0 < ⟪F.N 3, R⟫) (hDR : ⟪x 2 - x 6, R⟫ < 0)
    (h5 : ⟪F.N 5, Tv x⟫ < 0 ∨ (⟪F.N 5, Tv x⟫ = 0 ∧ ⟪F.N 5, R⟫ < 0))
    (h52 : LL x (Tv x) R (x 4 - x 6) 5 2) : Gen.LexAny F := by
  obtain ⟨d4, d5⟩ := depth_45 F hCR hq hr hR hs1 ht1
  have hDR' : ⟪x 2, R⟫ < ⟪x 6, R⟫ := by rw [inner_sub_left] at hDR; linarith
  refine gen_closer F rimP (by norm_num) rimP_inj {3, 6, 7, 8} {0, 1, 2, 4, 5} rimP_cyc (Tv x) R (x 4 - x 6)
    (upP F hCR hq hr hR hs1 ht1 R _ h3) (dnP F hCR hq hr hR hs1 ht1 R _ h5) prsLow5 ?_ prs_ok.2.1
  intro p hp
  simp only [prsLow5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ll_of_lt d5
  · exact h52
  · exact ll_of_eq_lt T_z26 hDR'
  · exact ll_of_lt d4

/-- `z3 > z4` or `z3 > z5` (any view `Tv`): `s + t > 1` and `z4, z5 > z0`. -/
theorem z3_gt_min (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1) :
    ⟪x 4, Tv x⟫ < ⟪x 3, Tv x⟫ ∨ ⟪x 5, Tv x⟫ < ⟪x 3, Tv x⟫ := by
  have hx3 := hCR.2.2.2.2.2.2.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hst := TailHinge.s_add_t_gt_one F hx3
  obtain ⟨d4, d5⟩ := depth_45 F hCR hq hr hR hs1 ht1
  have L := depth3 hx3 (Tv x)
  rw [inner_sub_left, inner_sub_left, inner_sub_left] at L
  rcases le_total ⟪x 4, Tv x⟫ ⟪x 5, Tv x⟫ with h | h
  · left; linarith only [mul_nonneg ht.le (sub_nonneg.2 h), mul_pos hst (sub_pos.2 d4), L, ht, h, hst, d4]
  · right; linarith only [mul_nonneg hs.le (sub_nonneg.2 h), mul_pos hst (sub_pos.2 d5), L, hs, h, hst, d5]

theorem close_high (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (R : ℝ³) (h3 : ⟪F.N 3, R⟫ < 0) (hDR : 0 < ⟪x 2 - x 6, R⟫) (h5 : ⟪F.N 5, Tv x⟫ < 0)
    (h4 : ⟪x 2, Tv x⟫ < ⟪x 4, Tv x⟫) (h5' : ⟪x 2, Tv x⟫ < ⟪x 5, Tv x⟫) : Gen.LexAny F := by
  have hDR' : ⟪x 6, R⟫ < ⟪x 2, R⟫ := by rw [inner_sub_left] at hDR; linarith
  have hU := upN F hCR hq hr hR hs1 ht1 R (x 4 - x 6)
  have hD := dnN F hCR hq hr hR hs1 ht1 R (x 4 - x 6) h3 h5
  rcases z3_gt_min F hCR hq hr hR hs1 ht1 with h | h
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

theorem close_tie4 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (R : ℝ³) (h3 : ⟪F.N 3, R⟫ < 0) (hDR : 0 < ⟪x 2 - x 6, R⟫) (h5 : ⟪F.N 5, Tv x⟫ < 0)
    (h4 : ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫) (h5' : ⟪x 2, Tv x⟫ < ⟪x 5, Tv x⟫) : Gen.LexAny F := by
  have hx3 := hCR.2.2.2.2.2.2.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hst := TailHinge.s_add_t_gt_one F hx3
  obtain ⟨d4, d5⟩ := depth_45 F hCR hq hr hR hs1 ht1
  have hx := H24.SAT.inj_of_fac F
  have h46 : x 4 ≠ x 6 := hx.ne (show (4 : Fin 7) ≠ 6 by decide)
  have hDR' : ⟪x 6, R⟫ < ⟪x 2, R⟫ := by rw [inner_sub_left] at hDR; linarith
  have h43 : ⟪x 4, Tv x⟫ < ⟪x 3, Tv x⟫ := by
    have L := depth3 hx3 (Tv x)
    rw [inner_sub_left, inner_sub_left, inner_sub_left] at L
    linarith only [mul_pos ht (show 0 < ⟪x 5, Tv x⟫ - ⟪x 4, Tv x⟫ by linarith),
      mul_pos hst (sub_pos.2 d4), h4, h5', L, ht, hst, d4]
  have hU := upN F hCR hq hr hR hs1 ht1 R (x 4 - x 6)
  have hD := dnN F hCR hq hr hR hs1 ht1 R (x 4 - x 6) h3 h5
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

theorem close_tie5 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (R : ℝ³) (h3 : ⟪F.N 3, R⟫ < 0) (hDR : ⟪x 2 - x 6, R⟫ < 0) (h5 : ⟪F.N 5, Tv x⟫ < 0)
    (h5' : ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫) (h4 : ⟪x 2, Tv x⟫ < ⟪x 4, Tv x⟫) : Gen.LexAny F := by
  have hx3 := hCR.2.2.2.2.2.2.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hst := TailHinge.s_add_t_gt_one F hx3
  obtain ⟨d4, d5⟩ := depth_45 F hCR hq hr hR hs1 ht1
  have hx := H24.SAT.inj_of_fac F
  have h52 : x 5 ≠ x 2 := hx.ne (show (5 : Fin 7) ≠ 2 by decide)
  have hDR' : ⟪x 2, R⟫ < ⟪x 6, R⟫ := by rw [inner_sub_left] at hDR; linarith
  have h53 : ⟪x 5, Tv x⟫ < ⟪x 3, Tv x⟫ := by
    have L := depth3 hx3 (Tv x)
    rw [inner_sub_left, inner_sub_left, inner_sub_left] at L
    linarith only [mul_pos hs (show 0 < ⟪x 4, Tv x⟫ - ⟪x 5, Tv x⟫ by linarith),
      mul_pos hst (sub_pos.2 d5), h5', h4, L, hs, hst, d5]
  have hU := upN F hCR hq hr hR hs1 ht1 R (x 5 - x 2)
  have hD := dnN F hCR hq hr hR hs1 ht1 R (x 5 - x 2) h3 h5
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

/-- A65 2b: `tau > 0` and not the simultaneous tie `z4 = z5 = H` give `LexAny`.
Cases on `z4` vs `H` and `z5` vs `H`; tilts from `tilt` with `e3 = ±1`, `eD = ±1`;
`n5(T) < 0` from `n5_T` and `F.neg 5 0`. -/
private theorem tau_pos_generic (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (hτ : 0 < tau x) (hne : ¬ (⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫ ∧ ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫)) : Gen.LexAny F := by
  have hρ : 0 < rho x := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1
  have hA := n3A_pos F
  have h5 : ⟪F.N 5, Tv x⟫ < 0 := by
    rw [n5_T F]; exact mul_neg_of_pos_of_neg hτ (F.neg 5 0 (by decide))
  obtain ⟨Rpp, a1, a2, -⟩ := tilt F hρ 1 1
  obtain ⟨Rpm, b1, b2, -⟩ := tilt F hρ 1 (-1)
  obtain ⟨Rmp, c1, c2, -⟩ := tilt F hρ (-1) 1
  obtain ⟨Rmm, d1, d2, -⟩ := tilt F hρ (-1) (-1)
  rcases lt_trichotomy ⟪x 4, Tv x⟫ ⟪x 2, Tv x⟫ with h4 | h4 | h4
  · -- `z4 < H = z6`
    exact close_low4 F hCR hq hr hR hs1 ht1 Rpp (by rw [a1]; linarith) (by rw [a2]; norm_num) (Or.inl h5)
      (ll_of_lt (show ⟪x 4, Tv x⟫ < ⟪x 6, Tv x⟫ by rw [← T_z26]; exact h4))
  · rcases lt_trichotomy ⟪x 5, Tv x⟫ ⟪x 2, Tv x⟫ with h5' | h5' | h5'
    · exact close_low5 F hCR hq hr hR hs1 ht1 Rpm (by rw [b1]; linarith) (by rw [b2]; norm_num) (Or.inl h5)
        (ll_of_lt h5')
    · exact absurd ⟨h4, h5'⟩ hne
    · exact close_tie4 F hCR hq hr hR hs1 ht1 Rmp (by rw [c1]; linarith) (by rw [c2]; norm_num) h5 h4 h5'
  · rcases lt_trichotomy ⟪x 5, Tv x⟫ ⟪x 2, Tv x⟫ with h5' | h5' | h5'
    · exact close_low5 F hCR hq hr hR hs1 ht1 Rpm (by rw [b1]; linarith) (by rw [b2]; norm_num) (Or.inl h5)
        (ll_of_lt h5')
    · exact close_tie5 F hCR hq hr hR hs1 ht1 Rmm (by rw [d1]; linarith) (by rw [d2]; norm_num) h5 h5' h4
    · exact close_high F hCR hq hr hR hs1 ht1 Rmp (by rw [c1]; linarith) (by rw [c2]; norm_num) h5 h4 h5'

/-! ## 2c: the simultaneous tie -/

/-- `a = d > 1` contradicts `p <= max(a, d)`: `p - 1 = (s + t)(a - 1) > a - 1` (`quad_obl`, `s + t > 1`). -/
private theorem p_gt_of_ad (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (had : oblX0 x 4 = oblX0 x 5) (ha : 1 < oblX0 x 4) : max (oblX0 x 4) (oblX0 x 5) < oblX0 x 3 := by
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  obtain ⟨Q0, -, -⟩ := A61.quad_obl F hs ht hCR.2.2.2.2.2.2.1
  have hst := TailHinge.s_add_t_gt_one F hCR.2.2.2.2.2.2.1
  rw [← had, max_self]
  rw [← had] at Q0
  linarith only [mul_pos hst (sub_pos.2 ha), Q0, hst, ha]

/-- The two height equations of facet `0345` (`A61.pgt_closed` step (e)). -/
private theorem n3_E45 (F : S0xFac 9 s0x_S24 x) :
    oblX0 x 4 * ⟪F.N 3, x 0 - x 1⟫ + oblX2 x 4 * ⟪F.N 3, x 2 - x 1⟫ +
      oblX6 x 4 * ⟪F.N 3, x 6 - x 1⟫ = ⟪F.N 3, x 0 - x 1⟫ ∧
    oblX0 x 5 * ⟪F.N 3, x 0 - x 1⟫ + oblX2 x 5 * ⟪F.N 3, x 2 - x 1⟫ +
      oblX6 x 5 * ⟪F.N 3, x 6 - x 1⟫ = ⟪F.N 3, x 0 - x 1⟫ := by
  have hnA : ⟪F.N 3, x 0 - x 1⟫ = -F.f 3 (x 1) := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; ring
  constructor
  · have h : ⟪F.N 3, x 4 - x 1⟫ = -F.f 3 (x 1) := by
      rw [F.inner_sub, F.zero 3 4 (by decide)]; ring
    rw [hrep' F 4] at h
    simp only [capView, inner_add_right, real_inner_smul_right] at h
    linarith
  · have h : ⟪F.N 3, x 5 - x 1⟫ = -F.f 3 (x 1) := by
      rw [F.inner_sub, F.zero 3 5 (by decide)]; ring
    rw [hrep' F 5] at h
    simp only [capView, inner_add_right, real_inner_smul_right] at h
    linarith

/-- `Tv` in the frame `A, B, C` (`tau` is its `A` coordinate). -/
theorem Tv_frame (F : S0xFac 9 s0x_S24 x) :
    Tv x = tau x • (x 0 - x 1) + (nu x * oblX2 x 4 + rho x * oblX2 x 5) • (x 2 - x 1) +
      (nu x * oblX6 x 4 + rho x * oblX6 x 5) • (x 6 - x 1) := by
  have h4 := hrep' F 4
  have h5 := hrep' F 5
  unfold capView at h4 h5
  have hM : x 4 - x 0 = (oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
      oblX6 x 4 • (x 6 - x 1) := by
    rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, h4]; module
  have hN : x 5 - x 0 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) +
      oblX6 x 5 • (x 6 - x 1) := by
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, h5]; module
  unfold Tv tau; rw [hM, hN]; module

/-- Depth of `v` at any view in frame coordinates. -/
theorem dep_obl (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (R : ℝ³) :
    ⟪x v - x 1, R⟫ = oblX0 x v * ⟪x 0 - x 1, R⟫ + oblX2 x v * ⟪x 2 - x 1, R⟫ +
      oblX6 x v * ⟪x 6 - x 1, R⟫ := by
  rw [hrep' F v]; unfold capView
  simp only [inner_add_left, real_inner_smul_left]

private theorem simTie_hh (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (h4 : ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫) : ⟪x 0 - x 1, Tv x⟫ < ⟪x 2 - x 1, Tv x⟫ := by
  have := (depth_45 F hCR hq hr hR hs1 ht1).1
  rw [inner_sub_left, inner_sub_left]; linarith

private theorem simTie_hH (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (h4 : ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫) : 0 < ⟪x 2 - x 1, Tv x⟫ := by
  have hh := simTie_hh F hCR hq hr hR hs1 ht1 h4
  have hρ : 0 < rho x := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1
  have hν : 0 < nu x := A46b.nu_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).2
  obtain ⟨m4, m5⟩ := MW_pos F hCR hR
  have hTW : 0 < ⟪Tv x, Wv x⟫ := by
    unfold Tv; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linarith only [mul_pos hν m4, mul_pos hρ m5, hν, m4, hρ, m5]
  have hTD := T_perpD (x := x)
  have eW : ⟪Tv x, Wv x⟫ = ⟪x 3 - x 2, Tv x⟫ := by
    have : Wv x = (x 3 - x 2) + Kenobi.footLam (x 2) (x 6) (x 3) • (x 2 - x 6) := by
      unfold Wv; rw [Kenobi.footVec_eq]; module
    rw [this, inner_add_right, real_inner_smul_right, hTD, real_inner_comm]; ring
  have e32 : ⟪x 3 - x 2, Tv x⟫ = ⟪x 3 - x 1, Tv x⟫ - ⟪x 2 - x 1, Tv x⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have d3 := dep_obl F 3 (Tv x)
  have z26 := T_z26 (x := x)
  have z6H : ⟪x 6 - x 1, Tv x⟫ = ⟪x 2 - x 1, Tv x⟫ := by rw [inner_sub_left, inner_sub_left, z26]
  have hp : 0 < oblX0 x 3 := (M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have ho := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
  have hqr : 0 < oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3 at ho; exact (div_pos_iff_of_pos_right hp).1 ho
  rw [eW, e32, d3, z6H] at hTW
  by_contra h; push Not at h
  linarith only [mul_pos hp (sub_pos.2 hh),
    mul_nonneg (show 0 ≤ oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1 by linarith) (neg_nonneg.2 h),
    hTW, hp, hh, hqr, h]

/-- The case `U = V` of A65 2c: `a = d > 1`. -/
private theorem simTie_UV (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (hτ : 0 < tau x) (h4 : ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫) (h5 : ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫)
    (hUV : ⟪F.N 3, x 2 - x 1⟫ = ⟪F.N 3, x 6 - x 1⟫) :
    oblX0 x 4 = oblX0 x 5 ∧ 1 < oblX0 x 4 := by
  have hρ : 0 < rho x := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1
  have hν : 0 < nu x := A46b.nu_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).2
  obtain ⟨-, -, -, s3, -, -, -, -⟩ := T_signs F hCR hq hr hR hs1 ht1
  have hκ := n3A_pos F
  obtain ⟨E4, E5⟩ := n3_E45 F
  have Tt := M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
  have he : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
  have hc : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have z26 := T_z26 (x := x)
  have hH := simTie_hH F hCR hq hr hR hs1 ht1 h4
  have z6H : ⟪x 6 - x 1, Tv x⟫ = ⟪x 2 - x 1, Tv x⟫ := by rw [inner_sub_left, inner_sub_left, z26]
  have n3T : tau x * ⟪F.N 3, x 0 - x 1⟫ + (nu x * oblX2 x 4 + rho x * oblX2 x 5) * ⟪F.N 3, x 2 - x 1⟫ +
      (nu x * oblX6 x 4 + rho x * oblX6 x 5) * ⟪F.N 3, x 6 - x 1⟫ = 0 := by
    have h := s3
    rw [Tv_frame F] at h
    simpa only [inner_add_right, real_inner_smul_right] using h
  rw [← hUV] at E4 E5 n3T
  have hU : ⟪F.N 3, x 2 - x 1⟫ < 0 := by
    by_contra h; push Not at h
    have hβγ : 0 < (nu x * oblX2 x 4 + rho x * oblX2 x 5) + (nu x * oblX6 x 4 + rho x * oblX6 x 5) := by
      positivity
    linarith only [mul_pos hτ hκ, mul_nonneg hβγ.le h, n3T, hτ, hκ, hβγ, h]
  have e4h : oblX0 x 4 * ⟪x 0 - x 1, Tv x⟫ + (oblX2 x 4 + oblX6 x 4) * ⟪x 2 - x 1, Tv x⟫ =
      ⟪x 2 - x 1, Tv x⟫ := by
    have d := dep_obl F 4 (Tv x)
    have e : ⟪x 4 - x 1, Tv x⟫ = ⟪x 2 - x 1, Tv x⟫ := by rw [inner_sub_left, inner_sub_left, h4]
    rw [z6H] at d; linarith only [d, e]
  have e5h : oblX0 x 5 * ⟪x 0 - x 1, Tv x⟫ + (oblX2 x 5 + oblX6 x 5) * ⟪x 2 - x 1, Tv x⟫ =
      ⟪x 2 - x 1, Tv x⟫ := by
    have d := dep_obl F 5 (Tv x)
    have e : ⟪x 5 - x 1, Tv x⟫ = ⟪x 2 - x 1, Tv x⟫ := by rw [inner_sub_left, inner_sub_left, h5]
    rw [z6H] at d; linarith only [d, e]
  have ea : oblX0 x 4 * (⟪F.N 3, x 2 - x 1⟫ * ⟪x 0 - x 1, Tv x⟫ - ⟪F.N 3, x 0 - x 1⟫ * ⟪x 2 - x 1, Tv x⟫) =
      (⟪F.N 3, x 2 - x 1⟫ - ⟪F.N 3, x 0 - x 1⟫) * ⟪x 2 - x 1, Tv x⟫ := by
    linear_combination ⟪F.N 3, x 2 - x 1⟫ * e4h - ⟪x 2 - x 1, Tv x⟫ * E4
  have ed : oblX0 x 5 * (⟪F.N 3, x 2 - x 1⟫ * ⟪x 0 - x 1, Tv x⟫ - ⟪F.N 3, x 0 - x 1⟫ * ⟪x 2 - x 1, Tv x⟫) =
      (⟪F.N 3, x 2 - x 1⟫ - ⟪F.N 3, x 0 - x 1⟫) * ⟪x 2 - x 1, Tv x⟫ := by
    linear_combination ⟪F.N 3, x 2 - x 1⟫ * e5h - ⟪x 2 - x 1, Tv x⟫ * E5
  have hY : (⟪F.N 3, x 2 - x 1⟫ - ⟪F.N 3, x 0 - x 1⟫) * ⟪x 2 - x 1, Tv x⟫ ≠ 0 :=
    mul_ne_zero (by linarith) hH.ne'
  have hX : ⟪F.N 3, x 2 - x 1⟫ * ⟪x 0 - x 1, Tv x⟫ - ⟪F.N 3, x 0 - x 1⟫ * ⟪x 2 - x 1, Tv x⟫ ≠ 0 :=
    fun h0 => hY (by rw [← ea, h0, mul_zero])
  refine ⟨mul_right_cancel₀ hX (ea.trans ed.symm), ?_⟩
  by_contra h; push Not at h
  linarith only [mul_nonneg (sub_nonneg.2 h) hκ.le, mul_pos (add_pos hb hc) (neg_pos.2 hU), E4, h,
    hκ, hb, hc, hU]

/-! ## 2c, case `U < V`: the abstract choice of the tilt `R` -/

private theorem exists_dual {A B C : ℝ³} (hli : LinearIndependent ℝ ![A, B, C]) (l0 l1 l2 : ℝ) :
    ∃ R : ℝ³, ⟪A, R⟫ = l0 ∧ ⟪B, R⟫ = l1 ∧ ⟪C, R⟫ = l2 := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ ℝ³ := by simp
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb : ⇑b = ![A, B, C] := coe_basisOfLinearIndependentOfCardEqFinrank hli hcard
  have b0 : b 0 = A := by simp [hb]
  have b1 : b 1 = B := by simp [hb]
  have b2 : b 2 = C := by simp [hb]
  refine ⟨(InnerProductSpace.toDual ℝ ℝ³).symm
    (LinearMap.toContinuousLinearMap (l0 • b.coord 0 + l1 • b.coord 1 + l2 • b.coord 2)),
    ?_, ?_, ?_⟩
  · rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, ← b0]; simp [Module.Basis.coord_apply]
  · rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, ← b1]; simp [Module.Basis.coord_apply]
  · rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, ← b2]; simp [Module.Basis.coord_apply]

/-- Choice of the tilt: with `n ⟂ T`, `A.T = h H`, `B.T = C.T = H`, the heights `a h + b + c = d h + e + f = 1` and
`a f < c d`, there is `R` with `n.R > 0` and either `D1, D2 < 0` or `D1, D2 > 0`, `D3 < D2`
(`D1 = (P5 - B).R`, `D2 = (B - C).R`, `D3 = (P4 - C).R`). -/
theorem core_R {A B C n T P4 P5 : ℝ³} (hli : LinearIndependent ℝ ![A, B, C])
    {a b c d e f h H : ℝ} (hd : 0 < d) (hH : 0 < H) (hnT : ⟪n, T⟫ = 0) (hA : ⟪A, T⟫ = h * H)
    (hB : ⟪B, T⟫ = H) (hC : ⟪C, T⟫ = H) (hn : n ≠ 0)
    (hP4 : P4 = a • A + b • B + c • C) (hP5 : P5 = d • A + e • B + f • C)
    (e4 : a * h + b + c = 1) (e5 : d * h + e + f = 1) (hcd : f * a < c * d) :
    ∃ R : ℝ³, 0 < ⟪n, R⟫ ∧ ((⟪P5 - B, R⟫ < 0 ∧ ⟪B - C, R⟫ < 0) ∨
      (0 < ⟪P5 - B, R⟫ ∧ 0 < ⟪B - C, R⟫ ∧ ⟪P4 - C, R⟫ < ⟪B - C, R⟫)) := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ ℝ³ := by simp
  let bs := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb : ⇑bs = ![A, B, C] := coe_basisOfLinearIndependentOfCardEqFinrank hli hcard
  obtain ⟨l0, l1, l2, hnl⟩ : ∃ l0 l1 l2 : ℝ, n = l0 • A + l1 • B + l2 • C := by
    refine ⟨bs.repr n 0, bs.repr n 1, bs.repr n 2, ?_⟩
    conv_lhs => rw [← bs.sum_repr n]
    simp [Fin.sum_univ_three, hb]
  have hl : l0 * h + l1 + l2 = 0 := by
    have h0 := congrArg (fun y => ⟪y, T⟫) hnl
    simp only [inner_add_left, real_inner_smul_left, hA, hB, hC, hnT] at h0
    have : (l0 * h + l1 + l2) * H = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hH.ne'
  have hnz : l0 ≠ 0 ∨ l1 ≠ 0 ∨ l2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨c0, c1, c2⟩ := hcon
    apply hn; rw [hnl, c0, c1, c2]; simp
  have pick : ∀ D1 D2 : ℝ, ∃ R : ℝ³, ⟪P5 - B, R⟫ = D1 ∧ ⟪B - C, R⟫ = D2 ∧
      ⟪n, R⟫ = l0 * ((D1 - (e - 1) * D2) / d) + l1 * D2 ∧
      ⟪P4 - C, R⟫ = a * ((D1 - (e - 1) * D2) / d) + b * D2 := by
    intro D1 D2
    obtain ⟨R, r0, r1, r2⟩ := exists_dual hli ((D1 - (e - 1) * D2) / d) D2 0
    refine ⟨R, ?_, ?_, ?_, ?_⟩
    · rw [hP5]; simp only [inner_sub_left, inner_add_left, real_inner_smul_left, r0, r1, r2]
      field_simp; ring
    · simp only [inner_sub_left, r1, r2]; ring
    · rw [hnl]; simp only [inner_add_left, real_inner_smul_left, r0, r1, r2]; ring
    · rw [hP4]; simp only [inner_sub_left, inner_add_left, real_inner_smul_left, r0, r1, r2]; ring
  set β : ℝ := l1 - l0 * (e - 1) / d with hβ
  have nform : ∀ D1 D2 : ℝ, l0 * ((D1 - (e - 1) * D2) / d) + l1 * D2 = (l0 / d) * D1 + β * D2 := by
    intro D1 D2; rw [hβ]; field_simp; ring
  by_cases hl0 : l0 < 0
  · obtain ⟨R, r1, r2, r3, r4⟩ := pick (-(d * (|β| + 1) / (-l0))) (-1)
    refine ⟨R, ?_, Or.inl ⟨?_, ?_⟩⟩
    · rw [r3, nform]
      have hl0' : l0 ≠ 0 := hl0.ne
      have : l0 / d * -(d * (|β| + 1) / (-l0)) = |β| + 1 := by field_simp
      rw [this]; linarith only [le_abs_self β]
    · rw [r1]; have : 0 < d * (|β| + 1) / (-l0) :=
        div_pos (mul_pos hd (by positivity)) (by linarith only [hl0])
      linarith only [this]
    · rw [r2]; norm_num
  by_cases hb0 : β < 0
  · obtain ⟨R, r1, r2, r3, r4⟩ := pick (-1) (-((l0 / d + 1) / (-β)))
    push Not at hl0
    have hpos : 0 < (l0 / d + 1) / (-β) := by
      have : 0 ≤ l0 / d := div_nonneg hl0 hd.le
      apply div_pos (by linarith only [this, hb0]); linarith only [this, hb0]
    refine ⟨R, ?_, Or.inl ⟨?_, ?_⟩⟩
    · rw [r3, nform]
      have hβ0 : β ≠ 0 := hb0.ne
      have : β * -((l0 / d + 1) / (-β)) = l0 / d + 1 := by field_simp
      linarith only [this]
    · rw [r1]; norm_num
    · rw [r2]; linarith
  push Not at hl0 hb0
  have hpos : 0 < l0 ∨ 0 < β := by
    by_contra hcon
    push Not at hcon
    have h0 : l0 = 0 := le_antisymm hcon.1 hl0
    have h1 : β = 0 := le_antisymm hcon.2 hb0
    have h1' : l1 = 0 := by rw [hβ, h0] at h1; simpa using h1
    have h2 : l2 = 0 := by rw [h0, h1'] at hl; linarith
    rcases hnz with h | h | h <;> contradiction
  have hδ : 0 < (c * d - f * a) / (2 * (|a| + 1)) := by
    apply div_pos (by linarith); positivity
  obtain ⟨R, r1, r2, r3, r4⟩ := pick ((c * d - f * a) / (2 * (|a| + 1))) 1
  refine ⟨R, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
  · rw [r3, nform]
    have hq : 0 ≤ l0 / d := div_nonneg hl0 hd.le
    rcases hpos with h' | h'
    · have : 0 < l0 / d := div_pos h' hd
      linarith only [mul_pos this hδ, hb0, this, hδ]
    · linarith only [mul_nonneg hq hδ.le, h', hq, hδ]
  · rw [r1]; exact hδ
  · rw [r2]; norm_num
  · rw [r4, r2]
    set δ := (c * d - f * a) / (2 * (|a| + 1)) with hδdef
    have hδ2 : δ * (2 * (|a| + 1)) = c * d - f * a := by rw [hδdef]; field_simp
    have haδ : a * δ < c * d - f * a := by
      nlinarith only [le_abs_self a, abs_nonneg a, mul_pos hδ (show (0:ℝ) < |a| + 1 by positivity),
        hcd, hδ, hδ2]
    have hk : (a * ((δ - (e - 1) * 1) / d) + b * 1 - 1) * d = a * δ - (c * d - f * a) := by
      have h0 : (a * ((δ - (e - 1) * 1) / d) + b * 1 - 1) * d = a * δ - a * (e - 1) + b * d - d := by
        field_simp
      rw [h0]; linear_combination d * e4 - a * e5
    have : a * ((δ - (e - 1) * 1) / d) + b * 1 - 1 < 0 := by
      by_contra hh; push Not at hh
      linarith only [mul_nonneg hh hd.le, haδ, hk, hh, hd]
    linarith

/-! ## 2c, case `U < V`: the split on `rimP` -/

theorem simTie_e45 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫)
    (h5 : ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫) :
    oblX0 x 4 * ⟪x 0 - x 1, Tv x⟫ + (oblX2 x 4 + oblX6 x 4) * ⟪x 2 - x 1, Tv x⟫ =
      ⟪x 2 - x 1, Tv x⟫ ∧
    oblX0 x 5 * ⟪x 0 - x 1, Tv x⟫ + (oblX2 x 5 + oblX6 x 5) * ⟪x 2 - x 1, Tv x⟫ =
      ⟪x 2 - x 1, Tv x⟫ := by
  have z26 := T_z26 (x := x)
  have z6H : ⟪x 6 - x 1, Tv x⟫ = ⟪x 2 - x 1, Tv x⟫ := by rw [inner_sub_left, inner_sub_left, z26]
  constructor
  · have d := dep_obl F 4 (Tv x)
    have e : ⟪x 4 - x 1, Tv x⟫ = ⟪x 2 - x 1, Tv x⟫ := by rw [inner_sub_left, inner_sub_left, h4]
    rw [z6H] at d; linarith
  · have d := dep_obl F 5 (Tv x)
    have e : ⟪x 5 - x 1, Tv x⟫ = ⟪x 2 - x 1, Tv x⟫ := by rw [inner_sub_left, inner_sub_left, h5]
    rw [z6H] at d; linarith

/-- `025` support at `x4`: `f (1 - a - b) + c (d + e - 1) > 0`. -/
theorem P1_025 (F : S0xFac 9 s0x_S24 x) (hf : 0 < oblX6 x 5) :
    0 < oblX6 x 5 * (1 - oblX0 x 4 - oblX2 x 4) + oblX6 x 4 * (oblX0 x 5 + oblX2 x 5 - 1) := by
  have e4 := T24.M4.fac_eval F 2 4
  have e5 := T24.M4.fac_eval F 2 5
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e4 e5
  rw [F.zero 2 5 (by decide)] at e5
  have n4 := F.neg 2 4 (by decide)
  have n1 := F.neg 2 1 (by decide)
  have key : (-F.f 2 (x 1)) * (oblX6 x 5 * (1 - oblX0 x 4 - oblX2 x 4) +
      oblX6 x 4 * (oblX0 x 5 + oblX2 x 5 - 1)) = -oblX6 x 5 * F.f 2 (x 4) := by
    linear_combination oblX6 x 5 * e4 - oblX6 x 4 * e5
  by_contra hn; push Not at hn
  linarith only [mul_nonpos_of_nonneg_of_nonpos (neg_pos.2 n1).le hn, mul_pos hf (neg_pos.2 n4),
    key, n1, hn, hf, n4]

def patP : Fin 9 → Bool := fun t => decide (t = 3 ∨ t = 6 ∨ t = 7 ∨ t = 8)

theorem patP_cyc : S0xCycOK s0x_S24 rimP patP := by unfold S0xCycOK; decide

theorem rowsP : ∀ i j : ZMod 5, i ≠ 0 → (j = i ∨ j = i + 1) → j ≠ 2 →
    (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨
      (i = 4 ∧ j = 0) := by
  have h : ∀ i j : Fin 5, i ≠ 0 → (j = i ∨ j = i + 1) → j ≠ 2 →
    (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨
      (i = 4 ∧ j = 0) := by decide
  exact h

theorem det3_T_N (E : ℝ³) :
    det3 E (x 5 - x 0) (Tv x) = nu x * det3 E (x 5 - x 0) (x 4 - x 0) := by
  unfold Tv
  simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

theorem det3_E4 (R : ℝ³) :
    det3 (x 0 - x 4) (x 5 - x 0) R = det3 R (x 5 - x 0) (x 4 - x 0) ∧
      det3 (x 0 - x 4) (x 5 - x 0) (x 4 - x 0) = 0 := by
  constructor <;>
  · simp only [det3_expand, PiLp.sub_apply]
    ring

theorem simTie_split (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (hτ : 0 < tau x) (h4 : ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫) (h5 : ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫)
    (hUV : ⟪F.N 3, x 2 - x 1⟫ < ⟪F.N 3, x 6 - x 1⟫) (R : ℝ³) (h3 : 0 < ⟪F.N 3, R⟫)
    (d1 : 0 < ⟪x 5 - x 2, R⟫) (d2 : 0 < ⟪x 2 - x 6, R⟫)
    (d3 : ⟪x 4 - x 6, R⟫ < ⟪x 2 - x 6, R⟫) : Gen.SplitAny F := by
  have hν : 0 < nu x := A46b.nu_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).2
  have hn5 : ⟪F.N 5, Tv x⟫ < 0 := by
    rw [n5_T F]; exact mul_neg_of_pos_of_neg hτ (F.neg 5 0 (by decide))
  have hhh := simTie_hh F hCR hq hr hR hs1 ht1 h4
  rw [inner_sub_left, inner_sub_left] at hhh
  have z26 := T_z26 (x := x)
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
  have hU := upP F hCR hq hr hR hs1 ht1 R (x 4 - x 6) h3
  have hD := dnP F hCR hq hr hR hs1 ht1 R (x 4 - x 6) (Or.inl hn5)
  have hfac : ∀ t : Fin 9, LexPos3 (if patP t then ⟪F.N t, Tv x⟫ else -⟪F.N t, Tv x⟫)
      (if patP t then ⟪F.N t, R⟫ else -⟪F.N t, R⟫)
      (if patP t then ⟪F.N t, x 4 - x 6⟫ else -⟪F.N t, x 4 - x 6⟫) := by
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
  have e62 : ⟪x 6 - x 2, R⟫ = -⟪x 2 - x 6, R⟫ := by rw [← inner_neg_left, neg_sub]
  have e42 : ⟪x 4 - x 2, R⟫ = ⟪x 4 - x 6, R⟫ - ⟪x 2 - x 6, R⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have dep5 : LexPos3 (1 * ⟪x 5 - x 2, Tv x⟫) (1 * ⟪x 5 - x 2, R⟫) (1 * ⟪x 5 - x 2, x 4 - x 6⟫) :=
    Or.inr ⟨by rw [inner_sub_left]; linarith only [h5, d1], Or.inl (by linarith only [h5, d1])⟩
  have dep6 : LexPos3 (-1 * ⟪x 6 - x 2, Tv x⟫) (-1 * ⟪x 6 - x 2, R⟫) (-1 * ⟪x 6 - x 2, x 4 - x 6⟫) :=
    Or.inr ⟨by rw [inner_sub_left]; linarith only [z26, d2, e62], Or.inl (by linarith only [z26, d2, e62])⟩
  have dep4 : LexPos3 (-1 * ⟪x 4 - x 2, Tv x⟫) (-1 * ⟪x 4 - x 2, R⟫) (-1 * ⟪x 4 - x 2, x 4 - x 6⟫) :=
    Or.inr ⟨by rw [inner_sub_left]; linarith only [h4, d3, e42], Or.inl (by linarith only [h4, d3, e42])⟩
  have dep0 : LexPos3 (-1 * ⟪x 0 - x 2, Tv x⟫) (-1 * ⟪x 0 - x 2, R⟫) (-1 * ⟪x 0 - x 2, x 4 - x 6⟫) :=
    Or.inl (by rw [inner_sub_left]; linarith)
  have det1 := hdetT (x 2 - x 5) 1 (by rw [nE1]; linarith)
  have det2 := hdetT (x 6 - x 2) (-1) (by rw [nE2]; linarith)
  have det3' := hdetT (x 4 - x 6) (-1) (by rw [nE3]; linarith)
  obtain ⟨eR, eM⟩ := det3_E4 (x := x) R
  have det4a : LexPos3 (σ * -1 * det3 (x 0 - x 4) (x 5 - x 0) (Tv x))
      (σ * -1 * det3 (x 0 - x 4) (x 5 - x 0) R) (σ * -1 * det3 (x 0 - x 4) (x 5 - x 0) (x 4 - x 6)) :=
    Or.inr ⟨by rw [det3_T_N, eM]; ring, Or.inl (by rw [eR]; exact rowdet R (-1) (by linarith))⟩
  refine Gen.splitAny_of_lex3 F (by norm_num) rimP rimP_inj patP patP_cyc (Tv x) R (x 4 - x 6) hfac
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

private theorem simTie_lt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (hτ : 0 < tau x) (h4 : ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫) (h5 : ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫)
    (hUV : ⟪F.N 3, x 2 - x 1⟫ < ⟪F.N 3, x 6 - x 1⟫) : Gen.SplitAny F ∨ Gen.LexAny F := by
  have hH := simTie_hH F hCR hq hr hR hs1 ht1 h4
  have hh := simTie_hh F hCR hq hr hR hs1 ht1 h4
  have Tt := M4.type24OfFac F
  have hd : 0 < oblX0 x 5 := Tt.X0_pos (v := 5) (by decide)
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have z26 := T_z26 (x := x)
  have z6H : ⟪x 6 - x 1, Tv x⟫ = ⟪x 2 - x 1, Tv x⟫ := by rw [inner_sub_left, inner_sub_left, z26]
  obtain ⟨e4h, e5h⟩ := simTie_e45 F h4 h5
  have hn5 : ⟪F.N 5, Tv x⟫ < 0 := by
    rw [n5_T F]; exact mul_neg_of_pos_of_neg hτ (F.neg 5 0 (by decide))
  have hnT : ⟪F.N 3, Tv x⟫ = 0 := by
    obtain ⟨-, -, -, s3, -, -, -, -⟩ := T_signs F hCR hq hr hR hs1 ht1
    exact s3
  have hn : F.N 3 ≠ 0 := fun h0 => by
    have := n3A_pos F; rw [h0, inner_zero_left] at this; exact lt_irrefl _ this
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = ⟪x 0 - x 1, Tv x⟫ / ⟪x 2 - x 1, Tv x⟫ := ⟨_, rfl⟩
  have hA : ⟪x 0 - x 1, Tv x⟫ = h * ⟪x 2 - x 1, Tv x⟫ := by rw [hhdef]; field_simp
  have h1 : h < 1 := by rw [hhdef]; exact (div_lt_one hH).2 hh
  have e4 : oblX0 x 4 * h + oblX2 x 4 + oblX6 x 4 = 1 := by
    rw [hA] at e4h
    have : (oblX0 x 4 * h + oblX2 x 4 + oblX6 x 4 - 1) * ⟪x 2 - x 1, Tv x⟫ = 0 := by linarith only [e4h]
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
  have hli := li_of_det3 _ _ _ (det3_e026_ne F)
  obtain ⟨R, hR3, hcase⟩ := core_R (A := x 0 - x 1) (B := x 2 - x 1) (C := x 6 - x 1) (n := F.N 3)
    (T := Tv x) (P4 := x 4 - x 1) (P5 := x 5 - x 1) hli hd hH hnT hA rfl z6H hn
    (by rw [hrep' F 4]; rfl) (by rw [hrep' F 5]; rfl) e4 e5 hcd
  have q5 : x 5 - x 1 - (x 2 - x 1) = x 5 - x 2 := by abel
  have q2 : x 2 - x 1 - (x 6 - x 1) = x 2 - x 6 := by abel
  have q4 : x 4 - x 1 - (x 6 - x 1) = x 4 - x 6 := by abel
  rw [q5, q2, q4] at hcase
  rcases hcase with ⟨c1, c2⟩ | ⟨c1, c2, c3⟩
  · right
    refine close_low5 F hCR hq hr hR hs1 ht1 R hR3 c2 (Or.inl hn5) (ll_of_eq_lt h5 ?_)
    rw [inner_sub_left] at c1; linarith
  · left
    exact simTie_split F hCR hq hr hR hs1 ht1 hτ h4 h5 hUV R hR3 c1 c2 c3

/-! ## 2c, case `U > V`: the mirror image (base `04`, corner `6`) -/

/-- `046` support at `x5`: `e (a + c - 1) + b (1 - d - f) > 0`. -/
private theorem P3_046 (F : S0xFac 9 s0x_S24 x) (hb : 0 < oblX2 x 4) :
    0 < oblX2 x 5 * (oblX0 x 4 + oblX6 x 4 - 1) + oblX2 x 4 * (1 - oblX0 x 5 - oblX6 x 5) := by
  have e4 := T24.M4.fac_eval F 4 4
  have e5 := T24.M4.fac_eval F 4 5
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4 e5
  rw [F.zero 4 4 (by decide)] at e4
  have n5 := F.neg 4 5 (by decide)
  have n1 := F.neg 4 1 (by decide)
  have key : (-F.f 4 (x 1)) * (oblX2 x 5 * (oblX0 x 4 + oblX6 x 4 - 1) +
      oblX2 x 4 * (1 - oblX0 x 5 - oblX6 x 5)) = -oblX2 x 4 * F.f 4 (x 5) := by
    linear_combination oblX2 x 4 * e5 - oblX2 x 5 * e4
  by_contra hn; push Not at hn
  linarith only [mul_nonpos_of_nonneg_of_nonpos (neg_pos.2 n1).le hn, mul_pos hb (neg_pos.2 n5),
    key, n1, hn, hb, n5]

theorem rowsQ : ∀ i j : ZMod 5, i ≠ 4 → (j = i ∨ j = i + 1) → j ≠ 3 →
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨
      (i = 3 ∧ j = 4) := by
  have h : ∀ i j : Fin 5, i ≠ 4 → (j = i ∨ j = i + 1) → j ≠ 3 →
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨
      (i = 3 ∧ j = 4) := by decide
  exact h

private theorem det3_T_M (E : ℝ³) :
    det3 E (x 0 - x 4) (Tv x) = -(rho x) * det3 E (x 4 - x 0) (x 5 - x 0) := by
  unfold Tv
  simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

private theorem det3_E0 (R : ℝ³) :
    det3 (x 5 - x 0) (x 0 - x 4) R = det3 R (x 4 - x 0) (x 5 - x 0) ∧
      det3 (x 5 - x 0) (x 4 - x 0) (x 5 - x 0) = 0 := by
  constructor <;>
  · simp only [det3_expand, PiLp.sub_apply]
    ring

theorem simTie_split' (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (hτ : 0 < tau x) (h4 : ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫) (h5 : ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫)
    (hUV : ⟪F.N 3, x 6 - x 1⟫ < ⟪F.N 3, x 2 - x 1⟫) (R : ℝ³) (h3 : 0 < ⟪F.N 3, R⟫)
    (d1 : 0 < ⟪x 4 - x 6, R⟫) (d2 : 0 < ⟪x 6 - x 2, R⟫)
    (d3 : ⟪x 5 - x 2, R⟫ < ⟪x 6 - x 2, R⟫) : Gen.SplitAny F := by
  have hρ : 0 < rho x := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1
  have hn5 : ⟪F.N 5, Tv x⟫ < 0 := by
    rw [n5_T F]; exact mul_neg_of_pos_of_neg hτ (F.neg 5 0 (by decide))
  have hhh := simTie_hh F hCR hq hr hR hs1 ht1 h4
  rw [inner_sub_left, inner_sub_left] at hhh
  have z26 := T_z26 (x := x)
  have nf2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have nf6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have hUV' : F.f 3 (x 6) < F.f 3 (x 2) := by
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
  have hGp := Minimality.A50.gamma_pos (x 4 - x 0) (x 5 - x 0) (F.N 2) hN2N hN2M hb0
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = -det3 (F.N 3) (x 4 - x 0) (x 5 - x 0) := ⟨_, rfl⟩
  have rowdet : ∀ (E : ℝ³) (s0 : ℝ), 0 < s0 * (-⟪F.N 3, E⟫) →
      0 < σ * s0 * det3 E (x 4 - x 0) (x 5 - x 0) := by
    intro E s0 hs
    rw [hσ]
    exact Minimality.A50.det_pos _ _ _ _ s0 hGp
      (Minimality.A50.det_row E (x 4 - x 0) (x 5 - x 0) (F.N 3) hN3M hN3N) hs
  have hdetT : ∀ (E : ℝ³) (s0 : ℝ), 0 < s0 * ⟪F.N 3, E⟫ →
      0 < σ * s0 * det3 E (x 0 - x 4) (Tv x) := by
    intro E s0 hs
    rw [det3_T_M]
    have h1 := rowdet E (-s0) (by linarith)
    have : σ * s0 * (-(rho x) * det3 E (x 4 - x 0) (x 5 - x 0)) =
        rho x * (σ * -s0 * det3 E (x 4 - x 0) (x 5 - x 0)) := by ring
    rw [this]; exact mul_pos hρ h1
  have hU := upP F hCR hq hr hR hs1 ht1 R (x 4 - x 6) h3
  have hD := dnP F hCR hq hr hR hs1 ht1 R (x 4 - x 6) (Or.inl hn5)
  have hfac : ∀ t : Fin 9, LexPos3 (if patP t then ⟪F.N t, Tv x⟫ else -⟪F.N t, Tv x⟫)
      (if patP t then ⟪F.N t, R⟫ else -⟪F.N t, R⟫)
      (if patP t then ⟪F.N t, x 4 - x 6⟫ else -⟪F.N t, x 4 - x 6⟫) := by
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
  have e26 : ⟪x 2 - x 6, R⟫ = -⟪x 6 - x 2, R⟫ := by rw [← inner_neg_left, neg_sub]
  have e56 : ⟪x 5 - x 6, R⟫ = ⟪x 5 - x 2, R⟫ - ⟪x 6 - x 2, R⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have dep0 : LexPos3 (-1 * ⟪x 0 - x 6, Tv x⟫) (-1 * ⟪x 0 - x 6, R⟫) (-1 * ⟪x 0 - x 6, x 4 - x 6⟫) :=
    Or.inl (by rw [inner_sub_left]; linarith)
  have dep5 : LexPos3 (-1 * ⟪x 5 - x 6, Tv x⟫) (-1 * ⟪x 5 - x 6, R⟫) (-1 * ⟪x 5 - x 6, x 4 - x 6⟫) :=
    Or.inr ⟨by rw [inner_sub_left]; linarith only [h5, z26, d3, e56], Or.inl (by linarith only [h5, z26, d3, e56])⟩
  have dep2 : LexPos3 (-1 * ⟪x 2 - x 6, Tv x⟫) (-1 * ⟪x 2 - x 6, R⟫) (-1 * ⟪x 2 - x 6, x 4 - x 6⟫) :=
    Or.inr ⟨by rw [inner_sub_left]; linarith only [z26, d2, e26], Or.inl (by linarith only [z26, d2, e26])⟩
  have dep4 : LexPos3 (1 * ⟪x 4 - x 6, Tv x⟫) (1 * ⟪x 4 - x 6, R⟫) (1 * ⟪x 4 - x 6, x 4 - x 6⟫) :=
    Or.inr ⟨by rw [inner_sub_left]; linarith only [h4, z26, d1], Or.inl (by linarith only [h4, z26, d1])⟩
  have det1 := hdetT (x 2 - x 5) (-1) (by rw [nE1]; linarith)
  have det2 := hdetT (x 6 - x 2) (-1) (by rw [nE2]; linarith)
  have det3' := hdetT (x 4 - x 6) 1 (by rw [nE3]; linarith)
  obtain ⟨eR, eM⟩ := det3_E0 (x := x) R
  have det0a : LexPos3 (σ * -1 * det3 (x 5 - x 0) (x 0 - x 4) (Tv x))
      (σ * -1 * det3 (x 5 - x 0) (x 0 - x 4) R) (σ * -1 * det3 (x 5 - x 0) (x 0 - x 4) (x 4 - x 6)) :=
    Or.inr ⟨by rw [det3_T_M, eM]; ring, Or.inl (by rw [eR]; exact rowdet R (-1) (by linarith))⟩
  refine Gen.splitAny_of_lex3 F (by norm_num) rimP rimP_inj patP patP_cyc (Tv x) R (x 4 - x 6) hfac
    4 3 (by decide) (by decide) σ ?_
  intro i hi j hj hjc
  rcases rowsQ i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact Minimality.A50.row_mk3 _ _ _ _ σ (-1) dep0 det0a
  · exact Minimality.A50.row_mk3 _ _ _ _ σ (-1) dep5 det0a
  · exact Minimality.A50.row_mk3 _ _ _ _ σ (-1) dep5 (Or.inl det1)
  · exact Minimality.A50.row_mk3 _ _ _ _ σ (-1) dep2 (Or.inl det1)
  · exact Minimality.A50.row_mk3 _ _ _ _ σ (-1) dep2 (Or.inl det2)
  · exact Minimality.A50.row_mk3 _ _ _ _ σ 1 dep4 (Or.inl det3')

private theorem simTie_gt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (hτ : 0 < tau x) (h4 : ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫) (h5 : ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫)
    (hUV : ⟪F.N 3, x 6 - x 1⟫ < ⟪F.N 3, x 2 - x 1⟫) : Gen.SplitAny F ∨ Gen.LexAny F := by
  have hH := simTie_hH F hCR hq hr hR hs1 ht1 h4
  have hh := simTie_hh F hCR hq hr hR hs1 ht1 h4
  have Tt := M4.type24OfFac F
  have hd : 0 < oblX0 x 4 := Tt.X0_pos (v := 4) (by decide)
  have hb : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
  have z26 := T_z26 (x := x)
  have z6H : ⟪x 6 - x 1, Tv x⟫ = ⟪x 2 - x 1, Tv x⟫ := by rw [inner_sub_left, inner_sub_left, z26]
  obtain ⟨e4h, e5h⟩ := simTie_e45 F h4 h5
  have hn5 : ⟪F.N 5, Tv x⟫ < 0 := by
    rw [n5_T F]; exact mul_neg_of_pos_of_neg hτ (F.neg 5 0 (by decide))
  have hnT : ⟪F.N 3, Tv x⟫ = 0 := by
    obtain ⟨-, -, -, s3, -, -, -, -⟩ := T_signs F hCR hq hr hR hs1 ht1
    exact s3
  have hn : F.N 3 ≠ 0 := fun h0 => by
    have := n3A_pos F; rw [h0, inner_zero_left] at this; exact lt_irrefl _ this
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = ⟪x 0 - x 1, Tv x⟫ / ⟪x 2 - x 1, Tv x⟫ := ⟨_, rfl⟩
  have hA : ⟪x 0 - x 1, Tv x⟫ = h * ⟪x 2 - x 1, Tv x⟫ := by rw [hhdef]; field_simp
  have h1 : h < 1 := by rw [hhdef]; exact (div_lt_one hH).2 hh
  have e4 : oblX0 x 4 * h + oblX2 x 4 + oblX6 x 4 = 1 := by
    rw [hA] at e4h
    have : (oblX0 x 4 * h + oblX2 x 4 + oblX6 x 4 - 1) * ⟪x 2 - x 1, Tv x⟫ = 0 := by linarith only [e4h]
    have := (mul_eq_zero.1 this).resolve_right hH.ne'
    linarith only [this]
  have e5 : oblX0 x 5 * h + oblX2 x 5 + oblX6 x 5 = 1 := by
    rw [hA] at e5h
    have : (oblX0 x 5 * h + oblX2 x 5 + oblX6 x 5 - 1) * ⟪x 2 - x 1, Tv x⟫ = 0 := by linarith only [e5h]
    have := (mul_eq_zero.1 this).resolve_right hH.ne'
    linarith only [this]
  have hP3 := P3_046 F hb
  have hcd : oblX2 x 4 * oblX0 x 5 < oblX2 x 5 * oblX0 x 4 := by
    have key : (1 - h) * (oblX2 x 5 * oblX0 x 4 - oblX2 x 4 * oblX0 x 5) =
        oblX2 x 5 * (oblX0 x 4 + oblX6 x 4 - 1) + oblX2 x 4 * (1 - oblX0 x 5 - oblX6 x 5) := by
      linear_combination (-oblX2 x 5) * e4 + (oblX2 x 4) * e5
    rw [← key] at hP3
    have := (mul_pos_iff_of_pos_left (sub_pos.2 h1)).1 hP3
    linarith
  have hli := li_of_det3 _ _ _ (det3_e026_ne F)
  have hli' : LinearIndependent ℝ ![x 0 - x 1, x 6 - x 1, x 2 - x 1] := by
    have h' := li_of_det3 (x 0 - x 1) (x 6 - x 1) (x 2 - x 1) (by
      intro h0; apply det3_e026_ne F
      rw [← neg_eq_zero, ← h0]; simp only [det3_expand, PiLp.sub_apply]; ring)
    exact h'
  obtain ⟨R, hR3, hcase⟩ := core_R (A := x 0 - x 1) (B := x 6 - x 1) (C := x 2 - x 1) (n := F.N 3)
    (T := Tv x) (P4 := x 5 - x 1) (P5 := x 4 - x 1) (a := oblX0 x 5) (b := oblX6 x 5)
    (c := oblX2 x 5) (d := oblX0 x 4) (e := oblX6 x 4) (f := oblX2 x 4) (h := h) hli' hd hH hnT hA z6H rfl hn
    (by rw [hrep' F 5]; unfold capView; module) (by rw [hrep' F 4]; unfold capView; module)
    (by linarith only [e5, e4]) (by linarith only [e5, e4]) hcd
  have q5 : x 5 - x 1 - (x 2 - x 1) = x 5 - x 2 := by abel
  have q2 : x 6 - x 1 - (x 2 - x 1) = x 6 - x 2 := by abel
  have q4 : x 4 - x 1 - (x 6 - x 1) = x 4 - x 6 := by abel
  rw [q5, q2, q4] at hcase
  rcases hcase with ⟨c1, c2⟩ | ⟨c1, c2, c3⟩
  · right
    have hDR : 0 < ⟪x 2 - x 6, R⟫ := by
      have : ⟪x 2 - x 6, R⟫ = -⟪x 6 - x 2, R⟫ := by rw [← inner_neg_left, neg_sub]
      linarith
    refine close_low4 F hCR hq hr hR hs1 ht1 R hR3 hDR (Or.inl hn5) (ll_of_eq_lt (h4.trans z26) ?_)
    rw [inner_sub_left] at c1; linarith
  · left
    exact simTie_split' F hCR hq hr hR hs1 ht1 hτ h4 h5 hUV R hR3 c1 c2 c3

/-- **A65 2c.**  `tau > 0`, `z4 = z5 = z2 = z6 = H`: `SplitAny` or `LexAny`, unless `a = d > 1` (case `U = V`).
`U`, `V` are `⟪F.N 3, B⟫`, `⟪F.N 3, C⟫` (positive multiples of Astra's `U`, `V`; `n3(A) > 0` scale). -/
theorem simTie (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (hτ : 0 < tau x) (h4 : ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫) (h5 : ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫) :
    Gen.SplitAny F ∨ Gen.LexAny F ∨ (oblX0 x 4 = oblX0 x 5 ∧ 1 < oblX0 x 4) := by
  -- (i) `H > z0` (`depth_45`) and `H > 0`: `z4 - H = a (z0 + w H) - (1 - b - c + w a) H` with
  --     `z0 + w H = T.W / p > 0` (`MW_pos`, `W = A61` foot frame) and `G8 = 1 - b - c + w a > 0` (`A61.g8_pos`).
  have hH : 0 < ⟪x 2 - x 1, Tv x⟫ := simTie_hH F hCR hq hr hR hs1 ht1 h4
  -- (ii) normalised: `a h + b + c = d h + e + f = 1`, `h = z0/H < 1` (A-depth of `T/H`).
  have hh : ⟪x 0 - x 1, Tv x⟫ < ⟪x 2 - x 1, Tv x⟫ := simTie_hh F hCR hq hr hR hs1 ht1 h4
  rcases lt_trichotomy ⟪F.N 3, x 2 - x 1⟫ ⟪F.N 3, x 6 - x 1⟫ with hUV | hUV | hUV
  · -- U < V.  Rim `rimP`, base `05` (edge index 0), corner `2` (index 2); `k_j(R) = det3 (xj - x0) N R`.
    -- At `T`: `k0 = k5 = k4 = 0`, `k2 = f n2(T) < 0`, `k6/k2 = (1 - V)/(1 - U)` ([., N, T] ∝ n3), so `k2 < k6 < 0`;
    -- `k4(R) = (b f - c e) n3(R)` with `c e - b f > 0` (`f [m c - (a + b - 1)] = (1 - U)(c e - b f)`, 025 at 4).
    -- Functionals `D1 = (x5 - x2).R`, `D2 = D.R`, `D3 = (x4 - x6).R`: `D3/a = D1/d + (h + f/d + b/a) D2`,
    -- `h + f/d + b/a < 1/a` (`a f < c d`: from `c (d + e - 1) > f (a + b - 1)`, heights, `h < 1`).
    -- `n3 = α D1 + β D2` on views (all vanish at `T`).
    -- (α < 0 or β < 0): `D1, D2 < 0` gives `n3(R) > 0`: LexAny on `rimP`, `0<5<2<6`, `0<4` (`close_low5`-type rows).
    -- (α, β >= 0): `D2 = 1`, small `D1 > 0`, `D3 < 1`; at `T + ε R`: `5 > 2 > 6, 4, 0` and (7)
    --   `k5 > k2 < k6 < k4 < k0`: SplitAny (`Gen.splitAny_of_lex3` with `pat` = `rimP_cyc` up/down,
    --   rows `s * (z_j - z_2)` vs `det3 (edge) (x5 - x0) view`, `σ` = minus the frame orientation `det3 A B C`).
    rcases simTie_lt F hCR hq hr hR hs1 ht1 hτ h4 h5 hUV with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · -- U = V: then `U = V < 0` (n3(T) = 0, T has three positive coords), and `a + U(1 - a h) = d + U(1 - d h) = 1`,
    -- `1 - U h ≠ 0`, so `a = d` and `a = 1 - U (b + c) > 1`.
    right; right
    exact simTie_UV F hCR hq hr hR hs1 ht1 hτ h4 h5 hUV
  · -- U > V: reflection of the first case (rim `rimP` read backwards: base `04`, corner `6`, `2 <-> 6`, `4 <-> 5`).
    rcases simTie_gt F hCR hq hr hR hs1 ht1 hτ h4 h5 hUV with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- **A65 (5).**  `tau > 0` and `p <= max(a, d)` close: `SplitAny ∨ LexAny`. -/
theorem tau_pos_closed (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (hτ : 0 < tau x) (hm : oblX0 x 3 ≤ max (oblX0 x 4) (oblX0 x 5)) : Gen.SplitAny F ∨ Gen.LexAny F := by
  by_cases hne : ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫ ∧ ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫
  · rcases simTie F hCR hq hr hR hs1 ht1 hτ hne.1 hne.2 with h | h | ⟨had, ha⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hm (not_le.2 (p_gt_of_ad F hCR had ha))
  · exact Or.inr (tau_pos_generic F hCR hq hr hR hs1 ht1 hτ hne)

/-! ## 2d: the mixed-coordinate case `tau <= 0`, `p >= 1`, `a < 1 < d` -/

/-- `Q* < c e - b f` always (strict `046` support at `x5`; body of `AxM.n3_x61`). -/
theorem ceBf_gt_Qs (F : S0xFac 9 s0x_S24 x) :
    AxM.Qs x < oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5 := by
  have T := T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have q4 := T24.M4.eq4 F
  have g4 := T24.M4.fac_eval F 4 4
  have g5 := T24.M4.fac_eval F 4 5
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at g4
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at g5
  have n45 := F.neg 4 5 (by decide)
  have n41 := F.neg 4 1 (by decide)
  have kk : F.f 4 (x 2) - F.f 4 (x 1) = F.f 4 (x 1) * omega4 x := by
    have : oblX2 x 4 * ((F.f 4 (x 2) - F.f 4 (x 1)) - F.f 4 (x 1) * omega4 x) = 0 := by
      linear_combination (-1) * g4 + F.f 4 (x 1) * q4
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hb.ne'
    · linarith
  have w5 : 0 < 1 - oblX0 x 5 - oblX6 x 5 + omega4 x * oblX2 x 5 := by
    have : F.f 4 (x 5) = F.f 4 (x 1) * (1 - oblX0 x 5 - oblX6 x 5 + omega4 x * oblX2 x 5) := by
      rw [g5]; linear_combination oblX2 x 5 * kk
    rw [this] at n45
    by_contra hn; push Not at hn
    linarith only [mul_nonneg (neg_pos.2 n41).le (by linarith : (0:ℝ) ≤ -(1 - oblX0 x 5 - oblX6 x 5 + omega4 x * oblX2 x 5)),
      hn, n45, n41]
  unfold AxM.Qs
  have : oblX6 x 4 = 1 - oblX0 x 4 + omega4 x * oblX2 x 4 := by linarith
  rw [this]; linarith only [mul_pos hb w5, hb, w5]

/-- `c e - b f > 0` from `Q* > 0`. -/
private theorem ceBf_pos (F : S0xFac 9 s0x_S24 x) (hQ : 0 < AxM.Qs x) :
    0 < oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5 := lt_trans hQ (ceBf_gt_Qs F)

private theorem U_neg_of (F : S0xFac 9 s0x_S24 x) (hΔ : 0 < oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5)
    (hWB : 0 < (oblX0 x 5 - 1) * oblX6 x 4 - (oblX0 x 4 - 1) * oblX6 x 5) : ⟪F.N 3, x 2 - x 1⟫ < 0 := by
  have hκ := n3A_pos F
  obtain ⟨E4, E5⟩ := n3_E45 F
  have key : ⟪F.N 3, x 2 - x 1⟫ * (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) =
      -(⟪F.N 3, x 0 - x 1⟫ * ((oblX0 x 5 - 1) * oblX6 x 4 - (oblX0 x 4 - 1) * oblX6 x 5)) := by
    linear_combination oblX6 x 4 * E5 - oblX6 x 5 * E4
  by_contra h; push Not at h
  linarith [mul_nonneg h hΔ.le, mul_pos hκ hWB]

private theorem V_neg_of (F : S0xFac 9 s0x_S24 x) (hΔ : 0 < oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5)
    (hWC : 0 < oblX2 x 5 * (oblX0 x 4 - 1) - oblX2 x 4 * (oblX0 x 5 - 1)) : ⟪F.N 3, x 6 - x 1⟫ < 0 := by
  have hκ := n3A_pos F
  obtain ⟨E4, E5⟩ := n3_E45 F
  have key : ⟪F.N 3, x 6 - x 1⟫ * (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) =
      ⟪F.N 3, x 0 - x 1⟫ * (oblX2 x 4 * (oblX0 x 5 - 1) - oblX2 x 5 * (oblX0 x 4 - 1)) := by
    linear_combination oblX2 x 5 * E4 - oblX2 x 4 * E5
  by_contra h; push Not at h
  linarith [mul_nonneg h hΔ.le, mul_pos hκ hWC]

private theorem h40c_of_WB (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hpa : oblX0 x 4 < oblX0 x 3)
    (hWB : 0 < (oblX0 x 5 - 1) * oblX6 x 4 - (oblX0 x 4 - 1) * oblX6 x 5) :
    0 < oblX6 x 4 - (1 - oblX0 x 4) * A61.zstar x := by
  have ht : 0 < t := hCR.2.2.2.2.2.1
  obtain ⟨Q0, -, Q6⟩ := A61.quad_obl F hCR.2.2.2.2.1 ht hCR.2.2.2.2.2.2.1
  have hpa' : 0 < oblX0 x 3 - oblX0 x 4 := sub_pos.2 hpa
  have hz : A61.zstar x * (oblX0 x 3 - oblX0 x 4) = oblX6 x 4 - oblX6 x 3 := by
    unfold A61.zstar; field_simp
  have key : (oblX0 x 3 - oblX0 x 4) * (oblX6 x 4 - (1 - oblX0 x 4) * A61.zstar x) =
      t * ((oblX0 x 5 - 1) * oblX6 x 4 - (oblX0 x 4 - 1) * oblX6 x 5) := by
    linear_combination (-(1 - oblX0 x 4)) * hz + oblX6 x 4 * Q0 + (1 - oblX0 x 4) * Q6
  by_contra h; push Not at h
  linarith only [mul_nonneg hpa'.le (neg_nonneg.2 h), mul_pos ht hWB, key, hpa', h, ht, hWB]

private theorem K_nonneg_mixed (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F)
    (hτ : tau x ≤ 0) (hp1 : 1 ≤ oblX0 x 3) (ha : oblX0 x 4 < 1) :
    0 ≤ ⟪x 3 - x 0, x 2 - x 6⟫ := by
  have hx3 := hCR.2.2.2.2.2.2.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  obtain ⟨Q0, -, -⟩ := A61.quad_obl F hs ht hx3
  have hρ : 0 < rho x := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1
  have hν : 0 < nu x := A46b.nu_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).2
  have e : ⟪x 3 - x 0, x 2 - x 6⟫ = -s * rho x + t * nu x := by
    rw [depth3 hx3]; unfold rho nu; ring
  rw [e]
  unfold tau at hτ
  have h1 : s * (1 - oblX0 x 4) ≤ t * (oblX0 x 5 - 1) := by linarith only [hp1, Q0]
  have h2 : rho x * (oblX0 x 5 - 1) ≤ nu x * (1 - oblX0 x 4) := by linarith only [hτ]
  have h3 : 0 ≤ (1 - oblX0 x 4) * (t * nu x - s * rho x) := by
    linarith only [mul_nonneg hρ.le (sub_nonneg.2 h1), mul_nonneg ht.le (sub_nonneg.2 h2), hρ, h1,
      ht, h2]
  have := (mul_nonneg_iff_of_pos_left (sub_pos.2 ha)).1 h3
  linarith

private theorem K_nonpos_mixed (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F)
    (hτ : tau x ≤ 0) (hp1 : 1 ≤ oblX0 x 3) (ha : 1 < oblX0 x 4) :
    ⟪x 3 - x 0, x 2 - x 6⟫ ≤ 0 := by
  have hx3 := hCR.2.2.2.2.2.2.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  obtain ⟨Q0, -, -⟩ := A61.quad_obl F hs ht hx3
  have hρ : 0 < rho x := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1
  have hν : 0 < nu x := A46b.nu_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).2
  have e : ⟪x 3 - x 0, x 2 - x 6⟫ = -s * rho x + t * nu x := by
    rw [depth3 hx3]; unfold rho nu; ring
  rw [e]
  unfold tau at hτ
  have h1 : t * (1 - oblX0 x 5) ≤ s * (oblX0 x 4 - 1) := by linarith only [hp1, Q0]
  have h2 : nu x * (oblX0 x 4 - 1) ≤ rho x * (1 - oblX0 x 5) := by linarith only [hτ]
  have h3 : 0 ≤ (oblX0 x 4 - 1) * (s * rho x - t * nu x) := by
    linarith only [mul_nonneg hρ.le (sub_nonneg.2 h1), mul_nonneg ht.le (sub_nonneg.2 h2), hρ, h1,
      ht, h2]
  have := (mul_nonneg_iff_of_pos_left (sub_pos.2 ha)).1 h3
  linarith

theorem mixed_closed (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hP4 : P4 x ≤ 0)
    (hJ : 0 ≤ A59.J8 F)
    (hτ : tau x ≤ 0) (hp1 : 1 ≤ oblX0 x 3) (ha : oblX0 x 4 < 1) (hd : 1 < oblX0 x 5) :
    Gen.SplitAny F ∨ Gen.LexAny F := by
  have hO : OB1 x := hCR.1
  have hHR := Wire60.holeRows_of_qr hCR hq hr
  have hLx : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have ho : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have e3 : ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫ :=
    fun e => hLx (A20.a20_lexAny F hO hHR hr' ho hR.1 hR.2.1 e)
  have hMD : ⟪x 4 - x 0, x 2 - x 6⟫ < 0 := by
    have := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1; linarith
  have hpa : oblX0 x 4 < oblX0 x 3 := by linarith
  have Tt := M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
  have he : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
  have hc : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hWB : 0 < (oblX0 x 5 - 1) * oblX6 x 4 - (oblX0 x 4 - 1) * oblX6 x 5 := by
    linarith only [mul_pos (sub_pos.2 hd) hc, mul_pos (sub_pos.2 ha) hf, hd, hc, ha, hf]
  have hQ : 0 < AxM.Qs x := by
    unfold AxM.Qs
    linarith only [mul_pos (sub_pos.2 ha) he, mul_pos hb (sub_pos.2 hd), ha, he, hb, hd]
  have hU := U_neg_of F (ceBf_pos F hQ) hWB
  have hK := K_nonneg_mixed F hCR hq hr hR hτ hp1 ha
  have hD13 := A61.depth13_of_start F hJ hpa hK (A61.Lu_pos F hCR hq hr hR hK)
  exact A61.closeA F hCR hq hr e3 hMD hP4 hJ hpa hU (h40c_of_WB F hCR hpa hWB) hD13

private theorem mixed_closed_mirror (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hP5 : P5 x ≤ 0)
    (hJ' : 0 ≤ A59.J8 (Sym.sym24 F))
    (hτ : tau x ≤ 0) (hp1 : 1 ≤ oblX0 x 3) (hd : oblX0 x 5 < 1) (ha : 1 < oblX0 x 4) : False := by
  have hO : OB1 x := hCR.1
  have hHR := Wire60.holeRows_of_qr hCR hq hr
  have hLx : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have ho : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
  have hq' : oblX2 x 3 ≤ 1 := by rw [← Wire60.yq F]; exact hq
  have e4 : ¬ ⟪x 6, A20Mirror.a20ViewMirror F⟫ < ⟪x 0, A20Mirror.a20ViewMirror F⟫ :=
    fun e => hLx (A20Mirror.a20_lexAny_mirror' F hO hHR hq' ho hR.1 hR.2.1 e)
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  have hLx' : ¬ Gen.LexAny (Sym.sym24 F) := hCR'.2.1.1.2.2.2.1
  obtain ⟨-, y31, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  have Tt := M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
  have he : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
  have hc : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have o45 := A61.obl_m F 4 5 rfl
  have o54 := A61.obl_m F 5 4 rfl
  have o33 := A61.obl_m F 3 3 rfl
  have hpd' : oblX0 (x ∘ Sym.pi24) 4 < oblX0 (x ∘ Sym.pi24) 3 := by
    rw [o45.1, o33.1]; linarith
  have hQ' : 0 < AxM.Qs (x ∘ Sym.pi24) := by
    unfold AxM.Qs
    rw [o45.1, o54.1, o54.2.1, o45.2.1]
    linarith only [mul_pos (sub_pos.2 hd) hc, mul_pos (sub_pos.2 ha) hf, hd, hc, ha, hf]
  have hΔ' := ceBf_pos (Sym.sym24 F) hQ'
  rw [o45.2.2, o54.2.1, o45.2.1, o54.2.2] at hΔ'
  have hΔ : 0 < oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5 := by linarith
  have hWC : 0 < oblX2 x 5 * (oblX0 x 4 - 1) - oblX2 x 4 * (oblX0 x 5 - 1) := by
    linarith only [mul_pos he (sub_pos.2 ha), mul_pos hb (sub_pos.2 hd), he, ha, hb, hd]
  have hV := V_neg_of F hΔ hWC
  have hWB' : 0 < (oblX0 (x ∘ Sym.pi24) 5 - 1) * oblX6 (x ∘ Sym.pi24) 4 -
      (oblX0 (x ∘ Sym.pi24) 4 - 1) * oblX6 (x ∘ Sym.pi24) 5 := by
    rw [o54.1, o45.2.2, o45.1, o54.2.2]; linarith
  have hMD' : ⟪(x ∘ Sym.pi24) 4 - (x ∘ Sym.pi24) 0, (x ∘ Sym.pi24) 2 - (x ∘ Sym.pi24) 6⟫ < 0 := by
    show ⟪x 5 - x 0, x 6 - x 2⟫ < 0
    have := A46b.nu_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).2
    rw [← neg_sub (x 2) (x 6), inner_neg_right]; linarith
  have hU' : ⟪(Sym.sym24 F).N 3, (x ∘ Sym.pi24) 2 - (x ∘ Sym.pi24) 1⟫ < 0 := by
    have : Sym.sig24 3 = 3 := by decide
    show ⟪(Sym.sym24 F).N 3, x 6 - x 1⟫ < 0
    rw [Sym.sym24_N, this]; exact hV
  have hK := K_nonpos_mixed F hCR hq hr hR hτ hp1 ha
  have hD : A61.Depth13 (x ∘ Sym.pi24) := by
    refine A61.depth13_of_start (Sym.sym24 F) hJ' hpd' ?_ ?_
    · show 0 ≤ ⟪x 3 - x 0, x 6 - x 2⟫
      rw [← neg_sub (x 2) (x 6), inner_neg_right]; linarith
    · show 0 < ⟪x 3 - x 0, x 3 - x 2⟫
      exact A61.Lv_pos F hCR hq hr hR hK
  rcases A61.closeA (Sym.sym24 F) hCR' (by rw [y31]; exact hr) (by rw [y32]; exact hq) e4 hMD' hP5 hJ'
      hpd' hU' (h40c_of_WB (Sym.sym24 F) hCR' hpd' hWB') hD with h | h
  · exact A48b.noSplit_of_dom (Sym.sym24 F) hCR' h
  · exact hLx' h

private theorem mixed_trichotomy (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hτ : tau x ≤ 0) (hp1 : 1 ≤ oblX0 x 3) :
    (oblX0 x 4 < 1 ∧ 1 < oblX0 x 5) ∨ (oblX0 x 5 < 1 ∧ 1 < oblX0 x 4) ∨
      (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1) := by
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  obtain ⟨Q0, -, -⟩ := A61.quad_obl F hs ht hCR.2.2.2.2.2.2.1
  have hρ : 0 < rho x := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1
  have hν : 0 < nu x := A46b.nu_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).2
  unfold tau at hτ
  rcases lt_trichotomy (oblX0 x 4) 1 with h | h | h
  · left
    refine ⟨h, ?_⟩
    by_contra h'; push Not at h'
    linarith only [mul_pos hs (sub_pos.2 h), mul_nonneg ht.le (sub_nonneg.2 h'), hp1, Q0, hs, h,
      ht, h']
  · right; right
    refine ⟨h, ?_⟩
    rw [h] at hτ Q0
    have h1 : 1 ≤ oblX0 x 5 := by nlinarith only [hp1, Q0, ht]
    have h2 : oblX0 x 5 ≤ 1 := by nlinarith only [hτ, hρ]
    linarith
  · right; left
    refine ⟨?_, h⟩
    by_contra h'; push Not at h'
    linarith only [mul_pos hν (sub_pos.2 h), mul_nonneg hρ.le (sub_nonneg.2 h'), hτ, hν, h, hρ, h']

/-! ## 2e: `a = d = 1` -/

theorem ad1_UV (F : S0xFac 9 s0x_S24 x)
    (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1) :
    ⟪F.N 3, x 2 - x 1⟫ = 0 ∧ ⟪F.N 3, x 6 - x 1⟫ = 0 := by
  obtain ⟨E4, E5⟩ := n3_E45 F
  have hQ : AxM.Qs x = 0 := by unfold AxM.Qs; rw [ha, hd]; ring
  have hΔ : 0 < oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5 := by
    have := ceBf_gt_Qs F; linarith
  rw [ha] at E4; rw [hd] at E5
  constructor
  · have h : ⟪F.N 3, x 2 - x 1⟫ * (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) = 0 := by
      linear_combination oblX6 x 4 * E5 - oblX6 x 5 * E4
    exact (mul_eq_zero.1 h).resolve_right hΔ.ne'
  · have h : ⟪F.N 3, x 6 - x 1⟫ * (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) = 0 := by
      linear_combination oblX2 x 5 * E4 - oblX2 x 4 * E5
    exact (mul_eq_zero.1 h).resolve_right hΔ.ne'

theorem ad1_n35 (F : S0xFac 9 s0x_S24 x)
    (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1) (R : ℝ³) :
    ⟪F.N 3, R⟫ * F.f 5 (x 0) = ⟪F.N 5, R⟫ * ⟪F.N 3, x 0 - x 1⟫ := by
  obtain ⟨hU, hV⟩ := ad1_UV F ha hd
  obtain ⟨α, β, γ, hR⟩ := Res236K.exists_cap F R
  have n5A : ⟪F.N 5, x 0 - x 1⟫ = F.f 5 (x 0) := by rw [F.inner_sub, F.zero 5 1 (by decide)]; ring
  have n5B : ⟪F.N 5, x 2 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 5 2 (by decide), F.zero 5 1 (by decide)]; ring
  have n5C : ⟪F.N 5, x 6 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 5 6 (by decide), F.zero 5 1 (by decide)]; ring
  rw [hR]; unfold capView
  simp only [inner_add_right, real_inner_smul_right]
  rw [n5A, n5B, n5C, hU, hV]; ring

/-- `a = d = 1`: `tau = 0`. -/
theorem ad1_tau (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1) : tau x = 0 := by
  unfold tau; rw [ha, hd]; ring

/-- `a = d = 1`: `H > 0`.  `T = β B + γ C` (`β = nu b + rho e > 0`, `γ = nu c + rho f > 0`, A coordinate `tau = 0`),
`T.B = T.C = H` (`T_z26`), so `0 < |T|^2 = (β + γ) H` (`T ≠ 0` as `n7(T) > 0`). -/
theorem ad1_H_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1) : ⟪x 1, Tv x⟫ < ⟪x 2, Tv x⟫ := by
  have hρ : 0 < rho x := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1
  have hν : 0 < nu x := A46b.nu_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).2
  obtain ⟨-, -, -, -, -, -, s7, -⟩ := T_signs F hCR hq hr hR hs1 ht1
  have Tt := M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
  have he : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
  have hc : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hM : x 4 - x 0 = oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    have h := hrep' F 4
    unfold capView at h; rw [ha] at h
    rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, h]; module
  have hN : x 5 - x 0 = oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    have h := hrep' F 5
    unfold capView at h; rw [hd] at h
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, h]; module
  have hT : Tv x = (nu x * oblX2 x 4 + rho x * oblX2 x 5) • (x 2 - x 1) +
      (nu x * oblX6 x 4 + rho x * oblX6 x 5) • (x 6 - x 1) := by
    unfold Tv; rw [hM, hN]; module
  have hβ : 0 < nu x * oblX2 x 4 + rho x * oblX2 x 5 := by positivity
  have hγ : 0 < nu x * oblX6 x 4 + rho x * oblX6 x 5 := by positivity
  have hT0 : Tv x ≠ 0 := by
    intro h; rw [h, inner_zero_right] at s7; exact lt_irrefl _ s7
  have hTT := real_inner_self_pos.2 hT0
  have z26 := T_z26 (x := x)
  have e0 : ⟪Tv x, Tv x⟫ = (nu x * oblX2 x 4 + rho x * oblX2 x 5) * ⟪x 2 - x 1, Tv x⟫ +
      (nu x * oblX6 x 4 + rho x * oblX6 x 5) * ⟪x 6 - x 1, Tv x⟫ := by
    have := congrArg (fun y => ⟪y, Tv x⟫) hT
    simpa only [inner_add_left, real_inner_smul_left] using this
  rw [inner_sub_left, inner_sub_left, ← z26] at e0
  have hsum : 0 < nu x * oblX2 x 4 + rho x * oblX2 x 5 + (nu x * oblX6 x 4 + rho x * oblX6 x 5) := by linarith
  by_contra h; push Not at h
  linarith only [mul_nonneg hsum.le (sub_nonneg.2 h), hTT, e0, hsum, h]

/-- A65 2e, both upper depths strict: six-rim `1-2-5-3-4-6`, `n3(R) < 0` (so `n5` up, `ad1_n35`):
`1<2<5`, `1<6<4`, `3 > min(4, 5)` (`depth3`).  Lex view `(T, R, x4 - x6)`.
General form: `n5` up at `(T, R)` (also covers `tau < 0`, A65 sec. 3 last paragraph, given `H > 0`). -/
theorem close_six (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (R : ℝ³) (h3 : ⟪F.N 3, R⟫ < 0)
    (h5 : 0 < ⟪F.N 5, Tv x⟫ ∨ (⟪F.N 5, Tv x⟫ = 0 ∧ 0 < ⟪F.N 5, R⟫))
    (hH : ⟪x 1, Tv x⟫ < ⟪x 2, Tv x⟫)
    (h4 : ⟪x 2, Tv x⟫ < ⟪x 4, Tv x⟫) (h5' : ⟪x 2, Tv x⟫ < ⟪x 5, Tv x⟫) : Gen.LexAny F := by
  obtain ⟨s0, s1, s2, s3, s4, s6, s7, s8⟩ := T_signs F hCR hq hr hR hs1 ht1
  have hU : ∀ k ∈ ({5, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 ⟪F.N k, Tv x⟫ ⟪F.N k, R⟫ ⟪F.N k, x 4 - x 6⟫ := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · rcases h5 with h | ⟨h, h'⟩
      · exact Or.inl h
      · exact lex_up_tie h h'
    · exact Or.inl s6
    · exact Or.inl s7
    · exact Or.inl s8
  have hD : ∀ k ∈ ({0, 1, 2, 3, 4} : Finset (Fin 9)),
      LexPos3 (-⟪F.N k, Tv x⟫) (-⟪F.N k, R⟫) (-⟪F.N k, x 4 - x 6⟫) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact lp_neg s0
    · exact lp_neg s1
    · exact lp_neg s2
    · exact lex_dn_tie s3 h3
    · exact lp_neg s4
  have z26 : ⟪x 6, Tv x⟫ = ⟪x 2, Tv x⟫ := T_z26.symm
  have h12 : ⟪x 1, Tv x⟫ < ⟪x 6, Tv x⟫ := by rw [z26]; exact hH
  have h64 : ⟪x 6, Tv x⟫ < ⟪x 4, Tv x⟫ := by rw [z26]; exact h4
  rcases z3_gt_min F hCR hq hr hR hs1 ht1 with h | h
  · refine gen_closer F rim6 (by norm_num) rim6_inj {5, 6, 7, 8} {0, 1, 2, 3, 4} rim6_cyc (Tv x) R
      (x 4 - x 6) hU hD prsSixA ?_ prs_ok.2.2.2.2.2.2.2.2.1
    intro p hp
    simp only [prsSixA, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ll_of_lt hH
    · exact ll_of_lt h5'
    · exact ll_of_lt h12
    · exact ll_of_lt h64
    · exact ll_of_lt h
  · refine gen_closer F rim6 (by norm_num) rim6_inj {5, 6, 7, 8} {0, 1, 2, 3, 4} rim6_cyc (Tv x) R
      (x 4 - x 6) hU hD prsSixB ?_ prs_ok.2.2.2.2.2.2.2.2.2
    intro p hp
    simp only [prsSixB, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ll_of_lt hH
    · exact ll_of_lt h5'
    · exact ll_of_lt h12
    · exact ll_of_lt h64
    · exact ll_of_lt h

theorem ad1_M (F : S0xFac 9 s0x_S24 x) (ha : oblX0 x 4 = 1) :
    x 4 - x 0 = oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
  have h := hrep' F 4
  unfold capView at h; rw [ha] at h
  rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, h]; module

theorem ad1_N (F : S0xFac 9 s0x_S24 x) (hd : oblX0 x 5 = 1) :
    x 5 - x 0 = oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
  have h := hrep' F 5
  unfold capView at h; rw [hd] at h
  rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, h]; module

/-- `a = d = 1`: `T = beta B + gamma C`. -/
theorem ad1_T (F : S0xFac 9 s0x_S24 x) (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1) :
    Tv x = (nu x * oblX2 x 4 + rho x * oblX2 x 5) • (x 2 - x 1) +
      (nu x * oblX6 x 4 + rho x * oblX6 x 5) • (x 6 - x 1) := by
  unfold Tv; rw [ad1_M F ha, ad1_N F hd]; module

/-- **[OPEN, named]** the residual simultaneous tie of A65 2e: `a = d = 1`, `z4 = z5 = H` at `Tv`, with
`b0 >= 0` (`(x4 - x6) . D >= 0`) and `f0 >= 0` (`(x5 - x2) . D <= 0`), `D = x2 - x6`.  Hand proof: Astra A65 2e + A66 sec. 1
(view `N - eps A`, rim `rim6`, base 12, corner 4: `SplitAny` when `c > r`, `EdgePlaneAny` when `c = r`). -/
def SimTieAD1Res : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F → 0 ≤ A59.J8 F → 0 ≤ A59.J8 (Sym.sym24 F) →
    s < 1 → t < 1 → oblX0 x 4 = 1 → oblX0 x 5 = 1 →
    ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫ → ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫ →
    0 ≤ ⟪x 4 - x 6, x 2 - x 6⟫ → ⟪x 5 - x 2, x 2 - x 6⟫ ≤ 0 →
    Gen.SplitAny F ∨ Gen.LexAny F ∨ Gen.EdgePlaneAny x

/-- **A65 2e, simultaneous tie** `a = d = 1`, `z4 = z5 = H`.  PARTIAL: `b0 < 0` and `f0 < 0` are closed
(`close_low4`, `close_low5`); the residual case `b0, f0 >= 0` (`0 <= u + b`, `u + e <= 1`) is the named Prop `SimTieAD1Res`.
Here `A' = (n3(A)/|n3|^2) n3 = A - u B - v C` is the component of `A` orthogonal to `B, C`
(`ad1_UV`: `n3 ⊥ B, C`), `x4 - x6 = A' + (u + b) D`, `x5 - x2 = A' + (u + e - 1) D`. -/
private theorem simTie_ad1 (hT : SimTieAD1Res) (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hJ : 0 ≤ A59.J8 F)
    (hJ' : 0 ≤ A59.J8 (Sym.sym24 F)) (hs1 : s < 1) (ht1 : t < 1)
    (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1)
    (h4 : ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫) (h5 : ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫) :
    Gen.SplitAny F ∨ Gen.LexAny F ∨ Gen.EdgePlaneAny x := by
  have hρ : 0 < rho x := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1
  have hκ := n3A_pos F
  obtain ⟨hU, hV⟩ := ad1_UV F ha hd
  have hτ0 := ad1_tau ha hd
  have hn5T : ⟪F.N 5, Tv x⟫ = 0 := by rw [n5_T F, hτ0, zero_mul]
  have hf5 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have n5R_neg : ∀ R : ℝ³, 0 < ⟪F.N 3, R⟫ → ⟪F.N 5, R⟫ < 0 := by
    intro R hR3
    have h := ad1_n35 F ha hd R
    by_contra h'; push Not at h'
    linarith only [mul_pos hR3 (neg_pos.2 hf5), mul_nonneg h' hκ.le, h, hR3, hf5, h', hκ]
  have hN3 : 0 < ⟪F.N 3, F.N 3⟫ :=
    real_inner_self_pos.2 (fun h => by rw [h, inner_zero_left] at hκ; exact lt_irrefl _ hκ)
  obtain ⟨Ap, hApdef⟩ : ∃ Ap : ℝ³, Ap = (⟪F.N 3, x 0 - x 1⟫ / ⟪F.N 3, F.N 3⟫) • F.N 3 := ⟨_, rfl⟩
  have hApB : ⟪Ap, x 2 - x 1⟫ = 0 := by rw [hApdef, real_inner_smul_left, real_inner_comm, hU]; ring
  have hApC : ⟪Ap, x 6 - x 1⟫ = 0 := by rw [hApdef, real_inner_smul_left, real_inner_comm, hV]; ring
  have h1 : ⟪F.N 3, x 0 - x 1 - Ap⟫ = 0 := by
    rw [inner_sub_right, hApdef, real_inner_smul_right, div_mul_cancel₀ _ hN3.ne']; ring
  obtain ⟨α, u, v, hcap⟩ := Res236K.exists_cap F (x 0 - x 1 - Ap)
  have hα : α = 0 := by
    have h := congrArg (fun y => ⟪F.N 3, y⟫) hcap
    simp only [capView, inner_add_right, real_inner_smul_right] at h
    rw [h1, hU, hV] at h
    have : α * ⟪F.N 3, x 0 - x 1⟫ = 0 := by linarith only [h]
    exact (mul_eq_zero.1 this).resolve_right hκ.ne'
  have hA : x 0 - x 1 = Ap + u • (x 2 - x 1) + v • (x 6 - x 1) := by
    rw [hα] at hcap; unfold capView at hcap
    rw [zero_smul, zero_add] at hcap
    rw [add_assoc, ← hcap]; abel
  -- `A' . A = |A'|^2`, `A' . M = A' . N = 0`
  have hApA : ⟪Ap, x 0 - x 1⟫ = ⟪Ap, Ap⟫ := by
    rw [hA, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, hApB, hApC]; ring
  have hApM : ⟪Ap, x 4 - x 0⟫ = 0 := by
    rw [ad1_M F ha, inner_add_right, real_inner_smul_right, real_inner_smul_right, hApB, hApC]; ring
  -- heights at `T`
  have hH := simTie_hH F hCR hq hr hR hs1 ht1 h4
  have z26 := T_z26 (x := x)
  have z6H : ⟪x 6 - x 1, Tv x⟫ = ⟪x 2 - x 1, Tv x⟫ := by rw [inner_sub_left, inner_sub_left, z26]
  have hApT : ⟪Ap, Tv x⟫ = 0 := by
    rw [ad1_T F ha hd, inner_add_right, real_inner_smul_right, real_inner_smul_right, hApB, hApC]; ring
  have hZ0 : ⟪x 0 - x 1, Tv x⟫ = (u + v) * ⟪x 2 - x 1, Tv x⟫ := by
    rw [hA, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, z6H, hApT]; ring
  have huv4 : u + v + oblX2 x 4 + oblX6 x 4 = 1 := by
    have d := dep_obl F 4 (Tv x)
    have e : ⟪x 4 - x 1, Tv x⟫ = ⟪x 2 - x 1, Tv x⟫ := by rw [inner_sub_left, inner_sub_left, h4]
    rw [z6H, ha, hZ0] at d
    have : (u + v + oblX2 x 4 + oblX6 x 4 - 1) * ⟪x 2 - x 1, Tv x⟫ = 0 := by linarith only [d, e]
    have := (mul_eq_zero.1 this).resolve_right hH.ne'
    linarith only [this]
  have huv5 : u + v + oblX2 x 5 + oblX6 x 5 = 1 := by
    have d := dep_obl F 5 (Tv x)
    have e : ⟪x 5 - x 1, Tv x⟫ = ⟪x 2 - x 1, Tv x⟫ := by rw [inner_sub_left, inner_sub_left, h5]
    rw [z6H, hd, hZ0] at d
    have : (u + v + oblX2 x 5 + oblX6 x 5 - 1) * ⟪x 2 - x 1, Tv x⟫ = 0 := by linarith only [d, e]
    have := (mul_eq_zero.1 this).resolve_right hH.ne'
    linarith
  have e46 : x 4 - x 6 = Ap + (u + oblX2 x 4) • (x 2 - x 6) := by
    have h4' := hrep' F 4; unfold capView at h4'; rw [ha] at h4'
    have hc : oblX6 x 4 = 1 - v - (u + oblX2 x 4) := by linarith
    rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, h4',
      show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, hA, hc]
    module
  have e52 : x 5 - x 2 = Ap + (u + oblX2 x 5 - 1) • (x 2 - x 6) := by
    have h5' := hrep' F 5; unfold capView at h5'; rw [hd] at h5'
    have hf : oblX6 x 5 = 1 - v - (u + oblX2 x 5) := by linarith
    rw [show x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) by abel, h5',
      show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, hA, hf]
    module
  have hg : 0 ≤ ⟪Ap, Ap⟫ := real_inner_self_nonneg
  -- `R . A' = e3 |A'|^2` for tilts
  have hApR : ∀ (e3 : ℝ) (R : ℝ³), (∃ μ : ℝ, R = e3 • (x 0 - x 1) + μ • (x 4 - x 0)) →
      ⟪Ap, R⟫ = e3 * ⟪Ap, Ap⟫ := by
    rintro e3 R ⟨μ, rfl⟩
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hApA, hApM]; ring
  by_cases hb0 : u + oblX2 x 4 < 0
  · -- `b0 < 0`
    obtain ⟨R, r1, r2, hRf⟩ := tilt F hρ 1 ((⟪Ap, Ap⟫ + 1) / (-(u + oblX2 x 4)))
    have h3 : 0 < ⟪F.N 3, R⟫ := by rw [r1]; linarith
    have hDR : 0 < ⟪x 2 - x 6, R⟫ := by rw [r2]; exact div_pos (by linarith) (by linarith)
    have hAR := hApR 1 R hRf
    have key : ⟪x 4 - x 6, R⟫ = -1 := by
      have hne : u + oblX2 x 4 ≠ 0 := hb0.ne
      rw [e46, inner_add_left, real_inner_smul_left, hAR, r2]
      field_simp; ring
    right; left
    refine close_low4 F hCR hq hr hR hs1 ht1 R h3 hDR (Or.inr ⟨hn5T, n5R_neg R h3⟩)
      (ll_of_eq_lt (h4.trans z26) ?_)
    rw [inner_sub_left] at key; linarith
  by_cases hf0 : 1 < u + oblX2 x 5
  · -- `f0 < 0`
    obtain ⟨R, r1, r2, hRf⟩ := tilt F hρ 1 (-(⟪Ap, Ap⟫ + 1) / (u + oblX2 x 5 - 1))
    have h3 : 0 < ⟪F.N 3, R⟫ := by rw [r1]; linarith
    have hDR : ⟪x 2 - x 6, R⟫ < 0 := by
      rw [r2]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hAR := hApR 1 R hRf
    have key : ⟪x 5 - x 2, R⟫ = -1 := by
      have hne : u + oblX2 x 5 - 1 ≠ 0 := by linarith
      rw [e52, inner_add_left, real_inner_smul_left, hAR, r2]
      field_simp; ring
    right; left
    refine close_low5 F hCR hq hr hR hs1 ht1 R h3 hDR (Or.inr ⟨hn5T, n5R_neg R h3⟩)
      (ll_of_eq_lt h5 ?_)
    rw [inner_sub_left] at key; linarith
  -- residual `b0, f0 >= 0`: the named Prop `SimTieAD1Res`
  have hApD : ⟪Ap, x 2 - x 6⟫ = 0 := by
    rw [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, inner_sub_right, hApB, hApC]; ring
  have hDD : 0 ≤ ⟪x 2 - x 6, x 2 - x 6⟫ := real_inner_self_nonneg
  refine hT x F s t hCR hq hr hR hJ hJ' hs1 ht1 ha hd h4 h5 ?_ ?_
  · rw [e46, inner_add_left, real_inner_smul_left, hApD]
    nlinarith only [not_lt.1 hb0, hb0, hDD]
  · rw [e52, inner_add_left, real_inner_smul_left, hApD]
    nlinarith only [not_lt.1 hf0, hf0, hDD]

/-- **A65 2e (proved part).**  `a = d = 1`, not `SingleEq`: `SplitAny ∨ LexAny ∨ EdgePlaneAny`.
Cases: `z4 < H` (`close_low4`, `n3(R) > 0`, `D.R > 0`, `n5(R) < 0` by `ad1_n35`), `z5 < H` (`close_low5`),
`z4, z5 > H` (`close_six`, `ad1_H_pos`), `z4 = z5 = H` (`simTie_ad1`); the remaining `z4 = H < z5`,
`z5 = H < z4` are `SingleEq x`. -/
theorem ad1_closed (hT : SimTieAD1Res) (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hJ : 0 ≤ A59.J8 F)
    (hJ' : 0 ≤ A59.J8 (Sym.sym24 F)) (hs1 : s < 1) (ht1 : t < 1)
    (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1) (hSE : ¬ SingleEq x) :
    Gen.SplitAny F ∨ Gen.LexAny F ∨ Gen.EdgePlaneAny x := by
  have hρ : 0 < rho x := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1
  have hτ0 := ad1_tau ha hd
  have hn5T : ⟪F.N 5, Tv x⟫ = 0 := by rw [n5_T F, hτ0, zero_mul]
  have hA := n3A_pos F
  have hf5 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have n5R_neg : ∀ R : ℝ³, 0 < ⟪F.N 3, R⟫ → ⟪F.N 5, R⟫ < 0 := by
    intro R hR3
    have h := ad1_n35 F ha hd R
    by_contra h'; push Not at h'
    linarith only [mul_pos hR3 (neg_pos.2 hf5), mul_nonneg h' hA.le, h, hR3, hf5, h', hA]
  have n5R_pos : ∀ R : ℝ³, ⟪F.N 3, R⟫ < 0 → 0 < ⟪F.N 5, R⟫ := by
    intro R hR3
    have h := ad1_n35 F ha hd R
    by_contra h'; push Not at h'
    linarith only [mul_nonneg (neg_nonneg.2 h') hA.le, mul_pos_of_neg_of_neg hR3 hf5, h, h', hA,
      hR3, hf5]
  obtain ⟨Rp, p1, p2, -⟩ := tilt F hρ 1 1
  obtain ⟨Rq, q1, q2, -⟩ := tilt F hρ 1 (-1)
  obtain ⟨Rm, m1, m2, -⟩ := tilt F hρ (-1) 1
  have hp3 : 0 < ⟪F.N 3, Rp⟫ := by rw [p1]; linarith
  have hq3 : 0 < ⟪F.N 3, Rq⟫ := by rw [q1]; linarith
  have hm3 : ⟪F.N 3, Rm⟫ < 0 := by rw [m1]; linarith
  rcases lt_trichotomy ⟪x 4, Tv x⟫ ⟪x 2, Tv x⟫ with h4 | h4 | h4
  · right; left
    exact close_low4 F hCR hq hr hR hs1 ht1 Rp hp3 (by rw [p2]; norm_num)
      (Or.inr ⟨hn5T, n5R_neg Rp hp3⟩)
      (ll_of_lt (show ⟪x 4, Tv x⟫ < ⟪x 6, Tv x⟫ by rw [← T_z26]; exact h4))
  · rcases lt_trichotomy ⟪x 5, Tv x⟫ ⟪x 2, Tv x⟫ with h5 | h5 | h5
    · right; left
      exact close_low5 F hCR hq hr hR hs1 ht1 Rq hq3 (by rw [q2]; norm_num)
        (Or.inr ⟨hn5T, n5R_neg Rq hq3⟩) (ll_of_lt h5)
    · exact simTie_ad1 hT F hCR hq hr hR hJ hJ' hs1 ht1 ha hd h4 h5
    · exact absurd ⟨ha, hd, Or.inl ⟨h4, h5⟩⟩ hSE
  · rcases lt_trichotomy ⟪x 5, Tv x⟫ ⟪x 2, Tv x⟫ with h5 | h5 | h5
    · right; left
      exact close_low5 F hCR hq hr hR hs1 ht1 Rq hq3 (by rw [q2]; norm_num)
        (Or.inr ⟨hn5T, n5R_neg Rq hq3⟩) (ll_of_lt h5)
    · exact absurd ⟨ha, hd, Or.inr ⟨h5, h4⟩⟩ hSE
    · right; left
      exact close_six F hCR hq hr hR hs1 ht1 Rm hm3 (Or.inr ⟨hn5T, n5R_pos Rm hm3⟩)
        (ad1_H_pos F hCR hq hr hR hs1 ht1 ha hd) h4 h5

/-! ## The leaf -/

/-- **A65 sec. 2**: the `p >= 1` part of `A61.LeafBRest'` is closed, except the `a = d = 1` single-equality
subcase (`SingleEq`). -/
theorem leafBRest'_of (hT : SimTieAD1Res) (h : LeafBRest'') : A61.LeafBRest' := by
  intro x F s t hCR hq hr hR hP4 hP5 hJ hJ' hs1 ht1 hA hB hm
  by_cases hrest : oblX0 x 3 < 1 ∨ SingleEq x
  · exact h x F s t hCR hq hr hR hP4 hP5 hJ hJ' hs1 ht1 hA hB hm hrest
  have hp1 : 1 ≤ oblX0 x 3 := le_of_not_gt (fun h' => hrest (Or.inl h'))
  have hSE : ¬ SingleEq x := fun h' => hrest (Or.inr h')
  have hLx : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have hSp : ¬ Gen.SplitAny F := A48b.noSplit_of_dom F hCR
  have hFr : ¬ Gen.FreeAny x := hCR.2.2.2.1
  rcases lt_or_ge 0 (tau x) with hτ | hτ
  · rcases tau_pos_closed F hCR hq hr hR hs1 ht1 hτ hm with h1 | h1
    · exact hSp h1
    · exact hLx h1
  · rcases mixed_trichotomy F hCR hq hr hR hτ hp1 with ⟨ha, hd⟩ | ⟨hd, ha⟩ | ⟨ha, hd⟩
    · rcases mixed_closed F hCR hq hr hR hP4 hJ hτ hp1 ha hd with h1 | h1
      · exact hSp h1
      · exact hLx h1
    · exact mixed_closed_mirror F hCR hq hr hR hP5 hJ' hτ hp1 hd ha
    · rcases ad1_closed hT F hCR hq hr hR hJ hJ' hs1 ht1 ha hd hSE with h1 | h1 | h1
      · exact hSp h1
      · exact hLx h1
      · exact hFr (Gen.freeAny_of_edgePlaneAny h1)

end Minimality.A65
