module

public import Minimality.FootView126
public import Minimality.ChainTails3
public import Minimality.G10Core1
public import Minimality.TriView246
public import Minimality.Type24SAT.K24.CornerOB1
public import Minimality.TailLam2Split
public import Minimality.Type24Cell
public import Minimality.Type24OffOB1Res
public import Minimality.Type24OffOB1T234N
public import Minimality.DepthSeparated
public import Minimality.MonoCorner
public import Minimality.Type24WDCell
public import Minimality.Type24HoleStatement
public import Minimality.HiddenCapFree
public import Minimality.EdgePlane
public import Minimality.Type24BeltCell
public import Minimality.SplitEdgePlane
public import Minimality.EdgePlaneHidden
public import Minimality.Type24SplitFamily
public import Minimality.Type24LexEP
public import Minimality.SameView
public import Minimality.Type24WallFoot126
public import Minimality.TieMerge
public import Minimality.RobustUnimodal
public import Mathlib
public import Minimality.Type24OffOB1DW
public import Minimality.Chamber24
public import Minimality.TailR0Cells
public import Minimality.OffBandDepths
public import Minimality.TailLamPos
public import Minimality.TailK2Wire
public import Minimality.Type24Chamber
public import Minimality.Cell1Pinch
public import Minimality.Mu126O3

/-!
# LC126Red: `LC126Fail` on Cell 1 with `a, d ≤ 1` reduces to the pinch (+ named residues)

* `no7`: facet signs `(D, D, D)` on `025, 0345, 046` at `V126` are impossible when `a, d ≤ 1`
  (Carbon A578/A579 identities (Id I), (Id II), division-free).
* `mu_le_o3`: `mu126 ≤ ω3` from OB1 + PD + hole rows `0, 1, 4, 5` + `a, d ≤ 1` (wires `Mu126O3`).
* `lcf_core`: pure branch elimination of the 10 `LC126Fail` rims.
* `lc126_red`: `LC126Fail x F → pinch ∨ R13 ∨ R14 ∨ R15 ∨ R16` (`#7`, `#9`-`#12` killed).
* `tie_red`: `LC126Tie x F →` a facet zero or a tie among `h3, h4, h5, h6` (no tie with `h0`).

The residues are not killable from these hypotheses alone: exact rational frame witnesses
(type-24 facet signs, OB1, PD, `CbarIn`, `a, d < 1`, `q, r < 1`, all 8 rows of `Rows9pa`/`Rows9a`,
`L3a`) land in `#13`, `#14`, `#15`, `#16` with the pinch failing (w727/lc126red/WITNESSES.txt).
Satisfiability of `lc126_red` itself: the same witnesses (and the census `#8` points).
-/

@[expose] public section

namespace Minimality.LC126Red

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT
open Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Sym Minimality.T24.Z0
open Minimality.T24.TailCerts Minimality.T24.ResidueRows Minimality.Frame Minimality.RimCell
open Minimality.TailK2Close Minimality.TailR0Cells Minimality.FootView012
open Minimality.CoverOB1 Minimality.FootView012b Minimality.FootView012f Minimality.FootView126

/-! ### 1. Pure branch elimination -/

/-- (U1)/(U3): with `h3 - h0 = s (h4 - h0) + t (h5 - h0)`, `s, t > 0`, `s + t > 1`, `h3 > h0`,
`h3` cannot lie strictly below both `h4` and `h5`. -/
theorem alt_u1 {h0 h3 h4 h5 s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hL : h3 - h0 = s * (h4 - h0) + t * (h5 - h0)) (h30 : h0 < h3) (h34 : h3 < h4)
    (h35 : h3 < h5) : False := by
  nlinarith [mul_lt_mul_of_pos_left h34 hs, mul_lt_mul_of_pos_left h35 ht,
    mul_pos (sub_pos.2 h30) (sub_pos.2 hst)]

/-- `LC126Fail` with abstract facet values `n2 n3 n4 n6 n8` and depths `h0 h3 h4 h5 h6`. -/
def LCF (n2 n3 n4 n6 n8 h0 h3 h4 h5 h6 : ℝ) : Prop :=
  (n2 < 0 ∧ n3 < 0 ∧ n4 < 0 ∧ 0 < n6 ∧ 0 < n8 ∧ AltQuad126 h6 h4 h3 h5) ∨
  (n2 < 0 ∧ 0 < n3 ∧ n4 < 0 ∧ 0 < n6 ∧ 0 < n8 ∧ AltQuad126 h6 h4 h0 h5) ∨
  (n2 < 0 ∧ n3 < 0 ∧ 0 < n4 ∧ n6 < 0 ∧ 0 < n8 ∧ AltQuad126 h6 h0 h4 h3) ∨
  (0 < n2 ∧ n3 < 0 ∧ n4 < 0 ∧ 0 < n6 ∧ n8 < 0 ∧ AltQuad126 h6 h3 h5 h0) ∨
  (0 < n2 ∧ 0 < n3 ∧ n4 < 0 ∧ 0 < n6 ∧ n8 < 0 ∧ AltQuad126 h6 h3 h4 h0) ∨
  (n2 < 0 ∧ 0 < n3 ∧ 0 < n4 ∧ n6 < 0 ∧ 0 < n8 ∧ AltQuad126 h6 h0 h5 h3) ∨
  (n2 < 0 ∧ n3 < 0 ∧ 0 < n4 ∧ 0 < n6 ∧ 0 < n8 ∧
    (AltQuad126 h6 h0 h4 h3 ∨ AltQuad126 h6 h0 h4 h5 ∨
     AltQuad126 h6 h0 h3 h5 ∨ AltQuad126 h6 h4 h3 h5 ∨
     AltQuad126 h0 h4 h3 h5)) ∨
  (0 < n2 ∧ n3 < 0 ∧ n4 < 0 ∧ 0 < n6 ∧ 0 < n8 ∧
    (AltQuad126 h6 h4 h3 h5 ∨ AltQuad126 h6 h4 h3 h0 ∨
     AltQuad126 h6 h4 h5 h0 ∨ AltQuad126 h6 h3 h5 h0 ∨
     AltQuad126 h4 h3 h5 h0)) ∨
  (n2 < 0 ∧ 0 < n3 ∧ n4 < 0 ∧ n6 < 0 ∧ 0 < n8 ∧
    (AltQuad126 h6 h4 h0 h5 ∨ AltQuad126 h6 h4 h0 h3 ∨
     AltQuad126 h6 h4 h5 h3 ∨ AltQuad126 h6 h0 h5 h3 ∨
     AltQuad126 h4 h0 h5 h3)) ∨
  (n2 < 0 ∧ 0 < n3 ∧ n4 < 0 ∧ 0 < n6 ∧ n8 < 0 ∧
    (AltQuad126 h6 h3 h4 h0 ∨ AltQuad126 h6 h3 h4 h5 ∨
     AltQuad126 h6 h3 h0 h5 ∨ AltQuad126 h6 h4 h0 h5 ∨
     AltQuad126 h3 h4 h0 h5))

theorem lcf_of_fail {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : LC126Fail x F) :
    LCF ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫
      (h126 x 0) (h126 x 3) (h126 x 4) (h126 x 5) (h126 x 6) := h

/-- Residue of `#13` (facets `D,D,U,U,U`): `h5 < 1`. -/
def R13 (n2 n3 n4 n6 n8 h5 : ℝ) : Prop :=
  n2 < 0 ∧ n3 < 0 ∧ 0 < n4 ∧ 0 < n6 ∧ 0 < n8 ∧ h5 < 1
/-- Residue of `#14` (facets `U,D,D,U,U`): `h4 < 1`. -/
def R14 (n2 n3 n4 n6 n8 h4 : ℝ) : Prop :=
  0 < n2 ∧ n3 < 0 ∧ n4 < 0 ∧ 0 < n6 ∧ 0 < n8 ∧ h4 < 1
/-- Residue of `#15` (facets `D,U,D,D,U`): `1 < h4` (half pinch). -/
def R15 (n2 n3 n4 n6 n8 h4 : ℝ) : Prop :=
  n2 < 0 ∧ 0 < n3 ∧ n4 < 0 ∧ n6 < 0 ∧ 0 < n8 ∧ 1 < h4
/-- Residue of `#16` (facets `D,U,D,U,D`): `1 < h5` (half pinch). -/
def R16 (n2 n3 n4 n6 n8 h5 : ℝ) : Prop :=
  n2 < 0 ∧ 0 < n3 ∧ n4 < 0 ∧ 0 < n6 ∧ n8 < 0 ∧ 1 < h5

/-- **Pure core.**  Given `h6 = 1`, `h0 ≤ 0`, `h3 ≥ 1`, `h4, h5 > h0`, Lemma-M collinearity of
depths with `s, t > 0`, `s + t > 1`, and no `(D,D,D)` facet triple, `LCF` gives the pinch or a
named residue. -/
theorem lcf_core {n2 n3 n4 n6 n8 h0 h3 h4 h5 h6 s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : 1 < s + t) (h6e : h6 = 1) (h0le : h0 ≤ 0) (h31 : 1 ≤ h3) (h40 : h0 < h4)
    (h50 : h0 < h5) (hL : h3 - h0 = s * (h4 - h0) + t * (h5 - h0))
    (h7 : ¬ (n2 < 0 ∧ n3 < 0 ∧ n4 < 0)) (hF : LCF n2 n3 n4 n6 n8 h0 h3 h4 h5 h6) :
    (1 < h4 ∧ 1 < h5) ∨ R13 n2 n3 n4 n6 n8 h5 ∨ R14 n2 n3 n4 n6 n8 h4 ∨
      R15 n2 n3 n4 n6 n8 h4 ∨ R16 n2 n3 n4 n6 n8 h5 := by
  subst h6e
  unfold LCF AltQuad126 at hF
  unfold R13 R14 R15 R16
  rcases hF with
    ⟨s2, s3, s4, s6, s8, A⟩ | ⟨s2, s3, s4, s6, s8, A⟩ | ⟨s2, s3, s4, s6, s8, A⟩ |
    ⟨s2, s3, s4, s6, s8, A⟩ | ⟨s2, s3, s4, s6, s8, A⟩ | ⟨s2, s3, s4, s6, s8, A⟩ |
    ⟨s2, s3, s4, s6, s8, A⟩ | ⟨s2, s3, s4, s6, s8, A⟩ | ⟨s2, s3, s4, s6, s8, A⟩ |
    ⟨s2, s3, s4, s6, s8, A⟩
  all_goals
    repeat' (rcases A with A | A)
  all_goals
    obtain ⟨q1, q2, q3, q4⟩ := A
  all_goals first
    | (exfalso; linarith)
    | (exfalso; exact h7 ⟨s2, s3, s4⟩)
    | (exfalso; exact alt_u1 hs ht hst hL (by linarith) (by linarith) (by linarith))
    | (exact Or.inl ⟨by linarith, by linarith⟩)
    | (exact Or.inr (Or.inl ⟨s2, s3, s4, s6, s8, by linarith⟩))
    | (exact Or.inr (Or.inr (Or.inl ⟨s2, s3, s4, s6, s8, by linarith⟩)))
    | (exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s2, s3, s4, s6, s8, by linarith⟩))))
    | (exact Or.inr (Or.inr (Or.inr (Or.inr ⟨s2, s3, s4, s6, s8, by linarith⟩))))

/-! ### 2. `#7` facet triple is impossible for `a, d ≤ 1` -/

/-- Division-free (Id I) + (Id II) combination. -/
theorem id7 (a b c d e f A B : ℝ) :
    ((d + e - 1) * (a + c - 1) - f * b) *
        (A * (c * (1 - d) - f * (1 - a)) + B * (e * (1 - a) - b * (1 - d))) =
      ((a + c - 1) * A - b * B) * (1 - d) * (f * (1 - a - b) + c * (d + e - 1)) +
      ((d + e - 1) * B - f * A) * (1 - a) * (b * (1 - d - f) + e * (a + c - 1)) := by
  ring

theorem no7 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (H : Facts (Yf x) s t)
    (hA : 0 < A126 x) (hB : 0 < B126 x) (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) :
    ¬ (⟪F.N 2, V126 x⟫ < 0 ∧ ⟪F.N 3, V126 x⟫ < 0 ∧ ⟪F.N 4, V126 x⟫ < 0) := by
  rintro ⟨hf2, hf3, hf4⟩
  let a := Yf x 4 0; let b := Yf x 4 1; let c := Yf x 4 2
  let d := Yf x 5 0; let e := Yf x 5 1; let f := Yf x 5 2
  have hec_fb : 0 < e * c - f * b := by
    have ha1 := H.a1
    simp only [H.hY0, H.hY1] at ha1
    rw [show (![0, 0, 0] : Fin 3 → ℝ) - ![1, 0, 0] = ![-1, 0, 0] from by
      ext i; fin_cases i <;> norm_num] at ha1
    dsimp only [a, b, c, d, e, f] at *
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at ha1
    linarith
  have pb : 0 < b := H.p41
  have pf : 0 < f := H.p52
  have hk2 : 0 < -F.f 2 (x 1) := neg_pos.mpr (F.neg 2 1 (by decide))
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have hk3 : 0 < -F.f 3 (x 1) := neg_pos.mpr (F.neg 3 1 (by decide))
  -- facet 025
  have ev25 := fac_eval_Yf F 2 5
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev25
  have hf26 : f * ⟪F.N 2, x 6 - x 1⟫ = (1 - d - e) * (-F.f 2 (x 1)) := by
    rw [F.inner_sub]; dsimp only [d, e, f]; linear_combination -ev25
  have hev2 : f * ⟪F.N 2, V126 x⟫ = (-F.f 2 (x 1)) * (f * A126 x + (1 - d - e) * B126 x) := by
    unfold V126; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.zero 2 2 (by decide), zero_sub]
    linear_combination B126 x * hf26
  -- facet 046
  have ev44 := fac_eval_Yf F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev44
  have hf42 : b * ⟪F.N 4, x 2 - x 1⟫ = (1 - a - c) * (-F.f 4 (x 1)) := by
    rw [F.inner_sub]; dsimp only [a, b, c]; linear_combination -ev44
  have hev4 : b * ⟪F.N 4, V126 x⟫ = (-F.f 4 (x 1)) * ((1 - a - c) * A126 x + b * B126 x) := by
    unfold V126; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 4 6 1, F.zero 4 6 (by decide), zero_sub]
    linear_combination A126 x * hf42
  -- chamber P > 0 (vertex 4 below 025) and Q > 0 (vertex 5 below 046)
  have hP : 0 < f * (1 - a - b) + c * (d + e - 1) := by
    have ev24 := fac_eval_Yf F 2 4
    rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev24
    have n24 := F.neg 2 4 (by decide)
    have hm : f * (F.f 2 (x 6) - F.f 2 (x 1)) = (1 - d - e) * (-F.f 2 (x 1)) := by
      rw [← F.inner_sub]; exact hf26
    have key : f * F.f 2 (x 4) = (-F.f 2 (x 1)) * (-(f * (1 - a - b) + c * (d + e - 1))) := by
      dsimp only [a, b, c, d, e, f] at *
      linear_combination f * ev24 + Yf x 4 2 * hm
    by_contra hn; push Not at hn
    have : 0 ≤ f * F.f 2 (x 4) := by rw [key]; exact mul_nonneg hk2.le (by linarith)
    nlinarith
  have hQ : 0 < b * (1 - d - f) + e * (a + c - 1) := by
    have ev45 := fac_eval_Yf F 4 5
    rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev45
    have n45 := F.neg 4 5 (by decide)
    have hm : b * (F.f 4 (x 2) - F.f 4 (x 1)) = (1 - a - c) * (-F.f 4 (x 1)) := by
      rw [← F.inner_sub]; exact hf42
    have key : b * F.f 4 (x 5) = (-F.f 4 (x 1)) * (-(b * (1 - d - f) + e * (a + c - 1))) := by
      dsimp only [a, b, c, d, e, f] at *
      linear_combination b * ev45 + Yf x 5 1 * hm
    by_contra hn; push Not at hn
    have : 0 ≤ b * F.f 4 (x 5) := by rw [key]; exact mul_nonneg hk4.le (by linarith)
    nlinarith
  -- facet signs to X, Y
  have hX : 0 < (d + e - 1) * B126 x - f * A126 x := by
    have h1 : f * ⟪F.N 2, V126 x⟫ < 0 := mul_neg_of_pos_of_neg pf hf2
    rw [hev2] at h1
    have := neg_of_mul_neg_right h1 hk2.le
    linarith
  have hY : 0 < (a + c - 1) * A126 x - b * B126 x := by
    have h1 : b * ⟪F.N 4, V126 x⟫ < 0 := mul_neg_of_pos_of_neg pb hf4
    rw [hev4] at h1
    have := neg_of_mul_neg_right h1 hk4.le
    linarith
  have hD : 0 < (d + e - 1) * (a + c - 1) - f * b := by
    have m1 : f * A126 x < (d + e - 1) * B126 x := by linarith
    have m2 : b * B126 x < (a + c - 1) * A126 x := by linarith
    have := mul_lt_mul'' m1 m2 (mul_pos pf hA).le (mul_pos pb hB).le
    have hAB := mul_pos hA hB
    nlinarith
  -- facet 0345
  have hev34 : b * (-F.f 3 (x 2)) + c * (-F.f 3 (x 6)) = (a + b + c - 1) * (-F.f 3 (x 1)) := by
    have ev34 := fac_eval_Yf F 3 4
    rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at ev34
    dsimp only [a, b, c]; linear_combination ev34
  have hev35 : e * (-F.f 3 (x 2)) + f * (-F.f 3 (x 6)) = (d + e + f - 1) * (-F.f 3 (x 1)) := by
    have ev35 := fac_eval_Yf F 3 5
    rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at ev35
    dsimp only [d, e, f]; linear_combination ev35
  have hN3V : ⟪F.N 3, V126 x⟫ =
      A126 x * ((-F.f 3 (x 1)) - (-F.f 3 (x 2))) + B126 x * ((-F.f 3 (x 1)) - (-F.f 3 (x 6))) := by
    unfold V126; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.inner_sub]; ring
  have h3e : (e * c - f * b) * ⟪F.N 3, V126 x⟫ = (-F.f 3 (x 1)) *
      (A126 x * (c * (1 - d) - f * (1 - a)) + B126 x * (e * (1 - a) - b * (1 - d))) := by
    linear_combination (e * c - f * b) * hN3V + (A126 x * f - B126 x * e) * hev34 +
      (B126 x * b - A126 x * c) * hev35
  have hval : 0 ≤ A126 x * (c * (1 - d) - f * (1 - a)) + B126 x * (e * (1 - a) - b * (1 - d)) := by
    have hid := id7 a b c d e f (A126 x) (B126 x)
    have r1 : 0 ≤ ((a + c - 1) * A126 x - b * B126 x) * (1 - d) * (f * (1 - a - b) + c * (d + e - 1)) :=
      mul_nonneg (mul_nonneg hY.le (by linarith)) hP.le
    have r2 : 0 ≤ ((d + e - 1) * B126 x - f * A126 x) * (1 - a) * (b * (1 - d - f) + e * (a + c - 1)) :=
      mul_nonneg (mul_nonneg hX.le (by linarith)) hQ.le
    have hs : 0 ≤ ((d + e - 1) * (a + c - 1) - f * b) *
        (A126 x * (c * (1 - d) - f * (1 - a)) + B126 x * (e * (1 - a) - b * (1 - d))) := by
      rw [hid]; exact add_nonneg r1 r2
    exact (mul_nonneg_iff_of_pos_left hD).mp hs
  have : 0 ≤ (e * c - f * b) * ⟪F.N 3, V126 x⟫ := by rw [h3e]; exact mul_nonneg hk3.le hval
  have := (mul_nonneg_iff_of_pos_left hec_fb).mp this
  linarith

/-! ### 3. `mu126 ≤ ω3` and `h126 x 3 ≥ 1` -/

/-- The hole rows `0, 1, 4, 5` (`Rows9pa.1`, `Rows9pa.2.1`, `Rows9a.1`, `Rows9a.2.1` of
`Cell1Wire`), in `Gm` / `Yf` form (`h_kl = -Gm x k l`). -/
def HoleRows (x : Fin 7 → ℝ³) : Prop :=
  0 ≤ -Gm x 0 0 + omega3 x * Gm x 1 1 + (omega3 x - 1) * (-Gm x 0 1) ∧
  0 ≤ (Yf x 4 0 - 1) * Gm x 0 0 + Yf x 4 1 * omega3 x * Gm x 1 1 +
      ((1 - Yf x 4 0) * omega3 x - Yf x 4 1) * (-Gm x 0 1) - Yf x 4 2 * (-Gm x 0 2) -
      Yf x 4 2 * omega3 x * (-Gm x 1 2) ∧
  0 ≤ -Gm x 0 0 + omega3 x * Gm x 2 2 + (omega3 x - 1) * (-Gm x 0 2) ∧
  0 ≤ (Yf x 5 0 - 1) * Gm x 0 0 + Yf x 5 2 * omega3 x * Gm x 2 2 - Yf x 5 1 * (-Gm x 0 1) -
      ((Yf x 5 0 - 1) * omega3 x + Yf x 5 2) * (-Gm x 0 2) - Yf x 5 1 * omega3 x * (-Gm x 1 2)

/-- Bridge from the raw `Cell1Wire` form (`Rows9pa.1`, `Rows9pa.2.1`, `Rows9a.1`, `Rows9a.2.1` with
`G00 x = ⟪x 0 - x 1, x 0 - x 1⟫`, `h01 x = -⟪x 0 - x 1, x 2 - x 1⟫`, ..., `a = oblX0 x 4`, ...). -/
theorem holeRows_of_raw {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (r0 : 0 ≤ -⟪x 0 - x 1, x 0 - x 1⟫ + omega3 x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      (omega3 x - 1) * -⟪x 0 - x 1, x 2 - x 1⟫)
    (r1 : 0 ≤ (oblX0 x 4 - 1) * ⟪x 0 - x 1, x 0 - x 1⟫ +
      oblX2 x 4 * omega3 x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      ((1 - oblX0 x 4) * omega3 x - oblX2 x 4) * -⟪x 0 - x 1, x 2 - x 1⟫ -
      oblX6 x 4 * -⟪x 0 - x 1, x 6 - x 1⟫ - oblX6 x 4 * omega3 x * -⟪x 2 - x 1, x 6 - x 1⟫)
    (r4 : 0 ≤ -⟪x 0 - x 1, x 0 - x 1⟫ + omega3 x * ⟪x 6 - x 1, x 6 - x 1⟫ +
      (omega3 x - 1) * -⟪x 0 - x 1, x 6 - x 1⟫)
    (r5 : 0 ≤ (oblX0 x 5 - 1) * ⟪x 0 - x 1, x 0 - x 1⟫ +
      oblX6 x 5 * omega3 x * ⟪x 6 - x 1, x 6 - x 1⟫ - oblX2 x 5 * -⟪x 0 - x 1, x 2 - x 1⟫ -
      ((oblX0 x 5 - 1) * omega3 x + oblX6 x 5) * -⟪x 0 - x 1, x 6 - x 1⟫ -
      oblX2 x 5 * omega3 x * -⟪x 2 - x 1, x 6 - x 1⟫) :
    HoleRows x := by
  have hE := frameE_det_ne_of_fac F
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := by simp [Gm, frameGram]
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := by simp [Gm, frameGram]
  have g22 : Gm x 2 2 = ⟪x 6 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := by simp [Gm, frameGram]
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]
  have y40 : Yf x 4 0 = oblX0 x 4 := by simp [Yf, frameY_eq_obl hE 4]
  have y41 : Yf x 4 1 = oblX2 x 4 := by simp [Yf, frameY_eq_obl hE 4]
  have y42 : Yf x 4 2 = oblX6 x 4 := by simp [Yf, frameY_eq_obl hE 4]
  have y50 : Yf x 5 0 = oblX0 x 5 := by simp [Yf, frameY_eq_obl hE 5]
  have y51 : Yf x 5 1 = oblX2 x 5 := by simp [Yf, frameY_eq_obl hE 5]
  have y52 : Yf x 5 2 = oblX6 x 5 := by simp [Yf, frameY_eq_obl hE 5]
  unfold HoleRows
  rw [g00, g11, g22, g01, g02, g12, y40, y41, y42, y50, y51, y52]
  exact ⟨r0, r1, r4, r5⟩

/-- `Gm` quadratic form is positive definite. -/
theorem gm_quad {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (w0 w1 w2 : ℝ)
    (hw : ¬ (w0 = 0 ∧ w1 = 0 ∧ w2 = 0)) :
    0 < w0 * w0 * Gm x 0 0 + w1 * w1 * Gm x 1 1 + w2 * w2 * Gm x 2 2 +
      2 * w0 * w1 * Gm x 0 1 + 2 * w0 * w2 * Gm x 0 2 + 2 * w1 * w2 * Gm x 1 2 := by
  have hE := frameE_det_ne_of_fac F
  have hne : (![w0, w1, w2] : Fin 3 → ℝ) ≠ 0 := by
    intro h0; apply hw
    exact ⟨by simpa using congrFun h0 0, by simpa using congrFun h0 1, by simpa using congrFun h0 2⟩
  have := frameGram_quad x 1 0 2 6 hE _ hne
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this
  rw [frameGram_symm x 1 0 2 6 1 0, frameGram_symm x 1 0 2 6 2 0,
    frameGram_symm x 1 0 2 6 2 1] at this
  simp only [Gm, Matrix.of_apply]
  linarith

theorem mu_le_o3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : T24.CbarIn x)
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hR : HoleRows x) : mu126 x ≤ omega3 x := by
  obtain ⟨hA, hB, hM, hmu⟩ := v126_pos_of_ob1 F hO
  have hE := frameE_det_ne_of_fac F
  have T := Minimality.T24.M4.type24OfFac F
  have y40 : Yf x 4 0 = oblX0 x 4 := by simp [Yf, frameY_eq_obl hE 4]
  have y41 : Yf x 4 1 = oblX2 x 4 := by simp [Yf, frameY_eq_obl hE 4]
  have y42 : Yf x 4 2 = oblX6 x 4 := by simp [Yf, frameY_eq_obl hE 4]
  have y50 : Yf x 5 0 = oblX0 x 5 := by simp [Yf, frameY_eq_obl hE 5]
  have y51 : Yf x 5 1 = oblX2 x 5 := by simp [Yf, frameY_eq_obl hE 5]
  have y52 : Yf x 5 2 = oblX6 x 5 := by simp [Yf, frameY_eq_obl hE 5]
  have pb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have pf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hc : Yf x 4 2 = Yf x 4 1 * omega4 x + (1 - Yf x 4 0) := by
    rw [y40, y41, y42]; unfold omega4; field_simp; ring
  have he : Yf x 5 1 = Yf x 5 2 * omega5 x + (1 - Yf x 5 0) := by
    rw [y50, y51, y52]; unfold omega5; field_simp; ring
  have hg01 : Gm x 0 1 ≤ 0 := by simpa [Gm, frameGram] using hO.1
  have hg02 : Gm x 0 2 ≤ 0 := by simpa [Gm, frameGram] using hO.2.1
  have hg12 : Gm x 1 2 ≤ 0 := by simpa [Gm, frameGram] using hO.2.2
  have q100 := gm_quad F 1 0 0 (by norm_num)
  have q010 := gm_quad F 0 1 0 (by norm_num)
  have q001 := gm_quad F 0 0 1 (by norm_num)
  have hG00 : 0 < Gm x 0 0 := by linarith
  have hG11 : 0 < Gm x 1 1 := by linarith
  have hG22 : 0 < Gm x 2 2 := by linarith
  have hBm : 0 < Gm x 0 0 * Gm x 2 2 - (-Gm x 0 2) ^ 2 := by
    have q := gm_quad F (Gm x 2 2) 0 (-Gm x 0 2) (fun h => by linarith [h.1])
    have : 0 < Gm x 2 2 * (Gm x 0 0 * Gm x 2 2 - (-Gm x 0 2) ^ 2) := by nlinarith
    exact pos_of_mul_pos_right this hG22.le
  have hdet : 0 < Gm x 0 0 * (Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2) -
      (Gm x 2 2 * (-Gm x 0 1) ^ 2 + 2 * (-Gm x 1 2) * (-Gm x 0 1) * (-Gm x 0 2) +
        Gm x 1 1 * (-Gm x 0 2) ^ 2) := by
    have hM' : 0 < Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2 := hM
    have q := gm_quad F (Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2)
      (Gm x 1 2 * Gm x 0 2 - Gm x 0 1 * Gm x 2 2) (Gm x 0 1 * Gm x 1 2 - Gm x 1 1 * Gm x 0 2)
      (fun h => by linarith [h.1])
    have hid : (Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2) * (Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2) * Gm x 0 0 +
        (Gm x 1 2 * Gm x 0 2 - Gm x 0 1 * Gm x 2 2) * (Gm x 1 2 * Gm x 0 2 - Gm x 0 1 * Gm x 2 2) *
          Gm x 1 1 +
        (Gm x 0 1 * Gm x 1 2 - Gm x 1 1 * Gm x 0 2) * (Gm x 0 1 * Gm x 1 2 - Gm x 1 1 * Gm x 0 2) *
          Gm x 2 2 +
        2 * (Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2) * (Gm x 1 2 * Gm x 0 2 - Gm x 0 1 * Gm x 2 2) *
          Gm x 0 1 +
        2 * (Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2) * (Gm x 0 1 * Gm x 1 2 - Gm x 1 1 * Gm x 0 2) *
          Gm x 0 2 +
        2 * (Gm x 1 2 * Gm x 0 2 - Gm x 0 1 * Gm x 2 2) * (Gm x 0 1 * Gm x 1 2 - Gm x 1 1 * Gm x 0 2) *
          Gm x 1 2 =
        (Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2) *
          (Gm x 0 0 * (Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2) -
            (Gm x 2 2 * (-Gm x 0 1) ^ 2 + 2 * (-Gm x 1 2) * (-Gm x 0 1) * (-Gm x 0 2) +
              Gm x 1 1 * (-Gm x 0 2) ^ 2)) := by ring
    rw [hid] at q
    exact pos_of_mul_pos_right q hM'.le
  obtain ⟨r0, r1, r4, r5⟩ := hR
  have key := Minimality.Mu126O3.mu126_le_o3 (G00 := Gm x 0 0) (G11 := Gm x 1 1) (G22 := Gm x 2 2)
    (h01 := -Gm x 0 1) (h02 := -Gm x 0 2) (h12 := -Gm x 1 2) (o3 := omega3 x) (o4 := omega4 x)
    (o5 := omega5 x) (a := Yf x 4 0) (b := Yf x 4 1) (c := Yf x 4 2) (d := Yf x 5 0)
    (e := Yf x 5 1) (f := Yf x 5 2)
    (by linarith) (by linarith) (by linarith) hG00 hG11 hG22 hBm hdet hC.1 hC.2.1 hC.2.2.1
    (Minimality.ChainTails3.omega45_gt_one hC) (by rw [y41]; exact pb) (by rw [y52]; exact pf)
    ha hd hc he r0 r1 r4 r5
  unfold mu126
  rw [div_le_iff₀ hM]
  unfold A126 B126 M00_126
  nlinarith [key]

theorem h3_ge_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : OB1 x)
    (hmu : mu126 x ≤ omega3 x) : 1 ≤ h126 x 3 := by
  obtain ⟨hA, hB, hM, _⟩ := v126_pos_of_ob1 F hO
  have hE := frameE_det_ne_of_fac F
  have T := Minimality.T24.M4.type24OfFac F
  have y30 : Yf x 3 0 = oblX0 x 3 := by simp [Yf, frameY_eq_obl hE 3]
  have y31 : Yf x 3 1 = oblX2 x 3 := by simp [Yf, frameY_eq_obl hE 3]
  have y32 : Yf x 3 2 = oblX6 x 3 := by simp [Yf, frameY_eq_obl hE 3]
  have pp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hw : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  rw [h126_eq F hM.ne', y30, y31, y32]
  nlinarith [mul_le_mul_of_nonneg_left hmu pp.le]

/-! ### 4. Main reduction -/

theorem lc126_red {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hO : OB1 x) (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hC : T24.CbarIn x) (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hR : HoleRows x)
    (hF : LC126Fail x F) :
    let n2 := ⟪F.N 2, V126 x⟫; let n3 := ⟪F.N 3, V126 x⟫; let n4 := ⟪F.N 4, V126 x⟫
    let n6 := ⟪F.N 6, V126 x⟫; let n8 := ⟪F.N 8, V126 x⟫
    (1 < h126 x 4 ∧ 1 < h126 x 5) ∨ R13 n2 n3 n4 n6 n8 (h126 x 5) ∨
      R14 n2 n3 n4 n6 n8 (h126 x 4) ∨ R15 n2 n3 n4 n6 n8 (h126 x 4) ∨
      R16 n2 n3 n4 n6 n8 (h126 x 5) := by
  intro n2 n3 n4 n6 n8
  have H : Facts (Yf x) s t := facts_of_fac F hs ht hx3
  obtain ⟨hA, hB, hM, hmu⟩ := v126_pos_of_ob1 F hO
  have h02 := h126_260 F hM.ne'
  have hL := h126_L F hM.ne' hx3
  have h31 := h3_ge_one F hO (mu_le_o3 F hO hC ha hd hR)
  have e4 := h126_eq F hM.ne' 4
  have e5 := h126_eq F hM.ne' 5
  have p41 := H.p41; have p42 := H.p42; have p51 := H.p51; have p52 := H.p52
  have h40 : h126 x 0 < h126 x 4 := by
    rw [h02.2.2, e4]; nlinarith [mul_nonneg hmu (sub_nonneg.2 ha)]
  have h50 : h126 x 0 < h126 x 5 := by
    rw [h02.2.2, e5]; nlinarith [mul_nonneg hmu (sub_nonneg.2 hd)]
  have hL' : h126 x 3 - h126 x 0 = s * (h126 x 4 - h126 x 0) + t * (h126 x 5 - h126 x 0) := by
    rw [h02.2.2]; rw [h02.1] at hL; linear_combination hL
  have hst : 1 < s + t := by linarith [H.hst]
  exact lcf_core hs ht hst h02.2.1 (by rw [h02.2.2]; linarith) h31 h40 h50 hL'
    (no7 F H hA hB ha hd) (lcf_of_fail hF)

/-! ### 5. `LC126Tie`: ties with `h0` are impossible for `a, d ≤ 1` -/

/-- What remains of `LC126Tie` once ties with `h126 x 0` are excluded. -/
def TieRes (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 2, V126 x⟫ = 0 ∨ ⟪F.N 3, V126 x⟫ = 0 ∨ ⟪F.N 4, V126 x⟫ = 0 ∨
  ⟪F.N 6, V126 x⟫ = 0 ∨ ⟪F.N 8, V126 x⟫ = 0 ∨
  h126 x 3 = 1 ∨ h126 x 4 = 1 ∨ h126 x 5 = 1 ∨
  h126 x 3 = h126 x 4 ∨ h126 x 3 = h126 x 5 ∨ h126 x 4 = h126 x 5

theorem tie_red {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hO : OB1 x) (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hT : LC126Tie x F) : TieRes x F := by
  have H : Facts (Yf x) s t := facts_of_fac F hs ht hx3
  obtain ⟨hA, hB, hM, hmu⟩ := v126_pos_of_ob1 F hO
  have h02 := h126_260 F hM.ne'
  have hL := h126_L F hM.ne' hx3
  have e4 := h126_eq F hM.ne' 4
  have e5 := h126_eq F hM.ne' 5
  have p41 := H.p41; have p42 := H.p42; have p51 := H.p51; have p52 := H.p52
  have h40 : h126 x 0 < h126 x 4 := by
    rw [h02.2.2, e4]; nlinarith [mul_nonneg hmu (sub_nonneg.2 ha)]
  have h50 : h126 x 0 < h126 x 5 := by
    rw [h02.2.2, e5]; nlinarith [mul_nonneg hmu (sub_nonneg.2 hd)]
  have hL' : h126 x 3 - h126 x 0 = s * (h126 x 4 - h126 x 0) + t * (h126 x 5 - h126 x 0) := by
    rw [h02.2.2]; rw [h02.1] at hL; linear_combination hL
  have h30 : h126 x 0 < h126 x 3 := by
    nlinarith [mul_pos hs (sub_pos.2 h40), mul_pos ht (sub_pos.2 h50)]
  have h60 : h126 x 0 < h126 x 6 := by rw [h02.2.1, h02.2.2]; linarith
  unfold LC126Tie at hT
  unfold TieRes
  rcases hT with h | h | h | h | h | ⟨i, hi, j, hj, hij, he⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rw [h02.2.1] at h60
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl hij
        | (exfalso; rw [h02.2.1] at he; linarith)
        | (exfalso; linarith)
        | (rw [h02.2.1] at he; simp only [he, true_or, or_true])
        | (simp only [he, true_or, or_true])

end Minimality.LC126Red
