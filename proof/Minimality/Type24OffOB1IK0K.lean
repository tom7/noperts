module

public import Minimality.Type24OffOB1IK0J

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the `d62`-split of the K0 tie (job K0CARBON, refereed from Carbon's A96)

nopert229 notes/RESMAP-OFFOB1.md section K0CARBON.

On `kJ = 0 ∩ S3` the edge `4 5` is parallel to `d = x 6 - x 2` (`e40_par`: `x 5 - x 4 = -δ d`, `δ > 0`).  Heights
along `d` are `zK v = ⟪x v - x 0, d⟫`, and `wK = zK 4 • (x 5 - x 0) - zK 5 • (x 4 - x 0)` is the direction of the
plane `0345` orthogonal to `d` (`⟪wK, d⟫ = 0`, `⟪N 3, wK⟫ = 0`; `⟪p, wK⟫ = δ (|d|² ⟪p, x 4 - x 0⟫ - zK 4 ⟪p, d⟫)`).
Along `wK`: `2 = 6`, `4 = 5`, `0 < 4 < 3` (strict Cauchy–Schwarz, `236` separates `x 4 - x 0` from `d`).
The split on `sgn zK 5` and `sgn (⟪x 2, wK⟫ - ⟪x 4, wK⟫)`:
* `zK 5 > 0`: view `(x 2 - x 6, x 2 - x 1, x 1 - x 0)`, rim `1 6 3 5 0` (`k0k1`; no class letter, only `g ≤ 0`);
* `zK 5 ≤ 0`, `4 < 2` along `wK`: view `(wK, x 6 - x 2, x 0 - x 1)`, rim `0 5 2 6 4` (`k0k2`);
* `zK 5 ≤ 0`, `2 < 4` along `wK`, `a4 > 1`: view `(wK, x 6 - x 2, x 1 - x 0)`, rim `4 3 5 2 6` (`k0k3`);
  `a4 = 1` is excluded there on the R1b-A4 class (`k0k_a1`).
Branches 2 and 3 use `0 < zK 4`, `235` not down and `346` up along `x 5 - x 0`; on class `R1b` with `346` up
along `x 2 - x 1` these are derived (`k0k_z4`, `k0k_f8`).  What is left of R1b-A4 is the codim-1 tie
`zK 5 ≤ 0`, `⟪x 2, wK⟫ = ⟪x 4, wK⟫` (`K0K0Res`; Carbon's Edge-Plane certificate EP4 there is not formalized).
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IK0K
open Minimality.LexCell Minimality.T24.ViewGen

/-! ### Heights along `d = x 6 - x 2` and the direction `wK` -/

/-- Height along `d = x 6 - x 2`, based at `x 0`. -/
noncomputable def zK (x : Fin 7 → ℝ³) (v : Fin 7) : ℝ := ⟪x v - x 0, x 6 - x 2⟫

/-- The direction of `0345` orthogonal to `d = x 6 - x 2`. -/
noncomputable def wK (x : Fin 7 → ℝ³) : ℝ³ := zK x 4 • (x 5 - x 0) - zK x 5 • (x 4 - x 0)

theorem wK_inner (x : Fin 7 → ℝ³) (p : ℝ³) :
    ⟪p, wK x⟫ = zK x 4 * ⟪p, x 5 - x 0⟫ - zK x 5 * ⟪p, x 4 - x 0⟫ := by
  simp only [wK, inner_sub_right, real_inner_smul_right]

/-- `x 5 - x 4 = -δ d` in inner-product form, `δ = b5 - b4` (`e40_par`). -/
theorem k0k_par (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) (p : ℝ³) :
    ⟪p, x 5 - x 0⟫ = ⟪p, x 4 - x 0⟫ - (oblX2 x 5 - oblX2 x 4) * ⟪p, x 6 - x 2⟫ := by
  have h := e40_par F hkJ hS3 h4 p
  simp only [inner_sub_right, real_inner_comm p] at h ⊢
  linarith

/-- `zK 5 = zK 4 - δ |d|²`. -/
theorem k0k_z45 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) :
    zK x 5 = zK x 4 - (oblX2 x 5 - oblX2 x 4) * ⟪x 6 - x 2, x 6 - x 2⟫ := by
  have h := k0k_par F hkJ hS3 h4 (x 6 - x 2)
  simp only [zK, real_inner_comm (x 6 - x 2)] at h ⊢
  linarith

theorem k0k_D (F : S0xFac 9 s0x_S24 x) : 0 < ⟪x 6 - x 2, x 6 - x 2⟫ :=
  real_inner_self_pos.mpr (sub_ne_zero.mpr fun h => absurd ((M4.type24OfFac F).inj h) (by decide))

/-- **Projection form of `wK`**: `⟪p, wK⟫ = δ (|d|² ⟪p, x 4 - x 0⟫ - zK 4 ⟪p, d⟫)`. -/
theorem k0k_proj (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) (p : ℝ³) :
    ⟪p, wK x⟫ = (oblX2 x 5 - oblX2 x 4) *
      (⟪x 6 - x 2, x 6 - x 2⟫ * ⟪p, x 4 - x 0⟫ - zK x 4 * ⟪p, x 6 - x 2⟫) := by
  rw [wK_inner, k0k_par F hkJ hS3 h4 p, k0k_z45 F hkJ hS3 h4]
  ring

/-- Along `wK`: `2 = 6`. -/
theorem k0k_c26 (x : Fin 7 → ℝ³) : ⟪x 2, wK x⟫ = ⟪x 6, wK x⟫ := by
  have h := wK_inner x (x 6 - x 2)
  simp only [zK, real_inner_comm (x 6 - x 2)] at h
  rw [inner_sub_left] at h
  linarith [show zK x 4 * ⟪x 5 - x 0, x 6 - x 2⟫ - zK x 5 * ⟪x 4 - x 0, x 6 - x 2⟫ = 0 by simp only [zK]; ring]

/-- Along `wK`: `4 = 5`. -/
theorem k0k_c45 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) : ⟪x 4, wK x⟫ = ⟪x 5, wK x⟫ := by
  have h := e40_par F hkJ hS3 h4 (wK x)
  rw [k0k_c26 x] at h
  linarith

/-- Along `wK`: `0 < 4` (strict Cauchy–Schwarz; `236` separates `x 4 - x 0` from `d`). -/
theorem k0k_c04 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) {s t : ℝ} (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) : ⟪x 0, wK x⟫ < ⟪x 4, wK x⟫ := by
  have hδ := e40_mu F hkJ hS3 h4 hbr
  have hD := k0k_D F
  set u := x 4 - x 0
  set d := x 6 - x 2
  set q : ℝ³ := ⟪d, d⟫ • u - ⟪u, d⟫ • d
  have hq7 : ⟪F.N 7, q⟫ = ⟪d, d⟫ * ⟪F.N 7, u⟫ := by
    have h0 : ⟪F.N 7, d⟫ = 0 := by
      rw [F.inner_sub, F.zero 7 6 (by decide), F.zero 7 2 (by decide), sub_self]
    simp only [q, inner_sub_right, real_inner_smul_right, h0, mul_zero, sub_zero]
  have hq : q ≠ 0 := by
    intro h0
    have h7 := e40_f7 F hkJ hS3 h4 hst hdec
    rw [h0, inner_zero_right] at hq7
    nlinarith
  have hqq : 0 < ⟪q, q⟫ := real_inner_self_pos.mpr hq
  have eqq : ⟪q, q⟫ = ⟪d, d⟫ * (⟪d, d⟫ * ⟪u, u⟫ - ⟪u, d⟫ * ⟪u, d⟫) := by
    simp only [q, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u d]
    ring
  have hcs : 0 < ⟪d, d⟫ * ⟪u, u⟫ - ⟪u, d⟫ * ⟪u, d⟫ := by
    rw [eqq] at hqq
    exact pos_of_mul_pos_right hqq hD.le
  have hp := k0k_proj F hkJ hS3 h4 u
  have e : ⟪x 4, wK x⟫ - ⟪x 0, wK x⟫ = ⟪u, wK x⟫ := (inner_sub_left _ _ _).symm
  rw [hp] at e
  have : zK x 4 = ⟪u, d⟫ := rfl
  rw [this] at e
  nlinarith [mul_pos hδ hcs]

/-- Along `wK`: `4 < 3`. -/
theorem k0k_c43 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) {s t : ℝ} (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) : ⟪x 4, wK x⟫ < ⟪x 3, wK x⟫ := by
  have h04 := k0k_c04 F hkJ hS3 h4 hst hdec hbr
  have h45 := k0k_c45 F hkJ hS3 h4
  have hd := congrArg (fun v => ⟪v, wK x⟫) hdec
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at hd
  rw [← h45] at hd
  nlinarith [mul_pos (by linarith : (0 : ℝ) < s + t - 1) (by linarith : (0 : ℝ) < ⟪x 4, wK x⟫ - ⟪x 0, wK x⟫)]

/-! ### Facet signs -/

/-- A facet through `2` and `6` along `wK`: `(zK 4 - zK 5) ⟪N t, x 4 - x 0⟫`. -/
theorem k0k_f26w (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) {t : Fin 9} (h2 : 2 ∈ s0x_S24 t)
    (h6 : 6 ∈ s0x_S24 t) : ⟪F.N t, wK x⟫ = (zK x 4 - zK x 5) * ⟪F.N t, x 4 - x 0⟫ := by
  rw [wK_inner, k0j_f26 F hkJ hS3 h4 h2 h6]; ring

/-- The facet signs along `wK` for `zK 5 ≤ 0 < zK 4`: `012`, `016`, `046` down, `0345` level, `235`, `236`, `346` up
(given `235` not down along `x 4 - x 0` and `346` up along `x 5 - x 0`). -/
theorem k0k_fw (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) {s t : ℝ} (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hz4 : 0 < zK x 4) (hz5 : zK x 5 ≤ 0)
    (h6 : 0 ≤ ⟪F.N 6, x 4 - x 0⟫) (h8 : 0 < ⟪F.N 8, x 5 - x 0⟫) :
    ⟪F.N 0, wK x⟫ < 0 ∧ ⟪F.N 1, wK x⟫ < 0 ∧ ⟪F.N 4, wK x⟫ < 0 ∧ 0 < ⟪F.N 6, wK x⟫ ∧ 0 < ⟪F.N 7, wK x⟫ ∧
      0 < ⟪F.N 8, wK x⟫ ∧ ⟪F.N 3, wK x⟫ = 0 := by
  have hz45 : 0 < zK x 4 - zK x 5 := by linarith
  have w : ∀ t : Fin 9, ⟪F.N t, wK x⟫ = zK x 4 * (F.f t (x 5) - F.f t (x 0)) -
      zK x 5 * (F.f t (x 4) - F.f t (x 0)) := fun t => by rw [wK_inner, F.inner_sub, F.inner_sub]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w, F.zero 0 0 (by decide)]
    nlinarith [F.neg 0 5 (by decide), F.neg 0 4 (by decide)]
  · rw [w, F.zero 1 0 (by decide)]
    nlinarith [F.neg 1 5 (by decide), F.neg 1 4 (by decide)]
  · rw [w, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]
    nlinarith [F.neg 4 5 (by decide)]
  · rw [F.inner_sub] at h6
    rw [w, F.zero 6 5 (by decide)]
    nlinarith [F.neg 6 0 (by decide)]
  · rw [k0k_f26w F hkJ hS3 h4 (by decide) (by decide)]
    exact mul_pos hz45 (e40_f7 F hkJ hS3 h4 hst hdec)
  · rw [F.inner_sub] at h8
    rw [w, F.zero 8 4 (by decide)]
    nlinarith [F.neg 8 0 (by decide)]
  · rw [w, F.zero 3 0 (by decide), F.zero 3 4 (by decide), F.zero 3 5 (by decide)]; ring

/-- `0345` is level along `d` (`S3`). -/
theorem k0k_f3d (F : S0xFac 9 s0x_S24 x) (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) : ⟪F.N 3, x 6 - x 2⟫ = 0 := by
  rw [F.inner_sub, hS3, sub_self]

/-! ### The views -/

def levK1 : Fin 3 → Lev := ![.pair 2 6, .pair 2 1, .pair 1 0]
def levK2 : Fin 3 → Lev := ![.free, .pair 6 2, .pair 0 1]
def levK3 : Fin 3 → Lev := ![.free, .pair 6 2, .pair 1 0]

def rimK1 : ZMod 5 → Fin 7 := ![1, 6, 3, 5, 0]
def rimK2 : ZMod 5 → Fin 7 := ![0, 5, 2, 6, 4]
def rimK3 : ZMod 5 → Fin 7 := ![4, 3, 5, 2, 6]

theorem k1_ok : viewOK levK1 rimK1 {0, 2, 5, 6, 7} {1, 3, 4, 8} [] [] [(3, false)]
    [[(0, 1)], [(5, 0)], [(3, 5)]] = true := by
  decide

theorem k2_ok : viewOK levK2 rimK2 {3, 6, 7, 8} {0, 1, 2, 4, 5}
    [(0, 0, .neg), (1, 0, .neg), (4, 0, .neg), (6, 0, .pos), (7, 0, .pos), (8, 0, .pos), (3, 0, .zero),
      (3, 1, .zero)] [] [(2, false), (5, false)] [[(0, 5)], [(5, 4)], [(4, 2)], [(2, 6)]] = true := by
  decide

theorem k3_ok : viewOK levK3 rimK3 {6, 7, 8} {0, 1, 2, 3, 4, 5}
    [(0, 0, .neg), (1, 0, .neg), (4, 0, .neg), (5, 0, .neg), (6, 0, .pos), (7, 0, .pos), (8, 0, .pos),
      (3, 0, .zero), (3, 1, .zero)] [] [(2, false)] [[(2, 6)], [(6, 5)], [(5, 4)], [(4, 3)]] = true := by
  decide

/-- Negative control: view 1 without "`5` below `0`" fails. -/
example : viewOK levK1 rimK1 {0, 2, 5, 6, 7} {1, 3, 4, 8} [] [] [(3, false)]
    [[(0, 1)], [(3, 5)]] = false := by
  decide

/-- Negative control: view 2 without "`4` below `2`" (the branch letter) fails. -/
example : viewOK levK2 rimK2 {3, 6, 7, 8} {0, 1, 2, 4, 5}
    [(0, 0, .neg), (1, 0, .neg), (4, 0, .neg), (6, 0, .pos), (7, 0, .pos), (8, 0, .pos), (3, 0, .zero),
      (3, 1, .zero)] [] [(2, false), (5, false)] [[(0, 5)], [(5, 4)], [(2, 6)]] = false := by
  decide

/-- Negative control: view 3 without the `126` fact (`a4 > 1`) fails. -/
example : viewOK levK3 rimK3 {6, 7, 8} {0, 1, 2, 3, 4, 5}
    [(0, 0, .neg), (1, 0, .neg), (4, 0, .neg), (6, 0, .pos), (7, 0, .pos), (8, 0, .pos),
      (3, 0, .zero), (3, 1, .zero)] [] [(2, false)] [[(2, 6)], [(6, 5)], [(5, 4)], [(4, 3)]] = false := by
  decide

theorem lexLt3_of_eq_lt {p q : ℝ × ℝ × ℝ} (h1 : p.1 = q.1) (h2 : p.2.1 < q.2.1) : LexLt3 p q :=
  Or.inr ⟨by linarith, Or.inl (by linarith)⟩

/-- **Branch 1** (`zK 5 > 0`): the view `(x 2 - x 6, x 2 - x 1, x 1 - x 0)`, rim `1 6 3 5 0`.  No class letter; the
tie and `g ≤ 0` put `0` below `1`; `6` needs no letter. -/
theorem lexAny_of_k0k1 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) {s t : ℝ} (hs : 0 < s) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0)
    (hg : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0) (hz5 : 0 < zK x 5) : Gen.LexAny F := by
  have T := M4.type24OfFac F
  have hδ := e40_mu F hkJ hS3 h4 hbr
  have hD := k0k_D F
  have hz45 := k0k_z45 F hkJ hS3 h4
  -- `zK 3 > zK 5`
  have hd := congrArg (fun v => ⟪v, x 6 - x 2⟫) hdec
  simp only [inner_add_left, real_inner_smul_left] at hd
  have hz3 : zK x 5 < zK x 3 := by
    simp only [zK] at hz5 hz45 ⊢
    nlinarith [mul_pos hs (by nlinarith [mul_pos hδ hD] : (0 : ℝ) < ⟪x 4 - x 0, x 6 - x 2⟫ - ⟪x 5 - x 0, x 6 - x 2⟫),
      mul_pos (by linarith : (0 : ℝ) < s + t - 1) hz5]
  -- the facet `0345`
  have f3 : FacLex F levK1 (fun _ => 0) 3 false := by
    have hle := s3_f3_le F hS3 h4
    have n1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
    show LexPos3 (-⟪F.N 3, x 2 - x 6⟫) (-⟪F.N 3, x 2 - x 1⟫) (-⟪F.N 3, x 1 - x 0⟫)
    rw [F.inner_sub, F.inner_sub, F.inner_sub, hS3, F.zero 3 0 (by decide)]
    rcases hle.lt_or_eq with h | h
    · exact Or.inr ⟨by ring, Or.inl (by linarith)⟩
    · exact Or.inr ⟨by ring, Or.inr ⟨by linarith, by linarith⟩⟩
  -- the rim letters
  have hm : ∀ a b : Fin 7, ⟪x a, x 2 - x 6⟫ - ⟪x b, x 2 - x 6⟫ = zK x b - zK x a := fun a b => by
    simp only [zK, inner_sub_left, inner_sub_right]; ring
  have l01 : LexLt3 (lexZ F levK1 (fun _ => 0) 0) (lexZ F levK1 (fun _ => 0) 1) := by
    show LexPos3 (⟪x 1, x 2 - x 6⟫ - ⟪x 0, x 2 - x 6⟫) (⟪x 1, x 2 - x 1⟫ - ⟪x 0, x 2 - x 1⟫)
      (⟪x 1, x 1 - x 0⟫ - ⟪x 0, x 1 - x 0⟫)
    have a0 : ⟪x 1, x 2 - x 6⟫ - ⟪x 0, x 2 - x 6⟫ = -⟪x 0 - x 1, x 2 - x 6⟫ := by rw [inner_sub_left]; ring
    have a1 : ⟪x 1, x 2 - x 1⟫ - ⟪x 0, x 2 - x 1⟫ = -⟪x 0 - x 1, x 2 - x 1⟫ := by rw [inner_sub_left]; ring
    have a2 : ⟪x 1, x 1 - x 0⟫ - ⟪x 0, x 1 - x 0⟫ = ⟪x 1 - x 0, x 1 - x 0⟫ := by rw [inner_sub_left]
    have hG : 0 < ⟪x 1 - x 0, x 1 - x 0⟫ :=
      real_inner_self_pos.mpr (sub_ne_zero.mpr fun h => absurd (T.inj h) (by decide))
    rw [a0, a1, a2, h01]
    rcases hg.lt_or_eq with h | h
    · exact Or.inr ⟨by ring, Or.inl (by linarith)⟩
    · exact Or.inr ⟨by ring, Or.inr ⟨by linarith, hG⟩⟩
  have l50 : LexLt3 (lexZ F levK1 (fun _ => 0) 5) (lexZ F levK1 (fun _ => 0) 0) := by
    apply lexLt3_of_lt; show ⟪x 5, x 2 - x 6⟫ < ⟪x 0, x 2 - x 6⟫
    have := hm 5 0; simp only [zK, sub_self, inner_zero_left] at this hz5; linarith
  have l35 : LexLt3 (lexZ F levK1 (fun _ => 0) 3) (lexZ F levK1 (fun _ => 0) 5) := by
    apply lexLt3_of_lt; show ⟪x 3, x 2 - x 6⟫ < ⟪x 5, x 2 - x 6⟫
    have := hm 3 5; linarith
  exact lexAny_of_view F levK1 (fun _ => 0) rimK1 {0, 2, 5, 6, 7} {1, 3, 4, 8} [] trivial [] trivial
    [(3, false)] f3 [[(0, 1)], [(5, 0)], [(3, 5)]] ⟨l01, l50, l35⟩ k1_ok

/-- The `wK` rim letters common to branches 2 and 3. -/
theorem k0k_rimw (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) :
    ⟪x 5, x 6 - x 2⟫ < ⟪x 4, x 6 - x 2⟫ ∧ ⟪x 2, x 6 - x 2⟫ < ⟪x 6, x 6 - x 2⟫ := by
  have hδ := e40_mu F hkJ hS3 h4 hbr
  have hD := k0k_D F
  have h := e40_par F hkJ hS3 h4 (x 6 - x 2)
  have e : ⟪x 6, x 6 - x 2⟫ - ⟪x 2, x 6 - x 2⟫ = ⟪x 6 - x 2, x 6 - x 2⟫ := (inner_sub_left _ _ _).symm
  constructor <;> nlinarith [mul_pos hδ hD]

/-- **Branch 2** (`zK 5 ≤ 0`, `4 < 2` along `wK`): the view `(wK, x 6 - x 2, x 0 - x 1)`, rim `0 5 2 6 4`. -/
theorem lexAny_of_k0k2 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) {s t : ℝ} (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hz4 : 0 < zK x 4) (hz5 : zK x 5 ≤ 0)
    (h6 : 0 ≤ ⟪F.N 6, x 4 - x 0⟫) (h8 : 0 < ⟪F.N 8, x 5 - x 0⟫) (h42 : ⟪x 4, wK x⟫ < ⟪x 2, wK x⟫) :
    Gen.LexAny F := by
  obtain ⟨f0, f1, f4, f6, f7, f8, f3⟩ := k0k_fw F hkJ hS3 h4 hst hdec hz4 hz5 h6 h8
  have f3d := k0k_f3d F hS3
  have hz45 : 0 < zK x 4 - zK x 5 := by linarith
  have l2 : FacLex F levK2 ![wK x, 0, 0] 2 false := by
    show LexPos3 (-⟪F.N 2, wK x⟫) (-⟪F.N 2, x 6 - x 2⟫) (-⟪F.N 2, x 0 - x 1⟫)
    have w : ⟪F.N 2, wK x⟫ = -zK x 5 * F.f 2 (x 4) := by
      rw [wK_inner, F.inner_sub, F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring
    have n4 := F.neg 2 4 (by decide)
    have n6 := F.neg 2 6 (by decide)
    rw [w, F.inner_sub, F.zero 2 2 (by decide)]
    rcases hz5.lt_or_eq with h | h
    · exact Or.inl (by nlinarith)
    · rw [h]; exact Or.inr ⟨by ring, Or.inl (by linarith)⟩
  have l5 : FacLex F levK2 ![wK x, 0, 0] 5 false := by
    show LexPos3 (-⟪F.N 5, wK x⟫) (-⟪F.N 5, x 6 - x 2⟫) (-⟪F.N 5, x 0 - x 1⟫)
    rw [k0k_f26w F hkJ hS3 h4 (by decide) (by decide), e40_f5 F, F.inner_sub, F.inner_sub,
      F.zero 5 6 (by decide), F.zero 5 2 (by decide), F.zero 5 1 (by decide)]
    have n0 := F.neg 5 0 (by decide)
    rcases h4.lt_or_eq with h | h
    · exact Or.inl (by nlinarith [mul_pos hz45 (by linarith : (0 : ℝ) < oblX0 x 4 - 1)])
    · rw [← h]; exact Or.inr ⟨by ring, Or.inr ⟨by ring, by linarith⟩⟩
  obtain ⟨r54, r26⟩ := k0k_rimw F hkJ hS3 h4 hbr
  have h04 := k0k_c04 F hkJ hS3 h4 hst hdec hbr
  have h45 := k0k_c45 F hkJ hS3 h4
  have h26 := k0k_c26 x
  exact lexAny_of_view F levK2 ![wK x, 0, 0] rimK2 {3, 6, 7, 8} {0, 1, 2, 4, 5}
    [(0, 0, .neg), (1, 0, .neg), (4, 0, .neg), (6, 0, .pos), (7, 0, .pos), (8, 0, .pos), (3, 0, .zero),
      (3, 1, .zero)] ⟨f0, f1, f4, f6, f7, f8, f3, f3d⟩ [] trivial [(2, false), (5, false)] ⟨l2, l5⟩
    [[(0, 5)], [(5, 4)], [(4, 2)], [(2, 6)]] ⟨lexLt3_of_lt (by show ⟪x 0, wK x⟫ < ⟪x 5, wK x⟫; linarith),
      lexLt3_of_eq_lt (by show ⟪x 5, wK x⟫ = ⟪x 4, wK x⟫; linarith) r54,
      lexLt3_of_lt (by show ⟪x 4, wK x⟫ < ⟪x 2, wK x⟫; linarith),
      lexLt3_of_eq_lt (by show ⟪x 2, wK x⟫ = ⟪x 6, wK x⟫; linarith) r26⟩ k2_ok

/-- **Branch 3** (`zK 5 ≤ 0`, `2 < 4` along `wK`, `a4 > 1`): the view `(wK, x 6 - x 2, x 1 - x 0)`, rim
`4 3 5 2 6`. -/
theorem lexAny_of_k0k3 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (hA : 1 < oblX0 x 4) {s t : ℝ} (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hz4 : 0 < zK x 4) (hz5 : zK x 5 ≤ 0)
    (h6 : 0 ≤ ⟪F.N 6, x 4 - x 0⟫) (h8 : 0 < ⟪F.N 8, x 5 - x 0⟫) (h24 : ⟪x 2, wK x⟫ < ⟪x 4, wK x⟫) :
    Gen.LexAny F := by
  have h4 := hA.le
  obtain ⟨f0, f1, f4, f6, f7, f8, f3⟩ := k0k_fw F hkJ hS3 h4 hst hdec hz4 hz5 h6 h8
  have f3d := k0k_f3d F hS3
  have hz45 : 0 < zK x 4 - zK x 5 := by linarith
  have f5 : ⟪F.N 5, wK x⟫ < 0 := by
    rw [k0k_f26w F hkJ hS3 h4 (by decide) (by decide)]
    exact mul_neg_of_pos_of_neg hz45 (e40_f5neg F hA)
  have l2 : FacLex F levK3 ![wK x, 0, 0] 2 false := by
    show LexPos3 (-⟪F.N 2, wK x⟫) (-⟪F.N 2, x 6 - x 2⟫) (-⟪F.N 2, x 1 - x 0⟫)
    have w : ⟪F.N 2, wK x⟫ = -zK x 5 * F.f 2 (x 4) := by
      rw [wK_inner, F.inner_sub, F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring
    have n4 := F.neg 2 4 (by decide)
    have n6 := F.neg 2 6 (by decide)
    rw [w, F.inner_sub, F.zero 2 2 (by decide)]
    rcases hz5.lt_or_eq with h | h
    · exact Or.inl (by nlinarith)
    · rw [h]; exact Or.inr ⟨by ring, Or.inl (by linarith)⟩
  obtain ⟨r54, r26⟩ := k0k_rimw F hkJ hS3 h4 hbr
  have h43 := k0k_c43 F hkJ hS3 h4 hst hdec hbr
  have h45 := k0k_c45 F hkJ hS3 h4
  have h26 := k0k_c26 x
  exact lexAny_of_view F levK3 ![wK x, 0, 0] rimK3 {6, 7, 8} {0, 1, 2, 3, 4, 5}
    [(0, 0, .neg), (1, 0, .neg), (4, 0, .neg), (5, 0, .neg), (6, 0, .pos), (7, 0, .pos), (8, 0, .pos),
      (3, 0, .zero), (3, 1, .zero)] ⟨f0, f1, f4, f5, f6, f7, f8, f3, f3d⟩ [] trivial [(2, false)] l2
    [[(2, 6)], [(6, 5)], [(5, 4)], [(4, 3)]] ⟨lexLt3_of_eq_lt (by show ⟪x 2, wK x⟫ = ⟪x 6, wK x⟫; linarith) r26,
      lexLt3_of_lt (by show ⟪x 6, wK x⟫ < ⟪x 5, wK x⟫; linarith),
      lexLt3_of_eq_lt (by show ⟪x 5, wK x⟫ = ⟪x 4, wK x⟫; linarith) r54,
      lexLt3_of_lt (by show ⟪x 4, wK x⟫ < ⟪x 3, wK x⟫; linarith)⟩ k3_ok

/-! ### The class letters on `R1b` -/

/-- On class `R1b`, `4` is above `5` along `x 4 - x 0`, so `zK 4 > 0` (parallelism). -/
theorem k0k_z4 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hR : K0R1b F) : 0 < zK x 4 := by
  have hδ := e40_mu F hkJ hS3 h4 hbr
  have hp := e40_par F hkJ hS3 h4 (x 4 - x 0)
  have e : zK x 4 = ⟪x 6, x 4 - x 0⟫ - ⟪x 2, x 4 - x 0⟫ := by
    simp only [zK, real_inner_comm (x 4 - x 0), inner_sub_left, inner_sub_right]
  obtain ⟨-, -, -, h54, -, -⟩ := hR
  simp only [ps40] at h54
  nlinarith

/-- On class `R1b`, `δ = b5 - b4 < 1` (`2 < 5 < 4 < 6` along `x 4 - x 0` telescopes). -/
theorem k0k_d1 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hR : K0R1b F) : oblX2 x 5 - oblX2 x 4 < 1 := by
  have hz4 := k0k_z4 F hkJ hS3 h4 hbr hR
  have hp := e40_par F hkJ hS3 h4 (x 4 - x 0)
  have e : zK x 4 = ⟪x 6, x 4 - x 0⟫ - ⟪x 2, x 4 - x 0⟫ := by
    simp only [zK, real_inner_comm (x 4 - x 0), inner_sub_left, inner_sub_right]
  obtain ⟨-, -, h25, -, h46, -⟩ := hR
  simp only [ps40] at h25 h46
  by_contra h; push Not at h
  nlinarith [mul_le_mul_of_nonneg_right h hz4.le]

/-- **On class `R1b`, `346` up along `x 2 - x 1` puts it up along `x 5 - x 0`**:
`a4 (f(x 5) - f(x 0)) = (a4 δ + b4) (f(x 2) - f(x 1)) - f(x 1) ((a4 - 1)(1 - δ) + c5)` with `0 < δ < 1`. -/
theorem k0k_f8 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hR : K0R1b F)
    (hA8 : 0 < ⟪F.N 8, x 2 - x 1⟫) : 0 < ⟪F.N 8, x 5 - x 0⟫ := by
  have T := M4.type24OfFac F
  have hA := k0_a45_of_s3 F hkJ hS3 h4
  have hσ := e40_sig F hkJ hS3 h4
  have hδ := e40_mu F hkJ hS3 h4 hbr
  have hd1 := k0k_d1 F hkJ hS3 h4 hbr hR
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have e4 := M4.fac_eval F 8 4
  have e5 := M4.fac_eval F 8 5
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  rw [F.zero 8 6 (by decide)] at e5
  rw [F.inner_sub] at hA8 ⊢
  have n1 := F.neg 8 1 (by decide)
  set a := oblX0 x 4
  have key : a * (F.f 8 (x 5) - F.f 8 (x 0)) = (a * (oblX2 x 5 - oblX2 x 4) + oblX2 x 4) *
      (F.f 8 (x 2) - F.f 8 (x 1)) - F.f 8 (x 1) * ((a - 1) * (1 - (oblX2 x 5 - oblX2 x 4)) + oblX6 x 5) := by
    rw [← hA] at e5
    linear_combination a * e5 - (a - 1) * e4 - (a - 1) * F.f 8 (x 1) * hσ
  have p1 : 0 < (a * (oblX2 x 5 - oblX2 x 4) + oblX2 x 4) * (F.f 8 (x 2) - F.f 8 (x 1)) :=
    mul_pos (by nlinarith) (by linarith)
  have p2 : 0 < -F.f 8 (x 1) * ((a - 1) * (1 - (oblX2 x 5 - oblX2 x 4)) + oblX6 x 5) :=
    mul_pos (by linarith) (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a - 1) (by linarith :
      (0 : ℝ) ≤ 1 - (oblX2 x 5 - oblX2 x 4))])
  have : 0 < a * (F.f 8 (x 5) - F.f 8 (x 0)) := by rw [key]; linarith
  exact pos_of_mul_pos_right this (by linarith)

/-- **At `a4 = 1` branch 3 is empty on R1b-A4**: `zK 5 ≤ 0`, `4 ≤ 6` along `x 2 - x 1` and `235` / `4 < 6`
along `x 4 - x 0` force `4 < 2` along `wK` (Carbon A96 Lemma 2.1(4); `x 4 - x 0 = S e2 + c4 d` at `a4 = 1`). -/
theorem k0k_a1 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (ha : oblX0 x 4 = 1)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hR : K0R1b F) (hz5 : zK x 5 ≤ 0)
    (hv : ⟪x 4, x 2 - x 1⟫ ≤ ⟪x 6, x 2 - x 1⟫) : ⟪x 4, wK x⟫ < ⟪x 2, wK x⟫ := by
  have T := M4.type24OfFac F
  have h4 : 1 ≤ oblX0 x 4 := ha.ge
  have hA := k0_a45_of_s3 F hkJ hS3 h4
  have hσ := e40_sig F hkJ hS3 h4
  have hδ := e40_mu F hkJ hS3 h4 hbr
  have hD := k0k_D F
  have hz4 := k0k_z4 F hkJ hS3 h4 hbr hR
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  set d := x 6 - x 2
  set u := x 4 - x 0
  set S := oblX2 x 4 + oblX6 x 4
  -- `⟪x 4 - x 0, w⟫ = S ⟪e2, w⟫ + c4 ⟪d, w⟫` and `⟪x 5 - x 0, w⟫ = S ⟪e2, w⟫ + c5 ⟪d, w⟫` at `a4 = a5 = 1`
  have ru : ∀ w : ℝ³, ⟪u, w⟫ = S * ⟪x 2 - x 1, w⟫ + oblX6 x 4 * ⟪d, w⟫ := fun w => by
    have r := rep_inner F 4 w
    rw [ha] at r
    have e1 : ⟪u, w⟫ = ⟪x 4 - x 1, w⟫ - ⟪x 0 - x 1, w⟫ := by simp only [u, inner_sub_left]; ring
    have e2 : ⟪x 6 - x 1, w⟫ = ⟪x 2 - x 1, w⟫ + ⟪d, w⟫ := by simp only [d, inner_sub_left]; ring
    rw [e1, r, e2]; simp only [S]; ring
  have r5 : ⟪x 5 - x 0, d⟫ = S * ⟪x 2 - x 1, d⟫ + oblX6 x 5 * ⟪d, d⟫ := by
    have r := rep_inner F 5 d
    rw [← hA, ha] at r
    have e1 : ⟪x 5 - x 0, d⟫ = ⟪x 5 - x 1, d⟫ - ⟪x 0 - x 1, d⟫ := by simp only [inner_sub_left]; ring
    have e2 : ⟪x 6 - x 1, d⟫ = ⟪x 2 - x 1, d⟫ + ⟪d, d⟫ := by simp only [d, inner_sub_left]; ring
    rw [e1, r, e2]; simp only [S]; linear_combination ⟪x 2 - x 1, d⟫ * hσ
  have hz5' : zK x 5 = ⟪x 5 - x 0, d⟫ := rfl
  have hz4' : zK x 4 = ⟪u, d⟫ := rfl
  have hSE : S * ⟪x 2 - x 1, d⟫ < 0 := by nlinarith [mul_pos hc5 hD]
  have hS : 0 < S := by simp only [S]; linarith
  -- the three projections
  have hp := k0k_proj F hkJ hS3 h4 (x 2 - x 4)
  set p2 := ⟪x 2 - x 4, u⟫
  set q2 := ⟪x 2 - x 4, d⟫
  have e64 : x 6 - x 4 = (x 2 - x 4) + d := by simp only [d]; abel
  have hu6 : ⟪x 6 - x 4, u⟫ = p2 + zK x 4 := by
    rw [e64, inner_add_left, hz4', real_inner_comm u d]
  have hd6 : ⟪x 6 - x 4, d⟫ = q2 + ⟪d, d⟫ := by rw [e64, inner_add_left]
  have hz4S : zK x 4 = S * ⟪x 2 - x 1, d⟫ + oblX6 x 4 * ⟪d, d⟫ := by
    rw [hz4', ru d]
  -- `4 < 6` along `x 4 - x 0` (class `R1b`)
  have h46 : 0 < ⟪x 6 - x 4, u⟫ := by
    obtain ⟨-, -, -, -, h, -⟩ := hR
    simp only [ps40] at h
    rw [inner_sub_left]; linarith
  -- `4 ≤ 6` along `x 2 - x 1`, rewritten with `S e2 = u - c4 d`
  have hve : 0 ≤ S * ⟪x 6 - x 4, x 2 - x 1⟫ := by
    have : 0 ≤ ⟪x 6 - x 4, x 2 - x 1⟫ := by rw [inner_sub_left]; linarith
    exact mul_nonneg hS.le this
  have hve2 : S * ⟪x 6 - x 4, x 2 - x 1⟫ = ⟪x 6 - x 4, u⟫ - oblX6 x 4 * ⟪x 6 - x 4, d⟫ := by
    have := ru (x 6 - x 4)
    rw [real_inner_comm (x 6 - x 4) (x 2 - x 1), real_inner_comm (x 6 - x 4) d,
      real_inner_comm (x 6 - x 4) u] at this
    linarith
  -- conclude
  have hK : ⟪x 2, wK x⟫ - ⟪x 4, wK x⟫ = ⟪x 2 - x 4, wK x⟫ := (inner_sub_left _ _ _).symm
  rw [hp] at hK
  by_contra hc; push Not at hc
  have hK0 : ⟪d, d⟫ * p2 - zK x 4 * q2 ≤ 0 := by
    by_contra h; push Not at h
    nlinarith [mul_pos hδ h]
  have hq : 0 < q2 + ⟪d, d⟫ := by
    by_contra h; push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hz4.le h, mul_pos hD h46]
  have key : ⟪d, d⟫ * (S * ⟪x 6 - x 4, x 2 - x 1⟫) =
      (⟪d, d⟫ * p2 - zK x 4 * q2) + (q2 + ⟪d, d⟫) * (S * ⟪x 2 - x 1, d⟫) := by
    rw [hve2, hu6, hd6, hz4S]; ring
  linarith [mul_nonneg hD.le hve, mul_neg_of_pos_of_neg hq hSE]

/-! ### The split and the residue -/

/-- **The `d62`-split on the K0 tie**: wherever `K0KGood` holds there is a lex cell.  Branch 1 needs no class
letter; branches 2 and 3 use `0 < zK 4`, `235` not down along `x 4 - x 0` and `346` up along `x 5 - x 0`;
branch 3 also `a4 > 1`. -/
def K0KGood (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < zK x 5 ∨
    (0 < zK x 4 ∧ 0 ≤ ⟪F.N 6, x 4 - x 0⟫ ∧ 0 < ⟪F.N 8, x 5 - x 0⟫ ∧ zK x 5 ≤ 0 ∧
      (⟪x 4, wK x⟫ < ⟪x 2, wK x⟫ ∨ (1 < oblX0 x 4 ∧ ⟪x 2, wK x⟫ < ⟪x 4, wK x⟫)))

theorem lexAny_of_k0k (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) {s t : ℝ} (hs : 0 < s) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0)
    (hg : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0) (hG : K0KGood F) : Gen.LexAny F := by
  rcases hG with h | ⟨hz4, h6, h8, hz5, h | ⟨hA, h⟩⟩
  · exact lexAny_of_k0k1 F hkJ hS3 h4 hs hst hdec hbr h01 hg h
  · exact lexAny_of_k0k2 F hkJ hS3 h4 hst hdec hbr hz4 hz5 h6 h8 h
  · exact lexAny_of_k0k3 F hkJ hS3 hA hst hdec hbr hz4 hz5 h6 h8 h

/-- **On R1b-A4 the split leaves only the tie `zK 5 ≤ 0`, `2 = 4` along `wK`** (`k0k_z4`, `k0k_f8`, `k0k_a1`):
class `R1b`, `346` up along `x 2 - x 1` and `4 ≤ 6` along `x 2 - x 1`, off the tie, give `K0KGood`. -/
theorem k0kGood_of_A4 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hR : K0R1b F)
    (hA8 : 0 < ⟪F.N 8, x 2 - x 1⟫) (hv : ⟪x 4, x 2 - x 1⟫ ≤ ⟪x 6, x 2 - x 1⟫)
    (hT : ¬ (zK x 5 ≤ 0 ∧ ⟪x 2, wK x⟫ = ⟪x 4, wK x⟫)) : K0KGood F := by
  rcases lt_or_ge 0 (zK x 5) with h5 | h5
  · exact Or.inl h5
  have hz4 := k0k_z4 F hkJ hS3 h4 hbr hR
  have h8 := k0k_f8 F hkJ hS3 h4 hbr hR hA8
  have h6 : 0 ≤ ⟪F.N 6, x 4 - x 0⟫ := hR.1.le
  refine Or.inr ⟨hz4, h6, h8, h5, ?_⟩
  rcases lt_trichotomy ⟪x 4, wK x⟫ ⟪x 2, wK x⟫ with h | h | h
  · exact Or.inl h
  · exact absurd ⟨h5, h.symm⟩ hT
  · rcases h4.lt_or_eq with hA | hA
    · exact Or.inr ⟨hA, h⟩
    · exact absurd (k0k_a1 F hkJ hS3 hA.symm hbr hR h5 hv) (lt_asymm h)

/-- What a point of the K0 tie off the lex cells satisfies after K0CARBON: `zK 5 ≤ 0`, and on R1b-A4 (class
`R1b`, `346` up along `x 2 - x 1`, `4 ≤ 6` along `x 2 - x 1`) the tie `2 = 4` along `wK`. -/
def K0K0Res (F : S0xFac 9 s0x_S24 x) : Prop :=
  det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 → F.f 3 (x 2) = F.f 3 (x 6) → ⟪x 0 - x 1, x 2 - x 6⟫ = 0 →
    zK x 5 ≤ 0 ∧ (K0R1b F → 0 < ⟪F.N 8, x 2 - x 1⟫ → ⟪x 4, x 2 - x 1⟫ ≤ ⟪x 6, x 2 - x 1⟫ →
      ⟪x 2, wK x⟫ = ⟪x 4, wK x⟫)

/-- **Off the lex cells the K0 tie satisfies `K0K0Res`** (`lexAny_of_k0k`, `k0kGood_of_A4`; `g ≤ 0` from
`K0G0Res`). -/
theorem k0K0Res_of (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) {s t : ℝ} (hs : 0 < s) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hG0 : K0G0Res F) (hL : ¬ Gen.LexAny F) :
    K0K0Res F := by
  intro hkJ hS3 h01
  have hg : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 := by
    rcases hG0 hkJ hS3 h01 with h | h
    · exact h.le
    · exact h.1.le
  have hL' := fun hG => hL (lexAny_of_k0k F hkJ hS3 h4 hs hst hdec hbr h01 hg hG)
  refine ⟨?_, fun hR hA8 hv => ?_⟩
  · by_contra h; push Not at h
    exact hL' (Or.inl h)
  · by_contra h
    refine hL' (k0kGood_of_A4 F hkJ hS3 h4 hbr hR hA8 hv fun hT => h hT.2)

/-- `Q45ResWR37` with the K0CARBON leftover. -/
def Q45ResWR39 (F : S0xFac 9 s0x_S24 x) : Prop := Q45ResWR37 F ∧ K0K0Res F

/-- **`Q45ResWR37 ⊆ Q45ResWR39`** off the lex cells, in the corner `a4 ≥ 1` with the frame bracket (the
decomposition comes from `Q45ResWR19`, `g ≤ 0` from `K0G0Res`). -/
theorem q45ResWR39_of_R37 {F : S0xFac 9 s0x_S24 x} (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hL : ¬ Gen.LexAny F) (h : Q45ResWR37 F) :
    Q45ResWR39 F := by
  obtain ⟨s, t, hs, -, hst, hd, -⟩ := h.1.1.1.1.1.1.1.1.2
  exact ⟨h, k0K0Res_of F h4 hs hst hd hbr h.1.1.1.2 hL⟩

/-- [OPEN] **The special piece after K0CARBON, Rupert form**: `OpenSpecialR37` with `Q45ResWR39` in place of
`Q45ResWR37` (equivalent to it: `openSpecialR39_iff_R37`). -/
def OpenSpecialR39 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR39 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR39 ↔ OpenSpecialR37` (`q45ResWR39_of_R37` with `¬ LexAny` from `HoleFull`). -/
theorem openSpecialR39_iff_R37 : OpenSpecialR39 ↔ OpenSpecialR37 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR39_of_R37 h4 b3 hF.1.2.2.2.1 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR39 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R39 (h : OpenSpecialR39) : OpenSpecialQU :=
  openSpecialQU_of_R37 (openSpecialR39_iff_R37.1 h)

/-- [PROVED] Generic + special (after K0CARBON) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R39 (h1 : OpenOB1) (h2 : OpenSpecialR39) : Open24Rupert :=
  open24Rupert_of_split_R37 h1 (openSpecialR39_iff_R37.1 h2)

end IK0K

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR39` (K0CARBON). -/
theorem open24Rupert_of_cellCoverEmpty28_R39 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR39) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R37 hN (OSpec.openSpecialR39_iff_R37.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR39`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R39 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR39) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R37 hN (OSpec.openSpecialR39_iff_R37.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR39`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R39 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR39) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R37 hN (OSpec.openSpecialR39_iff_R37.1 hS)

end Minimality.T24.Cell
