module

public import Minimality.Type24OffOB1IK0K

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the `zK 3`-dispatch on the K0 tie (job K0CARBON2, refereed from Carbon's A97 Part 1)

nopert229 notes/RESMAP-OFFOB1.md section K0CARBON2.

Setting of IK0K: on `kJ = 0 ∩ S3`, `d = x 6 - x 2`, `zK v = ⟪x v - x 0, d⟫`, `wK = zK 4 • (x 5 - x 0) - zK 5 • (x 4 - x 0)`;
along `wK`: `2 = 6`, `4 = 5`, `0 < 4 < 3`.  With `x 3 - x 0 = s e4 + t e5` the facets `235` and `346` along `wK`
satisfy the **splitting identities** (`k0l_sp`)
`s ⟪N 6, wK⟫ = (-f6(x 0)) (zK 3 - zK 5)`,  `t ⟪N 8, wK⟫ = (-f8(x 0)) (zK 4 - zK 3)`,
so their signs are the position of `zK 3` against `zK 5 < zK 4`; no class letter is needed.  For `zK 5 ≤ 0 < zK 4`,
`a4 > 1` the views (level 3 = `±N 3`, the only level that sees `0345`):
* II   `zK 3 > zK 4`: `(wK, d, -N 3)`, rim `3 5 2 6` (`5 < 3` along `wK`, `2 < 6` along `d`), any `C2 - C4`;
* III  `zK 3 < zK 5`: `(wK, -d, -N 3)`, rim `3 4 6 2`, any `C2 - C4`;
* I    `zK 5 < zK 3 ≤ zK 4`: `C4 < C2` `(wK, d, N 3)` rim `0 5 2 6 4`; `C2 < C4` `(wK, d, -N 3)` rim `4 3 5 2 6`;
* IIIb `zK 3 = zK 5`: `C4 < C2` `(wK, -d, N 3)` rim `0 5 2 6 4`; `C2 < C4` `(wK, -d, -N 3)` rim `4 3 5 2 6`.
`zK 4 > 0` holds on both classes `R1b` (`k0k_z4`) and `R2` (`2 < 6` along `x 4 - x 0`).  What is left on the tie
(`K0L0Res`): `zK 5 ≤ 0` and either a K0I tie (`K0ITie`, e.g. `a4 = 1`) or `C2 = C4` with `zK 5 ≤ zK 3 ≤ zK 4`
(Carbon's Edge-Plane certificate there, A97 Theorem 1.5, is not formalized).
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IK0L
open Minimality.LexCell Minimality.T24.ViewGen

/-! ### Facet signs along `wK` without class letters -/

/-- `zK 3 = s zK 4 + t zK 5` (the decomposition along `d`). -/
theorem k0l_z3 {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    zK x 3 = s * zK x 4 + t * zK x 5 := by
  have hd := congrArg (fun v => ⟪v, x 6 - x 2⟫) hdec
  simp only [inner_add_left, real_inner_smul_left] at hd
  simpa only [zK] using hd

/-- **The splitting identities** (Carbon A97 Lemma 1.2(3)): `s ⟪N 6, wK⟫ = (-f6(x 0)) (zK 3 - zK 5)` and
`t ⟪N 8, wK⟫ = (-f8(x 0)) (zK 4 - zK 3)`.  Only the decomposition and the facets `235`, `346` are used. -/
theorem k0l_sp (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    s * ⟪F.N 6, wK x⟫ = -F.f 6 (x 0) * (zK x 3 - zK x 5) ∧
      t * ⟪F.N 8, wK x⟫ = -F.f 8 (x 0) * (zK x 4 - zK x 3) := by
  have hz3 := k0l_z3 hdec
  have h6 := congrArg (fun v => ⟪F.N 6, v⟫) hdec
  have h8 := congrArg (fun v => ⟪F.N 8, v⟫) hdec
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h6 h8
  rw [F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at h6
  rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at h8
  rw [wK_inner, F.inner_sub, F.inner_sub, wK_inner, F.inner_sub, F.inner_sub, F.zero 6 5 (by decide),
    F.zero 8 4 (by decide), hz3]
  constructor
  · linear_combination (zK x 5) * h6
  · linear_combination (-zK x 4) * h8

/-- Facets `012`, `016`, `046` down, `236` up, `0345` level along `wK` for `zK 5 ≤ 0 < zK 4` (no letter on `235`,
`346`); `126` down when `a4 > 1`. -/
theorem k0l_fw (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (hA : 1 < oblX0 x 4) {s t : ℝ} (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hz4 : 0 < zK x 4) (hz5 : zK x 5 ≤ 0) :
    ⟪F.N 0, wK x⟫ < 0 ∧ ⟪F.N 1, wK x⟫ < 0 ∧ ⟪F.N 4, wK x⟫ < 0 ∧ ⟪F.N 5, wK x⟫ < 0 ∧ 0 < ⟪F.N 7, wK x⟫ ∧
      ⟪F.N 3, wK x⟫ = 0 := by
  have h4 := hA.le
  have hz45 : 0 < zK x 4 - zK x 5 := by linarith
  have w : ∀ t : Fin 9, ⟪F.N t, wK x⟫ = zK x 4 * (F.f t (x 5) - F.f t (x 0)) -
      zK x 5 * (F.f t (x 4) - F.f t (x 0)) := fun t => by rw [wK_inner, F.inner_sub, F.inner_sub]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w, F.zero 0 0 (by decide)]
    nlinarith [F.neg 0 5 (by decide), F.neg 0 4 (by decide)]
  · rw [w, F.zero 1 0 (by decide)]
    nlinarith [F.neg 1 5 (by decide), F.neg 1 4 (by decide)]
  · rw [w, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]
    nlinarith [F.neg 4 5 (by decide)]
  · rw [k0k_f26w F hkJ hS3 h4 (by decide) (by decide)]
    exact mul_neg_of_pos_of_neg hz45 (e40_f5neg F hA)
  · rw [k0k_f26w F hkJ hS3 h4 (by decide) (by decide)]
    exact mul_pos hz45 (e40_f7 F hkJ hS3 h4 hst hdec)
  · rw [w, F.zero 3 0 (by decide), F.zero 3 4 (by decide), F.zero 3 5 (by decide)]; ring

/-- `025` along `wK`: `⟪N 2, wK⟫ = -zK 5 f2(x 4)` (down for `zK 5 < 0`). -/
theorem k0l_f2 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, wK x⟫ = -zK x 5 * F.f 2 (x 4) := by
  rw [wK_inner, F.inner_sub, F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring

/-- `0345` is level along `x 2 - x 6`. -/
theorem k0l_f3d' (F : S0xFac 9 s0x_S24 x) (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) : ⟪F.N 3, x 2 - x 6⟫ = 0 := by
  rw [F.inner_sub, hS3, sub_self]

theorem k0l_neg (v : ℝ³) : ⟪v, x 2 - x 6⟫ = -⟪v, x 6 - x 2⟫ := by
  rw [← neg_sub (x 6) (x 2), inner_neg_right]

/-! ### The views -/

def levL1 : Fin 3 → Lev := ![.free, .pair 6 2, .nrm 3 false]   -- II, I (C2 < C4)
def levL2 : Fin 3 → Lev := ![.free, .pair 2 6, .nrm 3 false]   -- III, IIIb (C2 < C4)
def levL3 : Fin 3 → Lev := ![.free, .pair 6 2, .nrm 3 true]    -- I (C4 < C2)
def levL4 : Fin 3 → Lev := ![.free, .pair 2 6, .nrm 3 true]    -- IIIb (C4 < C2)

def rimL2 : ZMod 4 → Fin 7 := ![3, 5, 2, 6]
def rimL3 : ZMod 4 → Fin 7 := ![3, 4, 6, 2]

/-- II: `U = {6, 7}`. -/
theorem l2_ok : viewOK levL1 rimL2 {6, 7} {0, 1, 2, 3, 4, 5, 8}
    [(0, 0, .neg), (1, 0, .neg), (4, 0, .neg), (5, 0, .neg), (6, 0, .pos), (7, 0, .pos), (8, 0, .neg),
      (3, 0, .zero), (3, 1, .zero)] [] [(2, false)] [[(5, 3)], [(2, 6)]] = true := by
  decide

/-- III: `U = {7, 8}`. -/
theorem l3_ok : viewOK levL2 rimL3 {7, 8} {0, 1, 2, 3, 4, 5, 6}
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (4, 0, .neg), (5, 0, .neg), (6, 0, .neg), (7, 0, .pos),
      (8, 0, .pos), (3, 0, .zero), (3, 1, .zero)] [] [] [[(4, 3)], [(6, 2)]] = true := by
  decide

/-- I, `C4 < C2`: `U = {3, 6, 7, 8}`, rim `0 5 2 6 4` (`346` as a lex letter: level at `wK` when `zK 3 = zK 4`). -/
theorem l1a_ok : viewOK levL3 rimK2 {3, 6, 7, 8} {0, 1, 2, 4, 5}
    [(0, 0, .neg), (1, 0, .neg), (4, 0, .neg), (5, 0, .neg), (6, 0, .pos), (7, 0, .pos), (3, 0, .zero),
      (3, 1, .zero)] [] [(2, false), (8, true)] [[(0, 5)], [(5, 4)], [(4, 2)], [(2, 6)]] = true := by
  decide

/-- I, `C2 < C4`: `U = {6, 7, 8}`, rim `4 3 5 2 6`. -/
theorem l1b_ok : viewOK levL1 rimK3 {6, 7, 8} {0, 1, 2, 3, 4, 5}
    [(0, 0, .neg), (1, 0, .neg), (4, 0, .neg), (5, 0, .neg), (6, 0, .pos), (7, 0, .pos), (3, 0, .zero),
      (3, 1, .zero)] [] [(2, false), (8, true)] [[(2, 6)], [(6, 5)], [(5, 4)], [(4, 3)]] = true := by
  decide

/-- IIIb, `C4 < C2`: rim `0 5 2 6 4` (`235` level at `wK`, up along `x 2 - x 6`). -/
theorem l4a_ok : viewOK levL4 rimK2 {3, 6, 7, 8} {0, 1, 2, 4, 5}
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (4, 0, .neg), (5, 0, .neg), (6, 0, .zero), (7, 0, .pos),
      (8, 0, .pos), (3, 0, .zero), (3, 1, .zero)] [] [] [[(0, 4)], [(4, 5)], [(5, 6)], [(6, 2)]] = true := by
  decide

/-- IIIb, `C2 < C4`: rim `4 3 5 2 6`. -/
theorem l4b_ok : viewOK levL2 rimK3 {6, 7, 8} {0, 1, 2, 3, 4, 5}
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (4, 0, .neg), (5, 0, .neg), (6, 0, .zero), (7, 0, .pos),
      (8, 0, .pos), (3, 0, .zero), (3, 1, .zero)] [] [] [[(6, 2)], [(2, 4)], [(4, 5)], [(5, 3)]] = true := by
  decide

/-- Negative control: II without "`2` below `6`" fails. -/
example : viewOK levL1 rimL2 {6, 7} {0, 1, 2, 3, 4, 5, 8}
    [(0, 0, .neg), (1, 0, .neg), (4, 0, .neg), (5, 0, .neg), (6, 0, .pos), (7, 0, .pos), (8, 0, .neg),
      (3, 0, .zero), (3, 1, .zero)] [] [(2, false)] [[(5, 3)]] = false := by
  decide

/-- Negative control: I (`C4 < C2`) with `-N 3` (as IK0K's `x 0 - x 1` slot) in place of `N 3` fails. -/
example : viewOK levL1 rimK2 {3, 6, 7, 8} {0, 1, 2, 4, 5}
    [(0, 0, .neg), (1, 0, .neg), (4, 0, .neg), (5, 0, .neg), (6, 0, .pos), (7, 0, .pos), (3, 0, .zero),
      (3, 1, .zero)] [] [(2, false), (8, true)] [[(0, 5)], [(5, 4)], [(4, 2)], [(2, 6)]] = false := by
  decide

/-! ### Whole-facet letters -/

/-- `025` lex-down along `(wK, d, ·)` for `zK 5 ≤ 0`. -/
theorem k0l_l2 (F : S0xFac 9 s0x_S24 x) (hz5 : zK x 5 ≤ 0) (c : ℝ) :
    LexPos3 (-⟪F.N 2, wK x⟫) (-⟪F.N 2, x 6 - x 2⟫) c := by
  have n4 := F.neg 2 4 (by decide)
  have n6 := F.neg 2 6 (by decide)
  rw [k0l_f2, F.inner_sub, F.zero 2 2 (by decide)]
  rcases hz5.lt_or_eq with h | h
  · exact Or.inl (by nlinarith)
  · rw [h]; exact Or.inr ⟨by ring, Or.inl (by linarith)⟩

/-- `346` lex-up along `(wK, d, ·)` for `zK 3 ≤ zK 4` (level at `wK` when `zK 3 = zK 4`, up along `d`). -/
theorem k0l_l8 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h34 : zK x 3 ≤ zK x 4) (c : ℝ) :
    LexPos3 ⟪F.N 8, wK x⟫ ⟪F.N 8, x 6 - x 2⟫ c := by
  have sp := (k0l_sp F hdec).2
  have n0 : 0 < -F.f 8 (x 0) := by linarith [F.neg 8 0 (by decide)]
  rcases h34.lt_or_eq with h | h
  · refine Or.inl (pos_of_mul_pos_right (a := t) ?_ ht.le)
    rw [sp]; exact mul_pos n0 (by linarith)
  · have h0 : ⟪F.N 8, wK x⟫ = 0 := by
      have : t * ⟪F.N 8, wK x⟫ = 0 := by rw [sp, h, sub_self, mul_zero]
      exact (mul_eq_zero.mp this).resolve_left ht.ne'
    refine Or.inr ⟨h0, Or.inl ?_⟩
    rw [F.inner_sub, F.zero 8 6 (by decide)]
    linarith [F.neg 8 2 (by decide)]

/-! ### The six views (facts as hypotheses) -/

/-- II (`235` up, `346` down along `wK`): `(wK, d, -N 3)`, rim `3 5 2 6`; any `C2 - C4`. -/
theorem k0lv_II (F : S0xFac 9 s0x_S24 x) (f0 : ⟪F.N 0, wK x⟫ < 0) (f1 : ⟪F.N 1, wK x⟫ < 0)
    (f4 : ⟪F.N 4, wK x⟫ < 0) (f5 : ⟪F.N 5, wK x⟫ < 0) (f7 : 0 < ⟪F.N 7, wK x⟫) (f3 : ⟪F.N 3, wK x⟫ = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h43 : ⟪x 4, wK x⟫ < ⟪x 3, wK x⟫)
    (h45 : ⟪x 4, wK x⟫ = ⟪x 5, wK x⟫)
    (r26 : ⟪x 2, x 6 - x 2⟫ < ⟪x 6, x 6 - x 2⟫) (hz5 : zK x 5 ≤ 0) (f6 : 0 < ⟪F.N 6, wK x⟫)
    (f8 : ⟪F.N 8, wK x⟫ < 0) : Gen.LexAny F :=
  lexAny_of_view F levL1 ![wK x, 0, 0] rimL2 {6, 7} {0, 1, 2, 3, 4, 5, 8}
    [(0, 0, .neg), (1, 0, .neg), (4, 0, .neg), (5, 0, .neg), (6, 0, .pos), (7, 0, .pos), (8, 0, .neg),
      (3, 0, .zero), (3, 1, .zero)] ⟨f0, f1, f4, f5, f6, f7, f8, f3, k0k_f3d F hS3⟩ [] trivial [(2, false)]
    (k0l_l2 F hz5 _) [[(5, 3)], [(2, 6)]]
    ⟨lexLt3_of_lt (by show ⟪x 5, wK x⟫ < ⟪x 3, wK x⟫; linarith),
      lexLt3_of_eq_lt (by show ⟪x 2, wK x⟫ = ⟪x 6, wK x⟫; exact k0k_c26 x) r26⟩ l2_ok

/-- III (`235` down, `346` up along `wK`, `zK 5 < 0`): `(wK, -d, -N 3)`, rim `3 4 6 2`; any `C2 - C4`. -/
theorem k0lv_III (F : S0xFac 9 s0x_S24 x) (f0 : ⟪F.N 0, wK x⟫ < 0) (f1 : ⟪F.N 1, wK x⟫ < 0)
    (f4 : ⟪F.N 4, wK x⟫ < 0) (f5 : ⟪F.N 5, wK x⟫ < 0) (f7 : 0 < ⟪F.N 7, wK x⟫) (f3 : ⟪F.N 3, wK x⟫ = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h43 : ⟪x 4, wK x⟫ < ⟪x 3, wK x⟫)
    (r26 : ⟪x 2, x 6 - x 2⟫ < ⟪x 6, x 6 - x 2⟫) (f2 : ⟪F.N 2, wK x⟫ < 0) (f6 : ⟪F.N 6, wK x⟫ < 0)
    (f8 : 0 < ⟪F.N 8, wK x⟫) : Gen.LexAny F := by
  have q26 : ⟪x 6, x 2 - x 6⟫ < ⟪x 2, x 2 - x 6⟫ := by rw [k0l_neg, k0l_neg]; linarith
  exact lexAny_of_view F levL2 ![wK x, 0, 0] rimL3 {7, 8} {0, 1, 2, 3, 4, 5, 6}
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (4, 0, .neg), (5, 0, .neg), (6, 0, .neg), (7, 0, .pos),
      (8, 0, .pos), (3, 0, .zero), (3, 1, .zero)]
    ⟨f0, f1, f2, f4, f5, f6, f7, f8, f3, k0l_f3d' F hS3⟩ [] trivial [] trivial [[(4, 3)], [(6, 2)]]
    ⟨lexLt3_of_lt (by show ⟪x 4, wK x⟫ < ⟪x 3, wK x⟫; linarith),
      lexLt3_of_eq_lt (by show ⟪x 6, wK x⟫ = ⟪x 2, wK x⟫; exact (k0k_c26 x).symm) q26⟩ l3_ok

/-- I, `C2 < C4` (`235` up, `346` lex-up): `(wK, d, -N 3)`, rim `4 3 5 2 6`. -/
theorem k0lv_Ib (F : S0xFac 9 s0x_S24 x) (f0 : ⟪F.N 0, wK x⟫ < 0) (f1 : ⟪F.N 1, wK x⟫ < 0)
    (f4 : ⟪F.N 4, wK x⟫ < 0) (f5 : ⟪F.N 5, wK x⟫ < 0) (f7 : 0 < ⟪F.N 7, wK x⟫) (f3 : ⟪F.N 3, wK x⟫ = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h43 : ⟪x 4, wK x⟫ < ⟪x 3, wK x⟫)
    (h45 : ⟪x 4, wK x⟫ = ⟪x 5, wK x⟫) (r54 : ⟪x 5, x 6 - x 2⟫ < ⟪x 4, x 6 - x 2⟫)
    (r26 : ⟪x 2, x 6 - x 2⟫ < ⟪x 6, x 6 - x 2⟫) (hz5 : zK x 5 ≤ 0) (f6 : 0 < ⟪F.N 6, wK x⟫)
    (l8 : FacLex F levL1 ![wK x, 0, 0] 8 true) (h24 : ⟪x 2, wK x⟫ < ⟪x 4, wK x⟫) : Gen.LexAny F :=
  lexAny_of_view F levL1 ![wK x, 0, 0] rimK3 {6, 7, 8} {0, 1, 2, 3, 4, 5}
    [(0, 0, .neg), (1, 0, .neg), (4, 0, .neg), (5, 0, .neg), (6, 0, .pos), (7, 0, .pos), (3, 0, .zero),
      (3, 1, .zero)] ⟨f0, f1, f4, f5, f6, f7, f3, k0k_f3d F hS3⟩ [] trivial [(2, false), (8, true)]
    ⟨k0l_l2 F hz5 _, l8⟩ [[(2, 6)], [(6, 5)], [(5, 4)], [(4, 3)]]
    ⟨lexLt3_of_eq_lt (by show ⟪x 2, wK x⟫ = ⟪x 6, wK x⟫; exact k0k_c26 x) r26,
      lexLt3_of_lt (by show ⟪x 6, wK x⟫ < ⟪x 5, wK x⟫; linarith [k0k_c26 x]),
      lexLt3_of_eq_lt (by show ⟪x 5, wK x⟫ = ⟪x 4, wK x⟫; linarith) r54,
      lexLt3_of_lt (by show ⟪x 4, wK x⟫ < ⟪x 3, wK x⟫; linarith)⟩ l1b_ok

/-- I, `C4 < C2`: `(wK, d, N 3)`, rim `0 5 2 6 4`. -/
theorem k0lv_Ia (F : S0xFac 9 s0x_S24 x) (f0 : ⟪F.N 0, wK x⟫ < 0) (f1 : ⟪F.N 1, wK x⟫ < 0)
    (f4 : ⟪F.N 4, wK x⟫ < 0) (f5 : ⟪F.N 5, wK x⟫ < 0) (f7 : 0 < ⟪F.N 7, wK x⟫) (f3 : ⟪F.N 3, wK x⟫ = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h04 : ⟪x 0, wK x⟫ < ⟪x 4, wK x⟫)
    (h45 : ⟪x 4, wK x⟫ = ⟪x 5, wK x⟫) (r54 : ⟪x 5, x 6 - x 2⟫ < ⟪x 4, x 6 - x 2⟫)
    (r26 : ⟪x 2, x 6 - x 2⟫ < ⟪x 6, x 6 - x 2⟫) (hz5 : zK x 5 ≤ 0) (f6 : 0 < ⟪F.N 6, wK x⟫)
    (l8 : FacLex F levL3 ![wK x, 0, 0] 8 true) (h42 : ⟪x 4, wK x⟫ < ⟪x 2, wK x⟫) : Gen.LexAny F :=
  lexAny_of_view F levL3 ![wK x, 0, 0] rimK2 {3, 6, 7, 8} {0, 1, 2, 4, 5}
    [(0, 0, .neg), (1, 0, .neg), (4, 0, .neg), (5, 0, .neg), (6, 0, .pos), (7, 0, .pos), (3, 0, .zero),
      (3, 1, .zero)] ⟨f0, f1, f4, f5, f6, f7, f3, k0k_f3d F hS3⟩ [] trivial [(2, false), (8, true)]
    ⟨k0l_l2 F hz5 _, l8⟩ [[(0, 5)], [(5, 4)], [(4, 2)], [(2, 6)]]
    ⟨lexLt3_of_lt (by show ⟪x 0, wK x⟫ < ⟪x 5, wK x⟫; linarith),
      lexLt3_of_eq_lt (by show ⟪x 5, wK x⟫ = ⟪x 4, wK x⟫; linarith) r54,
      lexLt3_of_lt (by show ⟪x 4, wK x⟫ < ⟪x 2, wK x⟫; linarith),
      lexLt3_of_eq_lt (by show ⟪x 2, wK x⟫ = ⟪x 6, wK x⟫; exact k0k_c26 x) r26⟩ l1a_ok

/-- IIIb, `C2 < C4` (`235` level, `346` up along `wK`, `zK 5 < 0`): `(wK, -d, -N 3)`, rim `4 3 5 2 6`. -/
theorem k0lv_IIIbb (F : S0xFac 9 s0x_S24 x) (f0 : ⟪F.N 0, wK x⟫ < 0) (f1 : ⟪F.N 1, wK x⟫ < 0)
    (f4 : ⟪F.N 4, wK x⟫ < 0) (f5 : ⟪F.N 5, wK x⟫ < 0) (f7 : 0 < ⟪F.N 7, wK x⟫) (f3 : ⟪F.N 3, wK x⟫ = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h43 : ⟪x 4, wK x⟫ < ⟪x 3, wK x⟫)
    (h45 : ⟪x 4, wK x⟫ = ⟪x 5, wK x⟫) (r54 : ⟪x 5, x 6 - x 2⟫ < ⟪x 4, x 6 - x 2⟫)
    (r26 : ⟪x 2, x 6 - x 2⟫ < ⟪x 6, x 6 - x 2⟫) (f2 : ⟪F.N 2, wK x⟫ < 0) (f6 : ⟪F.N 6, wK x⟫ = 0)
    (f8 : 0 < ⟪F.N 8, wK x⟫) (h24 : ⟪x 2, wK x⟫ < ⟪x 4, wK x⟫) : Gen.LexAny F := by
  have q54 : ⟪x 4, x 2 - x 6⟫ < ⟪x 5, x 2 - x 6⟫ := by rw [k0l_neg, k0l_neg]; linarith
  have q26 : ⟪x 6, x 2 - x 6⟫ < ⟪x 2, x 2 - x 6⟫ := by rw [k0l_neg, k0l_neg]; linarith
  exact lexAny_of_view F levL2 ![wK x, 0, 0] rimK3 {6, 7, 8} {0, 1, 2, 3, 4, 5}
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (4, 0, .neg), (5, 0, .neg), (6, 0, .zero), (7, 0, .pos),
      (8, 0, .pos), (3, 0, .zero), (3, 1, .zero)] ⟨f0, f1, f2, f4, f5, f6, f7, f8, f3, k0l_f3d' F hS3⟩ [] trivial
    [] trivial [[(6, 2)], [(2, 4)], [(4, 5)], [(5, 3)]]
    ⟨lexLt3_of_eq_lt (by show ⟪x 6, wK x⟫ = ⟪x 2, wK x⟫; exact (k0k_c26 x).symm) q26,
      lexLt3_of_lt (by show ⟪x 2, wK x⟫ < ⟪x 4, wK x⟫; linarith),
      lexLt3_of_eq_lt (by show ⟪x 4, wK x⟫ = ⟪x 5, wK x⟫; linarith) q54,
      lexLt3_of_lt (by show ⟪x 5, wK x⟫ < ⟪x 3, wK x⟫; linarith)⟩ l4b_ok

/-- IIIb, `C4 < C2`: `(wK, -d, N 3)`, rim `0 5 2 6 4`. -/
theorem k0lv_IIIba (F : S0xFac 9 s0x_S24 x) (f0 : ⟪F.N 0, wK x⟫ < 0) (f1 : ⟪F.N 1, wK x⟫ < 0)
    (f4 : ⟪F.N 4, wK x⟫ < 0) (f5 : ⟪F.N 5, wK x⟫ < 0) (f7 : 0 < ⟪F.N 7, wK x⟫) (f3 : ⟪F.N 3, wK x⟫ = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h04 : ⟪x 0, wK x⟫ < ⟪x 4, wK x⟫)
    (h45 : ⟪x 4, wK x⟫ = ⟪x 5, wK x⟫) (r54 : ⟪x 5, x 6 - x 2⟫ < ⟪x 4, x 6 - x 2⟫)
    (r26 : ⟪x 2, x 6 - x 2⟫ < ⟪x 6, x 6 - x 2⟫) (f2 : ⟪F.N 2, wK x⟫ < 0) (f6 : ⟪F.N 6, wK x⟫ = 0)
    (f8 : 0 < ⟪F.N 8, wK x⟫) (h42 : ⟪x 4, wK x⟫ < ⟪x 2, wK x⟫) : Gen.LexAny F := by
  have q54 : ⟪x 4, x 2 - x 6⟫ < ⟪x 5, x 2 - x 6⟫ := by rw [k0l_neg, k0l_neg]; linarith
  have q26 : ⟪x 6, x 2 - x 6⟫ < ⟪x 2, x 2 - x 6⟫ := by rw [k0l_neg, k0l_neg]; linarith
  exact lexAny_of_view F levL4 ![wK x, 0, 0] rimK2 {3, 6, 7, 8} {0, 1, 2, 4, 5}
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (4, 0, .neg), (5, 0, .neg), (6, 0, .zero), (7, 0, .pos),
      (8, 0, .pos), (3, 0, .zero), (3, 1, .zero)] ⟨f0, f1, f2, f4, f5, f6, f7, f8, f3, k0l_f3d' F hS3⟩ [] trivial
    [] trivial [[(0, 4)], [(4, 5)], [(5, 6)], [(6, 2)]]
    ⟨lexLt3_of_lt (by show ⟪x 0, wK x⟫ < ⟪x 4, wK x⟫; linarith),
      lexLt3_of_eq_lt (by show ⟪x 4, wK x⟫ = ⟪x 5, wK x⟫; linarith) q54,
      lexLt3_of_lt (by show ⟪x 5, wK x⟫ < ⟪x 6, wK x⟫; linarith [k0k_c26 x]),
      lexLt3_of_eq_lt (by show ⟪x 6, wK x⟫ = ⟪x 2, wK x⟫; exact (k0k_c26 x).symm) q26⟩ l4a_ok

/-! ### The dispatch -/

/-- **The `zK 3`-dispatch on the K0 tie** (Carbon A97 Theorem 1.3, refereed): for `zK 5 ≤ 0 < zK 4` and `a4 > 1`,
off the tie `C2 = C4` with `zK 5 ≤ zK 3 ≤ zK 4`, there is a lex cell.  No class letter (`R1b` / `R2`, `A4` / `B3`)
and no sign of `g`. -/
theorem lexAny_of_k0l (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (hA : 1 < oblX0 x 4) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hz4 : 0 < zK x 4) (hz5 : zK x 5 ≤ 0)
    (hT : ¬ (⟪x 2, wK x⟫ = ⟪x 4, wK x⟫ ∧ zK x 5 ≤ zK x 3 ∧ zK x 3 ≤ zK x 4)) : Gen.LexAny F := by
  have h4 := hA.le
  obtain ⟨f0, f1, f4, f5, f7, f3⟩ := k0l_fw F hkJ hS3 hA hst hdec hz4 hz5
  obtain ⟨sp6, sp8⟩ := k0l_sp F hdec
  have n6 : 0 < -F.f 6 (x 0) := by linarith [F.neg 6 0 (by decide)]
  have n8 : 0 < -F.f 8 (x 0) := by linarith [F.neg 8 0 (by decide)]
  have hz3 := k0l_z3 hdec
  obtain ⟨r54, r26⟩ := k0k_rimw F hkJ hS3 h4 hbr
  have h04 := k0k_c04 F hkJ hS3 h4 hst hdec hbr
  have h43 := k0k_c43 F hkJ hS3 h4 hst hdec hbr
  have h45 := k0k_c45 F hkJ hS3 h4
  have f6p : zK x 5 < zK x 3 → 0 < ⟪F.N 6, wK x⟫ := fun h =>
    pos_of_mul_pos_right (a := s) (by rw [sp6]; exact mul_pos n6 (by linarith)) hs.le
  have f8p : zK x 3 < zK x 4 → 0 < ⟪F.N 8, wK x⟫ := fun h =>
    pos_of_mul_pos_right (a := t) (by rw [sp8]; exact mul_pos n8 (by linarith)) ht.le
  have f2n : zK x 5 < 0 → ⟪F.N 2, wK x⟫ < 0 := fun h => by
    rw [k0l_f2]; nlinarith [F.neg 2 4 (by decide)]
  have z5n : zK x 3 ≤ zK x 5 → zK x 5 < 0 := fun h => by
    rcases hz5.lt_or_eq with h' | h'
    · exact h'
    · rw [h'] at h hz3; nlinarith [mul_pos hs hz4]
  rcases lt_or_ge (zK x 4) (zK x 3) with hII | h34
  · have f8 : ⟪F.N 8, wK x⟫ < 0 := by
      have : t * ⟪F.N 8, wK x⟫ < 0 := by rw [sp8]; exact mul_neg_of_pos_of_neg n8 (by linarith)
      nlinarith
    exact k0lv_II F f0 f1 f4 f5 f7 f3 hS3 h43 h45 r26 hz5 (f6p (by linarith)) f8
  rcases lt_or_ge (zK x 3) (zK x 5) with hIII | h53
  · have f6 : ⟪F.N 6, wK x⟫ < 0 := by
      have : s * ⟪F.N 6, wK x⟫ < 0 := by rw [sp6]; exact mul_neg_of_pos_of_neg n6 (by linarith)
      nlinarith
    exact k0lv_III F f0 f1 f4 f5 f7 f3 hS3 h43 r26 (f2n (z5n hIII.le)) f6 (f8p (by linarith))
  have hC : ⟪x 2, wK x⟫ ≠ ⟪x 4, wK x⟫ := fun h => hT ⟨h, h53, h34⟩
  rcases h53.lt_or_eq with hI | hIb
  · rcases lt_or_gt_of_ne hC with h24 | h42
    · exact k0lv_Ib F f0 f1 f4 f5 f7 f3 hS3 h43 h45 r54 r26 hz5 (f6p hI) (k0l_l8 F ht hdec h34 _) h24
    · exact k0lv_Ia F f0 f1 f4 f5 f7 f3 hS3 h04 h45 r54 r26 hz5 (f6p hI) (k0l_l8 F ht hdec h34 _) h42
  · have f6 : ⟪F.N 6, wK x⟫ = 0 := by
      have : s * ⟪F.N 6, wK x⟫ = 0 := by rw [sp6, hIb, sub_self, mul_zero]
      exact (mul_eq_zero.mp this).resolve_left hs.ne'
    have f2 := f2n (z5n hIb.ge)
    have f8 := f8p (by linarith [z5n hIb.ge])
    rcases lt_or_gt_of_ne hC with h24 | h42
    · exact k0lv_IIIbb F f0 f1 f4 f5 f7 f3 hS3 h43 h45 r54 r26 f2 f6 f8 h24
    · exact k0lv_IIIba F f0 f1 f4 f5 f7 f3 hS3 h04 h45 r54 r26 f2 f6 f8 h42

/-! ### The class letter `zK 4 > 0` and the residue -/

/-- On class `R2`, `2 < 6` along `x 4 - x 0` is `zK 4 > 0`. -/
theorem k0l_z4R2 (F : S0xFac 9 s0x_S24 x) (hR : K0R2 F) : 0 < zK x 4 := by
  obtain ⟨-, -, -, h26, -⟩ := hR
  simp only [ps40] at h26
  have e : zK x 4 = ⟪x 6, x 4 - x 0⟫ - ⟪x 2, x 4 - x 0⟫ := by
    simp only [zK, real_inner_comm (x 4 - x 0), inner_sub_left, inner_sub_right]
  linarith

/-- What a point of the K0 tie off the lex cells satisfies after K0CARBON2: `zK 5 ≤ 0`, and a K0I tie or the
right-angle tie `C2 = C4` with `zK 5 ≤ zK 3 ≤ zK 4`. -/
def K0L0Res (F : S0xFac 9 s0x_S24 x) : Prop :=
  det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 → F.f 3 (x 2) = F.f 3 (x 6) → ⟪x 0 - x 1, x 2 - x 6⟫ = 0 →
    zK x 5 ≤ 0 ∧ (K0ITie F ∨ (⟪x 2, wK x⟫ = ⟪x 4, wK x⟫ ∧ zK x 5 ≤ zK x 3 ∧ zK x 3 ≤ zK x 4))

/-- **Off the lex cells the K0 tie satisfies `K0L0Res`** (`k0I_split`'s classes via `K0I0Res`, `zK 4 > 0` on both,
`lexAny_of_k0l`; `zK 5 ≤ 0` from `K0K0Res`). -/
theorem k0L0Res_of (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hI : K0I0Res F) (hK : K0K0Res F)
    (hL : ¬ Gen.LexAny F) : K0L0Res F := by
  intro hkJ hS3 h01
  have hz5 := (hK hkJ hS3 h01).1
  refine ⟨hz5, ?_⟩
  by_cases hT : K0ITie F
  · exact Or.inl hT
  right
  have hA : 1 < oblX0 x 4 := lt_of_le_of_ne h4 fun h => hT (Or.inl h.symm)
  have hz4 : 0 < zK x 4 := by
    rcases (hI hkJ hS3 h01).1 with hR | hR | hR
    · exact k0k_z4 F hkJ hS3 h4 hbr hR
    · exact k0l_z4R2 F hR
    · exact absurd hR hT
  by_contra h
  exact hL (lexAny_of_k0l F hkJ hS3 hA hs ht hst hdec hbr hz4 hz5 h)

/-- `Q45ResWR39` with the K0CARBON2 leftover. -/
def Q45ResWR40 (F : S0xFac 9 s0x_S24 x) : Prop := Q45ResWR39 F ∧ K0L0Res F

/-- **`Q45ResWR39 ⊆ Q45ResWR40`** off the lex cells, in the corner `a4 ≥ 1` with the frame bracket (the
decomposition comes from `Q45ResWR19`, the classes from `K0I0Res`, `zK 5 ≤ 0` from `K0K0Res`). -/
theorem q45ResWR40_of_R39 {F : S0xFac 9 s0x_S24 x} (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hL : ¬ Gen.LexAny F) (h : Q45ResWR39 F) :
    Q45ResWR40 F := by
  obtain ⟨s, t, hs, ht, hst, hd, -⟩ := h.1.1.1.1.1.1.1.1.1.2
  exact ⟨h, k0L0Res_of F h4 hs ht hst hd hbr h.1.1.2 h.2 hL⟩

/-- [OPEN] **The special piece after K0CARBON2, Rupert form**: `OpenSpecialR39` with `Q45ResWR40` in place of
`Q45ResWR39` (equivalent to it: `openSpecialR40_iff_R39`). -/
def OpenSpecialR40 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR40 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR40 ↔ OpenSpecialR39` (`q45ResWR40_of_R39` with `¬ LexAny` from `HoleFull`). -/
theorem openSpecialR40_iff_R39 : OpenSpecialR40 ↔ OpenSpecialR39 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR40_of_R39 h4 b3 hF.1.2.2.2.1 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR40 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R40 (h : OpenSpecialR40) : OpenSpecialQU :=
  openSpecialQU_of_R39 (openSpecialR40_iff_R39.1 h)

/-- [PROVED] Generic + special (after K0CARBON2) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R40 (h1 : OpenOB1) (h2 : OpenSpecialR40) : Open24Rupert :=
  open24Rupert_of_split_R39 h1 (openSpecialR40_iff_R39.1 h2)

end IK0L

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR40` (K0CARBON2). -/
theorem open24Rupert_of_cellCoverEmpty28_R40 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR40) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R39 hN (OSpec.openSpecialR40_iff_R39.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR40`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R40 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR40) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R39 hN (OSpec.openSpecialR40_iff_R39.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR40`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R40 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR40) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R39 hN (OSpec.openSpecialR40_iff_R39.1 hS)

end Minimality.T24.Cell
