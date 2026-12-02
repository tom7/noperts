module

public import Minimality.Type24OffOB1Res28
public import Minimality.Type24OffOB1K0B
public import Minimality.Type24ViewGen
public import Minimality.M4Type24

/-!
# Type 24 off `OB1`: the K0 closer, first part (job K0MAIN, Carbon A120, A120 CHECK 2026-12-01)

nopert229 notes/RISK-OFFOB1-1201.md, section "A120 CHECK", item 6 SPEC.  On `kJ = 0` (`K_aff = 0`, `kJ_obl`), in the
oblique frame at vertex `1` (`a_v = oblX0 x v`, `b_v = oblX2 x v`, `c_v = oblX6 x v`):

* (a) identities: `k0_R1`, `k0_R1'`, `k0_R2`, `k0_R3`, `k0_K1` (Radon `c6 x6 + a4 x5 = c2 x2 + a5 x4`), `k0_K2`, `k0_K3`,
  `k0_K4` (the `e45` components), `k0_S48_4` / `_8` and their pi-images `_2` / `_6`
  (`a4 <N_k, x2 - x5> = Delta_K (-f_k(x2))`, `a5 <N_k', x6 - x4> = Delta_K (-f_k'(x6))`), with
  `c6 = a5 c4 - a4 c5`, `c2 = a4 b5 - a5 b4`, `Delta_K = a4 (b5 - 1) - a5 b4`.  No metric, no `S2` / `S4`.
* (b) facet letters of the view `4:603` = lex `(x6 - x4, x4 - x0, x4 - x3)` for `Delta_K > 0`
  (`k0_v4_f0`, `k0_c4_gt_one`, `k0_v4_pos`): facets `0, 2, 6` up at level 0, the rest by membership.
* (c) `lexAny_of_v4603_pos`: the `Delta_K > 0` branch, rim `0 5 3 4`, `RobUniLex` from the Radon identity
  `(s + t - 1) x0 + x3 = s x4 + t x5` and `<x4 - x0, x4 - x0> > 0` (`k0_mixed`, `lex_comb4`).  Hypotheses: `kJ = 0`,
  the decomposition, `s, t > 0`, `s + t > 1`, `Delta_K > 0`; not used: B1-B4, `a4, a5 >= 1`, CbarIn, S2 / S4.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.LexCell
  Minimality.T24.ViewGen

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- `K_aff` of the plane `kJ = 0` in the oblique frame at `1`. -/
noncomputable def k0Kaff (x : Fin 7 → ℝ³) : ℝ :=
  oblX0 x 5 * (oblX2 x 4 + oblX6 x 4 - 1) - oblX0 x 4 * (oblX2 x 5 + oblX6 x 5 - 1)
/-- Carbon's `c_6 = a5 c4 - a4 c5` (bracket B4). -/
noncomputable def k0c6 (x : Fin 7 → ℝ³) : ℝ := oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5
/-- Carbon's `c_2 = a4 b5 - a5 b4` (bracket B3). -/
noncomputable def k0c2 (x : Fin 7 → ℝ³) : ℝ := oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4
/-- `Delta_K = a4 (b5 - 1) - a5 b4`. -/
noncomputable def k0DK (x : Fin 7 → ℝ³) : ℝ := oblX0 x 4 * (oblX2 x 5 - 1) - oblX0 x 5 * oblX2 x 4

theorem k0_Kaff_zero (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) :
    k0Kaff x = 0 := by
  have := kJ_obl F hkJ; unfold k0Kaff; linarith

/-- (R1) ring identity. -/
theorem k0_R1 (x : Fin 7 → ℝ³) :
    k0DK x - (oblX0 x 5 * (oblX6 x 4 - 1) - oblX0 x 4 * oblX6 x 5) = -k0Kaff x := by
  unfold k0DK k0Kaff; ring

/-- (R1) on `kJ = 0`: `Delta_K` is the pi-mirror expression. -/
theorem k0_R1' (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) :
    k0DK x = oblX0 x 5 * (oblX6 x 4 - 1) - oblX0 x 4 * oblX6 x 5 := by
  have := k0_R1 x; have h := k0_Kaff_zero F hkJ; linarith

/-- (R2) ring identity. -/
theorem k0_R2 (x : Fin 7 → ℝ³) : k0c6 x - k0c2 x - (oblX0 x 5 - oblX0 x 4) = k0Kaff x := by
  unfold k0c6 k0c2 k0Kaff; ring

/-- (R3) ring identity in `R^3`: the vector relation in the oblique frame. -/
theorem k0_R3 (F : S0xFac 9 s0x_S24 x) :
    k0c6 x • (x 6 - x 1) + oblX0 x 4 • (x 5 - x 1) - k0c2 x • (x 2 - x 1) - oblX0 x 5 • (x 4 - x 1) = 0 := by
  have T := M4.type24OfFac F
  rw [T.rep 4, T.rep 5]
  unfold k0c6 k0c2
  module

/-- (K1) the affine Radon identity of the planar quad `6 4 5 2` on `kJ = 0`. -/
theorem k0_K1 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) :
    k0c6 x • x 6 + oblX0 x 4 • x 5 = k0c2 x • x 2 + oblX0 x 5 • x 4 := by
  have h := k0_R3 F
  have hk := k0_Kaff_zero F hkJ
  have hw : k0c6 x + oblX0 x 4 = k0c2 x + oblX0 x 5 := by
    have := k0_R2 x; linarith
  have e : k0c6 x • x 6 + oblX0 x 4 • x 5 - (k0c2 x • x 2 + oblX0 x 5 • x 4) =
      k0c6 x • (x 6 - x 1) + oblX0 x 4 • (x 5 - x 1) - k0c2 x • (x 2 - x 1) - oblX0 x 5 • (x 4 - x 1) +
        (k0c6 x + oblX0 x 4 - k0c2 x - oblX0 x 5) • x 1 := by module
  have hw0 : k0c6 x + oblX0 x 4 - k0c2 x - oblX0 x 5 = 0 := by linarith
  rw [h, hw0, zero_smul, add_zero] at e
  exact sub_eq_zero.1 e

/-- (K2) `c6 (x6 - x4) - c2 (x2 - x5) = Delta_K (x5 - x4)`. -/
theorem k0_K2 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) :
    k0c6 x • (x 6 - x 4) - k0c2 x • (x 2 - x 5) = k0DK x • (x 5 - x 4) := by
  have h := k0_K1 F hkJ
  have hk := k0_Kaff_zero F hkJ
  have e1 : k0c2 x - oblX0 x 4 = k0DK x := by unfold k0c2 k0DK; ring
  have e2 : oblX0 x 5 - k0c6 x = -k0DK x := by
    have := k0_R1' F hkJ; unfold k0c6; linarith
  have : k0c6 x • (x 6 - x 4) - k0c2 x • (x 2 - x 5) - k0DK x • (x 5 - x 4) =
      (k0c6 x • x 6 + oblX0 x 4 • x 5 - (k0c2 x • x 2 + oblX0 x 5 • x 4)) +
        (oblX0 x 5 - k0c6 x + k0DK x) • x 4 + (k0c2 x - oblX0 x 4 - k0DK x) • x 5 := by module
  rw [sub_eq_zero.2 h, show oblX0 x 5 - k0c6 x + k0DK x = 0 by linarith,
    show k0c2 x - oblX0 x 4 - k0DK x = 0 by linarith, zero_smul, zero_smul] at this
  simpa using sub_eq_zero.1 (by simpa using this)


/-- (K3) `c6 f3(x6) = c2 f3(x2)`. -/
theorem k0_K3 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) :
    k0c6 x * F.f 3 (x 6) = k0c2 x * F.f 3 (x 2) := by
  have hk := k0_Kaff_zero F hkJ
  have e4 := fac_eval F 3 4
  have e5 := fac_eval F 3 5
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e4
  rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e5
  unfold k0c6 k0c2
  unfold k0Kaff at hk
  linear_combination (-oblX0 x 5) * e4 + oblX0 x 4 * e5 + F.f 3 (x 1) * hk

/-- (K4) the `e45`-components of (K1), (K2): with `T6 = <x6 - x4, e>`, `T2 = <x2 - x4, e>`, `L = <e, e>`,
`e = x5 - x4`: `c6 T6 + a4 L = c2 T2` and `c6 T6 - c2 (T2 - L) = Delta_K L`. -/
theorem k0_K4 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) :
    k0c6 x * ⟪x 6 - x 4, x 5 - x 4⟫ + oblX0 x 4 * ⟪x 5 - x 4, x 5 - x 4⟫ = k0c2 x * ⟪x 2 - x 4, x 5 - x 4⟫ ∧
    k0c6 x * ⟪x 6 - x 4, x 5 - x 4⟫ - k0c2 x * (⟪x 2 - x 4, x 5 - x 4⟫ - ⟪x 5 - x 4, x 5 - x 4⟫) =
      k0DK x * ⟪x 5 - x 4, x 5 - x 4⟫ := by
  have h1 := k0_K1 F hkJ
  have h2 := k0_K2 F hkJ
  have hk := k0_Kaff_zero F hkJ
  have hw : k0c6 x + oblX0 x 4 = k0c2 x + oblX0 x 5 := by
    have := k0_R2 x; linarith
  have v1 : k0c6 x • (x 6 - x 4) + oblX0 x 4 • (x 5 - x 4) = k0c2 x • (x 2 - x 4) := by
    have : k0c6 x • (x 6 - x 4) + oblX0 x 4 • (x 5 - x 4) - k0c2 x • (x 2 - x 4) =
        (k0c6 x • x 6 + oblX0 x 4 • x 5 - (k0c2 x • x 2 + oblX0 x 5 • x 4)) +
          (k0c2 x + oblX0 x 5 - k0c6 x - oblX0 x 4) • x 4 := by module
    rw [sub_eq_zero.2 h1, show k0c2 x + oblX0 x 5 - k0c6 x - oblX0 x 4 = 0 by linarith, zero_smul,
      add_zero] at this
    exact sub_eq_zero.1 this
  have v2 : k0c6 x • (x 6 - x 4) - k0c2 x • (x 2 - x 4) = (k0DK x - k0c2 x) • (x 5 - x 4) := by
    have : k0c6 x • (x 6 - x 4) - k0c2 x • (x 2 - x 4) - (k0DK x - k0c2 x) • (x 5 - x 4) =
        (k0c6 x • (x 6 - x 4) - k0c2 x • (x 2 - x 5) - k0DK x • (x 5 - x 4)) := by module
    rw [sub_eq_zero.2 h2] at this
    exact sub_eq_zero.1 (by simpa using this)
  have d1 := congrArg (fun v => ⟪v, x 5 - x 4⟫) v1
  have d2 := congrArg (fun v => ⟪v, x 5 - x 4⟫) v2
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at d1 d2
  exact ⟨by simp only [inner_sub_left]; linear_combination d1, by simp only [inner_sub_left]; linear_combination d2⟩

/-- (S48, `k = 4`) `a4 <N4, x2 - x5> = Delta_K (-f4(x2))`. -/
theorem k0_S48_4 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) :
    oblX0 x 4 * ⟪F.N 4, x 2 - x 5⟫ = k0DK x * (-F.f 4 (x 2)) := by
  have hk := k0_Kaff_zero F hkJ
  have e4 := fac_eval F 4 4
  have e5 := fac_eval F 4 5
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e5
  rw [F.inner_sub]
  unfold k0DK
  unfold k0Kaff at hk
  linear_combination (oblX0 x 5) * e4 - oblX0 x 4 * e5 - F.f 4 (x 1) * hk

/-- (S48, `k = 8`) `a4 <N8, x2 - x5> = Delta_K (-f8(x2))`. -/
theorem k0_S48_8 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) :
    oblX0 x 4 * ⟪F.N 8, x 2 - x 5⟫ = k0DK x * (-F.f 8 (x 2)) := by
  have hk := k0_Kaff_zero F hkJ
  have e4 := fac_eval F 8 4
  have e5 := fac_eval F 8 5
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  rw [F.zero 8 6 (by decide)] at e5
  rw [F.inner_sub]
  unfold k0DK
  unfold k0Kaff at hk
  linear_combination (oblX0 x 5) * e4 - oblX0 x 4 * e5 - F.f 8 (x 1) * hk

/-- (S48, `k = 2`, pi-image of `k = 4`) `a5 <N2, x6 - x4> = Delta_K (-f2(x6))`. -/
theorem k0_S48_2 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) :
    oblX0 x 5 * ⟪F.N 2, x 6 - x 4⟫ = k0DK x * (-F.f 2 (x 6)) := by
  have hk := k0_Kaff_zero F hkJ
  have hD := k0_R1' F hkJ
  have e4 := fac_eval F 2 4
  have e5 := fac_eval F 2 5
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e5
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e4
  rw [F.inner_sub, hD]
  unfold k0Kaff at hk
  linear_combination (-oblX0 x 5) * e4 + oblX0 x 4 * e5 + F.f 2 (x 1) * hk

/-- (S48, `k = 6`, pi-image of `k = 8`) `a5 <N6, x6 - x4> = Delta_K (-f6(x6))`. -/
theorem k0_S48_6 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) :
    oblX0 x 5 * ⟪F.N 6, x 6 - x 4⟫ = k0DK x * (-F.f 6 (x 6)) := by
  have hk := k0_Kaff_zero F hkJ
  have hD := k0_R1' F hkJ
  have e4 := fac_eval F 6 4
  have e5 := fac_eval F 6 5
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at e5
  rw [F.zero 6 2 (by decide)] at e4
  rw [F.inner_sub, hD]
  unfold k0Kaff at hk
  linear_combination (-oblX0 x 5) * e4 + oblX0 x 4 * e5 + F.f 6 (x 1) * hk


/-! ### (b) Facet letters of the view `4:603` = lex `(x6 - x4, x4 - x0, x4 - x3)` -/

/-- Level 0 of facet `0` (`012`): `<N0, x6 - x4> = (1 - c4) f0(x6)`; positive iff `c4 > 1`. -/
theorem k0_v4_f0 (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 0, x 6 - x 4⟫ = (1 - oblX6 x 4) * F.f 0 (x 6) := by
  have e4 := fac_eval F 0 4
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e4
  rw [F.inner_sub, e4]; ring

/-- `c4 > 1` from `Delta_K > 0` (pi-image of `b5 > 1`). -/
theorem k0_c4_gt_one (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hD : 0 < k0DK x) : 1 < oblX6 x 4 := by
  have T := M4.type24OfFac F
  have h5 : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hD' := k0_R1' F hkJ
  by_contra hh; push Not at hh
  nlinarith [mul_nonneg h5.le (sub_nonneg.2 hh), mul_pos (T.X0_pos (v := 4) (by decide)) hc5]

/-- Letters of `4:603` for `Delta_K > 0`: facets `0, 2, 6` are up at level 0. -/
theorem k0_v4_pos (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hD : 0 < k0DK x) :
    0 < ⟪F.N 0, x 6 - x 4⟫ ∧ 0 < ⟪F.N 2, x 6 - x 4⟫ ∧ 0 < ⟪F.N 6, x 6 - x 4⟫ := by
  have h5 : 0 < oblX0 x 5 := (M4.type24OfFac F).X0_pos (v := 5) (by decide)
  have c4 := k0_c4_gt_one F hkJ hD
  refine ⟨?_, ?_, ?_⟩
  · rw [k0_v4_f0]
    exact mul_pos_of_neg_of_neg (by linarith) (F.neg 0 6 (by decide))
  · have := k0_S48_2 F hkJ
    have : 0 < oblX0 x 5 * ⟪F.N 2, x 6 - x 4⟫ := by
      rw [this]; exact mul_pos hD (neg_pos.2 (F.neg 2 6 (by decide)))
    exact (mul_pos_iff_of_pos_left h5).1 this
  · have := k0_S48_6 F hkJ
    have : 0 < oblX0 x 5 * ⟪F.N 6, x 6 - x 4⟫ := by
      rw [this]; exact mul_pos hD (neg_pos.2 (F.neg 6 6 (by decide)))
    exact (mul_pos_iff_of_pos_left h5).1 this

/-! ### (c) The `Delta_K > 0` branch: rim `0 5 3 4` -/

theorem k0_lex_tri {a b c : ℝ} (hb : b ≠ 0) : LexPos3 a b c ∨ LexPos3 (-a) (-b) (-c) := by
  rcases lt_trichotomy a 0 with h | h | h
  · right; exact Or.inl (by linarith)
  · rcases lt_trichotomy b 0 with h' | h' | h'
    · right; exact Or.inr ⟨by rw [h]; simp, Or.inl (by linarith)⟩
    · exact absurd h' hb
    · left; exact Or.inr ⟨h, Or.inl h'⟩
  · left; exact Or.inl h

/-- **Mixed diagonals from the Radon identity**: `(s + t - 1) z0 + z3 = s z4 + t z5` (componentwise) and
`z4 <> z0` at the second level give one lex comparison in each direction between `{0, 3}` and `{4, 5}`. -/
theorem k0_mixed {z0 z3 z4 z5 : ℝ × ℝ × ℝ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (e1 : (s + t - 1) * z0.1 + z3.1 = s * z4.1 + t * z5.1)
    (e2 : (s + t - 1) * z0.2.1 + z3.2.1 = s * z4.2.1 + t * z5.2.1)
    (e3 : (s + t - 1) * z0.2.2 + z3.2.2 = s * z4.2.2 + t * z5.2.2) (hne : z4.2.1 ≠ z0.2.1) :
    (LexLt3 z0 z5 ∨ LexLt3 z0 z4 ∨ LexLt3 z3 z5 ∨ LexLt3 z3 z4) ∧
      (LexLt3 z5 z0 ∨ LexLt3 z4 z0 ∨ LexLt3 z5 z3 ∨ LexLt3 z4 z3) := by
  have hu : 0 < s + t - 1 := by linarith
  have hb : z4.2.1 - z0.2.1 ≠ 0 := sub_ne_zero.2 hne
  rcases k0_lex_tri (a := z4.1 - z0.1) (b := z4.2.1 - z0.2.1) (c := z4.2.2 - z0.2.2) hb with h | h
  · -- `z0 < z4`
    refine ⟨Or.inr (Or.inl h), ?_⟩
    have := lex_comb4 (P1 := z4.1 - z0.1) (P2 := z4.2.1 - z0.2.1) (P3 := z4.2.2 - z0.2.2)
      (X1 := z4.1 - z3.1) (X2 := z4.2.1 - z3.2.1) (X3 := z4.2.2 - z3.2.2)
      (Y1 := z5.1 - z0.1) (Y2 := z5.2.1 - z0.2.1) (Y3 := z5.2.2 - z0.2.2)
      (W1 := z5.1 - z3.1) (W2 := z5.2.1 - z3.2.1) (W3 := z5.2.2 - z3.2.2)
      (k0 := (s + t - 1) * s) (k1 := s) (k2 := (s + t - 1) * t) (k3 := t)
      (mul_pos hu hs) hs (mul_pos hu ht) ht (by linear_combination (-(s + t)) * e1)
      (by linear_combination (-(s + t)) * e2) (by linear_combination (-(s + t)) * e3) h
    rcases this with h | h | h
    · exact Or.inr (Or.inr (Or.inr (lexPos3_congr (by ring) (by ring) (by ring) h)))
    · exact Or.inl (lexPos3_congr (by ring) (by ring) (by ring) h)
    · exact Or.inr (Or.inr (Or.inl (lexPos3_congr (by ring) (by ring) (by ring) h)))
  · -- `z4 < z0`
    refine ⟨?_, Or.inr (Or.inl (lexPos3_congr (by ring) (by ring) (by ring) h))⟩
    have := lex_comb4 (P1 := -(z4.1 - z0.1)) (P2 := -(z4.2.1 - z0.2.1)) (P3 := -(z4.2.2 - z0.2.2))
      (X1 := z0.1 - z5.1) (X2 := z0.2.1 - z5.2.1) (X3 := z0.2.2 - z5.2.2)
      (Y1 := z3.1 - z4.1) (Y2 := z3.2.1 - z4.2.1) (Y3 := z3.2.2 - z4.2.2)
      (W1 := z3.1 - z5.1) (W2 := z3.2.1 - z5.2.1) (W3 := z3.2.2 - z5.2.2)
      (k0 := (s + t - 1) * s) (k1 := (s + t - 1) * t) (k2 := s) (k3 := t)
      (mul_pos hu hs) (mul_pos hu ht) hs ht (by linear_combination (s + t) * e1)
      (by linear_combination (s + t) * e2) (by linear_combination (s + t) * e3) h
    rcases this with h | h | h
    · exact Or.inl (lexPos3_congr (by ring) (by ring) (by ring) h)
    · exact Or.inr (Or.inr (Or.inr (lexPos3_congr (by ring) (by ring) (by ring) h)))
    · exact Or.inr (Or.inr (Or.inl (lexPos3_congr (by ring) (by ring) (by ring) h)))


def k0Rim0534 : ZMod 4 → Fin 7 := ![0, 5, 3, 4]
def k0U4 : Finset (Fin 9) := {0, 1, 2, 4, 5, 6, 7, 8}
def k0Dn4 : Finset (Fin 9) := {3}

/-- **Branch 1 of the K0 closer (`Delta_K > 0`)**: the view `4:603` = lex `(x6 - x4, x4 - x0, x4 - x3)` at
vertex `4`, rim `0 5 3 4`.  Facet signs from `S48` (`k0_v4_pos`), `RobUniLex` from the Radon identity
`(s + t - 1) x0 + x3 = s x4 + t x5` and `<x4 - x0, x4 - x0> > 0` at level 1 (no metric hypothesis). -/
theorem lexAny_of_v4603_pos {s t : ℝ} (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hD : 0 < k0DK x) : Gen.LexAny F := by
  obtain ⟨f0, f2, f6⟩ := k0_v4_pos F hkJ hD
  have hvec : x 3 + (s + t - 1) • x 0 = s • x 4 + t • x 5 := by
    have : x 3 + (s + t - 1) • x 0 - (s • x 4 + t • x 5) = (x 3 - x 0) - (s • (x 4 - x 0) + t • (x 5 - x 0)) := by
      module
    rw [hdec, sub_self] at this
    exact sub_eq_zero.1 this
  have rad : ∀ w : ℝ³, (s + t - 1) * ⟪x 0, w⟫ + ⟪x 3, w⟫ = s * ⟪x 4, w⟫ + t * ⟪x 5, w⟫ := by
    intro w
    have := congrArg (fun v => ⟪v, w⟫) hvec
    simp only [inner_add_left, real_inner_smul_left] at this
    linarith
  have hne : ⟪x 4, x 4 - x 0⟫ ≠ ⟪x 0, x 4 - x 0⟫ := by
    have hp : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
    rw [inner_sub_left] at hp
    intro h; linarith
  have M := k0_mixed (z0 := lexZ F ![.pair 6 4, .pair 4 0, .pair 4 3] ![0, 0, 0] 0)
    (z3 := lexZ F ![.pair 6 4, .pair 4 0, .pair 4 3] ![0, 0, 0] 3)
    (z4 := lexZ F ![.pair 6 4, .pair 4 0, .pair 4 3] ![0, 0, 0] 4)
    (z5 := lexZ F ![.pair 6 4, .pair 4 0, .pair 4 3] ![0, 0, 0] 5) hs ht hst
    (rad (x 6 - x 4)) (rad (x 4 - x 0)) (rad (x 4 - x 3)) hne
  exact lexAny_of_view F ![.pair 6 4, .pair 4 0, .pair 4 3] ![0, 0, 0] k0Rim0534 k0U4 k0Dn4
    [(0, 0, .pos), (2, 0, .pos), (6, 0, .pos)] ⟨f0, f2, f6⟩ [] trivial [] trivial
    [[(0, 5), (0, 4), (3, 5), (3, 4)], [(5, 0), (4, 0), (5, 3), (4, 3)]] ⟨M.1, M.2⟩ (by decide)

end Minimality.T24.OSpec
