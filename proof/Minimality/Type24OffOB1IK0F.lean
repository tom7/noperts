module

public import Minimality.Type24OffOB1IK0E

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the edge-12 view with derived unimodality letters on the K0 tie (job K0EDGE)

nopert229 notes/RESMAP-OFFOB1.md section K0EDGE.

**`E2EView`** = `(x 2 - x 1, x 2 - x 6, x 2 - x 3)`: level 1 along the polytope edge `1 2`, level 2 along `d = x 2 - x 6`
(parallel to the edge `4 5` on `kJ = 0 ∩ S3`), level 3 along the edge `2 3`.  Every facet sign is membership or an
identity: `012` edge-on, up at level 2 (`2` on, `6` off); `126` edge-on at levels 1 and 2, up at level 3; `016` down,
`025`, `235`, `236` up; `046` down (`e12_f4`); `0345` down, edge-on at levels 1 and 2 exactly when `a4 = 1` (level 2 is
`S3`), then down at level 3; `346` not up along `x 2 - x 1` is down at level 2 (`6` on, `2` off).  The facet pattern is
that of `E12View`; the gain is in the rim: instead of the `E12View` order letters, only robust unimodality is asked,
by excluding second valleys.  Rim `0 1 6 3 5` (`346` not up), heights `ψ v = ⟪x v, x 2 - x 1⟫`:
* `1` below `0` is `g = ⟪x 0 - x 1, x 2 - x 1⟫ > 0`;
* `5` is not a valley (`5` above `0` or above `3`), DERIVED from `kJ = 0`, `S3`, `a4 ≥ 1`, the frame bracket and the
  decomposition of `x 3` (`k0f_five`): if `5 ≤ 0, 3` then `s (ψ4 - ψ5) ≥ 0`, so `λ (p - m) ≤ 0`, `m ≥ p`, and
  `ψ5 - ψ0 = (a - 1) g + b5 p + c5 m > 0`;
* `1` and `3` are not both valleys (`6` below `1` or below `3`), DERIVED from `m ≤ p` and `CbarIn` (`k0f_six`):
  `m ≥ 0` gives `ψ3 - ψ6 = a3 g + b3 (p - m) + (b3 + c3 - 1) m > 0`.
Then the valleys lie in `{1, 6}` or `{6, 3}`, adjacent pairs: one valley.  Rim `0 1 6 4 3 5` (`346` up): `5` not a
valley (derived, same lemma); `3` not a valley and "not both `1` and `4` valleys" stay letters (`K0E2Res`).
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IK0F
open Minimality.LexCell Minimality.T24.ViewGen

/-- The `E2EView` levels `(x 2 - x 1, x 2 - x 6, x 2 - x 3)`. -/
def levE2E : Fin 3 → Lev := ![.pair 2 1, .pair 2 6, .pair 2 3]

/-- `0345` lex-down in `E2EView` (`S3`, `a4 ≥ 1`). -/
theorem e2e_f3 (F : S0xFac 9 s0x_S24 x) (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) :
    FacLex F levE2E (fun _ => 0) 3 false := by
  have hle := s3_f3_le F hS3 h4
  have n2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have z3 : F.f 3 (x 3) = 0 := F.zero 3 3 (by decide)
  show LexPos3 (-⟪F.N 3, x 2 - x 1⟫) (-⟪F.N 3, x 2 - x 6⟫) (-⟪F.N 3, x 2 - x 3⟫)
  rw [F.inner_sub, F.inner_sub, F.inner_sub, z3, ← hS3]
  rcases hle.lt_or_eq with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, Or.inr ⟨by ring, by linarith⟩⟩

/-- `346` lex-down in `E2EView` when it is not up along `x 2 - x 1`. -/
theorem e2e_f8dn (F : S0xFac 9 s0x_S24 x) (h8 : ⟪F.N 8, x 2 - x 1⟫ ≤ 0) :
    FacLex F levE2E (fun _ => 0) 8 false := by
  have n2 : F.f 8 (x 2) < 0 := F.neg 8 2 (by decide)
  have z6 : F.f 8 (x 6) = 0 := F.zero 8 6 (by decide)
  show LexPos3 (-⟪F.N 8, x 2 - x 1⟫) (-⟪F.N 8, x 2 - x 6⟫) (-⟪F.N 8, x 2 - x 3⟫)
  rw [F.inner_sub 8 2 6, z6]
  rcases h8.lt_or_eq with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩

theorem e2eB_ok : viewOK levE2E rimEB UEB DnEB [(4, 0, .neg)]
    [[(1, 0, 0, .neg)], [(0, 5, 0, .neg), (3, 5, 0, .neg)], [(6, 1, 0, .neg), (6, 3, 0, .neg)]]
    [(3, false), (8, false)] [] = true := by
  decide

/-- Rim `0 1 6 4 3 5`: the letters are lex facts (`lr`), since their clauses contain contradictory choices. -/
theorem e2eA_ok : viewOK levE2E rimE12A UE12A DnE12A [(4, 0, .neg), (8, 0, .pos)] [] [(3, false)]
    [[(1, 0)], [(0, 5), (3, 5)], [(4, 3), (5, 3)], [(6, 1), (6, 4), (3, 4)]] = true := by
  decide

/-- Negative control: rim `0 1 6 3 5` without "`5` not a valley" fails. -/
example : viewOK levE2E rimEB UEB DnEB [(4, 0, .neg)]
    [[(1, 0, 0, .neg)], [(6, 1, 0, .neg), (6, 3, 0, .neg)]] [(3, false), (8, false)] [] = false := by
  decide

/-- Negative control: rim `0 1 6 3 5` without "not both `1` and `3` valleys" fails. -/
example : viewOK levE2E rimEB UEB DnEB [(4, 0, .neg)]
    [[(1, 0, 0, .neg)], [(0, 5, 0, .neg), (3, 5, 0, .neg)]] [(3, false), (8, false)] [] = false := by
  decide

/-- Negative control: rim `0 1 6 4 3 5` without "not both `1` and `4` valleys" fails. -/
example : viewOK levE2E rimE12A UE12A DnE12A [(4, 0, .neg), (8, 0, .pos)] [] [(3, false)]
    [[(1, 0)], [(0, 5), (3, 5)], [(4, 3), (5, 3)]] = false := by
  decide

/-- **`E2EView`: the edge-12 view with unimodality letters** (`S3`, `a4 ≥ 1`).  Heights `ψ v = ⟪x v, x 2 - x 1⟫`:
`1` below `0`; `5` not a valley; and either `346` not up and "`6` below `1` or `3`", or `346` up, "`3` not a valley"
and "`6` below `1` or `4`, or `3` below `4`". -/
theorem lexAny_of_e2e (F : S0xFac 9 s0x_S24 x) (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (h10 : ⟪x 1, x 2 - x 1⟫ < ⟪x 0, x 2 - x 1⟫)
    (h5 : ⟪x 0, x 2 - x 1⟫ < ⟪x 5, x 2 - x 1⟫ ∨ ⟪x 3, x 2 - x 1⟫ < ⟪x 5, x 2 - x 1⟫)
    (hR : (⟪F.N 8, x 2 - x 1⟫ ≤ 0 ∧ (⟪x 6, x 2 - x 1⟫ < ⟪x 1, x 2 - x 1⟫ ∨ ⟪x 6, x 2 - x 1⟫ < ⟪x 3, x 2 - x 1⟫)) ∨
      (0 < ⟪F.N 8, x 2 - x 1⟫ ∧
        (⟪x 4, x 2 - x 1⟫ < ⟪x 3, x 2 - x 1⟫ ∨ ⟪x 5, x 2 - x 1⟫ < ⟪x 3, x 2 - x 1⟫) ∧
        (⟪x 6, x 2 - x 1⟫ < ⟪x 1, x 2 - x 1⟫ ∨ ⟪x 6, x 2 - x 1⟫ < ⟪x 4, x 2 - x 1⟫ ∨
          ⟪x 3, x 2 - x 1⟫ < ⟪x 4, x 2 - x 1⟫))) :
    Gen.LexAny F := by
  have f3 := e2e_f3 F hS3 h4
  have f4 := e12_f4 F h4
  rcases hR with ⟨h8, h6⟩ | ⟨h8, h3, h14⟩
  · exact lexAny_of_view F levE2E (fun _ => 0) rimEB UEB DnEB [(4, 0, .neg)] f4
      [[(1, 0, 0, .neg)], [(0, 5, 0, .neg), (3, 5, 0, .neg)], [(6, 1, 0, .neg), (6, 3, 0, .neg)]] ⟨h10, h5, h6⟩
      [(3, false), (8, false)] ⟨f3, e2e_f8dn F h8⟩ [] trivial e2eB_ok
  · exact lexAny_of_view F levE2E (fun _ => 0) rimE12A UE12A DnE12A [(4, 0, .neg), (8, 0, .pos)] ⟨f4, h8⟩
      [] trivial [(3, false)] f3 [[(1, 0)], [(0, 5), (3, 5)], [(4, 3), (5, 3)], [(6, 1), (6, 4), (3, 4)]]
      ⟨lexLt3_of_lt h10, h5.imp lexLt3_of_lt lexLt3_of_lt, h3.imp lexLt3_of_lt lexLt3_of_lt,
        h14.imp lexLt3_of_lt (Or.imp lexLt3_of_lt lexLt3_of_lt)⟩ e2eA_ok

/-! ### The derived letters -/

/-- **`K0F5`: `5` is not a valley along `x 2 - x 1`** on `kJ = 0 ∩ S3` (`a4 ≥ 1`, the frame bracket, `g ≥ 0`, the
decomposition `x 3 - x 0 = s (x 4 - x 0) + t (x 5 - x 0)`, `s > 0`, `s + t > 1`).  No metric letter beyond `g ≥ 0`. -/
theorem k0f_five (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) {s t : ℝ} (hs0 : 0 < s) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hg : 0 ≤ ⟪x 0 - x 1, x 2 - x 1⟫) :
    ⟪x 0, x 2 - x 1⟫ < ⟪x 5, x 2 - x 1⟫ ∨ ⟪x 3, x 2 - x 1⟫ < ⟪x 5, x 2 - x 1⟫ := by
  have T := M4.type24OfFac F
  have hA := k0_a45_of_s3 F hkJ hS3 h4
  have hk := kJ_obl F hkJ
  have hb5 : 0 < oblX2 x 5 := T.X2_pos (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have hA0 : 0 < oblX0 x 4 := by linarith
  have hσ : oblX2 x 5 + oblX6 x 5 = oblX2 x 4 + oblX6 x 4 := by
    rw [← hA] at hk
    have := mul_left_cancel₀ hA0.ne' hk
    linarith
  have hlam : 0 < oblX2 x 5 - oblX2 x 4 := by
    rw [← hA] at b3
    have : 0 < oblX0 x 4 * (oblX2 x 5 - oblX2 x 4) := by linarith
    exact pos_of_mul_pos_right this hA0.le
  have hp := e12_p_pos F
  have r4 := e12_dpsi F 4
  have r5 := e12_dpsi F 5
  have r0 : ⟪x 0, x 2 - x 1⟫ - ⟪x 1, x 2 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ := (inner_sub_left _ _ _).symm
  have e3 : ⟪x 3, x 2 - x 1⟫ - ⟪x 0, x 2 - x 1⟫ =
      s * (⟪x 4, x 2 - x 1⟫ - ⟪x 0, x 2 - x 1⟫) + t * (⟪x 5, x 2 - x 1⟫ - ⟪x 0, x 2 - x 1⟫) := by
    have := congrArg (fun v => ⟪v, x 2 - x 1⟫) hdec
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at this
    exact this
  rw [← hA] at r5
  set g := ⟪x 0 - x 1, x 2 - x 1⟫
  set p := ⟪x 2 - x 1, x 2 - x 1⟫
  set m := ⟪x 6 - x 1, x 2 - x 1⟫
  -- ψ5 - ψ4 = λ (p - m)
  have h54 : ⟪x 5, x 2 - x 1⟫ - ⟪x 4, x 2 - x 1⟫ = (oblX2 x 5 - oblX2 x 4) * (p - m) := by
    linear_combination r5 - r4 + m * hσ
  by_contra hc
  push Not at hc
  obtain ⟨h50, h53⟩ := hc
  -- s (ψ4 - ψ5) = (ψ3 - ψ5) - (s + t - 1) (ψ5 - ψ0) ≥ 0
  have hs45 : 0 ≤ s * (⟪x 4, x 2 - x 1⟫ - ⟪x 5, x 2 - x 1⟫) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s + t - 1)
      (by linarith : (0 : ℝ) ≤ ⟪x 0, x 2 - x 1⟫ - ⟪x 5, x 2 - x 1⟫)]
  have h45 : 0 ≤ ⟪x 4, x 2 - x 1⟫ - ⟪x 5, x 2 - x 1⟫ := nonneg_of_mul_nonneg_right (by linarith) hs0
  have hpm : p ≤ m := by
    by_contra h; push Not at h
    nlinarith [mul_pos hlam (by linarith : (0 : ℝ) < p - m)]
  -- ψ5 - ψ0 = (a - 1) g + b5 p + c5 m > 0
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ oblX0 x 4 - 1) hg, mul_pos hb5 hp,
    mul_pos hc5 (by linarith : (0 : ℝ) < m)]

/-- **`K0F6`: `1` and `3` are not both valleys along `x 2 - x 1`** (`g > 0`, `m ≤ p`, `CbarIn`): `6` below `1`, or
`m ≥ 0` and `ψ3 - ψ6 = a3 g + b3 (p - m) + (b3 + c3 - 1) m > 0`. -/
theorem k0f_six (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hg : 0 < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hmp : ⟪x 6 - x 1, x 2 - x 1⟫ ≤ ⟪x 2 - x 1, x 2 - x 1⟫) :
    ⟪x 6, x 2 - x 1⟫ < ⟪x 1, x 2 - x 1⟫ ∨ ⟪x 6, x 2 - x 1⟫ < ⟪x 3, x 2 - x 1⟫ := by
  have T := M4.type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (by decide)
  have hb3 : 0 < oblX2 x 3 := T.X2_pos (by decide)
  have hbc := cbar_b3c3 F hC
  have r3 := e12_dpsi F 3
  have r6 := e12_dpsi6 (x := x)
  rcases lt_or_ge ⟪x 6 - x 1, x 2 - x 1⟫ 0 with hm | hm
  · left; linarith
  · right
    nlinarith [mul_pos ha3 hg, mul_nonneg hb3.le (by linarith : (0 : ℝ) ≤
      ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 6 - x 1, x 2 - x 1⟫), mul_nonneg (by linarith : (0 : ℝ) ≤
        oblX2 x 3 + oblX6 x 3 - 1) hm]

/-- **`K0E2B`: on `kJ = 0 ∩ S3` with `g > 0`, `m ≤ p` and `346` not up along `x 2 - x 1`, `E2EView` closes.** -/
theorem lexAny_of_k0e2B (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) {s t : ℝ} (hs0 : 0 < s) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hg : 0 < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hmp : ⟪x 6 - x 1, x 2 - x 1⟫ ≤ ⟪x 2 - x 1, x 2 - x 1⟫) (h8 : ⟪F.N 8, x 2 - x 1⟫ ≤ 0) : Gen.LexAny F := by
  have r0 : ⟪x 0, x 2 - x 1⟫ - ⟪x 1, x 2 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ := (inner_sub_left _ _ _).symm
  exact lexAny_of_e2e F hS3 h4 (by linarith) (k0f_five F hkJ hS3 h4 b3 hs0 hst hdec hg.le)
    (Or.inl ⟨h8, k0f_six F hC hg hmp⟩)

/-! ### The residue -/

/-- What a residue point satisfies on `kJ = 0 ∩ S3` after `E2EView` (the `0 / 1` tie is NOT used, so this holds on
all of `kJ = 0 ∩ S3`): `g ≤ 0` or `p < m`, or `346` is up along `x 2 - x 1` and a rim-A letter fails: `3` is a valley
(`3 ≤ 4, 5`) or `1` and `4` are both valleys (`1 ≤ 6`, `4 ≤ 6`, `4 ≤ 3`). -/
def K0E2Res (F : S0xFac 9 s0x_S24 x) : Prop :=
  det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 → F.f 3 (x 2) = F.f 3 (x 6) →
    (⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 ∨ ⟪x 2 - x 1, x 2 - x 1⟫ < ⟪x 6 - x 1, x 2 - x 1⟫) ∨
      (0 < ⟪F.N 8, x 2 - x 1⟫ ∧
        ((⟪x 3, x 2 - x 1⟫ ≤ ⟪x 4, x 2 - x 1⟫ ∧ ⟪x 3, x 2 - x 1⟫ ≤ ⟪x 5, x 2 - x 1⟫) ∨
          (⟪x 1, x 2 - x 1⟫ ≤ ⟪x 6, x 2 - x 1⟫ ∧ ⟪x 4, x 2 - x 1⟫ ≤ ⟪x 6, x 2 - x 1⟫ ∧
            ⟪x 4, x 2 - x 1⟫ ≤ ⟪x 3, x 2 - x 1⟫)))

/-- **Off the lex cells the K0 tie leaves only `K0E2Res`** (`lexAny_of_e2e`, `k0f_five`, `k0f_six`). -/
theorem k0E2Res_of (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (h4 : 1 ≤ oblX0 x 4)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) {s t : ℝ} (hs0 : 0 < s) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hL : ¬ Gen.LexAny F) : K0E2Res F := by
  intro hkJ hS3
  rcases le_or_gt ⟪x 0 - x 1, x 2 - x 1⟫ 0 with hg | hg
  · exact Or.inl (Or.inl hg)
  rcases lt_or_ge ⟪x 2 - x 1, x 2 - x 1⟫ ⟪x 6 - x 1, x 2 - x 1⟫ with hm | hm
  · exact Or.inl (Or.inr hm)
  right
  rcases le_or_gt ⟪F.N 8, x 2 - x 1⟫ 0 with h8 | h8
  · exact absurd (lexAny_of_k0e2B F hC hkJ hS3 h4 b3 hs0 hst hdec hg hm h8) hL
  refine ⟨h8, ?_⟩
  by_contra hc
  simp only [not_or, not_and, not_le] at hc
  obtain ⟨h3, h14⟩ := hc
  have r0 : ⟪x 0, x 2 - x 1⟫ - ⟪x 1, x 2 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ := (inner_sub_left _ _ _).symm
  apply hL
  refine lexAny_of_e2e F hS3 h4 (by linarith) (k0f_five F hkJ hS3 h4 b3 hs0 hst hdec hg.le) (Or.inr ⟨h8, ?_, ?_⟩)
  · rcases lt_or_ge ⟪x 4, x 2 - x 1⟫ ⟪x 3, x 2 - x 1⟫ with h | h
    · exact Or.inl h
    · exact Or.inr (h3 h)
  · rcases lt_or_ge ⟪x 6, x 2 - x 1⟫ ⟪x 1, x 2 - x 1⟫ with h | h
    · exact Or.inl h
    rcases lt_or_ge ⟪x 6, x 2 - x 1⟫ ⟪x 4, x 2 - x 1⟫ with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h14 h h'))

/-- `Q45ResWR28` with the `E2EView` leftover on the K0 tie. -/
def Q45ResWR30 (F : S0xFac 9 s0x_S24 x) : Prop := Q45ResWR28 F ∧ K0E2Res F

/-- **`Q45ResWR28 ⊆ Q45ResWR30`** off the lex cells, under `CbarIn`, the corner and the frame bracket (the
decomposition comes from `Q45ResWR19`). -/
theorem q45ResWR30_of_R28 {F : S0xFac 9 s0x_S24 x} (hC : CbarIn x) (h4 : 1 ≤ oblX0 x 4)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hL : ¬ Gen.LexAny F) (h : Q45ResWR28 F) :
    Q45ResWR30 F := by
  obtain ⟨s, t, hs, -, hst, hd, -⟩ := h.1.1.1.2
  exact ⟨h, k0E2Res_of F hC h4 b3 hs hst hd hL⟩

/-- [OPEN] **The special piece after K0EDGE, Rupert form**: `OpenSpecialR28` with `Q45ResWR30` in place of
`Q45ResWR28` (equivalent to it: `openSpecialR30_iff_R28`). -/
def OpenSpecialR30 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR30 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR30 ↔ OpenSpecialR28` (`q45ResWR30_of_R28` with `CbarIn` and `¬ LexAny` from
`HoleFull`). -/
theorem openSpecialR30_iff_R28 : OpenSpecialR30 ↔ OpenSpecialR28 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR30_of_R28 hF.1.1 h4 b3 hF.1.2.2.2.1 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR30 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R30 (h : OpenSpecialR30) : OpenSpecialQU :=
  openSpecialQU_of_R28 (openSpecialR30_iff_R28.1 h)

/-- [PROVED] Generic + special (after K0EDGE) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R30 (h1 : OpenOB1) (h2 : OpenSpecialR30) : Open24Rupert :=
  open24Rupert_of_split_R28 h1 (openSpecialR30_iff_R28.1 h2)

end IK0F

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR30` (K0EDGE). -/
theorem open24Rupert_of_cellCoverEmpty28_R30 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR30) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R28 hN (OSpec.openSpecialR30_iff_R28.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR30`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R30 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR30) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R28 hN (OSpec.openSpecialR30_iff_R28.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR30`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R30 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR30) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R28 hN (OSpec.openSpecialR30_iff_R28.1 hS)

end Minimality.T24.Cell
