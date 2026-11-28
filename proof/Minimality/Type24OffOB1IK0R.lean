module

public import Minimality.Type24OffOB1IK0Q

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the V1 pair rim rule on the `a4 = 1` face of the K0 tie (job K0V1, Carbon A99 Part 2)

nopert229 notes/RESMAP-OFFOB1.md section K0V1.

On `T = kJ = 0 ∩ S3` with the tie `⟪x 0 - x 1, x 2 - x 6⟫ = 0`, `a4 = 1` (so `a3 = a4 = a5 = 1`) and `zK 4 > 0`,
write `h v = ⟪x v, x 1 - x 6⟫`, `G = ⟪e0, e6⟫ = ⟪e0, e2⟫`, `m = ⟪e2, e6⟫`, `q = |e6|²` (`e v = x v - x 1`).  Then
`h0 - h1 = -G`, `h2 - h1 = -m`, `h6 - h1 = -q`, `h2 - h6 = Z > 0` (`S Z = zK 4 + b4 |d|²`), `h5 - h0 = -(b5 m + c5 q)`,
`h4 - h0 = -(b4 m + c4 q)`, `h5 - h4 = λ Z`, `h3 - h5 = -((σ - 1) S q + (b5 - b3) Z)` and
`h3 - h4 = (σ - 1)(h4 - h0) + t (h5 - h4)` (A99 Thm 2.1).  The repaired rule (A99 Thm 2.3, `k0r_v1rim`):
* `m > 0` and `2 < 5` in `V1'`: `V1'` (rim `0 1 6 2 5`: `6 < 1`, `6 < 2 < 5 < 0`);
* `m ≤ 0` (then `G > 0` by `¬ OB1`): `V1` (rim `0 1 2 5 3 4`: `0 < 1 < 2`, `3 < 5`, `4 < 0` or `4 < 3`);
* `m > 0` and `5 < 2` in `V1`: `V1` (`2 < 1`, `5 < 2`, `3 < 5`, `4 < 5`, `4 < 0`).
So `K0V1Rim` holds off the codimension-2 double tie `K0DT` (`m > 0`, `h2 = h5`, `⟪x 5 - x 2, x 5 - x 3⟫ = 0`).
On `K0DT` the edge `x 5 - x 2` is orthogonal to the parallel planes `126`, `0345`; with `λ = b5 - b4 > 1` the vertical
view `VT = (x 5 - x 2, x 1 - x 2, x 0 - x 1)` (only `0345` up, rim `0 4 3 5`) is a lex cell (`k0r_dtv`).  Residue
`K0R0Res` (`K0DT` and `λ ≤ 1`; there `046`, `346` are up or vertical along `x 5 - x 2`), chain `OpenSpecialR49`.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IK0R
open Minimality.LexCell Minimality.T24.ViewGen

/-! ### The double tie -/

/-- **The double tie of the V1 pair** (Carbon A99 Thm 2.2(2)): `m = ⟪e2, e6⟫ > 0`, `2` and `5` level along
`x 1 - x 6` and along `x 5 - x 3`. -/
def K0DT (x : Fin 7 → ℝ³) : Prop :=
  0 < ⟪x 2 - x 1, x 6 - x 1⟫ ∧ ⟪x 2, x 1 - x 6⟫ = ⟪x 5, x 1 - x 6⟫ ∧ ⟪x 5 - x 2, x 5 - x 3⟫ = 0

/-! ### Lex comparisons in the V1 pair -/

theorem k0r_lt1 (F : S0xFac 9 s0x_S24 x) {L : Fin 3 → Lev} (hL : L 0 = .pair 1 6) {a b : Fin 7}
    (h : ⟪x a, x 1 - x 6⟫ < ⟪x b, x 1 - x 6⟫) : LexLt3 (lexZ F L ![0, 0, 0] a) (lexZ F L ![0, 0, 0] b) := by
  left; simp only [lexZ, hL, Lev.vec]; linarith

theorem k0r_lt2 (F : S0xFac 9 s0x_S24 x) {L : Fin 3 → Lev} (hL : L 0 = .pair 1 6) (hL1 : L 1 = .pair 5 3)
    {a b : Fin 7} (h : ⟪x a, x 1 - x 6⟫ = ⟪x b, x 1 - x 6⟫) (h2 : ⟪x a, x 5 - x 3⟫ < ⟪x b, x 5 - x 3⟫) :
    LexLt3 (lexZ F L ![0, 0, 0] a) (lexZ F L ![0, 0, 0] b) := by
  right; simp only [lexZ, hL, hL1, Lev.vec]; exact ⟨by linarith, Or.inl (by linarith)⟩

/-! ### The depth identities along `x 1 - x 6` (A99 Thm 2.1) -/

/-- The level-1 and level-2 facts of the V1 pair on the `a4 = 1` face. -/
theorem k0r_dep (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (hA : oblX0 x 4 = 1)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hb2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) {s t : ℝ} (ht : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (hz4 : 0 < zK x 4) :
    ⟪x 0, x 1 - x 6⟫ - ⟪x 1, x 1 - x 6⟫ = -⟪x 0 - x 1, x 6 - x 1⟫ ∧
    ⟪x 2, x 1 - x 6⟫ - ⟪x 1, x 1 - x 6⟫ = -⟪x 2 - x 1, x 6 - x 1⟫ ∧
    ⟪x 6, x 1 - x 6⟫ < ⟪x 1, x 1 - x 6⟫ ∧ ⟪x 6, x 1 - x 6⟫ < ⟪x 2, x 1 - x 6⟫ ∧
    (0 ≤ ⟪x 2 - x 1, x 6 - x 1⟫ → ⟪x 5, x 1 - x 6⟫ < ⟪x 0, x 1 - x 6⟫) ∧
    (0 ≤ ⟪x 2 - x 1, x 6 - x 1⟫ → ⟪x 4, x 1 - x 6⟫ < ⟪x 0, x 1 - x 6⟫) ∧
    ⟪x 4, x 1 - x 6⟫ < ⟪x 5, x 1 - x 6⟫ ∧ ⟪x 3, x 1 - x 6⟫ < ⟪x 5, x 1 - x 6⟫ ∧
    (⟪x 4, x 1 - x 6⟫ < ⟪x 0, x 1 - x 6⟫ ∨ ⟪x 4, x 1 - x 6⟫ < ⟪x 3, x 1 - x 6⟫) ∧
    (⟪x 2 - x 1, x 6 - x 1⟫ = 0 → ⟪x 1, x 5 - x 3⟫ < ⟪x 2, x 5 - x 3⟫) := by
  have T := M4.type24OfFac F
  obtain ⟨hA5, hc5e, hl, ha3, hb3, hc3⟩ := k0o_frame F hkJ hS3 hA.ge hbr hdec
  rw [hA] at hA5 ha3
  have ha3' : oblX0 x 3 = 1 := by rw [ha3]; ring
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hb5 : 0 < oblX2 x 5 := T.X2_pos (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (by decide)
  rw [ha3', hA5] at hb2
  have hb53 : 0 < oblX2 x 5 - oblX2 x 3 := by linarith
  have hq0 : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr fun h => absurd (T.inj h) (by decide))
  have hp0 : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr fun h => absurd (T.inj h) (by decide))
  have neg : ∀ v : Fin 7, ⟪x v, x 1 - x 6⟫ - ⟪x 1, x 1 - x 6⟫ = -⟪x v - x 1, x 6 - x 1⟫ := fun v => by
    rw [← inner_sub_left, show x 1 - x 6 = -(x 6 - x 1) by abel, inner_neg_right]
  have r : ∀ v : Fin 7, ⟪x v, x 1 - x 6⟫ - ⟪x 1, x 1 - x 6⟫ = -(oblX0 x v * ⟪x 0 - x 1, x 6 - x 1⟫ +
      oblX2 x v * ⟪x 2 - x 1, x 6 - x 1⟫ + oblX6 x v * ⟪x 6 - x 1, x 6 - x 1⟫) := fun v => by
    rw [neg, rep_inner F v]
  have r0 := neg 0
  have r2 := neg 2
  have r6 := neg 6
  have r3 := r 3
  have r4 := r 4
  have r5 := r 5
  rw [ha3'] at r3
  rw [hA] at r4
  rw [hA5] at r5
  -- `Z = q - m > 0` from `zK 4 > 0`
  have hZ : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ := by
    have e := rep_inner F 4 (x 6 - x 2)
    have d0 : ⟪x 0 - x 1, x 6 - x 2⟫ = 0 := by
      rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_right, h01, neg_zero]
    have e2 : ⟪x 2 - x 1, x 6 - x 2⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫ := by
      rw [show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel, inner_sub_right]
    have e6 : ⟪x 6 - x 1, x 6 - x 2⟫ = ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ := by
      rw [show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel, inner_sub_right, real_inner_comm (x 2 - x 1)]
    have hz : zK x 4 = ⟪x 4 - x 1, x 6 - x 2⟫ := by
      simp only [zK]
      rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, inner_sub_left, d0, sub_zero]
    have hD := k0k_D F
    have hL : ⟪x 6 - x 2, x 6 - x 2⟫ = ⟪x 6 - x 1, x 6 - x 2⟫ - ⟪x 2 - x 1, x 6 - x 2⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    have key : (oblX2 x 4 + oblX6 x 4) * (⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫) =
        zK x 4 + oblX2 x 4 * ⟪x 6 - x 2, x 6 - x 2⟫ := by
      rw [hz, e, hL, d0, e2, e6]; ring
    have h0 : 0 < (oblX2 x 4 + oblX6 x 4) * (⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫) := by
      rw [key]; nlinarith [mul_pos hb4 hD]
    exact pos_of_mul_pos_right h0 (by linarith)
  have lev2 : ⟪x 2, x 5 - x 3⟫ - ⟪x 1, x 5 - x 3⟫ = (oblX2 x 5 - oblX2 x 3) * ⟪x 2 - x 1, x 2 - x 1⟫ +
      (oblX6 x 5 - oblX6 x 3) * ⟪x 2 - x 1, x 6 - x 1⟫ := by
    have e5 := rep_inner F 5 (x 2 - x 1)
    have e3 := rep_inner F 3 (x 2 - x 1)
    rw [hA5] at e5
    rw [ha3'] at e3
    have c6 : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
    rw [c6] at e5 e3
    have : ⟪x 2, x 5 - x 3⟫ - ⟪x 1, x 5 - x 3⟫ = ⟪x 5 - x 1, x 2 - x 1⟫ - ⟪x 3 - x 1, x 2 - x 1⟫ := by
      rw [← inner_sub_left, ← inner_sub_left, real_inner_comm]; congr 1; abel
    rw [this, e5, e3]; ring
  generalize ⟪x 0 - x 1, x 6 - x 1⟫ = G at *
  generalize ⟪x 2 - x 1, x 6 - x 1⟫ = m at *
  generalize ⟪x 6 - x 1, x 6 - x 1⟫ = q at *
  have hst' : 0 < s + t - 1 := by linarith
  have hS : oblX2 x 3 + oblX6 x 3 = (s + t) * (oblX2 x 4 + oblX6 x 4) := by rw [hb3, hc3]; ring
  refine ⟨r0, r2, by linarith, by linarith, fun h => ?_, fun h => ?_, ?_, ?_, ?_, fun h => ?_⟩
  · linarith [mul_nonneg hb5.le h, mul_pos hc5 hq0]
  · linarith [mul_nonneg hb4.le h, mul_pos hc4 hq0]
  · -- `h5 - h4 = λ Z`
    have : oblX2 x 5 * m + oblX6 x 5 * q - (oblX2 x 4 * m + oblX6 x 4 * q) = -(oblX2 x 5 - oblX2 x 4) * (q - m) := by
      rw [hc5e]; ring
    linarith [mul_pos hl hZ]
  · -- `h3 - h5 = -((σ - 1) S q + (b5 - b3) Z)`
    have : oblX2 x 3 * m + oblX6 x 3 * q - (oblX2 x 5 * m + oblX6 x 5 * q) =
        (s + t - 1) * (oblX2 x 4 + oblX6 x 4) * q + (oblX2 x 5 - oblX2 x 3) * (q - m) := by
      rw [hc5e]; linear_combination q * hS
    linarith [mul_pos (mul_pos hst' (add_pos hb4 hc4)) hq0, mul_pos hb53 hZ]
  · -- `h3 - h4 = (σ - 1)(h4 - h0) + t (h5 - h4)`
    have dd := congrArg (fun w => ⟪w, x 1 - x 6⟫) hdec
    simp only [inner_add_left, real_inner_smul_left, inner_sub_left] at dd
    have h54 : oblX2 x 5 * m + oblX6 x 5 * q - (oblX2 x 4 * m + oblX6 x 4 * q) = -(oblX2 x 5 - oblX2 x 4) * (q - m) := by
      rw [hc5e]; ring
    have e1 : ⟪x 3, x 1 - x 6⟫ - ⟪x 4, x 1 - x 6⟫ = (s + t - 1) * (⟪x 4, x 1 - x 6⟫ - ⟪x 0, x 1 - x 6⟫) +
        t * (⟪x 5, x 1 - x 6⟫ - ⟪x 4, x 1 - x 6⟫) := by linear_combination dd
    have e2 : ⟪x 5, x 1 - x 6⟫ - ⟪x 4, x 1 - x 6⟫ = (oblX2 x 5 - oblX2 x 4) * (q - m) := by
      linear_combination r5 - r4 - h54
    rw [e2] at e1
    by_contra hc
    push Not at hc
    have := mul_nonneg hst'.le (sub_nonneg.2 hc.1)
    have := mul_pos ht (mul_pos hl hZ)
    linarith [hc.2]
  · -- `m = 0`: `⟪e2, x 5 - x 3⟫ = (b5 - b3) |e2|²`
    rw [h, mul_zero, add_zero] at lev2
    linarith [mul_pos hb53 hp0]

/-! ### The repaired rule -/

/-- **Lemma K0V1A (Carbon A99 Thm 2.3, repaired V1 / V1' rule)**: on the `a4 = 1` face of the K0 tie with `zK 4 > 0`
and `¬ OB1`, `K0V1Rim` holds off the double tie `K0DT`. -/
theorem k0r_v1rim (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (hA : oblX0 x 4 = 1)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hb2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) {s t : ℝ} (ht : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (hz4 : 0 < zK x 4) (hOB : ¬ H24K.SAT.OB1 x) (hDT : ¬ K0DT x) :
    K0V1Rim F := by
  obtain ⟨e0, e2, l61, l62, l50, l40, l45, l35, l43, l12⟩ :=
    k0r_dep F hkJ hS3 hA hbr hb2 ht hst hdec h01 hz4
  have h0 : levP1 0 = .pair 1 6 := rfl
  have h1 : levP1 1 = .pair 5 3 := rfl
  have h0' : levP1' 0 = .pair 1 6 := rfl
  have h1' : levP1' 1 = .pair 5 3 := rfl
  rcases le_or_gt ⟪x 2 - x 1, x 6 - x 1⟫ 0 with hm | hm
  · -- `m ≤ 0`: `G > 0` by `¬ OB1`, then `V1`
    have hG : 0 < ⟪x 0 - x 1, x 6 - x 1⟫ := by
      by_contra hc
      push Not at hc
      have e : ⟪x 0 - x 1, x 2 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := by
        have : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
        rw [this, inner_sub_right] at h01; linarith
      exact hOB ⟨e ▸ hc, hc, hm⟩
    left
    refine robUniLex_of_cnf _ [[(0, 1)], [(1, 2)], [(4, 3)], [(5, 0), (5, 4)]] ⟨?_, ?_, ?_, ?_⟩ (by decide)
    · exact k0r_lt1 F h0 (a := 0) (b := 1) (by linarith)
    · rcases hm.lt_or_eq with hm | hm
      · exact k0r_lt1 F h0 (a := 1) (b := 2) (by linarith)
      · exact k0r_lt2 F h0 h1 (a := 1) (b := 2) (by linarith) (l12 hm)
    · exact k0r_lt1 F h0 (a := 3) (b := 5) l35
    · rcases l43 with h | h
      · exact Or.inl (k0r_lt1 F h0 (a := 4) (b := 0) h)
      · exact Or.inr (k0r_lt1 F h0 (a := 4) (b := 3) h)
  · -- `m > 0`: `2` vs `5` decides
    have v1 : LexLt3 (lexZ F levP1 ![0, 0, 0] 5) (lexZ F levP1 ![0, 0, 0] 2) → K0V1Rim F := fun h52 => by
      left
      refine robUniLex_of_cnf _ [[(2, 1)], [(3, 2)], [(4, 3)], [(5, 3)], [(5, 0)]] ⟨?_, h52, ?_, ?_, ?_⟩
        (by decide)
      · exact k0r_lt1 F h0 (a := 2) (b := 1) (by linarith)
      · exact k0r_lt1 F h0 (a := 3) (b := 5) l35
      · exact k0r_lt1 F h0 (a := 4) (b := 5) l45
      · exact k0r_lt1 F h0 (a := 4) (b := 0) (l40 hm.le)
    have v1' : LexLt3 (lexZ F levP1' ![0, 0, 0] 2) (lexZ F levP1' ![0, 0, 0] 5) → K0V1Rim F := fun h25 => by
      right
      refine robUniLex_of_cnf _ [[(2, 1)], [(2, 3)], [(3, 4)], [(4, 0)]] ⟨?_, ?_, h25, ?_⟩ (by decide)
      · exact k0r_lt1 F h0' (a := 6) (b := 1) l61
      · exact k0r_lt1 F h0' (a := 6) (b := 2) l62
      · exact k0r_lt1 F h0' (a := 5) (b := 0) (l50 hm.le)
    rcases lt_trichotomy ⟪x 2, x 1 - x 6⟫ ⟪x 5, x 1 - x 6⟫ with h25 | h25 | h25
    · exact v1' (k0r_lt1 F h0' h25)
    · rcases lt_trichotomy ⟪x 2, x 5 - x 3⟫ ⟪x 5, x 5 - x 3⟫ with k | k | k
      · exact v1' (k0r_lt2 F h0' h1' h25 k)
      · exact absurd ⟨hm, h25, by rw [inner_sub_left, k, sub_self]⟩ hDT
      · exact v1 (k0r_lt2 F h0 h1 h25.symm k)
    · exact v1 (k0r_lt1 F h0 h25)

/-! ### The double tie with `λ > 1`: the vertical view -/

/-- `VT = (x 5 - x 2, x 1 - x 2, x 0 - x 1)`: on `K0DT` the edge `2 5` is orthogonal to the parallel planes `126`,
`0345` (`x 5 - x 2 ⊥ e2, e6`). -/
def levT : Fin 3 → Lev := ![.pair 5 2, .pair 1 2, .pair 0 1]
/-- Rim of `VT`: the boundary of `0345`. -/
def rimT : ZMod 4 → Fin 7 := ![0, 4, 3, 5]
/-- Facet signs of `VT` (`U = {0345}`). -/
def ffT : List FacFact := [(3, 0, .pos), (0, 0, .neg), (1, 0, .neg), (4, 0, .neg), (5, 0, .neg), (7, 0, .neg),
  (8, 0, .neg), (2, 1, .neg), (6, 1, .neg)]

/-- `VT`: up `0345` only. -/
theorem k0r_cellT : cellOK levT rimT {3} {0, 1, 2, 4, 5, 6, 7, 8} ffT [] = true := by decide

/-- Negative control: `VT` without the `046` sign fails. -/
example : cellOK levT rimT {3} {0, 1, 2, 4, 5, 6, 7, 8}
    [(3, 0, .pos), (0, 0, .neg), (1, 0, .neg), (5, 0, .neg), (7, 0, .neg), (8, 0, .neg), (2, 1, .neg),
      (6, 1, .neg)] [] = false := by decide

set_option maxHeartbeats 1000000 in
/-- **Lemma K0V1B (the double tie, `λ = b5 - b4 > 1`)**: on `K0DT` the vertical view `VT` is a lex cell.
Facets: `0345` up; `012`, `126`, `236` down by membership; `016` down by `b5 = b4 + λ > 1`; `046`, `346` down by `λ > 1`
(`b4 (f4(x 5) - f4(x 2)) = S (λ - 1) f4(x 1)`, `f8(x 5) - f8(x 2) = (λ - 1) f8(x 2)`); `025`, `235` level, down at
level 2.  Rim `0 4 3 5`: level 1 ties (`0345 ⊥ x 5 - x 2`), level 2 `φ v = -⟪x v - x 0, e2⟫`: `φ4 < 0 = φ0` and
`φ3 = s φ4 + t φ5 < max φ4 φ5` (`s + t > 1`). -/
theorem k0r_dtv (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (hA : oblX0 x 4 = 1)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hb2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (hz4 : 0 < zK x 4) (hDT : K0DT x)
    (hl1 : 1 < oblX2 x 5 - oblX2 x 4) : Gen.LexAny F := by
  have T := M4.type24OfFac F
  obtain ⟨hA5, hc5e, hl, ha3, hb3, hc3⟩ := k0o_frame F hkJ hS3 hA.ge hbr hdec
  rw [hA] at hA5 ha3
  have ha3' : oblX0 x 3 = 1 := by rw [ha3]; ring
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hb5 : 0 < oblX2 x 5 := T.X2_pos (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (by decide)
  have hb2' := hb2
  rw [ha3', hA5] at hb2'
  have hb53 : 0 < oblX2 x 5 - oblX2 x 3 := by linarith
  obtain ⟨hm, h25, h253⟩ := hDT
  obtain ⟨-, -, -, l62, -⟩ := k0r_dep F hkJ hS3 hA hbr hb2 ht hst hdec h01 hz4
  -- the edge `n = x 5 - x 2` is orthogonal to `e2`, `e6`
  have n6 : ⟪x 6 - x 1, x 5 - x 2⟫ = 0 := by
    rw [real_inner_comm, show x 6 - x 1 = -(x 1 - x 6) by abel, inner_neg_right, inner_sub_left, h25, sub_self,
      neg_zero]
  have r5n := rep_inner F 5 (x 5 - x 2)
  have r3n := rep_inner F 3 (x 5 - x 2)
  have r4n := rep_inner F 4 (x 5 - x 2)
  rw [hA5, n6, mul_zero, add_zero] at r5n
  rw [ha3', n6, mul_zero, add_zero] at r3n
  rw [hA, n6, mul_zero, add_zero] at r4n
  have n2 : ⟪x 2 - x 1, x 5 - x 2⟫ = 0 := by
    have e : ⟪x 5 - x 2, x 5 - x 3⟫ = ⟪x 5 - x 1, x 5 - x 2⟫ - ⟪x 3 - x 1, x 5 - x 2⟫ := by
      rw [real_inner_comm, ← inner_sub_left]; congr 1; abel
    rw [e, r5n, r3n] at h253
    have : (oblX2 x 5 - oblX2 x 3) * ⟪x 2 - x 1, x 5 - x 2⟫ = 0 := by linear_combination h253
    exact (mul_eq_zero.1 this).resolve_left hb53.ne'
  rw [n2, mul_zero, add_zero] at r5n r3n r4n
  -- level 1: `0 3 4 5` level along `n`
  have t1 : ∀ v : Fin 7, ⟪x v - x 1, x 5 - x 2⟫ = 1 * ⟪x 0 - x 1, x 5 - x 2⟫ →
      ⟪x v, x 5 - x 2⟫ = ⟪x 0, x 5 - x 2⟫ := fun v h => by
    rw [inner_sub_left, inner_sub_left] at h; linarith
  have z3 := t1 3 r3n
  have z4 := t1 4 r4n
  have z5 := t1 5 r5n
  -- level 2 along `x 1 - x 2`
  have c62 : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have l2 : ∀ v : Fin 7, oblX0 x v = 1 → ⟪x v, x 1 - x 2⟫ - ⟪x 0, x 1 - x 2⟫ =
      -(oblX2 x v * ⟪x 2 - x 1, x 2 - x 1⟫ + oblX6 x v * ⟪x 2 - x 1, x 6 - x 1⟫) := fun v hv => by
    have r := rep_inner F v (x 2 - x 1)
    rw [hv, c62] at r
    have e : ⟪x v, x 1 - x 2⟫ - ⟪x 0, x 1 - x 2⟫ = -(⟪x v - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) := by
      rw [show x 1 - x 2 = -(x 2 - x 1) by abel, inner_neg_right, inner_neg_right, inner_sub_left, inner_sub_left]
      ring
    rw [e, r]; ring
  have hp0 : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr fun h => absurd (T.inj h) (by decide))
  have p3 := l2 3 ha3'
  have p4 := l2 4 hA
  have p5 := l2 5 hA5
  have dd := congrArg (fun w => ⟪w, x 1 - x 2⟫) hdec
  simp only [inner_add_left, real_inner_smul_left, inner_sub_left] at dd
  have q4 : ⟪x 4, x 1 - x 2⟫ - ⟪x 0, x 1 - x 2⟫ < 0 := by linarith [p4, mul_pos hb4 hp0, mul_pos hc4 hm]
  have q5 : ⟪x 5, x 1 - x 2⟫ - ⟪x 0, x 1 - x 2⟫ < 0 := by linarith [p5, mul_pos hb5 hp0, mul_pos hc5 hm]
  have q3 : ⟪x 3, x 1 - x 2⟫ < ⟪x 4, x 1 - x 2⟫ ∨ ⟪x 3, x 1 - x 2⟫ < ⟪x 5, x 1 - x 2⟫ := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (by linarith : (0 : ℝ) < s + t - 1) (neg_pos.2 q4), mul_pos ht (neg_pos.2 q5),
      mul_nonneg hs.le (sub_nonneg.2 hc.1), mul_nonneg ht.le (sub_nonneg.2 hc.2)]
  -- `b5 = b4 + λ > 1`
  have hb51 : 1 < oblX2 x 5 := by linarith
  -- the facet signs
  have ff : FacFacts F levT ![0, 0, 0] ffT := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [AllP, SgnRel, levT, Lev.vec, Matrix.cons_val_zero, Matrix.cons_val_one]
    · rw [F.inner_sub, F.zero 3 5 (by decide)]; linarith [F.neg 3 2 (by decide)]
    · rw [F.inner_sub, F.zero 0 2 (by decide)]; linarith [F.neg 0 5 (by decide)]
    · -- `016 = {b = 0}`
      have ev5 := M4.fac_eval F 1 5
      have ev2 := M4.fac_eval F 1 2
      rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at ev5 ev2
      have h2 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
      rw [F.inner_sub]
      have : F.f 1 (x 5) - F.f 1 (x 2) = (oblX2 x 5 - 1) * F.f 1 (x 2) := by
        rw [ev5]; ring
      rw [this]; exact mul_neg_of_pos_of_neg (by linarith) h2
    · -- `046`: `b4 (f(x 5) - f(x 2)) = S (λ - 1) f(x 1)`
      have ev4 := M4.fac_eval F 4 4
      have ev5 := M4.fac_eval F 4 5
      rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev4 ev5
      rw [F.zero 4 4 (by decide), hA] at ev4
      rw [hA5] at ev5
      have h1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
      have key : oblX2 x 4 * (F.f 4 (x 5) - F.f 4 (x 2)) =
          (oblX2 x 4 + oblX6 x 4) * (oblX2 x 5 - oblX2 x 4 - 1) * F.f 4 (x 1) := by
        rw [ev5, hc5e]; linear_combination -(oblX2 x 5 - 1) * ev4
      rw [F.inner_sub]
      have : oblX2 x 4 * (F.f 4 (x 5) - F.f 4 (x 2)) < 0 := by
        rw [key]; exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) h1
      by_contra hc; push Not at hc; nlinarith
    · rw [F.inner_sub, F.zero 5 2 (by decide)]; linarith [F.neg 5 5 (by decide)]
    · rw [F.inner_sub, F.zero 7 2 (by decide)]; linarith [F.neg 7 5 (by decide)]
    · -- `346`: `f(x 5) - f(x 2) = (λ - 1) f(x 2)`
      have ev4 := M4.fac_eval F 8 4
      have ev5 := M4.fac_eval F 8 5
      rw [F.zero 8 6 (by decide)] at ev4 ev5
      rw [F.zero 8 4 (by decide), hA] at ev4
      rw [hA5] at ev5
      have h2 : F.f 8 (x 2) < 0 := F.neg 8 2 (by decide)
      have key : F.f 8 (x 5) - F.f 8 (x 2) = (oblX2 x 5 - oblX2 x 4 - 1) * F.f 8 (x 2) := by
        rw [ev5, hc5e]; linear_combination -ev4
      rw [F.inner_sub, key]; exact mul_neg_of_pos_of_neg (by linarith) h2
    · rw [F.inner_sub, F.zero 2 2 (by decide)]; linarith [F.neg 2 1 (by decide)]
    · rw [F.inner_sub, F.zero 6 2 (by decide)]; linarith [F.neg 6 1 (by decide)]
  refine lexAny_of_view_R F levT ![0, 0, 0] rimT {3} {0, 1, 2, 4, 5, 6, 7, 8} ffT ff [] trivial k0r_cellT ?_
  have L2 : ∀ a b : Fin 7, ⟪x a, x 5 - x 2⟫ = ⟪x b, x 5 - x 2⟫ → ⟪x a, x 1 - x 2⟫ < ⟪x b, x 1 - x 2⟫ →
      LexLt3 (lexZ F levT ![0, 0, 0] a) (lexZ F levT ![0, 0, 0] b) := fun a b h h2 => by
    right; simp only [lexZ, levT, Lev.vec, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by linarith, Or.inl (by linarith)⟩
  refine robUniLex_of_cnf _ [[(1, 0)], [(2, 1), (2, 3)]] ⟨L2 4 0 z4 (by linarith), ?_⟩ (by decide)
  rcases q3 with h | h
  · exact Or.inl (L2 3 4 (by rw [z3, z4]) h)
  · exact Or.inr (L2 3 5 (by rw [z3, z5]) h)

/-! ### The residue and the K0 tie -/

/-- What is left of the K0 tie after K0V1: `zK 5 ≤ 0`, a K0I tie, `a4 = 1`, `zK 4 > 0`, the double tie `K0DT` and
`λ = b5 - b4 ≤ 1` (the rest of `K0Q0Res` is closed by `k0r_v1rim` and `k0r_dtv`). -/
def K0R0Res (F : S0xFac 9 s0x_S24 x) : Prop :=
  det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 → F.f 3 (x 2) = F.f 3 (x 6) → ⟪x 0 - x 1, x 2 - x 6⟫ = 0 →
    zK x 5 ≤ 0 ∧ K0ITie F ∧ oblX0 x 4 = 1 ∧ 0 < zK x 4 ∧ K0DT x ∧ oblX2 x 5 - oblX2 x 4 ≤ 1

/-- **Off the lex cells `K0Q0Res` gives `K0R0Res`** (`k0r_v1rim` off `K0DT`, `k0r_dtv` on it with `λ > 1`). -/
theorem k0R0Res_of (F : S0xFac 9 s0x_S24 x) (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hb2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hOB : ¬ H24K.SAT.OB1 x)
    (hQ : K0Q0Res F) (hL : ¬ Gen.LexAny F) : K0R0Res F := by
  intro hkJ hS3 h01
  obtain ⟨hz5, hT, hA, hz4, hV⟩ := hQ hkJ hS3 h01
  have hD : K0DT x := by
    by_contra hc
    exact hV (k0r_v1rim F hkJ hS3 hA hbr hb2 ht hst hdec h01 hz4 hOB hc)
  refine ⟨hz5, hT, hA, hz4, hD, ?_⟩
  by_contra hc
  push Not at hc
  exact hL (k0r_dtv F hkJ hS3 hA hbr hb2 hs ht hst hdec h01 hz4 hD hc)

/-- **The K0 tie piece is empty off the double tie with `λ ≤ 1`**: `K0R0Res` excludes the tie stratum unless `K0DT`
and `b5 - b4 ≤ 1` hold there. -/
theorem k0_tie_empty_of_dt (F : S0xFac 9 s0x_S24 x) (hR : K0R0Res F)
    (h : ¬ (K0DT x ∧ oblX2 x 5 - oblX2 x 4 ≤ 1)) :
    ¬ (det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 ∧ F.f 3 (x 2) = F.f 3 (x 6) ∧
      ⟪x 0 - x 1, x 2 - x 6⟫ = 0) := by
  rintro ⟨hkJ, hS3, h01⟩
  obtain ⟨-, -, -, -, hD, hl⟩ := hR hkJ hS3 h01
  exact h ⟨hD, hl⟩

/-- `Q45ResWR47` with the K0V1 leftover. -/
def Q45ResWR49 (F : S0xFac 9 s0x_S24 x) : Prop := Q45ResWR47 F ∧ K0R0Res F

/-- **`Q45ResWR47 ⊆ Q45ResWR49`** off `OB1` and the lex cells, with the frame brackets. -/
theorem q45ResWR49_of_R47 {F : S0xFac 9 s0x_S24 x} (hOB : ¬ H24K.SAT.OB1 x)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hb2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) (hL : ¬ Gen.LexAny F) (h : Q45ResWR47 F) :
    Q45ResWR49 F := by
  obtain ⟨s, t, hs, ht, hst, hd, -⟩ := h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  exact ⟨h, k0R0Res_of F hbr hb2 hs ht hst hd hOB h.2 hL⟩

/-- [OPEN] **The special piece after K0V1, Rupert form**: `OpenSpecialR47` with `Q45ResWR49` in place of
`Q45ResWR47` (equivalent to it: `openSpecialR49_iff_R47`; the number 48 is unused). -/
def OpenSpecialR49 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR49 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR49 ↔ OpenSpecialR47` (`q45ResWR49_of_R47` with `¬ LexAny` from `HoleFull`). -/
theorem openSpecialR49_iff_R47 : OpenSpecialR49 ↔ OpenSpecialR47 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR49_of_R47 hO b3 b2 hF.1.2.2.2.1 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR49 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R49 (h : OpenSpecialR49) : OpenSpecialQU :=
  openSpecialQU_of_R47 (openSpecialR49_iff_R47.1 h)

/-- [PROVED] Generic + special (after K0V1) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R49 (h1 : OpenOB1) (h2 : OpenSpecialR49) : Open24Rupert :=
  open24Rupert_of_split_R47 h1 (openSpecialR49_iff_R47.1 h2)

end IK0R

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR49` (K0V1). -/
theorem open24Rupert_of_cellCoverEmpty28_R49 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR49) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R47 hN (OSpec.openSpecialR49_iff_R47.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR49`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R49 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR49) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R47 hN (OSpec.openSpecialR49_iff_R47.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR49`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R49 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR49) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R47 hN (OSpec.openSpecialR49_iff_R47.1 hS)

end Minimality.T24.Cell
