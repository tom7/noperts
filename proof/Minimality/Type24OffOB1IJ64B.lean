module

public import Minimality.Type24OffOB1IJ64

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the last two `64` tie letters of `J64LtC` (job IMPJ64B)

nopert229 notes/RESMAP-OFFOB1.md section IMPJ64B.  `J64LtC` (Type24OffOB1IJ64.lean) left two letters on the `64` tie.

* **Acute** (`J64E4`, `lexAny_of_j64E4`): at an acute angle `0 4 3` with `a4 > 1`, `t > 1` and `236` not down in the
  K0 view, the view `(x 4 - x 0, N3, N4)` is a lex cell (only half of the tie, `x 6 - x 4 ⊥ e4`, is used): along `e4`
  every facet through `0` but not `4` is down, `126` down (`a4 > 1`), `235` down (`t > 1`), `236` down (the K0
  letter, its edge-on case is impossible), `346` up, `0345` up at level 2; `046` up or down at level 2 (rim
  `0 5 3 6` / `0 4 6 3 5`).  So the whole acute letter (with or without `¬ J64SideOK` and `Δ025, Δ235`) is empty.
* **Obtuse corner** (`J64C5`, `j64_corner_out`): `Δ025 = Δ235 = 0` (the edge `2 5` parallel to `4 6`), the angle `4 0 5`
  not acute and `a5 ≤ 1` contradict the off-wall region inequality `a4 c3 - a3 c4 < 0` (`c = oblX6`): there
  `a4 c3 - a3 c4 = c4 (s - 1) + t (c4 - a5)` with `s > 1` (`j64_s_gt_one`) and `c4 > 1` (from `c5 > 0` and
  `x 5 - x 2 = m (x 6 - x 4)`, `m < 0`, `j64_prop25`).  No tie is needed.

Residue: `J64LtD` (obtuse: the `J64LtC` letter and the region inequality failing; acute: `a4 ≤ 1`),
`Q45ResWR18 = Q45ResWR13 ∧ J64LtD F ∧ J64LtD (π24 F)`, **`OpenSpecialR18`** (`openSpecialR18_iff_R13`) and its chains.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IJ64B
open Minimality.LexCell Minimality.GenRev Minimality.T24.ViewGen

/-! ### The acute letter: the view `(x 4 - x 0, N3, N4)` -/

def rimE4a : ZMod 4 → Fin 7 := ![0, 5, 3, 6]
def UE4a : Finset (Fin 9) := {3, 4, 8}
def DnE4a : Finset (Fin 9) := {0, 1, 2, 5, 6, 7}
def rimE4b : ZMod 5 → Fin 7 := ![0, 4, 6, 3, 5]
def UE4b : Finset (Fin 9) := {3, 8}
def DnE4b : Finset (Fin 9) := {0, 1, 2, 4, 5, 6, 7}

/-- **The `e4` view closes the acute `64` tie letter** (`J64E4`): at an acute angle `0 4 3` with `a4 > 1`, `t > 1`
and `236` not down in the K0 view, `(x 4 - x 0, N3, N4)` is a lex cell.  Level 1 (`e4`): `012 016 025` down
(through `0`, not `4`), `126` down (`(a4 - 1) f126(x 0)`), `235` down (`s Δ = (t - 1) f235(x 0)`), `236` down (K0:
its level 1 is `-Δ`, and `Δ = 0` would put `236` up at level 2: `t (f236(x 5) - f236(x 0)) = -f236(x 0)`), `346` up;
`0345 046` edge-on, `0345` up at level 2.  Rim (level 1): `6 ~ 4` on top (`x 6 - x 4 ⊥ e4`; `6 < 4` at level 2),
`3 < 4` (acute), `5 < 4` (`t > 1`), `0 < 4`, and `5 < 0` or `5 < 3`. -/
theorem lexAny_of_j64E4 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (hac : 0 < ⟪x 0 - x 4, x 3 - x 4⟫) (ha4 : 1 < oblX0 x 4) {s t : ℝ} (hs : 0 < s) (ht : 1 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hK : ¬ K0Dn F 7) : Gen.LexAny F := by
  have ha : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  -- the facet signs along e4
  have q0 : ⟪F.N 0, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub 0 4 0, F.zero 0 0 (by decide)]; linarith [F.neg 0 4 (by decide)]
  have q1 : ⟪F.N 1, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub 1 4 0, F.zero 1 0 (by decide)]; linarith [F.neg 1 4 (by decide)]
  have q2 : ⟪F.N 2, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub 2 4 0, F.zero 2 0 (by decide)]; linarith [F.neg 2 4 (by decide)]
  have q5 : ⟪F.N 5, x 4 - x 0⟫ < 0 := by
    have e := M4.fac_eval F 5 4
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
    rw [F.inner_sub 5 4 0, e]
    nlinarith [F.neg 5 0 (by decide)]
  have k := fun (u : Fin 9) => congrArg (fun v => ⟪F.N u, v⟫) hdec
  have q6 : ⟪F.N 6, x 4 - x 0⟫ < 0 := by
    have h3 := k 6
    simp only [inner_add_right, real_inner_smul_right] at h3
    rw [F.inner_sub 6 3 0, F.inner_sub 6 4 0, F.inner_sub 6 5 0, F.zero 6 3 (by decide),
      F.zero 6 5 (by decide)] at h3
    rw [F.inner_sub 6 4 0]
    have : s * (F.f 6 (x 4) - F.f 6 (x 0)) < 0 := by nlinarith [F.neg 6 0 (by decide)]
    by_contra hc; push Not at hc
    nlinarith
  have q7 : ⟪F.N 7, x 4 - x 0⟫ < 0 := by
    have h3 := k 7
    simp only [inner_add_right, real_inner_smul_right] at h3
    rw [F.inner_sub 7 3 0, F.inner_sub 7 4 0, F.inner_sub 7 5 0, F.zero 7 3 (by decide)] at h3
    have e1 : -⟪F.N 7, x 0 - x 4⟫ = F.f 7 (x 4) - F.f 7 (x 0) := by rw [F.inner_sub 7 0 4]; ring
    have e2 : -⟪F.N 7, x 0 - x 5⟫ = F.f 7 (x 5) - F.f 7 (x 0) := by rw [F.inner_sub 7 0 5]; ring
    rw [F.inner_sub 7 4 0]
    by_contra hc; push Not at hc
    apply hK
    unfold K0Dn
    rw [e1, e2]
    rcases hc.lt_or_eq with hc | hc
    · exact Or.inl hc
    · refine Or.inr ⟨hc.symm, Or.inl ?_⟩
      rw [← hc, mul_zero, zero_add] at h3
      nlinarith [F.neg 7 0 (by decide)]
  have q8 : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
    rw [F.inner_sub 8 4 0, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)]
  -- the rim along e4
  have d34 := j64_d34 hdec
  have a34 : ⟪x 3 - x 4, x 4 - x 0⟫ < 0 := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left, real_inner_comm] at hac; linarith
  have f34 : (s - 1) * ⟪x 4 - x 0, x 4 - x 0⟫ + t * ⟪x 5 - x 0, x 4 - x 0⟫ < 0 := by
    rw [d34, inner_add_left, real_inner_smul_left, real_inner_smul_left] at a34; exact a34
  have b45 : ⟪x 5 - x 0, x 4 - x 0⟫ < ⟪x 4 - x 0, x 4 - x 0⟫ := by
    by_contra hc; push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ t)]
  have r06 : ⟪x 0, x 4 - x 0⟫ < ⟪x 6, x 4 - x 0⟫ := by
    have e : ⟪x 6 - x 0, x 4 - x 0⟫ = ⟪x 6 - x 4, x 4 - x 0⟫ + ⟪x 4 - x 0, x 4 - x 0⟫ := by
      rw [← inner_add_left]; congr 1; abel
    rw [h4, inner_sub_left] at e; linarith
  have r36 : ⟪x 3, x 4 - x 0⟫ < ⟪x 6, x 4 - x 0⟫ := by
    have e : ⟪x 3 - x 6, x 4 - x 0⟫ = ⟪x 3 - x 4, x 4 - x 0⟫ - ⟪x 6 - x 4, x 4 - x 0⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    rw [h4, inner_sub_left] at e; linarith
  have r56 : ⟪x 5, x 4 - x 0⟫ < ⟪x 6, x 4 - x 0⟫ := by
    have e : ⟪x 5 - x 6, x 4 - x 0⟫ = ⟪x 5 - x 0, x 4 - x 0⟫ - ⟪x 4 - x 0, x 4 - x 0⟫ - ⟪x 6 - x 4, x 4 - x 0⟫ := by
      rw [← inner_sub_left, ← inner_sub_left]; congr 1; abel
    rw [h4, inner_sub_left] at e; linarith
  have r46 : ⟪x 6, x 4 - x 0⟫ = ⟪x 4, x 4 - x 0⟫ := by
    rw [inner_sub_left] at h4; linarith
  have r64 : ⟪x 6, F.N 3⟫ < ⟪x 4, F.N 3⟫ := by
    have e2 : ⟪F.N 3, x 6 - x 4⟫ < 0 := by
      rw [F.inner_sub 3 6 4, F.zero 3 4 (by decide)]; linarith [F.neg 3 6 (by decide)]
    rw [inner_sub_right, real_inner_comm (x 6) (F.N 3), real_inner_comm (x 4) (F.N 3)] at e2; linarith
  have r5 : ⟪x 5, x 4 - x 0⟫ < ⟪x 0, x 4 - x 0⟫ ∨ ⟪x 5, x 4 - x 0⟫ < ⟪x 3, x 4 - x 0⟫ := by
    have e3 : ⟪x 3 - x 0, x 4 - x 0⟫ = s * ⟪x 4 - x 0, x 4 - x 0⟫ + t * ⟪x 5 - x 0, x 4 - x 0⟫ := by
      rw [hdec, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [inner_sub_left] at e3
    have e5 : ⟪x 5 - x 0, x 4 - x 0⟫ = ⟪x 5, x 4 - x 0⟫ - ⟪x 0, x 4 - x 0⟫ := inner_sub_left _ _ _
    by_cases hb : ⟪x 5 - x 0, x 4 - x 0⟫ < 0
    · left; linarith
    · right; push Not at hb
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t - 1) hb]
  rcases le_or_gt 0 ⟪F.N 4, F.N 3⟫ with h43 | h43
  · rcases h43.lt_or_eq with h43 | h43
    · exact lexAny_of_view F ![.pair 4 0, .nrm 3 true, .nrm 4 true] 0 rimE4a UE4a DnE4a
        [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (4, 1, .pos), (5, 0, .neg), (6, 0, .neg), (7, 0, .neg),
          (8, 0, .pos)]
        ⟨q0, q1, q2, h43, q5, q6, q7, q8⟩
        [[(0, 6, 0, .neg)], [(3, 6, 0, .neg)], [(5, 6, 0, .neg)], [(5, 0, 0, .neg), (5, 3, 0, .neg)]]
        ⟨r06, r36, r56, r5⟩ [] trivial [] trivial (by decide)
    · exact lexAny_of_view F ![.pair 4 0, .nrm 3 true, .nrm 4 true] 0 rimE4a UE4a DnE4a
        [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (4, 1, .zero), (5, 0, .neg), (6, 0, .neg), (7, 0, .neg),
          (8, 0, .pos)]
        ⟨q0, q1, q2, h43.symm, q5, q6, q7, q8⟩
        [[(0, 6, 0, .neg)], [(3, 6, 0, .neg)], [(5, 6, 0, .neg)], [(5, 0, 0, .neg), (5, 3, 0, .neg)]]
        ⟨r06, r36, r56, r5⟩ [] trivial [] trivial (by decide)
  · exact lexAny_of_view F ![.pair 4 0, .nrm 3 true, .nrm 4 true] 0 rimE4b UE4b DnE4b
      [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (4, 1, .neg), (5, 0, .neg), (6, 0, .neg), (7, 0, .neg),
        (8, 0, .pos)]
      ⟨q0, q1, q2, h43, q5, q6, q7, q8⟩
      [[(6, 4, 0, .zero)], [(6, 4, 1, .neg)], [(0, 6, 0, .neg)], [(3, 6, 0, .neg)], [(5, 6, 0, .neg)],
        [(5, 0, 0, .neg), (5, 3, 0, .neg)]]
      ⟨r46, r64, r06, r36, r56, r5⟩ [] trivial [] trivial (by decide)

/-! ### The obtuse corner: outside the region -/

/-- **`Δ025 = Δ235 = 0` makes `x 5 - x 2` a negative multiple of `x 6 - x 4`** (on every covector): both are
`⊥ N2, N6` (Gram), and `N3` separates them (`x 2` below the face `0345`, `x 6` too, `x 4, x 5` on it). -/
theorem j64_prop25 (F : S0xFac 9 s0x_S24 x) (h6 : F.f 6 (x 4) - F.f 6 (x 6) = 0)
    (h2 : F.f 2 (x 4) - F.f 2 (x 6) = 0) :
    ∃ m : ℝ, m < 0 ∧ ∀ N : ℝ³, ⟪N, x 5 - x 2⟫ = m * ⟪N, x 6 - x 4⟫ := by
  set w := x 5 - x 2 with hwdef
  set d := x 6 - x 4 with hddef
  have hw2 : ⟪w, F.N 2⟫ = 0 := by
    rw [real_inner_comm, hwdef, F.inner_sub 2 5 2, F.zero 2 5 (by decide), F.zero 2 2 (by decide)]; ring
  have hw6 : ⟪w, F.N 6⟫ = 0 := by
    rw [real_inner_comm, hwdef, F.inner_sub 6 5 2, F.zero 6 5 (by decide), F.zero 6 2 (by decide)]; ring
  have hd2 : ⟪d, F.N 2⟫ = 0 := by rw [real_inner_comm, hddef, F.inner_sub 2 6 4]; linarith
  have hd6 : ⟪d, F.N 6⟫ = 0 := by rw [real_inner_comm, hddef, F.inner_sub 6 6 4]; linarith
  have hX2 : ⟪x 0 - x 5, F.N 2⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub 2 0 5, F.zero 2 0 (by decide), F.zero 2 5 (by decide)]; ring
  have hX6 : ⟪x 0 - x 5, F.N 6⟫ ≠ 0 := by
    rw [real_inner_comm, F.inner_sub 6 0 5, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)]
  have hG := Q45.gram_pos (F.N 2) (F.N 6) (x 0 - x 5) (ViewGen.N_ne_zero F 2) hX2 hX6
  set G := ⟪F.N 2, F.N 2⟫ * ⟪F.N 6, F.N 6⟫ - ⟪F.N 2, F.N 6⟫ ^ 2
  have gw : ∀ N : ℝ³, G * ⟪N, w⟫ = det3 (F.N 2) (F.N 6) w * det3 (F.N 2) (F.N 6) N := by
    intro N
    have g := Q45.gram_decomp (F.N 2) (F.N 6) w N
    rw [hw2, hw6] at g
    linarith [g]
  have gd : ∀ N : ℝ³, G * ⟪N, d⟫ = det3 (F.N 2) (F.N 6) d * det3 (F.N 2) (F.N 6) N := by
    intro N
    have g := Q45.gram_decomp (F.N 2) (F.N 6) d N
    rw [hd2, hd6] at g
    linarith [g]
  have p3w : 0 < ⟪F.N 3, w⟫ := by
    rw [hwdef, F.inner_sub 3 5 2, F.zero 3 5 (by decide)]; linarith [F.neg 3 2 (by decide)]
  have p3d : ⟪F.N 3, d⟫ < 0 := by
    rw [hddef, F.inner_sub 3 6 4, F.zero 3 4 (by decide)]; linarith [F.neg 3 6 (by decide)]
  refine ⟨⟪F.N 3, w⟫ / ⟪F.N 3, d⟫, div_neg_of_pos_of_neg p3w p3d, fun N => ?_⟩
  have e1 := gw N; have e2 := gd (F.N 3); have e3 := gw (F.N 3); have e4 := gd N
  have key : G * G * (⟪N, w⟫ * ⟪F.N 3, d⟫ - ⟪F.N 3, w⟫ * ⟪N, d⟫) = 0 := by
    linear_combination (G * ⟪F.N 3, d⟫) * e1 + (det3 (F.N 2) (F.N 6) w * det3 (F.N 2) (F.N 6) N) * e2 -
      (G * ⟪N, d⟫) * e3 - (det3 (F.N 2) (F.N 6) w * det3 (F.N 2) (F.N 6) (F.N 3)) * e4
  have hX : ⟪N, w⟫ * ⟪F.N 3, d⟫ - ⟪F.N 3, w⟫ * ⟪N, d⟫ = 0 :=
    (mul_eq_zero.mp key).resolve_left (mul_ne_zero hG.ne' hG.ne')
  rw [div_mul_eq_mul_div, eq_div_iff p3d.ne]
  linarith

/-- **The obtuse corner is off the region** (`J64C5`): with `Δ025 = Δ235 = 0`, an obtuse angle `0 4 3`, the angle
`4 0 5` not acute and `a5 ≤ 1`, the off-wall inequality `a4 c3 - a3 c4 < 0` (`c = oblX6`) fails:
`a4 c3 - a3 c4 = c4 (s - 1) + t (c4 - a5)`, `s > 1`, `c4 > 1` (`c5 = m (1 - c4) > 0`, `a5 = -m a4`). -/
theorem j64_corner_out (F : S0xFac 9 s0x_S24 x) (hob : ⟪x 0 - x 4, x 3 - x 4⟫ < 0)
    (h6 : F.f 6 (x 4) - F.f 6 (x 6) = 0) (h2 : F.f 2 (x 4) - F.f 2 (x 6) = 0)
    (hb : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0) (ha5 : oblX0 x 5 ≤ 1) :
    0 ≤ oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 := by
  obtain ⟨s, t, -, ht0, -, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hs := j64_s_gt_one F ht0 hob hb hdec
  obtain ⟨m, hm, hN⟩ := j64_prop25 F h6 h2
  -- facet 126 measures oblX0, facet 012 measures oblX6
  have ev5 : ∀ v : Fin 7, F.f 5 (x v) = oblX0 x v * F.f 5 (x 0) := by
    intro v
    have e := M4.fac_eval F 5 v
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
    rw [e]; ring
  have ev0 : ∀ v : Fin 7, F.f 0 (x v) = oblX6 x v * F.f 0 (x 6) := by
    intro v
    have e := M4.fac_eval F 0 v
    rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e
    rw [e]; ring
  have P5 := F.neg 5 0 (by decide)
  have P0 := F.neg 0 6 (by decide)
  have o50 : oblX0 x 0 = 1 := by
    have := ev5 0; field_simp at this ⊢; nlinarith
  have o56 : oblX0 x 6 = 0 := by
    have := ev5 6; rw [F.zero 5 6 (by decide)] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact h
    · linarith
  have o52 : oblX0 x 2 = 0 := by
    have := ev5 2; rw [F.zero 5 2 (by decide)] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact h
    · linarith
  have o66 : oblX6 x 6 = 1 := by
    have := ev0 6; field_simp at this ⊢; nlinarith
  have o60 : oblX6 x 0 = 0 := by
    have := ev0 0; rw [F.zero 0 0 (by decide)] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact h
    · linarith
  have o62 : oblX6 x 2 = 0 := by
    have := ev0 2; rw [F.zero 0 2 (by decide)] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact h
    · linarith
  -- a5 = -m a4, c5 = m (1 - c4)
  have E1 : oblX0 x 5 = -m * oblX0 x 4 := by
    have e := hN (F.N 5)
    rw [F.inner_sub 5 5 2, F.inner_sub 5 6 4, ev5 5, ev5 2, ev5 6, ev5 4, o52, o56] at e
    have : (oblX0 x 5 + m * oblX0 x 4) * F.f 5 (x 0) = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have E2 : oblX6 x 5 = m * (1 - oblX6 x 4) := by
    have e := hN (F.N 0)
    rw [F.inner_sub 0 5 2, F.inner_sub 0 6 4, ev0 5, ev0 2, ev0 6, ev0 4, o62, o66] at e
    have : (oblX6 x 5 - m * (1 - oblX6 x 4)) * F.f 0 (x 6) = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have c5 : 0 < oblX6 x 5 := by
    have := F.neg 0 5 (by decide); rw [ev0 5] at this; nlinarith
  have c4 : 1 < oblX6 x 4 := by
    rw [E2] at c5; nlinarith
  -- the face decomposition in oblique coordinates
  have E3 : oblX0 x 3 - 1 = s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by
    have h3 := congrArg (fun v => ⟪F.N 5, v⟫) hdec
    simp only [inner_add_right, real_inner_smul_right] at h3
    rw [F.inner_sub 5 3 0, F.inner_sub 5 4 0, F.inner_sub 5 5 0, ev5 3, ev5 4, ev5 5, ev5 0, o50] at h3
    have : (oblX0 x 3 - 1 - (s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1))) * F.f 5 (x 0) = 0 := by
      linear_combination h3
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have E4 : oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
    have h3 := congrArg (fun v => ⟪F.N 0, v⟫) hdec
    simp only [inner_add_right, real_inner_smul_right] at h3
    rw [F.inner_sub 0 3 0, F.inner_sub 0 4 0, F.inner_sub 0 5 0, ev0 3, ev0 4, ev0 5, ev0 0, o60] at h3
    have : (oblX6 x 3 - (s * oblX6 x 4 + t * oblX6 x 5)) * F.f 0 (x 6) = 0 := by
      linear_combination h3
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have id : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 =
      oblX6 x 4 * (s - 1) + t * (oblX6 x 4 - oblX0 x 5) := by
    rw [E4, show oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) by linarith, E2]
    linear_combination (t * (1 - oblX6 x 4)) * E1
  rw [id]
  nlinarith [mul_pos (by linarith : (0 : ℝ) < oblX6 x 4) (by linarith : (0 : ℝ) < s - 1),
    mul_pos ht0 (by linarith : (0 : ℝ) < oblX6 x 4 - oblX0 x 5)]

end IJ64B

end Minimality.T24.OSpec

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IJ64BRes
open Minimality.LexCell

/-- What a point without a lex cell satisfies on the `64` tie (narrowing `J64LtC`): at an obtuse angle `0 4 3` the
`J64LtC` corner letter and the off-wall inequality `a4 c3 - a3 c4 < 0` failing (`j64_corner_out`); at an acute angle
`a4 ≤ 1` (`lexAny_of_j64E4`: the acute letter is empty). -/
def J64LtD {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 →
    (⟪x 0 - x 4, x 3 - x 4⟫ < 0 →
      F.f 6 (x 4) - F.f 6 (x 6) = 0 ∧ ⟪x 4 - x 3, x 5 - x 3⟫ ≤ 0 ∧ F.f 2 (x 4) - F.f 2 (x 6) = 0 ∧
        ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 ∧ oblX0 x 5 ≤ 1 ∧
        0 ≤ oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4) ∧
    (0 < ⟪x 0 - x 4, x 3 - x 4⟫ → oblX0 x 4 ≤ 1)

/-- **Without a lex cell the narrowed `64` tie letters hold** (`j64LtC_of`, `j64_corner_out`, `lexAny_of_j64E4`). -/
theorem j64LtD_of (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) : J64LtD F := by
  intro h4 h5
  have hC := j64LtC_of F hL h4 h5
  refine ⟨fun hob => ?_, fun hac => ?_⟩
  · obtain ⟨h6, h435, h2, hb, ha5⟩ := hC.1 hob
    exact ⟨h6, h435, h2, hb, ha5, j64_corner_out F hob h6 h2 hb ha5⟩
  · by_contra ha4; push Not at ha4
    obtain ⟨s, t, hs0, ht0, hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
    obtain ⟨ht, hK, -⟩ := hC.2 hac ha4 s t hs0 ht0 hst hdec
    exact hL (lexAny_of_j64E4 F h4 hac ha4 hs0 ht hdec hK)

/-- **In the region the obtuse `J64LtD` letter of `F` is empty**: it contradicts `a4 c3 - a3 c4 < 0`.  (For `π24 F`
the letter contradicts the mirrored inequality, the region's `a3 b5 - a5 b3 > 0`; not transported here.) -/
theorem j64LtD_obtuse_out {F : S0xFac 9 s0x_S24 x} (hD : J64LtD F)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) : 0 ≤ ⟪x 0 - x 4, x 3 - x 4⟫ := by
  by_contra hob; push Not at hob
  linarith [((hD h4 h5).1 hob).2.2.2.2.2]

/-- `Q45ResWR13` with the `64` tie letters narrowed to `J64LtD` (and its mirror, the `52` tie, `π24`). -/
def Q45ResWR18 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR13 F ∧ J64LtD F ∧ J64LtD (Sym.sym24 F)

/-- **On the hole, `Q45ResWR13 ⊆ Q45ResWR18`** (`LexAny` is excluded by `HoleFull`). -/
theorem q45ResWR18_of_R13 {F : S0xFac 9 s0x_S24 x} (hr : Q45ResWR13 F) (hF : HoleFull x F) : Q45ResWR18 F :=
  ⟨hr, j64LtD_of F hF.1.2.2.2.1, j64LtD_of (Sym.sym24 F) (fun h => hF.1.2.2.2.1 (Sym.lexAny_sym F h))⟩

/-- [OPEN] **The special piece with the `64` / `52` tie letters narrowed to `J64LtD`, Rupert form**:
`OpenSpecialR13` with `Q45ResWR18` in place of `Q45ResWR13` (equivalent to it: `openSpecialR18_iff_R13`). -/
def OpenSpecialR18 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR18 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR18 ↔ OpenSpecialR13` (`q45ResWR18_of_R13`; the other direction is
`Q45ResWR18 ⊆ Q45ResWR13`). -/
theorem openSpecialR18_iff_R13 : OpenSpecialR18 ↔ OpenSpecialR13 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR18_of_R13 hr hF) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR18 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R18 (h : OpenSpecialR18) : OpenSpecialQU :=
  openSpecialQU_of_R13 (openSpecialR18_iff_R13.1 h)

/-- [PROVED] Generic + special (`64` / `52` tie letters narrowed to `J64LtD`) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R18 (h1 : OpenOB1) (h2 : OpenSpecialR18) : Open24Rupert :=
  open24Rupert_of_split_R13 h1 (openSpecialR18_iff_R13.1 h2)

end IJ64BRes

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR18` (IMPJ64B). -/
theorem open24Rupert_of_cellCoverEmpty28_R18 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR18) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R13 hN (OSpec.openSpecialR18_iff_R13.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR18`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R18 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR18) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R13 hN (OSpec.openSpecialR18_iff_R13.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR18`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R18 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR18) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R13 hN (OSpec.openSpecialR18_iff_R13.1 hS)

end Minimality.T24.Cell
