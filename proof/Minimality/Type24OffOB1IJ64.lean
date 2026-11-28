module

public import Minimality.Type24OffOB1J64B

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the obtuse codim-4 `64` tie piece of `J64LtB` (job IMPJ64)

nopert229 notes/RESMAP-OFFOB1.md section IMPJ64.  `J64LtB` (Type24OffOB1J64B.lean) left, at an obtuse angle `0 4 3`
on the `64` tie, the special position `Δ235 = Δ025 = 0` (the edge `2 5` parallel to `4 6`) with the angle `4 3 5`
not acute.  There every side facet `025 046 235 346` of the face `0345` is perpendicular to it and `x 5 - x 2 ⊥ e4, e5`
too (`j64_par25`).  Three views close it, split by the angle `4 0 5` and the sign of `236` along `x 0 - x 5`:

* `⟪e4, e5⟫ > 0`: view A' `(N3, dA, x 3 - x 4)` with `dA = |e4|² e5 - ⟪e4, e5⟫ e4` (in the face, `⊥ e4`; a positive
  multiple of `-N4`), rim `0 4 3 2` or `0 4 3 5 2` by the lex sign of `235` (`lexAny_of_j64Ap`);
* `⟪e4, e5⟫ ≤ 0` (then `s > 1`, `j64_s_gt_one`, and `t < 1`, `j64_t_lt_one`) with `a5 > 1`: view B
  `(x 0 - x 5, x 5 - x 6, x 4 - x 6)`, rim `2 5 3 6`, when `236` is not up (`f236(x 0) ≤ f236(x 5)`), and view B'
  `(x 0 - x 5, x 6 - x 5, x 4 - x 6)`, rim `0 4 3 2`, when it is (`lexAny_of_j64B`, `lexAny_of_j64B'`).

`126` along `x 0 - x 5` is `(1 - a5) f126(x 0)` (`j64_f5_05`), so `a5 > 1` is what view B needs; the letter keeps
`⟪e4, e5⟫ ≤ 0 ∧ a5 ≤ 1` (with the region's `a5 ≥ 1`: `a5 = 1`, codim 5).  Residue: `J64LtC`,
`Q45ResWR13 = Q45ResWR8 ∧ J64LtC F ∧ J64LtC (π24 F)`, **`OpenSpecialR13`** (`openSpecialR13_iff_R8`) and its chains.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IJ64
open Minimality.LexCell Minimality.GenRev Minimality.T24.ViewGen

/-! ### The edge `2 5` parallel to `4 6` -/

/-- **`Δ025 = Δ235 = 0` on the `64` tie makes `x 5 - x 2` perpendicular to the face too**, and opposite to
`x 6 - x 4`: Gram with `N2, N6` (both `x 5 - x 2` and `x 6 - x 4` are `⊥ N2, N6`, a line). -/
theorem j64_par25 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h6 : F.f 6 (x 4) - F.f 6 (x 6) = 0)
    (h2 : F.f 2 (x 4) - F.f 2 (x 6) = 0) :
    ⟪x 5 - x 2, x 4 - x 0⟫ = 0 ∧ ⟪x 5 - x 2, x 5 - x 0⟫ = 0 ∧ ⟪x 5 - x 2, x 6 - x 4⟫ < 0 := by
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
  set Dw := det3 (F.N 2) (F.N 6) w
  set Dd := det3 (F.N 2) (F.N 6) d
  have hdd : 0 < ⟪d, d⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have hDd : Dd ≠ 0 := by
    intro h0
    have e := gd d
    rw [h0, zero_mul] at e
    have : 0 < G * ⟪d, d⟫ := mul_pos hG hdd
    linarith
  have perp : ∀ u : ℝ³, ⟪d, u⟫ = 0 → ⟪w, u⟫ = 0 := by
    intro u hu
    have e1 := gd u
    rw [real_inner_comm, hu, mul_zero] at e1
    have hu0 : det3 (F.N 2) (F.N 6) u = 0 := (mul_eq_zero.mp e1.symm).resolve_left hDd
    have e2 := gw u
    rw [hu0, mul_zero] at e2
    rw [real_inner_comm]
    exact (mul_eq_zero.mp e2).resolve_left hG.ne'
  refine ⟨perp _ h4, perp _ h5, ?_⟩
  have e3w := gw (F.N 3)
  have e3d := gd (F.N 3)
  have ew := gw d
  have p3w : 0 < ⟪F.N 3, w⟫ := by
    rw [hwdef, F.inner_sub 3 5 2, F.zero 3 5 (by decide)]; linarith [F.neg 3 2 (by decide)]
  have p3d : ⟪F.N 3, d⟫ < 0 := by
    rw [hddef, F.inner_sub 3 6 4, F.zero 3 4 (by decide)]; linarith [F.neg 3 6 (by decide)]
  have q1 : 0 < Dw * det3 (F.N 2) (F.N 6) (F.N 3) := by rw [← e3w]; exact mul_pos hG p3w
  have q2 : Dd * det3 (F.N 2) (F.N 6) (F.N 3) < 0 := by rw [← e3d]; exact mul_neg_of_pos_of_neg hG p3d
  have q3 : Dw * Dd < 0 := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hc (sq_nonneg (det3 (F.N 2) (F.N 6) (F.N 3)))]
  rw [real_inner_comm]
  by_contra hc; push Not at hc
  have : 0 ≤ G * ⟪d, w⟫ := mul_nonneg hG.le hc
  linarith

/-- `x 3 - x 4` in the face frame. -/
theorem j64_d34 {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
  rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, hdec]; module

/-- The obtuse angle `0 4 3` in the face frame: `(s - 1) |e4|² + t ⟪e4, e5⟫ > 0`. -/
theorem j64_obt_frame {s t : ℝ} (hob : ⟪x 0 - x 4, x 3 - x 4⟫ < 0)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < (s - 1) * ⟪x 4 - x 0, x 4 - x 0⟫ + t * ⟪x 4 - x 0, x 5 - x 0⟫ := by
  rw [j64_d34 hdec, show x 0 - x 4 = -(x 4 - x 0) by abel] at hob
  simp only [inner_neg_left, inner_add_right, real_inner_smul_right] at hob
  linarith

/-- **`s > 1` at an obtuse angle `0 4 3` when the angle `4 0 5` is not acute.** -/
theorem j64_s_gt_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht0 : 0 < t) (hob : ⟪x 0 - x 4, x 3 - x 4⟫ < 0)
    (hb : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : 1 < s := by
  have h := j64_obt_frame hob hdec
  have ha : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) ha.le, mul_nonneg ht0.le (neg_nonneg.mpr hb)]

/-- `346` along `x 0 - x 5`: `t (f346(x 0) - f346(x 5)) = (1 - s) f346(x 0)`. -/
theorem j64_f8_05 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    t * (F.f 8 (x 0) - F.f 8 (x 5)) = (1 - s) * F.f 8 (x 0) := by
  have h3 := congrArg (fun v => ⟪F.N 8, v⟫) hdec
  simp only [inner_add_right, real_inner_smul_right] at h3
  rw [F.inner_sub 8 3 0, F.inner_sub 8 4 0, F.inner_sub 8 5 0, F.zero 8 3 (by decide),
    F.zero 8 4 (by decide)] at h3
  linear_combination h3

/-- `126` along `x 0 - x 5`: `f126(x 0) - f126(x 5) = (1 - a5) f126(x 0)` (`fac_eval`). -/
theorem j64_f5_05 (F : S0xFac 9 s0x_S24 x) :
    F.f 5 (x 0) - F.f 5 (x 5) = (1 - oblX0 x 5) * F.f 5 (x 0) := by
  have e := M4.fac_eval F 5 5
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
  rw [e]; ring

/-! ### View A' `(N3, dA, x 3 - x 4)`, `⟪e4, e5⟫ > 0` -/

def rimA1 : ZMod 4 → Fin 7 := ![0, 4, 3, 2]
def UA1 : Finset (Fin 9) := {2, 3, 6}
def DnA1 : Finset (Fin 9) := {0, 1, 4, 5, 7, 8}

/-- **View A' closes the codim-4 piece when the angle `4 0 5` is acute**: `(N3, dA, x 3 - x 4)`,
`dA = |e4|² e5 - ⟪e4, e5⟫ e4`.  Level 1: `012 016 126 236` down (`j64_phi`, `j64_dn_of_6`), `025 046 235 346`
edge-on.  Level 2: `025` up (`-⟪e4, e5⟫ f025(x 4) > 0`), `046` down (`|e4|² f046(x 5)`), `346` down
(`t ⟪N8, dA⟫ = f346(x 0) ((s - 1) |e4|² + t ⟪e4, e5⟫)`, the obtuse angle), `235` either way (level 3 is
`-f235(x 4) > 0`).  Rim `0 4 3 2` (`235` up) or `0 4 3 5 2`: `0 ~ 4 < 3` at level 2, `0 < 4` at level 3. -/
theorem lexAny_of_j64Ap (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hob : ⟪x 0 - x 4, x 3 - x 4⟫ < 0)
    (h6 : F.f 6 (x 4) - F.f 6 (x 6) = 0) (h2 : F.f 2 (x 4) - F.f 2 (x 6) = 0)
    (hb : 0 < ⟪x 4 - x 0, x 5 - x 0⟫) : Gen.LexAny F := by
  obtain ⟨s, t, -, ht0, -, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  obtain ⟨p4, p8⟩ := j64_perp F h4 h5
  set e4 := x 4 - x 0 with he4
  set e5 := x 5 - x 0 with he5
  set dA : ℝ³ := ⟪e4, e4⟫ • e5 - ⟪e4, e5⟫ • e4 with hdA
  have hu : e4 ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have ha : 0 < ⟪e4, e4⟫ := real_inner_self_pos.mpr hu
  have h4u : ⟪F.N 4, e4⟫ = 0 := by rw [he4, F.inner_sub 4 4 0, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
  have h4v : ⟪F.N 4, e5⟫ ≠ 0 := by
    rw [he5, F.inner_sub 4 5 0, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)]
  have hG := Q45.gram_pos e4 e5 (F.N 4) hu h4u h4v
  have hobf := j64_obt_frame hob hdec
  -- inner products with dA
  have iN : ∀ N : ℝ³, ⟪N, dA⟫ = ⟪e4, e4⟫ * ⟪N, e5⟫ - ⟪e4, e5⟫ * ⟪N, e4⟫ := by
    intro N; rw [hdA, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  have i4 : ⟪e4, dA⟫ = 0 := by rw [iN]; ring
  have i5 : ⟪e5, dA⟫ = ⟪e4, e4⟫ * ⟪e5, e5⟫ - ⟪e4, e5⟫ ^ 2 := by rw [iN, real_inner_comm e4 e5]; ring
  have i34 : ⟪x 3 - x 4, dA⟫ = t * (⟪e4, e4⟫ * ⟪e5, e5⟫ - ⟪e4, e5⟫ ^ 2) := by
    rw [j64_d34 hdec, inner_add_left, real_inner_smul_left, real_inner_smul_left, i4, i5]; ring
  have d0 : ⟪F.N 0, F.N 3⟫ < 0 := by
    refine j64_sign_neg F h4 h5 ?_
    by_contra hc; push Not at hc
    linarith [j64_phi F hc]
  have n2 : 0 < ⟪F.N 2, dA⟫ := by
    rw [iN, he4, he5, F.inner_sub 2 5 0, F.inner_sub 2 4 0, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]
    nlinarith [F.neg 2 4 (by decide)]
  have n4 : ⟪F.N 4, dA⟫ < 0 := by
    rw [iN, h4u, he5, F.inner_sub 4 5 0, F.zero 4 0 (by decide)]
    nlinarith [F.neg 4 5 (by decide)]
  have n8 : ⟪F.N 8, dA⟫ < 0 := by
    have k := j64_f8_05 F hdec
    have key : t * ⟪F.N 8, dA⟫ = F.f 8 (x 0) * ((s - 1) * ⟪e4, e4⟫ + t * ⟪e4, e5⟫) := by
      rw [iN, he4, he5, F.inner_sub 8 5 0, F.inner_sub 8 4 0, F.zero 8 4 (by decide)]
      linear_combination (-⟪x 4 - x 0, x 4 - x 0⟫) * k
    have : t * ⟪F.N 8, dA⟫ < 0 := by rw [key]; exact mul_neg_of_neg_of_pos (F.neg 8 0 (by decide)) hobf
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg ht0.le hc]
  have r04 : ⟪x 0, dA⟫ = ⟪x 4, dA⟫ := by
    have := i4; rw [he4, inner_sub_left] at this; linarith
  have r43 : ⟪x 4, dA⟫ < ⟪x 3, dA⟫ := by
    have h := i34; rw [inner_sub_left] at h
    have : 0 < t * (⟪e4, e4⟫ * ⟪e5, e5⟫ - ⟪e4, e5⟫ ^ 2) := mul_pos ht0 hG
    linarith
  have r04' : ⟪x 0, x 3 - x 4⟫ < ⟪x 4, x 3 - x 4⟫ := by
    have := hob; rw [inner_sub_left] at this; linarith
  have t6 : LexPos3 ⟪F.N 6, F.N 3⟫ ⟪F.N 6, dA⟫ ⟪F.N 6, x 3 - x 4⟫ ∨
      LexPos3 (-⟪F.N 6, F.N 3⟫) (-⟪F.N 6, dA⟫) (-⟪F.N 6, x 3 - x 4⟫) := by
    have c6 : 0 < ⟪F.N 6, x 3 - x 4⟫ := by
      rw [F.inner_sub 6 3 4, F.zero 6 3 (by decide)]; linarith [F.neg 6 4 (by decide)]
    exact lexPos3_or_neg c6
  have z2 := j64_sign_zero F h4 h5 h2
  have z6 := j64_sign_zero F h4 h5 h6
  rcases t6 with u6 | d6
  · exact lexAny_of_view F ![.nrm 3 true, .free, .pair 3 4] ![0, dA, 0] rimA1 UA1 DnA1
      [(0, 0, .neg), (1, 0, .neg), (2, 0, .zero), (4, 0, .zero), (5, 0, .neg), (6, 0, .zero), (7, 0, .neg),
        (8, 0, .zero), (2, 1, .pos), (4, 1, .neg), (8, 1, .neg)]
      ⟨d0, j64_dn_of_6 F h4 h5 (t := 1) (by decide) (by decide), z2, p4,
        j64_dn_of_6 F h4 h5 (t := 5) (by decide) (by decide), z6,
        j64_dn_of_6 F h4 h5 (t := 7) (by decide) (by decide), p8, n2, n4, n8⟩
      [[(0, 4, 1, .zero)], [(4, 3, 1, .neg)], [(0, 4, 2, .neg)]] ⟨r04, r43, r04'⟩
      [(6, true)] u6 [] trivial (by decide)
  · exact lexAny_of_view F ![.nrm 3 true, .free, .pair 3 4] ![0, dA, 0] rimFE UFE DnFE
      [(0, 0, .neg), (1, 0, .neg), (2, 0, .zero), (4, 0, .zero), (5, 0, .neg), (6, 0, .zero), (7, 0, .neg),
        (8, 0, .zero), (2, 1, .pos), (4, 1, .neg), (8, 1, .neg)]
      ⟨d0, j64_dn_of_6 F h4 h5 (t := 1) (by decide) (by decide), z2, p4,
        j64_dn_of_6 F h4 h5 (t := 5) (by decide) (by decide), z6,
        j64_dn_of_6 F h4 h5 (t := 7) (by decide) (by decide), p8, n2, n4, n8⟩
      [[(0, 4, 1, .zero)], [(4, 3, 1, .neg)], [(0, 4, 2, .neg)]] ⟨r04, r43, r04'⟩
      [(6, false)] d6 [] trivial (by decide)

/-! ### Views B and B' `(x 0 - x 5, ±(x 5 - x 6), x 4 - x 6)`, `⟪e4, e5⟫ ≤ 0` -/

def rimB : ZMod 4 → Fin 7 := ![2, 5, 3, 6]
def UB : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 8}
def DnB : Finset (Fin 9) := {6, 7}
def UB' : Finset (Fin 9) := {0, 1, 4, 5, 7, 8}
def DnB' : Finset (Fin 9) := {2, 3, 6}

/-- **The rim facts of views B and B'** on the codim-4 piece with `⟪e4, e5⟫ ≤ 0`, along `x 0 - x 5`:
`2 ~ 5` (`j64_par25`), `5 < 3` and `2 < 3` (`-s ⟪e4, e5⟫ + (1 - t) |e5|² > 0`, `t < 1`), `2 < 0`, `0 ≤ 4`; and
`346` up (`s > 1`, `j64_f8_05`). -/
theorem j64B_facts (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hob : ⟪x 0 - x 4, x 3 - x 4⟫ < 0) (h435 : ⟪x 4 - x 3, x 5 - x 3⟫ ≤ 0)
    (h6 : F.f 6 (x 4) - F.f 6 (x 6) = 0) (h2 : F.f 2 (x 4) - F.f 2 (x 6) = 0)
    (hb : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0) :
    ⟪x 2, x 0 - x 5⟫ = ⟪x 5, x 0 - x 5⟫ ∧ ⟪x 5, x 0 - x 5⟫ < ⟪x 3, x 0 - x 5⟫ ∧
      ⟪x 2, x 0 - x 5⟫ < ⟪x 3, x 0 - x 5⟫ ∧ ⟪x 2, x 0 - x 5⟫ < ⟪x 0, x 0 - x 5⟫ ∧
      ⟪x 0, x 0 - x 5⟫ ≤ ⟪x 4, x 0 - x 5⟫ ∧ 0 < ⟪F.N 8, x 0 - x 5⟫ ∧
      ⟪x 2, x 5 - x 6⟫ < ⟪x 5, x 5 - x 6⟫ ∧ ⟪x 0, x 6 - x 5⟫ < ⟪x 4, x 6 - x 5⟫ := by
  obtain ⟨s, t, -, ht0, hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  obtain ⟨w4, w5, wd⟩ := j64_par25 F h4 h5 h6 h2
  have hs := j64_s_gt_one F ht0 hob hb hdec
  have ht1 := j64_t_lt_one F hob h435 ht0 hst hdec
  have hc : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have ha : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have hx35 : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, hdec]; module
  have m05 : x 0 - x 5 = -(x 5 - x 0) := by abel
  -- along x 0 - x 5
  have q35 : 0 < ⟪x 3 - x 5, x 0 - x 5⟫ := by
    rw [hx35, m05]
    simp only [inner_neg_right, inner_add_left, real_inner_smul_left]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s) (neg_nonneg.mpr hb)]
  have q25 : ⟪x 2 - x 5, x 0 - x 5⟫ = 0 := by
    rw [m05, show x 2 - x 5 = -(x 5 - x 2) by abel, inner_neg_left, inner_neg_right, w5]; ring
  have q05 : 0 < ⟪x 0 - x 5, x 0 - x 5⟫ := by
    rw [m05, inner_neg_left, inner_neg_right, neg_neg]; exact hc
  have q04 : 0 ≤ ⟪x 4 - x 0, x 0 - x 5⟫ := by rw [m05, inner_neg_right]; linarith
  have q8 : 0 < ⟪F.N 8, x 0 - x 5⟫ := by
    rw [F.inner_sub 8 0 5]
    have k := j64_f8_05 F hdec
    have : 0 < (1 - s) * F.f 8 (x 0) := mul_pos_of_neg_of_neg (by linarith) (F.neg 8 0 (by decide))
    by_contra hc'; push Not at hc'
    nlinarith [mul_nonneg ht0.le (neg_nonneg.mpr hc')]
  -- level 2
  have q256 : 0 < ⟪x 5 - x 2, x 5 - x 6⟫ := by
    have e : x 5 - x 6 = (x 5 - x 0) - (x 4 - x 0) - (x 6 - x 4) := by abel
    rw [e, inner_sub_right, inner_sub_right, w4, w5]; linarith
  have q046 : 0 < ⟪x 4 - x 0, x 6 - x 5⟫ := by
    have e : x 6 - x 5 = (x 6 - x 4) + (x 4 - x 0) - (x 5 - x 0) := by abel
    rw [e, inner_sub_right, inner_add_right, real_inner_comm, h4]; linarith
  rw [inner_sub_left] at q35 q25 q05 q04 q256 q046
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, q8, by linarith, by linarith⟩

/-- **View B closes the codim-4 piece when `⟪e4, e5⟫ ≤ 0`, `236` is not up along `x 0 - x 5` and `a5 > 1`**:
`(x 0 - x 5, x 5 - x 6, x 4 - x 6)`, rim `2 5 3 6` (`235 236` down; `2 < 5` at level 2, `5 < 3`). -/
theorem lexAny_of_j64B (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hob : ⟪x 0 - x 4, x 3 - x 4⟫ < 0) (h435 : ⟪x 4 - x 3, x 5 - x 3⟫ ≤ 0)
    (h6 : F.f 6 (x 4) - F.f 6 (x 6) = 0) (h2 : F.f 2 (x 4) - F.f 2 (x 6) = 0)
    (hb : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0) (ha5 : 1 < oblX0 x 5) (h7 : F.f 7 (x 0) ≤ F.f 7 (x 5)) :
    Gen.LexAny F := by
  obtain ⟨r25, r53, -, -, -, q8, r25', -⟩ := j64B_facts F h4 h5 hob h435 h6 h2 hb
  have q5 : 0 < ⟪F.N 5, x 0 - x 5⟫ := by
    rw [F.inner_sub 5 0 5, j64_f5_05 F]
    exact mul_pos_of_neg_of_neg (by linarith) (F.neg 5 0 (by decide))
  rcases h7.lt_or_eq with h7 | h7
  · have q7 : ⟪F.N 7, x 0 - x 5⟫ < 0 := by rw [F.inner_sub 7 0 5]; linarith
    exact lexAny_of_view F ![.pair 0 5, .pair 5 6, .pair 4 6] 0 rimB UB DnB
      [(5, 0, .pos), (7, 0, .neg), (8, 0, .pos)] ⟨q5, q7, q8⟩
      [[(2, 5, 0, .zero)], [(2, 5, 1, .neg)], [(5, 3, 0, .neg)]] ⟨r25, r25', r53⟩ [] trivial [] trivial
      (by decide)
  · have q7 : ⟪F.N 7, x 0 - x 5⟫ = 0 := by rw [F.inner_sub 7 0 5]; linarith
    exact lexAny_of_view F ![.pair 0 5, .pair 5 6, .pair 4 6] 0 rimB UB DnB
      [(5, 0, .pos), (7, 0, .zero), (8, 0, .pos)] ⟨q5, q7, q8⟩
      [[(2, 5, 0, .zero)], [(2, 5, 1, .neg)], [(5, 3, 0, .neg)]] ⟨r25, r25', r53⟩ [] trivial [] trivial
      (by decide)

/-- **View B' closes the codim-4 piece when `⟪e4, e5⟫ ≤ 0`, `236` is up along `x 0 - x 5` and `a5 ≥ 1`**:
`(x 0 - x 5, x 6 - x 5, x 4 - x 6)`, rim `0 4 3 2` (`025 0345 235` down; `2` lowest, `0 < 4` at level 1 or 2). -/
theorem lexAny_of_j64B' (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hob : ⟪x 0 - x 4, x 3 - x 4⟫ < 0) (h435 : ⟪x 4 - x 3, x 5 - x 3⟫ ≤ 0)
    (h6 : F.f 6 (x 4) - F.f 6 (x 6) = 0) (h2 : F.f 2 (x 4) - F.f 2 (x 6) = 0)
    (hb : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0) (ha5 : 1 ≤ oblX0 x 5) (h7 : F.f 7 (x 5) < F.f 7 (x 0)) :
    Gen.LexAny F := by
  obtain ⟨-, -, r23, r20, r04, q8, -, r04'⟩ := j64B_facts F h4 h5 hob h435 h6 h2 hb
  have q7 : 0 < ⟪F.N 7, x 0 - x 5⟫ := by rw [F.inner_sub 7 0 5]; linarith
  have c04 : ⟪x 0, x 0 - x 5⟫ < ⟪x 4, x 0 - x 5⟫ ∨ ⟪x 0, x 0 - x 5⟫ = ⟪x 4, x 0 - x 5⟫ := r04.lt_or_eq
  have e5 := j64_f5_05 F
  rcases ha5.lt_or_eq with ha5 | ha5
  · have q5 : 0 < ⟪F.N 5, x 0 - x 5⟫ := by
      rw [F.inner_sub 5 0 5, e5]
      exact mul_pos_of_neg_of_neg (by linarith) (F.neg 5 0 (by decide))
    exact lexAny_of_view F ![.pair 0 5, .pair 6 5, .pair 4 6] 0 rimA1 UB' DnB'
      [(5, 0, .pos), (7, 0, .pos), (8, 0, .pos)] ⟨q5, q7, q8⟩
      [[(0, 4, 0, .neg), (0, 4, 0, .zero)], [(0, 4, 1, .neg)], [(2, 0, 0, .neg)], [(2, 3, 0, .neg)]]
      ⟨c04, r04', r20, r23⟩ [] trivial [] trivial (by decide)
  · have q5 : ⟪F.N 5, x 0 - x 5⟫ = 0 := by rw [F.inner_sub 5 0 5, e5, ← ha5]; ring
    exact lexAny_of_view F ![.pair 0 5, .pair 6 5, .pair 4 6] 0 rimA1 UB' DnB'
      [(5, 0, .zero), (7, 0, .pos), (8, 0, .pos)] ⟨q5, q7, q8⟩
      [[(0, 4, 0, .neg), (0, 4, 0, .zero)], [(0, 4, 1, .neg)], [(2, 0, 0, .neg)], [(2, 3, 0, .neg)]]
      ⟨c04, r04', r20, r23⟩ [] trivial [] trivial (by decide)

/-- **The codim-4 piece is closed off `⟪e4, e5⟫ ≤ 0 ∧ a5 ≤ 1`** (views A', B, B'). -/
theorem lexAny_of_j64C4 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hob : ⟪x 0 - x 4, x 3 - x 4⟫ < 0) (h435 : ⟪x 4 - x 3, x 5 - x 3⟫ ≤ 0)
    (h6 : F.f 6 (x 4) - F.f 6 (x 6) = 0) (h2 : F.f 2 (x 4) - F.f 2 (x 6) = 0)
    (h : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ ∨ 1 < oblX0 x 5) : Gen.LexAny F := by
  by_cases hb : 0 < ⟪x 4 - x 0, x 5 - x 0⟫
  · exact lexAny_of_j64Ap F h4 h5 hob h6 h2 hb
  · push Not at hb
    have ha5 : 1 < oblX0 x 5 := h.resolve_left (by linarith)
    by_cases h7 : F.f 7 (x 0) ≤ F.f 7 (x 5)
    · exact lexAny_of_j64B F h4 h5 hob h435 h6 h2 hb ha5 h7
    · push Not at h7
      exact lexAny_of_j64B' F h4 h5 hob h435 h6 h2 hb ha5.le h7

/-! ### The acute letter: the face view `(N3, x 5 - x 6, x 3 - x 4)` -/

/-- **The face view on the `64` tie, any angle `0 4 3`**: when `025` and `235` are strictly down at level 1
(`Δ025 < 0`, `Δ235 < 0`; then `Δ012 < 0` by `j64_phi`) the view `(N3, x 5 - x 6, x 3 - x 4)` is a lex cell with
the face `0345` alone up, rim `0 4 3 5`.  `046 346` are edge-on at level 1 and down at level 2 (`x 6` on them,
`x 5` not).  Rim (level 2, `D v = ⟪x v - x 0, x 5 - x 6⟫`, `D3 = s D4 + t D5`): `4 < 5` (`D5 - D4 = |x 5 - x 4|²`),
`4 < 0 ∨ 4 < 3` and `0 < 5 ∨ 3 < 5` (the diagonals of the convex face cross). -/
theorem lexAny_of_j64Face (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h2 : F.f 2 (x 4) - F.f 2 (x 6) < 0)
    (h6 : F.f 6 (x 4) - F.f 6 (x 6) < 0) : Gen.LexAny F := by
  obtain ⟨s, t, hs0, ht0, hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  obtain ⟨p4, p8⟩ := j64_perp F h4 h5
  have d0 : ⟪F.N 0, F.N 3⟫ < 0 := by
    refine j64_sign_neg F h4 h5 ?_
    by_contra hc; push Not at hc
    linarith [j64_phi F hc]
  have k3 : ⟪x 3 - x 0, x 5 - x 6⟫ = s * ⟪x 4 - x 0, x 5 - x 6⟫ + t * ⟪x 5 - x 0, x 5 - x 6⟫ := by
    rw [hdec, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have k45 : 0 < ⟪x 5 - x 4, x 5 - x 6⟫ := by
    have e : ⟪x 5 - x 4, x 5 - x 6⟫ = ⟪x 5 - x 4, x 5 - x 4⟫ - ⟪x 6 - x 4, x 5 - x 0⟫ + ⟪x 6 - x 4, x 4 - x 0⟫ := by
      rw [show x 5 - x 6 = (x 5 - x 4) - (x 6 - x 4) by abel, inner_sub_right,
        show x 5 - x 4 = (x 5 - x 0) - (x 4 - x 0) by abel, inner_sub_left (x 5 - x 0) (x 4 - x 0) (x 6 - x 4),
        real_inner_comm (x 6 - x 4) (x 5 - x 0), real_inner_comm (x 6 - x 4) (x 4 - x 0)]
      ring
    rw [e, h4, h5]
    have := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (show (5 : Fin 7) ≠ 4 by decide))
    linarith
  rw [inner_sub_left, inner_sub_left, inner_sub_left] at k3
  rw [inner_sub_left] at k45
  set L := x 5 - x 6
  have r45 : ⟪x 4, L⟫ < ⟪x 5, L⟫ := by linarith
  have c1 : ⟪x 4, L⟫ < ⟪x 0, L⟫ ∨ ⟪x 4, L⟫ < ⟪x 3, L⟫ := by
    by_cases hD : ⟪x 4, L⟫ < ⟪x 0, L⟫
    · exact Or.inl hD
    · right; push Not at hD
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s + t - 1) (sub_nonneg.mpr hD), mul_pos ht0 (sub_pos.mpr r45)]
  have c2 : ⟪x 0, L⟫ < ⟪x 5, L⟫ ∨ ⟪x 3, L⟫ < ⟪x 5, L⟫ := by
    by_cases hD : ⟪x 0, L⟫ < ⟪x 5, L⟫
    · exact Or.inl hD
    · right; push Not at hD
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s + t - 1) (sub_nonneg.mpr hD), mul_pos hs0 (sub_pos.mpr r45)]
  exact lexAny_of_view F ![.nrm 3 true, .pair 5 6, .pair 3 4] 0 rimV3 UV3 DnV3
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (4, 0, .zero), (5, 0, .neg), (6, 0, .neg), (7, 0, .neg),
      (8, 0, .zero)]
    ⟨d0, j64_dn_of_6 F h4 h5 (t := 1) (by decide) (by decide), j64_sign_neg F h4 h5 h2, p4,
      j64_dn_of_6 F h4 h5 (t := 5) (by decide) (by decide), j64_sign_neg F h4 h5 h6,
      j64_dn_of_6 F h4 h5 (t := 7) (by decide) (by decide), p8⟩
    [[(4, 5, 1, .neg)], [(4, 0, 1, .neg), (4, 3, 1, .neg)], [(0, 5, 1, .neg), (3, 5, 1, .neg)]] ⟨r45, c1, c2⟩
    [] trivial [] trivial (by decide)

end IJ64

end Minimality.T24.OSpec

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IJ64Res
open Minimality.LexCell

/-- What a point without a lex cell satisfies on the `64` tie (narrowing `J64LtB`): at an obtuse angle `0 4 3`
the codim-4 position `Δ235 = Δ025 = 0` with the angle `4 3 5` not acute, the angle `4 0 5` not acute and `a5 ≤ 1`;
at an acute angle the `J64LtB` letter and `025` or `235` not strictly down at level 1 (`lexAny_of_j64Face`). -/
def J64LtC {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 →
    (⟪x 0 - x 4, x 3 - x 4⟫ < 0 →
      F.f 6 (x 4) - F.f 6 (x 6) = 0 ∧ ⟪x 4 - x 3, x 5 - x 3⟫ ≤ 0 ∧ F.f 2 (x 4) - F.f 2 (x 6) = 0 ∧
        ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 ∧ oblX0 x 5 ≤ 1) ∧
    (0 < ⟪x 0 - x 4, x 3 - x 4⟫ → 1 < oblX0 x 4 → ∀ s t : ℝ, 0 < s → 0 < t → 1 < s + t →
      x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) → 1 < t ∧ ¬ K0Dn F 7 ∧ ¬ J64SideOK F ∧
        (0 ≤ F.f 2 (x 4) - F.f 2 (x 6) ∨ 0 ≤ F.f 6 (x 4) - F.f 6 (x 6)))

/-- **Without a lex cell the narrowed `64` tie letters hold** (`j64LtB_of`, `lexAny_of_j64C4`,
`lexAny_of_j64Face`). -/
theorem j64LtC_of (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) : J64LtC F := by
  intro h4 h5
  have hB := j64LtB_of F hL h4 h5
  refine ⟨fun hob => ?_, fun hac ha4 s t hs ht hst hdec => ?_⟩
  swap
  · obtain ⟨h1, h2, h3⟩ := hB.2 hac ha4 s t hs ht hst hdec
    refine ⟨h1, h2, h3, ?_⟩
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    exact hL (lexAny_of_j64Face F h4 h5 hc.1 hc.2)
  obtain ⟨h6, h435, h2⟩ := hB.1 hob
  refine ⟨h6, h435, h2, ?_⟩
  by_contra hc
  rw [not_and_or, not_le, not_le] at hc
  exact hL (lexAny_of_j64C4 F h4 h5 hob h435 h6 h2 hc)

/-- `Q45ResWR8` with the obtuse codim-4 letter narrowed (and its mirror, the `52` tie, `π24`). -/
def Q45ResWR13 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR8 F ∧ J64LtC F ∧ J64LtC (Sym.sym24 F)

/-- **On the hole, `Q45ResWR8 ⊆ Q45ResWR13`** (`LexAny` is excluded by `HoleFull`). -/
theorem q45ResWR13_of_R8 {F : S0xFac 9 s0x_S24 x} (hr : Q45ResWR8 F) (hF : HoleFull x F) : Q45ResWR13 F :=
  ⟨hr, j64LtC_of F hF.1.2.2.2.1, j64LtC_of (Sym.sym24 F) (fun h => hF.1.2.2.2.1 (Sym.lexAny_sym F h))⟩

/-- [OPEN] **The special piece with the narrowed codim-4 `64` / `52` tie letter, Rupert form**: `OpenSpecialR8`
with `Q45ResWR13` in place of `Q45ResWR8` (equivalent to it: `openSpecialR13_iff_R8`). -/
def OpenSpecialR13 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR13 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR13 ↔ OpenSpecialR8` (`q45ResWR13_of_R8`; the other direction is
`Q45ResWR13 ⊆ Q45ResWR8`). -/
theorem openSpecialR13_iff_R8 : OpenSpecialR13 ↔ OpenSpecialR8 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR13_of_R8 hr hF) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR13 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R13 (h : OpenSpecialR13) : OpenSpecialQU :=
  openSpecialQU_of_R8 (openSpecialR13_iff_R8.1 h)

/-- [PROVED] Generic + special (narrowed codim-4 `64` / `52` tie letter) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R13 (h1 : OpenOB1) (h2 : OpenSpecialR13) : Open24Rupert :=
  open24Rupert_of_split_R8 h1 (openSpecialR13_iff_R8.1 h2)

end IJ64Res

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR13` (IMPJ64). -/
theorem open24Rupert_of_cellCoverEmpty28_R13 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR13) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R8 hN (OSpec.openSpecialR13_iff_R8.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR13`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R13 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR13) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R8 hN (OSpec.openSpecialR13_iff_R8.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR13`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R13 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR13) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R8 hN (OSpec.openSpecialR13_iff_R8.1 hS)

end Minimality.T24.Cell
