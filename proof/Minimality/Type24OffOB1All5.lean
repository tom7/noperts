module

public import Minimality.Type24OffOB1All4

/-!
# Type 24 off-`OB1`: the `R25z` corner of `J64GL3` by the diagonal view `(x 4 - x 5, u0, x 2 - x 6)` (job OFFZ)

nopert229 notes/RESMAP-OFFOB1.md section OFFZ.

`R25z` (`J64GL3`, `Type24OffOB1All4.lean`) is the codimension-5 corner `2 ~ 4 ~ 5 ~ 6` along `u0 = x 0 - x 3` of the
right-angle `64` tie: the diagonals `03` and `45` of the quadrilateral `0345` are perpendicular.  No view led by `u0`
is a lex cell there (at `u0` every facet but `0345` is strict, so the rim is `0 5 2 6 4` or `3 4 6 2 5`, and both need
`2` between `4` and `5` along the line `45`, while the valley letter `β ≥ 0` puts it beyond `5`).  The view
`(x 4 - x 5, x 0 - x 3, x 2 - x 6)` (along the other diagonal) is a lex cell on most of the corner.  On `R25z` its
level 1 `d = x 4 - x 5` gives from the locus alone: `0 ~ 3` and `4 ~ 6` along `d` (the ties), `3 < 4` and `5 < 3`
along `d` (`offz_43`, `offz_35`: the diagonals cross), `2 < 3` along `d` (`offz_23`: the valley letter); membership
gives the facets `025 046 235 346` at level 1 and `0345` edge-on at levels 1 and 2.  The remaining letters are metric:
the facets `012 016 126 236` along `d`, `0345` along `x 2 - x 6` (`2` above or below `6` over `0345`), and the place
of `x 1` along `d`.  Two sign classes (`OffzZ1`: `2` above `6`, rim `0 1 2 3 4`; `OffzZ2`: `2` below `6`, rim
`0 1 6 3 5`) give `lexAny_of_offzZ1`, `lexAny_of_offzZ2`.

`J64GL4` is `J64GL3` with the `R25z` disjunct narrowed to `¬ OffzZ1 ∧ ¬ OffzZ2`; `Q45ResWAll6` is `Q45ResWAll5`
with `J64RightG4`; `openSpecialAll6_iff_All5`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section OFFZ
open Minimality.LexCell Minimality.GenRev Minimality.T24.ViewGen

/-! ## The letters the locus gives along `d = x 4 - x 5` -/

/-- `4 ~ 5` along `u0` on `R25z` (`4 ~ 6` on the `64` tie, `2 ~ 6` and `2 ~ 5`). -/
theorem offz_45u (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫) (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) :
    ⟪x 4, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫ := by
  have := jgl_46u F h4 h5; linarith

/-- `0 ~ 3` along `d` on `R25z` (the diagonals are perpendicular). -/
theorem offz_03 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫) (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) :
    ⟪x 0, x 4 - x 5⟫ = ⟪x 3, x 4 - x 5⟫ := by
  have e := offz_45u F h4 h5 h25 h26
  have e2 : ⟪x 0 - x 3, x 4 - x 5⟫ = 0 := by
    rw [inner_sub_right, real_inner_comm (x 4) (x 0 - x 3), real_inner_comm (x 5) (x 0 - x 3)]; linarith
  rw [inner_sub_left] at e2; linarith

/-- `4 ~ 6` along `d` on the `64` tie. -/
theorem offz_46 (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) :
    ⟪x 4, x 4 - x 5⟫ = ⟪x 6, x 4 - x 5⟫ := by
  have e : ⟪x 6 - x 4, x 4 - x 5⟫ = 0 := by
    rw [show x 4 - x 5 = (x 4 - x 0) - (x 5 - x 0) by abel, inner_sub_right, h4, h5, sub_zero]
  rw [inner_sub_left] at e; linarith

/-- **The diagonals cross**: on `R25z`, `5 < 3 < 4` along `d` (`3 ~ 0`; from `x 3 - x 0 = s e4 + t e5`, `s, t > 0`:
`s ⟪e4, d⟫ = -t ⟪e5, d⟫` and `⟪e4, d⟫ - ⟪e5, d⟫ = |d|² > 0`). -/
theorem offz_543 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫) (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) :
    ⟪x 5, x 4 - x 5⟫ < ⟪x 3, x 4 - x 5⟫ ∧ ⟪x 3, x 4 - x 5⟫ < ⟪x 4, x 4 - x 5⟫ := by
  obtain ⟨s, t, hs, ht, -, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have e03 := offz_03 F h4 h5 h25 h26
  have hd : 0 < ⟪x 4 - x 5, x 4 - x 5⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  set a := ⟪x 4 - x 0, x 4 - x 5⟫
  set b := ⟪x 5 - x 0, x 4 - x 5⟫
  have e1 : ⟪x 3 - x 0, x 4 - x 5⟫ = s * a + t * b := by
    rw [hdec, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have e0 : ⟪x 3 - x 0, x 4 - x 5⟫ = 0 := by rw [inner_sub_left]; linarith
  have eab : a - b = ⟪x 4 - x 5, x 4 - x 5⟫ := by
    simp only [a, b, ← inner_sub_left]; congr 1; abel
  have ha : 0 < a := by
    by_contra hn; push Not at hn
    have : t * b ≥ 0 := by nlinarith
    have : b ≥ 0 := by
      by_contra hb; push Not at hb; nlinarith
    linarith
  have hb : b < 0 := by
    by_contra hn; push Not at hn
    have : s * a > 0 := mul_pos hs ha
    nlinarith
  have ea : a = ⟪x 4, x 4 - x 5⟫ - ⟪x 0, x 4 - x 5⟫ := by simp only [a, inner_sub_left]
  have eb : b = ⟪x 5, x 4 - x 5⟫ - ⟪x 0, x 4 - x 5⟫ := by simp only [b, inner_sub_left]
  constructor <;> linarith

/-- **`2 < 3` along `d`** on `R25z` in the `5`-valley: `s ⟪x 5 - x 2, d⟫ = (s + t) β ≥ 0` (`2 ~ 5` along `u0`),
then `5 < 3` (`offz_543`). -/
theorem offz_23 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫) (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫)
    (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫) : ⟪x 2, x 4 - x 5⟫ < ⟪x 3, x 4 - x 5⟫ := by
  obtain ⟨s, t, hs, ht, -, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have h53 := (offz_543 F h4 h5 h25 h26).1
  have hu : ⟪x 5 - x 2, x 0 - x 3⟫ = 0 := by rw [inner_sub_left]; linarith
  have hu' : ⟪x 5 - x 2, x 3 - x 0⟫ = 0 := by
    rw [show x 3 - x 0 = -(x 0 - x 3) by abel, inner_neg_right, hu, neg_zero]
  rw [hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hu'
  have hb : ⟪x 5 - x 2, x 5 - x 0⟫ ≤ 0 := by rw [inner_sub_left]; linarith
  have e : ⟪x 5 - x 2, x 4 - x 5⟫ = ⟪x 5 - x 2, x 4 - x 0⟫ - ⟪x 5 - x 2, x 5 - x 0⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  have key : 0 ≤ s * ⟪x 5 - x 2, x 4 - x 5⟫ := by rw [e]; nlinarith
  have h0 : 0 ≤ ⟪x 5 - x 2, x 4 - x 5⟫ := by
    by_contra hn; push Not at hn; nlinarith
  rw [inner_sub_left] at h0; linarith

/-! ## The two sign classes of the view `(x 4 - x 5, x 0 - x 3, x 2 - x 6)` -/

/-- **Class `Z1`** (`2` above `6` over `0345`): `012` down, `016 126 236` up along `d = x 4 - x 5`, `0345` down
along `x 2 - x 6`, and `2 < 1 < 0` along `d`.  Rim `0 1 2 3 4`. -/
def OffzZ1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 0, x 4 - x 5⟫ < 0 ∧ 0 < ⟪F.N 1, x 4 - x 5⟫ ∧ 0 < ⟪F.N 5, x 4 - x 5⟫ ∧ 0 < ⟪F.N 7, x 4 - x 5⟫ ∧
    ⟪F.N 3, x 2 - x 6⟫ < 0 ∧ ⟪x 1, x 4 - x 5⟫ < ⟪x 0, x 4 - x 5⟫ ∧ ⟪x 2, x 4 - x 5⟫ < ⟪x 1, x 4 - x 5⟫

/-- **Class `Z2`** (`2` below `6` over `0345`): `012 126 236` down, `016` up along `d`, `0345` up along `x 2 - x 6`,
and `0 < 1 < 6` along `d`.  Rim `0 1 6 3 5`. -/
def OffzZ2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 0, x 4 - x 5⟫ < 0 ∧ 0 < ⟪F.N 1, x 4 - x 5⟫ ∧ ⟪F.N 5, x 4 - x 5⟫ < 0 ∧ ⟪F.N 7, x 4 - x 5⟫ < 0 ∧
    0 < ⟪F.N 3, x 2 - x 6⟫ ∧ ⟪x 0, x 4 - x 5⟫ < ⟪x 1, x 4 - x 5⟫ ∧ ⟪x 1, x 4 - x 5⟫ < ⟪x 6, x 4 - x 5⟫

/-- Rim of class `Z1`. -/
def rimZ1 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
/-- Up facets of class `Z1` (`016 046 126 236 346`). -/
def UZ1 : Finset (Fin 9) := {1, 4, 5, 7, 8}
/-- Down facets of class `Z1` (`012 025 0345 235`). -/
def DnZ1 : Finset (Fin 9) := {0, 2, 3, 6}
/-- Rim of class `Z2`. -/
def rimZ2 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
/-- Up facets of class `Z2` (`016 0345 046 346`). -/
def UZ2 : Finset (Fin 9) := {1, 3, 4, 8}
/-- Down facets of class `Z2` (`012 025 126 235 236`). -/
def DnZ2 : Finset (Fin 9) := {0, 2, 5, 6, 7}

set_option maxHeartbeats 1000000 in
/-- **`OFFZ-Z1`**: on `R25z` (`64` tie, `2 ~ 5` and `2 ~ 6` along `u0`) in the `5`-valley, the letters `OffzZ1` make
the view `(x 4 - x 5, x 0 - x 3, x 2 - x 6)` a lex cell (rim `0 1 2 3 4`). -/
theorem lexAny_of_offzZ1 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫)
    (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫) (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hZ : OffzZ1 F) :
    Gen.LexAny F := by
  obtain ⟨f0, f1, f5, f7, f3, r10, r21⟩ := hZ
  have e03 := offz_03 F h4 h5 h25 h26
  have g := offz_543 F h4 h5 h25 h26
  have g23 := offz_23 F h4 h5 h25 h26 hv2
  have h04 : ⟪x 0, x 4 - x 5⟫ < ⟪x 4, x 4 - x 5⟫ := by linarith [g.2]
  exact lexAny_of_view F ![.pair 4 5, .pair 0 3, .pair 2 6] 0 rimZ1 UZ1 DnZ1
    [(0, 0, .neg), (1, 0, .pos), (5, 0, .pos), (7, 0, .pos), (3, 2, .neg)] ⟨f0, f1, f5, f7, f3⟩
    [[(1, 0, 0, .neg)], [(2, 1, 0, .neg)], [(2, 3, 0, .neg)], [(3, 4, 0, .neg)], [(0, 4, 0, .neg)]]
    ⟨r10, r21, g23, g.2, h04⟩ [] trivial [] trivial (by decide)

set_option maxHeartbeats 1000000 in
/-- **`OFFZ-Z2`**: as `OFFZ-Z1` with the letters `OffzZ2` (rim `0 1 6 3 5`). -/
theorem lexAny_of_offzZ2 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hZ : OffzZ2 F) : Gen.LexAny F := by
  obtain ⟨f0, f1, f5, f7, f3, r01, r16⟩ := hZ
  have e03 := offz_03 F h4 h5 h25 h26
  have e46 := offz_46 h4 h5
  have g := offz_543 F h4 h5 h25 h26
  have h36 : ⟪x 3, x 4 - x 5⟫ < ⟪x 6, x 4 - x 5⟫ := by linarith [g.2]
  have h50 : ⟪x 5, x 4 - x 5⟫ < ⟪x 0, x 4 - x 5⟫ := by linarith [g.1]
  exact lexAny_of_view F ![.pair 4 5, .pair 0 3, .pair 2 6] 0 rimZ2 UZ2 DnZ2
    [(0, 0, .neg), (1, 0, .pos), (5, 0, .neg), (7, 0, .neg), (3, 2, .pos)] ⟨f0, f1, f5, f7, f3⟩
    [[(0, 1, 0, .neg)], [(1, 6, 0, .neg)], [(3, 6, 0, .neg)], [(5, 3, 0, .neg)], [(5, 0, 0, .neg)]]
    ⟨r01, r16, h36, g.1, h50⟩ [] trivial [] trivial (by decide)


/-! ## `J64GL4`: the `R25z` corner without the two view classes -/

/-- **`J64GL3` with `R25z` narrowed** (premises as `J64GL`): on `R25z` (`2 ~ 5` and `2 ~ 6` along `u0`) neither
`OffzZ1` nor `OffzZ2` holds; the other disjuncts as in `J64GL3`. -/
def J64GL4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 → ⟪x 0 - x 4, x 3 - x 4⟫ = 0 →
    1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 → (1 < oblX0 x 4 ∨ 1 < oblX0 x 5) →
    ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ → ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫ →
    (⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫ ∧
      ((⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫ ∧ ⟪x 2 - x 5, x 4 - x 0⟫ = 0 ∧ ⟪x 0 - x 5, x 3 - x 5⟫ = 0) ∨
        (⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫ ∧ ¬ OffzZ1 F ∧ ¬ OffzZ2 F))) ∨
    (⟪x 5, x 0 - x 3⟫ < ⟪x 2, x 0 - x 3⟫ ∧ ⟪x 6, x 0 - x 3⟫ ≤ ⟪x 2, x 0 - x 3⟫ ∧
      (⟪x 5 - x 4, w25 x⟫ = 0 ∨ (0 < ⟪x 5 - x 4, w25 x⟫ ∧ ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫) ∨
        (⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 ∧
          (0 ≤ ⟪F.N 7, w25 x⟫ ∨ (0 < ⟪x 5 - x 4, w25 x⟫ ∧ 0 ≤ ⟪F.N 8, w25 x⟫))))) ∨
    (⟪x 2, x 0 - x 3⟫ < ⟪x 5, x 0 - x 3⟫ ∧ ⟪x 2, x 0 - x 3⟫ < ⟪x 6, x 0 - x 3⟫ ∧ ⟪F.N 6, w24 x⟫ ≤ 0 ∧
      (⟪x 5 - x 4, w24 x⟫ = 0 ∨ (⟪F.N 6, w24 x⟫ = 0 ∧ 0 < ⟪x 5 - x 4, w24 x⟫)))

/-- [PROVED] **Without a lex cell, `J64GL3 ⊆ J64GL4`** (`OFFZ-Z1`, `OFFZ-Z2`). -/
theorem offz_GL4_of {F : S0xFac 9 s0x_S24 x} (hL : ¬ Gen.LexAny F) (h : J64GL3 F) : J64GL4 F := by
  intro h4 h5 hra ha4 ha5 hw hv2 hv3
  rcases h h4 h5 hra ha4 ha5 hw hv2 hv3 with ⟨h25, hb | hz⟩ | h2 | h3
  · exact Or.inl ⟨h25, Or.inl hb⟩
  · exact Or.inl ⟨h25, Or.inr ⟨hz, fun hZ => hL (lexAny_of_offzZ1 F h4 h5 hv2 h25 hz hZ),
      fun hZ => hL (lexAny_of_offzZ2 F h4 h5 h25 hz hZ)⟩⟩
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

/-- [PROVED] `J64GL4 ⊆ J64GL3` (no hypotheses). -/
theorem offz_GL3_of4 {F : S0xFac 9 s0x_S24 x} (h : J64GL4 F) : J64GL3 F := by
  intro h4 h5 hra ha4 ha5 hw hv2 hv3
  rcases h h4 h5 hra ha4 ha5 hw hv2 hv3 with ⟨h25, hb | ⟨hz, -, -⟩⟩ | h2 | h3
  · exact Or.inl ⟨h25, Or.inl hb⟩
  · exact Or.inl ⟨h25, Or.inr hz⟩
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

/-- `J64GL4` on both sides (the `64` tie and, through `π24`, the `52` tie). -/
def J64RightG4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  J64GL4 F ∧ J64GL4 (Sym.sym24 F)

/-- [PROVED] **Without a lex cell, `J64RightG3 ⊆ J64RightG4`**. -/
theorem offz_rightG4_of {F : S0xFac 9 s0x_S24 x} (hL : ¬ Gen.LexAny F) (h : J64RightG3 F) : J64RightG4 F :=
  ⟨offz_GL4_of hL h.1, offz_GL4_of (fun h' => hL (Sym.lexAny_sym F h')) h.2⟩

/-- [PROVED] `J64RightG4 ⊆ J64RightG3`. -/
theorem offz_rightG3_of4 {F : S0xFac 9 s0x_S24 x} (h : J64RightG4 F) : J64RightG3 F :=
  ⟨offz_GL3_of4 h.1, offz_GL3_of4 h.2⟩

end OFFZ

/-! ## The combined residue `Q45ResWAll6` -/

/-- [OPEN residue] **`Q45ResWAll5` with the view classes `Z1`, `Z2` removed from `R25z`** (`J64RightG4` for
`J64RightG3`; nopert229 notes/RESMAP-OFFOB1.md OFFZ).  Sampled: 82 of the 442 eval4 residue points of `R25z`
(9435 exact corner points) are left, every one with a generic leaf. -/
def Q45ResWAll6 (F : S0xFac 9 s0x_S24 x) : Prop :=
  NoWall45 x ∧ NoK0S3 F ∧ Q45ResWR33 F ∧ Q45ResWR34 F ∧ Q45ResWR24 F ∧
    (Q45ResWR31 F ∧ J64RightG4 F ∧ J64JL3 F ∧ J64JL3 (Sym.sym24 F)) ∧
    (Q45ResWR9 F ∧ K0S3TieRes F ∧ K0V61Res F ∧ K0E12GRes F)

/-- [PROVED] On the hole, `Q45ResWAll5 ⊆ Q45ResWAll6`. -/
theorem q45ResWAll6_of_all5 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll5 F) (hF : HoleFull x F) :
    Q45ResWAll6 F := by
  obtain ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, hG, hJ, hJs⟩, hK⟩ := h
  exact ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, offz_rightG4_of hF.1.2.2.2.1 hG, hJ, hJs⟩, hK⟩

/-- [PROVED] `Q45ResWAll6 ⊆ Q45ResWAll5` (no hypotheses). -/
theorem q45ResWAll5_of_all6 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll6 F) : Q45ResWAll5 F := by
  obtain ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, hG, hJ, hJs⟩, hK⟩ := h
  exact ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, offz_rightG3_of4 hG, hJ, hJs⟩, hK⟩

/-- [PROVED] Under the frame signs, `¬ OB1 x` and `HoleFull x F`, every `Q45ResWR2U` point lies in `Q45ResWAll6`. -/
theorem q45ResWAll6_of_R2U {F : S0xFac 9 s0x_S24 x} (hO : ¬ H24K.SAT.OB1 x)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hr : Q45ResWR2U F) (hF : HoleFull x F) : Q45ResWAll6 F :=
  q45ResWAll6_of_all5 (q45ResWAll5_of_R2U hO h4 h5 b1 b2 b3 b4 hr hF) hF

/-- [OPEN] **The combined off-`OB1` Prop at `Q45ResWAll6`** (equivalent: `openSpecialAll6_iff_All5`). -/
def OpenSpecialAll6 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWAll6 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialAll6 ↔ OpenSpecialAll5`. -/
theorem openSpecialAll6_iff_All5 : OpenSpecialAll6 ↔ OpenSpecialAll5 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWAll6_of_all5 hr hF) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWAll5_of_all6 hr) hF⟩

/-- [PROVED] `OpenSpecialAll6 ↔ OpenSpecialR2U`. -/
theorem openSpecialAll6_iff_R2U : OpenSpecialAll6 ↔ OpenSpecialR2U :=
  openSpecialAll6_iff_All5.trans openSpecialAll5_iff_R2U

/-- [PROVED] `OpenSpecialAll6 → OpenSpecialQU`. -/
theorem openSpecialQU_of_All6 (h : OpenSpecialAll6) : OpenSpecialQU :=
  openSpecialQU_of_All5 (openSpecialAll6_iff_All5.1 h)

/-- [PROVED] Generic + combined special (`OpenSpecialAll6`) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_All6 (h1 : OpenOB1) (h2 : OpenSpecialAll6) : Open24Rupert :=
  open24Rupert_of_split_All5 h1 (openSpecialAll6_iff_All5.1 h2)

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialAll6`. -/
theorem open24Rupert_of_cellCoverEmpty28_All6 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialAll6) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_All5 hN (OSpec.openSpecialAll6_iff_All5.1 hS)

/-- [PROVED] `OB1HoleCore` + `OSpec.OpenSpecialAll6` assemble to `Open24Rupert`. -/
theorem open24Rupert_of_ob1HoleCore_All6 (h1 : OB1HoleCore) (h2 : OSpec.OpenSpecialAll6) : Open24Rupert :=
  open24Rupert_of_ob1HoleCore_All5 h1 (OSpec.openSpecialAll6_iff_All5.1 h2)

/-- [PROVED] `OB1OpenEmpty` + `OSpec.OpenSpecialAll6` assemble to `Open24Rupert`. -/
theorem open24Rupert_of_ob1OpenEmpty_All6 (h1 : OB1OpenEmpty) (h2 : OSpec.OpenSpecialAll6) : Open24Rupert :=
  open24Rupert_of_ob1OpenEmpty_All5 h1 (OSpec.openSpecialAll6_iff_All5.1 h2)

end Minimality.T24.Cell
