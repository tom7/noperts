module

public import Minimality.Type24OffOB1All6

/-!
# Type 24 off-`OB1`: the edge view `(x 3 - x 6, x 1 - x 0, x 0 - x 1)` on all `J64GL` pieces (job OFFX)

nopert229 notes/RESMAP-OFFOB1.md section OFFX.

After OFFZ / OFFV (`Type24OffOB1All5.lean`, `Type24OffOB1All6.lean`) the pieces `R25z`, `R25bb`, `GLw25`, `GLw24`
of `J64GL5` keep the points where `x 1` sits on the wrong side of `x 0` along `d = x 4 - x 5`.  On those the view
`(x 3 - x 6, x 1 - x 0, x 0 - x 1)` leads.  Level 1 is the edge `36`, so `236`, `346` are edge-on there and decided at
level 2 by `x 1 - x 0`.

* `OffxA1` (rim `0 2 6 4`) and `OffxA2` (rim `0 1 2 6 4`) are letter-only classes; `offx_lexAny_A1`, `offx_lexAny_A2`
  hold on every type-24 shape.
* On the `J64GL` premises (`64` tie: `x 6 - x 4` normal to `0345`; right angle `0 4 3`) three letters come free:
  `0 ~ 4` along `x 3 - x 6` (`offx_04`), `6 < 4` along `x 3 - x 6` (`offx_64`), and `N346` is a positive multiple of
  `x 4 - x 0` (`offx_n346`), so `346` along `x 1 - x 0` is the angle `1 0 4` (`offx_346`).  The locus classes
  `OffxJ1`, `OffxJ2` keep only the metric letters (`lexAny_of_offxJ1`, `lexAny_of_offxJ2`).
* The next two views on what is left are also led by an edge (facets through it are edge-on and decided by
  membership): `(x 1 - x 2, x 0 - x 1, x 3 - x 0)` with classes `OffxB1` (rim `0 1 6 4`), `OffxB2` (rim `0 1 6 3 5`),
  and `(x 1 - x 6, x 0 - x 1, x 2 - x 0)` with `OffxC1` (rim `0 1 2 5`), `OffxC2` (rim `0 1 2 3 4`), `OffxC3`
  (rim `0 1 2 5 3 4`); letters only, all metric (`offx_lexAny_B1` .. `offx_lexAny_C3`).

`J64GL6` is `J64GL5` with `OffxNone` (no class) on the premises; `Q45ResWAll8` is `Q45ResWAll7` with `J64RightG6`;
`openSpecialAll8_iff_All7`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section OFFX
open Minimality.LexCell Minimality.GenRev Minimality.T24.ViewGen

/-! ## The view lemmas with letters only -/

/-- Rim `0 2 6 4` of class `A1`. -/
def offx_rimA1 : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
/-- Up facets of class `A1`: `025 0345 235 236 346`. -/
def offx_UA1 : Finset (Fin 9) := {2, 3, 6, 7, 8}
/-- Down facets of class `A1`: `012 016 046 126`. -/
def offx_DnA1 : Finset (Fin 9) := {0, 1, 4, 5}
/-- Rim `0 1 2 6 4` of class `A2`. -/
def offx_rimA2 : ZMod 5 → Fin 7 := ![0, 1, 2, 6, 4]
/-- Up facets of class `A2`: `012 025 0345 235 236 346`. -/
def offx_UA2 : Finset (Fin 9) := {0, 2, 3, 6, 7, 8}
/-- Down facets of class `A2`: `016 046 126`. -/
def offx_DnA2 : Finset (Fin 9) := {1, 4, 5}

/-- **Class `A1`** of the view `(x 3 - x 6, x 1 - x 0, x 0 - x 1)`: `012` down, `025` up along `x 3 - x 6`, `236`,
`346` up along `x 1 - x 0`; along `x 3 - x 6`: `2 < 0`, `0 ~ 4`, `6 < 4`; `0 < 4` along `x 1 - x 0`.  Rim `0 2 6 4`. -/
def OffxA1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 0, x 3 - x 6⟫ < 0 ∧ 0 < ⟪F.N 2, x 3 - x 6⟫ ∧ 0 < ⟪F.N 7, x 1 - x 0⟫ ∧ 0 < ⟪F.N 8, x 1 - x 0⟫ ∧
    ⟪x 2, x 3 - x 6⟫ < ⟪x 0, x 3 - x 6⟫ ∧ ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫ ∧
    ⟪x 6, x 3 - x 6⟫ < ⟪x 4, x 3 - x 6⟫ ∧ ⟪x 0, x 1 - x 0⟫ < ⟪x 4, x 1 - x 0⟫

/-- **Class `A2`**: `012` up, `025` up along `x 3 - x 6`, `236`, `346` up along `x 1 - x 0`; along `x 3 - x 6`:
`2 < 1 < 0`, `0 ~ 4`, `6 < 4`; `0 < 4` along `x 1 - x 0`.  Rim `0 1 2 6 4`. -/
def OffxA2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 0, x 3 - x 6⟫ ∧ 0 < ⟪F.N 2, x 3 - x 6⟫ ∧ 0 < ⟪F.N 7, x 1 - x 0⟫ ∧ 0 < ⟪F.N 8, x 1 - x 0⟫ ∧
    ⟪x 1, x 3 - x 6⟫ < ⟪x 0, x 3 - x 6⟫ ∧ ⟪x 2, x 3 - x 6⟫ < ⟪x 1, x 3 - x 6⟫ ∧
    ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫ ∧ ⟪x 6, x 3 - x 6⟫ < ⟪x 4, x 3 - x 6⟫ ∧ ⟪x 0, x 1 - x 0⟫ < ⟪x 4, x 1 - x 0⟫

set_option maxHeartbeats 1000000 in
/-- **`OFFX-A1`**: the letters `OffxA1` make `(x 3 - x 6, x 1 - x 0, x 0 - x 1)` a lex cell (rim `0 2 6 4`; the
facets `016 046 126` down and `0345 235` up along `x 3 - x 6` are membership letters, `236 346` are edge-on). -/
theorem offx_lexAny_A1 (F : S0xFac 9 s0x_S24 x) (hA : OffxA1 F) : Gen.LexAny F := by
  obtain ⟨f0, f2, f7, f8, r20, r04, r64, s04⟩ := hA
  exact lexAny_of_view F ![.pair 3 6, .pair 1 0, .pair 0 1] 0 offx_rimA1 offx_UA1 offx_DnA1
    [(0, 0, .neg), (2, 0, .pos), (7, 1, .pos), (8, 1, .pos)] ⟨f0, f2, f7, f8⟩
    [[(2, 0, 0, .neg)], [(0, 4, 0, .zero)], [(6, 4, 0, .neg)], [(6, 0, 0, .neg)], [(0, 4, 1, .neg)]]
    ⟨r20, r04, r64, (show ⟪x 6, x 3 - x 6⟫ < ⟪x 0, x 3 - x 6⟫ by linarith), s04⟩ [] trivial [] trivial (by decide)

set_option maxHeartbeats 1000000 in
/-- **`OFFX-A2`**: the letters `OffxA2` make the same view a lex cell (rim `0 1 2 6 4`). -/
theorem offx_lexAny_A2 (F : S0xFac 9 s0x_S24 x) (hA : OffxA2 F) : Gen.LexAny F := by
  obtain ⟨f0, f2, f7, f8, r10, r21, r04, r64, s04⟩ := hA
  exact lexAny_of_view F ![.pair 3 6, .pair 1 0, .pair 0 1] 0 offx_rimA2 offx_UA2 offx_DnA2
    [(0, 0, .pos), (2, 0, .pos), (7, 1, .pos), (8, 1, .pos)] ⟨f0, f2, f7, f8⟩
    [[(1, 0, 0, .neg)], [(2, 1, 0, .neg)], [(0, 4, 0, .zero)], [(6, 4, 0, .neg)], [(6, 0, 0, .neg)],
      [(0, 4, 1, .neg)]]
    ⟨r10, r21, r04, r64, (show ⟪x 6, x 3 - x 6⟫ < ⟪x 0, x 3 - x 6⟫ by linarith), s04⟩ [] trivial [] trivial (by decide)

/-! ## Letters from the `J64GL` premises -/

/-- `0 ~ 4` along `x 3 - x 6` (`x 4 - x 0` is orthogonal to `x 6 - x 4` and to `x 3 - x 4`). -/
theorem offx_04 (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) :
    ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫ := by
  have e : ⟪x 0 - x 4, x 3 - x 6⟫ = 0 := by
    rw [show x 3 - x 6 = (x 3 - x 4) - (x 6 - x 4) by abel, inner_sub_right, hra,
      show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left, real_inner_comm, h4]
    ring
  rw [inner_sub_left] at e
  linarith

/-- `x 3 - x 4` lies in `0345`, so it is orthogonal to `x 6 - x 4`. -/
theorem offx_perp34 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) : ⟪x 6 - x 4, x 3 - x 4⟫ = 0 := by
  obtain ⟨s, t, -, -, -, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have h34 : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
    rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, hdec]; module
  rw [h34, inner_add_right, real_inner_smul_right, real_inner_smul_right, h4, h5]
  ring

/-- `6 < 4` along `x 3 - x 6`: `⟪x 6 - x 4, x 3 - x 6⟫ = -|x 6 - x 4|²`. -/
theorem offx_64 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) : ⟪x 6, x 3 - x 6⟫ < ⟪x 4, x 3 - x 6⟫ := by
  have hP : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have e : ⟪x 6 - x 4, x 3 - x 6⟫ = ⟪x 6 - x 4, x 3 - x 4⟫ - ⟪x 6 - x 4, x 6 - x 4⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [offx_perp34 F h4 h5, inner_sub_left] at e
  linarith

/-- On the `J64GL` premises `N346` is a positive multiple of `x 4 - x 0` (both are orthogonal to `x 6 - x 4` and
`x 3 - x 4`, which are independent). -/
theorem offx_n346 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) :
    ∃ r : ℝ, 0 < r ∧ F.N 8 = r • (x 4 - x 0) := by
  have hp := offx_perp34 F h4 h5
  have h43 : ⟪x 4 - x 0, x 3 - x 4⟫ = 0 := by
    rw [show x 4 - x 0 = -(x 0 - x 4) by abel, inner_neg_left, hra, neg_zero]
  have hz : ∀ a b : Fin 7, a ∈ s0x_S24 8 → b ∈ s0x_S24 8 → ⟪F.N 8, x a - x b⟫ = 0 := fun a b ha hb => by
    rw [F.inner_sub, F.zero 8 a ha, F.zero 8 b hb, sub_zero]
  have h33 : ⟪x 3 - x 4, x 3 - x 4⟫ ≠ 0 :=
    (real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))).ne'
  obtain ⟨r, hr⟩ := parallel_of_perp (x 6 - x 4) (x 3 - x 4) (x 4 - x 0) (F.N 8) (x 3 - x 4)
    (ViewGen.sub_ne_zero_of_ne F (by decide)) (ViewGen.sub_ne_zero_of_ne F (by decide))
    (by rw [real_inner_comm]; exact h4) h43 (hz 6 4 (by decide) (by decide)) (hz 3 4 (by decide) (by decide))
    (by rw [real_inner_comm]; exact hp) h33
  refine ⟨r, ?_, hr⟩
  have hn : ⟪F.N 8, x 0 - x 4⟫ < 0 := by
    rw [F.inner_sub, F.zero 8 4 (by decide), sub_zero]; exact F.neg 8 0 (by decide)
  have hP : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  rw [hr, real_inner_smul_left, show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_right] at hn
  nlinarith

/-- **`346` along `x 1 - x 0` is the angle `1 0 4`**: on the `J64GL` premises, `0 < 4` along `x 1 - x 0` puts `346`
up along `x 1 - x 0`. -/
theorem offx_346 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (h : ⟪x 0, x 1 - x 0⟫ < ⟪x 4, x 1 - x 0⟫) : 0 < ⟪F.N 8, x 1 - x 0⟫ := by
  obtain ⟨r, hr, e⟩ := offx_n346 F h4 h5 hra
  rw [e, real_inner_smul_left, inner_sub_left]
  exact mul_pos hr (by linarith)

/-- **Class `J1`** (class `A1` on the `J64GL` premises): `012` down, `025` up along `x 3 - x 6`, `236` up along
`x 1 - x 0`, `2 < 0` along `x 3 - x 6`, `0 < 4` along `x 1 - x 0`. -/
def OffxJ1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 0, x 3 - x 6⟫ < 0 ∧ 0 < ⟪F.N 2, x 3 - x 6⟫ ∧ 0 < ⟪F.N 7, x 1 - x 0⟫ ∧
    ⟪x 2, x 3 - x 6⟫ < ⟪x 0, x 3 - x 6⟫ ∧ ⟪x 0, x 1 - x 0⟫ < ⟪x 4, x 1 - x 0⟫

/-- **Class `J2`** (class `A2` on the `J64GL` premises): `012` up, `025` up along `x 3 - x 6`, `236` up along
`x 1 - x 0`, `2 < 1 < 0` along `x 3 - x 6`, `0 < 4` along `x 1 - x 0`. -/
def OffxJ2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 0, x 3 - x 6⟫ ∧ 0 < ⟪F.N 2, x 3 - x 6⟫ ∧ 0 < ⟪F.N 7, x 1 - x 0⟫ ∧
    ⟪x 1, x 3 - x 6⟫ < ⟪x 0, x 3 - x 6⟫ ∧ ⟪x 2, x 3 - x 6⟫ < ⟪x 1, x 3 - x 6⟫ ∧
    ⟪x 0, x 1 - x 0⟫ < ⟪x 4, x 1 - x 0⟫

/-- **`OFFX-J1`**: on the `J64GL` premises, class `J1` gives a lex cell. -/
theorem lexAny_of_offxJ1 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hJ : OffxJ1 F) : Gen.LexAny F := by
  obtain ⟨f0, f2, f7, r20, s04⟩ := hJ
  exact offx_lexAny_A1 F ⟨f0, f2, f7, offx_346 F h4 h5 hra s04, r20, offx_04 h4 hra, offx_64 F h4 h5, s04⟩

/-- **`OFFX-J2`**: on the `J64GL` premises, class `J2` gives a lex cell. -/
theorem lexAny_of_offxJ2 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hJ : OffxJ2 F) : Gen.LexAny F := by
  obtain ⟨f0, f2, f7, r10, r21, s04⟩ := hJ
  exact offx_lexAny_A2 F
    ⟨f0, f2, f7, offx_346 F h4 h5 hra s04, r10, r21, offx_04 h4 hra, offx_64 F h4 h5, s04⟩

/-! ## The edge view `(x 1 - x 2, x 0 - x 1, x 3 - x 0)` (letters only) -/

/-- Rim `0 1 6 4` of class `B1`. -/
def offx_rimB1 : ZMod 4 → Fin 7 := ![0, 1, 6, 4]
/-- Up facets of class `B1`: `016 046`. -/
def offx_UB1 : Finset (Fin 9) := {1, 4}
/-- Down facets of class `B1`: `012 025 0345 126 235 236 346`. -/
def offx_DnB1 : Finset (Fin 9) := {0, 2, 3, 5, 6, 7, 8}
/-- Rim `0 1 6 3 5` of class `B2`. -/
def offx_rimB2 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
/-- Up facets of class `B2`: `016 0345 046 346`. -/
def offx_UB2 : Finset (Fin 9) := {1, 3, 4, 8}
/-- Down facets of class `B2`: `012 025 126 235 236`. -/
def offx_DnB2 : Finset (Fin 9) := {0, 2, 5, 6, 7}

/-- **Class `B1`** of the view `(x 1 - x 2, x 0 - x 1, x 3 - x 0)`: `0345` down, `046` up, `346` down along
`x 1 - x 2`; along `x 1 - x 2`, `4` is below `0`, `1`, `6`, and `1` is not below both `0` and `6`.  Rim `0 1 6 4`. -/
def OffxB1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 3, x 1 - x 2⟫ < 0 ∧ 0 < ⟪F.N 4, x 1 - x 2⟫ ∧ ⟪F.N 8, x 1 - x 2⟫ < 0 ∧
    ⟪x 4, x 1 - x 2⟫ < ⟪x 0, x 1 - x 2⟫ ∧ ⟪x 4, x 1 - x 2⟫ < ⟪x 1, x 1 - x 2⟫ ∧
    ⟪x 4, x 1 - x 2⟫ < ⟪x 6, x 1 - x 2⟫ ∧ (⟪x 0, x 1 - x 2⟫ < ⟪x 1, x 1 - x 2⟫ ∨ ⟪x 6, x 1 - x 2⟫ < ⟪x 1, x 1 - x 2⟫)

/-- **Class `B2`**: `0345`, `046`, `346` up along `x 1 - x 2`, and `5 < 3 < 6 < 1 < 0` along `x 1 - x 2`.
Rim `0 1 6 3 5`. -/
def OffxB2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 3, x 1 - x 2⟫ ∧ 0 < ⟪F.N 4, x 1 - x 2⟫ ∧ 0 < ⟪F.N 8, x 1 - x 2⟫ ∧
    ⟪x 1, x 1 - x 2⟫ < ⟪x 0, x 1 - x 2⟫ ∧ ⟪x 6, x 1 - x 2⟫ < ⟪x 1, x 1 - x 2⟫ ∧
    ⟪x 3, x 1 - x 2⟫ < ⟪x 6, x 1 - x 2⟫ ∧ ⟪x 5, x 1 - x 2⟫ < ⟪x 3, x 1 - x 2⟫

set_option maxHeartbeats 1000000 in
/-- **`OFFX-B1`**: the letters `OffxB1` make `(x 1 - x 2, x 0 - x 1, x 3 - x 0)` a lex cell (rim `0 1 6 4`; `012`
and `126` are edge-on at level 1 and decided by membership at levels 3 and 2). -/
theorem offx_lexAny_B1 (F : S0xFac 9 s0x_S24 x) (hB : OffxB1 F) : Gen.LexAny F := by
  obtain ⟨f3, f4, f8, r40, r41, r46, r1⟩ := hB
  exact lexAny_of_view F ![.pair 1 2, .pair 0 1, .pair 3 0] 0 offx_rimB1 offx_UB1 offx_DnB1
    [(3, 0, .neg), (4, 0, .pos), (8, 0, .neg)] ⟨f3, f4, f8⟩
    [[(4, 0, 0, .neg)], [(4, 1, 0, .neg)], [(4, 6, 0, .neg)], [(0, 1, 0, .neg), (6, 1, 0, .neg)]]
    ⟨r40, r41, r46, r1⟩ [] trivial [] trivial (by decide)

set_option maxHeartbeats 1000000 in
/-- **`OFFX-B2`**: the letters `OffxB2` make the same view a lex cell (rim `0 1 6 3 5`). -/
theorem offx_lexAny_B2 (F : S0xFac 9 s0x_S24 x) (hB : OffxB2 F) : Gen.LexAny F := by
  obtain ⟨f3, f4, f8, r10, r61, r36, r53⟩ := hB
  exact lexAny_of_view F ![.pair 1 2, .pair 0 1, .pair 3 0] 0 offx_rimB2 offx_UB2 offx_DnB2
    [(3, 0, .pos), (4, 0, .pos), (8, 0, .pos)] ⟨f3, f4, f8⟩
    [[(1, 0, 0, .neg)], [(6, 1, 0, .neg)], [(3, 6, 0, .neg)], [(5, 3, 0, .neg)]]
    ⟨r10, r61, r36, r53⟩ [] trivial [] trivial (by decide)

/-! ## The edge view `(x 1 - x 6, x 0 - x 1, x 2 - x 0)` (letters only) -/

/-- Rim `0 1 2 5` of class `C1`. -/
def offx_rimC1 : ZMod 4 → Fin 7 := ![0, 1, 2, 5]
/-- Up facets of class `C1`: `012 025`. -/
def offx_UC1 : Finset (Fin 9) := {0, 2}
/-- Down facets of class `C1`. -/
def offx_DnC1 : Finset (Fin 9) := {1, 3, 4, 5, 6, 7, 8}
/-- Rim `0 1 2 3 4` of class `C2`. -/
def offx_rimC2 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
/-- Up facets of class `C2`: `012 025 0345 235`. -/
def offx_UC2 : Finset (Fin 9) := {0, 2, 3, 6}
/-- Down facets of class `C2`. -/
def offx_DnC2 : Finset (Fin 9) := {1, 4, 5, 7, 8}
/-- Rim `0 1 2 5 3 4` of class `C3`. -/
def offx_rimC3 : ZMod 6 → Fin 7 := ![0, 1, 2, 5, 3, 4]
/-- Up facets of class `C3`: `012 025 0345`. -/
def offx_UC3 : Finset (Fin 9) := {0, 2, 3}
/-- Down facets of class `C3`. -/
def offx_DnC3 : Finset (Fin 9) := {1, 4, 5, 6, 7, 8}

/-- **Class `C1`** of the view `(x 1 - x 6, x 0 - x 1, x 2 - x 0)`: `025` up, `0345`, `235` down along `x 1 - x 6`;
along `x 1 - x 6`, `5` is below `0` and `2`, and `1` is not below both.  Rim `0 1 2 5`. -/
def OffxC1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 2, x 1 - x 6⟫ ∧ ⟪F.N 3, x 1 - x 6⟫ < 0 ∧ ⟪F.N 6, x 1 - x 6⟫ < 0 ∧
    ⟪x 5, x 1 - x 6⟫ < ⟪x 0, x 1 - x 6⟫ ∧ ⟪x 5, x 1 - x 6⟫ < ⟪x 2, x 1 - x 6⟫ ∧
    (⟪x 0, x 1 - x 6⟫ < ⟪x 1, x 1 - x 6⟫ ∨ ⟪x 2, x 1 - x 6⟫ < ⟪x 1, x 1 - x 6⟫)

/-- **Class `C2`**: `025`, `0345`, `235` up along `x 1 - x 6`, and `4 < 3 < 2 < 1 < 0` along `x 1 - x 6`.
Rim `0 1 2 3 4`. -/
def OffxC2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 2, x 1 - x 6⟫ ∧ 0 < ⟪F.N 3, x 1 - x 6⟫ ∧ 0 < ⟪F.N 6, x 1 - x 6⟫ ∧
    ⟪x 1, x 1 - x 6⟫ < ⟪x 0, x 1 - x 6⟫ ∧ ⟪x 2, x 1 - x 6⟫ < ⟪x 1, x 1 - x 6⟫ ∧
    ⟪x 3, x 1 - x 6⟫ < ⟪x 2, x 1 - x 6⟫ ∧ ⟪x 4, x 1 - x 6⟫ < ⟪x 3, x 1 - x 6⟫

/-- **Class `C3`**: `025`, `0345` up, `235` down along `x 1 - x 6`, and `4 < 3 < 5 < 2 < 1 < 0` along `x 1 - x 6`.
Rim `0 1 2 5 3 4`. -/
def OffxC3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 2, x 1 - x 6⟫ ∧ 0 < ⟪F.N 3, x 1 - x 6⟫ ∧ ⟪F.N 6, x 1 - x 6⟫ < 0 ∧
    ⟪x 1, x 1 - x 6⟫ < ⟪x 0, x 1 - x 6⟫ ∧ ⟪x 2, x 1 - x 6⟫ < ⟪x 1, x 1 - x 6⟫ ∧
    ⟪x 5, x 1 - x 6⟫ < ⟪x 2, x 1 - x 6⟫ ∧ ⟪x 3, x 1 - x 6⟫ < ⟪x 5, x 1 - x 6⟫ ∧
    ⟪x 4, x 1 - x 6⟫ < ⟪x 3, x 1 - x 6⟫

set_option maxHeartbeats 1000000 in
/-- **`OFFX-C1`**: the letters `OffxC1` make `(x 1 - x 6, x 0 - x 1, x 2 - x 0)` a lex cell (rim `0 1 2 5`; `016`
and `126` are edge-on at level 1 and decided by membership). -/
theorem offx_lexAny_C1 (F : S0xFac 9 s0x_S24 x) (hC : OffxC1 F) : Gen.LexAny F := by
  obtain ⟨f2, f3, f6, r50, r52, r1⟩ := hC
  exact lexAny_of_view F ![.pair 1 6, .pair 0 1, .pair 2 0] 0 offx_rimC1 offx_UC1 offx_DnC1
    [(2, 0, .pos), (3, 0, .neg), (6, 0, .neg)] ⟨f2, f3, f6⟩
    [[(5, 0, 0, .neg)], [(5, 2, 0, .neg)], [(0, 1, 0, .neg), (2, 1, 0, .neg)]]
    ⟨r50, r52, r1⟩ [] trivial [] trivial (by decide)

set_option maxHeartbeats 1000000 in
/-- **`OFFX-C2`**: the letters `OffxC2` make the same view a lex cell (rim `0 1 2 3 4`). -/
theorem offx_lexAny_C2 (F : S0xFac 9 s0x_S24 x) (hC : OffxC2 F) : Gen.LexAny F := by
  obtain ⟨f2, f3, f6, r10, r21, r32, r43⟩ := hC
  exact lexAny_of_view F ![.pair 1 6, .pair 0 1, .pair 2 0] 0 offx_rimC2 offx_UC2 offx_DnC2
    [(2, 0, .pos), (3, 0, .pos), (6, 0, .pos)] ⟨f2, f3, f6⟩
    [[(1, 0, 0, .neg)], [(2, 1, 0, .neg)], [(3, 2, 0, .neg)], [(4, 3, 0, .neg)]]
    ⟨r10, r21, r32, r43⟩ [] trivial [] trivial (by decide)

set_option maxHeartbeats 1000000 in
/-- **`OFFX-C3`**: the letters `OffxC3` make the same view a lex cell (rim `0 1 2 5 3 4`). -/
theorem offx_lexAny_C3 (F : S0xFac 9 s0x_S24 x) (hC : OffxC3 F) : Gen.LexAny F := by
  obtain ⟨f2, f3, f6, r10, r21, r52, r35, r43⟩ := hC
  exact lexAny_of_view F ![.pair 1 6, .pair 0 1, .pair 2 0] 0 offx_rimC3 offx_UC3 offx_DnC3
    [(2, 0, .pos), (3, 0, .pos), (6, 0, .neg)] ⟨f2, f3, f6⟩
    [[(1, 0, 0, .neg)], [(2, 1, 0, .neg)], [(5, 2, 0, .neg)], [(3, 5, 0, .neg)], [(4, 3, 0, .neg)]]
    ⟨r10, r21, r52, r35, r43⟩ [] trivial [] trivial (by decide)

/-- None of the seven edge-view classes of OFFX (`J1`, `J2` are taken on the `J64GL` premises). -/
def OffxNone {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ¬ OffxJ1 F ∧ ¬ OffxJ2 F ∧ ¬ OffxB1 F ∧ ¬ OffxB2 F ∧ ¬ OffxC1 F ∧ ¬ OffxC2 F ∧ ¬ OffxC3 F

/-! ## `J64GL6`: all `J64GL` pieces without the OFFX classes -/

/-- **`J64GL5` without the edge-view classes**: on the `J64GL` premises (`64` tie, right angle `0 4 3`) none of
the classes (`OffxNone`).  The pieces `R25bb`, `R25z`, `GLw25`, `GLc`, `GLw24` stay as in `J64GL5`. -/
def J64GL6 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  J64GL5 F ∧ (⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 → ⟪x 0 - x 4, x 3 - x 4⟫ = 0 →
    OffxNone F)

/-- [PROVED] **Without a lex cell, `J64GL5 ⊆ J64GL6`** (`OFFX-J1` .. `OFFX-C3`). -/
theorem offx_GL6_of {F : S0xFac 9 s0x_S24 x} (hL : ¬ Gen.LexAny F) (h : J64GL5 F) : J64GL6 F :=
  ⟨h, fun h4 h5 hra => ⟨fun hJ => hL (lexAny_of_offxJ1 F h4 h5 hra hJ),
    fun hJ => hL (lexAny_of_offxJ2 F h4 h5 hra hJ), fun hB => hL (offx_lexAny_B1 F hB),
    fun hB => hL (offx_lexAny_B2 F hB), fun hC => hL (offx_lexAny_C1 F hC), fun hC => hL (offx_lexAny_C2 F hC),
    fun hC => hL (offx_lexAny_C3 F hC)⟩⟩

/-- [PROVED] `J64GL6 ⊆ J64GL5` (no hypotheses). -/
theorem offx_GL5_of6 {F : S0xFac 9 s0x_S24 x} (h : J64GL6 F) : J64GL5 F := h.1

/-- `J64GL6` on both sides (the `64` tie and, through `π24`, the `52` tie). -/
def J64RightG6 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  J64GL6 F ∧ J64GL6 (Sym.sym24 F)

/-- [PROVED] **Without a lex cell, `J64RightG5 ⊆ J64RightG6`**. -/
theorem offx_rightG6_of {F : S0xFac 9 s0x_S24 x} (hL : ¬ Gen.LexAny F) (h : J64RightG5 F) : J64RightG6 F :=
  ⟨offx_GL6_of hL h.1, offx_GL6_of (fun h' => hL (Sym.lexAny_sym F h')) h.2⟩

/-- [PROVED] `J64RightG6 ⊆ J64RightG5`. -/
theorem offx_rightG5_of6 {F : S0xFac 9 s0x_S24 x} (h : J64RightG6 F) : J64RightG5 F :=
  ⟨offx_GL5_of6 h.1, offx_GL5_of6 h.2⟩

end OFFX

/-! ## The combined residue `Q45ResWAll8` -/

/-- [OPEN residue] **`Q45ResWAll7` with the edge-view classes removed from all `J64GL` pieces** (`J64RightG6` for
`J64RightG5`; nopert229 notes/RESMAP-OFFOB1.md OFFX). -/
def Q45ResWAll8 (F : S0xFac 9 s0x_S24 x) : Prop :=
  NoWall45 x ∧ NoK0S3 F ∧ Q45ResWR33 F ∧ Q45ResWR34 F ∧ Q45ResWR24 F ∧
    (Q45ResWR31 F ∧ J64RightG6 F ∧ J64JL3 F ∧ J64JL3 (Sym.sym24 F)) ∧
    (Q45ResWR9 F ∧ K0S3TieRes F ∧ K0V61Res F ∧ K0E12GRes F)

/-- [PROVED] On the hole, `Q45ResWAll7 ⊆ Q45ResWAll8`. -/
theorem q45ResWAll8_of_all7 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll7 F) (hF : HoleFull x F) :
    Q45ResWAll8 F := by
  obtain ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, hG, hJ, hJs⟩, hK⟩ := h
  exact ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, offx_rightG6_of hF.1.2.2.2.1 hG, hJ, hJs⟩, hK⟩

/-- [PROVED] `Q45ResWAll8 ⊆ Q45ResWAll7` (no hypotheses). -/
theorem q45ResWAll7_of_all8 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll8 F) : Q45ResWAll7 F := by
  obtain ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, hG, hJ, hJs⟩, hK⟩ := h
  exact ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, offx_rightG5_of6 hG, hJ, hJs⟩, hK⟩

/-- [PROVED] Under the frame signs, `¬ OB1 x` and `HoleFull x F`, every `Q45ResWR2U` point lies in `Q45ResWAll8`. -/
theorem q45ResWAll8_of_R2U {F : S0xFac 9 s0x_S24 x} (hO : ¬ H24K.SAT.OB1 x)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hr : Q45ResWR2U F) (hF : HoleFull x F) : Q45ResWAll8 F :=
  q45ResWAll8_of_all7 (q45ResWAll7_of_R2U hO h4 h5 b1 b2 b3 b4 hr hF) hF

/-- [OPEN] **The combined off-`OB1` Prop at `Q45ResWAll8`** (equivalent: `openSpecialAll8_iff_All7`). -/
def OpenSpecialAll8 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWAll8 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialAll8 ↔ OpenSpecialAll7`. -/
theorem openSpecialAll8_iff_All7 : OpenSpecialAll8 ↔ OpenSpecialAll7 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWAll8_of_all7 hr hF) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWAll7_of_all8 hr) hF⟩

/-- [PROVED] `OpenSpecialAll8 ↔ OpenSpecialR2U`. -/
theorem openSpecialAll8_iff_R2U : OpenSpecialAll8 ↔ OpenSpecialR2U :=
  openSpecialAll8_iff_All7.trans openSpecialAll7_iff_R2U

/-- [PROVED] `OpenSpecialAll8 → OpenSpecialQU`. -/
theorem openSpecialQU_of_All8 (h : OpenSpecialAll8) : OpenSpecialQU :=
  openSpecialQU_of_All7 (openSpecialAll8_iff_All7.1 h)

/-- [PROVED] Generic + combined special (`OpenSpecialAll8`) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_All8 (h1 : OpenOB1) (h2 : OpenSpecialAll8) : Open24Rupert :=
  open24Rupert_of_split_All7 h1 (openSpecialAll8_iff_All7.1 h2)

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialAll8`. -/
theorem open24Rupert_of_cellCoverEmpty28_All8 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialAll8) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_All7 hN (OSpec.openSpecialAll8_iff_All7.1 hS)

/-- [PROVED] `OB1HoleCore` + `OSpec.OpenSpecialAll8` assemble to `Open24Rupert`. -/
theorem open24Rupert_of_ob1HoleCore_All8 (h1 : OB1HoleCore) (h2 : OSpec.OpenSpecialAll8) : Open24Rupert :=
  open24Rupert_of_ob1HoleCore_All7 h1 (OSpec.openSpecialAll8_iff_All7.1 h2)

/-- [PROVED] `OB1OpenEmpty` + `OSpec.OpenSpecialAll8` assemble to `Open24Rupert`. -/
theorem open24Rupert_of_ob1OpenEmpty_All8 (h1 : OB1OpenEmpty) (h2 : OSpec.OpenSpecialAll8) : Open24Rupert :=
  open24Rupert_of_ob1OpenEmpty_All7 h1 (OSpec.openSpecialAll8_iff_All7.1 h2)

end Minimality.T24.Cell
