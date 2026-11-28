module

public import Minimality.Type24OffOB1All5

/-!
# Type 24 off-`OB1`: `R25bb`, `GLw25`, `GLw24` by the diagonal view `(x 4 - x 5, u0, x 2 - x 6)` (job OFFV)

nopert229 notes/RESMAP-OFFOB1.md section OFFV.

OFFZ (`Type24OffOB1All5.lean`) proved that the view `(x 4 - x 5, x 0 - x 3, x 2 - x 6)` is a lex cell on the `R25z`
corner under two sign classes.  Here the view lemmas are stated with **letters only** (no locus): `OffvL1` (rim
`0 1 2 3 4`) and `OffvL2` (rim `0 1 6 3 5`) are ten sign conditions along `d = x 4 - x 5` and `x 2 - x 6`, and
`offv_lexAny_L1`, `offv_lexAny_L2` hold on every type-24 shape (`lexAny_of_offzZ1` / `Z2` are special cases,
`offv_L1_of_offzZ1`, `offv_L2_of_offzZ2`).  The same view leads on the pieces `R25bb`, `GLw25`, `GLw24` of `J64GL4`.

Letters from the locus (the rest are metric and stay in the classes):
* `offv_acute`, `offv_ang4`, `offv_ang5`: a right angle of the convex quadrilateral `0 4 3 5` at `4` puts `0` and `3`
  below `4` along `d`; one at `5` puts them above `5`.
* `R25bb` (`x 2 - x 5` and `x 6 - x 4` both normal to `0345`): `2 ~ 5` along `d` (`offv_bb25`), and `126`, `236` along
  `d` have the sign opposite to `0345` along `x 2 - x 6` (`offv_bb_dn`, `offv_bb_up`, through `parallel_of_perp`).
  So on `R25bb` the classes `OffvB1` / `OffvB2` keep five letters: `012` down, `016` up, `0345` along `x 2 - x 6`
  and the place of `x 1` along `d` (`lexAny_of_offvB1`, `lexAny_of_offvB2`).
* `GLw25`, `GLw24`: narrowed by `¬ OffvL1 ∧ ¬ OffvL2` (only `0 < 4`, `3 < 4`, `4 ~ 6` along `d` follow from the
  `J64GL` premises; the others are metric).

`J64GL5` is `J64GL4` with these narrowings; `Q45ResWAll7` is `Q45ResWAll6` with `J64RightG5`;
`openSpecialAll7_iff_All6`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section OFFV
open Minimality.LexCell Minimality.GenRev Minimality.T24.ViewGen

/-! ## The view lemmas with letters only -/

/-- **Class `L1`** of the view `(x 4 - x 5, x 0 - x 3, x 2 - x 6)`, `d = x 4 - x 5`: `012` down, `016 126 236` up
along `d`, `0345` down along `x 2 - x 6`, `2 < 1 < 0`, `2 < 3 < 4` and `0 < 4` along `d`.  Rim `0 1 2 3 4`. -/
def OffvL1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 0, x 4 - x 5⟫ < 0 ∧ 0 < ⟪F.N 1, x 4 - x 5⟫ ∧ 0 < ⟪F.N 5, x 4 - x 5⟫ ∧ 0 < ⟪F.N 7, x 4 - x 5⟫ ∧
    ⟪F.N 3, x 2 - x 6⟫ < 0 ∧ ⟪x 1, x 4 - x 5⟫ < ⟪x 0, x 4 - x 5⟫ ∧ ⟪x 2, x 4 - x 5⟫ < ⟪x 1, x 4 - x 5⟫ ∧
    ⟪x 2, x 4 - x 5⟫ < ⟪x 3, x 4 - x 5⟫ ∧ ⟪x 3, x 4 - x 5⟫ < ⟪x 4, x 4 - x 5⟫ ∧ ⟪x 0, x 4 - x 5⟫ < ⟪x 4, x 4 - x 5⟫

/-- **Class `L2`**: `012 126 236` down, `016` up along `d`, `0345` up along `x 2 - x 6`, `0 < 1 < 6`, `5 < 3 < 6`
and `5 < 0` along `d`.  Rim `0 1 6 3 5`. -/
def OffvL2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 0, x 4 - x 5⟫ < 0 ∧ 0 < ⟪F.N 1, x 4 - x 5⟫ ∧ ⟪F.N 5, x 4 - x 5⟫ < 0 ∧ ⟪F.N 7, x 4 - x 5⟫ < 0 ∧
    0 < ⟪F.N 3, x 2 - x 6⟫ ∧ ⟪x 0, x 4 - x 5⟫ < ⟪x 1, x 4 - x 5⟫ ∧ ⟪x 1, x 4 - x 5⟫ < ⟪x 6, x 4 - x 5⟫ ∧
    ⟪x 3, x 4 - x 5⟫ < ⟪x 6, x 4 - x 5⟫ ∧ ⟪x 5, x 4 - x 5⟫ < ⟪x 3, x 4 - x 5⟫ ∧ ⟪x 5, x 4 - x 5⟫ < ⟪x 0, x 4 - x 5⟫

set_option maxHeartbeats 1000000 in
/-- **`OFFV-L1`**: the letters `OffvL1` make `(x 4 - x 5, x 0 - x 3, x 2 - x 6)` a lex cell (rim `0 1 2 3 4`; the
facets `025 046 235 346` along `d` and `0345` at levels 1, 2 are membership letters). -/
theorem offv_lexAny_L1 (F : S0xFac 9 s0x_S24 x) (hL : OffvL1 F) : Gen.LexAny F := by
  obtain ⟨f0, f1, f5, f7, f3, r10, r21, r23, r34, r04⟩ := hL
  exact lexAny_of_view F ![.pair 4 5, .pair 0 3, .pair 2 6] 0 rimZ1 UZ1 DnZ1
    [(0, 0, .neg), (1, 0, .pos), (5, 0, .pos), (7, 0, .pos), (3, 2, .neg)] ⟨f0, f1, f5, f7, f3⟩
    [[(1, 0, 0, .neg)], [(2, 1, 0, .neg)], [(2, 3, 0, .neg)], [(3, 4, 0, .neg)], [(0, 4, 0, .neg)]]
    ⟨r10, r21, r23, r34, r04⟩ [] trivial [] trivial (by decide)

set_option maxHeartbeats 1000000 in
/-- **`OFFV-L2`**: the letters `OffvL2` make the same view a lex cell (rim `0 1 6 3 5`). -/
theorem offv_lexAny_L2 (F : S0xFac 9 s0x_S24 x) (hL : OffvL2 F) : Gen.LexAny F := by
  obtain ⟨f0, f1, f5, f7, f3, r01, r16, r36, r53, r50⟩ := hL
  exact lexAny_of_view F ![.pair 4 5, .pair 0 3, .pair 2 6] 0 rimZ2 UZ2 DnZ2
    [(0, 0, .neg), (1, 0, .pos), (5, 0, .neg), (7, 0, .neg), (3, 2, .pos)] ⟨f0, f1, f5, f7, f3⟩
    [[(0, 1, 0, .neg)], [(1, 6, 0, .neg)], [(3, 6, 0, .neg)], [(5, 3, 0, .neg)], [(5, 0, 0, .neg)]]
    ⟨r01, r16, r36, r53, r50⟩ [] trivial [] trivial (by decide)

/-- On `R25z` (OFFZ), class `Z1` is class `L1` (the missing letters are `offz_23`, `offz_543`). -/
theorem offv_L1_of_offzZ1 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫)
    (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫) (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hZ : OffzZ1 F) :
    OffvL1 F := by
  obtain ⟨f0, f1, f5, f7, f3, r10, r21⟩ := hZ
  have e03 := offz_03 F h4 h5 h25 h26
  have g := offz_543 F h4 h5 h25 h26
  exact ⟨f0, f1, f5, f7, f3, r10, r21, offz_23 F h4 h5 h25 h26 hv2, g.2, by linarith [g.2]⟩

/-- On `R25z` (OFFZ), class `Z2` is class `L2`. -/
theorem offv_L2_of_offzZ2 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hZ : OffzZ2 F) : OffvL2 F := by
  obtain ⟨f0, f1, f5, f7, f3, r01, r16⟩ := hZ
  have e03 := offz_03 F h4 h5 h25 h26
  have e46 := offz_46 h4 h5
  have g := offz_543 F h4 h5 h25 h26
  exact ⟨f0, f1, f5, f7, f3, r01, r16, by linarith [g.2], g.1, by linarith [g.1]⟩

/-! ## Right angles of the quadrilateral `0 4 3 5` -/

/-- **Acute neighbours of a right angle**: if `σ (p' - p) = s (q - p) + t (r - p)` with `t > 0`, `s + t > σ`
(`p'` beyond the line `q r` seen from `p`) and the angle `p q p'` is right, then the angle `p q r` is acute. -/
theorem offv_acute {p q r p' : ℝ³} {s t σ : ℝ} (ht : 0 < t) (hst : σ < s + t) (hq : q ≠ p)
    (hdec : σ • (p' - p) = s • (q - p) + t • (r - p)) (hra : ⟪p - q, p' - q⟫ = 0) : 0 < ⟪q - p, q - r⟫ := by
  have hP : 0 < ⟪q - p, q - p⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr hq)
  have e1 : σ * ⟪p - q, p' - q⟫ = -((s - σ) * ⟪q - p, q - p⟫ + t * ⟪q - p, r - p⟫) := by
    rw [← real_inner_smul_right, show σ • (p' - q) = σ • (p' - p) - σ • (q - p) by rw [← smul_sub]; congr 1; abel,
      hdec, show p - q = -(q - p) by abel]
    simp only [inner_neg_left, inner_sub_right, inner_add_right, real_inner_smul_right]; ring
  rw [hra, mul_zero] at e1
  have e2 : ⟪q - p, q - r⟫ = ⟪q - p, q - p⟫ - ⟪q - p, r - p⟫ := by rw [← inner_sub_right]; congr 1; abel
  rw [e2]
  rcases le_or_gt ⟪q - p, r - p⟫ 0 with hc | hc
  · linarith
  · have h1 : 0 < σ - s := by
      by_contra hn; push Not at hn; nlinarith [mul_pos ht hc]
    nlinarith [mul_pos hc (show 0 < s + t - σ by linarith)]

/-- The quadrilateral seen from `3`: `(s + t - 1) (x 0 - x 3) = s (x 4 - x 3) + t (x 5 - x 3)`. -/
theorem offv_dec3 {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    (s + t - 1) • (x 0 - x 3) = s • (x 4 - x 3) + t • (x 5 - x 3) := by
  rw [show x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) by abel, show x 5 - x 3 = (x 5 - x 0) - (x 3 - x 0) by abel,
    show x 0 - x 3 = -(x 3 - x 0) by abel, hdec]
  module

/-- **`OFFV-ANG4`**: a right angle at `4` puts `0` and `3` below `4` along `d = x 4 - x 5`. -/
theorem offv_ang4 (F : S0xFac 9 s0x_S24 x) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) :
    ⟪x 0, x 4 - x 5⟫ < ⟪x 4, x 4 - x 5⟫ ∧ ⟪x 3, x 4 - x 5⟫ < ⟪x 4, x 4 - x 5⟫ := by
  obtain ⟨s, t, -, ht, hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have a0 := offv_acute (σ := 1) ht hst (ViewGen.sub_ne_zero_of_ne F (by decide : (4 : Fin 7) ≠ 0) |> sub_ne_zero.mp)
    (by rw [one_smul]; exact hdec) hra
  have hra' : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hra
  have a3 := offv_acute ht (by linarith : s + t - 1 < s + t)
    (ViewGen.sub_ne_zero_of_ne F (by decide : (4 : Fin 7) ≠ 3) |> sub_ne_zero.mp) (offv_dec3 hdec) hra'
  rw [inner_sub_left] at a0 a3
  constructor <;> linarith

/-- **`OFFV-ANG5`**: a right angle at `5` puts `0` and `3` above `5` along `d = x 4 - x 5`. -/
theorem offv_ang5 (F : S0xFac 9 s0x_S24 x) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0) :
    ⟪x 5, x 4 - x 5⟫ < ⟪x 0, x 4 - x 5⟫ ∧ ⟪x 5, x 4 - x 5⟫ < ⟪x 3, x 4 - x 5⟫ := by
  obtain ⟨s, t, hs, -, hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have a0 := offv_acute (σ := 1) (r := x 4) hs (by linarith : (1 : ℝ) < t + s)
    (ViewGen.sub_ne_zero_of_ne F (by decide : (5 : Fin 7) ≠ 0) |> sub_ne_zero.mp)
    (by rw [one_smul, hdec, add_comm]) hr5
  have hr5' : ⟪x 3 - x 5, x 0 - x 5⟫ = 0 := by rw [real_inner_comm]; exact hr5
  have a3 := offv_acute (r := x 4) hs (by linarith : s + t - 1 < t + s)
    (ViewGen.sub_ne_zero_of_ne F (by decide : (5 : Fin 7) ≠ 3) |> sub_ne_zero.mp)
    (by rw [offv_dec3 hdec, add_comm]) hr5'
  rw [show x 5 - x 4 = -(x 4 - x 5) by abel, inner_neg_right, inner_sub_left] at a0 a3
  constructor <;> linarith

/-! ## `R25bb`: the letters the locus gives -/

/-- `2 ~ 5` along `d` on `R25bb` (`x 2 - x 5` is orthogonal to `x 4 - x 0` and `x 5 - x 0`). -/
theorem offv_bb25 (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫) (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) :
    ⟪x 2, x 4 - x 5⟫ = ⟪x 5, x 4 - x 5⟫ := by
  have e : ⟪x 2 - x 5, x 4 - x 5⟫ = ⟪x 2 - x 5, x 4 - x 0⟫ - ⟪x 2 - x 5, x 5 - x 0⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [he, inner_sub_left, inner_sub_left (x 2), hb] at e
  linarith

/-- On `R25bb` the two verticals are parallel: `(x 2 - x 5) - (x 6 - x 4)` is a multiple of `x 6 - x 4` (both are
orthogonal to `x 4 - x 0` and `x 5 - x 0`; `x 3 - x 4` is orthogonal to the first and not to the second). -/
theorem offv_bb_par (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) : ∃ r : ℝ, (x 2 - x 5) - (x 6 - x 4) = r • (x 6 - x 4) := by
  obtain ⟨s, t, -, -, -, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hsu : ⟪x 3 - x 4, x 4 - x 0⟫ = 0 := by
    rw [show x 4 - x 0 = -(x 0 - x 4) by abel, inner_neg_right, real_inner_comm, hra, neg_zero]
  refine parallel_of_perp (x 4 - x 0) (x 5 - x 0) (x 6 - x 4) _ (x 3 - x 4)
    (ViewGen.sub_ne_zero_of_ne F (by decide)) (ViewGen.sub_ne_zero_of_ne F (by decide)) h4 h5
    (by rw [inner_sub_left, he, h4, sub_zero]) (by rw [inner_sub_left, inner_sub_left, h5, hb]; ring) hsu ?_
  intro h0
  have h34 : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
    rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, hdec]; module
  have hz : ⟪x 3 - x 4, x 3 - x 4⟫ = 0 := by
    nth_rw 2 [h34]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hsu, h0]; ring
  exact ViewGen.sub_ne_zero_of_ne F (by decide : (3 : Fin 7) ≠ 4) (inner_self_eq_zero.mp hz)

/-- **`OFFV-BB`**: on `R25bb`, `0345` along `x 2 - x 6` and `126`, `236` along `d` are `r` times membership values
(`⟪N3, x 6 - x 4⟫ < 0`, `⟪N126, x 6 - x 4⟫ > 0`, `⟪N236, x 6 - x 4⟫ > 0`). -/
theorem offv_bb_rel (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) : ∃ r : ℝ, ⟪F.N 3, x 2 - x 6⟫ = r * F.f 3 (x 6) ∧
      ⟪F.N 5, x 4 - x 5⟫ = -(r * F.f 5 (x 4)) ∧ ⟪F.N 7, x 4 - x 5⟫ = -(r * F.f 7 (x 4)) := by
  obtain ⟨r, hr⟩ := offv_bb_par F h4 h5 hra hb he
  have ed : x 4 - x 5 = ((x 2 - x 5) - (x 6 - x 4)) + (x 6 - x 2) := by abel
  have eq : x 2 - x 6 = ((x 2 - x 5) - (x 6 - x 4)) - (x 4 - x 5) := by abel
  refine ⟨r, ?_, ?_, ?_⟩
  · rw [eq, inner_sub_right, hr, real_inner_smul_right, F.inner_sub, F.inner_sub,
      F.zero 3 4 (by decide), F.zero 3 5 (by decide)]; ring
  · rw [ed, inner_add_right, hr, real_inner_smul_right, F.inner_sub, F.inner_sub,
      F.zero 5 6 (by decide), F.zero 5 2 (by decide)]; ring
  · rw [ed, inner_add_right, hr, real_inner_smul_right, F.inner_sub, F.inner_sub,
      F.zero 7 6 (by decide), F.zero 7 2 (by decide)]; ring

/-- On `R25bb` with `0345` down along `x 2 - x 6` (`2` above `6`), `126` and `236` are up along `d`. -/
theorem offv_bb_dn (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hQ : ⟪F.N 3, x 2 - x 6⟫ < 0) :
    0 < ⟪F.N 5, x 4 - x 5⟫ ∧ 0 < ⟪F.N 7, x 4 - x 5⟫ := by
  obtain ⟨r, e3, e5, e7⟩ := offv_bb_rel F h4 h5 hra hb he
  have n3 := F.neg 3 6 (by decide); have n5 := F.neg 5 4 (by decide); have n7 := F.neg 7 4 (by decide)
  have hr : 0 < r := by by_contra hn; push Not at hn; nlinarith
  constructor <;> nlinarith

/-- On `R25bb` with `0345` up along `x 2 - x 6` (`2` below `6`), `126` and `236` are down along `d`. -/
theorem offv_bb_up (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hQ : 0 < ⟪F.N 3, x 2 - x 6⟫) :
    ⟪F.N 5, x 4 - x 5⟫ < 0 ∧ ⟪F.N 7, x 4 - x 5⟫ < 0 := by
  obtain ⟨r, e3, e5, e7⟩ := offv_bb_rel F h4 h5 hra hb he
  have n3 := F.neg 3 6 (by decide); have n5 := F.neg 5 4 (by decide); have n7 := F.neg 7 4 (by decide)
  have hr : r < 0 := by by_contra hn; push Not at hn; nlinarith
  constructor <;> nlinarith

/-- **Class `B1`** on `R25bb` (`2` above `6` over `0345`): `012` down, `016` up along `d`, `0345` down along
`x 2 - x 6`, `2 < 1 < 0` along `d`.  The other five letters of `OffvL1` follow from the locus. -/
def OffvB1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 0, x 4 - x 5⟫ < 0 ∧ 0 < ⟪F.N 1, x 4 - x 5⟫ ∧ ⟪F.N 3, x 2 - x 6⟫ < 0 ∧
    ⟪x 1, x 4 - x 5⟫ < ⟪x 0, x 4 - x 5⟫ ∧ ⟪x 2, x 4 - x 5⟫ < ⟪x 1, x 4 - x 5⟫

/-- **Class `B2`** on `R25bb` (`2` below `6`): `012` down, `016` up along `d`, `0345` up along `x 2 - x 6`,
`0 < 1 < 6` along `d`. -/
def OffvB2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 0, x 4 - x 5⟫ < 0 ∧ 0 < ⟪F.N 1, x 4 - x 5⟫ ∧ 0 < ⟪F.N 3, x 2 - x 6⟫ ∧
    ⟪x 0, x 4 - x 5⟫ < ⟪x 1, x 4 - x 5⟫ ∧ ⟪x 1, x 4 - x 5⟫ < ⟪x 6, x 4 - x 5⟫

/-- **`OFFV-B1`**: on `R25bb` (`64` and `52` ties with right angles at `4` and `5`), class `B1` gives a lex cell. -/
theorem lexAny_of_offvB1 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫) (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0)
    (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0) (hB : OffvB1 F) : Gen.LexAny F := by
  obtain ⟨f0, f1, q, r10, r21⟩ := hB
  have dn := offv_bb_dn F h4 h5 hra hb he q
  have a4 := offv_ang4 F hra
  have a5 := offv_ang5 F hr5
  have e25 := offv_bb25 hb he
  exact offv_lexAny_L1 F ⟨f0, f1, dn.1, dn.2, q, r10, r21, by linarith [a5.2], a4.2, a4.1⟩

/-- **`OFFV-B2`**: on `R25bb`, class `B2` gives a lex cell. -/
theorem lexAny_of_offvB2 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫) (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0)
    (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0) (hB : OffvB2 F) : Gen.LexAny F := by
  obtain ⟨f0, f1, q, r01, r16⟩ := hB
  have up := offv_bb_up F h4 h5 hra hb he q
  have a4 := offv_ang4 F hra
  have a5 := offv_ang5 F hr5
  have e46 := offz_46 h4 h5
  exact offv_lexAny_L2 F ⟨f0, f1, up.1, up.2, q, r01, r16, by linarith [a4.2], a5.2, a5.1⟩

/-! ## `J64GL5`: `R25bb`, `GLw25`, `GLw24` without the view classes -/

/-- **`J64GL4` with `R25bb`, `GLw25`, `GLw24` narrowed** (premises as `J64GL`): on `R25bb` neither `OffvB1` nor
`OffvB2`; on the `w25` branch (`GLw25` and `GLc`) and on `GLw24` neither `OffvL1` nor `OffvL2`; `R25z` as in
`J64GL4`. -/
def J64GL5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 → ⟪x 0 - x 4, x 3 - x 4⟫ = 0 →
    1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 → (1 < oblX0 x 4 ∨ 1 < oblX0 x 5) →
    ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ → ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫ →
    (⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫ ∧
      ((⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫ ∧ ⟪x 2 - x 5, x 4 - x 0⟫ = 0 ∧ ⟪x 0 - x 5, x 3 - x 5⟫ = 0 ∧
          ¬ OffvB1 F ∧ ¬ OffvB2 F) ∨
        (⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫ ∧ ¬ OffzZ1 F ∧ ¬ OffzZ2 F))) ∨
    (⟪x 5, x 0 - x 3⟫ < ⟪x 2, x 0 - x 3⟫ ∧ ⟪x 6, x 0 - x 3⟫ ≤ ⟪x 2, x 0 - x 3⟫ ∧
      (⟪x 5 - x 4, w25 x⟫ = 0 ∨ (0 < ⟪x 5 - x 4, w25 x⟫ ∧ ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫) ∨
        (⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 ∧
          (0 ≤ ⟪F.N 7, w25 x⟫ ∨ (0 < ⟪x 5 - x 4, w25 x⟫ ∧ 0 ≤ ⟪F.N 8, w25 x⟫)))) ∧
      ¬ OffvL1 F ∧ ¬ OffvL2 F) ∨
    (⟪x 2, x 0 - x 3⟫ < ⟪x 5, x 0 - x 3⟫ ∧ ⟪x 2, x 0 - x 3⟫ < ⟪x 6, x 0 - x 3⟫ ∧ ⟪F.N 6, w24 x⟫ ≤ 0 ∧
      (⟪x 5 - x 4, w24 x⟫ = 0 ∨ (⟪F.N 6, w24 x⟫ = 0 ∧ 0 < ⟪x 5 - x 4, w24 x⟫)) ∧
      ¬ OffvL1 F ∧ ¬ OffvL2 F)

/-- [PROVED] **Without a lex cell, `J64GL4 ⊆ J64GL5`** (`OFFV-B1`, `OFFV-B2`, `OFFV-L1`, `OFFV-L2`). -/
theorem offv_GL5_of {F : S0xFac 9 s0x_S24 x} (hL : ¬ Gen.LexAny F) (h : J64GL4 F) : J64GL5 F := by
  intro h4 h5 hra ha4 ha5 hw hv2 hv3
  have n1 : ¬ OffvL1 F := fun hZ => hL (offv_lexAny_L1 F hZ)
  have n2 : ¬ OffvL2 F := fun hZ => hL (offv_lexAny_L2 F hZ)
  rcases h h4 h5 hra ha4 ha5 hw hv2 hv3 with ⟨h25, ⟨hb, he, hr5⟩ | hz⟩ | ⟨a, b, c⟩ | ⟨a, b, c, d⟩
  · exact Or.inl ⟨h25, Or.inl ⟨hb, he, hr5, fun hB => hL (lexAny_of_offvB1 F h4 h5 hra hb he hr5 hB),
      fun hB => hL (lexAny_of_offvB2 F h4 h5 hra hb he hr5 hB)⟩⟩
  · exact Or.inl ⟨h25, Or.inr hz⟩
  · exact Or.inr (Or.inl ⟨a, b, c, n1, n2⟩)
  · exact Or.inr (Or.inr ⟨a, b, c, d, n1, n2⟩)

/-- [PROVED] `J64GL5 ⊆ J64GL4` (no hypotheses). -/
theorem offv_GL4_of5 {F : S0xFac 9 s0x_S24 x} (h : J64GL5 F) : J64GL4 F := by
  intro h4 h5 hra ha4 ha5 hw hv2 hv3
  rcases h h4 h5 hra ha4 ha5 hw hv2 hv3 with ⟨h25, ⟨hb, he, hr5, -, -⟩ | hz⟩ | ⟨a, b, c, -, -⟩ | ⟨a, b, c, d, -, -⟩
  · exact Or.inl ⟨h25, Or.inl ⟨hb, he, hr5⟩⟩
  · exact Or.inl ⟨h25, Or.inr hz⟩
  · exact Or.inr (Or.inl ⟨a, b, c⟩)
  · exact Or.inr (Or.inr ⟨a, b, c, d⟩)

/-- `J64GL5` on both sides (the `64` tie and, through `π24`, the `52` tie). -/
def J64RightG5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  J64GL5 F ∧ J64GL5 (Sym.sym24 F)

/-- [PROVED] **Without a lex cell, `J64RightG4 ⊆ J64RightG5`**. -/
theorem offv_rightG5_of {F : S0xFac 9 s0x_S24 x} (hL : ¬ Gen.LexAny F) (h : J64RightG4 F) : J64RightG5 F :=
  ⟨offv_GL5_of hL h.1, offv_GL5_of (fun h' => hL (Sym.lexAny_sym F h')) h.2⟩

/-- [PROVED] `J64RightG5 ⊆ J64RightG4`. -/
theorem offv_rightG4_of5 {F : S0xFac 9 s0x_S24 x} (h : J64RightG5 F) : J64RightG4 F :=
  ⟨offv_GL4_of5 h.1, offv_GL4_of5 h.2⟩

end OFFV

/-! ## The combined residue `Q45ResWAll7` -/

/-- [OPEN residue] **`Q45ResWAll6` with the view classes removed from `R25bb`, `GLw25`, `GLw24`** (`J64RightG5` for
`J64RightG4`; nopert229 notes/RESMAP-OFFOB1.md OFFV).  Sampled: of the eval4 residue points, 229 of 449 (`R25bb`),
30 of 171 (`GLw25`) and 23 of 82 (`GLw24`) are left, every one with a generic leaf. -/
def Q45ResWAll7 (F : S0xFac 9 s0x_S24 x) : Prop :=
  NoWall45 x ∧ NoK0S3 F ∧ Q45ResWR33 F ∧ Q45ResWR34 F ∧ Q45ResWR24 F ∧
    (Q45ResWR31 F ∧ J64RightG5 F ∧ J64JL3 F ∧ J64JL3 (Sym.sym24 F)) ∧
    (Q45ResWR9 F ∧ K0S3TieRes F ∧ K0V61Res F ∧ K0E12GRes F)

/-- [PROVED] On the hole, `Q45ResWAll6 ⊆ Q45ResWAll7`. -/
theorem q45ResWAll7_of_all6 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll6 F) (hF : HoleFull x F) :
    Q45ResWAll7 F := by
  obtain ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, hG, hJ, hJs⟩, hK⟩ := h
  exact ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, offv_rightG5_of hF.1.2.2.2.1 hG, hJ, hJs⟩, hK⟩

/-- [PROVED] `Q45ResWAll7 ⊆ Q45ResWAll6` (no hypotheses). -/
theorem q45ResWAll6_of_all7 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll7 F) : Q45ResWAll6 F := by
  obtain ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, hG, hJ, hJs⟩, hK⟩ := h
  exact ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, offv_rightG4_of5 hG, hJ, hJs⟩, hK⟩

/-- [PROVED] Under the frame signs, `¬ OB1 x` and `HoleFull x F`, every `Q45ResWR2U` point lies in `Q45ResWAll7`. -/
theorem q45ResWAll7_of_R2U {F : S0xFac 9 s0x_S24 x} (hO : ¬ H24K.SAT.OB1 x)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hr : Q45ResWR2U F) (hF : HoleFull x F) : Q45ResWAll7 F :=
  q45ResWAll7_of_all6 (q45ResWAll6_of_R2U hO h4 h5 b1 b2 b3 b4 hr hF) hF

/-- [OPEN] **The combined off-`OB1` Prop at `Q45ResWAll7`** (equivalent: `openSpecialAll7_iff_All6`). -/
def OpenSpecialAll7 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWAll7 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialAll7 ↔ OpenSpecialAll6`. -/
theorem openSpecialAll7_iff_All6 : OpenSpecialAll7 ↔ OpenSpecialAll6 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWAll7_of_all6 hr hF) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWAll6_of_all7 hr) hF⟩

/-- [PROVED] `OpenSpecialAll7 ↔ OpenSpecialR2U`. -/
theorem openSpecialAll7_iff_R2U : OpenSpecialAll7 ↔ OpenSpecialR2U :=
  openSpecialAll7_iff_All6.trans openSpecialAll6_iff_R2U

/-- [PROVED] `OpenSpecialAll7 → OpenSpecialQU`. -/
theorem openSpecialQU_of_All7 (h : OpenSpecialAll7) : OpenSpecialQU :=
  openSpecialQU_of_All6 (openSpecialAll7_iff_All6.1 h)

/-- [PROVED] Generic + combined special (`OpenSpecialAll7`) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_All7 (h1 : OpenOB1) (h2 : OpenSpecialAll7) : Open24Rupert :=
  open24Rupert_of_split_All6 h1 (openSpecialAll7_iff_All6.1 h2)

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialAll7`. -/
theorem open24Rupert_of_cellCoverEmpty28_All7 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialAll7) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_All6 hN (OSpec.openSpecialAll7_iff_All6.1 hS)

/-- [PROVED] `OB1HoleCore` + `OSpec.OpenSpecialAll7` assemble to `Open24Rupert`. -/
theorem open24Rupert_of_ob1HoleCore_All7 (h1 : OB1HoleCore) (h2 : OSpec.OpenSpecialAll7) : Open24Rupert :=
  open24Rupert_of_ob1HoleCore_All6 h1 (OSpec.openSpecialAll7_iff_All6.1 h2)

/-- [PROVED] `OB1OpenEmpty` + `OSpec.OpenSpecialAll7` assemble to `Open24Rupert`. -/
theorem open24Rupert_of_ob1OpenEmpty_All7 (h1 : OB1OpenEmpty) (h2 : OSpec.OpenSpecialAll7) : Open24Rupert :=
  open24Rupert_of_ob1OpenEmpty_All6 h1 (OSpec.openSpecialAll7_iff_All6.1 h2)

end Minimality.T24.Cell
