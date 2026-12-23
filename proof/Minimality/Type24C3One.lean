module

public import Minimality.SilS0XC
public import MathlibSubset
public import Minimality.Type24A2Chain
public import Minimality.Type24W63Radon

@[expose] public section

/-!
# Type 24: the stratum `c3 = 1` (`P236`)

Formalizes the `P236` pencil normal form, syzygies, `leaf_O2`, and the `c3 = 1` stratum theorem
`c3eq1_closed` in `Minimality.T24.A20`:
1. `h236`, `pencil236_decomp`, `pencil236_depth`, `syz_E23`, `syz_u27`, `syz_u27_coef_pos`,
   `sign_u07_of_w63_u27`, `sign_u07_of_E23_w63`, `sign_u27_of_u07_E23`, `leaf_O2`,
   `strat_A`..`strat_C` (from `P236.lean`).
2. `w63_eq_smul_u07` and `w63_facings_c3eq1`: at `c3 = 1`, `w63` and `u07` are positive scalar
   multiples of each other, with facets `0, 7, 8` edge-on (`= 0`).
3. `c3eq1_closed`: on `{CbarIn x, oblX6 x 3 = 1}` with non-tie genericity `hgen` on
   `{0, 1, 2, 3, 4, 6}` at `w63`, the single view `w63 = x 3 - x 6` gives `Minimality.Gen.LexAny F`.
   No sample facts (C3FACTS): `hh4_of_cbar` and `hsB_of_facets` derive two former sample facts, cones A and
   B split at `c4 = 1` (`strat_A2`, `strat_B2` for `c4 >= 1`), and cone D dies by `strat_C` (it lies inside cone C's `z1 > z2 > z0`; no `h1234`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset

namespace Minimality.T24.A20

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.M4 Minimality.T24.A7 Minimality.T24.A10 Minimality.T24

/-! ### Pencil normal form, syzygies, and `leaf_O2` (`P236`) -/

/-- Height over the plane of facet 236 in units of `x 1` (`h = 1 - f236`, `f236 = b + c - om3 a`). -/
noncomputable def h236 (x : Fin 7 → ℝ³) (v : Fin 7) : ℝ :=
  1 - (oblX2 x v + oblX6 x v - omega3 x * oblX0 x v)

/-- **Pencil decomposition** (oblique projection onto plane 236 along edge 12). -/
private theorem pencil236_decomp {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    x v - x 2 = oblX0 x v • u07 x + oblX6 x v • (x 6 - x 2) + h236 x v • (x 1 - x 2) := by
  have T := type24OfFac F
  have h1 : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) +
      oblX6 x v • (x 6 - x 1) := by rw [T.rep v]; abel
  have e : x v - x 2 = (x v - x 1) - (x 2 - x 1) := by abel
  have e6 : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  have e1 : x 1 - x 2 = -(x 2 - x 1) := by abel
  rw [e, h1, e6, e1]
  dsimp only [u07, h236]
  module

/-- **Pencil normal form of a depth**: every depth difference against `x 2` is the in-plane part
(`⟪u07, u⟫`, `⟪x 6 - x 2, u⟫`) plus `h236 v` times the coupling `⟪x 1 - x 2, u⟫`. -/
theorem pencil236_depth {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (u : ℝ³) :
    ⟪x v - x 2, u⟫ = oblX0 x v * ⟪u07 x, u⟫ + oblX6 x v * ⟪x 6 - x 2, u⟫ +
      h236 x v * ⟪x 1 - x 2, u⟫ := by
  rw [pencil236_decomp F v, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left]

/-! ### Stratum `c3 = 1` case lemmas (`strat_A`..`strat_C`, `strat_A2`, `strat_B2`) -/

/-! ### Rim / fail-set bridge at `c3 = 1` -/

/-- At `c3 = 1`, `w63` is a positive scalar multiple of `u07`. -/
theorem w63_eq_smul_u07 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hc3 : oblX6 x 3 = 1) : x 3 - x 6 = oblX0 x 3 • u07 x := by
  have hsyz := w63_syzygy F
  rw [hc3, sub_self] at hsyz
  simp only [zero_smul, add_zero, mul_zero] at hsyz
  have hom3 : 0 < omega3 x + 1 := by linarith [one_add_omega3_pos F]
  have hmul : (omega3 x + 1) • ((x 3 - x 6) - oblX0 x 3 • u07 x) = 0 := by
    rw [smul_sub, ← smul_assoc, smul_eq_mul, hsyz, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hmul).resolve_left hom3.ne')

/-- Facet inner products at `w63 = x 3 - x 6` on `c3 = 1`:
facets `0` (`012`), `7` (`236`), `8` (`346`) are edge-on (`= 0`);
facets `1, 4, 5` are `< 0` and facets `2, 3, 6` are `> 0`. -/
theorem w63_facings_c3eq1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hc3 : oblX6 x 3 = 1) :
    ⟪F.N 0, x 3 - x 6⟫ = 0 ∧ ⟪F.N 1, x 3 - x 6⟫ < 0 ∧ 0 < ⟪F.N 2, x 3 - x 6⟫ ∧
    0 < ⟪F.N 3, x 3 - x 6⟫ ∧ ⟪F.N 4, x 3 - x 6⟫ < 0 ∧ ⟪F.N 5, x 3 - x 6⟫ < 0 ∧
    0 < ⟪F.N 6, x 3 - x 6⟫ ∧ ⟪F.N 7, x 3 - x 6⟫ = 0 ∧ ⟪F.N 8, x 3 - x 6⟫ = 0 := by
  have T := type24OfFac F
  have hN : ∀ t, ⟪F.N t, x 3 - x 6⟫ = F.f t (x 3) - F.f t (x 6) :=
    fun t => (F.hN t (x 3) (x 6)).symm
  have hf0 : ⟪F.N 0, x 3 - x 6⟫ = 0 := by
    have ev0_3 := fac_eval F 0 3
    rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide), hc3] at ev0_3
    rw [hN 0]; linarith
  have hf2 : 0 < ⟪F.N 2, x 3 - x 6⟫ := by
    have hf2_6 : F.f 2 (x 6) = (1 + omega5 x) * F.f 2 (x 1) := by
      have ev2_5 := fac_eval F 2 5
      rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide), F.zero 2 5 (by decide)] at ev2_5
      have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
      have hom5_eq : oblX6 x 5 * omega5 x = oblX0 x 5 + oblX2 x 5 - 1 := by
        simp only [omega5]; field_simp
      have h2_id : oblX6 x 5 * (F.f 2 (x 6) - (1 + omega5 x) * F.f 2 (x 1)) = 0 := by
        linear_combination -ev2_5 - F.f 2 (x 1) * hom5_eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2_id).resolve_left hc5.ne')
    have ev2_3 := fac_eval F 2 3
    rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide), hf2_6] at ev2_3
    have hb3 : oblX2 x 3 = oblX0 x 3 * omega3 x + (1 - oblX6 x 3) := by linarith [eq3 F]
    have hdiff : F.f 2 (x 3) - F.f 2 (x 6) =
        (-F.f 2 (x 1)) * (oblX0 x 3 * (1 + omega3 x)) := by
      rw [ev2_3, hf2_6, hb3, hc3]; ring
    rw [hN 2, hdiff]
    have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
    have hom3 : 0 < 1 + omega3 x := one_add_omega3_pos F
    exact mul_pos (neg_pos.mpr (F.neg 2 1 (by decide))) (mul_pos ha3 hom3)
  refine ⟨hf0, ?_, hf2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hN 1, F.zero 1 6 (by decide), sub_zero]; exact F.neg 1 3 (by decide)
  · rw [hN 3, F.zero 3 3 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 3 6 (by decide))
  · rw [hN 4, F.zero 4 6 (by decide), sub_zero]; exact F.neg 4 3 (by decide)
  · rw [hN 5, F.zero 5 6 (by decide), sub_zero]; exact F.neg 5 3 (by decide)
  · rw [hN 6, F.zero 6 3 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 6 6 (by decide))
  · rw [hN 7, F.zero 7 3 (by decide), F.zero 7 6 (by decide), sub_self]
  · rw [hN 8, F.zero 8 3 (by decide), F.zero 8 6 (by decide), sub_self]

/-! ### Finite combinatorics for the 4 cycles on `{0, 1, 2, 3, 4, 6}` -/

private def c3eq1_ok4 (a b c d : Fin 6) : Bool :=
  !(Nat.blt a.1 b.1 && Nat.blt a.1 d.1 && Nat.blt c.1 b.1 && Nat.blt c.1 d.1) &&
  !(Nat.blt b.1 a.1 && Nat.blt b.1 c.1 && Nat.blt d.1 a.1 && Nat.blt d.1 c.1)

private def c3eq1_ok5 (a b c d e : Fin 6) : Bool :=
  c3eq1_ok4 a b c d && c3eq1_ok4 a b c e && c3eq1_ok4 a b d e &&
  c3eq1_ok4 a c d e && c3eq1_ok4 b c d e

private def c3eq1_ok6 (a b c d e f : Fin 6) : Bool :=
  c3eq1_ok4 a b c d && c3eq1_ok4 a b c e && c3eq1_ok4 a b c f &&
  c3eq1_ok4 a b d e && c3eq1_ok4 a b d f && c3eq1_ok4 a b e f &&
  c3eq1_ok4 a c d e && c3eq1_ok4 a c d f && c3eq1_ok4 a c e f &&
  c3eq1_ok4 a d e f && c3eq1_ok4 b c d e && c3eq1_ok4 b c d f &&
  c3eq1_ok4 b c e f && c3eq1_ok4 b d e f && c3eq1_ok4 c d e f

private def c3eq1_row (r0 r1 r2 r3 r4 r5 : Fin 6) : Bool :=
  let lt53 := Nat.blt r5.1 r3.1
  let coneA := Nat.blt r2.1 r0.1 && Nat.blt r4.1 r0.1 && Nat.blt r2.1 r5.1 && Nat.blt r4.1 r5.1
  let coneB := Nat.blt r0.1 r2.1 && Nat.blt r3.1 r2.1 && Nat.blt r0.1 r4.1 && Nat.blt r3.1 r4.1
  let coneC := Nat.blt r2.1 r1.1 && Nat.blt r0.1 r2.1 && Nat.blt r5.1 r2.1 && Nat.blt r2.1 r4.1
  let coneD := Nat.blt r2.1 r1.1 && Nat.blt r4.1 r2.1 && Nat.blt r0.1 r4.1 &&
    Nat.blt r5.1 r4.1 && Nat.blt r2.1 r3.1
  !(lt53 && !(coneA || coneB || coneC || coneD)) ||
    c3eq1_ok4 r0 r2 r5 r4 || c3eq1_ok5 r0 r2 r3 r5 r4 ||
    c3eq1_ok5 r0 r1 r2 r3 r4 || c3eq1_ok6 r0 r1 r2 r5 r3 r4

private def all6 (f : Fin 6 → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5

private def c3eq1_for1 (r0 r1 : Fin 6) : Bool :=
  if r1 == r0 then true else
  all6 fun r2 => if r2 == r0 || r2 == r1 then true else
  all6 fun r3 => if r3 == r0 || r3 == r1 || r3 == r2 then true else
  all6 fun r4 => if r4 == r0 || r4 == r1 || r4 == r2 || r4 == r3 then true else
  all6 fun r5 => if r5 == r0 || r5 == r1 || r5 == r2 || r5 == r3 || r5 == r4 then true else
    c3eq1_row r0 r1 r2 r3 r4 r5

attribute [irreducible] c3eq1_for1

/-! ### Cycles, rank clauses, tilts, and `c3eq1_closed` -/

/-- hh4_bd from CbarIn: (c4-1)(om3+1)+h4 = b4 (om3 om4 - 1) > 0. -/
theorem hh4_of_cbar {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    0 < (oblX6 x 4 - 1) * (omega3 x + 1) + h236 x 4 := by
  have T := Minimality.T24.M4.type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have e4 := Minimality.T24.M4.eq4 F
  obtain ⟨h3, h4, h5, hD⟩ := hC
  have hD' : 0 ≤ omega3 x * omega4 x * omega5 x - omega3 x - omega4 x - omega5 x - 2 := by
    unfold Delta24 at hD; linarith
  have hprod : 1 < omega3 x * omega4 x := by
    by_contra hcon; push Not at hcon
    nlinarith [mul_nonneg h5.le (sub_nonneg.mpr hcon), mul_pos h3 h4]
  have : (oblX6 x 4 - 1) * (omega3 x + 1) + h236 x 4 = oblX2 x 4 * (omega3 x * omega4 x - 1) := by
    unfold h236; nlinarith [e4]
  rw [this]; exact mul_pos hb4 (by linarith)

/-- Facet 025 at vertex 4 (extracted from the proof of `cross35_pos`): `a4 + b4 - om5 c4 < 1`. -/
private theorem f025_x4_lt {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    oblX0 x 4 + oblX2 x 4 - omega5 x * oblX6 x 4 < 1 := by
  have T := Minimality.T24.M4.type24OfFac F
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hneg : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have h1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have h0 : F.f 2 (x 0) = 0 := F.zero 2 0 (by decide)
  have h2 : F.f 2 (x 2) = 0 := F.zero 2 2 (by decide)
  have h5' : F.f 2 (x 5) = 0 := F.zero 2 5 (by decide)
  have ev24 := Minimality.T24.M4.fac_eval F 2 4
  have ev25 := Minimality.T24.M4.fac_eval F 2 5
  rw [h0, h2] at ev24
  rw [h5', h0, h2] at ev25
  have h6_eq : F.f 2 (x 6) - F.f 2 (x 1) = F.f 2 (x 1) * omega5 x := by
    have := Minimality.T24.M4.eq5 F
    have hc5' : oblX6 x 5 ≠ 0 := hc5.ne'
    have h1' : F.f 2 (x 1) * (1 - oblX0 x 5 - oblX2 x 5) +
        oblX6 x 5 * (F.f 2 (x 6) - F.f 2 (x 1)) = 0 := by
      linear_combination -ev25
    have h2' : oblX6 x 5 * ((F.f 2 (x 6) - F.f 2 (x 1)) - F.f 2 (x 1) * omega5 x) = 0 := by
      linear_combination h1' + F.f 2 (x 1) * this
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_left hc5')
  have e24 : (-F.f 2 (x 1)) * (oblX0 x 4 + oblX2 x 4 - omega5 x * oblX6 x 4 - 1) = F.f 2 (x 4) := by
    rw [ev24, h6_eq]; ring
  have hpos1 : 0 < -F.f 2 (x 1) := by linarith
  nlinarith

/-- `hs_B` is a region fact on `c3 = 1`: `(om3+1)(a3 c4 - a4) + h4 = t c5 (om5 c4 - a4 - b4 + 1) > 0`
(`t` the weight of `x5 - x0` in `x3 - x0 = s (x4 - x0) + t (x5 - x0)`, facet 025 at vertex 4). -/
theorem hsB_of_facets {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hc3 : oblX6 x 3 = 1) :
    0 < (omega3 x + 1) * (oblX0 x 3 * oblX6 x 4 - oblX0 x 4) + h236 x 4 := by
  have T := Minimality.T24.M4.type24OfFac F
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hd : det24 x ≠ 0 := T.det_ne
  obtain ⟨s, t, hs, ht, -, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hdec1 : x 3 - x 1 = (1 - s - t) • (x 0 - x 1) + s • (x 4 - x 1) + t • (x 5 - x 1) := by
    calc x 3 - x 1 = (x 0 - x 1) + (x 3 - x 0) := by abel
      _ = (x 0 - x 1) + (s • (x 4 - x 0) + t • (x 5 - x 0)) := by rw [hdec]
      _ = (1 - s - t) • (x 0 - x 1) + s • (x 4 - x 1) + t • (x 5 - x 1) := by
          rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) from by abel,
              show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) from by abel]
          module
  have hb3 : oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 := by
    simp only [oblX2]
    have hv : vol3 (x 0 - x 1) (x 3 - x 1) (x 6 - x 1) =
        s * vol3 (x 0 - x 1) (x 4 - x 1) (x 6 - x 1) +
        t * vol3 (x 0 - x 1) (x 5 - x 1) (x 6 - x 1) := by
      rw [hdec1]; simp only [vol3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hv]; ring
  have hc3' : oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
    simp only [oblX6]
    have hv : vol3 (x 0 - x 1) (x 2 - x 1) (x 3 - x 1) =
        s * vol3 (x 0 - x 1) (x 2 - x 1) (x 4 - x 1) +
        t * vol3 (x 0 - x 1) (x 2 - x 1) (x 5 - x 1) := by
      rw [hdec1]; simp only [vol3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hv]; ring
  have ha3' : oblX0 x 3 = (1 - s - t) + s * oblX0 x 4 + t * oblX0 x 5 := by
    simp only [oblX0]
    have hv : vol3 (x 3 - x 1) (x 2 - x 1) (x 6 - x 1) =
        (1 - s - t) * det24 x + s * vol3 (x 4 - x 1) (x 2 - x 1) (x 6 - x 1) +
        t * vol3 (x 5 - x 1) (x 2 - x 1) (x 6 - x 1) := by
      rw [hdec1]; simp only [det24, vol3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hv]; field_simp
  have hY := f025_x4_lt F
  have e5 := Minimality.T24.M4.eq5 F
  have hom3 : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
    simp only [omega3]; field_simp
  have hY' : 0 < omega5 x * oblX6 x 4 - (oblX0 x 4 + oblX2 x 4 - 1) := by linarith
  have key : ((omega3 x + 1) * (oblX0 x 3 * oblX6 x 4 - oblX0 x 4) + h236 x 4) =
      t * oblX6 x 5 * (omega5 x * oblX6 x 4 - (oblX0 x 4 + oblX2 x 4 - 1)) := by
    unfold h236
    rw [hc3] at hc3' hom3
    have h1 : s * oblX6 x 4 = 1 - t * oblX6 x 5 := by linarith
    linear_combination oblX6 x 4 * hom3 + oblX6 x 4 * hb3 + oblX6 x 4 * ha3' +
      (oblX0 x 4 + oblX2 x 4 - 1) * h1 + t * oblX6 x 4 * e5
  rw [key]; exact mul_pos (mul_pos ht hc5) hY'

end Minimality.T24.A20
