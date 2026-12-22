module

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
  Minimality.LexCell Minimality.Split Minimality.T24.M4 Minimality.T24.A7 Minimality.T24.A10
  Minimality.T24.A8 Minimality.T24.Q24 Minimality.T24 Minimality.T24.A15

/-! ### Pencil normal form, syzygies, and `leaf_O2` (`P236`) -/

/-- Height over the plane of facet 236 in units of `x 1` (`h = 1 - f236`, `f236 = b + c - om3 a`). -/
noncomputable def h236 (x : Fin 7 → ℝ³) (v : Fin 7) : ℝ :=
  1 - (oblX2 x v + oblX6 x v - omega3 x * oblX0 x v)

/-- **Pencil decomposition** (oblique projection onto plane 236 along edge 12). -/
theorem pencil236_decomp {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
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

private theorem all6_eq_true {f : Fin 6 → Bool} (h : all6 f = true) (i : Fin 6) : f i = true := by
  dsimp only [all6] at h
  simp only [Bool.and_eq_true] at h
  fin_cases i <;> tauto

private def c3eq1_for1 (r0 r1 : Fin 6) : Bool :=
  if r1 == r0 then true else
  all6 fun r2 => if r2 == r0 || r2 == r1 then true else
  all6 fun r3 => if r3 == r0 || r3 == r1 || r3 == r2 then true else
  all6 fun r4 => if r4 == r0 || r4 == r1 || r4 == r2 || r4 == r3 then true else
  all6 fun r5 => if r5 == r0 || r5 == r1 || r5 == r2 || r5 == r3 || r5 == r4 then true else
    c3eq1_row r0 r1 r2 r3 r4 r5

private def c3eq1_lo (r0 : Fin 6) : Bool :=
  c3eq1_for1 r0 0 && c3eq1_for1 r0 1 && c3eq1_for1 r0 2

private def c3eq1_hi (r0 : Fin 6) : Bool :=
  c3eq1_for1 r0 3 && c3eq1_for1 r0 4 && c3eq1_for1 r0 5

private theorem c3eq1_lo0 : c3eq1_lo 0 = true := rfl
private theorem c3eq1_lo1 : c3eq1_lo 1 = true := rfl
private theorem c3eq1_lo2 : c3eq1_lo 2 = true := rfl
private theorem c3eq1_lo3 : c3eq1_lo 3 = true := rfl
private theorem c3eq1_lo4 : c3eq1_lo 4 = true := rfl
private theorem c3eq1_lo5 : c3eq1_lo 5 = true := rfl
private theorem c3eq1_hi0 : c3eq1_hi 0 = true := rfl
private theorem c3eq1_hi1 : c3eq1_hi 1 = true := rfl
private theorem c3eq1_hi2 : c3eq1_hi 2 = true := rfl
private theorem c3eq1_hi3 : c3eq1_hi 3 = true := rfl
private theorem c3eq1_hi4 : c3eq1_hi 4 = true := rfl
private theorem c3eq1_hi5 : c3eq1_hi 5 = true := rfl

attribute [irreducible] c3eq1_for1

private theorem bool_and3 {a b c : Bool} (h : (a && b && c) = true) :
    a = true ∧ b = true ∧ c = true := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem c3eq1_for1_eq_true (r0 r1 : Fin 6) : c3eq1_for1 r0 r1 = true := by
  have hlo : c3eq1_lo r0 = true := by
    fin_cases r0
    · exact c3eq1_lo0
    · exact c3eq1_lo1
    · exact c3eq1_lo2
    · exact c3eq1_lo3
    · exact c3eq1_lo4
    · exact c3eq1_lo5
  have hhi : c3eq1_hi r0 = true := by
    fin_cases r0
    · exact c3eq1_hi0
    · exact c3eq1_hi1
    · exact c3eq1_hi2
    · exact c3eq1_hi3
    · exact c3eq1_hi4
    · exact c3eq1_hi5
  obtain ⟨h0, h1, h2⟩ := bool_and3 hlo
  obtain ⟨h3, h4, h5⟩ := bool_and3 hhi
  fin_cases r1
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private theorem if_eq_true {b p : Bool} (h : (if b = true then true else p) = true)
    (hb : b = false) : p = true := by
  simp [hb] at h; exact h

private theorem c3eq1_finite :
    ∀ r0 r1 r2 r3 r4 r5 : Fin 6,
      r0 ≠ r1 → r0 ≠ r2 → r0 ≠ r3 → r0 ≠ r4 → r0 ≠ r5 →
      r1 ≠ r2 → r1 ≠ r3 → r1 ≠ r4 → r1 ≠ r5 →
      r2 ≠ r3 → r2 ≠ r4 → r2 ≠ r5 →
      r3 ≠ r4 → r3 ≠ r5 → r4 ≠ r5 →
      r5.1 < r3.1 →
      ¬ ((r2.1 < r0.1 ∧ r4.1 < r0.1 ∧ r2.1 < r5.1 ∧ r4.1 < r5.1) ∨
         (r0.1 < r2.1 ∧ r3.1 < r2.1 ∧ r0.1 < r4.1 ∧ r3.1 < r4.1) ∨
         (r2.1 < r1.1 ∧ r0.1 < r2.1 ∧ r5.1 < r2.1 ∧ r2.1 < r4.1) ∨
         (r2.1 < r1.1 ∧ r4.1 < r2.1 ∧ r0.1 < r4.1 ∧ r5.1 < r4.1 ∧ r2.1 < r3.1)) →
      c3eq1_ok4 r0 r2 r5 r4 = true ∨
      c3eq1_ok5 r0 r2 r3 r5 r4 = true ∨
      c3eq1_ok5 r0 r1 r2 r3 r4 = true ∨
      c3eq1_ok6 r0 r1 r2 r5 r3 r4 = true := by
  intro r0 r1 r2 r3 r4 r5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 h53 hnc
  have h1 := c3eq1_for1_eq_true r0 r1
  unfold c3eq1_for1 at h1
  have hb1 : (r1 == r0) = false := beq_false_of_ne h01.symm
  have h1' := all6_eq_true (if_eq_true h1 hb1) r2
  have hb2 : (r2 == r0 || r2 == r1) = false := by simp [h02.symm, h12.symm]
  have h2' := all6_eq_true (if_eq_true h1' hb2) r3
  have hb3 : (r3 == r0 || r3 == r1 || r3 == r2) = false := by simp [h03.symm, h13.symm, h23.symm]
  have h3' := all6_eq_true (if_eq_true h2' hb3) r4
  have hb4 : (r4 == r0 || r4 == r1 || r4 == r2 || r4 == r3) = false := by
    simp [h04.symm, h14.symm, h24.symm, h34.symm]
  have h4' := all6_eq_true (if_eq_true h3' hb4) r5
  have hb5 : (r5 == r0 || r5 == r1 || r5 == r2 || r5 == r3 || r5 == r4) = false := by
    simp [h05.symm, h15.symm, h25.symm, h35.symm, h45.symm]
  have h := if_eq_true h4' hb5
  dsimp only [c3eq1_row] at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
      Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact absurd (Nat.blt_eq.mpr h53) (Bool.eq_false_iff.mp h)
    · simp only [Nat.blt_eq, and_assoc, or_assoc] at h hnc
      exact absurd h hnc
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-! ### Cycles, rank clauses, tilts, and `c3eq1_closed` -/

private def v012346 : Fin 6 → Fin 7 := ![0, 1, 2, 3, 4, 6]

private def c_0264 : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
private def c_02364 : ZMod 5 → Fin 7 := ![0, 2, 3, 6, 4]
private def c_01234 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
private def c_012634 : ZMod 6 → Fin 7 := ![0, 1, 2, 6, 3, 4]

private theorem c_0264_inj : Function.Injective c_0264 := by decide
private theorem c_02364_inj : Function.Injective c_02364 := by decide
private theorem c_01234_inj : Function.Injective c_01234 := by decide
private theorem c_012634_inj : Function.Injective c_012634 := by decide

private theorem cyc_0264 : S0xCycUD s0x_S24 c_0264 {2, 3, 6, 7, 8} {0, 1, 4, 5} := by decide
private theorem cyc_02364 : S0xCycUD s0x_S24 c_02364 {2, 3, 6, 8} {0, 1, 4, 5, 7} := by decide
private theorem cyc_01234 : S0xCycUD s0x_S24 c_01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} := by decide
private theorem cyc_012634 : S0xCycUD s0x_S24 c_012634 {0, 2, 3, 6, 7} {1, 4, 5, 8} := by decide

private theorem lexClause_of_rank6 {x : Fin 7 → ℝ³} {w d1 : ℝ³} (r : Fin 6 → Fin 6)
    (hinj : ∀ i j : Fin 6, i ≠ j → r i ≠ r j)
    (hmono : ∀ i j : Fin 6, r i < r j → ⟪x (v012346 i), w⟫ < ⟪x (v012346 j), w⟫)
    {va vb vc vd : Fin 7} {a b c d : Fin 6}
    (hva : va = v012346 a) (hvb : vb = v012346 b) (hvc : vc = v012346 c) (hvd : vd = v012346 d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (h : !(Nat.blt (r a).1 (r c).1 && Nat.blt (r a).1 (r d).1 &&
      Nat.blt (r b).1 (r c).1 && Nat.blt (r b).1 (r d).1) = true) :
    Minimality.GenQuad.LexClause (x va) (x vb) (x vc) (x vd) w d1 0 := by
  subst hva hvb hvc hvd
  apply Minimality.GenQuad.lexClause_of_notM
  rintro ⟨hwac, hwad, hwbc, hwbd⟩
  have h'' : (((r c).1 ≤ (r a).1 ∨ (r d).1 ≤ (r a).1) ∨ (r c).1 ≤ (r b).1) ∨ (r d).1 ≤ (r b).1 := by
    simpa [Nat.blt_eq] using h
  rcases h'' with ((h1 | h2) | h3) | h4
  · exact absurd (hmono c a (lt_of_le_of_ne h1 (hinj c a hac.symm))) (not_lt.mpr hwac)
  · exact absurd (hmono d a (lt_of_le_of_ne h2 (hinj d a had.symm))) (not_lt.mpr hwad)
  · exact absurd (hmono c b (lt_of_le_of_ne h3 (hinj c b hbc.symm))) (not_lt.mpr hwbc)
  · exact absurd (hmono d b (lt_of_le_of_ne h4 (hinj d b hbd.symm))) (not_lt.mpr hwbd)

private theorem tilt_0264_signs {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    let d1 : ℝ³ := (-F.f 0 (x 6)) • (-(x 4 - x 6)) +
      (|F.f 0 (x 4) - F.f 0 (x 6)| + 1) • (-(x 2 - x 6))
    ⟪F.N 0, d1⟫ < 0 ∧ 0 < ⟪F.N 7, d1⟫ ∧ 0 < ⟪F.N 8, d1⟫ := by
  intro d1
  have hf06 : 0 < -F.f 0 (x 6) := neg_pos.mpr (F.neg 0 6 (by decide))
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [d1]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_neg_right, inner_neg_right, ← F.hN 0 (x 4) (x 6), ← F.hN 0 (x 2) (x 6),
      F.zero 0 2 (by decide), zero_sub]
    have hle : -(F.f 0 (x 4) - F.f 0 (x 6)) ≤ |F.f 0 (x 4) - F.f 0 (x 6)| :=
      neg_le_abs _
    nlinarith
  · dsimp only [d1]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_neg_right, inner_neg_right, ← F.hN 7 (x 4) (x 6), ← F.hN 7 (x 2) (x 6),
      F.zero 7 6 (by decide), F.zero 7 2 (by decide), sub_zero, sub_self, neg_zero,
      mul_zero, add_zero]
    exact mul_pos hf06 (neg_pos.mpr (F.neg 7 4 (by decide)))
  · dsimp only [d1]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_neg_right, inner_neg_right, ← F.hN 8 (x 4) (x 6), ← F.hN 8 (x 2) (x 6),
      F.zero 8 6 (by decide), F.zero 8 4 (by decide), sub_self, sub_zero, neg_zero,
      mul_zero, zero_add]
    exact mul_pos (by positivity) (neg_pos.mpr (F.neg 8 2 (by decide)))

private theorem close_k4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {c : ZMod 4 → Fin 7} {U Dn : Finset (Fin 9)}
    (hc : Function.Injective c) (hcyc : S0xCycUD s0x_S24 c U Dn)
    (w d1 : ℝ³)
    (hU : ∀ t ∈ U, LexPos3 ⟪F.N t, w⟫ ⟪F.N t, d1⟫ ⟪F.N t, (0 : ℝ³)⟫)
    (hD : ∀ t ∈ Dn, LexPos3 (-⟪F.N t, w⟫) (-⟪F.N t, d1⟫) (-⟪F.N t, (0 : ℝ³)⟫))
    (hA : Minimality.GenQuad.LexClause (x (c 1)) (x (c 3)) (x (c 0)) (x (c 2)) w d1 0)
    (hB : Minimality.GenQuad.LexClause (x (c 0)) (x (c 2)) (x (c 1)) (x (c 3)) w d1 0) :
    Minimality.Gen.LexAny F :=
  Minimality.GenQuad.lexAny_of_clauses F (k := 4) (by norm_num) hc hcyc w d1 0
    hU hD (Minimality.GenQuad.clauses_four (p := fun i => x (c i)) hA hB)

private theorem close_k5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {c : ZMod 5 → Fin 7} {U Dn : Finset (Fin 9)}
    (hc : Function.Injective c) (hcyc : S0xCycUD s0x_S24 c U Dn)
    (w d1 : ℝ³)
    (hU : ∀ t ∈ U, LexPos3 ⟪F.N t, w⟫ ⟪F.N t, d1⟫ ⟪F.N t, (0 : ℝ³)⟫)
    (hD : ∀ t ∈ Dn, LexPos3 (-⟪F.N t, w⟫) (-⟪F.N t, d1⟫) (-⟪F.N t, (0 : ℝ³)⟫))
    (hA0123 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 3)) (x (c 0)) (x (c 2)) w d1 0)
    (hB0123 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 2)) (x (c 1)) (x (c 3)) w d1 0)
    (hA0124 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 4)) (x (c 0)) (x (c 2)) w d1 0)
    (hB0124 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 2)) (x (c 1)) (x (c 4)) w d1 0)
    (hA0134 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 4)) (x (c 0)) (x (c 3)) w d1 0)
    (hB0134 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 3)) (x (c 1)) (x (c 4)) w d1 0)
    (hA0234 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 4)) (x (c 0)) (x (c 3)) w d1 0)
    (hB0234 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 3)) (x (c 2)) (x (c 4)) w d1 0)
    (hA1234 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 4)) (x (c 1)) (x (c 3)) w d1 0)
    (hB1234 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 3)) (x (c 2)) (x (c 4)) w d1 0) :
    Minimality.Gen.LexAny F :=
  Minimality.GenQuad.lexAny_of_clauses F (k := 5) (by norm_num) hc hcyc w d1 0
    hU hD (Minimality.GenQuad.clauses_five (p := fun i => x (c i))
      hA0123 hB0123 hA0124 hB0124 hA0134 hB0134 hA0234 hB0234 hA1234 hB1234)

private theorem close_k6 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {c : ZMod 6 → Fin 7} {U Dn : Finset (Fin 9)}
    (hc : Function.Injective c) (hcyc : S0xCycUD s0x_S24 c U Dn)
    (w d1 : ℝ³)
    (hU : ∀ t ∈ U, LexPos3 ⟪F.N t, w⟫ ⟪F.N t, d1⟫ ⟪F.N t, (0 : ℝ³)⟫)
    (hD : ∀ t ∈ Dn, LexPos3 (-⟪F.N t, w⟫) (-⟪F.N t, d1⟫) (-⟪F.N t, (0 : ℝ³)⟫))
    (hA0123 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 3)) (x (c 0)) (x (c 2)) w d1 0)
    (hB0123 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 2)) (x (c 1)) (x (c 3)) w d1 0)
    (hA0124 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 4)) (x (c 0)) (x (c 2)) w d1 0)
    (hB0124 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 2)) (x (c 1)) (x (c 4)) w d1 0)
    (hA0125 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 5)) (x (c 0)) (x (c 2)) w d1 0)
    (hB0125 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 2)) (x (c 1)) (x (c 5)) w d1 0)
    (hA0134 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 4)) (x (c 0)) (x (c 3)) w d1 0)
    (hB0134 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 3)) (x (c 1)) (x (c 4)) w d1 0)
    (hA0135 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 5)) (x (c 0)) (x (c 3)) w d1 0)
    (hB0135 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 3)) (x (c 1)) (x (c 5)) w d1 0)
    (hA0145 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 5)) (x (c 0)) (x (c 4)) w d1 0)
    (hB0145 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 4)) (x (c 1)) (x (c 5)) w d1 0)
    (hA0234 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 4)) (x (c 0)) (x (c 3)) w d1 0)
    (hB0234 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 3)) (x (c 2)) (x (c 4)) w d1 0)
    (hA0235 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 5)) (x (c 0)) (x (c 3)) w d1 0)
    (hB0235 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 3)) (x (c 2)) (x (c 5)) w d1 0)
    (hA0245 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 5)) (x (c 0)) (x (c 4)) w d1 0)
    (hB0245 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 4)) (x (c 2)) (x (c 5)) w d1 0)
    (hA0345 : Minimality.GenQuad.LexClause (x (c 3)) (x (c 5)) (x (c 0)) (x (c 4)) w d1 0)
    (hB0345 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 4)) (x (c 3)) (x (c 5)) w d1 0)
    (hA1234 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 4)) (x (c 1)) (x (c 3)) w d1 0)
    (hB1234 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 3)) (x (c 2)) (x (c 4)) w d1 0)
    (hA1235 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 5)) (x (c 1)) (x (c 3)) w d1 0)
    (hB1235 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 3)) (x (c 2)) (x (c 5)) w d1 0)
    (hA1245 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 5)) (x (c 1)) (x (c 4)) w d1 0)
    (hB1245 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 4)) (x (c 2)) (x (c 5)) w d1 0)
    (hA1345 : Minimality.GenQuad.LexClause (x (c 3)) (x (c 5)) (x (c 1)) (x (c 4)) w d1 0)
    (hB1345 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 4)) (x (c 3)) (x (c 5)) w d1 0)
    (hA2345 : Minimality.GenQuad.LexClause (x (c 3)) (x (c 5)) (x (c 2)) (x (c 4)) w d1 0)
    (hB2345 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 4)) (x (c 3)) (x (c 5)) w d1 0) :
    Minimality.Gen.LexAny F :=
  Minimality.GenQuad.lexAny_of_clauses F (k := 6) (by norm_num) hc hcyc w d1 0
    hU hD (Minimality.GenQuad.clauses_six (p := fun i => x (c i))
      hA0123 hB0123 hA0124 hB0124 hA0125 hB0125 hA0134 hB0134 hA0135 hB0135 hA0145 hB0145
      hA0234 hB0234 hA0235 hB0235 hA0245 hB0245 hA0345 hB0345 hA1234 hB1234 hA1235 hB1235
      hA1245 hB1245 hA1345 hB1345 hA2345 hB2345)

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
theorem f025_x4_lt {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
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
