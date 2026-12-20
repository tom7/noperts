module

public import Minimality.TailTies

@[expose] public section

/-!
# s671: `c3 = 1` with `w63` depth ties (scratch)

1. `ob1_6_1`, `h16_of_ob1`: at `c3 = 1` the identity (OB1-6-1)
   `z1 - z6 = -p ⟪x6 - x1, x0 - x1⟫ - q ⟪x6 - x1, x2 - x1⟫` and `z6 ≤ z1` under `OB1`.
2. `no_cones`: four weak depth cones at `w = x3 - x6` are empty on `{CbarIn, c3 = 1, z6 ≤ z1}`.
3. `c3eq1_closed_weak` (L1): no genericity; only the tie-04 configuration is excluded.
4. `c3eq1_tie04_sector` (L2): tie-04 configuration at the lex view `(w, d1, x4 - x2)`.
5. `TailFacetTieW63Open'`, `tailFacetTie_of'`, `W63Open_of` (reductions).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace
open Finset

namespace Minimality.TailFacetTieWeak

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.M4 Minimality.T24.A7 Minimality.T24.A10
  Minimality.T24.A8 Minimality.T24.Q24 Minimality.T24 Minimality.T24.A15 Minimality.T24.A20

/-! ### (1) The identity OB1-6-1 and `z6 ≤ z1` -/

theorem ob1_6_1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hc3 : oblX6 x 3 = 1) :
    ⟪x 1, x 3 - x 6⟫ - ⟪x 6, x 3 - x 6⟫ =
      -(oblX0 x 3 * ⟪x 6 - x 1, x 0 - x 1⟫) - oblX2 x 3 * ⟪x 6 - x 1, x 2 - x 1⟫ := by
  have T := type24OfFac F
  have e3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) +
      oblX6 x 3 • (x 6 - x 1) := by rw [T.rep 3]; abel
  have hw : x 3 - x 6 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) := by
    have : x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) := by abel
    rw [this, e3, hc3, one_smul]; abel
  have e16 : x 1 - x 6 = -(x 6 - x 1) := by abel
  rw [← inner_sub_left, e16, inner_neg_left, hw, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]
  ring

theorem h16_of_ob1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : Minimality.H24K.SAT.OB1 x)
    (hc3 : oblX6 x 3 = 1) : ⟪x 6, x 3 - x 6⟫ ≤ ⟪x 1, x 3 - x 6⟫ := by
  have T := type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hb3 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  obtain ⟨-, h06, h26⟩ := hO
  have id := ob1_6_1 F hc3
  rw [real_inner_comm] at h06 h26
  nlinarith [mul_nonneg ha3.le (neg_nonneg.2 h06), mul_nonneg hb3.le (neg_nonneg.2 h26)]

/-! ### (2) Scalar cone lemmas (pencil normal form, depths scaled by `a3`) -/

theorem cone1 (a3 o W k : ℝ) (ho : 0 < o) (hW : 0 < W)
    (h21 : 0 ≤ a3 * k) (h01 : W + a3 * (1 + o) * k ≤ a3 * k) : False := by
  nlinarith [mul_nonneg ho.le h21]

theorem cone3 (a3 o a4 c4 h4 W D k : ℝ) (ha3 : 0 < a3) (ho : 0 < o) (ha4 : 0 < a4)
    (hh4 : 0 < h4) (hh : 0 < (c4 - 1) * (o + 1) + h4) (hW : 0 < W)
    (h26 : 0 ≤ a3 * D) (h46 : a4 * W + a3 * c4 * D + a3 * h4 * k ≤ a3 * D)
    (h61 : a3 * D ≤ a3 * k) : False := by
  have hD : 0 ≤ D := (mul_nonneg_iff_of_pos_left ha3).mp h26
  have hDk : D ≤ k := le_of_mul_le_mul_left h61 ha3
  rcases le_or_gt c4 1 with hc | hc
  · nlinarith [mul_pos ha4 hW, mul_nonneg ha3.le (mul_nonneg hh4.le (sub_nonneg.2 hDk)),
      mul_nonneg ha3.le (mul_nonneg hh.le hD),
      mul_nonneg ha3.le (mul_nonneg (mul_nonneg (sub_nonneg.2 hc) ho.le) hD)]
  · nlinarith [mul_pos ha4 hW, mul_nonneg ha3.le (mul_nonneg hh4.le (le_trans hD hDk)),
      mul_nonneg ha3.le (mul_nonneg (sub_pos.2 hc).le hD)]

theorem cone2 (a3 o a4 c4 h4 W D k : ℝ) (ha3 : 0 < a3) (ho : 0 < o)
    (hc4 : 0 < c4) (hh4 : 0 < h4) (hh : 0 < (c4 - 1) * (o + 1) + h4)
    (hsB : 0 < (o + 1) * (a3 * c4 - a4) + h4) (hW : 0 < W)
    (h02 : W + a3 * (1 + o) * k ≤ 0) (h32 : a3 * (D + W) ≤ 0)
    (h34 : a3 * (D + W) ≤ a4 * W + a3 * c4 * D + a3 * h4 * k)
    (h04 : W + a3 * (1 + o) * k < a4 * W + a3 * c4 * D + a3 * h4 * k) : False := by
  have hn : (0 : ℝ) ≤ o + 1 := by linarith
  rcases le_or_gt c4 1 with hc | hc
  · have key : a3 * ((c4 - 1) * (o + 1) + h4) * (-(W + a3 * (1 + o) * k)) +
        a3 * (1 - c4) * (o + 1) * ((a4 * W + a3 * c4 * D + a3 * h4 * k) - (W + a3 * (1 + o) * k)) +
        a3 * c4 * (o + 1) * ((a4 * W + a3 * c4 * D + a3 * h4 * k) - a3 * (D + W)) +
        a3 * W * ((o + 1) * (a3 * c4 - a4) + h4) = 0 := by ring
    linarith [mul_nonneg (mul_nonneg ha3.le hh.le) (neg_nonneg.2 h02),
      mul_nonneg (mul_nonneg (mul_nonneg ha3.le (sub_nonneg.2 hc)) hn) (sub_pos.2 h04).le,
      mul_nonneg (mul_nonneg (mul_nonneg ha3.le hc4.le) hn) (sub_nonneg.2 h34),
      mul_pos (mul_pos ha3 hW) hsB]
  · rcases le_or_gt h4 (o + 1) with hn4 | hn4
    · have key : (o + 1 - h4) * ((a4 * W + a3 * c4 * D + a3 * h4 * k) - a3 * (D + W)) =
          -(((o + 1) * (a3 * c4 - a4) + h4) * W) - (o + 1) * (c4 - 1) * (-(a3 * (D + W))) -
          h4 * ((a4 * W + a3 * c4 * D + a3 * h4 * k) - (W + a3 * (1 + o) * k)) -
          h4 * (-(a3 * (D + W))) := by ring
      linarith [mul_nonneg hsB.le hW.le,
        mul_nonneg (mul_nonneg hn (sub_pos.2 hc).le) (neg_nonneg.2 h32),
        mul_pos hh4 (sub_pos.2 h04), mul_nonneg hh4.le (neg_nonneg.2 h32),
        mul_nonneg (sub_nonneg.2 hn4) (sub_nonneg.2 h34)]
    · nlinarith [mul_nonneg hsB.le hW.le, mul_nonneg (mul_nonneg ha3.le (sub_pos.2 hc).le) (neg_nonneg.2 h32),
        mul_nonneg (mul_nonneg ha3.le hc4.le) (neg_nonneg.2 h32),
        mul_nonneg (sub_pos.2 hn4).le (neg_nonneg.2 h02), mul_pos (by linarith : (0:ℝ) < o + 1) (sub_pos.2 h04)]

theorem cone4 (a3 o a4 c4 h4 W D k : ℝ) (ha3 : 0 < a3) (ho : 0 < o)
    (hc4 : 0 < c4) (hh : 0 < (c4 - 1) * (o + 1) + h4)
    (hsB : 0 ≤ (o + 1) * (a3 * c4 - a4) + h4) (hW : 0 < W)
    (h01 : W + a3 * (1 + o) * k ≤ a3 * k) (h30 : a3 * (D + W) ≤ W + a3 * (1 + o) * k)
    (h04 : W + a3 * (1 + o) * k ≤ a4 * W + a3 * c4 * D + a3 * h4 * k) : False := by
  have hk : k < 0 := by nlinarith [mul_pos ha3 ho]
  nlinarith [mul_nonneg hsB hW.le, mul_pos hh (neg_pos.2 hk), mul_nonneg hc4.le (sub_nonneg.2 h30),
    mul_pos ha3 hW, mul_nonneg (mul_nonneg ha3.le hc4.le) (sub_nonneg.2 h01),
    mul_nonneg ho.le (sub_nonneg.2 h04)]

/-- **The four weak cones are empty** at `w = x3 - x6` on `{CbarIn, c3 = 1, z6 ≤ z1}`. -/
theorem no_cones {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hc3 : oblX6 x 3 = 1) :
    ¬ ((⟪x 0, x 3 - x 6⟫ ≤ ⟪x 1, x 3 - x 6⟫ ∧ ⟪x 2, x 3 - x 6⟫ ≤ ⟪x 1, x 3 - x 6⟫) ∨
       (⟪x 0, x 3 - x 6⟫ ≤ ⟪x 2, x 3 - x 6⟫ ∧ ⟪x 0, x 3 - x 6⟫ < ⟪x 4, x 3 - x 6⟫ ∧
         ⟪x 3, x 3 - x 6⟫ ≤ ⟪x 2, x 3 - x 6⟫ ∧ ⟪x 3, x 3 - x 6⟫ ≤ ⟪x 4, x 3 - x 6⟫) ∨
       (⟪x 2, x 3 - x 6⟫ ≤ ⟪x 6, x 3 - x 6⟫ ∧ ⟪x 4, x 3 - x 6⟫ ≤ ⟪x 6, x 3 - x 6⟫ ∧
         ⟪x 6, x 3 - x 6⟫ ≤ ⟪x 1, x 3 - x 6⟫) ∨
       (⟪x 0, x 3 - x 6⟫ ≤ ⟪x 1, x 3 - x 6⟫ ∧ ⟪x 0, x 3 - x 6⟫ ≤ ⟪x 4, x 3 - x 6⟫ ∧
         ⟪x 3, x 3 - x 6⟫ ≤ ⟪x 0, x 3 - x 6⟫)) := by
  have T := type24OfFac F
  have hfac := w63_facings_c3eq1 F hc3
  set w : ℝ³ := x 3 - x 6 with hwdef
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have ha4 : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hc4p : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hom3 : 0 < omega3 x := hC.1
  have hh := hh4_of_cbar F hC
  have hsB := (hsB_of_facets F hc3).le
  have hh4 : 0 < h236 x 4 := by
    have ev7_4 := fac_eval F 7 4
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev7_4
    have h7_1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
    have h7_4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
    have h10 : F.f 7 (x 0) = (omega3 x + 1) * F.f 7 (x 1) := by
      have ev7_3 := fac_eval F 7 3
      rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev7_3
      have hb3 : oblX2 x 3 = oblX0 x 3 * omega3 x + (1 - oblX6 x 3) := by linarith [eq3 F]
      have hmul : oblX0 x 3 * (F.f 7 (x 0) - (omega3 x + 1) * F.f 7 (x 1)) = 0 := by
        linear_combination -ev7_3 + F.f 7 (x 1) * hb3
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha3.ne')
    have hid : F.f 7 (x 4) = F.f 7 (x 1) * h236 x 4 := by
      rw [ev7_4, h10]; dsimp only [h236]; ring
    rw [hid] at h7_4
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h7_1.le hn]
  let W : ℝ := ⟪w, w⟫
  let D : ℝ := ⟪x 6 - x 2, w⟫
  let k : ℝ := ⟪x 1 - x 2, w⟫
  have hW : 0 < W :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr fun h => absurd (T.inj h) (by decide))
  have hu07 : ⟪u07 x, w⟫ = W / oblX0 x 3 := by
    have hsmul := w63_eq_smul_u07 F hc3
    have hdot := congrArg (fun u => ⟪u, w⟫) hsmul
    rw [real_inner_smul_left] at hdot
    exact eq_div_of_mul_eq ha3.ne' (by simp only [W]; linarith)
  have hz_id : ∀ v : Fin 7, oblX0 x 3 * ⟪x v - x 2, w⟫ =
      oblX0 x v * W + oblX0 x 3 * oblX6 x v * D + oblX0 x 3 * h236 x v * k := by
    intro v
    rw [pencil236_depth F v w, hu07]
    field_simp [ha3.ne']; rfl
  have hz0 : oblX0 x 3 * ⟪x 0 - x 2, w⟫ = W + oblX0 x 3 * (1 + omega3 x) * k := by
    rw [hz_id 0]
    have ha0 : oblX0 x 0 = 1 := by unfold oblX0; exact div_self T.det_ne
    have hc0 : oblX6 x 0 = 0 := by
      unfold oblX6 vol3; simp; left; ring
    have hh0 : h236 x 0 = 1 + omega3 x := by
      have hb0 : oblX2 x 0 = 0 := by
        unfold oblX2 vol3; simp; left; ring
      dsimp only [h236]; rw [ha0, hb0, hc0]; ring
    rw [ha0, hc0, hh0]; ring
  have hz3 : oblX0 x 3 * ⟪x 3 - x 2, w⟫ = oblX0 x 3 * (D + W) := by
    rw [hz_id 3, hc3]
    have hh3 : h236 x 3 = 0 := by
      have hb3 : oblX2 x 3 = oblX0 x 3 * omega3 x + (1 - oblX6 x 3) := by linarith [eq3 F]
      dsimp only [h236]; rw [hb3, hc3]; ring
    rw [hh3]; ring
  have hz4 : oblX0 x 3 * ⟪x 4 - x 2, w⟫ =
      oblX0 x 4 * W + oblX0 x 3 * oblX6 x 4 * D + oblX0 x 3 * h236 x 4 * k := hz_id 4
  have hz1 : oblX0 x 3 * ⟪x 1 - x 2, w⟫ = oblX0 x 3 * k := rfl
  have hz6 : oblX0 x 3 * ⟪x 6 - x 2, w⟫ = oblX0 x 3 * D := rfl
  have hz2 : oblX0 x 3 * ⟪x 2 - x 2, w⟫ = 0 := by rw [sub_self, inner_zero_left, mul_zero]
  have sle : ∀ i j : Fin 7, ⟪x i, w⟫ ≤ ⟪x j, w⟫ →
      oblX0 x 3 * ⟪x i - x 2, w⟫ ≤ oblX0 x 3 * ⟪x j - x 2, w⟫ := by
    intro i j h
    rw [inner_sub_left, inner_sub_left]
    exact mul_le_mul_of_nonneg_left (by linarith) ha3.le
  have slt : ∀ i j : Fin 7, ⟪x i, w⟫ < ⟪x j, w⟫ →
      oblX0 x 3 * ⟪x i - x 2, w⟫ < oblX0 x 3 * ⟪x j - x 2, w⟫ := by
    intro i j h
    rw [inner_sub_left, inner_sub_left]
    exact mul_lt_mul_of_pos_left (by linarith) ha3
  rintro (⟨h01, h21⟩ | ⟨h02, h04, h32, h34⟩ | ⟨h26, h46, h61⟩ | ⟨h01, h04, h30⟩)
  · have a := sle 0 1 h01; have b := sle 2 1 h21
    rw [hz0, hz1] at a; rw [hz2, hz1] at b
    exact cone1 (oblX0 x 3) (omega3 x) W k hom3 hW b a
  · have a := sle 0 2 h02; have b := slt 0 4 h04; have c := sle 3 2 h32; have d := sle 3 4 h34
    rw [hz0, hz2] at a; rw [hz0, hz4] at b; rw [hz3, hz2] at c; rw [hz3, hz4] at d
    exact cone2 (oblX0 x 3) (omega3 x) (oblX0 x 4) (oblX6 x 4) (h236 x 4) W D k ha3 hom3
      hc4p hh4 hh (hsB_of_facets F hc3) hW a c d b
  · have a := sle 2 6 h26; have b := sle 4 6 h46; have c := sle 6 1 h61
    rw [hz2, hz6] at a; rw [hz4, hz6] at b; rw [hz6, hz1] at c
    exact cone3 (oblX0 x 3) (omega3 x) (oblX0 x 4) (oblX6 x 4) (h236 x 4) W D k ha3 hom3
      ha4 hh4 hh hW a b c
  · have a := sle 0 1 h01; have b := sle 0 4 h04; have c := sle 3 0 h30
    rw [hz0, hz1] at a; rw [hz0, hz4] at b; rw [hz3, hz0] at c
    exact cone4 (oblX0 x 3) (omega3 x) (oblX0 x 4) (oblX6 x 4) (h236 x 4) W D k ha3 hom3
      hc4p hh hsB hW a c b

/-! ### (3) Finite combinatorics over weak orders (ranks with ties) -/

/-- `i` is strictly below `j`: by rank, or (`t = true`) the tie-broken pair `4 < 0`. -/
def ltK (t : Bool) (r : Fin 6 → Fin 6) (i j : Fin 6) : Bool :=
  Nat.blt (r i).1 (r j).1 || (t && i.1 == 4 && j.1 == 0)

/-- Clause `LexClause a b c d`: some of `c < a, d < a, c < b, d < b`. -/
def cl (t : Bool) (r : Fin 6 → Fin 6) (a b c d : Fin 6) : Bool :=
  ltK t r c a || ltK t r d a || ltK t r c b || ltK t r d b

def okK4 (t : Bool) (r : Fin 6 → Fin 6) (a b c d : Fin 6) : Bool :=
  cl t r a c b d && cl t r b d a c

def okK5 (t : Bool) (r : Fin 6 → Fin 6) (a b c d e : Fin 6) : Bool :=
  okK4 t r a b c d && okK4 t r a b c e && okK4 t r a b d e && okK4 t r a c d e && okK4 t r b c d e

def okK6 (t : Bool) (r : Fin 6 → Fin 6) (a b c d e f : Fin 6) : Bool :=
  okK4 t r a b c d && okK4 t r a b c e && okK4 t r a b c f &&
  okK4 t r a b d e && okK4 t r a b d f && okK4 t r a b e f &&
  okK4 t r a c d e && okK4 t r a c d f && okK4 t r a c e f &&
  okK4 t r a d e f && okK4 t r b c d e && okK4 t r b c d f &&
  okK4 t r b c e f && okK4 t r b d e f && okK4 t r c d e f

/-- The four weak cones in ranks (indices `0 1 2 3 4 5` = vertices `0 1 2 3 4 6`). -/
abbrev RC (r : Fin 6 → Fin 6) : Prop :=
  ((r 0).1 ≤ (r 1).1 ∧ (r 2).1 ≤ (r 1).1) ∨
  ((r 0).1 ≤ (r 2).1 ∧ (r 0).1 < (r 4).1 ∧ (r 3).1 ≤ (r 2).1 ∧ (r 3).1 ≤ (r 4).1) ∨
  ((r 2).1 ≤ (r 5).1 ∧ (r 4).1 ≤ (r 5).1) ∨
  ((r 0).1 ≤ (r 1).1 ∧ (r 0).1 ≤ (r 4).1 ∧ (r 3).1 ≤ (r 0).1)

/-- The tie-04 configuration `z0 = z4, z1 ≤ z0 ≤ z2` in ranks. -/
abbrev RT (r : Fin 6 → Fin 6) : Prop :=
  (r 0).1 = (r 4).1 ∧ (r 1).1 ≤ (r 0).1 ∧ (r 0).1 ≤ (r 2).1

abbrev pre1 (r : Fin 6 → Fin 6) : Prop :=
  (r 5).1 < (r 3).1 ∧ (r 5).1 ≤ (r 1).1 ∧ ¬ RC r ∧ ¬ RT r

abbrev pre2 (r : Fin 6 → Fin 6) : Prop :=
  (r 5).1 < (r 3).1 ∧ (r 5).1 ≤ (r 1).1 ∧ ¬ RC r ∧ RT r

def cells1 (r : Fin 6 → Fin 6) : Bool :=
  okK4 false r 0 2 5 4 || okK5 false r 0 2 3 5 4 || okK5 false r 0 1 2 3 4 ||
    okK6 false r 0 1 2 5 3 4

def cells2 (r : Fin 6 → Fin 6) : Bool :=
  okK4 true r 0 2 5 4 && (!(Nat.blt (r 0).1 (r 2).1) || okK5 true r 0 2 3 5 4)

def row12 (r : Fin 6 → Fin 6) : Bool :=
  (!(decide (pre1 r)) || cells1 r) && (!(decide (pre2 r)) || cells2 r)

def vec6 (a b c d e f : Fin 6) : Fin 6 → Fin 6 := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

def allW6 (f : Fin 6 → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5

theorem allW6_eq_true {f : Fin 6 → Bool} (h : allW6 f = true) (i : Fin 6) : f i = true := by
  dsimp only [allW6] at h
  simp only [Bool.and_eq_true] at h
  fin_cases i <;> tauto

def for1 (r0 r1 : Fin 6) : Bool :=
  allW6 fun r2 => allW6 fun r3 => allW6 fun r4 => allW6 fun r5 => row12 (vec6 r0 r1 r2 r3 r4 r5)

def forlo (r0 : Fin 6) : Bool := for1 r0 0 && for1 r0 1 && for1 r0 2
def forhi (r0 : Fin 6) : Bool := for1 r0 3 && for1 r0 4 && for1 r0 5

theorem forlo0 : forlo 0 = true := by decide +kernel
theorem forlo1 : forlo 1 = true := by decide +kernel
theorem forlo2 : forlo 2 = true := by decide +kernel
theorem forlo3 : forlo 3 = true := by decide +kernel
theorem forlo4 : forlo 4 = true := by decide +kernel
theorem forlo5 : forlo 5 = true := by decide +kernel
theorem forhi0 : forhi 0 = true := by decide +kernel
theorem forhi1 : forhi 1 = true := by decide +kernel
theorem forhi2 : forhi 2 = true := by decide +kernel
theorem forhi3 : forhi 3 = true := by decide +kernel
theorem forhi4 : forhi 4 = true := by decide +kernel
theorem forhi5 : forhi 5 = true := by decide +kernel

attribute [irreducible] for1

theorem for1_eq_true (r0 r1 : Fin 6) : for1 r0 r1 = true := by
  have hlo : forlo r0 = true := by
    fin_cases r0
    · exact forlo0
    · exact forlo1
    · exact forlo2
    · exact forlo3
    · exact forlo4
    · exact forlo5
  have hhi : forhi r0 = true := by
    fin_cases r0
    · exact forhi0
    · exact forhi1
    · exact forhi2
    · exact forhi3
    · exact forhi4
    · exact forhi5
  simp only [forlo, forhi, Bool.and_eq_true] at hlo hhi
  obtain ⟨⟨h0, h1⟩, h2⟩ := hlo
  obtain ⟨⟨h3, h4⟩, h5⟩ := hhi
  fin_cases r1
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem row12_eq_true (r : Fin 6 → Fin 6) : row12 r = true := by
  have h := for1_eq_true (r 0) (r 1)
  unfold for1 at h
  have h' := allW6_eq_true (allW6_eq_true (allW6_eq_true (allW6_eq_true h (r 2)) (r 3)) (r 4)) (r 5)
  have hv : vec6 (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) = r := by
    funext i; fin_cases i <;> rfl
  rwa [hv] at h'

theorem cells1_of (r : Fin 6 → Fin 6) (h : pre1 r) : cells1 r = true := by
  have := row12_eq_true r
  unfold row12 at this
  rw [decide_eq_true h, Bool.and_eq_true] at this
  simpa using this.1

theorem cells2_of (r : Fin 6 → Fin 6) (h : pre2 r) : cells2 r = true := by
  have := row12_eq_true r
  unfold row12 at this
  rw [decide_eq_true h, Bool.and_eq_true] at this
  simpa using this.2

/-- Ranks of six reals: `r i < r j ↔ z i < z j` (ties give equal ranks). -/
theorem rank_exists (z : Fin 6 → ℝ) :
    ∃ r : Fin 6 → Fin 6, ∀ i j, (r i).1 < (r j).1 ↔ z i < z j := by
  classical
  refine ⟨fun i => ⟨(univ.filter fun j => z j < z i).card, ?_⟩, fun i j => ?_⟩
  · have hsub : (univ.filter fun j => z j < z i) ⊂ univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
      have hi : i ∈ univ.filter (fun j => z j < z i) := by rw [h]; exact mem_univ _
      exact lt_irrefl _ (mem_filter.mp hi).2
    simpa using Finset.card_lt_card hsub
  · show (univ.filter fun k => z k < z i).card < (univ.filter fun k => z k < z j).card ↔ _
    constructor
    · intro h
      by_contra hn; push Not at hn
      have hs : (univ.filter fun k => z k < z j) ⊆ (univ.filter fun k => z k < z i) := by
        intro k hk; simp only [mem_filter, mem_univ, true_and] at hk ⊢; exact lt_of_lt_of_le hk hn
      exact absurd (Finset.card_le_card hs) (not_le.mpr h)
    · intro hij
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun k hk => ?_, fun h => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hk ⊢; exact lt_trans hk hij
      · have hi : i ∈ univ.filter (fun k => z k < z j) := mem_filter.mpr ⟨mem_univ _, hij⟩
        rw [← h] at hi; exact lt_irrefl _ (mem_filter.mp hi).2

/-! ### Cycles, facet tilts, closers (copied from `Type24C3One`, third level `d2` general) -/

def vW6 : Fin 6 → Fin 7 := ![0, 1, 2, 3, 4, 6]

def cw_0264 : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
def cw_02364 : ZMod 5 → Fin 7 := ![0, 2, 3, 6, 4]
def cw_01234 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
def cw_012634 : ZMod 6 → Fin 7 := ![0, 1, 2, 6, 3, 4]

theorem cw_0264_inj : Function.Injective cw_0264 := by decide
theorem cw_02364_inj : Function.Injective cw_02364 := by decide
theorem cw_01234_inj : Function.Injective cw_01234 := by decide
theorem cw_012634_inj : Function.Injective cw_012634 := by decide

theorem cycw_0264 : S0xCycUD s0x_S24 cw_0264 {2, 3, 6, 7, 8} {0, 1, 4, 5} := by decide
theorem cycw_02364 : S0xCycUD s0x_S24 cw_02364 {2, 3, 6, 8} {0, 1, 4, 5, 7} := by decide
theorem cycw_01234 : S0xCycUD s0x_S24 cw_01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} := by decide
theorem cycw_012634 : S0xCycUD s0x_S24 cw_012634 {0, 2, 3, 6, 7} {1, 4, 5, 8} := by decide

theorem tiltW_0264_signs {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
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

theorem closeW_k4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {c : ZMod 4 → Fin 7} {U Dn : Finset (Fin 9)}
    (hc : Function.Injective c) (hcyc : S0xCycUD s0x_S24 c U Dn)
    (w d1 d2 : ℝ³)
    (hU : ∀ t ∈ U, LexPos3 ⟪F.N t, w⟫ ⟪F.N t, d1⟫ ⟪F.N t, d2⟫)
    (hD : ∀ t ∈ Dn, LexPos3 (-⟪F.N t, w⟫) (-⟪F.N t, d1⟫) (-⟪F.N t, d2⟫))
    (hA : Minimality.GenQuad.LexClause (x (c 1)) (x (c 3)) (x (c 0)) (x (c 2)) w d1 d2)
    (hB : Minimality.GenQuad.LexClause (x (c 0)) (x (c 2)) (x (c 1)) (x (c 3)) w d1 d2) :
    Minimality.Gen.LexAny F :=
  Minimality.GenQuad.lexAny_of_clauses F (k := 4) (by norm_num) hc hcyc w d1 d2
    hU hD (Minimality.GenQuad.clauses_four (p := fun i => x (c i)) hA hB)

theorem closeW_k5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {c : ZMod 5 → Fin 7} {U Dn : Finset (Fin 9)}
    (hc : Function.Injective c) (hcyc : S0xCycUD s0x_S24 c U Dn)
    (w d1 d2 : ℝ³)
    (hU : ∀ t ∈ U, LexPos3 ⟪F.N t, w⟫ ⟪F.N t, d1⟫ ⟪F.N t, d2⟫)
    (hD : ∀ t ∈ Dn, LexPos3 (-⟪F.N t, w⟫) (-⟪F.N t, d1⟫) (-⟪F.N t, d2⟫))
    (hA0123 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 3)) (x (c 0)) (x (c 2)) w d1 d2)
    (hB0123 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 2)) (x (c 1)) (x (c 3)) w d1 d2)
    (hA0124 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 4)) (x (c 0)) (x (c 2)) w d1 d2)
    (hB0124 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 2)) (x (c 1)) (x (c 4)) w d1 d2)
    (hA0134 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 4)) (x (c 0)) (x (c 3)) w d1 d2)
    (hB0134 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 3)) (x (c 1)) (x (c 4)) w d1 d2)
    (hA0234 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 4)) (x (c 0)) (x (c 3)) w d1 d2)
    (hB0234 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 3)) (x (c 2)) (x (c 4)) w d1 d2)
    (hA1234 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 4)) (x (c 1)) (x (c 3)) w d1 d2)
    (hB1234 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 3)) (x (c 2)) (x (c 4)) w d1 d2) :
    Minimality.Gen.LexAny F :=
  Minimality.GenQuad.lexAny_of_clauses F (k := 5) (by norm_num) hc hcyc w d1 d2
    hU hD (Minimality.GenQuad.clauses_five (p := fun i => x (c i))
      hA0123 hB0123 hA0124 hB0124 hA0134 hB0134 hA0234 hB0234 hA1234 hB1234)

theorem closeW_k6 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {c : ZMod 6 → Fin 7} {U Dn : Finset (Fin 9)}
    (hc : Function.Injective c) (hcyc : S0xCycUD s0x_S24 c U Dn)
    (w d1 d2 : ℝ³)
    (hU : ∀ t ∈ U, LexPos3 ⟪F.N t, w⟫ ⟪F.N t, d1⟫ ⟪F.N t, d2⟫)
    (hD : ∀ t ∈ Dn, LexPos3 (-⟪F.N t, w⟫) (-⟪F.N t, d1⟫) (-⟪F.N t, d2⟫))
    (hA0123 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 3)) (x (c 0)) (x (c 2)) w d1 d2)
    (hB0123 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 2)) (x (c 1)) (x (c 3)) w d1 d2)
    (hA0124 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 4)) (x (c 0)) (x (c 2)) w d1 d2)
    (hB0124 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 2)) (x (c 1)) (x (c 4)) w d1 d2)
    (hA0125 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 5)) (x (c 0)) (x (c 2)) w d1 d2)
    (hB0125 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 2)) (x (c 1)) (x (c 5)) w d1 d2)
    (hA0134 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 4)) (x (c 0)) (x (c 3)) w d1 d2)
    (hB0134 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 3)) (x (c 1)) (x (c 4)) w d1 d2)
    (hA0135 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 5)) (x (c 0)) (x (c 3)) w d1 d2)
    (hB0135 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 3)) (x (c 1)) (x (c 5)) w d1 d2)
    (hA0145 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 5)) (x (c 0)) (x (c 4)) w d1 d2)
    (hB0145 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 4)) (x (c 1)) (x (c 5)) w d1 d2)
    (hA0234 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 4)) (x (c 0)) (x (c 3)) w d1 d2)
    (hB0234 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 3)) (x (c 2)) (x (c 4)) w d1 d2)
    (hA0235 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 5)) (x (c 0)) (x (c 3)) w d1 d2)
    (hB0235 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 3)) (x (c 2)) (x (c 5)) w d1 d2)
    (hA0245 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 5)) (x (c 0)) (x (c 4)) w d1 d2)
    (hB0245 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 4)) (x (c 2)) (x (c 5)) w d1 d2)
    (hA0345 : Minimality.GenQuad.LexClause (x (c 3)) (x (c 5)) (x (c 0)) (x (c 4)) w d1 d2)
    (hB0345 : Minimality.GenQuad.LexClause (x (c 0)) (x (c 4)) (x (c 3)) (x (c 5)) w d1 d2)
    (hA1234 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 4)) (x (c 1)) (x (c 3)) w d1 d2)
    (hB1234 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 3)) (x (c 2)) (x (c 4)) w d1 d2)
    (hA1235 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 5)) (x (c 1)) (x (c 3)) w d1 d2)
    (hB1235 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 3)) (x (c 2)) (x (c 5)) w d1 d2)
    (hA1245 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 5)) (x (c 1)) (x (c 4)) w d1 d2)
    (hB1245 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 4)) (x (c 2)) (x (c 5)) w d1 d2)
    (hA1345 : Minimality.GenQuad.LexClause (x (c 3)) (x (c 5)) (x (c 1)) (x (c 4)) w d1 d2)
    (hB1345 : Minimality.GenQuad.LexClause (x (c 1)) (x (c 4)) (x (c 3)) (x (c 5)) w d1 d2)
    (hA2345 : Minimality.GenQuad.LexClause (x (c 3)) (x (c 5)) (x (c 2)) (x (c 4)) w d1 d2)
    (hB2345 : Minimality.GenQuad.LexClause (x (c 2)) (x (c 4)) (x (c 3)) (x (c 5)) w d1 d2) :
    Minimality.Gen.LexAny F :=
  Minimality.GenQuad.lexAny_of_clauses F (k := 6) (by norm_num) hc hcyc w d1 d2
    hU hD (Minimality.GenQuad.clauses_six (p := fun i => x (c i))
      hA0123 hB0123 hA0124 hB0124 hA0125 hB0125 hA0134 hB0134 hA0135 hB0135 hA0145 hB0145
      hA0234 hB0234 hA0235 hB0235 hA0245 hB0245 hA0345 hB0345 hA1234 hB1234 hA1235 hB1235
      hA1245 hB1245 hA1345 hB1345 hA2345 hB2345)



theorem lexClause_of_cl {x : Fin 7 → ℝ³} {w d1 d2 : ℝ³} (t : Bool) (r : Fin 6 → Fin 6)
    (hK : ∀ i j : Fin 6, ltK t r i j = true →
      LexLt3 (⟪x (vW6 i), w⟫, ⟪x (vW6 i), d1⟫, ⟪x (vW6 i), d2⟫)
        (⟪x (vW6 j), w⟫, ⟪x (vW6 j), d1⟫, ⟪x (vW6 j), d2⟫))
    {va vb vc vd : Fin 7} {a b c d : Fin 6}
    (hva : va = vW6 a) (hvb : vb = vW6 b) (hvc : vc = vW6 c) (hvd : vd = vW6 d)
    (h : cl t r a b c d = true) :
    Minimality.GenQuad.LexClause (x va) (x vb) (x vc) (x vd) w d1 d2 := by
  subst hva hvb hvc hvd
  simp only [cl, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl (hK _ _ h)
  · exact Or.inr (Or.inl (hK _ _ h))
  · exact Or.inr (Or.inr (Or.inl (hK _ _ h)))
  · exact Or.inr (Or.inr (Or.inr (hK _ _ h)))

/-! ### (L1) `c3eq1_closed_weak`: weak orders, only the tie-04 configuration excluded -/

theorem c3eq1_closed_weak {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hc3 : oblX6 x 3 = 1) (h16 : ⟪x 6, x 3 - x 6⟫ ≤ ⟪x 1, x 3 - x 6⟫)
    (hn04 : ¬ (⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫ ∧ ⟪x 1, x 3 - x 6⟫ ≤ ⟪x 0, x 3 - x 6⟫ ∧
      ⟪x 0, x 3 - x 6⟫ ≤ ⟪x 2, x 3 - x 6⟫)) :
    Minimality.Gen.LexAny F := by
  classical
  have T := type24OfFac F
  have hfac := w63_facings_c3eq1 F hc3
  have hnc := no_cones F hC hc3
  let w : ℝ³ := x 3 - x 6
  obtain ⟨r, hlt⟩ := rank_exists (fun i => ⟪x (vW6 i), w⟫)
  have hle : ∀ i j : Fin 6, (r i).1 ≤ (r j).1 ↔ ⟪x (vW6 i), w⟫ ≤ ⟪x (vW6 j), w⟫ := by
    intro i j; rw [← not_lt, ← not_lt, hlt]
  have hpre : pre1 r := by
    refine ⟨(hlt 5 3).2 ?_, (hle 5 1).2 h16, ?_, ?_⟩
    · have hz36 : 0 < ⟪x 3 - x 6, w⟫ :=
        real_inner_self_pos.mpr (sub_ne_zero.mpr fun h => absurd (T.inj h) (by decide))
      show ⟪x 6, w⟫ < ⟪x 3, w⟫
      rw [← sub_pos, ← inner_sub_left]; exact hz36
    · rintro (⟨a, b⟩ | ⟨a, b, c, d⟩ | ⟨a, b⟩ | ⟨a, b, c⟩)
      · exact hnc (Or.inl ⟨(hle 0 1).1 a, (hle 2 1).1 b⟩)
      · exact hnc (Or.inr (Or.inl ⟨(hle 0 2).1 a, (hlt 0 4).1 b, (hle 3 2).1 c, (hle 3 4).1 d⟩))
      · exact hnc (Or.inr (Or.inr (Or.inl ⟨(hle 2 5).1 a, (hle 4 5).1 b, h16⟩)))
      · exact hnc (Or.inr (Or.inr (Or.inr ⟨(hle 0 1).1 a, (hle 0 4).1 b, (hle 3 0).1 c⟩)))
    · rintro ⟨a, b, c⟩
      exact hn04 ⟨le_antisymm ((hle 0 4).1 a.le) ((hle 4 0).1 a.ge), (hle 1 0).1 b, (hle 0 2).1 c⟩
  have hK : ∀ d1 d2 : ℝ³, ∀ i j : Fin 6, ltK false r i j = true →
      LexLt3 (⟪x (vW6 i), w⟫, ⟪x (vW6 i), d1⟫, ⟪x (vW6 i), d2⟫)
        (⟪x (vW6 j), w⟫, ⟪x (vW6 j), d1⟫, ⟪x (vW6 j), d2⟫) := by
    intro d1 d2 i j h
    simp only [ltK, Bool.false_and, Bool.or_false, Nat.blt_eq] at h
    exact Or.inl (sub_pos.2 ((hlt i j).1 h))
  have hfin := cells1_of r hpre
  simp only [cells1, Bool.or_eq_true, or_assoc] at hfin
  have hU_of : ∀ (U : Finset (Fin 9)) (d1 : ℝ³),
      (∀ t ∈ U, (t = 0 → 0 < ⟪F.N 0, d1⟫) ∧ (t = 7 → 0 < ⟪F.N 7, d1⟫) ∧
        (t = 8 → 0 < ⟪F.N 8, d1⟫) ∧ t ≠ 1 ∧ t ≠ 4 ∧ t ≠ 5) →
      ∀ t ∈ U, LexPos3 ⟪F.N t, w⟫ ⟪F.N t, d1⟫ ⟪F.N t, (0 : ℝ³)⟫ := by
    intro U d1 hd1 t ht
    rcases hd1 t ht with ⟨h0, h7, h8, h1, h4, h5⟩
    fin_cases t
    · exact Or.inr ⟨hfac.1, Or.inl (h0 rfl)⟩
    · exact absurd rfl h1
    · exact Or.inl hfac.2.2.1
    · exact Or.inl hfac.2.2.2.1
    · exact absurd rfl h4
    · exact absurd rfl h5
    · exact Or.inl hfac.2.2.2.2.2.2.1
    · exact Or.inr ⟨hfac.2.2.2.2.2.2.2.1, Or.inl (h7 rfl)⟩
    · exact Or.inr ⟨hfac.2.2.2.2.2.2.2.2, Or.inl (h8 rfl)⟩
  have hD_of : ∀ (Dn : Finset (Fin 9)) (d1 : ℝ³),
      (∀ t ∈ Dn, (t = 0 → ⟪F.N 0, d1⟫ < 0) ∧ (t = 7 → ⟪F.N 7, d1⟫ < 0) ∧
        (t = 8 → ⟪F.N 8, d1⟫ < 0) ∧ t ≠ 2 ∧ t ≠ 3 ∧ t ≠ 6) →
      ∀ t ∈ Dn, LexPos3 (-⟪F.N t, w⟫) (-⟪F.N t, d1⟫) (-⟪F.N t, (0 : ℝ³)⟫) := by
    intro Dn d1 hd1 t ht
    rcases hd1 t ht with ⟨h0, h7, h8, h2, h3, h6⟩
    fin_cases t
    · exact Or.inr ⟨neg_eq_zero.mpr hfac.1, Or.inl (neg_pos.mpr (h0 rfl))⟩
    · exact Or.inl (neg_pos.mpr hfac.2.1)
    · exact absurd rfl h2
    · exact absurd rfl h3
    · exact Or.inl (neg_pos.mpr hfac.2.2.2.2.1)
    · exact Or.inl (neg_pos.mpr hfac.2.2.2.2.2.1)
    · exact absurd rfl h6
    · exact Or.inr ⟨neg_eq_zero.mpr hfac.2.2.2.2.2.2.2.1, Or.inl (neg_pos.mpr (h7 rfl))⟩
    · exact Or.inr ⟨neg_eq_zero.mpr hfac.2.2.2.2.2.2.2.2, Or.inl (neg_pos.mpr (h8 rfl))⟩
  let d0264 : ℝ³ := (-F.f 0 (x 6)) • (-(x 4 - x 6)) +
    (|F.f 0 (x 4) - F.f 0 (x 6)| + 1) • (-(x 2 - x 6))
  have hd0264 := tiltW_0264_signs F
  rcases hfin with h | h | h | h
  · simp only [okK4, Bool.and_eq_true] at h
    exact closeW_k4 F cw_0264_inj cycw_0264 w d0264 0
      (hU_of _ d0264 (fun t ht => by
        fin_cases t <;> simp at ht <;> exact ⟨fun h' => absurd h' (by decide),
          fun _ => hd0264.2.1, fun _ => hd0264.2.2, by decide, by decide, by decide⟩))
      (hD_of _ d0264 (fun t ht => by
        fin_cases t <;> simp at ht <;> exact ⟨fun _ => hd0264.1,
          fun h' => absurd h' (by decide), fun h' => absurd h' (by decide),
          by decide, by decide, by decide⟩))
      (lexClause_of_cl false r (hK _ _) (a := 2) (b := 4) (c := 0) (d := 5)
        rfl rfl rfl rfl h.2)
      (lexClause_of_cl false r (hK _ _) (a := 0) (b := 5) (c := 2) (d := 4)
        rfl rfl rfl rfl h.1)
  · simp only [okK5, okK4, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨h0123, h0124⟩, h0134⟩, h0234⟩, h1234'⟩
    let d1 : ℝ³ := x 4 - x 2
    have h7 : ⟪F.N 7, d1⟫ < 0 := by
      dsimp only [d1]; rw [← F.hN 7 (x 4) (x 2), F.zero 7 2 (by decide), sub_zero]
      exact F.neg 7 4 (by decide)
    have h8 : 0 < ⟪F.N 8, d1⟫ := by
      dsimp only [d1]; rw [← F.hN 8 (x 4) (x 2), F.zero 8 4 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 8 2 (by decide))
    have h0 : ⟪F.N 0, d1⟫ < 0 := by
      dsimp only [d1]; rw [← F.hN 0 (x 4) (x 2), F.zero 0 2 (by decide), sub_zero]
      exact F.neg 0 4 (by decide)
    exact closeW_k5 F cw_02364_inj cycw_02364 w d1 0
      (hU_of _ d1 (fun t ht => by
        fin_cases t <;> simp at ht <;> exact ⟨fun h' => absurd h' (by decide),
          fun h' => absurd h' (by decide), fun _ => h8, by decide, by decide, by decide⟩))
      (hD_of _ d1 (fun t ht => by
        fin_cases t <;> simp at ht <;> exact ⟨fun _ => h0, fun _ => h7,
          fun h' => absurd h' (by decide), by decide, by decide, by decide⟩))
      (lexClause_of_cl false r (hK _ _) (a := 2) (b := 5) (c := 0) (d := 3)
        rfl rfl rfl rfl h0123.2)
      (lexClause_of_cl false r (hK _ _) (a := 0) (b := 3) (c := 2) (d := 5)
        rfl rfl rfl rfl h0123.1)
      (lexClause_of_cl false r (hK _ _) (a := 2) (b := 4) (c := 0) (d := 3)
        rfl rfl rfl rfl h0124.2)
      (lexClause_of_cl false r (hK _ _) (a := 0) (b := 3) (c := 2) (d := 4)
        rfl rfl rfl rfl h0124.1)
      (lexClause_of_cl false r (hK _ _) (a := 2) (b := 4) (c := 0) (d := 5)
        rfl rfl rfl rfl h0134.2)
      (lexClause_of_cl false r (hK _ _) (a := 0) (b := 5) (c := 2) (d := 4)
        rfl rfl rfl rfl h0134.1)
      (lexClause_of_cl false r (hK _ _) (a := 3) (b := 4) (c := 0) (d := 5)
        rfl rfl rfl rfl h0234.2)
      (lexClause_of_cl false r (hK _ _) (a := 0) (b := 5) (c := 3) (d := 4)
        rfl rfl rfl rfl h0234.1)
      (lexClause_of_cl false r (hK _ _) (a := 3) (b := 4) (c := 2) (d := 5)
        rfl rfl rfl rfl h1234'.2)
      (lexClause_of_cl false r (hK _ _) (a := 2) (b := 5) (c := 3) (d := 4)
        rfl rfl rfl rfl h1234'.1)
  · simp only [okK5, okK4, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨h0123, h0124⟩, h0134⟩, h0234⟩, h1234'⟩
    let d1 : ℝ³ := -d0264
    have h0 : 0 < ⟪F.N 0, d1⟫ := by dsimp only [d1]; rw [inner_neg_right]; exact neg_pos.mpr hd0264.1
    have h7 : ⟪F.N 7, d1⟫ < 0 := by dsimp only [d1]; rw [inner_neg_right]; exact neg_neg_of_pos hd0264.2.1
    have h8 : ⟪F.N 8, d1⟫ < 0 := by dsimp only [d1]; rw [inner_neg_right]; exact neg_neg_of_pos hd0264.2.2
    exact closeW_k5 F cw_01234_inj cycw_01234 w d1 0
      (hU_of _ d1 (fun t ht => by
        fin_cases t <;> simp at ht <;> exact ⟨fun _ => h0, fun h' => absurd h' (by decide),
          fun h' => absurd h' (by decide), by decide, by decide, by decide⟩))
      (hD_of _ d1 (fun t ht => by
        fin_cases t <;> simp at ht <;> exact ⟨fun h' => absurd h' (by decide), fun _ => h7,
          fun _ => h8, by decide, by decide, by decide⟩))
      (lexClause_of_cl false r (hK _ _) (a := 1) (b := 3) (c := 0) (d := 2)
        rfl rfl rfl rfl h0123.2)
      (lexClause_of_cl false r (hK _ _) (a := 0) (b := 2) (c := 1) (d := 3)
        rfl rfl rfl rfl h0123.1)
      (lexClause_of_cl false r (hK _ _) (a := 1) (b := 4) (c := 0) (d := 2)
        rfl rfl rfl rfl h0124.2)
      (lexClause_of_cl false r (hK _ _) (a := 0) (b := 2) (c := 1) (d := 4)
        rfl rfl rfl rfl h0124.1)
      (lexClause_of_cl false r (hK _ _) (a := 1) (b := 4) (c := 0) (d := 3)
        rfl rfl rfl rfl h0134.2)
      (lexClause_of_cl false r (hK _ _) (a := 0) (b := 3) (c := 1) (d := 4)
        rfl rfl rfl rfl h0134.1)
      (lexClause_of_cl false r (hK _ _) (a := 2) (b := 4) (c := 0) (d := 3)
        rfl rfl rfl rfl h0234.2)
      (lexClause_of_cl false r (hK _ _) (a := 0) (b := 3) (c := 2) (d := 4)
        rfl rfl rfl rfl h0234.1)
      (lexClause_of_cl false r (hK _ _) (a := 2) (b := 4) (c := 1) (d := 3)
        rfl rfl rfl rfl h1234'.2)
      (lexClause_of_cl false r (hK _ _) (a := 1) (b := 3) (c := 2) (d := 4)
        rfl rfl rfl rfl h1234'.1)
  · simp only [okK6, okK4, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0123, h0124⟩, h0125⟩, h0134⟩, h0135⟩, h0145⟩,
      h0234⟩, h0235⟩, h0245⟩, h0345⟩, h1234'⟩, h1235⟩, h1245⟩, h1345⟩, h2345⟩
    let d1 : ℝ³ := x 2 - x 4
    have h0 : 0 < ⟪F.N 0, d1⟫ := by
      dsimp only [d1]; rw [← F.hN 0 (x 2) (x 4), F.zero 0 2 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 0 4 (by decide))
    have h7 : 0 < ⟪F.N 7, d1⟫ := by
      dsimp only [d1]; rw [← F.hN 7 (x 2) (x 4), F.zero 7 2 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 7 4 (by decide))
    have h8 : ⟪F.N 8, d1⟫ < 0 := by
      dsimp only [d1]; rw [← F.hN 8 (x 2) (x 4), F.zero 8 4 (by decide), sub_zero]
      exact F.neg 8 2 (by decide)
    exact closeW_k6 F cw_012634_inj cycw_012634 w d1 0
      (hU_of _ d1 (fun t ht => by
        fin_cases t <;> simp at ht <;> exact ⟨fun _ => h0, fun _ => h7,
          fun h' => absurd h' (by decide), by decide, by decide, by decide⟩))
      (hD_of _ d1 (fun t ht => by
        fin_cases t <;> simp at ht <;> exact ⟨fun h' => absurd h' (by decide),
          fun h' => absurd h' (by decide), fun _ => h8, by decide, by decide, by decide⟩))
      (lexClause_of_cl false r (hK _ _) (a := 1) (b := 5) (c := 0) (d := 2)
        rfl rfl rfl rfl h0123.2)
      (lexClause_of_cl false r (hK _ _) (a := 0) (b := 2) (c := 1) (d := 5)
        rfl rfl rfl rfl h0123.1)
      (lexClause_of_cl false r (hK _ _) (a := 1) (b := 3) (c := 0) (d := 2)
        rfl rfl rfl rfl h0124.2)
      (lexClause_of_cl false r (hK _ _) (a := 0) (b := 2) (c := 1) (d := 3)
        rfl rfl rfl rfl h0124.1)
      (lexClause_of_cl false r (hK _ _) (a := 1) (b := 4) (c := 0) (d := 2)
        rfl rfl rfl rfl h0125.2)
      (lexClause_of_cl false r (hK _ _) (a := 0) (b := 2) (c := 1) (d := 4)
        rfl rfl rfl rfl h0125.1)
      (lexClause_of_cl false r (hK _ _) (a := 1) (b := 3) (c := 0) (d := 5)
        rfl rfl rfl rfl h0134.2)
      (lexClause_of_cl false r (hK _ _) (a := 0) (b := 5) (c := 1) (d := 3)
        rfl rfl rfl rfl h0134.1)
      (lexClause_of_cl false r (hK _ _) (a := 1) (b := 4) (c := 0) (d := 5)
        rfl rfl rfl rfl h0135.2)
      (lexClause_of_cl false r (hK _ _) (a := 0) (b := 5) (c := 1) (d := 4)
        rfl rfl rfl rfl h0135.1)
      (lexClause_of_cl false r (hK _ _) (a := 1) (b := 4) (c := 0) (d := 3)
        rfl rfl rfl rfl h0145.2)
      (lexClause_of_cl false r (hK _ _) (a := 0) (b := 3) (c := 1) (d := 4)
        rfl rfl rfl rfl h0145.1)
      (lexClause_of_cl false r (hK _ _) (a := 2) (b := 3) (c := 0) (d := 5)
        rfl rfl rfl rfl h0234.2)
      (lexClause_of_cl false r (hK _ _) (a := 0) (b := 5) (c := 2) (d := 3)
        rfl rfl rfl rfl h0234.1)
      (lexClause_of_cl false r (hK _ _) (a := 2) (b := 4) (c := 0) (d := 5)
        rfl rfl rfl rfl h0235.2)
      (lexClause_of_cl false r (hK _ _) (a := 0) (b := 5) (c := 2) (d := 4)
        rfl rfl rfl rfl h0235.1)
      (lexClause_of_cl false r (hK _ _) (a := 2) (b := 4) (c := 0) (d := 3)
        rfl rfl rfl rfl h0245.2)
      (lexClause_of_cl false r (hK _ _) (a := 0) (b := 3) (c := 2) (d := 4)
        rfl rfl rfl rfl h0245.1)
      (lexClause_of_cl false r (hK _ _) (a := 5) (b := 4) (c := 0) (d := 3)
        rfl rfl rfl rfl h0345.2)
      (lexClause_of_cl false r (hK _ _) (a := 0) (b := 3) (c := 5) (d := 4)
        rfl rfl rfl rfl h0345.1)
      (lexClause_of_cl false r (hK _ _) (a := 2) (b := 3) (c := 1) (d := 5)
        rfl rfl rfl rfl h1234'.2)
      (lexClause_of_cl false r (hK _ _) (a := 1) (b := 5) (c := 2) (d := 3)
        rfl rfl rfl rfl h1234'.1)
      (lexClause_of_cl false r (hK _ _) (a := 2) (b := 4) (c := 1) (d := 5)
        rfl rfl rfl rfl h1235.2)
      (lexClause_of_cl false r (hK _ _) (a := 1) (b := 5) (c := 2) (d := 4)
        rfl rfl rfl rfl h1235.1)
      (lexClause_of_cl false r (hK _ _) (a := 2) (b := 4) (c := 1) (d := 3)
        rfl rfl rfl rfl h1245.2)
      (lexClause_of_cl false r (hK _ _) (a := 1) (b := 3) (c := 2) (d := 4)
        rfl rfl rfl rfl h1245.1)
      (lexClause_of_cl false r (hK _ _) (a := 5) (b := 4) (c := 1) (d := 3)
        rfl rfl rfl rfl h1345.2)
      (lexClause_of_cl false r (hK _ _) (a := 1) (b := 3) (c := 5) (d := 4)
        rfl rfl rfl rfl h1345.1)
      (lexClause_of_cl false r (hK _ _) (a := 5) (b := 4) (c := 2) (d := 3)
        rfl rfl rfl rfl h2345.2)
      (lexClause_of_cl false r (hK _ _) (a := 2) (b := 3) (c := 5) (d := 4)
        rfl rfl rfl rfl h2345.1)

/-! ### (L2) `c3eq1_tie04_sector`: the tie-04 configuration at the lex view `(w, d1, x4 - x2)` -/

theorem c3eq1_tie04_sector {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hc3 : oblX6 x 3 = 1) (h16 : ⟪x 6, x 3 - x 6⟫ ≤ ⟪x 1, x 3 - x 6⟫)
    (h04 : ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫) (h10 : ⟪x 1, x 3 - x 6⟫ ≤ ⟪x 0, x 3 - x 6⟫)
    (h02 : ⟪x 0, x 3 - x 6⟫ ≤ ⟪x 2, x 3 - x 6⟫)
    (d1 : ℝ³) (hN0 : ⟪F.N 0, d1⟫ < 0) (hN8 : 0 < ⟪F.N 8, d1⟫) (h40 : ⟪x 4 - x 0, d1⟫ < 0)
    (h7 : 0 < ⟪F.N 7, d1⟫ ∨ ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫) :
    Minimality.Gen.LexAny F := by
  classical
  have T := type24OfFac F
  have hfac := w63_facings_c3eq1 F hc3
  have hnc := no_cones F hC hc3
  let w : ℝ³ := x 3 - x 6
  let d2 : ℝ³ := x 4 - x 2
  obtain ⟨r, hlt⟩ := rank_exists (fun i => ⟪x (vW6 i), w⟫)
  have hle : ∀ i j : Fin 6, (r i).1 ≤ (r j).1 ↔ ⟪x (vW6 i), w⟫ ≤ ⟪x (vW6 j), w⟫ := by
    intro i j; rw [← not_lt, ← not_lt, hlt]
  have hpre : pre2 r := by
    refine ⟨(hlt 5 3).2 ?_, (hle 5 1).2 h16, ?_, ?_⟩
    · have hz36 : 0 < ⟪x 3 - x 6, w⟫ :=
        real_inner_self_pos.mpr (sub_ne_zero.mpr fun h => absurd (T.inj h) (by decide))
      show ⟪x 6, w⟫ < ⟪x 3, w⟫
      rw [← sub_pos, ← inner_sub_left]; exact hz36
    · rintro (⟨a, b⟩ | ⟨a, b, c, d⟩ | ⟨a, b⟩ | ⟨a, b, c⟩)
      · exact hnc (Or.inl ⟨(hle 0 1).1 a, (hle 2 1).1 b⟩)
      · exact hnc (Or.inr (Or.inl ⟨(hle 0 2).1 a, (hlt 0 4).1 b, (hle 3 2).1 c, (hle 3 4).1 d⟩))
      · exact hnc (Or.inr (Or.inr (Or.inl ⟨(hle 2 5).1 a, (hle 4 5).1 b, h16⟩)))
      · exact hnc (Or.inr (Or.inr (Or.inr ⟨(hle 0 1).1 a, (hle 0 4).1 b, (hle 3 0).1 c⟩)))
    · exact ⟨le_antisymm ((hle 0 4).2 h04.le) ((hle 4 0).2 h04.ge), (hle 1 0).2 h10,
        (hle 0 2).2 h02⟩
  have hK : ∀ i j : Fin 6, ltK true r i j = true →
      LexLt3 (⟪x (vW6 i), w⟫, ⟪x (vW6 i), d1⟫, ⟪x (vW6 i), d2⟫)
        (⟪x (vW6 j), w⟫, ⟪x (vW6 j), d1⟫, ⟪x (vW6 j), d2⟫) := by
    intro i j h
    simp only [ltK, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, Bool.true_and] at h
    rcases h with h | ⟨hi, hj⟩
    · exact Or.inl (sub_pos.2 ((hlt i j).1 h))
    · have hi' : i = 4 := Fin.ext hi
      have hj' : j = 0 := Fin.ext hj
      subst hi' hj'
      refine Or.inr ⟨?_, Or.inl ?_⟩
      · change ⟪x 0, w⟫ - ⟪x 4, w⟫ = 0
        rw [h04]; ring
      · change 0 < ⟪x 0, d1⟫ - ⟪x 4, d1⟫
        rw [inner_sub_left] at h40; linarith
  have hfin := cells2_of r hpre
  unfold cells2 at hfin
  rw [Bool.and_eq_true] at hfin
  obtain ⟨h0264, h5⟩ := hfin
  by_cases h7p : 0 < ⟪F.N 7, d1⟫
  · simp only [okK4, Bool.and_eq_true] at h0264
    exact closeW_k4 F cw_0264_inj cycw_0264 w d1 d2
      (fun t ht => by
        fin_cases t <;> simp at ht
        · exact Or.inl hfac.2.2.1
        · exact Or.inl hfac.2.2.2.1
        · exact Or.inl hfac.2.2.2.2.2.2.1
        · exact Or.inr ⟨hfac.2.2.2.2.2.2.2.1, Or.inl h7p⟩
        · exact Or.inr ⟨hfac.2.2.2.2.2.2.2.2, Or.inl hN8⟩)
      (fun t ht => by
        fin_cases t <;> simp at ht
        · exact Or.inr ⟨neg_eq_zero.mpr hfac.1, Or.inl (neg_pos.mpr hN0)⟩
        · exact Or.inl (neg_pos.mpr hfac.2.1)
        · exact Or.inl (neg_pos.mpr hfac.2.2.2.2.1)
        · exact Or.inl (neg_pos.mpr hfac.2.2.2.2.2.1))
      (lexClause_of_cl true r hK (a := 2) (b := 4) (c := 0) (d := 5) rfl rfl rfl rfl h0264.2)
      (lexClause_of_cl true r hK (a := 0) (b := 5) (c := 2) (d := 4) rfl rfl rfl rfl h0264.1)
  · have hz02 := h7.resolve_left h7p
    have hr02 : Nat.blt (r 0).1 (r 2).1 = true := by rw [Nat.blt_eq]; exact (hlt 0 2).2 hz02
    rw [hr02] at h5
    simp only [Bool.not_true, Bool.false_or, okK5, okK4, Bool.and_eq_true] at h5
    rcases h5 with ⟨⟨⟨⟨h0123, h0124⟩, h0134⟩, h0234⟩, h1234'⟩
    have h7d2 : ⟪F.N 7, d2⟫ < 0 := by
      dsimp only [d2]; rw [← F.hN 7 (x 4) (x 2), F.zero 7 2 (by decide), sub_zero]
      exact F.neg 7 4 (by decide)
    have h7n : LexPos3 (-⟪F.N 7, w⟫) (-⟪F.N 7, d1⟫) (-⟪F.N 7, d2⟫) := by
      push Not at h7p
      rcases h7p.lt_or_eq with h | h
      · exact Or.inr ⟨neg_eq_zero.mpr hfac.2.2.2.2.2.2.2.1, Or.inl (neg_pos.mpr h)⟩
      · exact Or.inr ⟨neg_eq_zero.mpr hfac.2.2.2.2.2.2.2.1,
          Or.inr ⟨neg_eq_zero.mpr h, neg_pos.mpr h7d2⟩⟩
    exact closeW_k5 F cw_02364_inj cycw_02364 w d1 d2
      (fun t ht => by
        fin_cases t <;> simp at ht
        · exact Or.inl hfac.2.2.1
        · exact Or.inl hfac.2.2.2.1
        · exact Or.inl hfac.2.2.2.2.2.2.1
        · exact Or.inr ⟨hfac.2.2.2.2.2.2.2.2, Or.inl hN8⟩)
      (fun t ht => by
        fin_cases t <;> simp at ht
        · exact Or.inr ⟨neg_eq_zero.mpr hfac.1, Or.inl (neg_pos.mpr hN0)⟩
        · exact Or.inl (neg_pos.mpr hfac.2.1)
        · exact Or.inl (neg_pos.mpr hfac.2.2.2.2.1)
        · exact Or.inl (neg_pos.mpr hfac.2.2.2.2.2.1)
        · exact h7n)
      (lexClause_of_cl true r hK (a := 2) (b := 5) (c := 0) (d := 3)
        rfl rfl rfl rfl h0123.2)
      (lexClause_of_cl true r hK (a := 0) (b := 3) (c := 2) (d := 5)
        rfl rfl rfl rfl h0123.1)
      (lexClause_of_cl true r hK (a := 2) (b := 4) (c := 0) (d := 3)
        rfl rfl rfl rfl h0124.2)
      (lexClause_of_cl true r hK (a := 0) (b := 3) (c := 2) (d := 4)
        rfl rfl rfl rfl h0124.1)
      (lexClause_of_cl true r hK (a := 2) (b := 4) (c := 0) (d := 5)
        rfl rfl rfl rfl h0134.2)
      (lexClause_of_cl true r hK (a := 0) (b := 5) (c := 2) (d := 4)
        rfl rfl rfl rfl h0134.1)
      (lexClause_of_cl true r hK (a := 3) (b := 4) (c := 0) (d := 5)
        rfl rfl rfl rfl h0234.2)
      (lexClause_of_cl true r hK (a := 0) (b := 5) (c := 3) (d := 4)
        rfl rfl rfl rfl h0234.1)
      (lexClause_of_cl true r hK (a := 3) (b := 4) (c := 2) (d := 5)
        rfl rfl rfl rfl h1234'.2)
      (lexClause_of_cl true r hK (a := 2) (b := 5) (c := 3) (d := 4)
        rfl rfl rfl rfl h1234'.1)

/-- Easy half of the 2-D Farkas companion: a cone representation
`x4 - x0 = al (-N0) + be N8` (`al, be ≥ 0`) leaves no sector `d1`. -/
theorem no_sector_of_cone {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (al be : ℝ)
    (hal : 0 ≤ al) (hbe : 0 ≤ be) (h : x 4 - x 0 = al • (-F.N 0) + be • F.N 8) :
    ¬ ∃ d1 : ℝ³, ⟪F.N 0, d1⟫ < 0 ∧ 0 < ⟪F.N 8, d1⟫ ∧ ⟪x 4 - x 0, d1⟫ < 0 := by
  rintro ⟨d1, h0, h8, h40⟩
  rw [h, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_neg_left] at h40
  nlinarith [mul_nonneg hal (neg_nonneg.2 h0.le), mul_nonneg hbe h8.le]

/-! ### (4) Reductions of the `w63` tie Prop -/

/-- `TailFacetTieW63Open` restricted to the tie-04 configuration with no closing sector `d1`. -/
def TailFacetTieW63Open' : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    Minimality.T24.Corner.CoreRestDomain x F s t → Minimality.TailSplit.Tail x →
    ⟪F.N 0, x 3 - x 6⟫ = 0 →
    ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫ → ⟪x 1, x 3 - x 6⟫ ≤ ⟪x 0, x 3 - x 6⟫ →
    ⟪x 0, x 3 - x 6⟫ ≤ ⟪x 2, x 3 - x 6⟫ →
    (¬ ∃ d1 : ℝ³, ⟪F.N 0, d1⟫ < 0 ∧ 0 < ⟪F.N 8, d1⟫ ∧ ⟪x 4 - x 0, d1⟫ < 0 ∧
        (0 < ⟪F.N 7, d1⟫ ∨ ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫)) →
      IsRupert (univ.image x)

/-- The facet tie Prop without any depth-tie hypothesis follows from the tie-04 residue. -/
theorem tailFacetTie_of' (h : TailFacetTieW63Open') : Minimality.TailAssembly.TailFacetTieOpen := by
  intro x F s t hdom hT h0
  have hH := hdom.2.1
  have hnl : ¬ Gen.LexAny F := hH.1.2.2.2.1
  have hC : CbarIn x := hH.1.1
  have hc3 := Minimality.TailTies.obl_eq_one_of_N0 F h0
  have h16 := h16_of_ob1 F hdom.1 hc3
  by_cases ht : ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫ ∧ ⟪x 1, x 3 - x 6⟫ ≤ ⟪x 0, x 3 - x 6⟫ ∧
      ⟪x 0, x 3 - x 6⟫ ≤ ⟪x 2, x 3 - x 6⟫
  · by_cases hd : ∃ d1 : ℝ³, ⟪F.N 0, d1⟫ < 0 ∧ 0 < ⟪F.N 8, d1⟫ ∧ ⟪x 4 - x 0, d1⟫ < 0 ∧
        (0 < ⟪F.N 7, d1⟫ ∨ ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫)
    · obtain ⟨d1, a, b, c, e⟩ := hd
      exact absurd (c3eq1_tie04_sector F hC hc3 h16 ht.1 ht.2.1 ht.2.2 d1 a b c e) hnl
    · exact h x F s t hdom hT h0 ht.1 ht.2.1 ht.2.2 hd
  · exact absurd (c3eq1_closed_weak F hC hc3 h16 ht) hnl

theorem W63Open_of (h : TailFacetTieW63Open') : Minimality.TailTies.TailFacetTieW63Open :=
  fun x F s t hdom hT h0 _ => tailFacetTie_of' h x F s t hdom hT h0

end Minimality.TailFacetTieWeak
