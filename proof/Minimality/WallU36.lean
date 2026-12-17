module

public import Minimality.Tie236
public import Minimality.U36

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.H24K.SAT
  Minimality.T24.Kenobi Minimality.Split Minimality.B17 Minimality.TailK2Close Minimality.T24.Corner

namespace Minimality.WallU36

variable {x : Fin 7 → ℝ³}

/-! ## (1) the strengthened closer -/

theorem robUni5_rev {z : ZMod 5 → ℝ} (h10 : z 1 < z 0) (h23 : z 2 < z 3) (h04 : z 0 < z 4) :
    RobUni z := by
  obtain ⟨a01, a02, a03, a04, a11, a12, a13, a14, a21, a22, a23, a24, a31, a32, a33, a34,
    a41, a42, a43, a44⟩ := C2Up025.zmod5_add_tab
  intro B b c d hb hbc hcd hd
  have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by revert B; decide
  have hbcd : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 4) ∨ (b = 1 ∧ c = 3 ∧ d = 4) ∨
      (b = 2 ∧ c = 3 ∧ d = 4) := by omega
  rintro ⟨h1, h2, h3, h4⟩
  rcases hbcd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases hB with rfl | rfl | rfl | rfl | rfl <;>
  simp only [Nat.cast_one, Nat.cast_ofNat, a01, a02, a03, a04, a11, a12, a13, a14, a21, a22, a23,
    a24, a31, a32, a33, a34, a41, a42, a43, a44] at h1 h2 h3 h4 <;>
  linarith

/-- **u36_strong**: on the rim `1-0-5-3-6` at `b = x3 - x2` (tilt `x0 - x2`), `z0 < z1`, `z5 < z3`, `z1 < z6`
give `LexAny` (no sign assumption on `z5 - z0`). -/
theorem u36_strong (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 ≤ 1)
    (h01 : ⟪x 0, x 3 - x 2⟫ < ⟪x 1, x 3 - x 2⟫) (h53 : ⟪x 5, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫)
    (h16 : ⟪x 1, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫) : Gen.LexAny F := by
  refine VVFree.lexAny_of_lexView F (by norm_num : 4 ≤ 5) U36.c10536_inj U36.c10536_cyc (x 3 - x 2)
    (x 0 - x 2) 0 ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact U36.n1_lex F hq
    · exact Or.inl (U36.n3_pos F)
    · exact Or.inl (U36.n8_pos F)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 (U36.n0_neg F))
    · exact Or.inl (neg_pos.2 (U36.n2_neg F))
    · exact Or.inl (neg_pos.2 (U36.n5_neg F))
    · exact U36.nEdge_lex F 6 (by decide) (by decide) (by decide)
    · exact U36.nEdge_lex F 7 (by decide) (by decide) (by decide)
  · exact robUni5_rev h01 h53 h16

/-- Tie variant: `z0 = z1 < z5` (then the original path closer applies). -/
theorem u36_tie (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 ≤ 1)
    (h15 : ⟪x 1, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫ ∨ ⟪x 0, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫)
    (h53 : ⟪x 5, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫)
    (h16 : ⟪x 1, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫) (h01 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 1, x 3 - x 2⟫) :
    Gen.LexAny F := by
  rcases h01.lt_or_eq with h | h
  · exact u36_strong F hq h h53 h16
  · rcases h15 with h5 | h5
    · exact U36.e23_lexAny F hq (by linarith) h53 h16
    · exact U36.e23_lexAny F hq h5 h53 h16

/-! ## (2) depth rows on the wall -/

theorem z6u_core {g Y j k p q r w : ℝ} (hY : 0 < Y) (hj : 0 ≤ j) (hk : 0 ≤ k) (hp : 0 < p)
    (hq : q ≤ 1) (hw : w * p = q + r - 1) (hcs : j ^ 2 < g * Y) (hrow : 0 ≤ -g + w * Y + (w - 1) * j) :
    0 < r * Y - p * j + (1 - q) * k := by
  have h1 : 0 < w * Y - j := by
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hY.le hrow, mul_nonneg (add_nonneg hY.le hj) (sub_nonneg.2 hn)]
  have hr : r = p * w + 1 - q := by linarith
  have : r * Y - p * j + (1 - q) * k = p * (w * Y - j) + (1 - q) * (Y + k) := by rw [hr]; ring
  rw [this]
  have := mul_pos hp h1
  nlinarith [mul_nonneg (sub_nonneg.2 hq) (add_nonneg hY.le hk)]

/-- (18) of Astra A27 sec. 4: `z6(u) > 0` at `u = x3 - x2` (z relative to `x1`), from the fourth hole row,
`q ≤ 1` and `OB1`. -/
theorem z6u_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) (hq : oblX2 x 3 ≤ 1) :
    0 < ⟪x 6 - x 1, x 3 - x 2⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (by decide)
  have hw : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  have hrep := Minimality.Cell2LC.hrep x F 3
  have e : ⟪x 6 - x 1, x 3 - x 2⟫ = oblX0 x 3 * ⟪x 6 - x 1, x 0 - x 1⟫ +
      (oblX2 x 3 - 1) * ⟪x 6 - x 1, x 2 - x 1⟫ + oblX6 x 3 * ⟪x 6 - x 1, x 6 - x 1⟫ := by
    have : x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
    rw [this, hrep]
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
    ring
  have ca : ⟪x 6 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have cb : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram]
  have g22 : Gm x 2 2 = ⟪x 6 - x 1, x 6 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram]
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram]
  have hrow := hR.2.2.1
  rw [g00, g22, g02] at hrow
  have hY : 0 < Gm x 2 2 := by
    have := LC126Red.gm_quad F 0 0 1 (by simp)
    simpa using this
  have hg : 0 < Gm x 0 0 := by
    have := LC126Red.gm_quad F 1 0 0 (by simp)
    simpa using this
  have hcs : 0 < Gm x 2 2 * (Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2) := by
    have := LC126Red.gm_quad F (Gm x 2 2) 0 (-Gm x 0 2) (by
      intro h; exact hY.ne' h.1)
    nlinarith
  have hcs' : Gm x 0 2 ^ 2 < Gm x 0 0 * Gm x 2 2 := by
    have := (pos_iff_pos_of_mul_pos hcs).1 hY
    linarith
  rw [g00, g22, g02] at hcs'
  rw [g00] at hg
  rw [g22] at hY
  rw [e, ca, cb]
  have := z6u_core (g := ⟪x 0 - x 1, x 0 - x 1⟫) (Y := ⟪x 6 - x 1, x 6 - x 1⟫) (j := -⟪x 0 - x 1, x 6 - x 1⟫)
    (k := -⟪x 2 - x 1, x 6 - x 1⟫) (p := oblX0 x 3) (q := oblX2 x 3) (r := oblX6 x 3) (w := omega3 x)
    hY (by linarith [hO.2.1]) (by linarith [hO.2.2]) hp hq hw
    (by nlinarith) (by linarith)
  nlinarith

/-- (23) of Astra A27 in vector form (with the corrected sign).  At `u = x3 - x2`, `V = Vv x = λ E - u`,
`E = x6 - x2`: if `x2` is strictly above `x0` at `V` (`P < H`), then
`z0(u) < λ <E, x0 - x2>` (z relative to `x1`).  Astra's (23) needs `<E, x0 - x2> ≤ 0`, whereas the wall
residue after `wallC_close` has `<E, x0 - x2> ≥ 0`. -/
theorem z0u_lt (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) (hq : oblX2 x 3 ≤ 1)
    (hPO : ⟪x 2, Tie236.Vv x⟫ < ⟪x 0, Tie236.Vv x⟫) :
    ⟪x 0 - x 1, x 3 - x 2⟫ < footLam (x 2) (x 6) (x 3) * ⟪x 6 - x 2, x 0 - x 2⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (by decide)
  obtain ⟨c1, c2⟩ := U36g.lam_bounds F hO hR
  have hV : Tie236.Vv x = footLam (x 2) (x 6) (x 3) • (x 6 - x 2) - (x 3 - x 2) := by
    unfold Tie236.Vv; rw [footVec_eq]
    have : x 2 - x 6 = -(x 6 - x 2) := by abel
    rw [this, smul_neg]
    have : x 2 - x 3 = -(x 3 - x 2) := by abel
    rw [this]; abel
  have hrep := Minimality.Cell2LC.hrep x F 3
  have z2 : ⟪x 2 - x 1, x 3 - x 2⟫ ≤ 0 := by
    have : x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
    rw [this, hrep]
    have h01'' := hO.1
    set a := x 0 - x 1
    set b := x 2 - x 1
    set c := x 6 - x 1
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
    have h01 : ⟪x 2 - x 1, x 0 - x 1⟫ ≤ 0 := by rw [real_inner_comm]; exact hO.1
    have h12 := hO.2.2
    have hX := (real_inner_self_nonneg (x := x 2 - x 1))
    have hr : 0 < oblX6 x 3 := by linarith [c1, c2, hq]
    nlinarith [mul_nonneg hp.le (neg_nonneg.2 h01), mul_nonneg hr.le (neg_nonneg.2 h12),
      mul_nonneg (sub_nonneg.2 hq) hX]
  have e : ⟪x 0 - x 1, x 3 - x 2⟫ = ⟪x 0 - x 2, x 3 - x 2⟫ + ⟪x 2 - x 1, x 3 - x 2⟫ := by
    rw [← inner_add_left]; congr 1; abel
  have e2 : ⟪x 0 - x 2, x 3 - x 2⟫ = footLam (x 2) (x 6) (x 3) * ⟪x 6 - x 2, x 0 - x 2⟫ -
      (⟪x 0, Tie236.Vv x⟫ - ⟪x 2, Tie236.Vv x⟫) := by
    have : x 3 - x 2 = footLam (x 2) (x 6) (x 3) • (x 6 - x 2) - Tie236.Vv x := by rw [hV]; abel
    rw [this, inner_sub_right, real_inner_smul_right, inner_sub_left, real_inner_comm (x 0 - x 2)]
    simp only [inner_sub_left]
  linarith

/-- On the slice `<E, x0 - x2> ≤ 0` with `x2` strictly above `x0`: `z0(u) < 0`. -/
theorem z0u_neg (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) (hq : oblX2 x 3 ≤ 1)
    (hPO : ⟪x 2, Tie236.Vv x⟫ < ⟪x 0, Tie236.Vv x⟫) (hc : ⟪x 6 - x 2, x 0 - x 2⟫ ≤ 0) :
    ⟪x 0 - x 1, x 3 - x 2⟫ < 0 := by
  obtain ⟨c1, -⟩ := U36g.lam_bounds F hO hR
  have := z0u_lt F hO hR hq hPO
  nlinarith [mul_nonneg (show 0 ≤ footLam (x 2) (x 6) (x 3) by linarith) (neg_nonneg.2 hc)]

/-! ## (3) the narrowed residue -/

/-- `WallN2Rest` with the extra hypothesis `z3(u) <= z5(u)` (Astra (24)) or `z0(u) >= z1(u)` (the sign claim (23),
which does not follow, see `z0u_lt`), at `u = x3 - x2`. -/
def WallN2Rest' : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t → Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 →
    ¬ U36g.Residue236 F → ⟪F.N 2, Tie236.Vv x⟫ = 0 → 0 ≤ ⟪F.N 4, Tie236.Vv x⟫ →
    ¬ (LL x (Tie236.Vv x) (x 6 - x 2) (-F.N 7) 0 2 ∨ LL x (Tie236.Vv x) (x 6 - x 2) (-F.N 7) 6 4 ∨
      LL x (Tie236.Vv x) (x 6 - x 2) (-F.N 7) 0 4) →
    ¬ (⟪x 2, Tie236.Vv x⟫ < ⟪x 0, Tie236.Vv x⟫ ∧ ⟪x 6 - x 2, x 0 - x 2⟫ < 0) →
    (⟪x 3, x 3 - x 2⟫ ≤ ⟪x 5, x 3 - x 2⟫ ∨ 0 ≤ ⟪x 0 - x 1, x 3 - x 2⟫) → False

theorem wallN2Rest_of (h : WallN2Rest') : Tie236.WallN2Rest := by
  intro x F s t hCR hq hr hR h2 h4 hh hc
  have hO : OB1 x := hCR.1
  have hLx : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have hHR := Wire60.holeRows_of_qr hCR hq hr
  have hq' : oblX2 x 3 ≤ 1 := by rw [← Wire60.yq F]; exact hq
  by_cases hX : ⟪x 3, x 3 - x 2⟫ ≤ ⟪x 5, x 3 - x 2⟫ ∨ 0 ≤ ⟪x 0 - x 1, x 3 - x 2⟫
  · exact h x F s t hCR hq hr hR h2 h4 hh hc hX
  · push Not at hX
    have h6 := z6u_pos F hO hHR hq'
    refine hLx (u36_strong F hq' ?_ hX.1 ?_)
    · have : ⟪x 0, x 3 - x 2⟫ - ⟪x 1, x 3 - x 2⟫ = ⟪x 0 - x 1, x 3 - x 2⟫ := by rw [inner_sub_left]
      linarith [hX.2]
    · have : ⟪x 6, x 3 - x 2⟫ - ⟪x 1, x 3 - x 2⟫ = ⟪x 6 - x 1, x 3 - x 2⟫ := by rw [inner_sub_left]
      linarith

end Minimality.WallU36
