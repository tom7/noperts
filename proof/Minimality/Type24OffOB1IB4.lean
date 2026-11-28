module

public import Minimality.Type24OffOB1IB3

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the B2C clause (i) is closed by the `B2CF` view; the whole B2CLet piece is empty (job IMPB4)

nopert229 notes/RESMAP-OFFOB1.md section "IMPB4".  The view `(x 3 - x 4, x 6 - x 4, x 2 - x 6)` (named lemma
**"B2CF"**) sees only `235`, `236` up, rim `2 5 3 6` (the boundary of the two triangles on the edge `2 3`):

* `235`, `236` up, `046` down at level 1, `0345` down at level 2, `346` down at level 3 (membership);
* `012`, `016`, `025` down at level 1 (`ib3_nE`, needs `s > 1`, `t > 0`), `126` down at level 1
  (`((s - 1)(a4 - 1) + t (a5 - 1)) f5(x 0) < 0`, needs `a4, a5 ≥ 1` off the double wall);
* rim: a 4-cycle is robustly unimodal as soon as one of the vertices `2, 3` is lex-below one of `5, 6`.

So **`lexAny_of_b2cF_gen`** needs no tie and no branch letter at all.  On `T234BrJ` (`h2 = h5 = h6` along
`x 3 - x 4`) the double wall is impossible (`ib4_not_dw`: `b1` with `c3 = s c4 + t c5` and `s > 1`), and `2 <lex 6`
is the acute angle `2 6 4` (`lexAny_of_b2cF`); by `b2c_angle6` that angle is `t234C < |x 2 - x 6|²`
(`lexAny_of_b2cC`).  This covers clause (ii) (`t234C < 0`, IMPB3's `lexAny_of_b2cE` is a special case), (i)(c)
(`t234C = 0`) and (i)(a) (`X6 = 0`, `h4 = h5`: the angle at `4` is right, `b2c_ia_angle`).  So `B2CLet4` is empty
off the lex cells (`b2cLet4_lex`), and on the whole branch `T234BrJ` only the non-acute angle `2 6 4` (with `5` not
below `2` at level 2) is left (`B2CJRes`).  `Q45ResWR24`, **`OpenSpecialR24`** (`openSpecialR24_iff_R21`), chains
`_R24`.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IB4
open Minimality.LexCell

/-- The rim `2 5 3 6` of the `B2CF` view (`235 236` up, the other seven down). -/
def rimB4 : ZMod 4 → Fin 7 := ![2, 5, 3, 6]
def UB4 : Finset (Fin 9) := {6, 7}
def DnB4 : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 8}

/-- The levels of the `B2CF` view `(x 3 - x 4, x 6 - x 4, x 2 - x 6)`. -/
def levB4 : Fin 3 → ViewGen.Lev := ![.pair 3 4, .pair 6 4, .pair 2 6]

/-- Lex depth triple of a vertex in the `B2CF` view. -/
noncomputable def zB4 (x : Fin 7 → ℝ³) (v : Fin 7) : ℝ × ℝ × ℝ :=
  (⟪x v, x 3 - x 4⟫, ⟪x v, x 6 - x 4⟫, ⟪x v, x 2 - x 6⟫)

/-- `c3 = s c4 + t c5` (the `012` coordinate `oblX6` along the quad decomposition; `0 ∈ 012`). -/
theorem ib4_c3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
  have ev : ∀ v : Fin 7, F.f 0 (x v) = oblX6 x v * F.f 0 (x 6) := by
    intro v
    have e := M4.fac_eval F 0 v
    rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e
    linarith
  have h := congrArg (fun w => ⟪F.N 0, w⟫) hd
  simp only [inner_add_right, real_inner_smul_right] at h
  rw [F.inner_sub 0 3 0, F.inner_sub 0 4 0, F.inner_sub 0 5 0, F.zero 0 0 (by decide), ev 3, ev 4, ev 5] at h
  have h6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have : F.f 0 (x 6) * (oblX6 x 3 - (s * oblX6 x 4 + t * oblX6 x 5)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 h6.ne
  · linarith

/-- **No double wall on the B2 branch**: `b1 = a4 c3 - a3 c4 < 0` with `a3 = a4 = a5 = 1` reads `c3 < c4`, but
`c3 = s c4 + t c5 > c4` for `s > 1`, `t > 0` (`c4, c5 > 0`). -/
theorem ib4_not_dw (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 1 < s) (ht : 0 < t) (hb1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) :
    ¬ (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1) := by
  rintro ⟨hw4, hw5⟩
  have T := M4.type24OfFac F
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have ha3 := obl3_a F hd
  rw [hw4, hw5] at ha3
  rw [ib4_c3 F hd, hw4, ha3] at hb1
  nlinarith [mul_pos (sub_pos.2 hs) hc4, mul_pos ht hc5]

/-- **The `B2CF` view is a lex cell** (named lemma "B2CF", general form): with `x 3 - x 0 = s e4 + t e5`, `s > 1`,
`t > 0`, `a4, a5 ≥ 1` off the double wall, the view `(x 3 - x 4, x 6 - x 4, x 2 - x 6)` has `235 236` up and the
other seven facets down; its rim `2 5 3 6` is robustly unimodal iff one of `2, 3` is lex-below one of `5, 6`. -/
theorem lexAny_of_b2cF_gen (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 1 < s) (ht : 0 < t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hw : ¬ (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1))
    (hR : LexLt3 (zB4 x 2) (zB4 x 6) ∨ LexLt3 (zB4 x 2) (zB4 x 5) ∨ LexLt3 (zB4 x 3) (zB4 x 5) ∨
      LexLt3 (zB4 x 3) (zB4 x 6))
    (hR' : LexLt3 (zB4 x 5) (zB4 x 3) ∨ LexLt3 (zB4 x 6) (zB4 x 3) ∨ LexLt3 (zB4 x 5) (zB4 x 2) ∨
      LexLt3 (zB4 x 6) (zB4 x 2)) : Gen.LexAny F := by
  have n0 : ⟪F.N 0, x 3 - x 4⟫ < 0 := by
    rw [ib3_nE F hd 0 (by decide)]
    nlinarith [mul_pos (sub_pos.2 hs) (neg_pos.2 (F.neg 0 4 (by decide))),
      mul_pos ht (neg_pos.2 (F.neg 0 5 (by decide)))]
  have n1 : ⟪F.N 1, x 3 - x 4⟫ < 0 := by
    rw [ib3_nE F hd 1 (by decide)]
    nlinarith [mul_pos (sub_pos.2 hs) (neg_pos.2 (F.neg 1 4 (by decide))),
      mul_pos ht (neg_pos.2 (F.neg 1 5 (by decide)))]
  have n2 : ⟪F.N 2, x 3 - x 4⟫ < 0 := by
    rw [ib3_nE F hd 2 (by decide), F.zero 2 5 (by decide)]
    nlinarith [mul_pos (sub_pos.2 hs) (neg_pos.2 (F.neg 2 4 (by decide)))]
  have n5 : ⟪F.N 5, x 3 - x 4⟫ < 0 := by
    have h3 := congrArg (fun v => ⟪F.N 5, v⟫) hd
    simp only [inner_add_right, real_inner_smul_right] at h3
    rw [F.inner_sub 5 3 0, F.inner_sub 5 4 0, F.inner_sub 5 5 0, bs_f5_obl F 4, bs_f5_obl F 5] at h3
    have e : ⟪F.N 5, x 3 - x 4⟫ = ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) * F.f 5 (x 0) := by
      rw [F.inner_sub 5 3 4, bs_f5_obl F 4]; linear_combination h3
    have hf0 := F.neg 5 0 (by decide)
    have hk : 0 < (s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by
      rcases h4.lt_or_eq with h4' | h4'
      · nlinarith [mul_pos (sub_pos.2 hs) (sub_pos.2 h4'), mul_nonneg ht.le (sub_nonneg.2 h5)]
      · rcases h5.lt_or_eq with h5' | h5'
        · nlinarith [mul_pos ht (sub_pos.2 h5'), mul_nonneg (sub_pos.2 hs).le (sub_nonneg.2 h4)]
        · exact absurd ⟨h4'.symm, h5'.symm⟩ hw
    rw [e]; nlinarith
  exact ViewGen.lexAny_of_view F levB4 ![0, 0, 0] rimB4 UB4 DnB4
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (5, 0, .neg)] ⟨n0, n1, n2, n5⟩
    [] trivial [] trivial [[(2, 6), (2, 5), (3, 5), (3, 6)], [(5, 3), (6, 3), (5, 2), (6, 2)]] ⟨hR, hR'⟩
    (by decide)

/-- Negative controls: without either rim clause, or without the `126` fact, the check fails. -/
example : ViewGen.viewOK levB4 rimB4 UB4 DnB4 [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (5, 0, .neg)] [] []
    [[(5, 3), (6, 3), (5, 2), (6, 2)]] = false := by decide
example : ViewGen.viewOK levB4 rimB4 UB4 DnB4 [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (5, 0, .neg)] [] []
    [[(2, 6), (2, 5), (3, 5), (3, 6)]] = false := by decide
example : ViewGen.viewOK levB4 rimB4 UB4 DnB4 [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg)] [] []
    [[(2, 6), (2, 5), (3, 5), (3, 6)], [(5, 3), (6, 3), (5, 2), (6, 2)]] = false := by decide

/-- **`B2CF` on the B2 branch**: on `T234BrJ` with `a4, a5 ≥ 1` the view is a lex cell as soon as the angle `2 6 4`
is acute or `5` lies below `2` at level 2. -/
theorem lexAny_of_b2cF (F : S0xFac 9 s0x_S24 x) (hB : T234BrJ F) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hA : 0 < ⟪x 2 - x 6, x 4 - x 6⟫ ∨ ⟪x 2 - x 5, x 6 - x 4⟫ < 0) : Gen.LexAny F := by
  obtain ⟨htau, -, -⟩ := t234_tau_eqs F hB
  obtain ⟨⟨s, t, hs, ht, hd, hb1, h25, -⟩, h56, -⟩ := hB
  refine lexAny_of_b2cF_gen F hd hs ht h4 h5 (ib4_not_dw F hd hs ht hb1) ?_ (Or.inl (Or.inl ?_))
  swap
  · simp only [zB4]
    have e : ⟪x 5 - x 3, x 4 - x 3⟫ = ⟪x 3, x 3 - x 4⟫ - ⟪x 5, x 3 - x 4⟫ := by
      rw [← neg_sub (x 3) (x 4), inner_neg_right, inner_sub_left]; ring
    linarith
  rcases hA with hA | hA
  · left
    right; refine ⟨by simp only [zB4]; rw [h25, h56, sub_self], Or.inl ?_⟩
    simp only [zB4]
    have e : ⟪x 2 - x 6, x 4 - x 6⟫ = ⟪x 6, x 6 - x 4⟫ - ⟪x 2, x 6 - x 4⟫ := by
      rw [← neg_sub (x 6) (x 4), inner_neg_right, inner_sub_left]; ring
    linarith
  · right; left
    right; refine ⟨by simp only [zB4]; rw [h25, sub_self], Or.inl ?_⟩
    simp only [zB4]
    rw [inner_sub_left] at hA
    linarith

/-- The angle `2 6 4` on the tie `h2 = h6`: `⟪x2 - x6, x4 - x6⟫ = |x2 - x6|² - t234C`. -/
theorem b2c_angle6 (h26 : ⟪x 2, x 3 - x 4⟫ = ⟪x 6, x 3 - x 4⟫) :
    ⟪x 2 - x 6, x 4 - x 6⟫ = ⟪x 2 - x 6, x 2 - x 6⟫ - t234C x := by
  have e1 : ⟪x 2 - x 6, x 3 - x 4⟫ = 0 := by rw [inner_sub_left, h26, sub_self]
  have e2 : x 4 - x 6 = (x 2 - x 6) - (x 2 - x 3) - (x 3 - x 4) := by abel
  rw [e2, inner_sub_right, inner_sub_right, e1, t234C, real_inner_comm (x 2 - x 3)]; ring

/-- **`B2CF` closes `t234C < |x 2 - x 6|²` on the branch** (clause (ii) and (i)(c) included). -/
theorem lexAny_of_b2cC (F : S0xFac 9 s0x_S24 x) (hB : T234BrJ F) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hC : t234C x < ⟪x 2 - x 6, x 2 - x 6⟫) : Gen.LexAny F := by
  have h26 : ⟪x 2, x 3 - x 4⟫ = ⟪x 6, x 3 - x 4⟫ := by
    obtain ⟨⟨-, -, -, -, -, -, h25, -⟩, h56, -⟩ := hB; exact h25.trans h56
  exact lexAny_of_b2cF F hB h4 h5 (Or.inl (by rw [b2c_angle6 h26]; linarith))

/-- **The cone corner (i)(a) has a right angle at `4`**: on `T234BrJ` with `h4 = h5` the points `2 4 5 6` lie in
the tie plane, `X6 = |x4 - x3|² ⟪x6 - x4, x2 - x4⟫`, so `X6 = 0` makes the angle `2 6 4` acute. -/
theorem b2c_ia_angle (F : S0xFac 9 s0x_S24 x) (hB : T234BrJ F) (h45 : ⟪x 4, x 3 - x 4⟫ = ⟪x 5, x 3 - x 4⟫)
    (hX : t234X6 x = 0) : 0 < ⟪x 2 - x 6, x 4 - x 6⟫ := by
  obtain ⟨⟨-, -, -, -, -, -, h25, -⟩, h56, -⟩ := hB
  have hee := b2c_ee_pos F
  have eu : ⟪x 4 - x 3, x 6 - x 4⟫ = 0 := by
    rw [← neg_sub (x 3) (x 4), inner_neg_left, real_inner_comm, inner_sub_left, ← h56, ← h45, sub_self, neg_zero]
  have ew : ⟪x 4 - x 3, x 2 - x 4⟫ = 0 := by
    rw [← neg_sub (x 3) (x 4), inner_neg_left, real_inner_comm, inner_sub_left, h25, ← h45, sub_self, neg_zero]
  have d6 : x 6 - x 3 = (x 6 - x 4) + (x 4 - x 3) := by abel
  have d2 : x 2 - x 3 = (x 2 - x 4) + (x 4 - x 3) := by abel
  have hX' : ⟪x 4 - x 3, x 4 - x 3⟫ * ⟪x 6 - x 4, x 2 - x 4⟫ = 0 := by
    rw [t234X6, d6, d2] at hX
    simp only [inner_add_left, inner_add_right] at hX
    rw [eu, ew, real_inner_comm (x 4 - x 3) (x 6 - x 4)] at hX
    linear_combination hX - ⟪x 4 - x 3, x 4 - x 3⟫ * eu
  have huw : ⟪x 6 - x 4, x 2 - x 4⟫ = 0 := (mul_eq_zero.1 hX').resolve_left hee.ne'
  have hu : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ :=
    real_inner_self_pos.2 (ViewGen.sub_ne_zero_of_ne F (by decide))
  have e : x 2 - x 6 = (x 2 - x 4) - (x 6 - x 4) := by abel
  have e' : x 4 - x 6 = -(x 6 - x 4) := by abel
  rw [e, e', inner_neg_right, inner_sub_left, real_inner_comm (x 6 - x 4) (x 2 - x 4), huw]
  linarith

/-- **`B2CLet4` lies in the lex cells** in the frame region: clause (i)(a) by `b2c_ia_angle`, (i)(c) by
`t234C = 0 < |x 2 - x 6|²`. -/
theorem b2cLet4_lex (F : S0xFac 9 s0x_S24 x) (hB : T234BrL F) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (h : B2CLet4 F) : Gen.LexAny F := by
  obtain ⟨-, -, ⟨hX, h45, -, -⟩ | ⟨hC, -, -⟩⟩ := h
  · exact lexAny_of_b2cF F hB.1 h4 h5 (Or.inl (b2c_ia_angle F hB.1 h45 hX))
  · refine lexAny_of_b2cC F hB.1 h4 h5 ?_
    rw [hC]
    exact real_inner_self_pos.2 (ViewGen.sub_ne_zero_of_ne F (by decide))

/-- What `B2CF` leaves on the whole branch `T234BrJ`: the angle `2 6 4` is not acute and `5` is not below `2` at
level 2. -/
def B2CJRes {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  T234BrJ F → ⟪x 2 - x 6, x 4 - x 6⟫ ≤ 0 ∧ 0 ≤ ⟪x 2 - x 5, x 6 - x 4⟫

theorem b2cJRes_of (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hL : ¬ Gen.LexAny F) :
    B2CJRes F := fun hB =>
  ⟨not_lt.1 fun h => hL (lexAny_of_b2cF F hB h4 h5 (Or.inl h)),
    not_lt.1 fun h => hL (lexAny_of_b2cF F hB h4 h5 (Or.inr h))⟩

/-- `Q45ResWR21` after IMPB4: the B2CLet piece is empty (`¬ T234BrL`, main and mirror), and on `T234BrJ` only
`B2CJRes` is left. -/
def Q45ResWR24 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR21 F ∧ ¬ T234BrL F ∧ ¬ T234BrL (Sym.sym24 F) ∧ B2CJRes F ∧ B2CJRes (Sym.sym24 F)

/-- **`Q45ResWR21` off every lex cell is in `Q45ResWR24`** in the frame region (mirror: `oblX0` of `x ∘ π24` swaps
`4` and `5`). -/
theorem q45ResWR24_of_R21 {F : S0xFac 9 s0x_S24 x} (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hL : ¬ Gen.LexAny F) (h : Q45ResWR21 F) : Q45ResWR24 F := by
  have hLm : ¬ Gen.LexAny (Sym.sym24 F) := fun hc => hL (Sym.lexAny_sym F hc)
  refine ⟨h, fun hB => hL (b2cLet4_lex F hB h4 h5 (h.2.1 hB)),
    fun hB => hLm (b2cLet4_lex (Sym.sym24 F) hB ?_ ?_ (h.2.2 hB)), b2cJRes_of F h4 h5 hL,
    b2cJRes_of (Sym.sym24 F) ?_ ?_ hLm⟩
  · rw [oblX0_comp_pi24_4]; exact h5
  · rw [oblX0_comp_pi24_5]; exact h4
  · rw [oblX0_comp_pi24_4]; exact h5
  · rw [oblX0_comp_pi24_5]; exact h4

/-- [OPEN] **The special piece after IMPB4 on the B2 lineage, Rupert form**: `OpenSpecialR21` with `Q45ResWR24` in
place of `Q45ResWR21` (equivalent to it: `openSpecialR24_iff_R21`). -/
def OpenSpecialR24 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR24 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR24 ↔ OpenSpecialR21` (a lex cell gives `IsRupert` directly). -/
theorem openSpecialR24_iff_R21 : OpenSpecialR24 ↔ OpenSpecialR21 := by
  constructor
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    by_cases hL : Gen.LexAny F
    · exact EM.isRupert_of_lexAny F hL
    · exact h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR24_of_R21 h4 h5 hL hr) hF
  · exact fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF

/-- [PROVED] Generic + special (B2 lineage after IMPB4) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R24 (h1 : OpenOB1) (h2 : OpenSpecialR24) : Open24Rupert :=
  open24Rupert_of_split_R21 h1 (openSpecialR24_iff_R21.1 h2)

end IB4

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR24` (IMPB4). -/
theorem open24Rupert_of_cellCoverEmpty28_R24 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR24) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R21 hN (OSpec.openSpecialR24_iff_R21.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR24`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R24 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR24) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R21 hN (OSpec.openSpecialR24_iff_R21.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR24`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R24 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR24) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R21 hN (OSpec.openSpecialR24_iff_R21.1 hS)

end Minimality.T24.Cell
