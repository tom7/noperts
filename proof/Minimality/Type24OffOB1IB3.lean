module

public import Minimality.Type24OffOB1IB2

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the B2C clause (ii) is closed by the `E'` view (job IMPB3)

nopert229 notes/RESMAP-OFFOB1.md section 16 (IMPB3).  On the B2 branch `T234BrJ` the three tied vertices `2, 5, 6`
lie on a plane orthogonal to `E' = x 3 - x 4` (`h2 = h5 = h6`, heights `h v = ⟪x v, E'⟫`).  The view
`(x 3 - x 4, x 3 - x 2, x 4 - x 5)` (named lemma **"B2CE"**) sees exactly the star of `3` up, rim `0 4 6 2 5` (the
link of `3`), with every letter derived:

* `235`, `236` up and `046` down at level 1, `0345` and `346` edge-on at level 1 and up at level 2 (membership);
* `012`, `016`, `025` down at level 1: with `x 3 - x 4 = (s - 1) e4 + t e5` and `0` on the facet,
  `⟪N u, x 3 - x 4⟫ = (s - 1) f_u(x 4) + t f_u(x 5)` (`ib3_nE`; `f_025(x 5) = 0`);
* `126` down: `⟪N5, x 3 - x 4⟫ = ((s - 1)(a4 - 1) + t (a5 - 1)) f5(x 0)` (`a = oblX0`, `bs_f5_obl`), so it is down at
  level 1 in the frame region `a4, a5 ≥ 1` off the double wall and edge-on there, then down at level 2
  (`f5(x 3) < 0`) (`ib3_n5`);
* rim: `4 < 0` at level 1 is the acute angle `0 4 3`; `2, 5, 6` tie at level 1 and `6 < 2 < 5` at level 2 by
  `t234C < 0` and `c25 > 0` (`b2c_c25_pos`).  That is enough: on the cycle `0 4 6 2 5` only `4` and `6` can be local
  minima, and they are adjacent (the position of `0` against `2, 5, 6` does not matter).

`Qd ≤ 0`, `⟪e4, e5⟫ < 0`, `h4 ≤ h5` and `t > 1` are not used: **`lexAny_of_b2cE`** needs `T234BrJ`, `t234C < 0`, the
acute angle and `a4, a5 ≥ 1`, so clause (ii) of `B2CLet2` is closed in the frame region (`lexAny_of_b2cII`).
`B2CLet4` = clause (i) of `B2CLet2`; `B2CRes4`, `Q45ResWR21 = Q45ResWR17 ∧ B2CRes4 F ∧ B2CRes4 (sym24 F)`,
**`OpenSpecialR21`** (`openSpecialR21_iff_R17`), chains `_R21`.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IB3
open Minimality.LexCell

/-- The rim `0 4 6 2 5` of the `E'` view: the link of `3` (`0345 235 236 346` up, the other five down). -/
def rimB3 : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]
def UB3 : Finset (Fin 9) := {3, 6, 7, 8}
def DnB3 : Finset (Fin 9) := {0, 1, 2, 4, 5}

/-- The levels of the `E'` view `(x 3 - x 4, x 3 - x 2, x 4 - x 5)`. -/
def levB3 : Fin 3 → ViewGen.Lev := ![.pair 3 4, .pair 3 2, .pair 4 5]

/-- **A facet through `0` along `E'`**: `⟪N u, x 3 - x 4⟫ = (s - 1) f_u(x 4) + t f_u(x 5)`. -/
theorem ib3_nE (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (u : Fin 9) (h0 : (0 : Fin 7) ∈ s0x_S24 u) :
    ⟪F.N u, x 3 - x 4⟫ = (s - 1) * F.f u (x 4) + t * F.f u (x 5) := by
  have h3 := congrArg (fun v => ⟪F.N u, v⟫) hd
  simp only [inner_add_right, real_inner_smul_right] at h3
  rw [F.inner_sub u 3 0, F.inner_sub u 4 0, F.inner_sub u 5 0, F.zero u 0 h0] at h3
  rw [F.inner_sub u 3 4]
  linear_combination h3

/-- **`126` is lex-down in the `E'` view** in the frame region: `⟪N5, x 3 - x 4⟫ = ((s - 1)(a4 - 1) + t (a5 - 1))
f5(x 0)`; on the double wall it is edge-on and `⟪N5, x 3 - x 2⟫ = f5(x 3) < 0` decides. -/
theorem ib3_n5 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 1 < s) (ht : 0 < t) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) :
    LexPos3 (-⟪F.N 5, x 3 - x 4⟫) (-⟪F.N 5, x 3 - x 2⟫) (-⟪F.N 5, x 4 - x 5⟫) := by
  have h3 := congrArg (fun v => ⟪F.N 5, v⟫) hd
  simp only [inner_add_right, real_inner_smul_right] at h3
  rw [F.inner_sub 5 3 0, F.inner_sub 5 4 0, F.inner_sub 5 5 0, bs_f5_obl F 4, bs_f5_obl F 5] at h3
  have e : ⟪F.N 5, x 3 - x 4⟫ = ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) * F.f 5 (x 0) := by
    rw [F.inner_sub 5 3 4, bs_f5_obl F 4]; linear_combination h3
  have hf0 := F.neg 5 0 (by decide)
  have hk : 0 ≤ (s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) :=
    add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg ht.le (by linarith))
  rcases hk.lt_or_eq with hk | hk
  · left; rw [e]; nlinarith
  · right
    refine ⟨by rw [e, ← hk]; ring, Or.inl ?_⟩
    rw [F.inner_sub 5 3 2, F.zero 5 2 (by decide)]
    linarith [F.neg 5 3 (by decide)]

/-- **The `E'` view is a lex cell** (named lemma "B2CE"): on `T234BrJ` with `t234C < 0`, an acute angle `0 4 3` and
`a4, a5 ≥ 1`, the view `(x 3 - x 4, x 3 - x 2, x 4 - x 5)`, rim `0 4 6 2 5`, every letter derived. -/
theorem lexAny_of_b2cE (F : S0xFac 9 s0x_S24 x) (hB : T234BrJ F) (hC : t234C x < 0)
    (ha : 0 < ⟪x 0 - x 4, x 3 - x 4⟫) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) : Gen.LexAny F := by
  have hc25 := b2c_c25_pos F hB
  obtain ⟨⟨s, t, hs, ht, hd, -, h25, -⟩, h56, -⟩ := hB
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
  have n5 := ib3_n5 F hd hs ht h4 h5
  have l40 : ⟪x 4, x 3 - x 4⟫ < ⟪x 0, x 3 - x 4⟫ := by rw [inner_sub_left] at ha; linarith
  have t62 : ⟪x 6, x 3 - x 4⟫ = ⟪x 2, x 3 - x 4⟫ := by rw [← h56, h25]
  have l62 : ⟪x 6, x 3 - x 2⟫ < ⟪x 2, x 3 - x 2⟫ := by
    have e : t234C x = ⟪x 6, x 3 - x 2⟫ - ⟪x 2, x 3 - x 2⟫ := by
      rw [t234C]; simp only [inner_sub_left, inner_sub_right, real_inner_comm (x 2) (x 3),
        real_inner_comm (x 2) (x 6), real_inner_comm (x 3) (x 6)]; ring
    linarith
  have l25 : ⟪x 2, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫ := by
    have e : b2cC25 x = ⟪x 5, x 3 - x 2⟫ - ⟪x 2, x 3 - x 2⟫ := by
      rw [b2cC25, ← neg_sub (x 3) (x 2), real_inner_comm, inner_neg_right, inner_sub_left]; ring
    linarith
  exact ViewGen.lexAny_of_view F levB3 ![0, 0, 0] rimB3 UB3 DnB3 [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg)]
    ⟨n0, n1, n2⟩
    [[(4, 0, 0, .neg)], [(2, 5, 0, .zero)], [(5, 6, 0, .zero)], [(6, 2, 0, .zero)], [(6, 2, 1, .neg)],
      [(2, 5, 1, .neg)]]
    ⟨l40, h25, h56, t62, l62, l25⟩
    [(5, false)] n5 [] trivial (by decide)

/-- Negative controls: without `4 < 0` (level 1), without `6 < 2 < 5` (level 2) or without the `126` letter the
check fails. -/
example : ViewGen.viewOK levB3 rimB3 UB3 DnB3 [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg)]
    [[(2, 5, 0, .zero)], [(5, 6, 0, .zero)], [(6, 2, 0, .zero)], [(6, 2, 1, .neg)], [(2, 5, 1, .neg)]]
    [(5, false)] [] = false := by decide
example : ViewGen.viewOK levB3 rimB3 UB3 DnB3 [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg)]
    [[(4, 0, 0, .neg)], [(2, 5, 0, .zero)], [(5, 6, 0, .zero)], [(6, 2, 0, .zero)]] [(5, false)] [] = false := by
  decide
example : ViewGen.viewOK levB3 rimB3 UB3 DnB3 [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg)]
    [[(4, 0, 0, .neg)], [(2, 5, 0, .zero)], [(5, 6, 0, .zero)], [(6, 2, 0, .zero)], [(6, 2, 1, .neg)],
      [(2, 5, 1, .neg)]] [] [] = false := by decide

/-- **Clause (ii) of `B2CLet2` is closed in the frame region** (`lexAny_of_b2cE`; `Qd ≤ 0` and `⟪e4, e5⟫ < 0` are
not used). -/
theorem lexAny_of_b2cII (F : S0xFac 9 s0x_S24 x) (hB : T234BrL F) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (h : t234C x < 0 ∧ b2cQd x ≤ 0 ∧ 0 < ⟪x 0 - x 4, x 3 - x 4⟫ ∧ ⟪x 4 - x 0, x 5 - x 0⟫ < 0) :
    Gen.LexAny F :=
  lexAny_of_b2cE F hB.1 h.1 h.2.2.1 h4 h5

/-- What is left of `B2CLet2` after IMPB3: clause (i) (the cone corner on `kJ = 0` and `t234C = 0` off the double
wall); clause (ii) is gone. -/
def B2CLet4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 ≤ t234X6 x ∧ 0 ≤ t234C x ∧
    ((t234X6 x = 0 ∧ ⟪x 4, x 3 - x 4⟫ = ⟪x 5, x 3 - x 4⟫ ∧ ¬ T234Dn F (t234b x) 4 ∧
        det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) ∨
      (t234C x = 0 ∧ ¬ T234Dn F (t234b x) 5 ∧ ¬ (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1)))

/-- **Off every lex cell `B2CLet3 ⊆ B2CLet4` on the branch** in the frame region (`lexAny_of_b2cII`). -/
theorem b2cLet4_of (F : S0xFac 9 s0x_S24 x) (hB : T234BrL F) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hL : ¬ Gen.LexAny F) (h : B2CLet3 F) : B2CLet4 F := by
  rcases h.1 with hi | hii
  · exact hi
  · exact absurd (lexAny_of_b2cII F hB h4 h5 hii) hL

/-- The branch letters after IMPB3: on `T234BrL` the point is in `B2CLet4`. -/
def B2CRes4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop := T234BrL F → B2CLet4 F

/-- `Q45ResWR17` with clause (ii) removed (`B2CRes4`, main and mirror). -/
def Q45ResWR21 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR17 F ∧ B2CRes4 F ∧ B2CRes4 (Sym.sym24 F)

/-- **`Q45ResWR17` off every lex cell is in `Q45ResWR21`** in the frame region (mirror: `oblX0` of `x ∘ π24` swaps
`4` and `5`). -/
theorem q45ResWR21_of_R17 {F : S0xFac 9 s0x_S24 x} (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hL : ¬ Gen.LexAny F) (h : Q45ResWR17 F) : Q45ResWR21 F := by
  refine ⟨h, fun hB => b2cLet4_of F hB h4 h5 hL (h.2.1 hB), fun hB => ?_⟩
  refine b2cLet4_of (Sym.sym24 F) hB ?_ ?_ (fun hc => hL (Sym.lexAny_sym F hc)) (h.2.2 hB)
  · rw [oblX0_comp_pi24_4]; exact h5
  · rw [oblX0_comp_pi24_5]; exact h4

/-- [OPEN] **The special piece after IMPB3 on the B2 lineage, Rupert form**: `OpenSpecialR17` with `Q45ResWR21` in
place of `Q45ResWR17` (equivalent to it: `openSpecialR21_iff_R17`). -/
def OpenSpecialR21 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR21 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR21 ↔ OpenSpecialR17` (a lex cell gives `IsRupert` directly). -/
theorem openSpecialR21_iff_R17 : OpenSpecialR21 ↔ OpenSpecialR17 := by
  constructor
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    by_cases hL : Gen.LexAny F
    · exact EM.isRupert_of_lexAny F hL
    · exact h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR21_of_R17 h4 h5 hL hr) hF
  · exact fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF

/-- [PROVED] Generic + special (B2 lineage after IMPB3) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R21 (h1 : OpenOB1) (h2 : OpenSpecialR21) : Open24Rupert :=
  open24Rupert_of_split_R17 h1 (openSpecialR21_iff_R17.1 h2)

end IB3

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR21` (IMPB3). -/
theorem open24Rupert_of_cellCoverEmpty28_R21 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR21) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R17 hN (OSpec.openSpecialR21_iff_R17.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR21`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R21 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR21) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R17 hN (OSpec.openSpecialR21_iff_R17.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR21`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R21 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR21) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R17 hN (OSpec.openSpecialR21_iff_R17.1 hS)

end Minimality.T24.Cell
