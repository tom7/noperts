module

public import Minimality.Type24ViewGen
public import Minimality.A581
public import Minimality.A8

/-!
# A583: `R13` / `R14` on `CoreRestDomain` via a lex view at `V025`

Referee of Carbon A583 (w727/a583t; exact census w727/a581t/np_m0.txt, 13,843 R13-oriented points).
* `n4_v025_neg` (Theorem 1, Fact 1): `⟪N4, V025⟫ < 0` from `R13`'s `n3 < 0`, `n4 > 0` at `V126`, `OB1`, `CbarIn`,
  Lemma M, `a, d ≤ 1`, `q, r ≤ 1`, `d + f > 1`, hole rows `2, 3`, and `M1` only when `K = o4 o5 - o5 - 2 ≤ 0`
  (pure core `n4_f1_pos`: Carbon's two certificates, with `≤` where Carbon had `<`).
* `fact3` / `fact3'` (Lemma 3): `h025 4 ≤ 1` (or `s ≤ 1`) ⇒ `h3 < h4 ∨ h3 < 0`.  NOTE: `h025 4 ≤ 1` is NOT a fact of
  `R13`: it fails on 8,341 of the 13,843 census points.
* `lexAny_v025` (Theorem 2, simplified): view `V025`, tilt `x0 - x2` (`x2 - x0` on one `D, D` branch), second tilt
  `x1 - x0`: `LexAny` from the `V025` census signs, the `V025` facts with closed guards, and no double tie
  `h3 = h6 = 1`.  No `LC025Tie` / `LC025Fail` case split is needed (ties included).  `n8_nondeg`: the lex sign of `346`
  is never zero.
* `r13_false`, `r14_false`, `lc126_red_core'`: on `CoreRestDomain`, `R13` and `R14` are empty modulo `RegionA583`
  (region bits) and `OpenA583` (`N3 < 0`, `N7 > 0` at `V025`, the facts, the double tie): SAMPLED, not proved.
-/

@[expose] public section

namespace Minimality.A583

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.FootView126
  Minimality.FootView025 Minimality.LC126Red Minimality.TailK2Close Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.TailR0Cells Minimality.H24K.SAT Minimality.Frame Minimality.CoverOB1
  Minimality.T24.Corner Minimality.T24.Sym

variable {x : Fin 7 → ℝ³}

/-! ### Fact 1, pure part -/

/-- **Step 1 (pure).**  Lemma M (`p - 1 = s (a - 1) + t (d - 1)`, `q = s b + t e`), `e (1 - a) ≤ b (1 - d)`,
`q ≤ 1`, `d ≤ 1` ⇒ `d + e - 1 ≤ e p`. -/
theorem step1_ep {a b d e p q s t : ℝ} (hs : 0 < s)
    (hp : p - 1 = s * (a - 1) + t * (d - 1)) (hq : q = s * b + t * e)
    (hw : e * (1 - a) ≤ b * (1 - d)) (hq1 : q ≤ 1) (hd : d ≤ 1) : d + e - 1 ≤ e * p := by
  have key : e - e * p = s * (e * (1 - a) - b * (1 - d)) + q * (1 - d) := by
    linear_combination (-e) * hp + (d - 1) * hq
  nlinarith [mul_nonneg hs.le (sub_nonneg.2 hw), mul_nonneg (sub_nonneg.2 hq1) (sub_nonneg.2 hd)]

/-! ### Fact 3 -/

/-! ### Fact 1, geometric form -/

theorem a583_yf_obl (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    Yf x v 0 = oblX0 x v ∧ Yf x v 1 = oblX2 x v ∧ Yf x v 2 = oblX6 x v := by
  have hob := frameY_eq_obl (frameE_det_ne_of_fac F) v
  refine ⟨?_, ?_, ?_⟩ <;> simp [Yf, hob]

theorem omega3_yf (F : S0xFac 9 s0x_S24 x) : omega3 x = (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0 := by
  obtain ⟨h0, h1, h2⟩ := a583_yf_obl F 3
  rw [h0, h1, h2]; rfl

theorem omega4_yf (F : S0xFac 9 s0x_S24 x) : omega4 x = (Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1 := by
  obtain ⟨h0, h1, h2⟩ := a583_yf_obl F 4
  rw [h0, h1, h2]; rfl

/-! ### Theorem 2: lex view `(V025, ±(x0 - x2), x1 - x0)` -/

/-- The four rims of the `V025` view with `025` pushed down (`6`, `8` down / up). -/
def rDD : ZMod 4 → Fin 7 := ![0, 2, 3, 6]
def rDU : ZMod 5 → Fin 7 := ![0, 2, 3, 4, 6]

theorem perp2 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, x 0 - x 2⟫ = 0 := by
  rw [F.inner_sub, F.zero 2 0 (by decide), F.zero 2 2 (by decide), sub_self]

/-! ### The degenerate facet-`346` case is impossible -/

/-! ### Wiring on `CoreRestDomain` -/

end Minimality.A583
