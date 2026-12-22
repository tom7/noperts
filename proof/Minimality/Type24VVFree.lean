module

public import Minimality.Type24HoleReduce
public import Minimality.Type24HiddenCone
public import Minimality.Type24Cell
public import Minimality.Type24OffOB1Res
public import Minimality.Type24OffOB1T234N
public import Minimality.DepthSeparated
public import Minimality.MonoCorner
public import Minimality.Type24WDCell
public import Minimality.Type24HoleStatement
public import Minimality.HiddenCapFree
public import Minimality.EdgePlane
public import Minimality.Type24BeltCell
public import Minimality.SplitEdgePlane
public import Minimality.EdgePlaneHidden
public import Minimality.Type24SplitFamily
public import Minimality.Type24LexEP
public import Minimality.SameView
public import Minimality.Type24WallFoot126
public import Minimality.TieMerge
public import Minimality.RobustUnimodal
public import Mathlib
public import Minimality.Type24OffOB1DW
public import Minimality.Type24CoverLeaves
public import Minimality.Type24CoverCell
public import Minimality.Type24P126Cover
public import Minimality.Type24CoverK836

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Vertex views with a lexicographic tilt close the type-24 hole (`vvfree`)

A "vertex view" (fcv8c `pair_margin`) is `b = ±(N_f × N_g)` tilted by `ε₁ d1 + ε₂ d2`, `ε₂ ≪ ε₁ ≪ 1`.  The generic
leaf `Gen.LexAny` IS this certificate: a lex triple `(b, d1, d2)` whose facet signs are lex-strict on the facets of
the rim edges, and lex-robust-unimodal rim depths.  `Gen.LexAny F` is negated in `HoleLeaf`, hence in `Hole24`.

* `robUniLex_of_robUni_first`: `RobUni` of the depths at `b` alone gives `RobUniLex` of the triples.
* `lexAny_of_lexView`: (any `S0xFac`) lex facet signs on `U` / `Dn` + `RobUni` depths at `b` ⟹ `Gen.LexAny F`.
* `lexAny_of_lexView_rForm`: the same with the strict linear sign system `rForm` (one rising arc) for the depths.
* `lexAny_of_cellAt_robUni'`: the concrete-tilt form (a strict cell at one view `w`), any `S0xFac`.
* `capFac`, `inner_N_capView`: in the type-24 frame `capView x A B C` the facet values are metric-free.
* `lexAny_of_capLexView`, `hole24_false_of_capLexView`: the frame form the LP checks, and the contradiction.
* `ex_capLexView`: the hypotheses hold at the K836 solid `x0` (vertex view of facets `012`, `236`).
-/

open scoped RealInnerProductSpace
open Finset

namespace Minimality.VVFree

open Minimality Minimality.H21 Minimality.LexCell Minimality.T24 Minimality.T24.SAT Minimality.T24.Cell Minimality.T24.HC

/-- `RobUni` of the first components gives `RobUniLex` of the triples. -/
theorem robUniLex_of_robUni_first {k : ℕ} {z w u : ZMod k → ℝ} (hz : RobUni z) :
    RobUniLex (fun i => (z i, w i, u i)) := by
  intro B b c d hb hbc hcd hd
  have h := hz B b c d hb hbc hcd hd
  simp only [LexLt3, LexPos3, sub_pos]
  by_contra hn
  simp only [not_or] at hn
  exact h ⟨not_lt.mp hn.1.1, not_lt.mp hn.2.1.1, not_lt.mp hn.2.2.1.1, not_lt.mp hn.2.2.2.1⟩

/-- **Lex vertex view.**  A lex view `(b, d1, d2)` whose facet signs are lex-positive on `U` and lex-negative on
`Dn` (the facets of the rim edges of `c`), with `RobUni` depths at `b`, is a `Gen.LexAny` leaf. -/
theorem lexAny_of_lexView {m n k : ℕ} [NeZero k] {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : S0xFac m S x) (hk : 4 ≤ k) {c : ZMod k → Fin n} (hc : Function.Injective c)
    {U Dn : Finset (Fin m)} (hcyc : S0xCycUD S c U Dn) (b d1 d2 : ℝ³)
    (hU : ∀ t ∈ U, LexPos3 ⟪F.N t, b⟫ ⟪F.N t, d1⟫ ⟪F.N t, d2⟫)
    (hD : ∀ t ∈ Dn, LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, d1⟫) (-⟪F.N t, d2⟫))
    (hrob : RobUni (fun i => ⟪x (c i), b⟫)) : Gen.LexAny F :=
  ⟨k, inferInstance, c, U, Dn, b, d1, d2, hk, hc, hcyc, hU, hD, robUniLex_of_robUni_first hrob⟩

/-- `lexAny_of_lexView` with strictly unimodal depths at `b` in linear form: the rim edge `j → j + 1` rises iff
`(j - i0).val < L` (`rForm`), every edge strictly. -/
theorem lexAny_of_lexView_rForm {m n k : ℕ} [NeZero k] {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : S0xFac m S x) (hk : 4 ≤ k) {c : ZMod k → Fin n} (hc : Function.Injective c)
    {U Dn : Finset (Fin m)} (hcyc : S0xCycUD S c U Dn) (b d1 d2 : ℝ³)
    (hU : ∀ t ∈ U, LexPos3 ⟪F.N t, b⟫ ⟪F.N t, d1⟫ ⟪F.N t, d2⟫)
    (hD : ∀ t ∈ Dn, LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, d1⟫) (-⟪F.N t, d2⟫))
    (i0 : ZMod k) (L : ℕ) (hrise : ∀ j, 0 < ⟪rForm (fun i => x (c i)) i0 L j, b⟫) : Gen.LexAny F :=
  lexAny_of_lexView F hk hc hcyc b d1 d2 hU hD (robUni_of_rForm hk i0 hrise)

/-- Concrete-tilt form (generic `lexAny_of_cellAt_robUni`): a strict cell at one view `w` with `RobUni` depths. -/
theorem lexAny_of_cellAt_robUni' {m n k : ℕ} [NeZero k] {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : S0xFac m S x) (hk : 4 ≤ k) {c : ZMod k → Fin n} (hc : Function.Injective c)
    {U Dn : Finset (Fin m)} (hcyc : S0xCycUD S c U Dn) {w : ℝ³} (hcell : CellAt F U Dn w)
    (hrob : RobUni (fun i => ⟪x (c i), w⟫)) : Gen.LexAny F :=
  lexAny_of_lexView F hk hc hcyc w w w (fun t ht => Or.inl (hcell.1 t ht))
    (fun t ht => Or.inl (neg_pos.mpr (hcell.2 t ht))) hrob

/-! ## The type-24 frame form -/

variable {x : Fin 7 → ℝ³}

/-- The facet value of facet `t` at the frame view `(A, B, C)`: metric-free (facet values at the vertices). -/
noncomputable def capFac (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (A B C : ℝ) : ℝ :=
  A * (F.f t (x 0) - F.f t (x 1)) + B * (F.f t (x 2) - F.f t (x 1)) + C * (F.f t (x 6) - F.f t (x 1))

theorem inner_N_capView (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (A B C : ℝ) :
    ⟪F.N t, capView x A B C⟫ = capFac F t A B C := by
  simp only [capView, capFac, inner_add_right, inner_smul_right, S0xFac.inner_sub]

/-- Depth rows at a frame view: Gram-linear (each `⟪x a - x b, x j - x 1⟫` is `pairG` of `frameGram x 1 0 2 6`
with an outer product of frame differences, `inner_frameGram`). -/
theorem inner_capView_split (y : ℝ³) (A B C : ℝ) :
    ⟪y, capView x A B C⟫ = A * ⟪y, x 0 - x 1⟫ + B * ⟪y, x 2 - x 1⟫ + C * ⟪y, x 6 - x 1⟫ := by
  simp only [capView, inner_add_right, inner_smul_right]

/-- **Frame lex vertex view** (what the LP checks per shape and metric): frame views `b = (A, B, C)`,
`d1 = (A1, B1, C1)`, `d2 = (A2, B2, C2)`; lex facet signs (metric-free) on the rim facets; strict depth signs
`rForm` at `b` (Gram-linear). -/
theorem lexAny_of_capLexView (F : S0xFac 9 s0x_S24 x) {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {c : ZMod k → Fin 7} (hc : Function.Injective c) {U Dn : Finset (Fin 9)}
    (hcyc : S0xCycUD s0x_S24 c U Dn) (A B C A1 B1 C1 A2 B2 C2 : ℝ)
    (hU : ∀ t ∈ U, LexPos3 (capFac F t A B C) (capFac F t A1 B1 C1) (capFac F t A2 B2 C2))
    (hD : ∀ t ∈ Dn, LexPos3 (-capFac F t A B C) (-capFac F t A1 B1 C1) (-capFac F t A2 B2 C2))
    (i0 : ZMod k) (L : ℕ) (hrise : ∀ j, 0 < ⟪rForm (fun i => x (c i)) i0 L j, capView x A B C⟫) :
    Gen.LexAny F := by
  refine lexAny_of_lexView_rForm F hk hc hcyc (capView x A B C) (capView x A1 B1 C1) (capView x A2 B2 C2)
    ?_ ?_ i0 L hrise
  · intro t ht
    simpa only [inner_N_capView] using hU t ht
  · intro t ht
    simpa only [inner_N_capView] using hD t ht

/-- **The contradiction with the hole.** -/
theorem hole24_false_of_capLexView (F : S0xFac 9 s0x_S24 x) (hH : Hole24 x F) {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {c : ZMod k → Fin 7} (hc : Function.Injective c) {U Dn : Finset (Fin 9)}
    (hcyc : S0xCycUD s0x_S24 c U Dn) (A B C A1 B1 C1 A2 B2 C2 : ℝ)
    (hU : ∀ t ∈ U, LexPos3 (capFac F t A B C) (capFac F t A1 B1 C1) (capFac F t A2 B2 C2))
    (hD : ∀ t ∈ Dn, LexPos3 (-capFac F t A B C) (-capFac F t A1 B1 C1) (-capFac F t A2 B2 C2))
    (i0 : ZMod k) (L : ℕ) (hrise : ∀ j, 0 < ⟪rForm (fun i => x (c i)) i0 L j, capView x A B C⟫) : False :=
  hH.1.2.2.2.1 (lexAny_of_capLexView F hk hc hcyc A B C A1 B1 C1 A2 B2 C2 hU hD i0 L hrise)

/-- The Euclidean lex view against the hole (any lex triple `b, d1, d2`, `RobUni` depths at `b`). -/
theorem hole24_false_of_lexView (F : S0xFac 9 s0x_S24 x) (hH : Hole24 x F) {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {c : ZMod k → Fin 7} (hc : Function.Injective c) {U Dn : Finset (Fin 9)}
    (hcyc : S0xCycUD s0x_S24 c U Dn) (b d1 d2 : ℝ³)
    (hU : ∀ t ∈ U, LexPos3 ⟪F.N t, b⟫ ⟪F.N t, d1⟫ ⟪F.N t, d2⟫)
    (hD : ∀ t ∈ Dn, LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, d1⟫) (-⟪F.N t, d2⟫))
    (hrob : RobUni (fun i => ⟪x (c i), b⟫)) : False :=
  hH.1.2.2.2.1 (lexAny_of_lexView F hk hc hcyc b d1 d2 hU hD hrob)

/-! ## Satisfiability: the K836 solid `x0` (frame = standard basis), vertex view of facets `0 = 012`, `7 = 236`

`b = N_0 × N_7 = (969, 923, 0)/1000`, `d1 = N_0 × (N_7 × N_0) = (-923, 969, 0)/1000`, `d2 = -N_0 = (0, 0, 1)`;
facets `0`, `7` are edge-on at `b`.  Rim `0 2 6 4`, depths `969/1000, 923/1000, 0, 193903/200000`. -/

section example_sat

open Minimality.CoverOB1.K836

def cV : ZMod 4 → Fin 7 := ![0, 2, 6, 4]

theorem cV_inj : Function.Injective cV := by decide

theorem cV_cyc : S0xCycUD s0x_S24 cV {2, 3, 6, 7, 8} {0, 1, 4, 5} := by decide +kernel

theorem capFac_F0 (t : Fin 9) (A B C : ℝ) : capFac F0 t A B C = A * NN t 0 + B * NN t 1 + C * NN t 2 := by
  simp only [capFac, F0, x0, Yd, PiLp.inner_apply, Fin.sum_univ_three]
  simp

theorem ex_capLexView :
    (∀ t ∈ ({2, 3, 6, 7, 8} : Finset (Fin 9)), LexPos3 (capFac F0 t (969/1000) (923/1000) 0)
      (capFac F0 t (-923/1000) (969/1000) 0) (capFac F0 t 0 0 1)) ∧
    (∀ t ∈ ({0, 1, 4, 5} : Finset (Fin 9)), LexPos3 (-capFac F0 t (969/1000) (923/1000) 0)
      (-capFac F0 t (-923/1000) (969/1000) 0) (-capFac F0 t 0 0 1)) ∧
    (∀ j, 0 < ⟪rForm (fun i => x0 (cV i)) 2 1 j, capView x0 (969/1000) (923/1000) 0⟫) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun j => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [capFac_F0, LexPos3, NN]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;>
      norm_num [capFac_F0, LexPos3, NN]
  · rcases zc4 j with rfl | rfl | rfl | rfl <;>
      simp only [rForm, capView, x0, Yd, cV, PiLp.inner_apply, Fin.sum_univ_three] <;>
      norm_num [show (0 : ZMod 4) - 2 = 2 from rfl, show (1 : ZMod 4) - 2 = 3 from rfl,
        show (2 : ZMod 4) - 2 = 0 from rfl, show (3 : ZMod 4) - 2 = 1 from rfl,
        show (0 : ZMod 4) + 1 = 1 from rfl, show (1 : ZMod 4) + 1 = 2 from rfl,
        show (2 : ZMod 4) + 1 = 3 from rfl, show (3 : ZMod 4) + 1 = 0 from rfl] <;>
      simp +decide <;> norm_num

/-- The frame lemma fires at `x0` (non-vacuity). -/
theorem ex_lexAny : Gen.LexAny F0 :=
  lexAny_of_capLexView F0 (by norm_num) cV_inj cV_cyc _ _ _ _ _ _ _ _ _
    ex_capLexView.1 ex_capLexView.2.1 2 1 ex_capLexView.2.2

end example_sat

end Minimality.VVFree
