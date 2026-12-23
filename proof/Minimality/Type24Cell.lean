module

public import MathlibSubset
public import Minimality.Type24HoleStatement
public import Minimality.Type24BeltCell
public import Minimality.SplitEdgePlane
public import Minimality.Type24HoleAtlas
public import Minimality.MonoCorner

/-!
# Type 24: cell certificates (generic form of the named-view cover, task CELL24, 2026-11-27)

Design: nopert229 notes/GENREV-NAMEDCOVER.md items 1, 2, 4, 5.  The 21 named certificates of `Type24NamedCover`
are certificates on open cells of the 9-facet arrangement (2-parameter families = charts of cells, 1-parameter
families = walls).  Here a cell is data, and there is one generic theorem per leaf kind.

* `Cell24`: a rim `r : ZMod k → Fin 7` (`k ≥ 4`, injective) and an up-set `U` of facets; the down-set is the
  complement; `S0xCycUD` (the rim is the silhouette of the sign pattern) is a field, proved by `decide`.
* `CellCert F c w`: `w` is in the open cell and carries a strict certificate on the rim:
  `RobUni` depths (Lex), a strict-apex order certificate `ApexCert` (Split), or `HiddenInTriangles` plus Edge-Plane
  rows `EPCert` (any `s, α, μ`; no `sh = ±1`, no `c_i ≠ 0` normalization).  `Cell24.Hid c` (every off-rim vertex
  is hidden at every view of the open cell) makes the hidden conjunct automatic (`cellCert_of_ep`).
* Generic leaves: `lexAny_of_cellRob`, `splitAny_of_cellApex`, `edgePlaneAny_of_cellEP`, combined in
  `cellCert_leaf`; `holeLeaf_not_cellCert`, `holeLeaf_not_cellCert_twin`.
* Order certificates with ties (`Split.Slope.OrderCertAt`) are Edge-Plane certificates: `epCert_of_orderCert`.
* `CellCoverResidue L x F`, `CellCoverEmpty L` (the open Prop), `hole24_cellCoverResidue`,
  `not_hole24_of_cellCoverEmpty` (with `OSpec.OpenSpecialW`), `openOB1_of_cellCoverEmpty`, `cellCoverEmpty_mono`.
* The list `cells24`: the 7 named cells (C = w_C, D = w_D, D6 = w_D6, A2, B2 = T_2, A0, B0 = interior T_0), the
  4-rim wall cells `0.5.2.6` (C', vertices 1, 3, 4 hidden; closes sBa_298), `0.2.3.6`, `0.5.3.6`, and the pentagon
  `0.4.6.2.5` (vertices 1, 3 hidden).  The `π_24` twins are the `Sym.sym24 F` side of the residue.
* Hidden vertices (CELL24B): `link_winding` (any vertex, any number of incident facets: if the facets around `v`
  have one strict sign at `w`, the projected link edges `x (p i) - x v` turn strictly one way; one chain link may
  fail, e.g. inside a quad facet), `hidden_of_link5` / `hidden_of_link3` (triangle extraction), `hidden_two`
  (vertex 2, degree 5), `hidden_three` (vertex 3, degree 4: its link `5.2.6.4` extended by the opposite vertex `0`
  of the quad `0345` is a 5-cycle, so no genericity condition is needed).
* `Hid` proved for all 11 cells of `cells24` (C, D, D6, A0, B0, `0.2.3.6` earlier; A2, B2, `0.5.3.6`, C', P here).
* Wall persistence, the named cover as a sub-cover (`cellCoverEmpty_of_namedCoverEmpty`) and the `OpenSpecialR`
  chain: Type24CellWall.lean.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24.Stmt

namespace Minimality.T24.Cell

/-! ## Cells and certificates -/

/-- A cell of the type-24 facet arrangement with its rim: up facets `U`, down facets `univ \ U`, rim `r`
(the silhouette cycle of the sign pattern, `cyc`). -/
structure Cell24 where
  k : ℕ
  [nz : NeZero k]
  hk : 4 ≤ k
  r : ZMod k → Fin 7
  U : Finset (Fin 9)
  inj : Function.Injective r
  cyc : S0xCycUD s0x_S24 r U (univ \ U)

attribute [instance] Cell24.nz

/-! ## Generic leaves -/

variable {x : Fin 7 → ℝ³}

/-! ## Hidden vertices -/

/-! ## Hidden vertices of any degree: link winding -/

/-- For `N ⊥ u1, u2`: `det3 u1 u2 w * ⟪N, q⟫ = det3 u1 u2 q * ⟪N, w⟫` (no nondegeneracy needed). -/
theorem det3_mul_inner_of_perp (N u1 u2 q w : ℝ³) (h1 : ⟪N, u1⟫ = 0) (h2 : ⟪N, u2⟫ = 0) :
    Split.det3 u1 u2 w * ⟪N, q⟫ = Split.det3 u1 u2 q * ⟪N, w⟫ := by
  have e : Split.det3 u1 u2 w * ⟪N, q⟫ - Split.det3 u1 u2 q * ⟪N, w⟫ =
      ⟪N, u1⟫ * Split.det3 u2 w q - ⟪N, u2⟫ * Split.det3 u1 w q := by
    simp only [Split.det3, Split.inner3]; ring
  rw [h1, h2] at e; linarith

section Link
variable {n m : ℕ} {S : Fin m → Finset (Fin n)} {y : Fin n → ℝ³}

end Link

/-- Decide a finite link condition over `ZMod k` case by case. -/
macro "link_dec" : tactic => `(tactic| (intro i; fin_cases i <;> decide))

/-! ## The cells of the cover -/

/-- Rim injectivity of a concrete rim, by cases. -/
macro "cell24_rim_inj" : tactic =>
  `(tactic| (intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)))

/-! ## `Hid` for the cells with degree-3 (and vertex-0) hidden vertices -/

/-! ## `Hid` for the cells with hidden vertices `2` (degree 5) and `3` (degree 4) -/

/-! ## The residue, the open Prop, and the chain -/

/-! ## Old certificates are cell certificates (charts of the named 2-parameter cells, and `C'`)

The wall families (`w_C`, `FamA`, `FamB`) and the `T_2` charts are translated in Type24CellWall.lean
(`wcCert_cellCert`, `famACert_cellCert`, `famBCert_cellCert`, `cA2Cert_cellCert`, `cB2Cert_cellCert`). -/

end Minimality.T24.Cell
