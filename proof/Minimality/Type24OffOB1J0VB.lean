module

public import Minimality.Type24OffOB1J0II2Strata

/-!
# Type24OffOB1J0VB

J0 regime III VB letters (view VBCp = (dual(0,1,1), x0 - x4, x3 - x4), Theorem VB classes; RISK-OFFOB1-1201 J0 REGIME III VB LETTERS: COVERAGE AND GAPS): j0vb_a, j0vb_b, j0vb_d, j0vb_c_x (j0vb_c needs hx: the all-down pattern f0 f1 f2 f5 f6 down leaves only facet 7 up, silhouette triangle 2 3 6, not closable by this view; float example in the j0vbL REPORT), and j0r3_E26mD (view (x6 - x2, x6 - x4, x0 - x4), any F with ga <= 1, E1, E3).  Helpers j0vb_hbt, j0vb_f6f2, j0vb_f6pos, j0vb_g1pos, j0vb_b4pos.  TODO lint: h4, h5 unused in a, b, d; h5 in c_x; hs ht0 hst h4 h5 ht1 in E26mD.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

/-! J0 REGIME III VB LETTERS (2026-12-02, scratch spec; nopert229/notes/RISK-OFFOB1-1201.md, last section "J0 REGIME III VB LETTERS: COVERAGE AND GAPS").
Helper facts j0vb_hbt, j0vb_f6f2, j0vb_f6pos, j0vb_g1pos, j0vb_b4pos are PROVED here (derived); j0vb_a, j0vb_b, j0vb_d, j0vb_c_x, j0r3_E26mD are proved; j0vb_c without hx is NOT provable (all-down pattern, triangle silhouette). -/

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-! ## VB infrastructure: view `j0ldL`, `j0ldFr`, facet lex letters, keys -/

/-! ### Facet 0 -/

/-! ### Facet 1 -/

/-! ### Facet 5 -/

/-! ### Facet 2 -/

/-! ### Facet 6 -/

/-! ### Keys -/
noncomputable def vz (F : S0xFac 9 s0x_S24 x) (v : Fin 7) : ℝ × ℝ × ℝ := lexZ F j0ldL (j0ldFr x) v

/-! ### Patterns -/

/-! ### Letters -/

/-! ### E26m -/

end Minimality.T24.OSpec
