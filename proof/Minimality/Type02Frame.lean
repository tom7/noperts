module

public import Mathlib.Analysis.Convex.KreinMilman
public import Minimality.CaseC09Cross
public import Minimality.CaseC18Frame

@[expose] public section

/-! # sp02 Lean, group F: the normal-form frame of type 02's case (c) 

Template: `frame09` (CaseC09Frame.lean), `Frame18`/`Frame18.toFrame7` (CaseC18Frame/Bridge).
Type 02 is type 09 with the relabelling `0->2, 3->3, 5->4, 1->0, 4->5, 2->1, 6->6` and the two triangles
`123`, `235` merged into the quadrilateral `0134` (so the cap relations are the *planarity* equalities
`hp/(1-tp) = kp/(1-sp)`, `hm/(1-tm) = km/(1-sm)` instead of type 09's roof inequality).  Frame (paper sp02 §1):
vertex `v = x 2`, far ends `x 3 = v + u1`, `x 4 = v + u2`, `L = R e`;
`x 0 = v + tp u1 + hp e`, `x 5 = v + tm u1 - hm e` (face `0235`), `x 1 = v + sp u2 + kp e`, `x 6 = v + sm u2 - km e`
(face `1246`); caps `0134` (up) and `3456` (down). -/

namespace Minimality.CaseC18

open Finset Filter Minimality.CaseC09
open scoped RealInnerProductSpace Topology

/-- The parameters of a type-02 shape in case (c).  PROVISIONAL field list: whoever proves `frame02`
may add fields that the realization gives for free and the sector tests need (e.g. the chord
condition `2 ∉ conv{0,1,5,6}` in real form). -/
structure Shape02 where
  tp : ℝ
  tm : ℝ
  sp : ℝ
  sm : ℝ
  hp : ℝ
  hm : ℝ
  kp : ℝ
  km : ℝ
  tp_pos : 0 < tp
  tp_lt : tp < 1
  tm_pos : 0 < tm
  tm_lt : tm < 1
  sp_pos : 0 < sp
  sp_lt : sp < 1
  sm_pos : 0 < sm
  sm_lt : sm < 1
  hp_pos : 0 < hp
  hm_pos : 0 < hm
  kp_pos : 0 < kp
  km_pos : 0 < km
  /-- `0134` is planar (`h1 = κ+ (1 - t1)`, `k1 = κ+ (1 - s1)`) -/
  plane_up : hp / (1 - tp) = kp / (1 - sp)
  /-- `3456` is planar -/
  plane_dn : hm / (1 - tm) = km / (1 - sm)

/-- **The frame of case (c) at `0235`, `1246` (vertex `2`)** (cf. `Frame18`, `Frame09`):
`A12 > 0` is the acute angle at `v`, `A12 ≤ A11`, `A12 ≤ A22` the non-obtuse far angles
(a right far angle is allowed: it is the paper's Theorem 02.R). -/
structure Frame02 (x : Fin 7 → ℝ³) where
  e : ℝ³
  S : Shape02
  e_ne : e ≠ 0
  indep : LinearIndependent ℝ ![x 3 - x 2, x 4 - x 2, e]
  x0_eq : x 0 = x 2 + S.tp • (x 3 - x 2) + S.hp • e
  x5_eq : x 5 = x 2 + S.tm • (x 3 - x 2) - S.hm • e
  x1_eq : x 1 = x 2 + S.sp • (x 4 - x 2) + S.kp • e
  x6_eq : x 6 = x 2 + S.sm • (x 4 - x 2) - S.km • e
  inner_u1_e : ⟪x 3 - x 2, e⟫ = 0
  inner_u2_e : ⟪x 4 - x 2, e⟫ = 0
  A12_pos : 0 < ⟪x 3 - x 2, x 4 - x 2⟫
  A12_le_A11 : ⟪x 3 - x 2, x 4 - x 2⟫ ≤ ⟪x 3 - x 2, x 3 - x 2⟫
  A12_le_A22 : ⟪x 3 - x 2, x 4 - x 2⟫ ≤ ⟪x 4 - x 2, x 4 - x 2⟫

namespace Frame02
variable {x : Fin 7 → ℝ³} (F : Frame02 x)

end Frame02

namespace Frame02
variable {x : Fin 7 → ℝ³}

end Frame02

namespace Frame02
variable {x : Fin 7 → ℝ³}

end Frame02

/-- The image point set only depends on `x` up to relabelling: so `IsRupert` transfers along
α and β. -/
theorem isRupert_image_comp_perm (x : Fin 7 → ℝ³) (π : Equiv.Perm (Fin 7)) :
    Finset.univ.image (x ∘ π) = Finset.univ.image x := by
  ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
  exact ⟨fun ⟨i, h⟩ => ⟨π i, h⟩, fun ⟨i, h⟩ => ⟨π.symm i, by simpa using h⟩⟩

end Minimality.CaseC18
