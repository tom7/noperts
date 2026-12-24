module

public import Minimality.CaseC20Bridge
public import Minimality.Type20SilA

@[expose] public section

/-!
# Type 20: reusable bridge from frame coordinates to silhouette leaves

Tools used by the type 20 silhouette cells that are stated in `Frame20` coordinates (see
`Type20IMA`) and reusable for other type 20 items:
* `RobUni` helpers: shifting depths by a constant, 4-cycles, strict 5-cycle depth orders.
* The bridge from a general `F : Frame20 x`, a facet and a view in frame coordinates to facet
  values and depths (`facet_coords`, `dep_0` .. `dep_6`, `cross_coords`).
* `s0x_seg_rupert_tilt`: the segment leaf with a hand-chosen tilt, for views where a facet is
  edge-on without containing an endpoint (type-free).
* `realizesFaces_rperm`: the relabelling `R` preserves the faces of type 20.
-/

section

/-!
# I_MA: `RobUni` helpers (shift by a constant, 4-cycles, strict 5-cycle orders)
-/

open Minimality Minimality.H21 Finset

namespace Minimality.H20S

/-- Adding the same constant to all depths does not change robust unimodality. -/
theorem robUni_add_const {k : ℕ} {z : ZMod k → ℝ} (h : RobUni z) (a : ℝ) :
    RobUni (fun i => a + z i) := by
  intro B b c d hb hbc hcd hd hh
  exact h B b c d hb hbc hcd hd (by simp only at hh; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hh.1, hh.2.1, hh.2.2.1, hh.2.2.2])

end Minimality.H20S
end

section

/-!
# I_MA: the bridge from `Frame20` coordinates to facet values and depths

Everything is stated for a general `F : Frame20 x`, a general facet (value function `f`, normal `N`)
and a general view `q` in frame coordinates (the view vector is `fvC q = q.x u1 + q.y u2 + q.z e`
with `u1 = x 1 - x 5`, `u2 = x 6 - x 5`), so that other type 20 items can reuse it.
-/

open Minimality Minimality.CaseC20 Minimality.CaseC09 Minimality.CaseC18 Finset
open scoped RealInnerProductSpace

namespace Minimality.CaseC20
namespace Frame20
variable {x : Fin 7 → ℝ³} (F : Frame20 x)

/-- A facet normal applied to the view `q` is its coordinate form: `q.x α + q.y β + q.z δ`
with `α = ⟪N,u1⟫`, `β = ⟪N,u2⟫`, `δ = ⟪N,e⟫`. -/
lemma inner_fvC_right (N : ℝ³) (q : C3) :
    ⟪N, F.toFrame7.fvC q⟫ =
      q.x * ⟪N, x 1 - x 5⟫ + q.y * ⟪N, x 6 - x 5⟫ + q.z * ⟪N, F.e⟫ := by
  simp only [Frame7.fvC, toFrame7, inner_add_right, real_inner_smul_right]

/-- The values of a facet function at the four off-axis points, in terms of its values at
`x 1`, `x 5`, `x 6` and its normal's `e`-component `δ = ⟪N,e⟫`. -/
lemma facet_coords (f : ℝ³ → ℝ) (N : ℝ³) (hN : ∀ y z, f y - f z = ⟪N, y - z⟫) :
    f (x 0) - f (x 5) = F.S.tp * (f (x 1) - f (x 5)) + F.S.hp * ⟪N, F.e⟫ ∧
    f (x 3) - f (x 5) = F.S.tm * (f (x 1) - f (x 5)) - F.S.hm * ⟪N, F.e⟫ ∧
    f (x 2) - f (x 5) = F.S.sp * (f (x 6) - f (x 5)) + F.S.kp * ⟪N, F.e⟫ ∧
    f (x 4) - f (x 5) = F.S.sm * (f (x 6) - f (x 5)) - F.S.km * ⟪N, F.e⟫ := by
  have h0 : x 0 - x 5 = F.S.tp • (x 1 - x 5) + F.S.hp • F.e := by rw [F.x0_eq]; abel
  have h3 : x 3 - x 5 = F.S.tm • (x 1 - x 5) + (-F.S.hm) • F.e := by
    rw [F.x3_eq]; module
  have h2 : x 2 - x 5 = F.S.sp • (x 6 - x 5) + F.S.kp • F.e := by rw [F.x2_eq]; abel
  have h4 : x 4 - x 5 = F.S.sm • (x 6 - x 5) + (-F.S.km) • F.e := by
    rw [F.x4_eq]; module
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hN, h0, hN (x 1) (x 5)]; simp only [inner_add_right, real_inner_smul_right]
  · rw [hN, h3, hN (x 1) (x 5)]; simp only [inner_add_right, real_inner_smul_right]; ring
  · rw [hN, h2, hN (x 6) (x 5)]; simp only [inner_add_right, real_inner_smul_right]
  · rw [hN, h4, hN (x 6) (x 5)]; simp only [inner_add_right, real_inner_smul_right]; ring

/-- The depth of `x j` along the view `fvC q` is its value at `x 5` plus the Gram-form depth
`dep q j = x_j^T G q` of the frame (`x 5` is the origin of the frame). -/
lemma inner_x_fvC (q : C3) (j : Fin 7) :
    ⟪x j, F.toFrame7.fvC q⟫ = ⟪x 5, F.toFrame7.fvC q⟫ + F.dep q j :=
  F.toFrame7.inner_x_fvC j q

/-! ### The depths as explicit polynomials in `a11 a12 a22 gg` and the shape -/

lemma dep_0 (q : C3) : F.dep q 0 =
    F.a11 * (F.S.tp * q.x) + F.a12 * (F.S.tp * q.y) + F.gg * (F.S.hp * q.z) := by
  simp only [dep, GG_eq, ptC_0]; ring
lemma dep_1 (q : C3) : F.dep q 1 = F.a11 * q.x + F.a12 * q.y := by
  simp only [dep, GG_eq, ptC_1]; ring
lemma dep_2 (q : C3) : F.dep q 2 =
    F.a12 * (F.S.sp * q.x) + F.a22 * (F.S.sp * q.y) + F.gg * (F.S.kp * q.z) := by
  simp only [dep, GG_eq, ptC_2]; ring
lemma dep_3 (q : C3) : F.dep q 3 =
    F.a11 * (F.S.tm * q.x) + F.a12 * (F.S.tm * q.y) - F.gg * (F.S.hm * q.z) := by
  simp only [dep, GG_eq, ptC_3]; ring
lemma dep_4 (q : C3) : F.dep q 4 =
    F.a12 * (F.S.sm * q.x) + F.a22 * (F.S.sm * q.y) - F.gg * (F.S.km * q.z) := by
  simp only [dep, GG_eq, ptC_4]; ring
lemma dep_5 (q : C3) : F.dep q 5 = 0 := by
  simp only [dep, GG_eq, ptC_5]; ring
lemma dep_6 (q : C3) : F.dep q 6 = F.a12 * q.x + F.a22 * q.y := by
  simp only [dep, GG_eq, ptC_6]; ring

/-! ### Line views: the cross product of two facet normals in frame coordinates -/

end Frame20

namespace Frame20
variable {x : Fin 7 → ℝ³} (F : Frame20 x)

end Frame20
end Minimality.CaseC20
end

section

/-!
# I_MA: the special position `D1 = 0` (tilted segment leaf `s05:13526[BvCvG^]`)

A segment view `x j - x i` where a facet is edge-on without containing an endpoint (here `G`, at
`D1 = 0`): a tilt `v` is supplied by hand.
-/

open Minimality Minimality.CaseC20 Minimality.CaseC09 Minimality.CaseC18 Minimality.H20S Minimality.H21 Finset
open scoped RealInnerProductSpace

namespace Minimality.H20S

end Minimality.H20S

namespace Minimality.H21
variable {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

end Minimality.H21
end

section
open Minimality Minimality.CaseC20 Minimality.CaseC09 Minimality.CaseC18 Minimality.H20S Minimality.H21 Finset
open scoped RealInnerProductSpace
namespace Minimality.CaseC20

end Minimality.CaseC20
end

