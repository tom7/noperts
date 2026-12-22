module

public import Minimality.M4bType24
public import Minimality.Type24HiddenCone
public import Minimality.RimCellClosed
public import Minimality.RDispatch24

/-!
# Belt cells `A` and `A_i` at the hidden-cap corner (Carbon A76 Theorem 2.1)

At every `CbarIn` type-24 point the cell `A` (rim `0.1.2.3.4`) contains the view `capView x ε 1 (-1)` for small
`ε > 0` when `nB ≥ nC`, and the cell `A_i` (rim `0.1.6.3.5`) contains `capView x ε (-1) 1` when `nC ≥ nB`.
Facet signs of `⟪N t, w⟫` (outward normals `N`, `s0x_S24` indices): `A`: `+` on `{0,2,3,6}`, `-` on `{1,4,5,7,8}`;
`A_i`: `+` on `{1,3,4,8}`, `-` on `{0,2,5,6,7}`.  (Lean's `patA` of Type24EPHide is the negation of `A`, i.e. the
cell of the view `-w`.)
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Filter
open scoped Topology

namespace Minimality.T24.Belt

open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4 Minimality.T24.A7 Minimality.T24.HC

variable {x : Fin 7 → ℝ³}

theorem inner_cap (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (a b c : ℝ) :
    ⟪F.N t, capView x a b c⟫ = a * (F.f t (x 0) - F.f t (x 1)) + b * (F.f t (x 2) - F.f t (x 1)) +
      c * (F.f t (x 6) - F.f t (x 1)) := by
  simp only [capView, inner_add_right, real_inner_smul_right]
  rw [← F.hN, ← F.hN, ← F.hN]

theorem ev_neg (A B : ℝ) (h : A < 0) : ∀ᶠ ε : ℝ in 𝓝[>] 0, A + B * ε < 0 := by
  have : Tendsto (fun ε : ℝ => A + B * ε) (𝓝 0) (𝓝 (A + B * 0)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).tendsto 0
  rw [mul_zero, add_zero] at this
  exact (this.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds

theorem ev_pos (A B : ℝ) (h : 0 < A) : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < A + B * ε := by
  have : Tendsto (fun ε : ℝ => A + B * ε) (𝓝 0) (𝓝 (A + B * 0)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).tendsto 0
  rw [mul_zero, add_zero] at this
  exact (this.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds

theorem ev_gt0 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := eventually_mem_nhdsWithin

/-- `f7 x0 - f7 x1 = ω3 f7 x1` (facet `236` through `x3`). -/
theorem f7_rel (F : S0xFac 9 s0x_S24 x) :
    F.f 7 (x 0) - F.f 7 (x 1) = omega3 x * F.f 7 (x 1) := by
  have T := type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have ev := fac_eval F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev
  have hw : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  have : oblX0 x 3 * ((F.f 7 (x 0) - F.f 7 (x 1)) - omega3 x * F.f 7 (x 1)) = 0 := by
    linear_combination -ev - F.f 7 (x 1) * hw
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha3.ne')

end Minimality.T24.Belt
