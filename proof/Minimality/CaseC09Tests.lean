module

public import Minimality.CaseC09Frame
public import Minimality.Crossing
import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

/-!
# Type 09, acute case (c): the tests

The tilt test `ST` and the type `C3` of frame coordinates are here, with `CaseC18.Frame7`, an
arbitrary frame of the seven points; `Frame09.toFrame7` is the frame of type 09.
-/

namespace Minimality.CaseC09

open Finset
open scoped RealInnerProductSpace
/-- Frame coordinates `(a, b, c)` of a vector `a u₁ + b u₂ + c e`. -/
structure C3 where
  x : ℝ
  y : ℝ
  z : ℝ

namespace C3
def sub (a b : C3) : C3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩
end C3

/-- The determinant of three coordinate vectors (`⟪a × b, w⟫`). -/
def Dc (a b w : C3) : ℝ :=
  (a.y * b.z - a.z * b.y) * w.x + (a.z * b.x - a.x * b.z) * w.y + (a.x * b.y - a.y * b.x) * w.z

/-- The Gram form `diag(A, g)` on coordinates. -/
def Gf (A11 A12 A22 g : ℝ) (a b : C3) : ℝ :=
  A11 * (a.x * b.x) + A12 * (a.x * b.y + b.x * a.y) + A22 * (a.y * b.y) + g * (a.z * b.z)

/-- The tilt test in frame coordinates (the sign `σ` fixes the screen orientation). -/
def ST (σ : ℝ) (u v a b : C3) : Prop :=
  0 < σ * Dc a b u ∨ (Dc a b u = 0 ∧ 0 < σ * Dc a b v)
namespace Frame09
variable {x : Fin 7 → ℝ³} (F : Frame09 x)

/-- The `u₁`-coordinates of the seven points (`x j = x 0 + cx j u₁ + cy j u₂ + cz j e`). -/
noncomputable def cx : Fin 7 → ℝ := ![0, F.S.tp, 0, 1, F.S.tm, 0, 0]
noncomputable def cy : Fin 7 → ℝ := ![0, 0, F.S.sp, 0, 0, 1, F.S.sm]
noncomputable def cz : Fin 7 → ℝ := ![0, F.S.hp, F.S.kp, 0, -F.S.hm, 0, -F.S.km]

lemma x_eq (j : Fin 7) :
    x j = x 0 + F.cx j • (x 3 - x 0) + F.cy j • (x 5 - x 0) + F.cz j • F.e := by
  fin_cases j
  · simp [cx, cy, cz]
  · show x 1 = x 0 + F.S.tp • (x 3 - x 0) + 0 • (x 5 - x 0) + F.S.hp • F.e
    rw [F.x1_eq]; simp
  · show x 2 = x 0 + 0 • (x 3 - x 0) + F.S.sp • (x 5 - x 0) + F.S.kp • F.e
    rw [F.x2_eq]; simp
  · show x 3 = x 0 + (1:ℝ) • (x 3 - x 0) + 0 • (x 5 - x 0) + 0 • F.e
    simp
  · show x 4 = x 0 + F.S.tm • (x 3 - x 0) + 0 • (x 5 - x 0) + (-F.S.hm) • F.e
    rw [F.x4_eq]; simp [sub_eq_add_neg]
  · show x 5 = x 0 + 0 • (x 3 - x 0) + (1:ℝ) • (x 5 - x 0) + 0 • F.e
    simp
  · show x 6 = x 0 + 0 • (x 3 - x 0) + F.S.sm • (x 5 - x 0) + (-F.S.km) • F.e
    rw [F.x6_eq]; simp [sub_eq_add_neg]

/-- The frame coordinates of the point `x j` (relative to `x 0`). -/
noncomputable def ptC (j : Fin 7) : C3 := ⟨F.cx j, F.cy j, F.cz j⟩

end Frame09

end Minimality.CaseC09

/-! ### An arbitrary frame of the seven points -/

namespace Minimality.CaseC18

open Finset Minimality.CaseC09
open scoped RealInnerProductSpace

/-- A frame of the seven points: `x j = base + ptC j` in the coordinates of `u₁, u₂, e`. -/
structure Frame7 (x : Fin 7 → ℝ³) where
  base : ℝ³
  u1 : ℝ³
  u2 : ℝ³
  e : ℝ³
  indep : LinearIndependent ℝ ![u1, u2, e]
  inner_u1_e : ⟪u1, e⟫ = 0
  inner_u2_e : ⟪u2, e⟫ = 0
  ptC : Fin 7 → C3
  x_eq : ∀ j, x j = base + (ptC j).x • u1 + (ptC j).y • u2 + (ptC j).z • e

namespace Frame7
variable {x : Fin 7 → ℝ³} (F : Frame7 x)

/-- The vector with frame coordinates `p`. -/
noncomputable def fvC (p : C3) : ℝ³ := p.x • F.u1 + p.y • F.u2 + p.z • F.e

noncomputable def kap : ℝ := det3 F.u1 F.u2 F.e
noncomputable def a11 : ℝ := ⟪F.u1, F.u1⟫
noncomputable def a12 : ℝ := ⟪F.u1, F.u2⟫
noncomputable def a22 : ℝ := ⟪F.u2, F.u2⟫
noncomputable def gg : ℝ := ⟪F.e, F.e⟫

/-- The depth form of the frame. -/
noncomputable def GG (a b : C3) : ℝ := Gf F.a11 F.a12 F.a22 F.gg a b

noncomputable def basis : Module.Basis (Fin 3) ℝ ℝ³ :=
  basisOfLinearIndependentOfCardEqFinrank F.indep (by simp)

private lemma basis_apply (i : Fin 3) : F.basis i = ![F.u1, F.u2, F.e] i := by
  simp [basis]

lemma inner_frame (a b c a' b' c' : ℝ) :
    ⟪a • F.u1 + b • F.u2 + c • F.e, a' • F.u1 + b' • F.u2 + c' • F.e⟫ =
      F.a11 * (a * a') + F.a12 * (a * b' + a' * b) + F.a22 * (b * b') + F.gg * (c * c') := by
  have h1 := F.inner_u1_e
  have h2 := F.inner_u2_e
  have h1' : ⟪F.e, F.u1⟫ = 0 := by rw [real_inner_comm]; exact h1
  have h2' : ⟪F.e, F.u2⟫ = 0 := by rw [real_inner_comm]; exact h2
  have h12 : ⟪F.u2, F.u1⟫ = ⟪F.u1, F.u2⟫ := real_inner_comm _ _
  simp only [a11, a12, a22, gg, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, h1, h2, h1', h2', h12, conj_trivial]
  ring

lemma coord_zero {a b c : ℝ} (h : a • F.u1 + b • F.u2 + c • F.e = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have := Fintype.linearIndependent_iff.mp F.indep ![a, b, c] (by
    simpa [Fin.sum_univ_three] using h)
  exact ⟨this 0, this 1, this 2⟩

lemma x_sub (j i : Fin 7) : x j - x i = F.fvC ((F.ptC j).sub (F.ptC i)) := by
  rw [F.x_eq j, F.x_eq i]
  simp only [fvC, C3.sub]
  module

lemma x_eq' (j : Fin 7) : x j = F.base + F.fvC (F.ptC j) := by
  rw [F.x_eq j]
  simp only [fvC]
  module

lemma decomp (w : ℝ³) : ∃ p : C3, w = F.fvC p := by
  have h := F.basis.sum_repr w
  simp only [Fin.sum_univ_three, F.basis_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  exact ⟨⟨F.basis.repr w 0, F.basis.repr w 1, F.basis.repr w 2⟩, h.symm⟩

lemma det3_fvC (a b w : C3) :
    det3 (F.fvC a) (F.fvC b) (F.fvC w) = F.kap * Dc a b w := by
  simp only [det3, kap, fvC, Dc, cross, PiLp.inner_apply, Fin.sum_univ_three]
  simp
  ring

lemma inner_fvC (p q : C3) : ⟪F.fvC p, F.fvC q⟫ = F.GG p q := by
  simp only [fvC, GG, Gf]
  rw [F.inner_frame]

lemma kap_ne : F.kap ≠ 0 := by
  intro h0
  have hN : ∀ w : ℝ³, ⟪cross F.u1 F.u2, w⟫ = 0 := by
    intro w
    obtain ⟨p, rfl⟩ := F.decomp w
    simp only [fvC, inner_add_right, real_inner_smul_right, inner_cross_left, inner_cross_right]
    have : ⟪cross F.u1 F.u2, F.e⟫ = 0 := h0
    rw [this]; ring
  have hc : cross F.u1 F.u2 = 0 := by
    have := hN (cross F.u1 F.u2)
    exact inner_self_eq_zero.mp this
  have hu1 : F.u1 ≠ 0 := by
    intro h
    have := F.coord_zero (a := 1) (b := 0) (c := 0) (by rw [h]; simp)
    exact one_ne_zero this.1
  obtain ⟨r, hr⟩ : ∃ r : ℝ, F.u2 = r • F.u1 := ⟨_, eq_smul_of_cross_eq_zero hu1 hc⟩
  have := F.coord_zero (a := -r) (b := 1) (c := 0) (by rw [one_smul, hr]; simp [neg_smul])
  exact one_ne_zero this.2.1

lemma GG_self_pos (p : C3) (hp : p.x ≠ 0 ∨ p.y ≠ 0 ∨ p.z ≠ 0) : 0 < F.GG p p := by
  rw [← F.inner_fvC]
  apply real_inner_self_pos.mpr
  intro h0
  have := F.coord_zero (a := p.x) (b := p.y) (c := p.z) (by exact h0)
  rcases hp with h | h | h
  · exact h this.1
  · exact h this.2.1
  · exact h this.2.2

end Frame7

end Minimality.CaseC18

namespace Minimality.CaseC09

open Finset
open scoped RealInnerProductSpace

namespace Frame09
variable {x : Fin 7 → ℝ³} (F : Frame09 x)

/-- The `Frame7` of a type-09 frame. -/
noncomputable def toFrame7 : CaseC18.Frame7 x where
  base := x 0
  u1 := x 3 - x 0
  u2 := x 5 - x 0
  e := F.e
  indep := F.indep
  inner_u1_e := F.inner_u1_e
  inner_u2_e := F.inner_u2_e
  ptC := F.ptC
  x_eq := F.x_eq

/-- The points of the `Frame7` are those of the type-09 frame. -/
@[simp] lemma toFrame7_ptC : F.toFrame7.ptC = F.ptC := rfl

end Frame09

/-! ### Positive weights in the two quads -/

namespace Shape09
variable (S : Shape09)

end Shape09

namespace Frame09
variable {x : Fin 7 → ℝ³} (F : Frame09 x)

end Frame09

end Minimality.CaseC09
