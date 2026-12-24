module

public import Minimality.CaseC09Frame
public import Minimality.Crossing
import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

/-!
# Type 09, acute case (c): the tests (`FEWER-FACES-PROOFS.md` §27, continued (4))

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

private lemma affineIndependent_of_pair {a b c : ℝ³}
    (h : ∀ s t : ℝ, s • (b - a) + t • (c - a) = 0 → s = 0 ∧ t = 0) :
    AffineIndependent ℝ ![a, b, c] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hcol
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := a) (by simp)).mp hcol
  obtain ⟨rb, hrb⟩ := hv b (by simp)
  obtain ⟨rc, hrc⟩ := hv c (by simp)
  rw [vadd_eq_add] at hrb hrc
  have hb : b - a = rb • v := by rw [hrb]; abel
  have hc : c - a = rc • v := by rw [hrc]; abel
  have := h rc (-rb) (by rw [hb, hc, smul_smul, neg_smul, smul_smul, mul_comm]; simp)
  obtain ⟨h1, h2⟩ := this
  have h2' : rb = 0 := by linarith
  have h0 : b - a = 0 := by rw [hb, h2']; simp
  have h0' : c - a = 0 := by rw [hc, h1]; simp
  have := h 1 0 (by rw [h0]; simp)
  exact one_ne_zero this.1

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

lemma exists_normal (a1 a2 a3 : ℝ) :
    ∃ N : ℝ³, ∀ a b c : ℝ, ⟪N, a • F.u1 + b • F.u2 + c • F.e⟫ = a1 * a + a2 * b + a3 * c := by
  let ℓ : ℝ³ →ₗ[ℝ] ℝ := F.basis.constr ℝ ![a1, a2, a3]
  refine ⟨(InnerProductSpace.toDual ℝ ℝ³).symm (LinearMap.toContinuousLinearMap ℓ), fun a b c => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  have h0 : ℓ F.u1 = a1 := by
    have := F.basis.constr_basis ℝ ![a1, a2, a3] 0
    rwa [F.basis_apply] at this
  have h1 : ℓ F.u2 = a2 := by
    have := F.basis.constr_basis ℝ ![a1, a2, a3] 1
    rwa [F.basis_apply] at this
  have h2 : ℓ F.e = a3 := by
    have := F.basis.constr_basis ℝ ![a1, a2, a3] 2
    rwa [F.basis_apply] at this
  show ℓ _ = _
  rw [map_add, map_add, map_smul, map_smul, map_smul, h0, h1, h2]
  simp only [smul_eq_mul]; ring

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

lemma inner_x_fvC (j : Fin 7) (q : C3) :
    ⟪x j, F.fvC q⟫ = ⟪F.base, F.fvC q⟫ + F.GG (F.ptC j) q := by
  conv_lhs => rw [F.x_eq' j]
  rw [inner_add_left, F.inner_fvC]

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

/-- **Theorem 5 in frame coordinates.**  `W = {x j | j ∈ I}` lies in the plane
`a₁ cx + a₂ cy + a₃ cz = c₀`, contains three points of independent directions, and along the view
`u₀ = p u₁ + q u₂ + r e` every other point of the set reaches a point of `W` with positive
weights. -/
theorem rupert_crossing (hx : Function.Injective x) (I : Finset (Fin 7)) (j0 j1 j2 : Fin 7)
    (h0 : j0 ∈ I) (h1 : j1 ∈ I) (h2 : j2 ∈ I)
    (hind : ∀ s t : ℝ,
      s * ((F.ptC j1).x - (F.ptC j0).x) + t * ((F.ptC j2).x - (F.ptC j0).x) = 0 →
      s * ((F.ptC j1).y - (F.ptC j0).y) + t * ((F.ptC j2).y - (F.ptC j0).y) = 0 →
      s * ((F.ptC j1).z - (F.ptC j0).z) + t * ((F.ptC j2).z - (F.ptC j0).z) = 0 → s = 0 ∧ t = 0)
    (a1 a2 a3 c0 : ℝ) (hplane : ∀ j ∈ I, a1 * (F.ptC j).x + a2 * (F.ptC j).y + a3 * (F.ptC j).z = c0)
    (p q r : ℝ) (hnp : a1 * p + a2 * q + a3 * r ≠ 0)
    (hcross : ∀ i : Fin 7, i ∉ I → ∃ (τ : ℝ) (m : Fin 7 → ℝ), (∀ j ∈ I, 0 < m j) ∧
      ∑ j ∈ I, m j = 1 ∧ ∑ j ∈ I, m j * (F.ptC j).x = (F.ptC i).x + τ * p ∧
      ∑ j ∈ I, m j * (F.ptC j).y = (F.ptC i).y + τ * q ∧
      ∑ j ∈ I, m j * (F.ptC j).z = (F.ptC i).z + τ * r) :
    IsRupert (Finset.univ.image x) := by
  classical
  obtain ⟨N, hN⟩ := F.exists_normal a1 a2 a3
  have hNpt : ∀ j : Fin 7, ⟪N, x j⟫ = ⟪N, F.base⟫ +
      (a1 * (F.ptC j).x + a2 * (F.ptC j).y + a3 * (F.ptC j).z) := by
    intro j
    rw [F.x_eq j, add_assoc, add_assoc, ← add_assoc ((F.ptC j).x • F.u1), inner_add_right]
    rw [show (F.ptC j).x • F.u1 + (F.ptC j).y • F.u2 + (F.ptC j).z • F.e =
      (F.ptC j).x • F.u1 + (F.ptC j).y • F.u2 + (F.ptC j).z • F.e from rfl]
    rw [hN]
  set W : Finset ℝ³ := I.image x with hW
  have hWV : W ⊆ Finset.univ.image x := Finset.image_subset_image (Finset.subset_univ _)
  have hWN : ∀ w ∈ W, ⟪N, w⟫ = ⟪N, F.base⟫ + c0 := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    rw [hNpt, hplane j hj]
  have hind3 : AffineIndependent ℝ ![x j0, x j1, x j2] := by
    refine affineIndependent_of_pair fun s t hst => hind s t ?_ ?_ ?_ |> fun h => h
    all_goals
      have e : s • (x j1 - x j0) + t • (x j2 - x j0) =
          (s * ((F.ptC j1).x - (F.ptC j0).x) + t * ((F.ptC j2).x - (F.ptC j0).x)) • F.u1 +
          (s * ((F.ptC j1).y - (F.ptC j0).y) + t * ((F.ptC j2).y - (F.ptC j0).y)) • F.u2 +
          (s * ((F.ptC j1).z - (F.ptC j0).z) + t * ((F.ptC j2).z - (F.ptC j0).z)) • F.e := by
        rw [F.x_eq j1, F.x_eq j0, F.x_eq j2]; module
      rw [e] at hst
      have := F.coord_zero hst
    · exact this.1
    · exact this.2.1
    · exact this.2.2
  have hu0 : ⟪N, p • F.u1 + q • F.u2 + r • F.e⟫ ≠ 0 := by
    rw [hN]; exact hnp
  refine isRupert_of_crossing (Finset.univ.image x) W hWV N (⟪N, F.base⟫ + c0) hWN
    (a := x j0) (b := x j1) (d := x j2) (Finset.mem_image_of_mem x h0)
    (Finset.mem_image_of_mem x h1) (Finset.mem_image_of_mem x h2) hind3
    (p • F.u1 + q • F.u2 + r • F.e) hu0 ?_
  intro v hv hvW
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
  have hi : i ∉ I := fun h => hvW (Finset.mem_image_of_mem x h)
  obtain ⟨τ, m, hm, hm1, hcx, hcy, hcz⟩ := hcross i hi
  have hinv : ∀ j, Function.invFun x (x j) = j := Function.leftInverse_invFun hx
  refine ⟨τ, fun w => m (Function.invFun x w), ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    simp only [hinv]
    exact hm j hj
  · rw [hW, Finset.sum_image hx.injOn]
    simp only [hinv]
    exact hm1
  · rw [hW, Finset.sum_image hx.injOn]
    simp only [hinv]
    have key : ∑ j ∈ I, m j • x j = (∑ j ∈ I, m j) • F.base +
        (∑ j ∈ I, m j * (F.ptC j).x) • F.u1 + (∑ j ∈ I, m j * (F.ptC j).y) • F.u2 +
        (∑ j ∈ I, m j * (F.ptC j).z) • F.e := by
      simp only [Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [F.x_eq j]; module
    rw [key, hm1, hcx, hcy, hcz, F.x_eq i]
    module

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

/-- Weights in the upper-left quad `0, 1, 3, 4` of `F1` (coordinates `(X, Z)`, vertices
`(0,0)`, `(t+,h+)`, `(1,0)`, `(t-,-h-)`): the generic core. -/
lemma weights_core {tp tm hp hm X Z u0 l0 : ℝ} (htp : 0 < tp) (htp1 : tp < 1) (htm : 0 < tm)
    (htm1 : tm < 1) (hhp : 0 < hp) (hhm : 0 < hm) (hu0 : 0 ≤ u0) (hl0 : 0 ≤ l0)
    (hZ : hp * u0 - hm * l0 = Z) (h3 : tp * u0 + tm * l0 < X)
    (h0 : (1 - tp) * u0 + (1 - tm) * l0 < 1 - X) :
    ∃ m0 m1 m3 m4 : ℝ, 0 < m0 ∧ 0 < m1 ∧ 0 < m3 ∧ 0 < m4 ∧ m0 + m1 + m3 + m4 = 1 ∧
      m3 + tp * m1 + tm * m4 = X ∧ hp * m1 - hm * m4 = Z := by
  set A3 := X - (tp * u0 + tm * l0) with hA3
  set A0 := 1 - X - ((1 - tp) * u0 + (1 - tm) * l0) with hA0
  have hA3p : 0 < A3 := by rw [hA3]; linarith
  have hA0p : 0 < A0 := by rw [hA0]; linarith
  set c3 := tp * hm + tm * hp with hc3
  set c0 := (1 - tp) * hm + (1 - tm) * hp with hc0
  have hc3p : 0 < c3 := by rw [hc3]; positivity
  have hc0p : 0 < c0 := by
    rw [hc0]; have := sub_pos.2 htp1; have := sub_pos.2 htm1; positivity
  have hD : 0 < A3 * c0 + A0 * c3 := by positivity
  set s := A3 * A0 / (2 * (A3 * c0 + A0 * c3)) with hs
  have hsp : 0 < s := by rw [hs]; positivity
  have hs3 : s * c3 < A3 := by
    rw [hs, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hA3p (mul_pos hA0p hc3p), mul_pos (mul_pos hA3p hA3p) hc0p]
  have hs0 : s * c0 < A0 := by
    rw [hs, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hA3p (mul_pos hA0p hc0p), mul_pos (mul_pos hA0p hA0p) hc3p]
  refine ⟨A0 - s * c0, u0 + hm * s, A3 - s * c3, l0 + hp * s, by linarith, by positivity,
    by linarith, by positivity, ?_, ?_, ?_⟩
  · rw [hA3, hA0, hc3, hc0]; ring
  · rw [hA3, hc3]; ring
  · rw [← hZ]; ring

namespace Shape09
variable (S : Shape09)

end Shape09

namespace Frame09
variable {x : Fin 7 → ℝ³} (F : Frame09 x)

end Frame09

end Minimality.CaseC09
