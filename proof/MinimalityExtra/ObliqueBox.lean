module

public import Mathlib.Data.Fin.Tuple.Sort
public import MinimalityExtra
public import MinimalityExtra.CubeBasic
public import MinimalityExtra.UnimodalOutline
public import MinimalityExtra.SectionShadow

/-!
# Boxes without a corner

Proofs of `BoxWithoutCornerHasLargeSection`, `SolidWithBoxWithoutCornerIsRupert`, `SolidNearObliqueBoxWithoutCornerIsRupert`,
`ObliqueBoxWithoutCornerIsUnimodal` and `SevenPointsNearObliqueBoxAreRupert`.

Unimodality:
- `outer_plane`, `far_plane`, `near_plane`, `base_plane`: supporting planes at the edges of the outline, nearly parallel to the faces of the exact box, with bounds.
  They need not contain faces of the solid, so the type of the solid does not matter.
- `step`: An edge between a visible and a hidden supporting plane, in the coordinates of three oblique axes.
- `Near.unimodal_of_hexagon`, `Near.unimodal_of_hub`: the outlines and the heights.
- `Near.hasInwardMotion`: the choice of the view.

Section:
- `box_unit`: a rectangle in the box with the edges `r ≤ 1`, `1`, `1` without a corner.
- `shrunk_mem`: Seven points near the corners span the box without a corner, up to a factor.
- `isRupert_of_widths`: the affine map of the solid into the rectangle.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace Minimality.ObliqueBox

/-! ### Numbers -/

theorem mulb {x y p q : ℝ} (hx : |x| ≤ p) (hy : |y| ≤ q) : |x * y| ≤ p * q := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- The plane through a cap and the two neighbors of the cap that are not the hub, in the coordinates cap, first and second other cap. -/
theorem outer_plane {ε lh lf lg a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ} (h0 : 0 < ε) (hε : ε ≤ 1 / 150) (hh : 1 ≤ lh) (hf : 1 ≤ lf)
    (hg : 1 ≤ lg) (ha1 : |a1| ≤ ε) (ha2 : |a2| ≤ ε) (ha3 : |a3| ≤ ε) (hb1 : |b1| ≤ ε) (hb2 : |b2| ≤ ε) (hb3 : |b3| ≤ ε)
    (hc1 : |c1| ≤ ε) (hc2 : |c2| ≤ ε) (hc3 : |c3| ≤ ε) :
    ∃ β γ : ℝ, |β| ≤ 1.02 * ε ∧ |γ| ≤ 1.02 * ε ∧ |β * lf| ≤ 1.02 * ε ∧ |γ * lg| ≤ 1.02 * ε ∧
      a1 + β * (lf + a2) + γ * a3 = 0 ∧ b1 + β * b2 + γ * (lg + b3) = 0 ∧ c1 + β * (lf + c2) + γ * (lg + c3) < lh := by
  have hdet : 0 < (lf + a2) * (lg + b3) - a3 * b2 := by
    have h1 := abs_le.1 (mulb ha3 hb2)
    have h2 : (149 / 150) * (149 / 150) ≤ (lf + a2) * (lg + b3) :=
      mul_le_mul (by linarith [(abs_le.1 ha2).1]) (by linarith only [hε, hg, (abs_le.1 hb3).1]) (by norm_num)
        (by linarith [(abs_le.1 ha2).1])
    nlinarith only [h0, hε, h1, h2]
  obtain ⟨β, γ, e1, e2⟩ : ∃ β γ : ℝ, a1 + β * (lf + a2) + γ * a3 = 0 ∧ b1 + β * b2 + γ * (lg + b3) = 0 := by
    obtain ⟨d, hd⟩ : ∃ d, d = (lf + a2) * (lg + b3) - a3 * b2 := ⟨_, rfl⟩
    rw [← hd] at hdet
    refine ⟨(-a1 * (lg + b3) + a3 * b1) / d, (-b1 * (lf + a2) + a1 * b2) / d, ?_, ?_⟩
    · field_simp
      linear_combination a1 * hd
    · field_simp
      linear_combination b1 * hd
  have hβ : |β| ≤ |β * lf| := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ lf)]; nlinarith only [h0, hε, hf, abs_nonneg β]
  have hγ : |γ| ≤ |γ * lg| := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ lg)]; nlinarith only [h0, hε, hg, abs_nonneg γ]
  have small : ∀ {x y : ℝ}, |y| ≤ ε → |x * y| ≤ |x| / 150 := fun {x y} hy => by
    have := mulb (le_refl |x|) (hy.trans hε); linarith
  have f1 : |β * lf| ≤ ε + |β| / 150 + |γ| / 150 := by
    have h1 := abs_le.1 (small (x := β) ha2); have h2 := abs_le.1 (small (x := γ) ha3); have h3 := abs_le.1 ha1
    rw [abs_le]; constructor <;> linarith
  have f2 : |γ * lg| ≤ ε + |β| / 150 + |γ| / 150 := by
    have h1 := abs_le.1 (small (x := β) hb2); have h2 := abs_le.1 (small (x := γ) hb3); have h3 := abs_le.1 hb1
    rw [abs_le]; constructor <;> linarith only [e2, h1, h2, h3]
  refine ⟨β, γ, by linarith, by linarith, by linarith, by linarith, e1, e2, ?_⟩
  have h1 := abs_le.1 (small (x := β) hc2)
  have h2 := abs_le.1 (small (x := γ) hc3)
  linarith [(abs_le.1 hc1).2, le_abs_self (β * lf), le_abs_self (γ * lg)]

/-- A plane that touches the solid in the edge from the cap `f` to the neighbor of the caps `f` and `g`, nearly parallel to the plane of these caps. -/
theorem far_plane {ε lh lf lg a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ} (h0 : 0 < ε) (hε : ε ≤ 1 / 150) (hh : 1 ≤ lh) (hf : 1 ≤ lf)
    (hg : 1 ≤ lg) (ha1 : |a1| ≤ ε) (ha2 : |a2| ≤ ε) (ha3 : |a3| ≤ ε) (hb1 : |b1| ≤ ε) (hb2 : |b2| ≤ ε) (hb3 : |b3| ≤ ε)
    (hc1 : |c1| ≤ ε) (hc2 : |c2| ≤ ε) (hc3 : |c3| ≤ ε) :
    ∃ b c : ℝ, 0 < b ∧ |b| ≤ 1.02 * ε ∧ |c| ≤ 1.02 * ε ∧ 0 < b * lf ∧ c * lg < b * lf ∧
      -c1 + b * (lf + c2) + c * (lg + c3) = b * lf ∧ -(lh + a1) + b * (lf + a2) + c * a3 < b * lf ∧
      -(lh + b1) + b * b2 + c * (lg + b3) < b * lf := by
  have hpos : 0 < lg + c3 := by linarith [(abs_le.1 hc3).1]
  obtain ⟨b, hb⟩ : ∃ b, b = 1.02 * ε := ⟨_, rfl⟩
  have b0 : 0 < b := by rw [hb]; positivity
  have hbb : |b| ≤ 1.02 * ε := by rw [abs_of_pos b0, hb]
  obtain ⟨c, hc⟩ : ∃ c, c * (lg + c3) = c1 - b * c2 := ⟨(c1 - b * c2) / (lg + c3), by field_simp⟩
  have small : ∀ {x y : ℝ}, |y| ≤ ε → |x * y| ≤ |x| / 150 := fun {x y} hy => by
    have := mulb (le_refl |x|) (hy.trans hε); linarith only [this]
  have hγ : |c| ≤ |c * lg| := by
    rw [abs_mul, abs_of_nonneg (by linarith only [h0, hε, hg] : 0 ≤ lg)]; nlinarith only [h0, hε, hg, abs_nonneg c]
  have f1 : |c * lg| ≤ ε + |b| / 150 + |c| / 150 := by
    have h1 := abs_le.1 (small (x := b) hc2); have h2 := abs_le.1 (small (x := c) hc3); have h3 := abs_le.1 hc1
    rw [abs_le]; constructor <;> linarith only [hc, h1, h2, h3]
  have f2 : b ≤ b * lf := by nlinarith only [h0, hε, hf, hb]
  have h1 := abs_le.1 (small (x := b) ha2)
  have h2 := abs_le.1 (small (x := c) ha3)
  have h3 := abs_le.1 (small (x := b) hb2)
  have h4 := abs_le.1 (small (x := c) hb3)
  have h5 := le_abs_self (c * lg)
  exact ⟨b, c, b0, hbb, by linarith only [h0, hbb, hγ, f1], by linarith only [h0, hb, f2],
    by linarith only [h0, hb, hbb, hγ, f1, f2, h5], by linarith only [hc],
    by linarith only [h0, hε, hh, hbb, hγ, f1, h1, h2, (abs_le.1 ha1).1],
    by linarith only [h0, hε, hh, hb, hbb, hγ, f1, f2, h3, h4, h5, (abs_le.1 hb1).1]⟩

/-- A plane that touches the solid in the edge from the hub to the cap `f`, nearly parallel to the plane of the caps `f` and `g`. -/
theorem near_plane {ε lh lg a1 a3 b1 b3 c1 c3 : ℝ} (h0 : 0 < ε) (hε : ε ≤ 1 / 150) (hh : 1 ≤ lh)
    (hg : 1 ≤ lg) (ha1 : |a1| ≤ ε) (ha3 : |a3| ≤ ε) (hb1 : |b1| ≤ ε) (hb3 : |b3| ≤ ε)
    (hc1 : |c1| ≤ ε) (hc3 : |c3| ≤ ε) :
    ∃ b : ℝ, 0 < b ∧ |b| ≤ 1.02 * ε ∧ 0 < b * lg ∧ -c1 - b * (lg + c3) < 0 ∧ -(lh + a1) - b * a3 < 0 ∧
      -(lh + b1) - b * (lg + b3) < 0 := by
  obtain ⟨b, hb⟩ : ∃ b, b = 1.02 * ε := ⟨_, rfl⟩
  have b0 : 0 < b := by rw [hb]; positivity
  have hbb : |b| = b := abs_of_pos b0
  have small : ∀ {x y : ℝ}, |y| ≤ ε → |x * y| ≤ |x| / 150 := fun {x y} hy => by
    have := mulb (le_refl |x|) (hy.trans hε); linarith
  have f2 : b ≤ b * lg := by nlinarith only [h0, hε, hg, hb]
  have h1 := abs_le.1 (small (x := b) hc3)
  have h2 := abs_le.1 (small (x := b) ha3)
  have h3 := abs_le.1 (small (x := b) hb3)
  rw [hbb] at h1 h2 h3
  exact ⟨b, b0, by rw [hbb, hb], by linarith only [h0, hb, f2], by linarith only [h0, hb, f2, h1, (abs_le.1 hc1).1],
    by linarith [(abs_le.1 ha1).1],
    by linarith [(abs_le.1 hb1).1]⟩

theorem base_bound {ε κ li lj lk x1 x2 x3 y1 y2 y3 w1 w2 w3 n1 n2 n3 : ℝ} (hε : ε ≤ 1 / 150) (hκ : 0 ≤ κ)
    (hi : 1 ≤ li) (hj : 1 ≤ lj) (hk : 1 ≤ lk) (hx1 : |x1| ≤ ε) (hx2 : |x2| ≤ ε) (hx3 : |x3| ≤ ε) (hy1 : |y1| ≤ ε)
    (hy2 : |y2| ≤ ε) (hy3 : |y3| ≤ ε) (hw1 : |w1| ≤ ε) (hw2 : |w2| ≤ ε) (hw3 : |w3| ≤ ε)
    (e1 : n1 * (li + x1) + n2 * (lj + x2) + n3 * x3 = κ) (e2 : n1 * y1 + n2 * (lj + y2) + n3 * (lk + y3) = κ)
    (e3 : n1 * (li + w1) + n2 * w2 + n3 * (lk + w3) = κ) :
    |n1 * li - κ / 2| ≤ κ / 40 ∧ |n2 * lj - κ / 2| ≤ κ / 40 ∧ |n3 * lk - κ / 2| ≤ κ / 40 := by
  have small : ∀ {n l y : ℝ}, 1 ≤ l → |y| ≤ ε → |n * y| ≤ |n * l| / 150 := fun {n l y} hl hy => by
    have h1 := mulb (le_refl |n|) (hy.trans hε)
    have h2 : |n| ≤ |n * l| := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hl] : 0 ≤ l)]; nlinarith only [hl, abs_nonneg n]
    linarith
  have a1 := abs_le.1 (small (n := n1) hi hx1)
  have a2 := abs_le.1 (small (n := n2) hj hx2)
  have a3 := abs_le.1 (small (n := n3) hk hx3)
  have b1 := abs_le.1 (small (n := n1) hi hy1)
  have b2 := abs_le.1 (small (n := n2) hj hy2)
  have b3 := abs_le.1 (small (n := n3) hk hy3)
  have c1 := abs_le.1 (small (n := n1) hi hw1)
  have c2 := abs_le.1 (small (n := n2) hj hw2)
  have c3 := abs_le.1 (small (n := n3) hk hw3)
  obtain ⟨S, hS⟩ : ∃ S, S = |n1 * li| + |n2 * lj| + |n3 * lk| := ⟨_, rfl⟩
  have d1 : |n1 * li - κ / 2| ≤ S / 100 := by rw [abs_le]; constructor <;> linarith
  have d2 : |n2 * lj - κ / 2| ≤ S / 100 := by rw [abs_le]; constructor <;> linarith
  have d3 : |n3 * lk - κ / 2| ≤ S / 100 := by rw [abs_le]; constructor <;> linarith
  have q : ∀ z : ℝ, |z| ≤ |z - κ / 2| + κ / 2 := fun z => by
    have := abs_add_le (z - κ / 2) (κ / 2)
    rwa [sub_add_cancel, abs_of_nonneg (by linarith only [hκ] : 0 ≤ κ / 2)] at this
  have hS2 : S ≤ 2 * κ := by linarith only [hκ, hS, d1, d2, d3, q (n1 * li), q (n2 * lj), q (n3 * lk)]
  exact ⟨by linarith only [hκ, d1, hS2], by linarith only [hκ, d2, hS2], by linarith only [hκ, d3, hS2]⟩

theorem base_plane {ε li lj lk x1 x2 x3 y1 y2 y3 w1 w2 w3 : ℝ} (hε : ε ≤ 1 / 150)
    (hi : 1 ≤ li) (hj : 1 ≤ lj) (hk : 1 ≤ lk) (hx1 : |x1| ≤ ε) (hx2 : |x2| ≤ ε) (hx3 : |x3| ≤ ε) (hy1 : |y1| ≤ ε)
    (hy2 : |y2| ≤ ε) (hy3 : |y3| ≤ ε) (hw1 : |w1| ≤ ε) (hw2 : |w2| ≤ ε) (hw3 : |w3| ≤ ε) :
    ∃ n1 n2 n3 : ℝ, n1 * (li + x1) + n2 * (lj + x2) + n3 * x3 = 2 ∧ n1 * y1 + n2 * (lj + y2) + n3 * (lk + y3) = 2 ∧
      n1 * (li + w1) + n2 * w2 + n3 * (lk + w3) = 2 ∧
      |n1 * li - 1| ≤ 1 / 20 ∧ |n2 * lj - 1| ≤ 1 / 20 ∧ |n3 * lk - 1| ≤ 1 / 20 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![li + x1, lj + x2, x3; y1, lj + y2, lk + y3; li + w1, w2, lk + w3]
  have hM : M.det ≠ 0 := by
    intro h
    obtain ⟨v, hv, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have r0 := congrFun h1 0
    have r1 := congrFun h1 1
    have r2 := congrFun h1 2
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.zero_apply] at r0 r1 r2
    obtain ⟨z1, z2, z3⟩ := base_bound (n1 := v 0) (n2 := v 1) (n3 := v 2) hε le_rfl hi hj hk hx1 hx2 hx3 hy1 hy2 hy3 hw1 hw2 hw3
      (by linarith only [r0]) (by linarith only [r1]) (by linarith only [r2])
    have z : ∀ {n l : ℝ}, 1 ≤ l → |n * l - 0 / 2| ≤ 0 / 40 → n = 0 := fun {n l} hl h => by
      have : n * l = 0 := by
        have := abs_nonpos_iff.1 (h.trans (by norm_num)); linarith only [this]
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · linarith only [hl, h]
    apply hv
    ext i
    fin_cases i
    exacts [z hi z1, z hj z2, z hk z3]
  let v := M⁻¹.mulVec ![2, 2, 2]
  have hv : M.mulVec v = ![2, 2, 2] := by
    simp only [v, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM), Matrix.one_mulVec]
  have r0 := congrFun hv 0
  have r1 := congrFun hv 1
  have r2 := congrFun hv 2
  simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at r0 r1 r2
  have h1 : v 0 * (li + x1) + v 1 * (lj + x2) + v 2 * x3 = 2 := by linarith only [r0]
  have h2 : v 0 * y1 + v 1 * (lj + y2) + v 2 * (lk + y3) = 2 := by linarith only [r1]
  have h3 : v 0 * (li + w1) + v 1 * w2 + v 2 * (lk + w3) = 2 := by linarith only [r2]
  obtain ⟨z1, z2, z3⟩ := base_bound hε (by norm_num) hi hj hk hx1 hx2 hx3 hy1 hy2 hy3 hw1 hw2 hw3 h1 h2 h3
  norm_num at z1 z2 z3
  exact ⟨v 0, v 1, v 2, h1, h2, h3, by linarith only [z1], by linarith only [z2], by linarith only [z3]⟩

/-! ### Oblique coordinates -/

/-- Three coordinates. -/
abbrev C3 := ℝ × ℝ × ℝ

def dt (f w : C3) : ℝ := f.1 * w.1 + f.2.1 * w.2.1 + f.2.2 * w.2.2

def cr (f g : C3) : C3 := (f.2.1 * g.2.2 - f.2.2 * g.2.1, f.2.2 * g.1 - f.1 * g.2.2, f.1 * g.2.1 - f.2.1 * g.1)

section
variable (e1 e2 e3 : ℝ³)

noncomputable def lin (w : C3) : ℝ³ := w.1 • e1 + w.2.1 • e2 + w.2.2 • e3

/-- The vector whose inner products with `e1`, `e2`, `e3` are given. -/
noncomputable def nrm (f : C3) : ℝ³ :=
  (det3 e1 e2 e3)⁻¹ • (f.1 • cross e2 e3 + f.2.1 • cross e3 e1 + f.2.2 • cross e1 e2)

variable {e1 e2 e3}

theorem inner_nrm (hD : det3 e1 e2 e3 ≠ 0) (f w : C3) : ⟪nrm e1 e2 e3 f, lin e1 e2 e3 w⟫ = dt f w := by
  have c : ∀ x y z : ℝ³, ⟪cross x y, z⟫ = det3 x y z := fun _ _ _ => rfl
  simp only [nrm, lin, real_inner_smul_left, inner_add_left, inner_add_right, real_inner_smul_right, c,
    CubeType.det3_self_left, CubeType.det3_self_right, CubeType.det3_rot e1 e2 e3, ← CubeType.det3_rot e3 e1 e2, dt]
  field_simp
  ring

theorem cross_comb (A B C : ℝ³) (x y : C3) : cross (lin A B C x) (lin A B C y) =
    lin (cross B C) (cross C A) (cross A B) (cr x y) := by
  ext i
  fin_cases i <;> simp [cross, lin, cr] <;> ring

theorem cross_cross_mid (a b c : ℝ³) : cross (cross a b) (cross b c) = det3 a b c • b := by
  ext i
  fin_cases i <;> simp [cross, det3_expand] <;> ring

theorem cross_nrm (hD : det3 e1 e2 e3 ≠ 0) (f g : C3) :
    det3 e1 e2 e3 • cross (nrm e1 e2 e3 f) (nrm e1 e2 e3 g) = lin e1 e2 e3 (cr f g) := by
  have h : ∀ f : C3, nrm e1 e2 e3 f = lin (cross e2 e3) (cross e3 e1) (cross e1 e2)
      ((det3 e1 e2 e3)⁻¹ * f.1, (det3 e1 e2 e3)⁻¹ * f.2.1, (det3 e1 e2 e3)⁻¹ * f.2.2) := by
    intro f; simp only [nrm, lin, smul_add, smul_smul]
  rw [h, h, cross_comb, cross_cross_mid, cross_cross_mid, cross_cross_mid, CubeType.det3_rot e1 e2 e3,
    ← CubeType.det3_rot e3 e1 e2]
  simp only [lin, cr, smul_add, smul_smul]
  congr 1
  · congr 1 <;> · congr 1; field_simp
  · congr 1; field_simp

theorem lin_sub (x y : C3) : lin e1 e2 e3 (x - y) = lin e1 e2 e3 x - lin e1 e2 e3 y := by
  simp only [lin, Prod.fst_sub, Prod.snd_sub]; module

theorem dt_sub (f x y : C3) : dt f (x - y) = dt f x - dt f y := by
  simp only [dt, Prod.fst_sub, Prod.snd_sub]; ring

theorem parallel {f g d : C3} (hf : dt f d = 0) (hg : dt g d = 0)
    (h : 0 < (cr f g).1 * d.1 ∨ 0 < (cr f g).2.1 * d.2.1 ∨ 0 < (cr f g).2.2 * d.2.2) :
    ∃ l : ℝ, 0 < l ∧ lin e1 e2 e3 d = l • lin e1 e2 e3 (cr f g) := by
  obtain ⟨f1, f2, f3⟩ := f
  obtain ⟨g1, g2, g3⟩ := g
  obtain ⟨d1, d2, d3⟩ := d
  simp only [dt, cr] at *
  obtain ⟨c1, hc1⟩ : ∃ c, c = f2 * g3 - f3 * g2 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c, c = f3 * g1 - f1 * g3 := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c, c = f1 * g2 - f2 * g1 := ⟨_, rfl⟩
  have h12 : d1 * c2 = d2 * c1 := by rw [hc1, hc2]; linear_combination f3 * hg - g3 * hf
  have h23 : d2 * c3 = d3 * c2 := by rw [hc3, hc2]; linear_combination f1 * hg - g1 * hf
  have h31 : d3 * c1 = d1 * c3 := by rw [hc1, hc3]; linear_combination f2 * hg - g2 * hf
  rw [← hc1, ← hc2, ← hc3] at h ⊢
  have key : ∀ {c d : ℝ}, 0 < c * d → c ≠ 0 ∧ 0 < d / c := fun {c d} h => by
    have hc : c ≠ 0 := by rintro rfl; simp at h
    refine ⟨hc, ?_⟩
    rw [show d / c = (c * d) / (c * c) by field_simp]
    exact div_pos h (mul_self_pos.2 hc)
  have fin : ∀ l, d1 = l * c1 → d2 = l * c2 → d3 = l * c3 →
      lin e1 e2 e3 (d1, d2, d3) = l • lin e1 e2 e3 (c1, c2, c3) := fun l a b c => by
    simp only [lin, a, b, c]; module
  rcases h with h | h | h
  · obtain ⟨n, p⟩ := key h
    exact ⟨_, p, fin _ (by field_simp) (by field_simp; linarith) (by field_simp; linarith)⟩
  · obtain ⟨n, p⟩ := key h
    exact ⟨_, p, fin _ (by field_simp; linarith) (by field_simp) (by field_simp; linarith)⟩
  · obtain ⟨n, p⟩ := key h
    exact ⟨_, p, fin _ (by field_simp; linarith) (by field_simp; linarith) (by field_simp)⟩

/-- The linear function `f` has the maximum `c` on the points `Q`, exactly at the points in `S`. -/
def Sup (Q : Fin 7 → C3) (f : C3) (c : ℝ) (S : Finset (Fin 7)) : Prop :=
  ∀ n, (n ∈ S → dt f (Q n) = c) ∧ (n ∉ S → dt f (Q n) < c)

noncomputable def solid (r e1 e2 e3 : ℝ³) (Q : Fin 7 → C3) : Finset ℝ³ := univ.image fun n => r + lin e1 e2 e3 (Q n)

/-- An edge between a visible and a hidden supporting plane, in oblique coordinates. The sense depends on the orientation of the axes. -/
theorem step {r v : ℝ³} {Q : Fin 7 → C3} (hD : det3 e1 e2 e3 ≠ 0) {f g t : C3} {cf cg : ℝ} {S T : Finset (Fin 7)} {x y : Fin 7}
    (hf : Sup Q f cf S) (hg : Sup Q g cg T) (hST : S ∩ T = {x, y})
    (vis : 0 < dt f t ∨ dt f t = 0 ∧ v = nrm e1 e2 e3 f) (hid : dt g t < 0)
    (h : 0 < (cr f g).1 * (Q y - Q x).1 ∨ 0 < (cr f g).2.1 * (Q y - Q x).2.1 ∨ 0 < (cr f g).2.2 * (Q y - Q x).2.2) :
    (0 < det3 e1 e2 e3 → CubeType.RimStep (solid r e1 e2 e3 Q) (lin e1 e2 e3 t) v (nrm e1 e2 e3 f) (nrm e1 e2 e3 g)
      (r + lin e1 e2 e3 (Q x)) (r + lin e1 e2 e3 (Q y))) ∧
    (det3 e1 e2 e3 < 0 → CubeType.RimStep (solid r e1 e2 e3 Q) (lin e1 e2 e3 t) v (nrm e1 e2 e3 f) (nrm e1 e2 e3 g)
      (r + lin e1 e2 e3 (Q y)) (r + lin e1 e2 e3 (Q x))) := by
  have hx : x ∈ S ∩ T := by rw [hST]; simp
  have hy : y ∈ S ∩ T := by rw [hST]; simp
  rw [mem_inter] at hx hy
  have fx := (hf x).1 hx.1
  have fy := (hf y).1 hy.1
  have gx := (hg x).1 hx.2
  have gy := (hg y).1 hy.2
  obtain ⟨l, l0, hl⟩ := parallel (e1 := e1) (e2 := e2) (e3 := e3) (d := Q y - Q x)
    (by rw [dt_sub, fx, fy, sub_self]) (by rw [dt_sub, gx, gy, sub_self]) h
  rw [← cross_nrm hD, smul_smul, lin_sub] at hl
  have mem : ∀ n, r + lin e1 e2 e3 (Q n) ∈ solid r e1 e2 e3 Q := fun n => mem_image_of_mem _ (mem_univ n)
  have le : ∀ {f : C3} {c : ℝ} {S : Finset (Fin 7)}, Sup Q f c S → ∀ n, dt f (Q n) ≤ c := fun {f c S} h n => by
    by_cases hn : n ∈ S
    · exact ((h n).1 hn).le
    · exact ((h n).2 hn).le
  have val : ∀ (f : C3) (m n : Fin 7), ⟪nrm e1 e2 e3 f, r + lin e1 e2 e3 (Q m) - (r + lin e1 e2 e3 (Q n))⟫ =
      dt f (Q m) - dt f (Q n) := fun f m n => by
    rw [add_sub_add_left_eq_sub, ← lin_sub, inner_nrm hD, dt_sub]
  have hv : CubeType.Lex ⟪nrm e1 e2 e3 f, lin e1 e2 e3 t⟫ ⟪nrm e1 e2 e3 f, v⟫ := by
    rw [inner_nrm hD]
    rcases vis with h | ⟨h, rfl⟩
    · exact Or.inl h
    · refine Or.inr ⟨h, real_inner_self_pos.2 fun h0 => ?_⟩
      have : ∀ w, dt f w = 0 := fun w => by rw [← inner_nrm hD, h0, inner_zero_left]
      obtain ⟨f1, f2, f3⟩ := f
      have a := this (1, 0, 0)
      have b := this (0, 1, 0)
      have c := this (0, 0, 1)
      simp only [dt, mul_one, mul_zero, add_zero, zero_add] at a b c
      subst a b c
      simp [cr] at *
  have hh : CubeType.Lex (-⟪nrm e1 e2 e3 g, lin e1 e2 e3 t⟫) (-⟪nrm e1 e2 e3 g, v⟫) := by
    rw [inner_nrm hD]; exact Or.inl (by linarith)
  have eq : ∀ n, dt f (Q n) = cf → dt g (Q n) = cg → n = x ∨ n = y := fun n a b => by
    have h1 : n ∈ S := by by_contra hn; exact absurd a ((hf n).2 hn).ne
    have h2 : n ∈ T := by by_contra hn; exact absurd b ((hg n).2 hn).ne
    have := mem_inter.2 ⟨h1, h2⟩
    rw [hST] at this
    simpa using this
  have all : ∀ {p : ℝ³ → Prop}, (∀ n, p (r + lin e1 e2 e3 (Q n))) → ∀ z ∈ solid r e1 e2 e3 Q, p z := fun {p} h z hz => by
    obtain ⟨n, -, rfl⟩ := mem_image.1 hz
    exact h n
  constructor
  · intro hp
    refine ⟨⟨mem x, mem y, ⟨_, mul_pos l0 hp, by rw [add_sub_add_left_eq_sub, hl]⟩, all fun n => ?_, all fun n => ?_,
      all fun n => ?_⟩, hv, hh⟩
    · rw [val, fx]; linarith [le hf n]
    · rw [val, gx]; linarith [le hg n]
    · rw [val, val, fx, gx]
      intro a b
      rcases eq n (by linarith) (by linarith) with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
  · intro hp
    refine ⟨⟨mem y, mem x, ⟨-(l * det3 e1 e2 e3), by nlinarith only [l0, hp], by rw [add_sub_add_left_eq_sub, neg_smul, ← hl, neg_sub]⟩,
      all fun n => ?_, all fun n => ?_, all fun n => ?_⟩, hv, hh⟩
    · rw [val, fy]; linarith [le hf n]
    · rw [val, gy]; linarith [le hg n]
    · rw [val, val, fy, gy]
      intro a b
      rcases eq n (by linarith) (by linarith) with rfl | rfl
      exacts [Or.inr rfl, Or.inl rfl]
end

/-- `hasInwardMotion_of_normalRim`, with the outline in one sense or in the other. -/
theorem hasInwardMotion_of_rim {V : Finset ℝ³} {u v : ℝ³} (hu : u ≠ 0) {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (n2 : (2 : ZMod k) ≠ 0) (n3 : (3 : ZMod k) ≠ 0) {r : ZMod k → ℝ³} (hinj : Function.Injective r)
    (hs : (∀ i, ∃ F G, CubeType.RimStep V u v F G (r i) (r (i + 1))) ∨ ∀ i, ∃ F G, CubeType.RimStep V u v F G (r (i + 1)) (r i))
    (hp : ∀ i j, j ≠ i → j ≠ i + 1 → i ≠ j + 1 → ⟪r (i - 1) - r i, u⟫ ≤ 0 → ⟪r (i + 1) - r i, u⟫ ≤ 0 →
      ⟪r (j - 1) - r j, u⟫ ≤ 0 → ⟪r (j + 1) - r j, u⟫ ≤ 0 → False) :
    HasInwardMotion V := by
  rcases hs with hs | hs
  · exact CubeType.hasInwardMotion_of_normalRim hu hk n2 n3 hinj hs hp
  · refine CubeType.hasInwardMotion_of_normalRim (v := v) (r := fun i => r (-i)) hu hk n2 n3 (fun i j h => neg_injective (hinj h))
      (fun i => ?_) fun i j h1 h2 h3 a b c d => ?_
    · obtain ⟨F, G, h⟩ := hs (-(i + 1))
      refine ⟨F, G, ?_⟩
      rwa [show -(i + 1) + 1 = -i by ring] at h
    · refine hp (-i) (-j) (fun h => h1 (neg_injective h)) (fun h => h3 ?_) (fun h => h2 ?_) ?_ ?_ ?_ ?_
      · linear_combination h
      · linear_combination h
      · rwa [show -i - 1 = -(i + 1) by ring]
      · rwa [show -i + 1 = -(i - 1) by ring]
      · rwa [show -j - 1 = -(j + 1) by ring]
      · rwa [show -j + 1 = -(j - 1) by ring]

/-! ### Seven points near an oblique box without a corner -/

/-- The seven points in oblique coordinates: hub, caps `1`, `2`, `3`, and the points near `1 + 2`, `2 + 3`, `1 + 3`. -/
def Q (l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 : ℝ) : Fin 7 → C3 :=
  ![(0, 0, 0), (l1, 0, 0), (0, l2, 0), (0, 0, l3), (l1 + x1, l2 + x2, x3), (y1, l2 + y2, l3 + y3), (l1 + w1, w2, l3 + w3)]

structure Near (ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 : ℝ) : Prop where
  pos : 0 < ε
  le : ε ≤ 1 / 150
  l1 : 1 ≤ l1
  l2 : 1 ≤ l2
  l3 : 1 ≤ l3
  x1 : |x1| ≤ ε
  x2 : |x2| ≤ ε
  x3 : |x3| ≤ ε
  y1 : |y1| ≤ ε
  y2 : |y2| ≤ ε
  y3 : |y3| ≤ ε
  w1 : |w1| ≤ ε
  w2 : |w2| ≤ ε
  w3 : |w3| ≤ ε

theorem seven : ∀ n : Fin 7, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by decide

section
variable {ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 : ℝ}

theorem Q0 : Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 0 = (0, 0, 0) := rfl
theorem Q1 : Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 1 = (l1, 0, 0) := rfl
theorem Q2 : Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 2 = (0, l2, 0) := rfl
theorem Q3 : Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 3 = (0, 0, l3) := rfl
theorem Q4 : Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 4 = (l1 + x1, l2 + x2, x3) := rfl
theorem Q5 : Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 5 = (y1, l2 + y2, l3 + y3) := rfl
theorem Q6 : Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 6 = (l1 + w1, w2, l3 + w3) := rfl

theorem Near.outer1 (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) : ∃ β γ : ℝ, |β| ≤ 1.02 * ε ∧ |γ| ≤ 1.02 * ε ∧
    |β * l2| ≤ 1.02 * ε ∧ |γ * l3| ≤ 1.02 * ε ∧ Sup (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) (1, β, γ) l1 {1, 4, 6} := by
  obtain ⟨β, γ, h1, h2, h3, h4, h5, h6, h7⟩ := outer_plane N.pos N.le N.l1 N.l2 N.l3 N.x1 N.x2 N.x3 N.w1 N.w2 N.w3 N.y1 N.y2 N.y3
  refine ⟨β, γ, h1, h2, h3, h4, ?_⟩
  have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  have k3 := (abs_le.1 h3).2; have k4 := (abs_le.1 h4).2; have k5 := N.le
  · intro n
    rcases seven n with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> intro hn <;>
      first
      | exact absurd hn (by decide)
      | (simp only [dt, Q0, Q1, Q2, Q3, Q4, Q5, Q6]; linarith only [p1, k3, k5, k4, h5, h7, h6])

theorem Near.outer2 (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) : ∃ β γ : ℝ, |β| ≤ 1.02 * ε ∧ |γ| ≤ 1.02 * ε ∧
    |β * l3| ≤ 1.02 * ε ∧ |γ * l1| ≤ 1.02 * ε ∧ Sup (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) (γ, 1, β) l2 {2, 4, 5} := by
  obtain ⟨β, γ, h1, h2, h3, h4, h5, h6, h7⟩ := outer_plane N.pos N.le N.l2 N.l3 N.l1 N.y2 N.y3 N.y1 N.x2 N.x3 N.x1 N.w2 N.w3 N.w1
  refine ⟨β, γ, h1, h2, h3, h4, ?_⟩
  have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  have k3 := (abs_le.1 h3).2; have k4 := (abs_le.1 h4).2; have k5 := N.le
  · intro n
    rcases seven n with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> intro hn <;>
      first
      | exact absurd hn (by decide)
      | (simp only [dt, Q0, Q1, Q2, Q3, Q4, Q5, Q6]; linarith only [p2, k4, k5, k3, h6, h5, h7])

theorem Near.outer3 (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) : ∃ β γ : ℝ, |β| ≤ 1.02 * ε ∧ |γ| ≤ 1.02 * ε ∧
    |β * l1| ≤ 1.02 * ε ∧ |γ * l2| ≤ 1.02 * ε ∧ Sup (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) (β, γ, 1) l3 {3, 5, 6} := by
  obtain ⟨β, γ, h1, h2, h3, h4, h5, h6, h7⟩ := outer_plane N.pos N.le N.l3 N.l1 N.l2 N.w3 N.w1 N.w2 N.y3 N.y1 N.y2 N.x3 N.x1 N.x2
  refine ⟨β, γ, h1, h2, h3, h4, ?_⟩
  have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  have k3 := (abs_le.1 h3).2; have k4 := (abs_le.1 h4).2; have k5 := N.le
  · intro n
    rcases seven n with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> intro hn <;>
      first
      | exact absurd hn (by decide)
      | (simp only [dt, Q0, Q1, Q2, Q3, Q4, Q5, Q6]; linarith only [p3, k3, k5, k4, h7, h6, h5])

theorem Near.far31 (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) : ∃ b c : ℝ, |b| ≤ 1.02 * ε ∧ |c| ≤ 1.02 * ε ∧
    Sup (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) (b, c, -1) (b * l1) {1, 4} := by
  obtain ⟨b, c, h0, h1, h2, h3, h4, h5, h6, h7⟩ := far_plane N.pos N.le N.l3 N.l1 N.l2 N.w3 N.w1 N.w2 N.y3 N.y1 N.y2 N.x3 N.x1 N.x2
  refine ⟨b, c, h1, h2, ?_⟩
  have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  · intro n
    rcases seven n with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> intro hn <;>
      first
      | exact absurd hn (by decide)
      | (simp only [dt, Q0, Q1, Q2, Q3, Q4, Q5, Q6]; linarith only [h3, h4, p3, h5, h7, h6])

theorem Near.far32 (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) : ∃ b c : ℝ, |b| ≤ 1.02 * ε ∧ |c| ≤ 1.02 * ε ∧
    Sup (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) (c, b, -1) (b * l2) {2, 4} := by
  obtain ⟨b, c, h0, h1, h2, h3, h4, h5, h6, h7⟩ := far_plane N.pos N.le N.l3 N.l2 N.l1 N.y3 N.y2 N.y1 N.w3 N.w2 N.w1 N.x3 N.x2 N.x1
  refine ⟨b, c, h1, h2, ?_⟩
  have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  · intro n
    rcases seven n with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> intro hn <;>
      first
      | exact absurd hn (by decide)
      | (simp only [dt, Q0, Q1, Q2, Q3, Q4, Q5, Q6]; linarith only [h3, h4, p3, h5, h6, h7])

theorem Near.far12 (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) : ∃ b c : ℝ, |b| ≤ 1.02 * ε ∧ |c| ≤ 1.02 * ε ∧
    Sup (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) (-1, b, c) (b * l2) {2, 5} := by
  obtain ⟨b, c, h0, h1, h2, h3, h4, h5, h6, h7⟩ := far_plane N.pos N.le N.l1 N.l2 N.l3 N.x1 N.x2 N.x3 N.w1 N.w2 N.w3 N.y1 N.y2 N.y3
  refine ⟨b, c, h1, h2, ?_⟩
  have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  · intro n
    rcases seven n with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> intro hn <;>
      first
      | exact absurd hn (by decide)
      | (simp only [dt, Q0, Q1, Q2, Q3, Q4, Q5, Q6]; linarith only [h3, p1, h4, h6, h5, h7])

theorem Near.far13 (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) : ∃ b c : ℝ, |b| ≤ 1.02 * ε ∧ |c| ≤ 1.02 * ε ∧
    Sup (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) (-1, c, b) (b * l3) {3, 5} := by
  obtain ⟨b, c, h0, h1, h2, h3, h4, h5, h6, h7⟩ := far_plane N.pos N.le N.l1 N.l3 N.l2 N.w1 N.w3 N.w2 N.x1 N.x3 N.x2 N.y1 N.y3 N.y2
  refine ⟨b, c, h1, h2, ?_⟩
  have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  · intro n
    rcases seven n with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> intro hn <;>
      first
      | exact absurd hn (by decide)
      | (simp only [dt, Q0, Q1, Q2, Q3, Q4, Q5, Q6]; linarith only [h3, p1, h4, h7, h5, h6])

theorem Near.far23 (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) : ∃ b c : ℝ, |b| ≤ 1.02 * ε ∧ |c| ≤ 1.02 * ε ∧
    Sup (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) (c, -1, b) (b * l3) {3, 6} := by
  obtain ⟨b, c, h0, h1, h2, h3, h4, h5, h6, h7⟩ := far_plane N.pos N.le N.l2 N.l3 N.l1 N.y2 N.y3 N.y1 N.x2 N.x3 N.x1 N.w2 N.w3 N.w1
  refine ⟨b, c, h1, h2, ?_⟩
  have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  · intro n
    rcases seven n with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> intro hn <;>
      first
      | exact absurd hn (by decide)
      | (simp only [dt, Q0, Q1, Q2, Q3, Q4, Q5, Q6]; linarith only [h3, h4, p2, h7, h6, h5])

theorem Near.far21 (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) : ∃ b c : ℝ, |b| ≤ 1.02 * ε ∧ |c| ≤ 1.02 * ε ∧
    Sup (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) (b, -1, c) (b * l1) {1, 6} := by
  obtain ⟨b, c, h0, h1, h2, h3, h4, h5, h6, h7⟩ := far_plane N.pos N.le N.l2 N.l1 N.l3 N.x2 N.x1 N.x3 N.y2 N.y1 N.y3 N.w2 N.w1 N.w3
  refine ⟨b, c, h1, h2, ?_⟩
  have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  · intro n
    rcases seven n with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> intro hn <;>
      first
      | exact absurd hn (by decide)
      | (simp only [dt, Q0, Q1, Q2, Q3, Q4, Q5, Q6]; linarith only [h3, p2, h4, h6, h7, h5])

theorem Near.near12 (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) : ∃ b : ℝ, |b| ≤ 1.02 * ε ∧ Sup (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) (-1, 0, -b) 0 {0, 2} := by
  obtain ⟨b, h0, h1, h2, h3, h4, h5⟩ := near_plane N.pos N.le N.l1 N.l3 N.x1 N.x3 N.w1 N.w3 N.y1 N.y3
  refine ⟨b, h1, ?_⟩
  have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  · intro n
    rcases seven n with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> intro hn <;>
      first
      | exact absurd hn (by decide)
      | (simp only [dt, Q0, Q1, Q2, Q3, Q4, Q5, Q6]; linarith only [p1, h2, h4, h3, h5])

theorem Near.near13 (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) : ∃ b : ℝ, |b| ≤ 1.02 * ε ∧ Sup (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) (-1, -b, 0) 0 {0, 3} := by
  obtain ⟨b, h0, h1, h2, h3, h4, h5⟩ := near_plane N.pos N.le N.l1 N.l2 N.w1 N.w2 N.x1 N.x2 N.y1 N.y2
  refine ⟨b, h1, ?_⟩
  have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  · intro n
    rcases seven n with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> intro hn <;>
      first
      | exact absurd hn (by decide)
      | (simp only [dt, Q0, Q1, Q2, Q3, Q4, Q5, Q6]; linarith only [p1, h2, h5, h3, h4])

theorem Near.near23 (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) : ∃ b : ℝ, |b| ≤ 1.02 * ε ∧ Sup (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) (-b, -1, 0) 0 {0, 3} := by
  obtain ⟨b, h0, h1, h2, h3, h4, h5⟩ := near_plane N.pos N.le N.l2 N.l1 N.y2 N.y1 N.x2 N.x1 N.w2 N.w1
  refine ⟨b, h1, ?_⟩
  have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  · intro n
    rcases seven n with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> intro hn <;>
      first
      | exact absurd hn (by decide)
      | (simp only [dt, Q0, Q1, Q2, Q3, Q4, Q5, Q6]; linarith only [h2, p2, h5, h4, h3])

theorem Near.near32 (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) : ∃ b : ℝ, |b| ≤ 1.02 * ε ∧ Sup (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) (-b, 0, -1) 0 {0, 2} := by
  obtain ⟨b, h0, h1, h2, h3, h4, h5⟩ := near_plane N.pos N.le N.l3 N.l1 N.y3 N.y1 N.w3 N.w1 N.x3 N.x1
  refine ⟨b, h1, ?_⟩
  have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  · intro n
    rcases seven n with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> intro hn <;>
      first
      | exact absurd hn (by decide)
      | (simp only [dt, Q0, Q1, Q2, Q3, Q4, Q5, Q6]; linarith only [h2, p3, h3, h4, h5])

theorem Near.base (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) : ∃ n1 n2 n3 : ℝ, |n1 * l1 - 1| ≤ 1 / 20 ∧ |n2 * l2 - 1| ≤ 1 / 20 ∧ |n3 * l3 - 1| ≤ 1 / 20 ∧
    Sup (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) (n1, n2, n3) 2 {4, 5, 6} := by
  obtain ⟨n1, n2, n3, h1, h2, h3, h4, h5, h6⟩ := base_plane N.le N.l1 N.l2 N.l3 N.x1 N.x2 N.x3 N.y1 N.y2 N.y3 N.w1 N.w2 N.w3
  refine ⟨n1, n2, n3, h4, h5, h6, ?_⟩
  have k4 := (abs_le.1 h4).2; have k5 := (abs_le.1 h5).2; have k6 := (abs_le.1 h6).2
  · intro n
    rcases seven n with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> intro hn <;>
      first
      | exact absurd hn (by decide)
      | (simp only [dt, Q0, Q1, Q2, Q3, Q4, Q5, Q6]; linarith only [k4, k5, k6, h1, h2, h3])


theorem Near.injective (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) :
    Function.Injective (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) := by
  obtain ⟨_, _, _, _, _, _, h1⟩ := N.outer1
  obtain ⟨_, _, _, _, _, _, h2⟩ := N.outer2
  obtain ⟨_, _, _, _, _, _, h3⟩ := N.outer3
  have key : ∀ {f : C3} {c : ℝ} {S : Finset (Fin 7)}, Sup (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) f c S →
      ∀ m n, Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 m = Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 n → m ∈ S → n ∈ S := by
    intro f c S h m n e hm
    by_contra hn
    have a := (h m).1 hm
    rw [e] at a
    exact absurd a ((h n).2 hn).ne
  intro m n e
  have a1 := key h1 m n e; have b1 := key h1 n m e.symm
  have a2 := key h2 m n e; have b2 := key h2 n m e.symm
  have a3 := key h3 m n e; have b3 := key h3 n m e.symm
  have fin : ∀ m n : Fin 7, decide (m ∈ ({1, 4, 6} : Finset (Fin 7))) = decide (n ∈ ({1, 4, 6} : Finset (Fin 7))) →
      decide (m ∈ ({2, 4, 5} : Finset (Fin 7))) = decide (n ∈ ({2, 4, 5} : Finset (Fin 7))) →
      decide (m ∈ ({3, 5, 6} : Finset (Fin 7))) = decide (n ∈ ({3, 5, 6} : Finset (Fin 7))) → m = n := by decide
  exact fin m n (decide_eq_decide.2 ⟨a1, b1⟩) (decide_eq_decide.2 ⟨a2, b2⟩) (decide_eq_decide.2 ⟨a3, b3⟩)

theorem lin_injective {e1 e2 e3 : ℝ³} (hD : det3 e1 e2 e3 ≠ 0) : Function.Injective (lin e1 e2 e3) := by
  intro x y h
  have k : ∀ f, dt f x = dt f y := fun f => by rw [← inner_nrm hD, h, inner_nrm hD]
  have a := k (1, 0, 0)
  have b := k (0, 1, 0)
  have c := k (0, 0, 1)
  simp only [dt] at a b c
  exact Prod.ext (by linarith only [a]) (Prod.ext (by linarith only [b]) (by linarith))

/-- An outline given by the numbers of its corners. All peaks are among two neighbors `p` and `p + 1`. -/
theorem hasInwardMotion_of_list {r e1 e2 e3 v : ℝ³} {P : Fin 7 → C3} (hD : det3 e1 e2 e3 ≠ 0) (hP : Function.Injective P)
    {t d : C3} (ht : t ≠ 0) {q : ℝ} (hq : 0 < q) (hd : ∀ w, ⟪lin e1 e2 e3 w, lin e1 e2 e3 t⟫ = q * dt d w)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (n2 : (2 : ZMod k) ≠ 0) (n3 : (3 : ZMod k) ≠ 0) {idx : ZMod k → Fin 7} (hidx : Function.Injective idx)
    (hs : ∀ i, ∃ F G, (0 < det3 e1 e2 e3 → CubeType.RimStep (solid r e1 e2 e3 P) (lin e1 e2 e3 t) v F G
      (r + lin e1 e2 e3 (P (idx i))) (r + lin e1 e2 e3 (P (idx (i + 1))))) ∧
      (det3 e1 e2 e3 < 0 → CubeType.RimStep (solid r e1 e2 e3 P) (lin e1 e2 e3 t) v F G
      (r + lin e1 e2 e3 (P (idx (i + 1)))) (r + lin e1 e2 e3 (P (idx i))))) (p : ZMod k)
    {h : ZMod k → ℝ} (hh : ∀ i, dt d (P (idx i)) = h i)
    (hp : ∀ i, h (i - 1) ≤ h i → h (i + 1) ≤ h i → i = p ∨ i = p + 1) :
    HasInwardMotion (solid r e1 e2 e3 P) := by
  have cmp : ∀ m n, ⟪(r + lin e1 e2 e3 (P m)) - (r + lin e1 e2 e3 (P n)), lin e1 e2 e3 t⟫ ≤ 0 →
      dt d (P m) ≤ dt d (P n) := fun m n h => by
    rw [add_sub_add_left_eq_sub, inner_sub_left, hd, hd, ← mul_sub] at h
    by_contra hc
    push Not at hc
    linarith only [h, mul_pos hq (sub_pos.2 hc)]
  refine hasInwardMotion_of_rim (u := lin e1 e2 e3 t) (v := v) (r := fun i => r + lin e1 e2 e3 (P (idx i))) ?_ hk n2 n3 ?_ ?_ ?_
  · intro h
    apply ht
    apply lin_injective hD
    rw [h]
    simp [lin]
  · intro i j h
    exact hidx (hP (lin_injective hD (add_left_cancel h)))
  · rcases lt_or_gt_of_ne hD with h | h
    · refine Or.inr fun i => ?_
      obtain ⟨F, G, -, h2⟩ := hs i
      exact ⟨F, G, h2 h⟩
    · refine Or.inl fun i => ?_
      obtain ⟨F, G, h1, -⟩ := hs i
      exact ⟨F, G, h1 h⟩
  · intro i j h1 h2 h3 a b c d
    have cmp' : ∀ m n, ⟪(r + lin e1 e2 e3 (P (idx m))) - (r + lin e1 e2 e3 (P (idx n))), lin e1 e2 e3 t⟫ ≤ 0 → h m ≤ h n :=
      fun m n z => by rw [← hh, ← hh]; exact cmp _ _ z
    rcases hp i (cmp' _ _ a) (cmp' _ _ b) with rfl | rfl <;> rcases hp j (cmp' _ _ c) (cmp' _ _ d) with rfl | rfl
    exacts [h1 rfl, h2 rfl, h3 rfl, h1 rfl]

/-- The heights of the seven points, with a bound `η` for the influence of the errors. -/
theorem Near.heights (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) {d1 d2 d3 η : ℝ} (hη : ε * (|d1| + |d2| + |d3|) ≤ η) :
    (|dt (d1, d2, d3) (x1, x2, x3)| ≤ η ∧ |dt (d1, d2, d3) (y1, y2, y3)| ≤ η ∧ |dt (d1, d2, d3) (w1, w2, w3)| ≤ η) := by
  have key : ∀ {a b c : ℝ}, |a| ≤ ε → |b| ≤ ε → |c| ≤ ε → |dt (d1, d2, d3) (a, b, c)| ≤ η := fun {a b c} ha hb hc => by
    have h1 := mulb (le_refl |d1|) ha
    have h2 := mulb (le_refl |d2|) hb
    have h3 := mulb (le_refl |d3|) hc
    have := abs_add_three (d1 * a) (d2 * b) (d3 * c)
    simp only [dt]
    linarith
  exact ⟨key N.x1 N.x2 N.x3, key N.y1 N.y2 N.y3, key N.w1 N.w2 N.w3⟩

theorem base_comp {l n n' γ : ℝ} (hl : 1 ≤ l) (h : |n * l - 1| ≤ 1 / 20) (hn : |n'| ≤ 11 / 10) (hγ : |γ * l| ≤ 1 / 100) :
    0 < n - γ * n' := by
  have h1 := (abs_le.1 (mulb hγ hn)).2
  have h2 := (abs_le.1 h).1
  have h3 : 0 < (n - γ * n') * l := by linarith only [h1, h2]
  exact pos_of_mul_pos_left h3 (by linarith only [hl])

theorem base_abs {l n : ℝ} (hl : 1 ≤ l) (h : |n * l - 1| ≤ 1 / 20) : |n| ≤ 11 / 10 := by
  have h1 := abs_le.1 h
  have h2 : |n| ≤ |n * l| := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hl] : 0 ≤ l)]; nlinarith only [hl, abs_nonneg n]
  refine h2.trans (abs_le.2 ⟨by linarith, by linarith only [h1]⟩)

/-- An error term in a comparison of signs. -/
theorem vis {β γ x y T : ℝ} (p0 : 0 < ε) (hβ : |β| ≤ 1.02 * ε) (hγ : |γ| ≤ 1.02 * ε) (hx : |x| ≤ 11 / 200) (hy : |y| ≤ 1)
    (hT : 5 / 4 * ε ≤ T) : -T < β * x + γ * y ∧ β * x + γ * y < T := by
  have h1 := abs_le.1 (mulb hβ hx)
  have h2 := abs_le.1 (mulb hγ hy)
  constructor <;> linarith only [p0, h1.1, h1.2, h2.1, h2.2, hT]

theorem prod_lt {β γ : ℝ} (pe : ε ≤ 1 / 150) (hβ : |β| ≤ 1.02 * ε) (hγ : |γ| ≤ 1.02 * ε) : -1 < β * γ ∧ β * γ < 1 := by
  have h := abs_le.1 (mulb (hβ.trans (by linarith only [pe] : 1.02 * ε ≤ 1 / 100))
    (hγ.trans (by linarith only [pe] : 1.02 * ε ≤ 1 / 100)))
  constructor <;> linarith only [h.1, h.2]

theorem len_pos {l x y : ℝ} (pe : ε ≤ 1 / 150) (hl : 1 ≤ l) (hx : |x| ≤ ε) (hy : |y| ≤ ε) : 0 < l + x - y := by
  linarith only [pe, hl, (abs_le.1 hx).1, (abs_le.1 hy).2]

/-- An edge of the outline, for both orientations. -/
def Edge (P : Fin 7 → C3) (r e1 e2 e3 : ℝ³) (t : C3) (v : ℝ³) (x y : Fin 7) : Prop :=
  ∃ F G, (0 < det3 e1 e2 e3 → CubeType.RimStep (solid r e1 e2 e3 P) (lin e1 e2 e3 t) v F G
      (r + lin e1 e2 e3 (P x)) (r + lin e1 e2 e3 (P y))) ∧
    (det3 e1 e2 e3 < 0 → CubeType.RimStep (solid r e1 e2 e3 P) (lin e1 e2 e3 t) v F G
      (r + lin e1 e2 e3 (P y)) (r + lin e1 e2 e3 (P x)))

theorem Near.edge14 (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) {r e1 e2 e3 : ℝ³} (hD : det3 e1 e2 e3 ≠ 0)
    {t1 s : ℝ} (tp : 5 / 4 * ε ≤ t1) (ht : |t1| ≤ 11 / 200) (s0 : |s| ≤ 11 / 200) (v : ℝ³) :
    Edge (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) r e1 e2 e3 (t1, s, 1) v 1 4 := by
  have p0 := N.pos; have pe := N.le; have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  have o : |(1 : ℝ)| ≤ 1 := by norm_num
  have z : |(0 : ℝ)| ≤ 1 := by norm_num
  have z' : |(0 : ℝ)| ≤ 11 / 200 := by norm_num
  have eu : 5 / 4 * ε ≤ 1 := by linarith only [p0, pe]
  obtain ⟨β1, γ1, b1, c1, -, -, o1⟩ := N.outer1
  obtain ⟨b, c, k, m, f⟩ := N.far31
  exact ⟨_, _, step hD o1 f (by decide) (Or.inl (by simp only [dt]; linarith only [(vis p0 b1 c1 s0 o tp).1]))
    (by simp only [dt]; linarith only [(vis p0 k m ht (s0.trans (by norm_num)) eu).2])
    (Or.inr (Or.inl (by simp only [cr, Q1, Q4, Prod.fst_sub, Prod.snd_sub]; exact mul_pos (by linarith only [(prod_lt pe c1 k).1]) (by linarith only [len_pos pe p2 N.x2 (show |(0 : ℝ)| ≤ ε by simpa using p0.le)]))))⟩

theorem Near.edge42 (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) {r e1 e2 e3 : ℝ³} (hD : det3 e1 e2 e3 ≠ 0)
    {t1 s : ℝ} (hs : 5 / 4 * ε ≤ s) (ht : |t1| ≤ 11 / 200) (s0 : |s| ≤ 11 / 200) (v : ℝ³) :
    Edge (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) r e1 e2 e3 (t1, s, 1) v 4 2 := by
  have p0 := N.pos; have pe := N.le; have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  have o : |(1 : ℝ)| ≤ 1 := by norm_num
  have z : |(0 : ℝ)| ≤ 1 := by norm_num
  have z' : |(0 : ℝ)| ≤ 11 / 200 := by norm_num
  have eu : 5 / 4 * ε ≤ 1 := by linarith only [p0, pe]
  obtain ⟨β2, γ2, b2, c2, -, -, o2⟩ := N.outer2
  obtain ⟨b, c, k, m, f⟩ := N.far32
  exact ⟨_, _, step hD o2 f (by decide) (Or.inl (by simp only [dt]; linarith only [(vis p0 c2 b2 ht o hs).1]))
    (by simp only [dt]; linarith only [(vis p0 m k ht (s0.trans (by norm_num)) eu).2])
    (Or.inl (by simp only [cr, Q2, Q4, Prod.fst_sub]; exact mul_pos_of_neg_of_neg (by linarith only [(prod_lt pe b2 k).1]) (by linarith only [len_pos pe p1 N.x1 (show |(0 : ℝ)| ≤ ε by simpa using p0.le)])))⟩

theorem Near.edge25 (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) {r e1 e2 e3 : ℝ³} (hD : det3 e1 e2 e3 ≠ 0)
    {t1 s : ℝ} (hs : 5 / 4 * ε ≤ s) (tp : 5 / 4 * ε ≤ t1) (ht : |t1| ≤ 11 / 200) (s0 : |s| ≤ 11 / 200) (v : ℝ³) :
    Edge (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) r e1 e2 e3 (t1, s, 1) v 2 5 := by
  have p0 := N.pos; have pe := N.le; have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  have o : |(1 : ℝ)| ≤ 1 := by norm_num
  have z : |(0 : ℝ)| ≤ 1 := by norm_num
  have z' : |(0 : ℝ)| ≤ 11 / 200 := by norm_num
  have eu : 5 / 4 * ε ≤ 1 := by linarith only [p0, pe]
  obtain ⟨β2, γ2, b2, c2, -, -, o2⟩ := N.outer2
  obtain ⟨b, c, k, m, f⟩ := N.far12
  exact ⟨_, _, step hD o2 f (by decide) (Or.inl (by simp only [dt]; linarith only [(vis p0 c2 b2 ht o hs).1]))
    (by simp only [dt]; linarith only [(vis p0 k m s0 o tp).2])
    (Or.inr (Or.inr (by simp only [cr, Q2, Q5, Prod.snd_sub]; exact mul_pos (by linarith only [(prod_lt pe c2 k).1]) (by linarith only [len_pos pe p3 N.y3 (show |(0 : ℝ)| ≤ ε by simpa using p0.le)]))))⟩

theorem Near.edge53 (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) {r e1 e2 e3 : ℝ³} (hD : det3 e1 e2 e3 ≠ 0)
    {t1 s : ℝ} (tp : 5 / 4 * ε ≤ t1) (ht : |t1| ≤ 11 / 200) (s0 : |s| ≤ 11 / 200) (v : ℝ³) :
    Edge (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) r e1 e2 e3 (t1, s, 1) v 5 3 := by
  have p0 := N.pos; have pe := N.le; have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  have o : |(1 : ℝ)| ≤ 1 := by norm_num
  have z : |(0 : ℝ)| ≤ 1 := by norm_num
  have z' : |(0 : ℝ)| ≤ 11 / 200 := by norm_num
  have eu : 5 / 4 * ε ≤ 1 := by linarith only [pe]
  obtain ⟨β3, γ3, b3, c3, -, -, o3⟩ := N.outer3
  obtain ⟨b, c, k, m, f⟩ := N.far13
  exact ⟨_, _, step hD o3 f (by decide) (Or.inl (by simp only [dt]; linarith only [(vis p0 b3 c3 ht (s0.trans (by norm_num)) eu).1]))
    (by simp only [dt]; linarith only [(vis p0 m k s0 o tp).2])
    (Or.inr (Or.inl (by simp only [cr, Q3, Q5, Prod.fst_sub, Prod.snd_sub]; exact mul_pos_of_neg_of_neg (by linarith only [(prod_lt pe b3 k).1]) (by linarith only [len_pos pe p2 N.y2 (show |(0 : ℝ)| ≤ ε by simpa using p0.le)]))))⟩

theorem Near.edge36 (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) {r e1 e2 e3 : ℝ³} (hD : det3 e1 e2 e3 ≠ 0)
    {t1 s : ℝ} (hs : 5 / 4 * ε ≤ s) (ht : |t1| ≤ 11 / 200) (s0 : |s| ≤ 11 / 200) (v : ℝ³) :
    Edge (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) r e1 e2 e3 (t1, s, 1) v 3 6 := by
  have p0 := N.pos; have pe := N.le; have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  have o : |(1 : ℝ)| ≤ 1 := by norm_num
  have z : |(0 : ℝ)| ≤ 1 := by norm_num
  have z' : |(0 : ℝ)| ≤ 11 / 200 := by norm_num
  have eu : 5 / 4 * ε ≤ 1 := by linarith only [p0, pe]
  obtain ⟨β3, γ3, b3, c3, -, -, o3⟩ := N.outer3
  obtain ⟨b, c, k, m, f⟩ := N.far23
  exact ⟨_, _, step hD o3 f (by decide) (Or.inl (by simp only [dt]; linarith only [(vis p0 b3 c3 ht (s0.trans (by norm_num)) eu).1]))
    (by simp only [dt]; linarith only [(vis p0 m k ht o hs).2])
    (Or.inl (by simp only [cr, Q3, Q6, Prod.fst_sub]; exact mul_pos (by linarith only [(prod_lt pe c3 k).1]) (by linarith only [len_pos pe p1 N.w1 (show |(0 : ℝ)| ≤ ε by simpa using p0.le)])))⟩

theorem Near.edge61 (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) {r e1 e2 e3 : ℝ³} (hD : det3 e1 e2 e3 ≠ 0)
    {t1 s : ℝ} (hs : 5 / 4 * ε ≤ s) (tp : 5 / 4 * ε ≤ t1) (ht : |t1| ≤ 11 / 200) (s0 : |s| ≤ 11 / 200) (v : ℝ³) :
    Edge (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) r e1 e2 e3 (t1, s, 1) v 6 1 := by
  have p0 := N.pos; have pe := N.le; have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  have o : |(1 : ℝ)| ≤ 1 := by norm_num
  have z : |(0 : ℝ)| ≤ 1 := by norm_num
  have z' : |(0 : ℝ)| ≤ 11 / 200 := by norm_num
  have eu : 5 / 4 * ε ≤ 1 := by linarith only [p0, pe]
  obtain ⟨β1, γ1, b1, c1, -, -, o1⟩ := N.outer1
  obtain ⟨b, c, k, m, f⟩ := N.far21
  exact ⟨_, _, step hD o1 f (by decide) (Or.inl (by simp only [dt]; linarith only [(vis p0 b1 c1 s0 o tp).1]))
    (by simp only [dt]; linarith only [(vis p0 k m ht o hs).2])
    (Or.inr (Or.inr (by simp only [cr, Q1, Q6, Prod.snd_sub]; exact mul_pos_of_neg_of_neg (by linarith only [(prod_lt pe b1 k).1]) (by linarith only [len_pos pe p3 N.w3 (show |(0 : ℝ)| ≤ ε by simpa using p0.le)]))))⟩

theorem Near.edge03 (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) {r e1 e2 e3 : ℝ³} (hD : det3 e1 e2 e3 ≠ 0)
    {t1 s : ℝ} (tn : 5 / 4 * ε ≤ -t1) (hs : 5 / 4 * ε ≤ s) (ht : |t1| ≤ 11 / 200) (s0 : |s| ≤ 11 / 200) (v : ℝ³) :
    Edge (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) r e1 e2 e3 (t1, s, 1) v 0 3 := by
  have p0 := N.pos; have pe := N.le; have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  have o : |(1 : ℝ)| ≤ 1 := by norm_num
  have z : |(0 : ℝ)| ≤ 1 := by norm_num
  have z' : |(0 : ℝ)| ≤ 11 / 200 := by norm_num
  have eu : 5 / 4 * ε ≤ 1 := by linarith only [pe]
  obtain ⟨b, k, f⟩ := N.near13
  obtain ⟨c, m, g⟩ := N.near23
  exact ⟨_, _, step hD f g (by decide) (Or.inl (by simp only [dt]; linarith only [(vis p0 k k s0 z tn).2]))
    (by simp only [dt]; linarith only [(vis p0 m m ht z hs).1])
    (Or.inr (Or.inr (by simp only [cr, Q0, Q3, Prod.snd_sub]; exact mul_pos (by linarith only [(prod_lt pe k m).2]) (by linarith only [p3]))))⟩

theorem Near.edge20 (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) {r e1 e2 e3 : ℝ³} (hD : det3 e1 e2 e3 ≠ 0)
    {t1 s : ℝ} (tn : 5 / 4 * ε ≤ -t1) (ht : |t1| ≤ 11 / 200) (v : ℝ³) :
    Edge (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) r e1 e2 e3 (t1, s, 1) v 2 0 := by
  have p0 := N.pos; have pe := N.le; have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  have o : |(1 : ℝ)| ≤ 1 := by norm_num
  have z : |(0 : ℝ)| ≤ 1 := by norm_num
  have z' : |(0 : ℝ)| ≤ 11 / 200 := by norm_num
  have eu : 5 / 4 * ε ≤ 1 := by linarith only [pe]
  obtain ⟨b, k, f⟩ := N.near12
  obtain ⟨c, m, g⟩ := N.near32
  exact ⟨_, _, step hD f g (by decide) (Or.inl (by simp only [dt]; linarith only [(vis p0 k k z' o tn).2]))
    (by simp only [dt]; linarith only [(vis p0 m m ht z eu).1])
    (Or.inr (Or.inl (by simp only [cr, Q0, Q2, Prod.fst_sub, Prod.snd_sub]; exact mul_pos_of_neg_of_neg (by linarith only [(prod_lt pe k m).2]) (by linarith only [p2]))))⟩

/-- The outline with six corners: All three axes are seen from the outside, and one of the caps `1`, `2` is lower than the hub. -/
theorem Near.unimodal_of_hexagon (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) {r e1 e2 e3 : ℝ³} (hD : det3 e1 e2 e3 ≠ 0)
    {s d1 d2 d3 q η : ℝ} (hs : 5 / 4 * ε ≤ s) (hs2 : s ≤ 11 / 200) (hq : 0 < q)
    (hd : ∀ w, ⟪lin e1 e2 e3 w, lin e1 e2 e3 (5 / 4 * ε, s, 1)⟫ = q * dt (d1, d2, d3) w)
    (hη : ε * (|d1| + |d2| + |d3|) ≤ η) (h1 : η < |d1|) (h2 : η < |d2|) (h3 : η < d3) (hneg : d1 < 0 ∨ d2 < 0) :
    HasInwardMotion (solid r e1 e2 e3 (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3)) := by
  have p0 := N.pos; have pe := N.le; have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  have s0 : |s| ≤ 11 / 200 := by rw [abs_of_nonneg (by linarith only [hs, p0])]; exact hs2
  have τ0 : |5 / 4 * ε| ≤ 11 / 200 := by rw [abs_of_nonneg (by linarith only [p0])]; linarith only [p0, pe]
  obtain ⟨ex, ey, ew⟩ := N.heights hη
  have H1 : dt (d1, d2, d3) (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 1) = d1 * l1 := by simp only [dt, Q1]; ring
  have H2 : dt (d1, d2, d3) (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 2) = d2 * l2 := by simp only [dt, Q2]; ring
  have H3 : dt (d1, d2, d3) (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 3) = d3 * l3 := by simp only [dt, Q3]; ring
  have H4 : dt (d1, d2, d3) (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 4) = d1 * l1 + d2 * l2 + dt (d1, d2, d3) (x1, x2, x3) := by
    simp only [dt, Q4]; ring
  have H5 : dt (d1, d2, d3) (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 5) = d2 * l2 + d3 * l3 + dt (d1, d2, d3) (y1, y2, y3) := by
    simp only [dt, Q5]; ring
  have H6 : dt (d1, d2, d3) (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 6) = d1 * l1 + d3 * l3 + dt (d1, d2, d3) (w1, w2, w3) := by
    simp only [dt, Q6]; ring
  generalize dt (d1, d2, d3) (x1, x2, x3) = X at ex H4
  generalize dt (d1, d2, d3) (y1, y2, y3) = Y at ey H5
  generalize dt (d1, d2, d3) (w1, w2, w3) = W at ew H6
  obtain ⟨X1, X2⟩ := abs_le.1 ex
  obtain ⟨Y1, Y2⟩ := abs_le.1 ey
  obtain ⟨W1, W2⟩ := abs_le.1 ew
  have η0 : 0 ≤ η := le_trans (by positivity) hη
  have up : ∀ {d l : ℝ}, 1 ≤ l → η < d → η < d * l := fun hl h => by nlinarith only [hl, h, η0]
  have dn : ∀ {d l : ℝ}, 1 ≤ l → d < -η → d * l < -η := fun hl h => by nlinarith only [hl, h, η0]
  have g3 := up p3 h3
  have cs : ∀ i : ZMod 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  have fin := hasInwardMotion_of_list (r := r) (v := 0) hD N.injective (t := (5 / 4 * ε, s, 1))
    (fun h => by have := congrArg (fun z : C3 => z.2.2) h; norm_num at this) hq hd (k := 6) (by norm_num) (by decide) (by decide)
    (idx := ![1, 4, 2, 5, 3, 6])
      (show Function.Injective (![1, 4, 2, 5, 3, 6] : Fin 6 → Fin 7) by decide) (fun i => by
      rcases cs i with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [N.edge14 hD le_rfl τ0 s0 0, N.edge42 hD hs τ0 s0 0, N.edge25 hD hs le_rfl τ0 s0 0, N.edge53 hD le_rfl τ0 s0 0,
        N.edge36 hD hs τ0 s0 0, N.edge61 hD hs le_rfl τ0 s0 0])
  have fin := fun p => fin p (h := ![d1 * l1, d1 * l1 + d2 * l2 + X, d2 * l2, d2 * l2 + d3 * l3 + Y, d3 * l3, d1 * l1 + d3 * l3 + W])
    (fun i => by
      rcases cs i with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [H1, H4, H2, H5, H3, H6])
  have c25 : d2 * l2 < d2 * l2 + d3 * l3 + Y := by linarith only [g3, Y1]
  have c16 : d1 * l1 < d1 * l1 + d3 * l3 + W := by linarith only [g3, W1]
  rcases lt_or_ge d1 0 with n1 | n1
  · rw [abs_of_neg n1] at h1
    have g1 := dn p1 (by linarith only [h1] : d1 < -η)
    have c42 : d1 * l1 + d2 * l2 + X < d2 * l2 := by linarith only [g1, X2]
    have c63 : d1 * l1 + d3 * l3 + W < d3 * l3 := by linarith only [g1, W2]
    rcases lt_or_ge d2 0 with n2 | n2
    · rw [abs_of_neg n2] at h2
      have g2 := dn p2 (by linarith only [h2] : d2 < -η)
      have c41 : d1 * l1 + d2 * l2 + X < d1 * l1 := by linarith only [g2, X2]
      have c53 : d2 * l2 + d3 * l3 + Y < d3 * l3 := by linarith only [g2, Y2]
      refine fin 4 fun i a b => ?_
      rcases cs i with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd a (not_le.2 c16)
      · exact absurd a (not_le.2 c41)
      · exact absurd b (not_le.2 c25)
      · exact absurd b (not_le.2 c53)
      · exact Or.inl rfl
      · exact Or.inr (by decide)
    · rw [abs_of_nonneg n2] at h2
      have g2 := up p2 h2
      refine fin 3 fun i a b => ?_
      rcases cs i with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd a (not_le.2 c16)
      · exact absurd b (not_le.2 c42)
      · exact absurd b (not_le.2 c25)
      · exact Or.inl rfl
      · exact Or.inr (by decide)
      · exact absurd a (not_le.2 c63)
  · have n2 : d2 < 0 := hneg.resolve_left (by linarith only [n1])
    rw [abs_of_nonneg n1] at h1
    rw [abs_of_neg n2] at h2
    have g1 := up p1 h1
    have g2 := dn p2 (by linarith only [h2] : d2 < -η)
    have c41 : d1 * l1 + d2 * l2 + X < d1 * l1 := by linarith only [g2, X2]
    have c53 : d2 * l2 + d3 * l3 + Y < d3 * l3 := by linarith only [g2, Y2]
    have c36 : d3 * l3 < d1 * l1 + d3 * l3 + W := by linarith only [g1, W1]
    refine fin 5 fun i a b => ?_
    rcases cs i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (by decide)
    · exact absurd a (not_le.2 c41)
    · exact absurd b (not_le.2 c25)
    · exact absurd b (not_le.2 c53)
    · exact absurd b (not_le.2 c36)
    · exact Or.inl rfl

/-- If the base is hidden from a view through the hub, the third cap is much farther than the first one. -/
theorem Near.far (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) {s n1 n2 n3 : ℝ} (hs : 0 < s) (B1 : |n1 * l1 - 1| ≤ 1 / 20)
    (B2 : |n2 * l2 - 1| ≤ 1 / 20) (B3 : |n3 * l3 - 1| ≤ 1 / 20) (hb : dt (n1, n2, n3) (-(5 / 4 * ε), s, 1) < 0) :
    90 * l1 ≤ l3 := by
  have p0 := N.pos; have pe := N.le; have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  simp only [dt] at hb
  have k1 := abs_le.1 B1; have k2 := abs_le.1 B2; have k3 := abs_le.1 B3
  have n20 : 0 < n2 := pos_of_mul_pos_left (by linarith only [k2.1] : 0 < n2 * l2) (by linarith only [p2])
  have n10 : 0 < n1 := pos_of_mul_pos_left (by linarith only [k1.1] : 0 < n1 * l1) (by linarith only [p1])
  have h4 := mul_pos n20 hs
  have h4' : n1 * (5 / 4 * ε) ≤ n1 * (1 / 120) := mul_le_mul_of_nonneg_left (by linarith only [pe]) n10.le
  have h5 : n3 ≤ n1 * (1 / 120) := by linarith only [hb, h4, h4']
  have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ l3 * l1)
  have h7 : (19 / 20) * l1 ≤ (n3 * l3) * l1 := mul_le_mul_of_nonneg_right (by linarith only [k3.1]) (by linarith only [p1])
  have h8 : (n1 * l1) * (1 / 120 * l3) ≤ (21 / 20) * (1 / 120 * l3) :=
    mul_le_mul_of_nonneg_right (by linarith only [k1.2]) (by linarith only [p3])
  linarith only [h6, h7, h8, p3]

/-- The outlines through the hub: The first axis is seen from behind, and all caps are higher than the hub. -/
theorem Near.unimodal_of_hub (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) {r e1 e2 e3 : ℝ³} (hD : det3 e1 e2 e3 ≠ 0)
    {s d1 d2 d3 q η : ℝ} (hs : 5 / 4 * ε ≤ s) (hs2 : s ≤ 11 / 200) (hq : 0 < q)
    (hd : ∀ w, ⟪lin e1 e2 e3 w, lin e1 e2 e3 (-(5 / 4 * ε), s, 1)⟫ = q * dt (d1, d2, d3) w)
    (hη : ε * (|d1| + |d2| + |d3|) ≤ η) (h1 : η < d1) (h2 : η < d2) (h3 : 9 / 10 ≤ d3) (hη2 : η ≤ 1 / 20) (h4 : d1 ≤ 11 / 10) :
    HasInwardMotion (solid r e1 e2 e3 (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3)) := by
  have p0 := N.pos; have pe := N.le; have p1 := N.l1; have p2 := N.l2; have p3 := N.l3
  have s0 : |s| ≤ 11 / 200 := by rw [abs_of_nonneg (by linarith only [hs, p0])]; exact hs2
  have τ0 : |-(5 / 4 * ε)| ≤ 11 / 200 := by rw [abs_neg, abs_of_nonneg (by linarith only [p0])]; linarith only [p0, pe]
  have τn : 5 / 4 * ε ≤ -(-(5 / 4 * ε)) := by rw [neg_neg]
  obtain ⟨ex, ey, ew⟩ := N.heights hη
  have H1 : dt (d1, d2, d3) (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 1) = d1 * l1 := by simp only [dt, Q1]; ring
  have H2 : dt (d1, d2, d3) (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 2) = d2 * l2 := by simp only [dt, Q2]; ring
  have H3 : dt (d1, d2, d3) (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 3) = d3 * l3 := by simp only [dt, Q3]; ring
  have H4 : dt (d1, d2, d3) (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 4) = d1 * l1 + d2 * l2 + dt (d1, d2, d3) (x1, x2, x3) := by
    simp only [dt, Q4]; ring
  have H5 : dt (d1, d2, d3) (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 5) = d2 * l2 + d3 * l3 + dt (d1, d2, d3) (y1, y2, y3) := by
    simp only [dt, Q5]; ring
  have H6 : dt (d1, d2, d3) (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 6) = d1 * l1 + d3 * l3 + dt (d1, d2, d3) (w1, w2, w3) := by
    simp only [dt, Q6]; ring
  generalize dt (d1, d2, d3) (x1, x2, x3) = X at ex H4
  generalize dt (d1, d2, d3) (y1, y2, y3) = Y at ey H5
  generalize dt (d1, d2, d3) (w1, w2, w3) = W at ew H6
  obtain ⟨X1, X2⟩ := abs_le.1 ex
  obtain ⟨Y1, Y2⟩ := abs_le.1 ey
  obtain ⟨W1, W2⟩ := abs_le.1 ew
  have H0 : dt (d1, d2, d3) (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 0) = 0 := by simp only [dt, Q0]; ring
  have η0 : 0 ≤ η := le_trans (by positivity) hη
  have up : ∀ {d l : ℝ}, 1 ≤ l → η < d → η < d * l := fun hl h => by nlinarith only [hl, h, η0]
  have g1 := up p1 h1
  have g2 := up p2 h2
  have g3 := up p3 (by linarith only [h3, hη2] : η < d3)
  have c02 : 0 < d2 * l2 := by linarith only [g2, η0]
  have c36 : d3 * l3 < d1 * l1 + d3 * l3 + W := by linarith only [g1, W1]
  have c24 : d2 * l2 < d1 * l1 + d2 * l2 + X := by linarith only [g1, X1]
  have t0 : ((-(5 / 4 * ε), s, 1) : C3) ≠ 0 := fun h => by
    have := congrArg (fun z : C3 => z.2.2) h; norm_num at this
  obtain ⟨n1, n2, n3, B1, B2, B3, ba⟩ := N.base
  have cb := fun {x : ℝ} (h : |x| ≤ 1.02 * ε) => h.trans (by linarith only [pe] : 1.02 * ε ≤ 1 / 100)
  have o : |(1 : ℝ)| ≤ 1 := by norm_num
  have eu : 5 / 4 * ε ≤ 1 := by linarith only [pe]
  rcases lt_or_ge (dt (n1, n2, n3) (-(5 / 4 * ε), s, 1)) 0 with hb | hb
  · have far := N.far (by linarith only [hs, p0]) B1 B2 B3 hb
    have c45 : d1 * l1 + d2 * l2 + X < d2 * l2 + d3 * l3 + Y := by
      have a1 : d1 * l1 ≤ 11 / 10 * l1 := mul_le_mul_of_nonneg_right h4 (by linarith only [p1])
      have a2 : 9 / 10 * l3 ≤ d3 * l3 := mul_le_mul_of_nonneg_right h3 (by linarith only [p3])
      linarith only [a1, a2, far, p3, hη2, X2, Y1]
    have s65 : Edge (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) r e1 e2 e3 (-(5 / 4 * ε), s, 1) 0 6 5 := by
      obtain ⟨β3, γ3, b3, c3, -, c3', o3⟩ := N.outer3
      have q2 := base_comp p2 B2 (base_abs p3 B3) (cb c3')
      exact ⟨_, _, step hD o3 ba (by decide)
        (Or.inl (by simp only [dt]; linarith only [(vis p0 b3 c3 τ0 (s0.trans (by norm_num)) eu).1])) hb
        (Or.inl (by simp only [cr, Q5, Q6, Prod.fst_sub]
                    exact mul_pos_of_neg_of_neg (by linarith only [q2]) (by linarith only [len_pos pe p1 N.w1 N.y1])))⟩
    have s54 : Edge (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) r e1 e2 e3 (-(5 / 4 * ε), s, 1) 0 5 4 := by
      obtain ⟨β2, γ2, b2, c2, b2', -, o2⟩ := N.outer2
      have q3 := base_comp p3 B3 (base_abs p2 B2) (cb b2')
      exact ⟨_, _, step hD o2 ba (by decide)
        (Or.inl (by simp only [dt]; linarith only [(vis p0 c2 b2 τ0 o hs).1])) hb
        (Or.inl (by simp only [cr, Q5, Q4, Prod.fst_sub]
                    exact mul_pos (by linarith only [q3]) (by linarith only [len_pos pe p1 N.x1 N.y1])))⟩
    have cs : ∀ i : ZMod 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
    refine hasInwardMotion_of_list (r := r) (v := 0) hD N.injective t0 hq hd (k := 6) (by norm_num) (by decide) (by decide)
      (idx := ![0, 3, 6, 5, 4, 2])
      (show Function.Injective (![0, 3, 6, 5, 4, 2] : Fin 6 → Fin 7) by decide) (fun i => ?_) 2
      (h := ![0, d3 * l3, d1 * l1 + d3 * l3 + W, d2 * l2 + d3 * l3 + Y, d1 * l1 + d2 * l2 + X, d2 * l2]) (fun i => ?_) fun i a b => ?_
    · rcases cs i with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [N.edge03 hD τn hs τ0 s0 0, N.edge36 hD hs τ0 s0 0, s65, s54, N.edge42 hD hs τ0 s0 0, N.edge20 hD τn τ0 0]
    · rcases cs i with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [H0, H3, H6, H5, H4, H2]
    · rcases cs i with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd a (not_le.2 c02)
      · exact absurd b (not_le.2 c36)
      · exact Or.inl rfl
      · exact Or.inr (by decide)
      · exact absurd a (not_le.2 c45)
      · exact absurd a (not_le.2 c24)
  · -- the base is visible or seen edge-on
    have s64 : Edge (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) r e1 e2 e3 (-(5 / 4 * ε), s, 1) (nrm e1 e2 e3 (n1, n2, n3)) 6 4 := by
      obtain ⟨β1, γ1, b1, c1, -, c1', o1⟩ := N.outer1
      have q1 := base_comp p3 B3 (base_abs p1 B1) (cb c1')
      exact ⟨_, _, step hD ba o1 (by decide) (hb.lt_or_eq.imp id fun h => ⟨h.symm, rfl⟩)
        (by simp only [dt]; linarith only [(vis p0 b1 c1 s0 o (le_refl (5 / 4 * ε))).2])
        (Or.inr (Or.inl (by simp only [cr, Q4, Q6, Prod.snd_sub, Prod.fst_sub]
                            exact mul_pos (by linarith only [q1]) (by linarith only [len_pos pe p2 N.x2 N.w2]))))⟩
    have cs : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    refine hasInwardMotion_of_list (r := r) (v := nrm e1 e2 e3 (n1, n2, n3)) hD N.injective t0 hq hd (k := 5) (by norm_num)
      (by decide) (by decide) (idx := ![0, 3, 6, 4, 2])
      (show Function.Injective (![0, 3, 6, 4, 2] : Fin 5 → Fin 7) by decide) (fun i => ?_) 2
      (h := ![0, d3 * l3, d1 * l1 + d3 * l3 + W, d1 * l1 + d2 * l2 + X, d2 * l2]) (fun i => ?_) fun i a b => ?_
    · rcases cs i with rfl | rfl | rfl | rfl | rfl
      exacts [N.edge03 hD τn hs τ0 s0 _, N.edge36 hD hs τ0 s0 _, s64, N.edge42 hD hs τ0 s0 _, N.edge20 hD τn τ0 _]
    · rcases cs i with rfl | rfl | rfl | rfl | rfl
      exacts [H0, H3, H6, H4, H2]
    · rcases cs i with rfl | rfl | rfl | rfl | rfl
      · exact absurd a (not_le.2 c02)
      · exact absurd b (not_le.2 c36)
      · exact Or.inl rfl
      · exact Or.inr (by decide)
      · exact absurd a (not_le.2 c24)

theorem inner_lin {e1 e2 e3 : ℝ³} {q g12 g13 g23 : ℝ} (h11 : ⟪e1, e1⟫ = q) (h22 : ⟪e2, e2⟫ = q) (h33 : ⟪e3, e3⟫ = q)
    (h12 : ⟪e1, e2⟫ = q * g12) (h13 : ⟪e1, e3⟫ = q * g13) (h23 : ⟪e2, e3⟫ = q * g23) (w t : C3) :
    ⟪lin e1 e2 e3 w, lin e1 e2 e3 t⟫ =
      q * dt (t.1 + g12 * t.2.1 + g13 * t.2.2, g12 * t.1 + t.2.1 + g23 * t.2.2, g13 * t.1 + g23 * t.2.1 + t.2.2) w := by
  have h21 := (real_inner_comm e1 e2).trans h12
  have h31 := (real_inner_comm e1 e3).trans h13
  have h32 := (real_inner_comm e2 e3).trans h23
  simp only [lin, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h11, h22, h33, h12, h13, h23,
    h21, h31, h32, dt]
  ring

/-- The heights of the unit vectors along the axes at a view `(τ, s, 1)`. -/
theorem tilt_numbers {g12 g13 g23 s m τ d1 d2 d3 : ℝ} (p0 : 0 < ε) (pe : ε ≤ 1 / 150) (hmd : m = |g13|) (m1 : |g12| ≤ m)
    (m2 : |g23| ≤ m) (m3 : m ≤ 1) (hm : 5 / 2 * ε < m) (s1 : 0 ≤ s) (s2 : s ≤ 11 / 200) (s0 : |s| ≤ 11 / 200) (s3 : 7 / 2 * ε ≤ |g23 + s|)
    (hτ : |τ| ≤ 5 / 4 * ε) (e1' : d1 = τ + g12 * s + g13 * 1) (e2' : d2 = g12 * τ + s + g23 * 1)
    (e3' : d3 = g13 * τ + g23 * s + 1) :
    ε * (|d1| + |d2| + |d3|) < |d1| ∧ ε * (|d1| + |d2| + |d3|) < |d2| ∧ 9 / 10 ≤ d3 ∧ ε * (|d1| + |d2| + |d3|) ≤ 1 / 20 ∧
      d1 ≤ 11 / 10 ∧ (0 < d1 ↔ 0 < g13) ∧ (0 < d2 ↔ 0 < g23 + s) := by
  have a1 := abs_le.1 (mulb m1 s0)
  have a2 := abs_le.1 (mulb m2 s0)
  have a3 := abs_le.1 s0
  have t1 := abs_le.1 hτ
  have b1 := abs_le.1 (mulb m1 (hτ.trans (by linarith only [pe] : _ ≤ (1 / 120 : ℝ))))
  have b2 := abs_le.1 (mulb hmd.ge (hτ.trans (by linarith only [pe] : _ ≤ (1 / 120 : ℝ))))
  have b3 := abs_le.1 (mulb (m1.trans m3) hτ)
  have g1 : |g13| ≤ m := hmd.ge
  have g1' := abs_le.1 g1
  have g2' := abs_le.1 m2
  have u1 : |d1| ≤ 5 / 4 * ε + (1 + 11 / 200) * m := abs_le.2 ⟨by linarith only [e1', a1, t1, g1'], by linarith only [e1', a1, t1, g1']⟩
  have u2 : |d2| ≤ s + (1 + 1 / 120) * m := abs_le.2 ⟨by linarith only [s1, e2', b1, g2'], by linarith only [e2', b1, g2']⟩
  have u3 : |d3| ≤ 1 + (1 / 120 + 11 / 200) * m := abs_le.2 ⟨by linarith only [p0, pe, e3', a2, b2], by linarith only [e3', a2, b2]⟩
  have v1 : (1 - 11 / 200) * m - 5 / 4 * ε ≤ |d1| := by
    have h1 := abs_sub_abs_le_abs_sub g13 (-(τ + g12 * s))
    rw [abs_neg, ← hmd, sub_neg_eq_add] at h1
    have h2 : |τ + g12 * s| ≤ 5 / 4 * ε + 11 / 200 * m := abs_le.2 ⟨by linarith only [a1, t1], by linarith only [a1, t1]⟩
    rw [show d1 = g13 + (τ + g12 * s) by rw [e1']; ring]
    linarith only [h1, h2]
  have v2 : 9 / 4 * ε ≤ |d2| := by
    have h1 := abs_sub_abs_le_abs_sub (g23 + s) (-(g12 * τ))
    rw [abs_neg, sub_neg_eq_add] at h1
    have h2 : |g12 * τ| ≤ 5 / 4 * ε := abs_le.2 ⟨by linarith only [b3], by linarith only [b3]⟩
    rw [show d2 = g23 + s + g12 * τ by rw [e2']; ring]
    linarith only [s3, h1, h2]
  have e1 : ε * |d1| ≤ 1 / 150 * |d1| := mul_le_mul_of_nonneg_right pe (abs_nonneg _)
  have e2 : ε * |d2| ≤ 1 / 150 * |d2| := mul_le_mul_of_nonneg_right pe (abs_nonneg _)
  have e3 : ε * |d3| ≤ 1 / 150 * |d3| := mul_le_mul_of_nonneg_right pe (abs_nonneg _)
  have em : ε * m ≤ 1 / 150 * m := mul_le_mul_of_nonneg_right pe (by linarith only [hm, p0])
  have w1 : ε * (|d2| + |d3|) ≤ ε * (1 + 11 / 200 + 11 / 10 * m) :=
    mul_le_mul_of_nonneg_left (by linarith only [u2, u3, s2, hm, p0]) p0.le
  have w2 : ε * (|d1| + |d3|) ≤ ε * (17 / 8 + 1 / 120) :=
    mul_le_mul_of_nonneg_left (by linarith only [u1, u3, m3, pe]) p0.le
  refine ⟨by linarith only [e1, w1, v1, em, hm, p0], by linarith only [e2, w2, v2, p0],
    by linarith only [e3', b2.1, a2.1, m3], by linarith only [e1, e2, e3, u1, u2, u3, s2, m3, pe],
    (le_abs_self _).trans (by linarith only [u1, m3, pe]), ?_, ?_⟩
  · constructor <;> intro h
    · rcases abs_choice g13 with k | k <;> rw [k] at hmd
      · linarith only [p0, hmd, hm]
      · exfalso; linarith only [p0, hmd, hm, e1', a1, t1, h]
    · rw [abs_of_pos h] at hmd; linarith only [p0, hmd, hm, e1', a1, t1]
  · constructor <;> intro h
    · by_contra hc
      rw [abs_of_nonpos (not_lt.1 hc)] at s3
      linarith only [p0, s3, e2', b3, h]
    · rw [abs_of_pos h] at s3; linarith only [p0, s3, e2', b3]

/-- **Unimodal near an oblique box.** The angle between the axes `1` and `3` differs most from a right angle, by enough compared with the errors. -/
theorem Near.hasInwardMotion (N : Near ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3) {r e1 e2 e3 : ℝ³} (hD : det3 e1 e2 e3 ≠ 0)
    {q g12 g13 g23 : ℝ} (hq : 0 < q) (h11 : ⟪e1, e1⟫ = q) (h22 : ⟪e2, e2⟫ = q) (h33 : ⟪e3, e3⟫ = q)
    (h12 : ⟪e1, e2⟫ = q * g12) (h13 : ⟪e1, e3⟫ = q * g13) (h23 : ⟪e2, e3⟫ = q * g23)
    (m1 : |g12| ≤ |g13|) (m2 : |g23| ≤ |g13|) (m3 : |g13| ≤ 1) (hm : 5 / 2 * ε < |g13|) :
    HasInwardMotion (solid r e1 e2 e3 (Q l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3)) := by
  have p0 := N.pos; have pe := N.le
  obtain ⟨m, hmd⟩ : ∃ m, m = |g13| := ⟨_, rfl⟩
  obtain ⟨s, s1, s2, s3⟩ : ∃ s, 5 / 4 * ε ≤ s ∧ s ≤ 11 / 200 ∧ 7 / 2 * ε ≤ |g23 + s| := by
    rcases le_or_gt (7 / 2 * ε) |g23 + 5 / 4 * ε| with h | h
    · exact ⟨_, le_rfl, by linarith only [p0, pe], h⟩
    · refine ⟨33 / 4 * ε, by linarith only [p0], by linarith only [pe], ?_⟩
      rw [abs_lt] at h
      exact le_trans (by linarith only [h]) (le_abs_self _)
  rw [← hmd] at m1 m2 m3 hm
  have s0 : |s| ≤ 11 / 200 := by rw [abs_of_nonneg (by linarith only [p0, s1])]; exact s2
  have num := fun τ hτ => tilt_numbers (τ := τ) p0 pe hmd m1 m2 m3 hm (by linarith only [p0, s1]) s2 s0 s3 hτ rfl rfl rfl
  have τ1 : |5 / 4 * ε| ≤ 5 / 4 * ε := by rw [abs_of_nonneg (by linarith only [p0])]
  have τ2 : |-(5 / 4 * ε)| ≤ 5 / 4 * ε := by rw [abs_neg]; exact τ1
  have D := fun t => fun w => inner_lin h11 h22 h33 h12 h13 h23 w t
  by_cases hs : 0 < g13 ∧ 0 < g23 + s
  · obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := num _ τ2
    have k1 := n6.2 hs.1
    have k2 := n7.2 hs.2
    rw [abs_of_pos k1] at n1
    rw [abs_of_pos k2] at n2
    refine N.unimodal_of_hub hD s1 s2 hq (D _) le_rfl ?_ ?_ n3 n4 n5
    · rwa [abs_of_pos k1]
    · rwa [abs_of_pos k2]
  · obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := num _ τ1
    refine N.unimodal_of_hexagon hD s1 s2 hq (D _) le_rfl n1 n2 (by linarith only [p0, pe, n3, n4]) ?_
    by_contra hc
    push Not at hc
    apply hs
    constructor
    · refine n6.1 (lt_of_le_of_ne hc.1 fun h => ?_)
      rw [← h] at n1
      have : 0 ≤ ε * (|(0 : ℝ)| + |g12 * (5 / 4 * ε) + s + g23 * 1| + |g13 * (5 / 4 * ε) + g23 * s + 1|) := by positivity
      rw [abs_zero] at n1 this
      linarith only [n1, this]
    · refine n7.1 (lt_of_le_of_ne hc.2 fun h => ?_)
      rw [← h] at n2
      have : 0 ≤ ε * (|5 / 4 * ε + g12 * s + g13 * 1| + |(0 : ℝ)| + |g13 * (5 / 4 * ε) + g23 * s + 1|) := by positivity
      rw [abs_zero] at n2 this
      linarith only [n2, this]

end

/-! ### A large rectangle in a box without a corner -/

/-- The section across the box, close to the plane through two opposite edges. -/
theorem box_edges {r L k d h : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hd0 : 0 < d) (hd : d * d = 1 + r * r) (hh0 : 0 < h)
    (hh : h * h = 1 + 4 * k * k * (r * r) * (d * d)) (hk0 : 0 ≤ k) (hk1 : k * (d * d) ≤ 1) (h1 : L ≤ d * (1 - 2 * k))
    (h2 : L * r ≤ h) :
    ∃ q0 q1 q2 f0 f1 f2 g0 g1 g2 : ℝ, f0 * f0 + f1 * f1 + f2 * f2 = 1 ∧ g0 * g0 + g1 * g1 + g2 * g2 = 1 ∧
      f0 * g0 + f1 * g1 + f2 * g2 = 0 ∧ ∀ s t : ℝ, |s| ≤ L * r / 2 → |t| ≤ L / 2 →
        0 ≤ q0 + s * f0 + t * g0 ∧ q0 + s * f0 + t * g0 ≤ r ∧ 0 ≤ q1 + s * f1 + t * g1 ∧ q1 + s * f1 + t * g1 ≤ 1 ∧
        0 ≤ q2 + s * f2 + t * g2 ∧ q2 + s * f2 + t * g2 ≤ 1 ∧
        (q0 + s * f0 + t * g0) + r * (q1 + s * f1 + t * g1) + r * (q2 + s * f2 + t * g2) ≤ 2 * r := by
  refine ⟨r / 2, 1 / 2, 1 / 2, -2 * r * k / h, -2 * r * r * k / h, 1 / h, r / d, -1 / d, 0, ?_, ?_, ?_, fun s t hs ht => ?_⟩
  · field_simp; linear_combination -4 * k * k * (r * r) * hd - hh
  · field_simp; linear_combination -hd
  · field_simp; ring
  · obtain ⟨σ, hσ⟩ : ∃ σ, σ = s / h := ⟨_, rfl⟩
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = t / d := ⟨_, rfl⟩
    have s1 : |σ| ≤ 1 / 2 := by
      rw [hσ, abs_div, abs_of_pos hh0, div_le_iff₀ hh0]; linarith only [h2, hs]
    have t1 : |τ| ≤ 1 / 2 - k := by
      rw [hτ, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]; linarith only [h1, ht]
    have s2 := abs_le.1 s1
    have t2 := abs_le.1 t1
    have rr : r * r ≤ 1 := by nlinarith only [hr, hr1]
    have kr : k * (r * r) ≤ k := by nlinarith only [hk0, rr]
    have kr0 : 0 ≤ k * (r * r) := by positivity
    have a1 : |2 * k * σ| ≤ k := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hk0] : 0 ≤ 2 * k)]; nlinarith only [hk0, s1]
    have a2 : |2 * (k * (r * r)) * σ| ≤ k := by
      rw [abs_mul, abs_of_nonneg (by linarith only [kr0] : 0 ≤ 2 * (k * (r * r)))]; nlinarith only [s1, kr, kr0]
    have a1 := abs_le.1 a1
    have a2 := abs_le.1 a2
    have x0 : r / 2 + s * (-2 * r * k / h) + t * (r / d) = r * (1 / 2 - 2 * k * σ + τ) := by rw [hσ, hτ]; ring
    have x1 : 1 / 2 + s * (-2 * r * r * k / h) + t * (-1 / d) = 1 / 2 - 2 * (k * (r * r)) * σ - τ := by rw [hσ, hτ]; ring
    have x2 : 1 / 2 + s * (1 / h) + t * 0 = 1 / 2 + σ := by rw [hσ]; ring
    rw [x0, x1, x2]
    refine ⟨mul_nonneg hr.le (by linarith only [t2, a1]), mul_le_of_le_one_right hr.le (by linarith only [t2, a1]),
      by linarith only [t2, a2], by linarith only [t2, a2], by linarith only [s2],
      by linarith only [s2], ?_⟩
    have sum : (1 - 2 * (k * (d * d))) * σ ≤ 1 / 2 := by
      have h3 : |1 - 2 * (k * (d * d))| ≤ 1 := abs_le.2 ⟨by linarith only [hk1], by linarith only [mul_nonneg hk0 (mul_self_nonneg d)]⟩
      have := (abs_le.1 (mulb h3 s1)).2
      linarith only [this]
    have : (1 / 2 - 2 * k * σ + τ) + (1 / 2 - 2 * (k * (r * r)) * σ - τ) + (1 / 2 + σ) ≤ 2 := by
      have e : (1 - 2 * (k * (d * d))) * σ = σ - 2 * k * σ - 2 * (k * (r * r)) * σ := by rw [hd]; ring
      linarith only [sum, e]
    have := mul_le_mul_of_nonneg_left this hr.le
    linarith only [this]

/-- The section through the middle of a flat box, in the directions of the diagonals. -/
theorem box_middle {r L p w : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp : p * p = 2 + r * r) (hw0 : 0 < w) (hw : w * w = 2)
    (h : L / p + L * r / w ≤ 1) :
    ∃ q0 q1 q2 f0 f1 f2 g0 g1 g2 : ℝ, f0 * f0 + f1 * f1 + f2 * f2 = 1 ∧ g0 * g0 + g1 * g1 + g2 * g2 = 1 ∧
      f0 * g0 + f1 * g1 + f2 * g2 = 0 ∧ ∀ s t : ℝ, |s| ≤ L * r / 2 → |t| ≤ L / 2 →
        0 ≤ q0 + s * f0 + t * g0 ∧ q0 + s * f0 + t * g0 ≤ r ∧ 0 ≤ q1 + s * f1 + t * g1 ∧ q1 + s * f1 + t * g1 ≤ 1 ∧
        0 ≤ q2 + s * f2 + t * g2 ∧ q2 + s * f2 + t * g2 ≤ 1 ∧
        (q0 + s * f0 + t * g0) + r * (q1 + s * f1 + t * g1) + r * (q2 + s * f2 + t * g2) ≤ 2 * r := by
  refine ⟨r / 2, 1 / 2, 1 / 2, 0, 1 / w, -1 / w, -r / p, 1 / p, 1 / p, ?_, ?_, ?_, fun s t hs ht => ?_⟩
  · field_simp; linear_combination -hw
  · field_simp; linear_combination -hp
  · field_simp; ring
  · obtain ⟨σ, hσ⟩ : ∃ σ, σ = s / w := ⟨_, rfl⟩
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = t / p := ⟨_, rfl⟩
    have s1 : |σ| ≤ L * r / w / 2 := by
      rw [hσ, abs_div, abs_of_pos hw0, div_le_iff₀ hw0]
      rw [show L * r / w / 2 * w = L * r / 2 by field_simp]; exact hs
    have t1 : |τ| ≤ L / p / 2 := by
      rw [hτ, abs_div, abs_of_pos hp0, div_le_iff₀ hp0]
      rw [show L / p / 2 * p = L / 2 by field_simp]; exact ht
    have s2 := abs_le.1 s1
    have t2 := abs_le.1 t1
    have s3 := abs_nonneg σ
    have t3 := abs_nonneg τ
    have x0 : r / 2 + s * 0 + t * (-r / p) = r * (1 / 2 - τ) := by rw [hτ]; ring
    have x1 : 1 / 2 + s * (1 / w) + t * (1 / p) = 1 / 2 + σ + τ := by rw [hσ, hτ]; ring
    have x2 : 1 / 2 + s * (-1 / w) + t * (1 / p) = 1 / 2 - σ + τ := by rw [hσ, hτ]; ring
    rw [x0, x1, x2]
    refine ⟨mul_nonneg hr.le (by linarith only [h, s2, t2]), mul_le_of_le_one_right hr.le (by linarith only [h, s2, t2]),
      by linarith only [h, s2, t2], by linarith only [h, s2, t2], by linarith only [h, s2, t2],
      by linarith only [h, s2, t2], ?_⟩
    have := mul_le_mul_of_nonneg_left (by linarith only [h, s2, t2] : (1 / 2 - τ) + (1 / 2 + σ + τ) + (1 / 2 - σ + τ) ≤ 2) hr.le
    linarith only [this]

theorem le_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x * x ≤ y * y) : x ≤ y := by
  by_contra hc
  push Not at hc
  nlinarith only [hy, h, hc]

/-- The box with the edges `r ≤ 1`, `1`, `1` without a corner contains a rectangle with the sides `L r` and `L`. -/
theorem box_unit {r L : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hL0 : 0 < L) (hL : L * L = 9 / 8) :
    ∃ q0 q1 q2 f0 f1 f2 g0 g1 g2 : ℝ, f0 * f0 + f1 * f1 + f2 * f2 = 1 ∧ g0 * g0 + g1 * g1 + g2 * g2 = 1 ∧
      f0 * g0 + f1 * g1 + f2 * g2 = 0 ∧ ∀ s t : ℝ, |s| ≤ L * r / 2 → |t| ≤ L / 2 →
        0 ≤ q0 + s * f0 + t * g0 ∧ q0 + s * f0 + t * g0 ≤ r ∧ 0 ≤ q1 + s * f1 + t * g1 ∧ q1 + s * f1 + t * g1 ≤ 1 ∧
        0 ≤ q2 + s * f2 + t * g2 ∧ q2 + s * f2 + t * g2 ≤ 1 ∧
        (q0 + s * f0 + t * g0) + r * (q1 + s * f1 + t * g1) + r * (q2 + s * f2 + t * g2) ≤ 2 * r := by
  rcases le_or_gt (r * r) (1 / 8) with h8 | h8
  · -- the middle plane
    have hp : √(2 + r * r) * √(2 + r * r) = 2 + r * r := Real.mul_self_sqrt (by positivity)
    have hp0 : 0 < √(2 + r * r) := by positivity
    have hw : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hw0 : 0 < √2 := by positivity
    generalize √(2 + r * r) = p at hp hp0
    generalize √2 = w at hw hw0
    refine box_middle hr hp0 hp hw0 hw ?_
    have r1 : r ≤ 9 / 25 := le_of_sq (by norm_num) (by linarith only [h8])
    have e1 : L * r / w = 3 * r / 4 := by
      have : L / w = 3 / 4 := by
        have h1 : (L / w) * (L / w) = 9 / 16 := by
          rw [div_mul_div_comm, hL, hw]; norm_num
        have h2 : 0 < L / w := by positivity
        nlinarith only [hr, r1, h1, h2]
      rw [show L * r / w = L / w * r by ring, this]; ring
    have e2 : L ≤ (1 - 3 * r / 4) * p := by
      refine le_of_sq (mul_nonneg (by linarith only [r1]) hp0.le) ?_
      rw [show (1 - 3 * r / 4) * p * ((1 - 3 * r / 4) * p) = (1 - 3 * r / 4) ^ 2 * (p * p) by ring, hp, hL]
      nlinarith only [hr, h8, r1, mul_pos hr hr, mul_nonneg (mul_nonneg hr.le hr.le) (by linarith only [r1] : 0 ≤ 9 / 25 - r)]
    have e3 : L / p ≤ 1 - 3 * r / 4 := by rwa [div_le_iff₀ hp0]
    linarith only [e1, e3]
  · have hd : √(1 + r * r) * √(1 + r * r) = 1 + r * r := Real.mul_self_sqrt (by positivity)
    have hd0 : 0 < √(1 + r * r) := by positivity
    generalize √(1 + r * r) = d at hd hd0
    have rr : r * r ≤ 1 := by nlinarith only [hr, hr1]
    rcases le_or_gt (r * r) (1 / 2) with h2 | h2
    · refine box_edges (k := 0) (h := 1) hr hr1 hd0 hd one_pos (by ring) le_rfl (by linarith) ?_ ?_
      · exact le_of_sq (by linarith only [hd0]) (by linarith only [hL, h8, hd])
      · refine le_of_sq (by norm_num) ?_
        rw [show L * r * (L * r) = (L * L) * (r * r) by ring, hL]; linarith only [h2]
    · obtain ⟨v, hv⟩ : ∃ v, v = r * r / 2 - 1 / 4 := ⟨_, rfl⟩
      obtain ⟨k, hk⟩ : ∃ k, k = v / (d * d) := ⟨_, rfl⟩
      have dd : 0 < d * d := by positivity
      have kd : k * (d * d) = v := by rw [hk]; field_simp
      have k0 : 0 ≤ k := by rw [hk]; exact div_nonneg (by linarith only [h2, hv]) dd.le
      have hh : √(1 + 4 * k * k * (r * r) * (d * d)) * √(1 + 4 * k * k * (r * r) * (d * d)) =
        1 + 4 * k * k * (r * r) * (d * d) := Real.mul_self_sqrt (by positivity)
      have hh0 : 0 < √(1 + 4 * k * k * (r * r) * (d * d)) := by positivity
      generalize √(1 + 4 * k * k * (r * r) * (d * d)) = h at hh hh0
      refine box_edges hr hr1 hd0 hd hh0 hh k0 (by linarith only [rr, hv, kd]) ?_ ?_
      · have e : d * (1 - 2 * k) * d = 3 / 2 := by linear_combination -2 * kd + hd - 2 * hv
        have e1 : L * d ≤ 3 / 2 := by
          refine le_of_sq (by norm_num) ?_
          rw [show L * d * (L * d) = (L * L) * (d * d) by ring, hL, hd]; linarith only [rr]
        exact le_of_mul_le_mul_right (by linarith only [hd, hv, kd, e1]) hd0
      · refine le_of_sq hh0.le ?_
        rw [hh, show L * r * (L * r) = (L * L) * (r * r) by ring, hL]
        have e : (1 + 4 * k * k * (r * r) * (d * d)) * (d * d) = d * d + 4 * (v * v) * (r * r) := by
          rw [← kd]; ring
        refine le_of_mul_le_mul_right ?_ dd
        rw [e, hd, hv]
        obtain ⟨y, hy⟩ : ∃ y, y = r * r := ⟨_, rfl⟩
        rw [← hy] at rr h2 ⊢
        have : 0 ≤ (1 - y) * (8 + 9 * y - 8 * (y * y)) := mul_nonneg (by linarith only [rr]) (by nlinarith only [h2, rr])
        linarith only [this]

theorem inner_vec (a b c a' b' c' : ℝ) : ⟪(!₂[a, b, c] : ℝ³), !₂[a', b', c']⟫ = a * a' + b * b' + c * c' := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem L_sq : (3 / √8 : ℝ) * (3 / √8) = 9 / 8 := by
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem L_pos : (0 : ℝ) < 3 / √8 := by positivity

theorem _root_.MinimalityExtra.boxWithoutCornerHasLargeSection : MinimalityExtra.BoxWithoutCornerHasLargeSection := by
  intro a b c ha hab hbc
  have hb : 0 < b := by linarith only [ha, hab]
  have hc : 0 < c := by linarith
  obtain ⟨q0, q1, q2, f0, f1, f2, g0, g1, g2, h1, h2, h3, h⟩ := box_unit (div_pos ha hb) ((div_le_one hb).2 hab) L_pos L_sq
  refine ⟨!₂[b * q0, b * q1, b * q2], ![!₂[f0, f1, f2], !₂[g0, g1, g2]], ?_, fun s t hs ht x hx => ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    exacts [(inner_vec ..).trans h1, (inner_vec ..).trans h3, (inner_vec ..).trans (by change _ = (0 : ℝ); linarith only [h3]),
      (inner_vec ..).trans h2]
  · obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := h (s / b) (t / b)
      (by rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]; rw [show 3 / √8 * (a / b) / 2 * b = 3 / √8 * a / 2 by field_simp]; exact hs)
      (by rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]; linarith only [ht])
    have e : ∀ q f g : ℝ, b * q + s * f + t * g = b * (q + s / b * f + t / b * g) := fun q f g => by field_simp
    have x0 : x 0 = b * (q0 + s / b * f0 + t / b * g0) := by rw [hx, ← e]; simp
    have x1 : x 1 = b * (q1 + s / b * f1 + t / b * g1) := by rw [hx, ← e]; simp
    have x2 : x 2 = b * (q2 + s / b * f2 + t / b * g2) := by rw [hx, ← e]; simp
    generalize q0 + s / b * f0 + t / b * g0 = X at *
    generalize q1 + s / b * f1 + t / b * g1 = Y at *
    generalize q2 + s / b * f2 + t / b * g2 = Z at *
    have hX : X ≤ a / b := k2
    rw [le_div_iff₀ hb] at hX
    rw [x0, x1, x2]
    refine ⟨by positivity, by linarith only [hX], by positivity, by nlinarith only [ha, hab, k4], by positivity,
      by nlinarith only [ha, hab, hbc, k6], ?_⟩
    have z : b * Z / c ≤ Z := by rw [div_le_iff₀ hc]; nlinarith only [hbc, k5]
    have y : b * Y / b = Y := by field_simp
    have w : b * X / a + Y + Z ≤ 2 := by
      have : (X + a / b * Y + a / b * Z) * (b / a) ≤ 2 * (a / b) * (b / a) := mul_le_mul_of_nonneg_right k7 (by positivity)
      have e1 : (X + a / b * Y + a / b * Z) * (b / a) = b * X / a + Y + Z := by field_simp
      have e2 : 2 * (a / b) * (b / a) = 2 := by field_simp
      linarith only [this, e1, e2]
    linarith only [z, y, w]

/-! ### The seven points and the box without a corner -/

/-- A linear function on the box without a corner is largest at one of the seven corners. -/
theorem corner_max (α Y : Fin 3 → ℝ) (h0 : ∀ i, 0 ≤ Y i) (h1 : ∀ i, Y i ≤ 1) (h2 : Y 0 + Y 1 + Y 2 ≤ 2) :
    ∃ σ : Fin 3 → ℝ, (∀ i, σ i = 0 ∨ σ i = 1) ∧ (∃ i, σ i = 0) ∧
      α 0 * Y 0 + α 1 * Y 1 + α 2 * Y 2 ≤ α 0 * σ 0 + α 1 * σ 1 + α 2 * σ 2 := by
  by_cases hp : ∃ i, α i ≤ 0
  · classical
    refine ⟨fun i => if α i ≤ 0 then 0 else 1, fun i => ?_, ?_, ?_⟩
    · by_cases h : α i ≤ 0 <;> simp [h]
    · obtain ⟨i, hi⟩ := hp; exact ⟨i, by simp [hi]⟩
    · have key : ∀ i, α i * Y i ≤ α i * (if α i ≤ 0 then 0 else 1) := fun i => by
        have := h0 i; have := h1 i
        split_ifs with h <;> nlinarith
      linarith only [key 0, key 1, key 2]
  · push Not at hp
    have a0 := hp 0; have a1 := hp 1; have a2 := hp 2
    have b0 := h1 0; have b1 := h1 1; have b2 := h1 2
    rcases le_total (α 0) (α 1) with k | k
    · rcases le_total (α 0) (α 2) with k' | k'
      · refine ⟨![0, 1, 1], fun i => by fin_cases i <;> simp, ⟨0, rfl⟩, ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        nlinarith only [h2, a0, mul_nonneg (sub_nonneg.2 k) (sub_nonneg.2 b1), mul_nonneg (sub_nonneg.2 k') (sub_nonneg.2 b2)]
      · refine ⟨![1, 1, 0], fun i => by fin_cases i <;> simp, ⟨2, rfl⟩, ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        nlinarith only [h2, a2, mul_nonneg (sub_nonneg.2 (k'.trans k)) (sub_nonneg.2 b1), mul_nonneg (sub_nonneg.2 k') (sub_nonneg.2 b0)]
    · rcases le_total (α 1) (α 2) with k' | k'
      · refine ⟨![1, 0, 1], fun i => by fin_cases i <;> simp, ⟨1, rfl⟩, ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        nlinarith only [h2, a1, mul_nonneg (sub_nonneg.2 k) (sub_nonneg.2 b0), mul_nonneg (sub_nonneg.2 k') (sub_nonneg.2 b2)]
      · refine ⟨![1, 1, 0], fun i => by fin_cases i <;> simp, ⟨2, rfl⟩, ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        nlinarith only [h2, a2, mul_nonneg (sub_nonneg.2 k') (sub_nonneg.2 b1), mul_nonneg (sub_nonneg.2 (k'.trans k)) (sub_nonneg.2 b0)]

/-- The point with the given coordinates in the directions `e i`. -/
noncomputable def pt (e : Fin 3 → ℝ³) : ℝ³ →ₗ[ℝ] ℝ³ where
  toFun y := ∑ i, y i • e i
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' c x := by simp [mul_smul, smul_sum]

theorem pt_apply (e : Fin 3 → ℝ³) (y : ℝ³) : pt e y = ∑ i, y i • e i := rfl

/-- The box with the edges `l i` without a corner. -/
def Reg (l : Fin 3 → ℝ) (y : ℝ³) : Prop :=
  0 ≤ y 0 ∧ y 0 ≤ l 0 ∧ 0 ≤ y 1 ∧ y 1 ≤ l 1 ∧ 0 ≤ y 2 ∧ y 2 ≤ l 2 ∧ y 0 / l 0 + y 1 / l 1 + y 2 / l 2 ≤ 2

/-- A convex closed set with points near the seven corners contains the box without a corner, shrunk by the factor `1 - 3 ε`. -/
theorem shrunk_mem {K : Set ℝ³} (hK : Convex ℝ K) (hc : IsClosed K) {p : ℝ³} {e : Fin 3 → ℝ³} {l : Fin 3 → ℝ} {ε : ℝ} (h0 : 0 < l 0)
    (h1 : l 0 ≤ l 1) (h2 : l 0 ≤ l 2) (hε0 : 0 ≤ ε) (hε : 3 * ε < 1)
    (hσ : ∀ σ : Fin 3 → ℝ, (∀ i, σ i = 0 ∨ σ i = 1) → (∃ i, σ i = 0) → ∃ x : Fin 3 → ℝ, (∀ i, |x i| ≤ ε * l 0) ∧
      p + ∑ i, (σ i * l i + x i) • e i ∈ K) {y : ℝ³} (hy : Reg l y) :
    p + pt e (ε • !₂[l 0, l 1, l 2] + (1 - 3 * ε) • y) ∈ K := by
  by_contra hn
  obtain ⟨g, U, hg, hU⟩ := geometric_hahn_banach_closed_point hK hc hn
  have gp : ∀ z : Fin 3 → ℝ, g (p + ∑ i, z i • e i) = g p + (z 0 * g (e 0) + z 1 * g (e 1) + z 2 * g (e 2)) := fun z => by
    rw [map_add, map_sum, Fin.sum_univ_three]; simp only [map_smul, smul_eq_mul]
  rw [pt_apply, gp] at hU
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hU
  have l1 : 0 < l 1 := by linarith only [h0, h1]
  have l2 : 0 < l 2 := by linarith
  generalize g (e 0) = α at *
  generalize g (e 1) = β at *
  generalize g (e 2) = γ at *
  -- the bound at all points of the box
  have all : ∀ Y : Fin 3 → ℝ, (∀ i, 0 ≤ Y i) → (∀ i, Y i ≤ 1) → Y 0 + Y 1 + Y 2 ≤ 2 →
      g p + (α * l 0 * Y 0 + β * l 1 * Y 1 + γ * l 2 * Y 2) < U + ε * (|α| * l 0 + |β| * l 1 + |γ| * l 2) := fun Y a b c => by
    obtain ⟨σ, s1, s2, s3⟩ := corner_max ![α * l 0, β * l 1, γ * l 2] Y a b c
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at s3
    obtain ⟨x, x1, x2⟩ := hσ σ s1 s2
    have h3 := hg _ x2
    rw [gp] at h3
    have b0 := (abs_le.1 (mulb (le_refl |α|) (x1 0))).1
    have b1 := (abs_le.1 (mulb (le_refl |β|) (x1 1))).1
    have b2 := (abs_le.1 (mulb (le_refl |γ|) (x1 2))).1
    have c1 : |β| * (ε * l 0) ≤ |β| * (ε * l 1) := by gcongr
    have c2 : |γ| * (ε * l 0) ≤ |γ| * (ε * l 2) := by gcongr
    linarith only [s3, h3, b0, b1, b2, c1, c2]
  have f1 := all ![y 0 / l 0, y 1 / l 1, y 2 / l 2]
    (by intro i; fin_cases i; exacts [div_nonneg hy.1 h0.le, div_nonneg hy.2.2.1 l1.le, div_nonneg hy.2.2.2.2.1 l2.le])
    (by intro i; fin_cases i; exacts [(div_le_one h0).2 hy.2.1, (div_le_one l1).2 hy.2.2.2.1, (div_le_one l2).2 hy.2.2.2.2.2.1])
    hy.2.2.2.2.2.2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at f1
  rw [show α * l 0 * (y 0 / l 0) = α * y 0 by field_simp, show β * l 1 * (y 1 / l 1) = β * y 1 by field_simp,
    show γ * l 2 * (y 2 / l 2) = γ * y 2 by field_simp] at f1
  -- the center is farther inside
  have side : ∀ δ : ℝ, ∃ Y : ℝ, 0 ≤ Y ∧ Y ≤ 2 / 3 ∧ δ * Y = δ / 3 + |δ| / 3 := fun δ => by
    rcases le_total 0 δ with h | h
    · exact ⟨2 / 3, by norm_num, le_rfl, by rw [abs_of_nonneg h]; ring⟩
    · exact ⟨0, le_rfl, by norm_num, by rw [abs_of_nonpos h]; ring⟩
  obtain ⟨Y0, u0, u0', v0⟩ := side α
  obtain ⟨Y1, u1, u1', v1⟩ := side β
  obtain ⟨Y2, u2, u2', v2⟩ := side γ
  have f2 := all ![Y0, Y1, Y2] (by intro i; fin_cases i; exacts [u0, u1, u2])
    (by intro i; fin_cases i <;> simp <;> linarith only [u0', u1', u2'])
      (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith only [u0', u1', u2'])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at f2
  have f3 : g p + (α * l 0 + β * l 1 + γ * l 2) / 3 + (|α| * l 0 + |β| * l 1 + |γ| * l 2) / 3 <
      U + ε * (|α| * l 0 + |β| * l 1 + |γ| * l 2) := by
    have e : α * l 0 * Y0 + β * l 1 * Y1 + γ * l 2 * Y2 =
        (α * l 0 + β * l 1 + γ * l 2) / 3 + (|α| * l 0 + |β| * l 1 + |γ| * l 2) / 3 := by
      linear_combination l 0 * v0 + l 1 * v1 + l 2 * v2
    linarith only [f2, e]
  have m1 := mul_lt_mul_of_pos_left f1 (by linarith only [hε] : 0 < 1 - 3 * ε)
  have m2 := mul_le_mul_of_nonneg_left f3.le (by linarith only [hε0] : 0 ≤ 3 * ε)
  linarith only [hU, m1, m2]

/-- The affine map onto the rectangle in the section: from bounds for the lengths in oblique coordinates to Rupert. -/
theorem isRupert_of_widths {V : Finset ℝ³} {p : ℝ³} {e : Fin 3 → ℝ³} {l : Fin 3 → ℝ} {ε A B lam mu κ : ℝ} (h0 : 0 < l 0)
    (h1 : l 0 ≤ l 1) (h2 : l 1 ≤ l 2) (hε0 : 0 ≤ ε) (hε : 3 * ε < 1)
    (hσ : ∀ σ : Fin 3 → ℝ, (∀ i, σ i = 0 ∨ σ i = 1) → (∃ i, σ i = 0) → ∃ x : Fin 3 → ℝ, (∀ i, |x i| ≤ ε * l 0) ∧
      p + ∑ i, (σ i * l i + x i) • e i ∈ convexHull ℝ (V : Set ℝ³))
    (hw : ∀ y z : ℝ³, p + pt e y ∈ V → p + pt e z ∈ V → y 0 - z 0 ≤ A ∧ y 1 - z 1 ≤ B)
    (hlam0 : 0 < lam) (hlam : ∀ y : ℝ³, lam * ‖y‖ ^ 2 ≤ ‖pt e y‖ ^ 2)
    (hmu : ∀ s t : ℝ, ‖s • e 0 + t • e 1‖ ^ 2 ≤ mu * (s ^ 2 + t ^ 2)) (hκ : 0 ≤ κ)
    (hA : κ * A ≤ (1 - 3 * ε) * (3 / √8 * l 0)) (hB : κ * B ≤ (1 - 3 * ε) * (3 / √8 * l 1)) (h : mu < κ ^ 2 * lam) :
    IsRupert V := by
  have hK := convex_convexHull ℝ (V : Set ℝ³)
  have hKc : IsClosed (convexHull ℝ (V : Set ℝ³)) := (V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have box := fun {y : ℝ³} (hy : Reg l y) => shrunk_mem hK hKc h0 h1 (h1.trans h2) hε0 hε hσ hy
  have δ0 : 0 < 1 - 3 * ε := by linarith only [hε]
  have l1 : 0 < l 1 := by linarith only [h0, h1]
  have l2 : 0 < l 2 := by linarith only [h0, h1, h2]
  have inj : Function.Injective (pt e) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have := hlam y
    rw [hy, norm_zero] at this
    have h3 : ‖y‖ ^ 2 ≤ 0 := by nlinarith only [hlam0, this]
    exact norm_eq_zero.1 (by nlinarith only [h3, norm_nonneg y])
  let Φ := LinearEquiv.ofInjectiveEndo (pt e) inj
  have hΦ : ∀ y, Φ y = pt e y := fun y => LinearEquiv.coe_ofInjectiveEndo _ inj ▸ rfl
  have hΦ' : ∀ x, pt e (Φ.symm x) = x := fun x => by rw [← hΦ, LinearEquiv.apply_symm_apply]
  -- an inner point
  have hint : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty := by
    let O : Set ℝ³ := {y | ∀ i, 0 < y i ∧ y i < 2 / 3 * l i}
    have hO : IsOpen O := by
      have : O = ⋂ i, {y : ℝ³ | 0 < y i ∧ y i < 2 / 3 * l i} := by ext; simp [O]
      rw [this]
      refine isOpen_iInter_of_finite fun i => ?_
      have ci : Continuous fun y : ℝ³ => y i := by fun_prop
      exact (isOpen_lt continuous_const ci).inter (isOpen_lt ci continuous_const)
    let M : ℝ³ →ₗ[ℝ] ℝ³ := (1 - 3 * ε) • pt e
    have hM : Function.Surjective M := fun x => ⟨(1 - 3 * ε)⁻¹ • Φ.symm x, by
      simp only [M, LinearMap.smul_apply, map_smul, hΦ', smul_smul]
      rw [inv_mul_cancel₀ δ0.ne', one_smul]⟩
    have open1 := (Homeomorph.addLeft (p + pt e (ε • !₂[l 0, l 1, l 2]))).isOpenMap _
      (M.isOpenMap_of_finiteDimensional hM O hO)
    refine ⟨_, interior_maximal ?_ open1 ⟨_, ⟨!₂[l 0 / 3, l 1 / 3, l 2 / 3], fun i => ?_, rfl⟩, rfl⟩⟩
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have y0 := hy 0; have y1 := hy 1; have y2 := hy 2
      have := box (y := y) ⟨y0.1.le, by linarith only [y0], y1.1.le, by linarith only [h1, y0, y1], y2.1.le,
        by linarith only [h1, h2, y0, y2], by
        have a := (div_le_iff₀ h0).2 y0.2.le; have b := (div_le_iff₀ l1).2 y1.2.le; have c := (div_le_iff₀ l2).2 y2.2.le
        linarith only [a, b, c]⟩
      rw [map_add, map_smul _ (1 - 3 * ε), ← add_assoc] at this
      exact this
    · fin_cases i <;> constructor <;> simp <;> linarith only [h0, h1, h2]
  -- the middle of the shadow
  have mid : ∀ (i : Fin 3) (C : ℝ), (∀ y z : ℝ³, p + pt e y ∈ V → p + pt e z ∈ V → y i - z i ≤ C) →
      ∃ m, ∀ x ∈ V, |(Φ.symm (x - p)) i - m| ≤ C / 2 := by
    intro i C hC
    have hne : V.Nonempty := by
      obtain ⟨x, hx⟩ := hint
      have := convexHull_nonempty_iff.1 ⟨x, interior_subset hx⟩
      exact_mod_cast this
    have mem : ∀ x ∈ V, p + pt e (Φ.symm (x - p)) ∈ V := fun x hx => by rwa [hΦ', add_sub_cancel]
    obtain ⟨x0, hx0, hmin⟩ := V.exists_min_image (fun x => (Φ.symm (x - p)) i) hne
    refine ⟨(Φ.symm (x0 - p)) i + C / 2, fun x hx => abs_le.2 ⟨?_, ?_⟩⟩
    · linarith only [hmin x hx]
    · linarith [hC _ _ (mem x hx) (mem x0 hx0)]
  obtain ⟨m0, hm0⟩ := mid 0 A fun y z a b => (hw y z a b).1
  obtain ⟨m1, hm1⟩ := mid 1 B fun y z a b => (hw y z a b).2
  obtain ⟨q, f, hf, hq⟩ := MinimalityExtra.boxWithoutCornerHasLargeSection (l 0) (l 1) (l 2) h0 h1 h2
  let c0 : ℝ³ →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 3) : ℝ³ →L[ℝ] ℝ).toLinearMap ∘ₗ Φ.symm.toLinearMap
  let c1 : ℝ³ →ₗ[ℝ] ℝ := (EuclideanSpace.proj (1 : Fin 3) : ℝ³ →L[ℝ] ℝ).toLinearMap ∘ₗ Φ.symm.toLinearMap
  have hc0 : ∀ x, c0 x = (Φ.symm x) 0 := fun x => rfl
  have hc1 : ∀ x, c1 x = (Φ.symm x) 1 := fun x => rfl
  let N : ℝ³ →ₗ[ℝ] ℝ³ := pt e ∘ₗ (κ • (c0.smulRight (f 0) + c1.smulRight (f 1)))
  have hN : ∀ x, N x = pt e (κ • (c0 x • f 0 + c1 x • f 1)) := fun x => rfl
  let C : ℝ³ := p + pt e (ε • !₂[l 0, l 1, l 2] + (1 - 3 * ε) • q) - pt e (κ • (m0 • f 0 + m1 • f 1)) - N p
  let T : ℝ³ →ᵃ[ℝ] ℝ³ := N.toAffineMap + AffineMap.const ℝ ℝ³ C
  have hT : ∀ x, T x = N x + C := fun x => rfl
  have hTl : ∀ v, T.linear v = N v := fun v => by simp [T]
  refine MinimalityExtra.affineSelfMapIsRupert V T (ℝ ∙ e 2)ᗮ hint (fun x hx => ?_) ?_ fun v hv hv0 => ?_
  · have key := fun (i : Fin 2) (Y : ℝ) (D L' : ℝ) (hY : |Y| ≤ D / 2) (hD : κ * D ≤ (1 - 3 * ε) * L') =>
      show |κ * Y / (1 - 3 * ε)| ≤ L' / 2 by
        rw [abs_div, abs_mul, abs_of_nonneg hκ, abs_of_pos δ0, div_le_iff₀ δ0]
        linarith only [hD, mul_le_mul_of_nonneg_left hY hκ]
    have := box (hq _ _ (key 0 _ _ _ (hm0 x hx) hA) (key 1 _ _ _ (hm1 x hx) hB) _ rfl)
    rw [hT]
    convert this using 1
    have e0 : c0 x - c0 p = Φ.symm (x - p) 0 := by rw [← map_sub, hc0]
    have e1 : c1 x - c1 p = Φ.symm (x - p) 1 := by rw [← map_sub, hc1]
    rw [← e0, ← e1]
    have hs : (1 - 3 * ε) • (q + (κ * (c0 x - c0 p - m0) / (1 - 3 * ε)) • f 0 + (κ * (c1 x - c1 p - m1) / (1 - 3 * ε)) • f 1) =
        (1 - 3 * ε) • q + κ • ((c0 x - c0 p - m0) • f 0 + (c1 x - c1 p - m1) • f 1) := by
      simp only [smul_add, smul_smul]
      rw [mul_div_cancel₀ _ δ0.ne', mul_div_cancel₀ _ δ0.ne', add_assoc]
    rw [hs]
    simp only [C, hN, map_add, map_sub, map_smul, smul_add, smul_sub, sub_smul]
    abel
  · have h3 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e 2)
    have h4 : Module.finrank ℝ (ℝ ∙ e 2) ≤ 1 := (finrank_span_le_card _).trans (by simp)
    rw [finrank_euclideanSpace_fin] at h3
    omega
  · -- lengths
    rw [hTl, hN]
    have hv2 : ⟪v, e 2⟫ = 0 := by
      rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hv
    have ev : v = (c0 v • e 0 + c1 v • e 1) + (Φ.symm v) 2 • e 2 := by
      conv_lhs => rw [← hΦ' v]
      rw [pt_apply, Fin.sum_univ_three, hc0, hc1]
    have n1 : ‖v‖ ^ 2 ≤ ‖c0 v • e 0 + c1 v • e 1‖ ^ 2 := by
      have i1 : ‖v‖ ^ 2 = ⟪v, c0 v • e 0 + c1 v • e 1⟫ := by
        rw [← real_inner_self_eq_norm_sq]
        conv_lhs => rw [ev, ← ev]
        nth_rewrite 2 [ev]
        rw [inner_add_right, real_inner_smul_right v (e 2), hv2, mul_zero, add_zero]
      have i2 := real_inner_le_norm v (c0 v • e 0 + c1 v • e 1)
      have i3 : ‖v‖ ≤ ‖c0 v • e 0 + c1 v • e 1‖ := by
        have := norm_pos_iff.2 hv0
        by_contra hc
        push Not at hc
        nlinarith only [i1, i2, this, hc]
      gcongr
    have n2 := n1.trans (hmu _ _)
    have nf : ‖c0 v • f 0 + c1 v • f 1‖ ^ 2 = c0 v ^ 2 + c1 v ^ 2 := by
      have a := MinimalityExtra.SectionShadow.inner_self_one hf
      have b := MinimalityExtra.SectionShadow.inner_01 hf
      have c := MinimalityExtra.SectionShadow.inner_10 hf
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, a, b, c]
      ring
    have n3 := hlam (κ • (c0 v • f 0 + c1 v • f 1))
    rw [norm_smul, mul_pow, nf, Real.norm_of_nonneg hκ] at n3
    have pos : 0 < c0 v ^ 2 + c1 v ^ 2 := by
      have : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 hv0; positivity
      by_contra hc
      have : c0 v ^ 2 + c1 v ^ 2 = 0 := le_antisymm (not_lt.1 hc) (by positivity)
      rw [this, mul_zero] at n2
      linarith
    have n4 : ‖v‖ ^ 2 < ‖pt e (κ • (c0 v • f 0 + c1 v • f 1))‖ ^ 2 := by nlinarith only [h, n2, n3, pos]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) n4

/-! ### Right boxes -/

theorem _root_.MinimalityExtra.solidWithBoxWithoutCornerIsRupert : MinimalityExtra.SolidWithBoxWithoutCornerIsRupert := by
  intro V u p a b c A B ha hab hbc hA hB hσ hw
  have hb : 0 < b := by linarith only [ha, hab]
  have L0 := L_pos
  have L1 : 1 < (3 / √8 : ℝ) := by nlinarith only [L0, L_sq]
  have pin : ∀ y : ℝ³, pt u y = y 0 • u 0 + y 1 • u 1 + y 2 • u 2 := fun y => by rw [pt_apply, Fin.sum_univ_three]
  have pn : ∀ y : ℝ³, ‖pt u y‖ ^ 2 = ‖y‖ ^ 2 := fun y => by
    rw [← real_inner_self_eq_norm_sq, pin, MinimalityExtra.SectionShadow.inner_in_basis, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]; ring
  -- the common factor
  obtain ⟨κ, k1, k2, k3⟩ : ∃ κ : ℝ, 1 < κ ∧ κ * A ≤ 3 / √8 * a ∧ κ * B ≤ 3 / √8 * b := by
    have f : ∀ {X Y : ℝ}, 0 < Y → X < 3 / √8 * Y → ∃ κ : ℝ, 1 < κ ∧ ∀ κ' : ℝ, 0 ≤ κ' → κ' ≤ κ → κ' * X ≤ 3 / √8 * Y := by
      intro X Y hY hX
      have hZ : 0 < max X Y := lt_max_of_lt_right hY
      have hm : max X Y < 3 / √8 * Y := max_lt hX (by nlinarith only [L1, hY])
      refine ⟨3 / √8 * Y / max X Y, (one_lt_div hZ).2 hm, fun κ' h0 h => ?_⟩
      rw [le_div_iff₀ hZ] at h
      exact (mul_le_mul_of_nonneg_left (le_max_left X Y) h0).trans h
    obtain ⟨κ1, a1, a2⟩ := f ha hA
    obtain ⟨κ2, b1, b2⟩ := f hb hB
    have h1 : 1 < min κ1 κ2 := lt_min a1 b1
    exact ⟨_, h1, a2 _ (by linarith only [h1]) (min_le_left _ _), b2 _ (by linarith only [h1]) (min_le_right _ _)⟩
  refine isRupert_of_widths (p := p) (e := u) (l := ![a, b, c]) (ε := 0) (A := A) (B := B) (lam := 1) (mu := 1) (κ := κ) ha hab hbc
    le_rfl (by norm_num) (fun σ s1 s2 => ⟨0, by simp, ?_⟩) (fun y z hy hz => ?_) one_pos (fun y => by rw [one_mul, pn])
    (fun s t => ?_) (by linarith only [k1]) (by simpa using k2) (by simpa using k3) (by nlinarith only [k1])
  · have := hσ σ s1 s2
    simpa [Fin.sum_univ_three] using this
  · have o : ∀ i j, ⟪u i, u j⟫ = if i = j then (1 : ℝ) else 0 := orthonormal_iff_ite.mp u.orthonormal
    have := hw _ hy _ hz
    rw [add_sub_add_left_eq_sub, ← map_sub, pin] at this
    simpa [inner_add_right, real_inner_smul_right, o] using this
  · have := pn !₂[s, t, 0]
    rw [pin, EuclideanSpace.norm_sq_eq !₂[s, t, 0], Fin.sum_univ_three] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, add_zero, Real.norm_eq_abs, sq_abs] at this
    rw [this]; linarith only []

/-! ### Oblique boxes with angles close to right angles -/

theorem gram_low {e : Fin 3 → ℝ³} {m : ℝ} (h1 : ∀ i, ‖e i‖ = 1) (hm : ∀ i j, i ≠ j → |⟪e i, e j⟫| ≤ m) (y : ℝ³) :
    (1 - 2 * m) * ‖y‖ ^ 2 ≤ ‖pt e y‖ ^ 2 := by
  have h11 : ∀ i, ⟪e i, e i⟫ = 1 := fun i => by rw [real_inner_self_eq_norm_sq, h1, one_pow]
  have b : ∀ i j, i ≠ j → -(m * (y i ^ 2 + y j ^ 2)) ≤ 2 * (y i * y j * ⟪e i, e j⟫) := fun i j h => by
    have h2 := (abs_le.1 (mulb (le_refl |y i * y j|) (hm i j h))).1
    have h3 : 0 ≤ m := (abs_nonneg _).trans (hm i j h)
    have h4 : 2 * |y i * y j| ≤ y i ^ 2 + y j ^ 2 := by
      rw [abs_mul]; linarith only [sq_nonneg (|y i| - |y j|), sq_abs (y i), sq_abs (y j)]
    nlinarith only [h2, h3, h4]
  rw [EuclideanSpace.norm_sq_eq y, ← real_inner_self_eq_norm_sq, pt_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h11, Real.norm_eq_abs, sq_abs]
  rw [real_inner_comm (e 0) (e 1), real_inner_comm (e 0) (e 2), real_inner_comm (e 1) (e 2)]
  linarith only [b 0 1 (by decide), b 0 2 (by decide), b 1 2 (by decide)]

theorem gram_high {e e' : ℝ³} {m : ℝ} (h1 : ‖e‖ = 1) (h2 : ‖e'‖ = 1) (hm : |⟪e, e'⟫| ≤ m) (s t : ℝ) :
    ‖s • e + t • e'‖ ^ 2 ≤ (1 + m) * (s ^ 2 + t ^ 2) := by
  have h3 := (abs_le.1 (mulb (le_refl |s * t|) hm)).2
  have h5 : 0 ≤ m := (abs_nonneg _).trans hm
  have h4 : 2 * |s * t| ≤ s ^ 2 + t ^ 2 := by
    rw [abs_mul]; linarith only [sq_nonneg (|s| - |t|), sq_abs s, sq_abs t]
  rw [norm_add_sq_real, norm_smul, norm_smul, h1, h2, real_inner_smul_left, real_inner_smul_right, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  nlinarith only [h3, h5, h4]

theorem _root_.MinimalityExtra.solidNearObliqueBoxWithoutCornerIsRupert :
    MinimalityExtra.SolidNearObliqueBoxWithoutCornerIsRupert := by
  intro V p e l ε m he hm h0 h1 h2 hε h hσ hw
  have hε0 : 0 ≤ ε := by
    obtain ⟨x, hx, -⟩ := hσ 0 (fun _ => Or.inl rfl) ⟨0, rfl⟩
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hx 0)) h0
  have m0 : 0 ≤ m := (abs_nonneg _).trans (hm 0 1 (by decide))
  have pos : 0 < 1 - 2 * m := by
    by_contra hc
    have : 9 / 8 * (1 - 3 * ε) ^ 2 * (1 - 2 * m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hc)
    have : 0 < (1 + m) * (1 + 2 * ε) ^ 2 := by positivity
    linarith
  have E0 : 0 < 1 + 2 * ε := by linarith only [hε0]
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 3 / √8 * (1 - 3 * ε) / (1 + 2 * ε) := ⟨_, rfl⟩
  have k1 : κ * (1 + 2 * ε) = 3 / √8 * (1 - 3 * ε) := by rw [hκ]; field_simp
  have k0 : 0 ≤ κ := by rw [hκ]; exact div_nonneg (mul_nonneg L_pos.le (by linarith only [hε])) E0.le
  have k2 : κ ^ 2 * (1 + 2 * ε) ^ 2 = 9 / 8 * (1 - 3 * ε) ^ 2 := by
    rw [← mul_pow, k1, mul_pow, ← L_sq]; ring
  refine isRupert_of_widths (p := p) (e := e) (A := (1 + 2 * ε) * l 0) (B := (1 + 2 * ε) * l 1) (κ := κ) h0 h1 h2 hε0 hε hσ
    (fun y z hy hz => ?_) pos (gram_low he hm) (gram_high (he 0) (he 1) (hm 0 1 (by decide))) k0 ?_ ?_ ?_
  · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hw y hy
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hw z hz
    constructor
    · linarith only [a2, b1]
    · nlinarith only [h1, hε0, a4, b3]
  · rw [← mul_assoc, k1]; exact le_of_eq (by ring)
  · rw [← mul_assoc, k1]; exact le_of_eq (by ring)
  · have : (1 + m) * (1 + 2 * ε) ^ 2 < κ ^ 2 * (1 - 2 * m) * (1 + 2 * ε) ^ 2 := by
      rw [show κ ^ 2 * (1 - 2 * m) * (1 + 2 * ε) ^ 2 = κ ^ 2 * (1 + 2 * ε) ^ 2 * (1 - 2 * m) by ring, k2]; exact h
    exact lt_of_mul_lt_mul_right this (by positivity)

/-! ### Seven points near an oblique box without a corner -/

theorem solid_eq (r e1 e2 e3 : ℝ³) (P : Fin 7 → C3) : solid r e1 e2 e3 P =
    {r + lin e1 e2 e3 (P 0), r + lin e1 e2 e3 (P 1), r + lin e1 e2 e3 (P 2), r + lin e1 e2 e3 (P 3), r + lin e1 e2 e3 (P 4),
      r + lin e1 e2 e3 (P 5), r + lin e1 e2 e3 (P 6)} := by
  ext p
  simp only [solid, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨n, rfl⟩
    rcases seven n with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rintro (h | h | h | h | h | h | h) <;> exact ⟨_, h.symm⟩

theorem lin_smul {a : ℝ} (ha : a ≠ 0) (e1 e2 e3 : ℝ³) (u v w : ℝ) :
    lin (a • e1) (a • e2) (a • e3) (u / a, v / a, w / a) = u • e1 + v • e2 + w • e3 := by
  simp only [lin, smul_smul, div_mul_cancel₀ _ ha]

theorem reorder (a b c d x y z : ℝ³) : ({a, b, c, d, x, y, z} : Finset ℝ³) = {a, b, d, c, z, y, x} ∧
    ({a, b, c, d, x, y, z} : Finset ℝ³) = {a, c, b, d, x, z, y} := by
  constructor <;> ext w <;> simp only [mem_insert, mem_singleton] <;> tauto

/-- `Near.hasInwardMotion` with the lengths and errors not divided by `a`. -/
theorem unimodal_of_axes {p e1 e2 e3 : ℝ³} {a ε l1 l2 l3 x1 x2 x3 y1 y2 y3 w1 w2 w3 : ℝ} (ha : 0 < a) (hD : det3 e1 e2 e3 ≠ 0)
    (n1 : ‖e1‖ = 1) (n2 : ‖e2‖ = 1) (n3 : ‖e3‖ = 1) (hl1 : a ≤ l1) (hl2 : a ≤ l2) (hl3 : a ≤ l3) (h0 : 0 < ε) (hε : ε ≤ 1 / 150)
    (hx : |x1| ≤ ε * a ∧ |x2| ≤ ε * a ∧ |x3| ≤ ε * a) (hy : |y1| ≤ ε * a ∧ |y2| ≤ ε * a ∧ |y3| ≤ ε * a)
    (hw : |w1| ≤ ε * a ∧ |w2| ≤ ε * a ∧ |w3| ≤ ε * a)
    (m1 : |⟪e1, e2⟫| ≤ |⟪e1, e3⟫|) (m2 : |⟪e2, e3⟫| ≤ |⟪e1, e3⟫|) (hm : 5 / 2 * ε < |⟪e1, e3⟫|) :
    IsLocallyRupert {p, p + l1 • e1, p + l2 • e2, p + l3 • e3, p + l1 • e1 + l2 • e2 + (x1 • e1 + x2 • e2 + x3 • e3),
      p + l2 • e2 + l3 • e3 + (y1 • e1 + y2 • e2 + y3 • e3), p + l1 • e1 + l3 • e3 + (w1 • e1 + w2 • e2 + w3 • e3)} := by
  have k : ∀ {x : ℝ}, |x| ≤ ε * a → |x / a| ≤ ε := fun h => by rwa [abs_div, abs_of_pos ha, div_le_iff₀ ha]
  have k' : ∀ {x : ℝ}, a ≤ x → 1 ≤ x / a := fun h => by rwa [le_div_iff₀ ha, one_mul]
  have N : Near ε (l1 / a) (l2 / a) (l3 / a) (x1 / a) (x2 / a) (x3 / a) (y1 / a) (y2 / a) (y3 / a) (w1 / a) (w2 / a) (w3 / a) :=
    ⟨h0, hε, k' hl1, k' hl2, k' hl3, k hx.1, k hx.2.1, k hx.2.2, k hy.1, k hy.2.1, k hy.2.2, k hw.1, k hw.2.1, k hw.2.2⟩
  have hD' : det3 (a • e1) (a • e2) (a • e3) ≠ 0 := by
    have : det3 (a • e1) (a • e2) (a • e3) = a ^ 3 * det3 e1 e2 e3 := by
      simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]
    exact mul_ne_zero (by positivity) hD
  have s : ∀ x y : ℝ³, ⟪a • x, a • y⟫ = a * a * ⟪x, y⟫ := fun x y => by
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  have o : ∀ {x : ℝ³}, ‖x‖ = 1 → ⟪a • x, a • x⟫ = a * a := fun {x} h => by
    rw [s, real_inner_self_eq_norm_sq, h]; ring
  have h13 : |⟪e1, e3⟫| ≤ 1 := by
    have := abs_real_inner_le_norm e1 e3; rwa [n1, n3, one_mul] at this
  have H := (N.hasInwardMotion (r := p) hD' (mul_pos ha ha) (o n1) (o n2) (o n3) (s _ _) (s _ _) (s _ _) m1 m2 h13 hm).isLocallyRupert
  have z := lin_smul ha.ne' e1 e2 e3
  have e0 : lin (a • e1) (a • e2) (a • e3) (0, 0, 0) = 0 := by simp [lin]
  have q1 : lin (a • e1) (a • e2) (a • e3) (l1 / a, 0, 0) = l1 • e1 := by have := z l1 0 0; simpa using this
  have q2 : lin (a • e1) (a • e2) (a • e3) (0, l2 / a, 0) = l2 • e2 := by have := z 0 l2 0; simpa using this
  have q3 : lin (a • e1) (a • e2) (a • e3) (0, 0, l3 / a) = l3 • e3 := by have := z 0 0 l3; simpa using this
  rw [solid_eq, Q0, Q1, Q2, Q3, Q4, Q5, Q6, e0, q1, q2, q3] at H
  simp only [← add_div, z] at H
  rw [add_zero] at H
  have b4 : p + l1 • e1 + l2 • e2 + (x1 • e1 + x2 • e2 + x3 • e3) = p + ((l1 + x1) • e1 + (l2 + x2) • e2 + x3 • e3) := by module
  have b5 : p + l2 • e2 + l3 • e3 + (y1 • e1 + y2 • e2 + y3 • e3) = p + (y1 • e1 + (l2 + y2) • e2 + (l3 + y3) • e3) := by module
  have b6 : p + l1 • e1 + l3 • e3 + (w1 • e1 + w2 • e2 + w3 • e3) = p + ((l1 + w1) • e1 + w2 • e2 + (l3 + w3) • e3) := by module
  rw [b4, b5, b6]
  exact H

theorem _root_.MinimalityExtra.obliqueBoxWithoutCornerIsUnimodal : MinimalityExtra.ObliqueBoxWithoutCornerIsUnimodal := by
  intro p e l x y z a ε' hli he ha hl hε' herr' hbig'
  -- the exact box is also a box with small errors
  obtain ⟨ε, h0, hε, hle, hbig⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 150 ∧ ε' ≤ ε ∧ ∃ i j, i ≠ j ∧ 5 / 2 * ε < |⟪e i, e j⟫| := by
    obtain ⟨i, j, hij, h⟩ := hbig'
    have h00 : 0 ≤ ε' := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (herr' 0).1) ha
    rcases h00.lt_or_eq with h1 | h1
    · exact ⟨ε', h1, hε', le_rfl, i, j, hij, h⟩
    · rw [← h1, mul_zero] at h
      refine ⟨min (1 / 150) (|⟪e i, e j⟫| / 5), lt_min (by norm_num) (by linarith only [h]), min_le_left _ _, ?_, i, j, hij, ?_⟩
      · rw [← h1]; exact (lt_min (by norm_num) (by linarith only [h])).le
      · linarith only [h, min_le_right (1 / 150 : ℝ) (|⟪e i, e j⟫| / 5)]
  have herr : ∀ i, |x i| ≤ ε * a ∧ |y i| ≤ ε * a ∧ |z i| ≤ ε * a := fun i => by
    have k : ε' * a ≤ ε * a := mul_le_mul_of_nonneg_right hle ha.le
    exact ⟨(herr' i).1.trans k, (herr' i).2.1.trans k, (herr' i).2.2.trans k⟩
  have hD : det3 (e 0) (e 1) (e 2) ≠ 0 := by
    apply EdgeShadow.det3_ne_zero_of_linearIndependent
    convert hli using 1
    ext i : 1
    fin_cases i <;> rfl
  have D1 : det3 (e 0) (e 2) (e 1) ≠ 0 := by
    have : det3 (e 0) (e 2) (e 1) = -det3 (e 0) (e 1) (e 2) := by simp only [det3_expand]; ring
    rw [this]; exact neg_ne_zero.2 hD
  have D2 : det3 (e 1) (e 0) (e 2) ≠ 0 := by
    have : det3 (e 1) (e 0) (e 2) = -det3 (e 0) (e 1) (e 2) := by simp only [det3_expand]; ring
    rw [this]; exact neg_ne_zero.2 hD
  have ex := fun i => (herr i).1
  have ey := fun i => (herr i).2.1
  have ez := fun i => (herr i).2.2
  have c10 := real_inner_comm (e 0) (e 1)
  have c20 := real_inner_comm (e 0) (e 2)
  have c21 := real_inner_comm (e 1) (e 2)
  have some : 5 / 2 * ε < |⟪e 0, e 1⟫| ∨ 5 / 2 * ε < |⟪e 0, e 2⟫| ∨ 5 / 2 * ε < |⟪e 1, e 2⟫| := by
    obtain ⟨i, j, hij, h⟩ := hbig
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inl ?_; rw [← c10]; exact h
    · exact absurd rfl hij
    · exact Or.inr (Or.inr h)
    · refine Or.inr (Or.inl ?_); rw [← c20]; exact h
    · refine Or.inr (Or.inr ?_); rw [← c21]; exact h
    · exact absurd rfl hij
  have S : ∀ v : Fin 3 → ℝ, ∑ i, v i • e i = v 0 • e 0 + v 1 • e 1 + v 2 • e 2 := fun v => Fin.sum_univ_three _
  rw [S, S, S]
  have big : (|⟪e 0, e 1⟫| ≤ |⟪e 0, e 2⟫| ∧ |⟪e 1, e 2⟫| ≤ |⟪e 0, e 2⟫| ∧ 5 / 2 * ε < |⟪e 0, e 2⟫|) ∨
      (|⟪e 0, e 2⟫| ≤ |⟪e 0, e 1⟫| ∧ |⟪e 1, e 2⟫| ≤ |⟪e 0, e 1⟫| ∧ 5 / 2 * ε < |⟪e 0, e 1⟫|) ∨
      (|⟪e 0, e 1⟫| ≤ |⟪e 1, e 2⟫| ∧ |⟪e 0, e 2⟫| ≤ |⟪e 1, e 2⟫| ∧ 5 / 2 * ε < |⟪e 1, e 2⟫|) := by
    generalize |⟪e 0, e 1⟫| = α at *
    generalize |⟪e 0, e 2⟫| = β at *
    generalize |⟪e 1, e 2⟫| = γ at *
    rcases le_total α β with h1 | h1 <;> rcases le_total β γ with h2 | h2 <;> rcases le_total α γ with h3 | h3 <;>
      rcases some with h | h | h <;>
      first
      | exact Or.inl ⟨by linarith only [h1, h2, h3], by linarith only [h1, h3, h2], by linarith⟩
      | exact Or.inr (Or.inl ⟨by linarith only [h1], by linarith only [h3, h1, h2], by linarith⟩)
      | exact Or.inr (Or.inr ⟨by linarith only [h1, h2, h3], by linarith only [h2], by linarith⟩)
  rcases big with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact unimodal_of_axes ha hD (he 0) (he 1) (he 2) (hl 0) (hl 1) (hl 2) h0 hε ⟨ex 0, ex 1, ex 2⟩ ⟨ey 0, ey 1, ey 2⟩
      ⟨ez 0, ez 1, ez 2⟩ h1 h2 h3
  · have H := unimodal_of_axes (p := p) ha D1 (he 0) (he 2) (he 1) (hl 0) (hl 2) (hl 1) h0 hε ⟨ez 0, ez 2, ez 1⟩ ⟨ey 0, ey 2, ey 1⟩
      ⟨ex 0, ex 2, ex 1⟩ h1 (by rw [c21]; exact h2) h3
    convert H using 1
    have a1 : p + l 0 • e 0 + l 1 • e 1 + (x 0 • e 0 + x 1 • e 1 + x 2 • e 2) =
      p + l 0 • e 0 + l 1 • e 1 + (x 0 • e 0 + x 2 • e 2 + x 1 • e 1) := by module
    have a2 : p + l 1 • e 1 + l 2 • e 2 + (y 0 • e 0 + y 1 • e 1 + y 2 • e 2) =
      p + l 2 • e 2 + l 1 • e 1 + (y 0 • e 0 + y 2 • e 2 + y 1 • e 1) := by module
    have a3 : p + l 0 • e 0 + l 2 • e 2 + (z 0 • e 0 + z 1 • e 1 + z 2 • e 2) =
      p + l 0 • e 0 + l 2 • e 2 + (z 0 • e 0 + z 2 • e 2 + z 1 • e 1) := by module
    rw [a1, a2, a3]
    exact (reorder ..).1
  · have H := unimodal_of_axes (p := p) ha D2 (he 1) (he 0) (he 2) (hl 1) (hl 0) (hl 2) h0 hε ⟨ex 1, ex 0, ex 2⟩ ⟨ez 1, ez 0, ez 2⟩
      ⟨ey 1, ey 0, ey 2⟩ (by rw [c10]; exact h1) h2 h3
    convert H using 1
    have a1 : p + l 0 • e 0 + l 1 • e 1 + (x 0 • e 0 + x 1 • e 1 + x 2 • e 2) =
      p + l 1 • e 1 + l 0 • e 0 + (x 1 • e 1 + x 0 • e 0 + x 2 • e 2) := by module
    have a2 : p + l 1 • e 1 + l 2 • e 2 + (y 0 • e 0 + y 1 • e 1 + y 2 • e 2) =
      p + l 1 • e 1 + l 2 • e 2 + (y 1 • e 1 + y 0 • e 0 + y 2 • e 2) := by module
    have a3 : p + l 0 • e 0 + l 2 • e 2 + (z 0 • e 0 + z 1 • e 1 + z 2 • e 2) =
      p + l 0 • e 0 + l 2 • e 2 + (z 1 • e 1 + z 0 • e 0 + z 2 • e 2) := by module
    rw [a1, a2, a3]
    exact (reorder ..).2

theorem _root_.MinimalityExtra.sevenPointsNearObliqueBoxAreRupert : MinimalityExtra.SevenPointsNearObliqueBoxAreRupert := by
  intro p e l x y z a hli he ha hl herr
  by_cases hbig : ∃ i j, i ≠ j ∧ 5 / 2 * (1 / 150 : ℝ) < |⟪e i, e j⟫|
  · exact (MinimalityExtra.obliqueBoxWithoutCornerIsUnimodal p e l x y z a (1 / 150) hli he ha hl le_rfl
      (fun i => by have := herr i; rwa [show (1 / 150 : ℝ) * a = a / 150 by ring]) hbig).isRupert
  push Not at hbig
  have a0 : (0 : ℝ) ≤ a / 150 := by positivity
  have S : ∀ v : Fin 3 → ℝ, ∑ i, v i • e i = v 0 • e 0 + v 1 • e 1 + v 2 • e 2 := fun v => Fin.sum_univ_three _
  generalize hV : ({p, p + l 0 • e 0, p + l 1 • e 1, p + l 2 • e 2, p + l 0 • e 0 + l 1 • e 1 + ∑ i, x i • e i,
      p + l 1 • e 1 + l 2 • e 2 + ∑ i, y i • e i, p + l 0 • e 0 + l 2 • e 2 + ∑ i, z i • e i} : Finset ℝ³) = V
  have e0 : p = p + ∑ i, (![0, 0, 0] : Fin 3 → ℝ) i • e i := by rw [S]; simp
  have e1 : p + l 0 • e 0 = p + ∑ i, (![l 0, 0, 0] : Fin 3 → ℝ) i • e i := by rw [S]; simp
  have e2 : p + l 1 • e 1 = p + ∑ i, (![0, l 1, 0] : Fin 3 → ℝ) i • e i := by rw [S]; simp
  have e3 : p + l 2 • e 2 = p + ∑ i, (![0, 0, l 2] : Fin 3 → ℝ) i • e i := by rw [S]; simp
  have e4 : p + l 0 • e 0 + l 1 • e 1 + ∑ i, x i • e i = p + ∑ i, (![l 0 + x 0, l 1 + x 1, x 2] : Fin 3 → ℝ) i • e i := by
    rw [S, S]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; module
  have e5 : p + l 1 • e 1 + l 2 • e 2 + ∑ i, y i • e i = p + ∑ i, (![y 0, l 1 + y 1, l 2 + y 2] : Fin 3 → ℝ) i • e i := by
    rw [S, S]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; module
  have e6 : p + l 0 • e 0 + l 2 • e 2 + ∑ i, z i • e i = p + ∑ i, (![l 0 + z 0, z 1, l 2 + z 2] : Fin 3 → ℝ) i • e i := by
    rw [S, S]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; module
  -- the coordinates of the seven points
  have wid : ∀ v : Fin 3 → ℝ, p + ∑ i, v i • e i ∈ V → ∀ i, -(a / 150) ≤ v i ∧ v i ≤ l i + a / 150 := by
    intro v hv
    have eq : ∀ c : Fin 3 → ℝ, p + ∑ i, v i • e i = p + ∑ i, c i • e i → v = c := fun c h => by
      have h1 : ∑ i, (v i - c i) • e i = 0 := by
        simp only [sub_smul, sum_sub_distrib]; rw [add_left_cancel h, sub_self]
      ext i
      linarith only [Fintype.linearIndependent_iff.1 hli _ h1 i]
    have X := fun i => abs_le.1 (herr i).1
    have Y := fun i => abs_le.1 (herr i).2.1
    have Z := fun i => abs_le.1 (herr i).2.2
    have X0 := X 0; have X1 := X 1; have X2 := X 2; have Y0 := Y 0; have Y1 := Y 1; have Y2 := Y 2
    have Z0 := Z 0; have Z1 := Z 1; have Z2 := Z 2
    have l0 := hl 0; have l1 := hl 1; have l2 := hl 2
    rw [← hV, e4, e5, e6] at hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with h | h | h | h | h | h | h
    · have := eq _ (h.trans e0); subst this
      intro i; fin_cases i <;> simp <;> constructor <;> linarith only [ha, l0, l1, l2]
    · have := eq _ (h.trans e1); subst this
      intro i; fin_cases i <;> simp <;> constructor <;> linarith only [ha, l0, l1, l2]
    · have := eq _ (h.trans e2); subst this
      intro i; fin_cases i <;> simp <;> constructor <;> linarith only [ha, l0, l1, l2]
    · have := eq _ (h.trans e3); subst this
      intro i; fin_cases i <;> simp <;> constructor <;> linarith only [ha, l0, l1, l2]
    · have := eq _ h; subst this
      intro i; fin_cases i <;> simp <;> constructor <;> linarith only [ha, X0, l0, X1, l1, X2, l2]
    · have := eq _ h; subst this
      intro i; fin_cases i <;> simp <;> constructor <;> linarith only [Y0, ha, l0, Y1, l1, Y2, l2]
    · have := eq _ h; subst this
      intro i; fin_cases i <;> simp <;> constructor <;> linarith only [ha, Z0, l0, Z1, l1, Z2, l2]
  have cor : ∀ σ : Fin 3 → ℝ, (∀ i, σ i = 0 ∨ σ i = 1) → (∃ i, σ i = 0) → ∃ w : Fin 3 → ℝ, (∀ i, |w i| ≤ a / 150) ∧
      p + ∑ i, (σ i * l i + w i) • e i ∈ V := by
    intro σ h1 h2
    have mk : ∀ (w c : Fin 3 → ℝ), (∀ i, |w i| ≤ a / 150) → p + ∑ i, c i • e i ∈ V → (∀ i, σ i * l i + w i = c i) →
        ∃ w : Fin 3 → ℝ, (∀ i, |w i| ≤ a / 150) ∧ p + ∑ i, (σ i * l i + w i) • e i ∈ V := fun w c a b h =>
      ⟨w, a, by simp only [h]; exact b⟩
    have z0 : ∀ i : Fin 3, |(0 : Fin 3 → ℝ) i| ≤ a / 150 := fun i => by simpa using a0
    have X := fun i => (herr i).1
    have Y := fun i => (herr i).2.1
    have Z := fun i => (herr i).2.2
    rcases h1 0 with s0 | s0 <;> rcases h1 1 with s1 | s1 <;> rcases h1 2 with s2 | s2
    · exact mk 0 _ z0 (by rw [← e0, ← hV]; simp) (by intro i; fin_cases i <;> simp [s0, s1, s2])
    · exact mk 0 _ z0 (by rw [← e3, ← hV]; simp) (by intro i; fin_cases i <;> simp [s0, s1, s2])
    · exact mk 0 _ z0 (by rw [← e2, ← hV]; simp) (by intro i; fin_cases i <;> simp [s0, s1, s2])
    · exact mk y _ Y (by rw [← e5, ← hV]; simp) (by intro i; fin_cases i <;> simp [s0, s1, s2])
    · exact mk 0 _ z0 (by rw [← e1, ← hV]; simp) (by intro i; fin_cases i <;> simp [s0, s1, s2])
    · exact mk z _ Z (by rw [← e6, ← hV]; simp) (by intro i; fin_cases i <;> simp [s0, s1, s2])
    · exact mk x _ X (by rw [← e4, ← hV]; simp) (by intro i; fin_cases i <;> simp [s0, s1, s2])
    · obtain ⟨i, hi⟩ := h2
      fin_cases i
      exacts [absurd (s0.symm.trans hi) one_ne_zero, absurd (s1.symm.trans hi) one_ne_zero, absurd (s2.symm.trans hi) one_ne_zero]
  -- the edges in the order of their lengths
  let π := Tuple.sort l
  have hπ : Monotone (l ∘ π) := Tuple.monotone_sort l
  have re : ∀ v : Fin 3 → ℝ, ∑ i, v i • e (π i) = ∑ j, v (π.symm j) • e j := fun v => by
    have := Equiv.sum_comp π fun j => v (π.symm j) • e j
    simpa only [Equiv.symm_apply_apply] using this
  have hle : 1 / 150 * a ≤ 1 / 150 * (l ∘ π) 0 := by have := hl (π 0); simp only [Function.comp]; linarith
  refine MinimalityExtra.solidNearObliqueBoxWithoutCornerIsRupert V p (e ∘ π) (l ∘ π) (1 / 150) (1 / 60) (fun i => he _)
    (fun i j h => (hbig _ _ (fun h' => h (π.injective h'))).trans (by norm_num)) (ha.trans_le (hl _)) (hπ (by decide)) (hπ (by decide))
    (by norm_num) (by norm_num) (fun σ s1 s2 => ?_) fun v hv => ?_
  · obtain ⟨w, w1, w2⟩ := cor (σ ∘ π.symm) (fun i => s1 _) (by obtain ⟨i, hi⟩ := s2; exact ⟨π i, by simpa using hi⟩)
    refine ⟨w ∘ π, fun i => (w1 _).trans (by linarith), subset_convexHull ℝ _ ?_⟩
    have := re fun i => σ i * l (π i) + w (π i)
    simp only [Function.comp, Equiv.apply_symm_apply] at this w2 ⊢
    rw [this]
    exact w2
  · have h1 := re v
    simp only [Function.comp] at hv h1 ⊢
    rw [h1] at hv
    have h2 := wid _ hv
    have a1 := h2 (π 0)
    have a2 := h2 (π 1)
    simp only [Equiv.symm_apply_apply] at a1 a2
    simp only [Function.comp] at hle
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end Minimality.ObliqueBox
