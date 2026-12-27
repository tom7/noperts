module

public import MinimalityExtra.EdgeShadowTwoEdges

@[expose] public section

/-!
# Two neighboring faces with all vertices but one

Two faces with the common edge `pq` contain all the vertices except `w`. Let `a` and `b` be the farthest vertices of the two
faces. If the shadow of `w` along `pq` is in the triangle `pab`, then this is the case of `EdgeShadow.lean`. If not, then
the shadow is the quadrilateral `p a w b`, and a small tilt of the view gives a rim with one peak:

* If the height of `w` is between the heights of `a` and `b`, say `a` is lower, then tilt so that the first face shows its lower
  boundary and the second one its upper boundary. The rim goes up from `a` over `w` to `b`.
* If `w` is higher than `a` and `b`, then tilt so that both faces show their lower boundaries. These are convex, so the only
  possible peak other than `w` is `p`. If `p` is higher than both of its neighbors, and `p` and `w` are on a common supporting plane that does
  not contain `q`, then the height of `w` is at most `X s + Y t`, where `X + Y > 1` and `s, t < 0` are at most the
  heights of `a` and `b` over `p`. This is a contradiction.
* If `w` is lower than both, turn the solid upside down. Then `q` takes the part of `p`.
* If `w` is level with `a` but not with `b`, then the tilt decides which one is higher. In the first two cases the tilt
  can be close to the direction from `a` to `p`. If this direction is not perpendicular to `wa`, one of the two cases applies.
-/

open scoped RealInnerProductSpace
open Finset Minimality

namespace Minimality.EdgeShadow

/-! ### Tilts in coordinates -/

/-- The first-order change of the orientation under the tilt by `k A + l B`. -/
def secK (k l : ℝ) (x y z : ℝ × ℝ × ℝ) : ℝ :=
  k * ((y.2.1 - x.2.1) * (z.2.2 - x.2.2) - (y.2.2 - x.2.2) * (z.2.1 - x.2.1)) -
    l * ((y.1 - x.1) * (z.2.2 - x.2.2) - (y.2.2 - x.2.2) * (z.1 - x.1))

/-- `z` is not on the wrong side of `xy`, to first order in the tilt. -/
def SideK (k l : ℝ) (x y z : ℝ × ℝ × ℝ) : Prop := br x y z ≤ 0 ∧ (br x y z = 0 → secK k l x y z ≤ 0)

section
variable {x y y' z : ℝ × ℝ × ℝ} {hA hB hd k l : ℝ}

/-- No peak on the lower chain of the first face. -/
theorem no_peak_lowerA (hl : l < 0) (hd0 : 0 < hd) (Dx : 0 ≤ x.2.1) (Dy' : 0 ≤ y'.2.1) (h0 : 0 < y.1) (h1 : y.1 < 1)
    (hy : y.2.1 = 0) (a1 : SideK k l x y (1, 0, 0)) (b1 : SideK k l x y (0, 1, 0)) (p1 : SideK k l x y (0, 0, 0))
    (s : SideK k l x y y') (b2 : SideK k l y y' (0, 1, 0)) (p2 : SideK k l y y' (0, 0, 0))
    (a2 : SideK k l y y' (1, 0, 0))
    (l1 : dep hA hB hd x < dep hA hB hd y) (l2 : dep hA hB hd y' < dep hA hB hd y) : False := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  obtain ⟨z1, z2, z3⟩ := y'
  simp only [SideK, br, secK, dep] at *
  subst hy
  have hx2 : x2 = 0 := by nlinarith only [Dx, h1, a1.1]
  subst hx2
  have hz2 : z2 = 0 := by nlinarith only [h0, Dy', p2.1]
  subst hz2
  have e1 : y1 ≤ x1 := by linarith [b1.1]
  have e2 : z1 ≤ y1 := by linarith [b2.1]
  have hsec : ∀ t : ℝ, k * 0 - l * t ≤ 0 → t ≤ 0 := fun t ht => by
    by_contra hc
    linarith only [ht, mul_pos_of_neg_of_neg hl (show -t < 0 by linarith only [hc])]
  have e1' : y1 < x1 := by
    refine lt_of_le_of_ne e1 fun e => ?_
    subst e
    have h3 : 0 < y3 - x3 := by nlinarith only [hd0, l1]
    have := hsec ((y3 - x3) * y1) (by have := p1.2 (by ring); linarith)
    nlinarith only [hd0, h0, l1, this]
  have e2' : z1 < y1 := by
    refine lt_of_le_of_ne e2 fun e => ?_
    subst e
    have h3 : 0 < y3 - z3 := by nlinarith only [hd0, l2]
    have := hsec ((y3 - z3) * (1 - z1)) (by have := a2.2 (by ring); linarith)
    nlinarith only [hd0, h1, l2, this]
  have k1 : (y1 - x1) * (z3 - x3) - (y3 - x3) * (z1 - x1) ≤ 0 :=
    hsec _ (by have := s.2 (by ring); linarith)
  have k2 := mul_le_mul_of_nonneg_right k1 hd0.le
  have k3 : 0 < (x1 - y1) * ((y1 * hA + 0 * hB + y3 * hd) - (z1 * hA + 0 * hB + z3 * hd)) :=
    mul_pos (by linarith) (by linarith)
  have k4 : 0 < (y1 - z1) * ((y1 * hA + 0 * hB + y3 * hd) - (x1 * hA + 0 * hB + x3 * hd)) :=
    mul_pos (by linarith) (by linarith)
  linarith

/-- No peak on the lower chain of the second face. -/
theorem no_peak_lowerB (hk : k < 0) (hd0 : 0 < hd) (Dx : 0 ≤ x.1) (Dy' : 0 ≤ y'.1) (h0 : 0 < y.2.1) (h1 : y.2.1 < 1)
    (hy : y.1 = 0) (a1 : SideK k l x y (1, 0, 0)) (p1 : SideK k l x y (0, 0, 0))
    (b1 : SideK k l x y (0, 1, 0))
    (s : SideK k l x y y') (b2 : SideK k l y y' (0, 1, 0)) (p2 : SideK k l y y' (0, 0, 0))
    (a2 : SideK k l y y' (1, 0, 0))
    (l1 : dep hA hB hd x < dep hA hB hd y) (l2 : dep hA hB hd y' < dep hA hB hd y) : False := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  obtain ⟨z1, z2, z3⟩ := y'
  simp only [SideK, br, secK, dep] at *
  subst hy
  have hx1 : x1 = 0 := by nlinarith only [Dx, h0, p1.1]
  subst hx1
  have hz1 : z1 = 0 := by nlinarith only [h1, Dy', b2.1]
  subst hz1
  have e1 : x2 ≤ y2 := by linarith [a1.1]
  have e2 : y2 ≤ z2 := by linarith [a2.1]
  have hsec : ∀ t : ℝ, k * t - l * 0 ≤ 0 → 0 ≤ t := fun t ht => by
    by_contra hc
    linarith only [ht, mul_pos_of_neg_of_neg hk (not_le.1 hc)]
  have e1' : x2 < y2 := by
    refine lt_of_le_of_ne e1 fun e => ?_
    subst e
    have h3 : 0 < y3 - x3 := by nlinarith only [hd0, l1]
    have := hsec (-((y3 - x3) * (1 - x2))) (by have := b1.2 (by ring); linarith)
    nlinarith only [hd0, h1, l1, this]
  have e2' : y2 < z2 := by
    refine lt_of_le_of_ne e2 fun e => ?_
    subst e
    have h3 : 0 < y3 - z3 := by nlinarith only [hd0, l2]
    have := hsec (-((y3 - z3) * y2)) (by have := p2.2 (by ring); linarith)
    nlinarith only [hd0, h0, l2, this]
  have k1 : 0 ≤ (y2 - x2) * (z3 - x3) - (y3 - x3) * (z2 - x2) :=
    hsec _ (by have := s.2 (by ring); linarith)
  have k2 := mul_nonneg k1 hd0.le
  have k3 : 0 < (y2 - x2) * ((0 * hA + y2 * hB + y3 * hd) - (0 * hA + z2 * hB + z3 * hd)) :=
    mul_pos (by linarith) (by linarith)
  have k4 : 0 < (z2 - y2) * ((0 * hA + y2 * hB + y3 * hd) - (0 * hA + x2 * hB + x3 * hd)) :=
    mul_pos (by linarith) (by linarith)
  linarith

/-- A step down on the upper chain of the second face, away from `p`: All points further out are lower. -/
theorem upper_rightK (hk : 0 < k) (hd0 : 0 < hd) (Dy' : 0 ≤ y'.1) (hy : y.1 = 0) (h1 : y.2.1 < 1)
    (b2 : SideK k l y y' (0, 1, 0)) (a2 : SideK k l y y' (1, 0, 0)) (s : SideK k l y y' z) (hz : z.1 = 0)
    (hyz : y.2.1 ≤ z.2.1) (l2 : dep hA hB hd y' < dep hA hB hd y) : dep hA hB hd z ≤ dep hA hB hd y := by
  obtain ⟨x1, x2, x3⟩ := z
  obtain ⟨y1, y2, y3⟩ := y
  obtain ⟨z1, z2, z3⟩ := y'
  simp only [SideK, br, secK, dep] at *
  subst hy hz
  have hz1 : z1 = 0 := by nlinarith only [h1, Dy', b2.1]
  subst hz1
  have e2 : y2 ≤ z2 := by linarith [a2.1]
  have hsec : ∀ t : ℝ, k * t - l * 0 ≤ 0 → t ≤ 0 := fun t ht => by
    by_contra hc
    linarith only [ht, mul_pos hk (not_le.1 hc)]
  have e2' : y2 < z2 := by
    refine lt_of_le_of_ne e2 fun e => ?_
    subst e
    have h3 : 0 < y3 - z3 := by nlinarith only [hd0, l2]
    have := hsec ((y3 - z3) * (1 - y2)) (by have := b2.2 (by ring); linarith)
    nlinarith only [hd0, h1, l2, this]
  have k1 : (z2 - y2) * (x3 - y3) - (z3 - y3) * (x2 - y2) ≤ 0 :=
    hsec _ (by have := s.2 (by ring); linarith)
  have k2 := mul_le_mul_of_nonneg_right k1 hd0.le
  have k3 := mul_nonneg (sub_nonneg.2 hyz) (sub_nonneg.2 l2.le)
  by_contra hc
  have k4 := mul_pos (sub_pos.2 e2') (sub_pos.2 (not_le.1 hc))
  linarith

/-- A step up on the upper chain of the second face, away from `p`: All points further in are lower. -/
theorem upper_leftK (hk : 0 < k) (hd0 : 0 < hd) (Dx : 0 ≤ x.1) (hy : y.1 = 0) (h0 : 0 < y.2.1)
    (p1 : SideK k l x y (0, 0, 0)) (a1 : SideK k l x y (1, 0, 0)) (s : SideK k l x y z) (hz : z.1 = 0)
    (hzy : z.2.1 ≤ y.2.1) (l1 : dep hA hB hd x < dep hA hB hd y) : dep hA hB hd z ≤ dep hA hB hd y := by
  obtain ⟨z1, z2, z3⟩ := z
  obtain ⟨y1, y2, y3⟩ := y
  obtain ⟨x1, x2, x3⟩ := x
  simp only [SideK, br, secK, dep] at *
  subst hy hz
  have hx1 : x1 = 0 := by nlinarith only [h0, Dx, p1.1]
  subst hx1
  have e1 : x2 ≤ y2 := by linarith [a1.1]
  have hsec : ∀ t : ℝ, k * t - l * 0 ≤ 0 → t ≤ 0 := fun t ht => by
    by_contra hc
    linarith only [ht, mul_pos hk (not_le.1 hc)]
  have e1' : x2 < y2 := by
    refine lt_of_le_of_ne e1 fun e => ?_
    subst e
    have h3 : 0 < y3 - x3 := by nlinarith only [hd0, l1]
    have := hsec ((y3 - x3) * x2) (by have := p1.2 (by ring); linarith)
    nlinarith only [hd0, h0, l1, this]
  have k1 : (y2 - x2) * (z3 - x3) - (y3 - x3) * (z2 - x2) ≤ 0 :=
    hsec _ (by have := s.2 (by ring); linarith)
  have k2 := mul_le_mul_of_nonneg_right k1 hd0.le
  have k3 := mul_nonneg (sub_nonneg.2 hzy) (sub_nonneg.2 l1.le)
  by_contra hc
  have k4 := mul_pos (sub_pos.2 e1') (sub_pos.2 (not_le.1 hc))
  linarith

/-- With both lower chains visible, a peak at `p` is impossible if `p` and `w` are on a supporting plane that does not
contain `q`. In the coordinates this is the plane `z = c x + e y`. -/
theorem no_peak_corner (hd0 : 0 < hd) {X Y Z c e : ℝ} (hX : 0 < X) (hY : 0 < Y) (hXY : 1 < X + Y) (hc : c ≤ 0) (he : e ≤ 0)
    (hZ : Z = c * X + e * Y) {x1 x3 y2 y3 : ℝ} (hx1 : 0 < x1) (hy2 : 0 < y2) (hx : c * x1 ≤ x3) (hy : e * y2 ≤ y3)
    (l1 : x1 * hA + x3 * hd < 0) (l2 : y2 * hB + y3 * hd < 0)
    (wa : hA < X * hA + Y * hB + Z * hd) (wb : hB < X * hA + Y * hB + Z * hd) : False := by
  have s1 : hA + c * hd < 0 := by
    by_contra h
    linarith only [l1, mul_nonneg hx1.le (not_lt.1 h), mul_le_mul_of_nonneg_right hx hd0.le]
  have s2 : hB + e * hd < 0 := by
    by_contra h
    linarith only [l2, mul_nonneg hy2.le (not_lt.1 h), mul_le_mul_of_nonneg_right hy hd0.le]
  have h1 : X * hA + Y * hB + Z * hd = X * (hA + c * hd) + Y * (hB + e * hd) := by rw [hZ]; ring
  rw [h1] at wa wb
  have c1 := mul_nonneg_of_nonpos_of_nonpos hc (neg_nonpos.2 hd0.le)
  have c2 := mul_nonneg_of_nonpos_of_nonpos he (neg_nonpos.2 hd0.le)
  rcases le_total (hA + c * hd) (hB + e * hd) with h | h
  · linarith only [wb, c2, mul_le_mul_of_nonneg_left h hX.le, mul_pos (sub_pos.2 hXY) (neg_pos.2 s2)]
  · linarith only [wa, c1, mul_le_mul_of_nonneg_left h hY.le, mul_pos (sub_pos.2 hXY) (neg_pos.2 s1)]

end

/-! ### The view -/

/-- Coordinates in a frame are unique. -/
theorem coords_unique {A B d : ℝ³} (hD : det3 A B d ≠ 0) {x y : ℝ × ℝ × ℝ}
    (e : x.1 • A + x.2.1 • B + x.2.2 • d = y.1 • A + y.2.1 • B + y.2.2 • d) : x = y := by
  have e1 := congrArg (fun t => det3 t B d) e
  have e2 := congrArg (fun t => det3 A t d) e
  have e3 := congrArg (fun t => det3 A B t) e
  have f1 : (x.1 - y.1) * det3 A B d = 0 := by
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e1 ⊢
    linear_combination e1
  have f2 : (x.2.1 - y.2.1) * det3 A B d = 0 := by
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e2 ⊢
    linear_combination e2
  have f3 : (x.2.2 - y.2.2) * det3 A B d = 0 := by
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e3 ⊢
    linear_combination e3
  have g1 := (mul_eq_zero.1 f1).resolve_right hD
  have g2 := (mul_eq_zero.1 f2).resolve_right hD
  have g3 := (mul_eq_zero.1 f3).resolve_right hD
  exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))

/-- `x` is lower than `y` in the direction `q - p`, or after a small tilt of this direction by `v`. -/
def LowerAt (p q v x y : ℝ³) : Prop :=
  ⟪x, q - p⟫ < ⟪y, q - p⟫ ∨ ⟪x, q - p⟫ = ⟪y, q - p⟫ ∧ 0 < ⟪y - x, v⟫

/-- A generic view close to `d = q - p`, tilted by `k (a - p) + l (b - p)`, and what the coordinates `c` say about it. -/
theorem exists_tilted_view {V : Finset ℝ³} {p q a b : ℝ³} (k l : ℝ) (hp : p ∈ V) (hq : q ∈ V)
    (hD : det3 (a - p) (b - p) (q - p) ≠ 0)
    (hline : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → cross (y - x) (z - x) ≠ 0)
    (c : ℝ³ → ℝ × ℝ × ℝ)
    (hc : ∀ v ∈ V, v - p = (c v).1 • (a - p) + (c v).2.1 • (b - p) + (c v).2.2 • (q - p)) :
    ∃ (w : ℝ³) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ w ≠ 0 ∧
      (∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → det3 (y - x) (z - x) w ≠ 0) ∧
      (∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, br (c x) (c y) (c z) < 0 → 0 < det3 (y - x) (z - x) (σ • w)) ∧
      (∀ x y, RimEdge V (σ • w) x y → ∀ z ∈ V, SideK k l (c x) (c y) (c z)) ∧
      (∀ x ∈ V, ∀ y ∈ V, LowerAt p q (k • (a - p) + l • (b - p)) x y → ⟪x, w⟫ < ⟪y, w⟫) ∧
      (∀ x ∈ V, ∀ y ∈ V, x ≠ y → ⟪x, w⟫ ≠ ⟪y, w⟫) ∧
      0 < ⟪q - p, w⟫ ∧
      ∀ x ∈ V, ⟪x, w⟫ = ⟪p, w⟫ + dep ⟪a - p, w⟫ ⟪b - p, w⟫ ⟪q - p, w⟫ (c x) := by
  classical
  set A := a - p with hA
  set B := b - p with hB
  set d := q - p with hd
  obtain ⟨σ, hσ, hσD⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * det3 A B d < 0 := by
    rcases lt_or_gt_of_ne hD with h | h
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  let M : Finset ℝ³ := ((V ×ˢ V ×ˢ V).image fun t => σ • cross (t.2.1 - t.1) (t.2.2 - t.1)) ∪
    (V ×ˢ V).image fun t => t.2 - t.1
  have hM3 : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, σ • cross (y - x) (z - x) ∈ M := fun x hx y hy z hz =>
    mem_union_left _ (mem_image.2 ⟨(x, y, z), by simp [hx, hy, hz], rfl⟩)
  have hM2 : ∀ x ∈ V, ∀ y ∈ V, y - x ∈ M := fun x hx y hy =>
    mem_union_right _ (mem_image.2 ⟨(x, y), by simp [hx, hy], rfl⟩)
  obtain ⟨w, hpos, hgen⟩ := exists_generic_view M d (k • A + l • B)
  have hin : ∀ s t u : ℝ³, ⟪σ • cross s t, u⟫ = σ * det3 s t u := fun s t u => by
    rw [real_inner_smul_left]; rfl
  have hdw : ∀ s t : ℝ³, det3 s t (σ • w) = σ * det3 s t w := fun s t => by
    simp only [det3, real_inner_smul_right]
  have hdiff : ∀ x ∈ V, ∀ y ∈ V, y - x = ((c y).1 - (c x).1) • A + ((c y).2.1 - (c x).2.1) • B +
      ((c y).2.2 - (c x).2.2) • d := by
    intro x hx y hy
    have e1 := hc x hx
    have e2 := hc y hy
    calc y - x = (y - p) - (x - p) := by abel
      _ = _ := by rw [e1, e2]; module
  have hdet0 : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V,
      σ * det3 (y - x) (z - x) d = br (c x) (c y) (c z) * (σ * det3 A B d) := by
    intro x hx y hy z hz
    rw [hdiff x hx y hy, hdiff x hx z hz]
    simp only [br, det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hdet1 : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V,
      σ * det3 (y - x) (z - x) (k • A + l • B) = secK k l (c x) (c y) (c z) * (σ * det3 A B d) := by
    intro x hx y hy z hz
    rw [hdiff x hx y hy, hdiff x hx z hz]
    simp only [secK, det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hlex : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V,
      (br (c x) (c y) (c z) < 0 ∨ br (c x) (c y) (c z) = 0 ∧ secK k l (c x) (c y) (c z) < 0) →
      0 < det3 (y - x) (z - x) (σ • w) := by
    intro x hx y hy z hz h
    rw [hdw, ← hin]
    apply hpos _ (hM3 x hx y hy z hz)
    rw [hin, hin, hdet0 x hx y hy z hz, hdet1 x hx y hy z hz]
    rcases h with h | ⟨h, h'⟩
    · left; exact mul_pos_of_neg_of_neg h hσD
    · right; exact ⟨by rw [h, zero_mul], mul_pos_of_neg_of_neg h' hσD⟩
  have hdinj : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ⟪x, w⟫ ≠ ⟪y, w⟫ := by
    intro x hx y hy hne h
    have := hgen _ (hM2 x hx y hy) (sub_ne_zero.2 hne.symm)
    rw [inner_sub_left] at this
    exact this (by linarith)
  have hpq : p ≠ q := by rintro rfl; exact hD (by simp [hd, det3])
  have hd0 : 0 < ⟪d, w⟫ := by
    apply hpos _ (hM2 p hp q hq)
    left
    exact real_inner_self_pos.2 (sub_ne_zero.2 hpq.symm)
  refine ⟨w, σ, hσ, by rintro rfl; simp at hd0, fun x hx y hy z hz h1 h2 h3 h0 => ?_,
    fun x hx y hy z hz h => hlex x hx y hy z hz (Or.inl h), fun x y h z hz => ?_, fun x hx y hy h => ?_, hdinj, hd0,
    fun x hx => ?_⟩
  · apply hgen _ (hM3 x hx y hy z hz) (smul_ne_zero hσ0 (hline x hx y hy z hz h1 h2 h3))
    rw [hin, h0, mul_zero]
  · by_cases h1 : z = x
    · subst h1; simp only [SideK, br, secK]; constructor <;> intros <;> linarith
    by_cases h2 : z = y
    · subst h2; simp only [SideK, br, secK]; constructor <;> intros <;> linarith
    have h3 := h.2.2.2 z hz h1 h2
    have e1 : br (c x) (c z) (c y) = -br (c x) (c y) (c z) := by simp only [br]; ring
    have e2 : secK k l (c x) (c z) (c y) = -secK k l (c x) (c y) (c z) := by simp only [secK]; ring
    have h4 := hlex x h.1 z hz y h.2.1
    rw [det3_swap, e1, e2] at h4
    constructor
    · by_contra hcon
      have := h4 (Or.inl (by linarith))
      linarith
    · intro h0
      by_contra hcon
      have := h4 (Or.inr ⟨by linarith, by linarith⟩)
      linarith
  · have := hpos _ (hM2 x hx y hy) (by
      rcases h with h | ⟨h, h'⟩
      · left; rw [inner_sub_left]; linarith
      · right; exact ⟨by rw [inner_sub_left]; linarith, h'⟩)
    rw [inner_sub_left] at this
    linarith
  · have : ⟪x - p, w⟫ = dep ⟪A, w⟫ ⟪B, w⟫ ⟪d, w⟫ (c x) := by
      rw [hc x hx]; simp only [dep, inner_add_left, real_inner_smul_left]
    rw [inner_sub_left] at this
    linarith

/-! ### The quadrilateral shadow -/

/-- The shadow along `pq` is the quadrilateral `p a w b`. All vertices except `w` are over the sides `pa` and `pb`, and only
one vertex is over each of `a`, `b`. The coordinates of a vertex `v` are `c v`. -/
structure QuadShadow (V : Finset ℝ³) (p q a b w : ℝ³) (c : ℝ³ → ℝ × ℝ × ℝ) : Prop where
  hp : p ∈ V
  hq : q ∈ V
  ha : a ∈ V
  hb : b ∈ V
  hw : w ∈ V
  hD : det3 (a - p) (b - p) (q - p) ≠ 0
  hline : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → cross (y - x) (z - x) ≠ 0
  hc : ∀ v ∈ V, v - p = (c v).1 • (a - p) + (c v).2.1 • (b - p) + (c v).2.2 • (q - p)
  nonneg : ∀ v ∈ V, 0 ≤ (c v).1 ∧ 0 ≤ (c v).2.1
  side : ∀ v ∈ V, v ≠ w → (c v).1 = 0 ∨ (c v).2.1 = 0
  farA : ∀ v ∈ V, v ≠ w → v ≠ a → (c v).1 < 1
  farB : ∀ v ∈ V, v ≠ w → v ≠ b → (c v).2.1 < 1
  outer : 0 < (c w).1 ∧ 0 < (c w).2.1 ∧ 1 < (c w).1 + (c w).2.1

namespace QuadShadow
variable {V : Finset ℝ³} {p q a b w : ℝ³} {c : ℝ³ → ℝ × ℝ × ℝ}

theorem cp (h : QuadShadow V p q a b w c) : c p = (0, 0, 0) :=
  coords_unique h.hD ((h.hc p h.hp).symm.trans (by simp))

theorem cq (h : QuadShadow V p q a b w c) : c q = (0, 0, 1) :=
  coords_unique h.hD ((h.hc q h.hq).symm.trans (by simp))

theorem ca (h : QuadShadow V p q a b w c) : c a = (1, 0, 0) :=
  coords_unique h.hD ((h.hc a h.ha).symm.trans (by simp))

theorem cb (h : QuadShadow V p q a b w c) : c b = (0, 1, 0) :=
  coords_unique h.hD ((h.hc b h.hb).symm.trans (by simp))

theorem ne_w (h : QuadShadow V p q a b w c) : p ≠ w ∧ q ≠ w ∧ a ≠ w ∧ b ≠ w := by
  have o := h.outer
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · rw [h.cp] at o; simp at o
  · rw [h.cq] at o; simp at o
  · rw [h.ca] at o; simp at o
  · rw [h.cb] at o; simp at o

/-- Over `p` there are only `p` and `q`. -/
theorem over_p (h : QuadShadow V p q a b w c) {v : ℝ³} (hv : v ∈ V) (h1 : (c v).1 = 0) (h2 : (c v).2.1 = 0) :
    v = p ∨ v = q := by
  by_contra hcon
  push Not at hcon
  have hpq : p ≠ q := by rintro rfl; exact h.hD (by simp [det3])
  apply h.hline p h.hp q h.hq v hv hpq (Ne.symm hcon.1) (Ne.symm hcon.2)
  rw [h.hc v hv, h1, h2, zero_smul, zero_smul, zero_add, zero_add]
  exact cross_smul_self _ _

theorem swap (h : QuadShadow V p q a b w c) :
    QuadShadow V p q b a w fun v => ((c v).2.1, (c v).1, (c v).2.2) where
  hp := h.hp
  hq := h.hq
  ha := h.hb
  hb := h.ha
  hw := h.hw
  hD := by rw [det3_swap]; exact neg_ne_zero.2 h.hD
  hline := h.hline
  hc v hv := by rw [h.hc v hv]; module
  nonneg v hv := (h.nonneg v hv).symm
  side v hv hne := (h.side v hv hne).symm
  farA := h.farB
  farB := h.farA
  outer := ⟨h.outer.2.1, h.outer.1, by linarith [h.outer.2.2]⟩

/-- The edges `bw` and `wa` of the shadow are edges of the rim. -/
theorem br_neg (h : QuadShadow V p q a b w c) : ∀ z ∈ V, z ≠ w →
    (z ≠ b → br (c b) (c w) (c z) < 0) ∧ (z ≠ a → br (c w) (c a) (c z) < 0) := by
  intro z hz hzw
  obtain ⟨o1, o2, o3⟩ := h.outer
  obtain ⟨n1, n2⟩ := h.nonneg z hz
  have hA := h.farA z hz hzw
  have hB := h.farB z hz hzw
  have lA : (c z).1 ≤ 1 := by
    by_cases e : z = a
    · rw [e, h.ca]
    · exact (hA e).le
  have lB : (c z).2.1 ≤ 1 := by
    by_cases e : z = b
    · rw [e, h.cb]
    · exact (hB e).le
  have hs := h.side z hz hzw
  rw [h.ca, h.cb]
  generalize c z = u at *
  generalize c w = W at *
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨X, Y, Z⟩ := W
  simp only [br] at *
  constructor <;> intro hne
  · have hB := hB hne
    rcases hs with e | e <;> subst e
    · linarith only [mul_pos o1 (sub_pos.2 hB)]
    · nlinarith only [lA, o1, o2, o3, mul_nonneg o2.le n1]
  · have hA := hA hne
    rcases hs with e | e <;> subst e
    · nlinarith only [lB, o1, o2, o3, mul_nonneg o1.le n2]
    · linarith only [mul_pos o2 (sub_pos.2 hA)]

/-- The height of `w` is between those of `a` and `b`. -/
theorem hasInwardMotion_of_between (h : QuadShadow V p q a b w c) {k l : ℝ} (hk : 0 < k) (hl : l < 0)
    (h1 : LowerAt p q (k • (a - p) + l • (b - p)) a w) (h2 : LowerAt p q (k • (a - p) + l • (b - p)) w b) : HasInwardMotion V := by
  classical
  obtain ⟨w', σ, hσ, hw0, hgen, hbr, hside, hord, hinj, hd0, hdep⟩ :=
    exists_tilted_view k l h.hp h.hq h.hD h.hline c h.hc
  obtain ⟨npw, -, naw, nbw⟩ := h.ne_w
  have rbw : RimEdge V (σ • w') b w :=
    ⟨h.hb, h.hw, nbw, fun z hz z1 z2 => hbr b h.hb w h.hw z hz ((h.br_neg z hz z2).1 z1)⟩
  have rwa : RimEdge V (σ • w') w a :=
    ⟨h.hw, h.ha, naw.symm, fun z hz z1 z2 => hbr w h.hw a h.ha z hz ((h.br_neg z hz z1).2 z2)⟩
  have w1 := hord a h.ha w h.hw h1
  have w2 := hord w h.hw b h.hb h2
  -- the top of the upper chain
  obtain ⟨top, htop, hmax⟩ := exists_max_image (V.filter fun z => (c z).1 = 0) (fun z => ⟪z, w'⟫)
    ⟨p, by simp [h.hp, h.cp]⟩
  have htopV := (mem_filter.1 htop).1
  have npb : p ≠ b := by rintro rfl; have := h.cp.symm.trans h.cb; simp at this
  refine hasInwardMotion_of_localPeaks (p := b) (q := w) (r := p) (top := top) hσ hw0 hgen rbw h.hp npb npw ?_
  intro x y z hxy hyz hyt
  by_contra hcon
  push Not at hcon
  have hx := hxy.1
  have hy := hxy.2.1
  have hz := hyz.2.1
  have l1' := lt_of_le_of_ne hcon.1 (hinj x hx y hy hxy.2.2.1)
  have l2' := lt_of_le_of_ne hcon.2 (hinj z hz y hy hyz.2.2.1.symm)
  have l1 : dep ⟪a - p, w'⟫ ⟪b - p, w'⟫ ⟪q - p, w'⟫ (c x) < dep ⟪a - p, w'⟫ ⟪b - p, w'⟫ ⟪q - p, w'⟫ (c y) := by
    linarith [hdep x hx, hdep y hy]
  have l2 : dep ⟪a - p, w'⟫ ⟪b - p, w'⟫ ⟪q - p, w'⟫ (c z) < dep ⟪a - p, w'⟫ ⟪b - p, w'⟫ ⟪q - p, w'⟫ (c y) := by
    linarith [hdep z hz, hdep y hy]
  by_cases hyw : y = w
  · subst hyw
    rw [hxy.pred_unique rbw] at l1'
    linarith
  by_cases hya : y = a
  · subst hya
    rw [hxy.pred_unique rwa] at l1'
    linarith
  have sa1 := h.ca ▸ hside x y hxy a h.ha
  have sb1 := h.cb ▸ hside x y hxy b h.hb
  have sp1 := h.cp ▸ hside x y hxy p h.hp
  have sa2 := h.ca ▸ hside y z hyz a h.ha
  have sb2 := h.cb ▸ hside y z hyz b h.hb
  have sp2 := h.cp ▸ hside y z hyz p h.hp
  have Dx := h.nonneg x hx
  have Dy := h.nonneg y hy
  have Dz := h.nonneg z hz
  rcases Dy.1.lt_or_eq with h3 | h3
  · exact no_peak_lowerA hl hd0 Dx.2 Dz.2 h3 (h.farA y hy hyw hya)
      ((h.side y hy hyw).resolve_left h3.ne') sa1 sb1 sp1 (hside x y hxy z hz) sb2 sp2 sa2 l1 l2
  · have hle : ⟪top, w'⟫ ≤ ⟪y, w'⟫ := by
      have t0 := (mem_filter.1 htop).2
      have ntw : top ≠ w := by rintro rfl; exact h.outer.1.ne' t0
      have key : dep ⟪a - p, w'⟫ ⟪b - p, w'⟫ ⟪q - p, w'⟫ (c top) ≤ dep ⟪a - p, w'⟫ ⟪b - p, w'⟫ ⟪q - p, w'⟫ (c y) := by
        rcases le_total (c y).2.1 (c top).2.1 with h4 | h4
        · by_cases hyb : y = b
          · refine upper_leftK hk hd0 Dx.1 h3.symm (by rw [hyb, h.cb]; norm_num) sp1 sa1
              (hside x y hxy top htopV) t0 ?_ l1
            by_cases htb : top = b
            · rw [htb, hyb]
            · rw [hyb, h.cb]; exact (h.farB top htopV ntw htb).le
          · exact upper_rightK hk hd0 Dz.1 h3.symm (h.farB y hy hyw hyb) sb2 sa2
              (hside y z hyz top htopV) t0 h4 l2
        · rcases Dy.2.lt_or_eq with h5 | h5
          · exact upper_leftK hk hd0 Dx.1 h3.symm h5 sp1 sa1 (hside x y hxy top htopV) t0 h4 l1
          · exact upper_rightK hk hd0 Dz.1 h3.symm (by linarith) sb2 sa2 (hside y z hyz top htopV) t0
              (by linarith [(h.nonneg top htopV).2]) l2
      linarith [hdep y hy, hdep top htopV]
    exact hinj y hy top htopV hyt (le_antisymm (hmax y (mem_filter.2 ⟨hy, h3.symm⟩)) hle)

/-- `w` is higher than `a` and `b`, and `p` and `w` are on a supporting plane that does not contain `q`. -/
theorem hasInwardMotion_of_above (h : QuadShadow V p q a b w c) {k l : ℝ} (hk : k < 0) (hl : l < 0)
    (h1 : LowerAt p q (k • (a - p) + l • (b - p)) a w) (h2 : LowerAt p q (k • (a - p) + l • (b - p)) b w) {r s : ℝ} (hr : r ≤ 0) (hs : s ≤ 0)
    (hplane : ∀ v ∈ V, r * (c v).1 + s * (c v).2.1 ≤ (c v).2.2)
    (hwp : (c w).2.2 = r * (c w).1 + s * (c w).2.1) : HasInwardMotion V := by
  classical
  obtain ⟨w', σ, hσ, hw0, hgen, hbr, hside, hord, hinj, hd0, hdep⟩ :=
    exists_tilted_view k l h.hp h.hq h.hD h.hline c h.hc
  obtain ⟨npw, -, naw, nbw⟩ := h.ne_w
  have rbw : RimEdge V (σ • w') b w :=
    ⟨h.hb, h.hw, nbw, fun z hz z1 z2 => hbr b h.hb w h.hw z hz ((h.br_neg z hz z2).1 z1)⟩
  have rwa : RimEdge V (σ • w') w a :=
    ⟨h.hw, h.ha, naw.symm, fun z hz z1 z2 => hbr w h.hw a h.ha z hz ((h.br_neg z hz z1).2 z2)⟩
  have w1 := hord a h.ha w h.hw h1
  have w2 := hord b h.hb w h.hw h2
  have npb : p ≠ b := by rintro rfl; have := h.cp.symm.trans h.cb; simp at this
  refine hasInwardMotion_of_localPeaks (p := b) (q := w) (r := p) (top := w) hσ hw0 hgen rbw h.hp npb npw ?_
  intro x y z hxy hyz hyw
  by_contra hcon
  push Not at hcon
  have hx := hxy.1
  have hy := hxy.2.1
  have hz := hyz.2.1
  have l1' := lt_of_le_of_ne hcon.1 (hinj x hx y hy hxy.2.2.1)
  have l2' := lt_of_le_of_ne hcon.2 (hinj z hz y hy hyz.2.2.1.symm)
  have l1 : dep ⟪a - p, w'⟫ ⟪b - p, w'⟫ ⟪q - p, w'⟫ (c x) < dep ⟪a - p, w'⟫ ⟪b - p, w'⟫ ⟪q - p, w'⟫ (c y) := by
    linarith [hdep x hx, hdep y hy]
  have l2 : dep ⟪a - p, w'⟫ ⟪b - p, w'⟫ ⟪q - p, w'⟫ (c z) < dep ⟪a - p, w'⟫ ⟪b - p, w'⟫ ⟪q - p, w'⟫ (c y) := by
    linarith [hdep z hz, hdep y hy]
  by_cases hya : y = a
  · subst hya
    rw [hxy.pred_unique rwa] at l1'
    linarith
  have sa1 := h.ca ▸ hside x y hxy a h.ha
  have sb1 := h.cb ▸ hside x y hxy b h.hb
  have sp1 := h.cp ▸ hside x y hxy p h.hp
  have sa2 := h.ca ▸ hside y z hyz a h.ha
  have sb2 := h.cb ▸ hside y z hyz b h.hb
  have sp2 := h.cp ▸ hside y z hyz p h.hp
  have Dx := h.nonneg x hx
  have Dy := h.nonneg y hy
  have Dz := h.nonneg z hz
  rcases Dy.1.lt_or_eq with h3 | h3
  · exact no_peak_lowerA hl hd0 Dx.2 Dz.2 h3 (h.farA y hy hyw hya)
      ((h.side y hy hyw).resolve_left h3.ne') sa1 sb1 sp1 (hside x y hxy z hz) sb2 sp2 sa2 l1 l2
  by_cases hyb : y = b
  · -- the next vertex is `w`
    subst hyb
    have hzw : z = w := by
      by_contra hne
      have e1 := hyz.2.2.2 w h.hw (Ne.symm nbw) (Ne.symm hne)
      have e2 := rbw.2.2.2 z hz hyz.2.2.1.symm hne
      rw [det3_swap] at e2
      linarith
    rw [hzw] at l2'
    linarith
  rcases Dy.2.lt_or_eq with h4 | h4
  · exact no_peak_lowerB hk hd0 Dx.1 Dz.1 h4 (h.farB y hy hyw hyb) h3.symm sa1 sp1 sb1
      (hside x y hxy z hz) sb2 sp2 sa2 l1 l2
  rcases h.over_p hy h3.symm h4.symm with e | e
  · -- the corner `p`
    have hqp : ⟪p, w'⟫ < ⟪q, w'⟫ := by rw [inner_sub_left] at hd0; linarith
    subst e
    have mx := hplane x hx
    have mz := hplane z hz
    have da := hdep a h.ha
    have db := hdep b h.hb
    have dw := hdep w h.hw
    have o := h.outer
    have nx : (c x).1 = 0 → (c x).2.1 = 0 → False := fun e1 e2 => by
      rcases h.over_p hx e1 e2 with e | e
      · exact hxy.2.2.1 e
      · rw [e] at l1'; linarith
    have nz : (c z).1 = 0 → (c z).2.1 = 0 → False := fun e1 e2 => by
      rcases h.over_p hz e1 e2 with e | e
      · exact hyz.2.2.1 e.symm
      · rw [e] at l2'; linarith
    rw [h.ca] at da
    rw [h.cb] at db
    rw [h.cp] at *
    generalize c x = u at *
    generalize c z = t at *
    generalize c w = W at *
    obtain ⟨x1, x2, x3⟩ := u
    obtain ⟨z1, z2, z3⟩ := t
    obtain ⟨X, Y, Z⟩ := W
    simp only [SideK, br, secK, dep] at *
    have hx2 : x2 = 0 := by linarith only [Dx, sa1.1]
    have hz1 : z1 = 0 := by linarith only [Dz, sb2.1]
    subst hx2 hz1
    exact no_peak_corner (hA := ⟪a - y, w'⟫) (hB := ⟪b - y, w'⟫) (x1 := x1) (x3 := x3) (y2 := z2) (y3 := z3) hd0 o.1 o.2.1 o.2.2 hr hs hwp
      (lt_of_le_of_ne Dx.1 fun e => nx e.symm rfl) (lt_of_le_of_ne Dz.2 fun e => nz rfl e.symm)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · -- `q` is hidden
    subst e
    rw [h.cq] at sa2 sb2 sp2
    have nz := h.over_p hz
    have hz' : (c z).1 = 0 ∧ (c z).2.1 = 0 := by
      generalize c z = t at *
      obtain ⟨z1, z2, z3⟩ := t
      simp only [SideK, br, secK] at *
      have hz1 : z1 = 0 := by linarith only [Dz, sb2.1]
      subst hz1
      have := sp2.2 (by ring)
      refine ⟨rfl, le_antisymm ?_ Dz.2⟩
      by_contra hcon
      linarith [mul_neg_of_neg_of_pos hk (not_le.1 hcon)]
    rcases nz hz'.1 hz'.2 with e | e
    · rw [e, h.cp] at sa2
      simp only [SideK, br, secK] at sa2
      have := sa2.2 (by ring)
      linarith
    · exact hyz.2.2.1 e.symm

/-- The solid upside down. -/
theorem flip (h : QuadShadow V p q a b w c) :
    QuadShadow V q p a b w fun v => ((c v).1, (c v).2.1, 1 - (c v).1 - (c v).2.1 - (c v).2.2) where
  hp := h.hq
  hq := h.hp
  ha := h.ha
  hb := h.hb
  hw := h.hw
  hD := by
    have e : det3 (a - q) (b - q) (p - q) = -det3 (a - p) (b - p) (q - p) := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    rw [e]; exact neg_ne_zero.2 h.hD
  hline := h.hline
  hc v hv := by
    calc v - q = (v - p) - (q - p) := by abel
      _ = _ := by rw [h.hc v hv]; module
  nonneg := h.nonneg
  side := h.side
  farA := h.farA
  farB := h.farB
  outer := h.outer

/-- The supporting plane `α = 0` in coordinates. -/
theorem hasInwardMotion_of_above' (h : QuadShadow V p q a b w c) {k l : ℝ} (hk : k < 0) (hl : l < 0)
    (h1 : LowerAt p q (k • (a - p) + l • (b - p)) a w) (h2 : LowerAt p q (k • (a - p) + l • (b - p)) b w) {α : ℝ³ →ᵃ[ℝ] ℝ} (hα : ∀ v ∈ V, α v ≤ 0) (αp : α p = 0) (αw : α w = 0)
    (αq : α q < 0) : HasInwardMotion V := by
  have e : ∀ v ∈ V, α v = (c v).1 * α a + (c v).2.1 * α b + (c v).2.2 * α q := fun v hv => by
    rw [affine_combo α (h.hc v hv), αp]; ring
  have k1 : -(α a / α q) * α q = -α a := by rw [neg_mul, div_mul_cancel₀ _ αq.ne]
  have k2 : -(α b / α q) * α q = -α b := by rw [neg_mul, div_mul_cancel₀ _ αq.ne]
  refine h.hasInwardMotion_of_above hk hl h1 h2 (r := -(α a / α q)) (s := -(α b / α q))
    (neg_nonpos.2 (div_nonneg_of_nonpos (hα a h.ha) αq.le)) (neg_nonpos.2 (div_nonneg_of_nonpos (hα b h.hb) αq.le))
    (fun v hv => ?_) ?_
  · have h3 := hα v hv
    rw [e v hv] at h3
    by_contra hc
    have h4 := mul_neg_of_pos_of_neg (sub_pos.2 (not_le.1 hc)) αq
    have m1 : -(α a / α q) * α q * (c v).1 = -α a * (c v).1 := by rw [k1]
    have m2 : -(α b / α q) * α q * (c v).2.1 = -α b * (c v).2.1 := by rw [k2]
    linarith only [h3, h4, m1, m2]
  · have h3 := e w h.hw
    rw [αw] at h3
    have h4 : ((c w).2.2 - (-(α a / α q) * (c w).1 + -(α b / α q) * (c w).2.1)) * α q = 0 := by
      linear_combination -h3 - (c w).1 * k1 - (c w).2.1 * k2
    linarith only [(mul_eq_zero.1 h4).resolve_right αq.ne]

/-- `w` is level with `a`, and higher than `b`. -/
theorem hasInwardMotion_of_level (h : QuadShadow V p q a b w c) (h1 : ⟪a, q - p⟫ = ⟪w, q - p⟫)
    (h2 : ⟪b, q - p⟫ < ⟪w, q - p⟫) (hne : ⟪w - a, a - p⟫ ≠ 0) {α : ℝ³ →ᵃ[ℝ] ℝ} (hα : ∀ v ∈ V, α v ≤ 0) (αp : α p = 0)
    (αw : α w = 0) (αq : α q < 0) : HasInwardMotion V := by
  -- a small number `δ`, such that a multiple of `b - p` does not matter
  have small : ∀ x y : ℝ, 0 < x → ∃ δ : ℝ, 0 < δ ∧ 0 < x + δ * y := fun x y hx => by
    refine ⟨x / (2 * (|y| + 1)), by positivity, ?_⟩
    have h3 : x / (2 * (|y| + 1)) * (2 * (|y| + 1)) = x := div_mul_cancel₀ _ (by positivity)
    have h4 : 0 < x / (2 * (|y| + 1)) := by positivity
    linarith only [hx, h3, h4, mul_nonneg h4.le (show 0 ≤ y + |y| by linarith only [neg_abs_le y])]
  rcases lt_or_gt_of_ne hne with hn | hn
  · obtain ⟨δ, hδ, hpos⟩ := small (-⟪w - a, a - p⟫) (-⟪w - a, b - p⟫) (by linarith)
    refine h.hasInwardMotion_of_above' (k := -1) (l := -δ) (by norm_num) (by linarith) (Or.inr ⟨h1, ?_⟩) (Or.inl h2) hα αp αw αq
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith
  · obtain ⟨δ, hδ, hpos⟩ := small ⟪w - a, a - p⟫ (-⟪w - a, b - p⟫) hn
    refine h.swap.hasInwardMotion_of_between (k := δ) (l := -1) hδ (by norm_num) (Or.inl h2) (Or.inr ⟨h1.symm, ?_⟩)
    rw [← neg_sub w a, inner_neg_left, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith

end QuadShadow

/-- **Two neighboring faces with all vertices but one.** `w` is on a common supporting plane with `p` that does not contain `q`,
and on one with `q` that does not contain `p`. -/
theorem hasInwardMotion_of_twoFacesButOne {V : Finset ℝ³} {φ ψ α β : ℝ³ →ᵃ[ℝ] ℝ} {p q a b w : ℝ³}
    (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hp : p ∈ V) (hq : q ∈ V) (ha : a ∈ V) (hb : b ∈ V) (hw : w ∈ V)
    (φp : φ p = 0) (φq : φ q = 0) (ψp : ψ p = 0) (ψq : ψ q = 0)
    (hV : ∀ v ∈ V, φ v ≤ 0 ∧ ψ v ≤ 0 ∧ (v ≠ w → φ v = 0 ∨ ψ v = 0)) (φw : φ w < 0) (ψw : ψ w < 0)
    (φa : φ a = 0) (ψa : ψ a < 0) (ψb : ψ b = 0) (φb : φ b < 0)
    (amin : ∀ v ∈ V, v ≠ w → v ≠ a → ψ a < ψ v) (bmin : ∀ v ∈ V, v ≠ w → v ≠ b → φ b < φ v)
    (hα : ∀ v ∈ V, α v ≤ 0) (αp : α p = 0) (αw : α w = 0) (αq : α q < 0)
    (hβ : ∀ v ∈ V, β v ≤ 0) (βq : β q = 0) (βw : β w = 0) (βp : β p < 0)
    (tabw : ¬ (⟪a, q - p⟫ = ⟪w, q - p⟫ ∧ ⟪b, q - p⟫ = ⟪w, q - p⟫))
    (taw : ⟪a, q - p⟫ = ⟪w, q - p⟫ → ⟪w - a, a - p⟫ ≠ 0) (tbw : ⟪b, q - p⟫ = ⟪w, q - p⟫ → ⟪w - b, b - p⟫ ≠ 0) :
    HasInwardMotion V := by
  classical
  have hline := cross_ne_zero_of_convexIndependent hci
  have hD : det3 (a - p) (b - p) (q - p) ≠ 0 := by
    apply det3_ne_zero_of_linearIndependent
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have h0 : p - p = g 0 • (a - p) + g 1 • (b - p) + g 2 • (q - p) := by rw [hg, sub_self]
    have e1 := affine_combo φ h0
    have e2 := affine_combo ψ h0
    have e3 := affine_combo α h0
    rw [φp, φa, φq] at e1
    rw [ψp, ψb, ψq] at e2
    have g1 : g 1 = 0 := (mul_eq_zero.1 (show g 1 * φ b = 0 by linarith)).resolve_right φb.ne
    have g0 : g 0 = 0 := (mul_eq_zero.1 (show g 0 * ψ a = 0 by linarith only [e2])).resolve_right ψa.ne
    rw [αp, g0, g1] at e3
    have g2 : g 2 = 0 := (mul_eq_zero.1 (show g 2 * α q = 0 by linarith)).resolve_right αq.ne
    intro i; fin_cases i <;> assumption
  have hc' : ∀ v : ℝ³, ∃ c : ℝ × ℝ × ℝ, v - p = c.1 • (a - p) + c.2.1 • (b - p) + c.2.2 • (q - p) := fun v => by
    obtain ⟨x, y, z, h⟩ := exists_coords hD (v - p)
    exact ⟨(x, y, z), h⟩
  choose c hc using hc'
  have eφ : ∀ v, φ v = (c v).2.1 * φ b := fun v => by rw [affine_combo φ (hc v), φp, φa, φq]; ring
  have eψ : ∀ v, ψ v = (c v).1 * ψ a := fun v => by rw [affine_combo ψ (hc v), ψp, ψb, ψq]; ring
  have n1 : ∀ v ∈ V, 0 ≤ (c v).1 := fun v hv => by
    have := (hV v hv).2.1
    rw [eψ] at this
    by_contra h
    linarith [mul_pos_of_neg_of_neg (not_le.1 h) ψa]
  have n2 : ∀ v ∈ V, 0 ≤ (c v).2.1 := fun v hv => by
    have := (hV v hv).1
    rw [eφ] at this
    by_contra h
    linarith [mul_pos_of_neg_of_neg (not_le.1 h) φb]
  have hside : ∀ v ∈ V, v ≠ w → (c v).1 = 0 ∨ (c v).2.1 = 0 := fun v hv hne => by
    rcases (hV v hv).2.2 hne with h | h
    · rw [eφ] at h; exact Or.inr ((mul_eq_zero.1 h).resolve_right φb.ne)
    · rw [eψ] at h; exact Or.inl ((mul_eq_zero.1 h).resolve_right ψa.ne)
  have f1 : ∀ v ∈ V, v ≠ w → v ≠ a → (c v).1 < 1 := fun v hv h1 h2 => by
    have := amin v hv h1 h2
    rw [eψ v] at this
    by_contra h
    linarith only [this, mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (not_lt.1 h)) ψa.le]
  have f2 : ∀ v ∈ V, v ≠ w → v ≠ b → (c v).2.1 < 1 := fun v hv h1 h2 => by
    have := bmin v hv h1 h2
    rw [eφ v] at this
    by_contra h
    linarith only [this, mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (not_lt.1 h)) φb.le]
  have w1 : 0 < (c w).1 := lt_of_le_of_ne (n1 w hw) fun h => by
    have := eψ w
    rw [← h, zero_mul] at this
    linarith
  have w2 : 0 < (c w).2.1 := lt_of_le_of_ne (n2 w hw) fun h => by
    have := eφ w
    rw [← h, zero_mul] at this
    linarith
  have hneg : ∀ x : ℝ³, ⟪x, p - q⟫ = -⟪x, q - p⟫ := fun x => by rw [← neg_sub q p, inner_neg_right]
  rcases le_or_gt ((c w).1 + (c w).2.1) 1 with hin | hout
  · -- the shadow is a triangle
    have ca : c a = (1, 0, 0) := coords_unique hD ((hc a).symm.trans (by simp))
    have cb : c b = (0, 1, 0) := coords_unique hD ((hc b).symm.trans (by simp))
    have tri : ∀ v ∈ V, v ≠ w → (c v).1 + (c v).2.1 ≤ 1 ∧ ((c v).1 + (c v).2.1 = 1 → (c v).2.2 = 0) := by
      intro v hv hne
      by_cases hva : v = a
      · rw [hva, ca]; norm_num
      by_cases hvb : v = b
      · rw [hvb, cb]; norm_num
      have g1 := f1 v hv hne hva
      have g2 := f2 v hv hne hvb
      rcases hside v hv hne with h | h <;> rw [h]
      · exact ⟨by linarith, fun e => by linarith⟩
      · exact ⟨by linarith, fun e => by linarith⟩
    -- `w` is not over the side `ab`
    have hw1 : (c w).1 + (c w).2.1 = 1 → (c w).2.2 = 0 := fun h1 => by
      have e1 := affine_combo α (hc w)
      have e2 := affine_combo β (hc w)
      rw [αp, αw] at e1
      rw [βq, βw] at e2
      have a1 := mul_nonpos_of_nonneg_of_nonpos w1.le (hα a ha)
      have a2 := mul_nonpos_of_nonneg_of_nonpos w2.le (hα b hb)
      have b1 := mul_nonpos_of_nonneg_of_nonpos w1.le (hβ a ha)
      have b2 := mul_nonpos_of_nonneg_of_nonpos w2.le (hβ b hb)
      have e3 : (c w).2.2 * β p = (c w).1 * β a + (c w).2.1 * β b := by linear_combination e2 - β p * h1
      refine le_antisymm ?_ ?_
      · by_contra hcon
        linarith [mul_neg_of_pos_of_neg (not_le.1 hcon) αq]
      · by_contra hcon
        linarith [mul_pos_of_neg_of_neg (not_le.1 hcon) βp]
    have hall : ∀ v ∈ V, (c v).1 + (c v).2.1 ≤ 1 ∧ ((c v).1 + (c v).2.1 = 1 → (c v).2.2 = 0) := fun v hv => by
      by_cases hvw : v = w
      · rw [hvw]; exact ⟨hin, hw1⟩
      · exact tri v hv hvw
    have hC : ∀ v ∈ V, ∃ x y z : ℝ, v - p = x • (a - p) + y • (b - p) + z • (q - p) ∧
        0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ (x + y = 1 → 0 ≤ z) := fun v hv =>
      ⟨_, _, _, hc v, n1 v hv, n2 v hv, (hall v hv).1, fun h => ((hall v hv).2 h).ge⟩
    by_cases hab : ⟪a - b, q - p⟫ = 0
    swap
    · exact hasInwardMotion_of_edgeShadow hp hq ha hb hD hline hC hab
    have hba : ⟪b - a, q - p⟫ = 0 := by rw [← neg_sub, inner_neg_left, hab, neg_zero]
    rcases lt_or_ge 0 ⟪q - a, q - p⟫ with hh | hh
    · exact LevelShadow.hasInwardMotion ⟨hp, hq, ha, hb, hD, hline, hC, hba, hh⟩
    · -- turn the solid upside down
      have hD' : det3 (a - q) (b - q) (p - q) ≠ 0 := by
        have e : det3 (a - q) (b - q) (p - q) = -det3 (a - p) (b - p) (q - p) := by
          simp only [det3_expand, PiLp.sub_apply]; ring
        rw [e]; exact neg_ne_zero.2 hD
      have hdd : 0 < ⟪q - p, q - p⟫ :=
        real_inner_self_pos.2 (sub_ne_zero.2 (by rintro rfl; exact αq.ne αp))
      refine LevelShadow.hasInwardMotion ⟨hq, hp, ha, hb, hD', hline,
        fun v hv => ⟨(c v).1, (c v).2.1, 1 - (c v).1 - (c v).2.1 - (c v).2.2, ?_, n1 v hv, n2 v hv, (hall v hv).1,
          fun h => by linarith [(hall v hv).2 h]⟩, by rw [hneg, hba, neg_zero], ?_⟩
      · calc v - q = (v - p) - (q - p) := by abel
          _ = _ := by rw [hc v]; module
      · rw [hneg]
        have : ⟪q - p, q - p⟫ = ⟪q - a, q - p⟫ - ⟪p - a, q - p⟫ := by rw [← inner_sub_left]; congr 1; abel
        linarith
  · -- the shadow is a quadrilateral
    have Q : QuadShadow V p q a b w c := ⟨hp, hq, ha, hb, hw, hD, hline, fun v _ => hc v,
      fun v hv => ⟨n1 v hv, n2 v hv⟩, hside, f1, f2, w1, w2, hout⟩
    have hup : ∀ x : ℝ³, ⟪x, q - p⟫ = 0 → ⟪x, a - q⟫ = ⟪x, a - p⟫ ∧ ⟪x, b - q⟫ = ⟪x, b - p⟫ := fun x hx => by
      rw [show a - q = (a - p) - (q - p) by abel, show b - q = (b - p) - (q - p) by abel, inner_sub_right _ (a - p),
        inner_sub_right _ (b - p), hx]
      exact ⟨sub_zero _, sub_zero _⟩
    have m1 : (-1 : ℝ) < 0 := by norm_num
    rcases lt_trichotomy ⟪a, q - p⟫ ⟪w, q - p⟫ with h1 | h1 | h1 <;>
      rcases lt_trichotomy ⟪b, q - p⟫ ⟪w, q - p⟫ with h2 | h2 | h2
    · exact Q.hasInwardMotion_of_above' m1 m1 (Or.inl h1) (Or.inl h2) hα αp αw αq
    · exact Q.swap.hasInwardMotion_of_level h2 h1 (tbw h2) hα αp αw αq
    · exact Q.hasInwardMotion_of_between one_pos m1 (Or.inl h1) (Or.inl h2)
    · exact Q.hasInwardMotion_of_level h1 h2 (taw h1) hα αp αw αq
    · exact absurd ⟨h1, h2⟩ tabw
    · refine Q.flip.hasInwardMotion_of_level (by rw [hneg, hneg, h1]) (by rw [hneg, hneg]; linarith) ?_ hβ βq βw βp
      rw [(hup (w - a) (by rw [inner_sub_left, h1, sub_self])).1]; exact taw h1
    · exact Q.swap.hasInwardMotion_of_between one_pos m1 (Or.inl h2) (Or.inl h1)
    · refine Q.flip.swap.hasInwardMotion_of_level (by rw [hneg, hneg, h2]) (by rw [hneg, hneg]; linarith) ?_ hβ βq βw βp
      rw [(hup (w - b) (by rw [inner_sub_left, h2, sub_self])).2]; exact tbw h2
    · exact Q.flip.hasInwardMotion_of_above' m1 m1 (Or.inl (by rw [hneg, hneg]; linarith))
        (Or.inl (by rw [hneg, hneg]; linarith)) hβ βq βw βp

/-! ### The statement of `MinimalityExtra.lean` -/

theorem _root_.MinimalityExtra.twoFacesWithAllVerticesButOneIsLocallyRupert :
    MinimalityExtra.TwoFacesWithAllVerticesButOneIsLocallyRupert := by
  rintro V φ ψ p q a b w hci hp hq ha hb hw φp φq ψp ψq hV φw ψw ⟨φa, ψa, amin⟩ ⟨ψb, φb, bmin⟩
    ⟨α, hα, αp, αw, αq⟩ ⟨β, hβ, βq, βw, βp⟩ t1 t2 t3
  exact (hasInwardMotion_of_twoFacesButOne hci hp hq ha hb hw φp φq ψp ψq hV φw ψw φa ψa ψb φb amin bmin hα αp αw αq
    hβ βq βw βp t1 t2 t3).isLocallyRupert

end Minimality.EdgeShadow

end
