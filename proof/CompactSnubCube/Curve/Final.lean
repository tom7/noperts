module

public import CompactSnubCube.Cert
public import CompactSnubCube.Curve.Exact
public import CompactSnubCube.Curve.Tube
public import Pipeline.Similar

@[expose] public section

/-!
# The curve of noperts through the snub cube

For `w` near `t²`, the solid `curveSolid w` is a combination of the three lists in `Solid.lean` (`Exact.lean`). Their box is covered (`Cert.lean`), except for a region near the poses where two
different shadows touch, and there `Tube.lean` proves that there is no passage. So these solids are noperts.

No two of them are similar (`not_similar`): a similarity multiplies the largest square of a distance and the sum of all squares by the same number, but the quotient of the two changes
strictly with `w`. The largest square is `2 (x² + 1 + w²) + 4 x + 2 w²`, and the sum over all ordered pairs is `1152 (x² + 1 + w²)`.
-/

namespace CompactSnubCube.Curve

open Compact Noperts Noperts.Pipeline SnubCube
open Compact.Field (Elt)

variable {x w : ℝ}

/-! ### The solids are noperts -/

theorem region_noPassage (hw : Near x w) : ∀ R ∈ regions, ∀ (p q : ℝ) (u : Fin 3 → ℝ), InRegion R p q u → ¬ Passage (V x w) ![1, p, q] 1 u := by
  intro R hR p q u h ⟨τ, hp⟩
  obtain rfl := List.mem_singleton.mp hR
  simp only [InRegion, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  push_cast at h
  obtain ⟨⟨v1, v2, v3, v4⟩, ⟨r1, r2⟩, m1, m2⟩ := h
  have r : ∀ {x : ℝ}, |64 * x| ≤ 1 → |x| ≤ 1 / 64 := fun {x} h => by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64)] at h; linarith
  have e : u = ![u 0, u 1, u 2] := by funext i; fin_cases i <;> rfl
  refine tube_noPassage hw (p := p) (q := q) (by linarith) (by linarith) (by linarith) (by linarith) (r (by simpa using r1)) (r (by simpa using r2)) (by linarith) (by linarith) ?_
  rw [← e]
  exact ⟨τ, fun d hd hd0 i => let ⟨j, hj⟩ := hp d hd hd0 (i.cast rfl); ⟨j.cast rfl, hj⟩⟩

/-- The interval for `w`. It contains `t² ≈ 3.382975768`. -/
noncomputable def Interval : Set ℝ := Set.Icc (338297551 / 10 ^ 8) (33829773 / 10 ^ 7)

theorem Interval.near (h : w ∈ Interval) : Near ((w + 1) / (w - 1)) w := by
  have h1 : 338297551 / 10 ^ 8 ≤ w := h.1
  refine ⟨?_, h1, h.2⟩
  have : w - 1 ≠ 0 := by intro h; linarith
  field_simp
  ring

/-- **The solids of the curve are noperts.** -/
theorem isNopert_curveSolid (h : w ∈ Interval) : IsNopert (curveSolid w) := by
  have hw := Interval.near h
  have : Nonempty (Fin solid.pts.length) := ⟨⟨0, by decide⟩⟩
  refine verts_eq w ▸ ⟨not_coplanar hw, ?_⟩
  exact not_isRupert_of_noPassage cube_reduces acts (fun R hR p q u _ _ h => region_noPassage hw R hR p q u h)
    (fun c hc => by obtain rfl : c = 0 := Nat.lt_one_iff.mp hc; exact covered (between hw))

/-! ### Two numbers for a finite set -/

/-- `M` is the largest square of a distance. -/
def IsMaxSq (A : Finset ℝ³) (M : ℝ) : Prop := (∃ a ∈ A, ∃ b ∈ A, dist a b ^ 2 = M) ∧ ∀ a ∈ A, ∀ b ∈ A, dist a b ^ 2 ≤ M

/-- The sum of the squares of the distances. -/
noncomputable def sumSq (A : Finset ℝ³) : ℝ := ∑ a ∈ A, ∑ b ∈ A, dist a b ^ 2

/-- A similarity multiplies both numbers by the square of its factor. -/
theorem maxSq_mul_sumSq {A B : Finset ℝ³} (h : Similar A B) {M M' : ℝ} (hM : IsMaxSq A M) (hM' : IsMaxSq B M') : M * sumSq B = M' * sumSq A := by
  obtain ⟨f, s, hs, hf, rfl⟩ := h
  have hd : ∀ a b, dist (f a) (f b) ^ 2 = s ^ 2 * dist a b ^ 2 := fun a b => by rw [hf, mul_pow]
  have inj : Function.Injective f := fun a b e => by
    have := hf a b
    rw [e, dist_self] at this
    exact dist_eq_zero.mp ((mul_eq_zero.mp this.symm).resolve_left hs.ne')
  have e1 : sumSq (A.image f) = s ^ 2 * sumSq A := by
    unfold sumSq
    rw [Finset.sum_image inj.injOn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_image inj.injOn, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => hd a b
  have e2 : M' = s ^ 2 * M := by
    obtain ⟨⟨a, ha, b, hb, h1⟩, h2⟩ := hM
    obtain ⟨⟨a', ha', b', hb', h1'⟩, h2'⟩ := hM'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨d, hd', rfl⟩ := Finset.mem_image.mp hb'
    refine le_antisymm ?_ ?_
    · rw [← h1', hd]; exact mul_le_mul_of_nonneg_left (h2 c hc d hd') (sq_nonneg s)
    · rw [← h1, ← hd]; exact h2' _ (Finset.mem_image_of_mem f ha) _ (Finset.mem_image_of_mem f hb)
  rw [e1, e2]; ring

/-! ### The distances -/

/-- The coefficients of a quadratic form in `x`, 1 and `w`: those of `x²`, 1, `w²`, `x`, `w` and `x w`. -/
abbrev Quad := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

def Quad.val (x w : ℝ) (c : Quad) : ℝ := c.1 * x ^ 2 + c.2.1 + c.2.2.1 * w ^ 2 + c.2.2.2.1 * x + c.2.2.2.2.1 * w + c.2.2.2.2.2 * (x * w)

/-- The square of an element. -/
def sqElt (e : Elt) : Quad := (e.2.1 ^ 2, e.1 ^ 2, e.2.2 ^ 2, 2 * (e.2.1 * e.1), 2 * (e.1 * e.2.2), 2 * (e.2.1 * e.2.2))

/-- The square of the distance of two points. -/
def distQuad (a b : Field.Pt) : Quad := sqElt (a.1 - b.1) + sqElt (a.2.1 - b.2.1) + sqElt (a.2.2 - b.2.2)

/-- The forms for two different vertices. -/
def quads : List Quad :=
  [(2, 2, 4, 4, 0, 0), (4, 0, 4, 0, 0, 0), (2, 4, 2, 0, 0, 4), (4, 2, 2, 0, 4, 0), (0, 4, 4, 0, 0, 0), (2, 2, 4, -4, 0, 0), (2, 2, 2, -2, 2, 2), (2, 2, 2, 2, -2, 2), (2, 2, 2, 2, 2, -2),
   (2, 0, 2, 0, 0, 0), (0, 2, 2, 0, 0, 0), (4, 2, 2, 0, -4, 0), (4, 4, 0, 0, 0, 0), (2, 2, 0, 0, 0, 0), (2, 2, 2, -2, -2, -2), (2, 4, 2, 0, 0, -4)]

theorem quads_eq : ∀ i j : Fin points.length, i = j ∨ distQuad points[i] points[j] ∈ quads := by decide +kernel

theorem sum_quads : ∑ i : Fin points.length, ∑ j : Fin points.length, distQuad points[i] points[j] = (1152, 1152, 1152, 0, 0, 0) := by decide +kernel

theorem max_quad : distQuad points[(⟨0, by decide⟩ : Fin points.length)] points[(⟨11, by decide⟩ : Fin points.length)] = (2, 2, 4, 4, 0, 0) := by decide +kernel

theorem Quad.val_add (a b : Quad) : (a + b).val x w = a.val x w + b.val x w := by simp only [Quad.val, Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem Quad.val_sum {ι : Type*} (s : Finset ι) (f : ι → Quad) : (∑ i ∈ s, f i).val x w = ∑ i ∈ s, (f i).val x w :=
  map_sum (⟨⟨Quad.val x w, by simp [Quad.val]⟩, Quad.val_add⟩ : Quad →+ ℝ) f s

/-- The vertex as a point. -/
noncomputable def point (x w : ℝ) (i : Fin points.length) : ℝ³ := WithLp.toLp 2 (vert x w i)

theorem dist_point (i j : Fin points.length) : dist (point x w i) (point x w j) ^ 2 = (distQuad points[i] points[j]).val x w := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, point, vert, distQuad, Quad.val_add, Matrix.cons_val]
  have e : ∀ a b : Elt, (eltAt x w a - eltAt x w b) ^ 2 = (sqElt (a - b)).val x w := fun a b => by
    simp only [eltAt, sqElt, Quad.val, Prod.fst_sub, Prod.snd_sub]; push_cast; ring
  simp only [e]

/-- The largest square of a distance. -/
def maxSq (x w : ℝ) : ℝ := 2 * (x ^ 2 + 1 + w ^ 2) + 4 * x + 2 * w ^ 2

theorem quads_bounds (h : Near x w) : ∀ c ∈ quads, 0 < c.val x w ∧ c.val x w ≤ maxSq x w := by
  obtain ⟨x1, x2⟩ := h.x_bounds
  have w1 := h.lo
  have w2 := h.hi
  have a1 : 3.38 ≤ x ^ 2 := by nlinarith
  have a2 : x ^ 2 ≤ 3.39 := by nlinarith
  have a3 : 11.44 ≤ w ^ 2 := by nlinarith
  have a4 : w ^ 2 ≤ 11.45 := by nlinarith
  simp only [quads, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Quad.val, maxSq, h.eq]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> linarith

theorem point_injective (h : Near x w) : Function.Injective (point x w) := fun i j e => (quads_eq i j).resolve_right fun hq => by
  have := (quads_bounds h _ hq).1
  rw [← dist_point, e, dist_self] at this
  norm_num at this

theorem curveSolid_eq (w : ℝ) : curveSolid w = Finset.univ.image (point ((w + 1) / (w - 1)) w) := (verts_eq w).symm

theorem isMaxSq (h : w ∈ Interval) : IsMaxSq (curveSolid w) (maxSq ((w + 1) / (w - 1)) w) := by
  have hw := Interval.near h
  rw [curveSolid_eq]
  constructor
  · refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, by decide⟩), _, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨11, by decide⟩), ?_⟩
    rw [dist_point, max_quad]
    simp only [Quad.val, maxSq]; push_cast; ring
  · intro a ha b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
    rcases quads_eq i j with rfl | hq
    · rw [dist_self]
      have := (quads_bounds hw _ (List.mem_cons_self : (2, 2, 4, 4, 0, 0) ∈ quads))
      norm_num
      exact (this.1.trans_le this.2).le
    · rw [dist_point]; exact (quads_bounds hw _ hq).2

theorem sumSq_eq (h : w ∈ Interval) : sumSq (curveSolid w) = 1152 * (((w + 1) / (w - 1)) ^ 2 + 1 + w ^ 2) := by
  have inj := point_injective (Interval.near h)
  rw [curveSolid_eq, sumSq, Finset.sum_image inj.injOn]
  simp only [Finset.sum_image inj.injOn, dist_point, ← Quad.val_sum, sum_quads]
  simp only [Quad.val]; push_cast; ring

/-! ### No two solids are similar -/

/-- The quotient of the two numbers changes strictly. -/
theorem quotient_lt {x' w' : ℝ} (h : Near x w) (h' : Near x' w') (hlt : w < w') : maxSq x w * (x' ^ 2 + 1 + w' ^ 2) < maxSq x' w' * (x ^ 2 + 1 + w ^ 2) := by
  obtain ⟨x1, x2⟩ := h.x_bounds
  obtain ⟨y1, y2⟩ := h'.x_bounds
  have w1 := h.lo
  have w2 := h.hi
  have v1 := h'.lo
  have v2 := h'.hi
  -- `x - x'` in terms of `w' - w`
  have e : (x - x') * ((w - 1) * (w' - 1)) = 2 * (w' - w) := by linear_combination (w' - 1) * h.eq - (w - 1) * h'.eq
  have d1 : 0 < x - x' := by
    by_contra hn
    have : 0 < (w - 1) * (w' - 1) := mul_pos (by linarith) (by linarith)
    nlinarith
  have b1 : 5.6 ≤ (w - 1) * (w' - 1) := by nlinarith
  have b2 : (w - 1) * (w' - 1) ≤ 5.7 := by nlinarith
  have d2 : x - x' ≤ 2 / 5 * (w' - w) := by linarith [mul_le_mul_of_nonneg_left b1 d1.le]
  have d3 : 7 / 20 * (w' - w) ≤ x - x' := by linarith [mul_le_mul_of_nonneg_left b2 d1.le]
  have a1 : x ^ 2 + 1 + w ^ 2 ≥ 15.8 := by nlinarith
  have a2 : 2 * x + w ^ 2 ≤ 15.2 := by nlinarith
  have a3 : 0 ≤ 2 * x + w ^ 2 := by nlinarith
  -- the changes of `2 x + w²` and of `x² + 1 + w²`
  have c1 : 5.9 * (w' - w) ≤ (2 * x' + w' ^ 2) - (2 * x + w ^ 2) := by nlinarith
  have c2 : (x' ^ 2 + 1 + w' ^ 2) - (x ^ 2 + 1 + w ^ 2) ≤ 5.6 * (w' - w) := by nlinarith
  have k1 : 5.9 * (w' - w) * 15.8 ≤ ((2 * x' + w' ^ 2) - (2 * x + w ^ 2)) * (x ^ 2 + 1 + w ^ 2) := mul_le_mul c1 a1 (by norm_num) (by linarith)
  have k2 : (2 * x + w ^ 2) * ((x' ^ 2 + 1 + w' ^ 2) - (x ^ 2 + 1 + w ^ 2)) ≤ 15.2 * (5.6 * (w' - w)) :=
    (mul_le_mul_of_nonneg_left c2 a3).trans (mul_le_mul_of_nonneg_right a2 (by linarith))
  unfold maxSq
  linarith

/-- **No two solids of the curve are similar.** -/
theorem not_similar {w' : ℝ} (h : w ∈ Interval) (h' : w' ∈ Interval) (hne : w ≠ w') : ¬ Similar (curveSolid w) (curveSolid w') := by
  intro hS
  have e := maxSq_mul_sumSq hS (isMaxSq h) (isMaxSq h')
  rw [sumSq_eq h, sumSq_eq h'] at e
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := quotient_lt (Interval.near h) (Interval.near h') hlt
    linarith
  · have := quotient_lt (Interval.near h') (Interval.near h) hlt
    linarith

/-! ### The curve -/

/-- `t²` is inside of the interval, more than `10⁻⁶` below its upper end. -/
theorem tribonacci_mem {w : ℝ} (h1 : tribonacci ^ 2 - 1 / 4000000 ≤ w) (h2 : w ≤ tribonacci ^ 2 + 3 / 2000000) : w ∈ Interval := by
  obtain ⟨l, u⟩ := sq_bounds
  exact ⟨by linarith, by linarith⟩

/-- **A curve of noperts through the snub cube.** For `t² - 1/4 · 10⁻⁶ ≤ w ≤ t² + 3/2 · 10⁻⁶`, every solid `curveSolid w` is a nopert, no two of them are similar, and `curveSolid t²` is a
snub cube. -/
theorem curve_of_noperts : (∀ w : ℝ, tribonacci ^ 2 - 1 / 4000000 ≤ w → w ≤ tribonacci ^ 2 + 3 / 2000000 → IsNopert (curveSolid w)) ∧
    (∀ w w' : ℝ, tribonacci ^ 2 - 1 / 4000000 ≤ w → w ≤ tribonacci ^ 2 + 3 / 2000000 → tribonacci ^ 2 - 1 / 4000000 ≤ w' → w' ≤ tribonacci ^ 2 + 3 / 2000000 → w ≠ w' →
      ¬ Similar (curveSolid w) (curveSolid w')) ∧
    IsSnubCube (curveSolid (tribonacci ^ 2)) :=
  ⟨fun _ h1 h2 => isNopert_curveSolid (tribonacci_mem h1 h2), fun _ _ h1 h2 h1' h2' hne => not_similar (tribonacci_mem h1 h2) (tribonacci_mem h1' h2') hne, isSnubCube_tribonacci⟩

end CompactSnubCube.Curve

end

/-- info: 'CompactSnubCube.Curve.curve_of_noperts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactSnubCube.Curve.curve_of_noperts
