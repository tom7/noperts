module

public import Duopyramid.DuopyramidTilt

/-!
# A sufficient condition for unequal views

Compare the planar spread of the two inner triples separately. One triple
must reach far enough along a third test direction to force a better bound.
-/

@[expose] public section

namespace TriangularDuopyramid

open scoped RealInnerProductSpace Matrix Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Rot" => Matrix (Fin 4) (Fin 4) ℝ

noncomputable def radius (x y a : E3) : ℝ := ⟪x, a⟫^2 + ⟪y, a⟫^2

/-- Three times the sum of squared planar deviations from the triple mean. -/
noncomputable def spread (x y a b c : E3) : ℝ :=
  3 * (radius x y a + radius x y b + radius x y c) - radius x y (a + b + c)

private theorem cycle (x y a b c : E3) : spread x y a b c = spread x y b c a := by
  unfold spread
  rw [show b + c + a = a + b + c by abel]
  ring

theorem interpolate (x y a b : E3) (r s : ℝ) (h : r + s = 1) :
    radius x y (r • a + s • b) =
      r * radius x y a + s * radius x y b - r*s*radius x y (a-b) := by
  simp only [radius, inner_add_right, inner_sub_right, real_inner_smul_right]
  rw [show s = 1-r by linarith]
  ring

private theorem extend {R : Rot} {x y b c z : E3} {k m : ℝ}
    (h : ∀ i, spread x y (view R (vertex i)) b c + k * ⟪z, view R (vertex i)⟫ ≤ m)
    (a : E3) (ha : a ∈ shadow R) : spread x y a b c + k * ⟪z, a⟫ ≤ m := by
  obtain ⟨q, hq, rfl⟩ := ha
  change q ∈ {u : E4 | spread x y (view R u) b c + k * ⟪z, view R u⟫ ≤ m}
  refine convexHull_min ?_ ?_ hq
  · intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact h i
  · intro u hu v hv r s hr hs hrs
    simp only [Set.mem_ofPred_eq, map_add, map_smul, inner_add_right, real_inner_smul_right,
      spread] at hu hv ⊢
    have comb : r • view R u + s • view R v + b + c =
        r • (view R u + b + c) + s • (view R v + b + c) := by
      rw [show s = 1-r by linarith]; module
    rw [comb, interpolate _ _ _ _ _ _ hrs, interpolate _ _ _ _ _ _ hrs,
      show view R u + b + c - (view R v + b + c) = view R u - view R v by abel]
    have nn : 0 ≤ radius x y (view R u - view R v) := by unfold radius; positivity
    have e := add_le_add (mul_le_mul_of_nonneg_left hu hr) (mul_le_mul_of_nonneg_left hv hs)
    rw [← add_mul, hrs, one_mul] at e
    linarith only [e, mul_nonneg (mul_nonneg hr hs) nn,
      congrArg (fun t => t * (radius x y b + radius x y c)) hrs]

private theorem plain {R : Rot} {x y b c : E3} {m : ℝ}
    (h : ∀ i, spread x y (view R (vertex i)) b c ≤ m)
    (a : E3) (ha : a ∈ shadow R) : spread x y a b c ≤ m := by
  simpa using extend (R := R) (x := x) (y := y) (b := b) (c := c) (k := 0) (z := x)
    (m := m) (by simpa using h) a ha

private theorem other_two {R : Rot} {x y a : E3} {m : ℝ}
    (h : ∀ j k, spread x y a (view R (vertex j)) (view R (vertex k)) ≤ m)
    (b c : E3) (hb : b ∈ shadow R) (hc : c ∈ shadow R) : spread x y a b c ≤ m := by
  rw [cycle]
  refine plain (R := R) (fun j => ?_) b hb
  rw [cycle]
  refine plain (R := R) (fun k => ?_) c hc
  rw [cycle]
  exact h j k

noncomputable abbrev v (R : Rot) (i : Fin 6) := view R (vertex i)

/-- In a mixed triple the planar centroid cannot be too near the origin.
The predicate distinguishes the two outer triangles. -/
structure SpreadTest (R : Rot) (x y z : E3) (l h : ℝ) (small : Fin 6 → Prop) : Prop where
  units : ⟪x, x⟫ = 1 ∧ ⟪y, y⟫ = 1 ∧ ⟪z, z⟫ = 1
  total : l + h = 1
  order : l ≤ h
  inner : ∀ i, small i → radius x y (v R i) = 4*l ∧ |⟪z, v R i⟫| ≤ 2
  outer : ∀ i, ¬ small i → radius x y (v R i) = 4*h ∧ ⟪z, v R i⟫ = 0
  gap : ∀ i j k, small i → ¬ small j →
    60 * (h-l) ≤ radius x y (v R i + v R j + v R k)

namespace SpreadTest

variable {R : Rot} {x y z : E3} {l h : ℝ} {small : Fin 6 → Prop}
    (test : SpreadTest R x y z l h small)

include test

private theorem upper (i : Fin 6) : radius x y (v R i) ≤ 4*h := by
  by_cases hi : small i
  · rw [(test.inner i hi).1]
    linarith [test.order]
  · exact (test.outer i hi).1.le

private theorem general (a b c : E3) (ha : a ∈ shadow R) (hb : b ∈ shadow R)
    (hc : c ∈ shadow R) : spread x y a b c ≤ 36*h := by
  refine other_two (fun j k => plain (R := R) (fun i => ?_) a ha) b c hb hc
  unfold spread
  have nn : 0 ≤ radius x y (v R i + v R j + v R k) := by unfold radius; positivity
  linarith [test.upper i, test.upper j, test.upper k]

private theorem mixed (i j k : Fin 6) (hi : small i) (hj : ¬ small j) :
    spread x y (v R i) (v R j) (v R k) ≤ 36*l - 36*(h-l) := by
  unfold spread
  rw [(test.inner i hi).1, (test.outer j hj).1]
  linarith [test.gap i j k hi hj, test.upper k]

private theorem forced (a b c : E3) (ha : a ∈ shadow R) (hb : b ∈ shadow R)
    (hc : c ∈ shadow R) (far : 1 ≤ |⟪z, a⟫|) : spread x y a b c ≤ 36*l := by
  apply other_two _ b c hb hc
  intro j k
  by_cases both : ¬small j ∧ ¬small k
  · obtain ⟨d, hd, da⟩ : ∃ d : ℝ, |d| = 1 ∧ d * ⟪z, a⟫ = |⟪z, a⟫| := by
      rcases le_total 0 ⟪z, a⟫ with u|u
      · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg u]⟩
      · exact ⟨-1, by norm_num, by rw [neg_one_mul, abs_of_nonpos u]⟩
    have bound (i : Fin 6) : spread x y (v R i) (v R j) (v R k) +
        (36*(h-l)*d) * ⟪z, v R i⟫ ≤ 36*h := by
      by_cases hi : small i
      · have le : d * ⟪z, v R i⟫ ≤ 2 :=
          (le_abs_self _).trans (by rw [abs_mul, hd, one_mul]; exact (test.inner i hi).2)
        linarith [test.mixed i j k hi both.1, mul_le_mul_of_nonneg_left le
          (sub_nonneg.mpr test.order)]
      · rw [(test.outer i hi).2, mul_zero, add_zero]
        unfold spread
        have nn : 0 ≤ radius x y (v R i + v R j + v R k) := by unfold radius; positivity
        linarith [test.upper i, test.upper j, test.upper k]
    have e := extend bound a ha
    rw [mul_assoc, da] at e
    linarith [mul_le_mul_of_nonneg_left far (sub_nonneg.mpr test.order)]
  · apply plain _ a ha
    intro i
    have swap (a b c : E3) : spread x y a b c = spread x y a c b := by
      unfold spread
      rw [show a+b+c = a+c+b by abel]
      ring
    have nn : 0 ≤ radius x y (v R i + v R j + v R k) := by unfold radius; positivity
    by_cases hi : small i <;> by_cases hj : small j <;> by_cases hk : small k
    · unfold spread
      linarith [(test.inner i hi).1, (test.inner j hj).1, (test.inner k hk).1]
    · rw [swap]; linarith [test.mixed i k j hi hk, test.order]
    · linarith [test.mixed i j k hi hj, test.order]
    · exact (both ⟨hj,hk⟩).elim
    · rw [cycle, swap]; linarith [test.mixed j i k hj hi, test.order]
    · rw [cycle]; linarith [test.mixed j k i hj hk, test.order]
    · rw [cycle, cycle]; linarith [test.mixed k i j hk hi, test.order]
    · exact (both ⟨hj,hk⟩).elim

private theorem triple_bound (a b c : E3) (ha : a ∈ shadow R) (hb : b ∈ shadow R)
    (hc : c ∈ shadow R)
    (far : 1 ≤ |⟪z, a⟫| ∨ 1 ≤ |⟪z, b⟫| ∨ 1 ≤ |⟪z, c⟫|) :
    spread x y a b c ≤ 36*l := by
  rcases far with h₁|h₂|h₃
  · exact test.forced a b c ha hb hc h₁
  · rw [cycle]; exact test.forced b c a hb hc ha h₂
  · rw [cycle, cycle]; exact test.forced c a b hc ha hb h₃

omit test in
private theorem translate (t a b c : E3) (hs : a + b + c = 0) :
    spread x y (t+a) (t+b) (t+c) = 3 * (radius x y a + radius x y b + radius x y c) := by
  have hc : c = -(a+b) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hs)
  rw [hc]
  simp only [spread, radius, inner_add_right, inner_neg_right]
  ring

omit test in
private theorem total_energy {s : ℝ} {t : E3} {p : Fin 6 → E3}
    (hc : Configuration R s t p) (u : E3) (hu : ⟪u, u⟫ = 1) :
    ∑ i, ⟪u, t+p i⟫ ^ 2 = 6*s^2 + 6*⟪u, t⟫^2 := by
  have sum : ∑ i, ⟪u, p i⟫ = 0 := by
    rw [← inner_sum, Fin.sum_univ_six, hc.2.1, zero_add, hc.2.2.1, inner_zero_right]
  simp only [inner_add_right, add_sq, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum, hc.2.2.2 u, hu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem bound {s : ℝ} {t : E3} {p : Fin 6 → E3} (hc : Configuration R s t p) :
    s ≤ 1 := by
  obtain ⟨hx, hy, hz⟩ := test.units
  let a := fun i => t + p i
  have ha : ∀ i, a i ∈ shadow R := hc.1
  have total : spread x y (a 0) (a 1) (a 2) + spread x y (a 3) (a 4) (a 5) =
      36*s^2 := by
    have ex := hc.2.2.2 x
    have ey := hc.2.2.2 y
    rw [hx, Fin.sum_univ_six] at ex
    rw [hy, Fin.sum_univ_six] at ey
    unfold a
    rw [translate _ _ _ _ hc.2.1, translate _ _ _ _ hc.2.2.1]
    unfold radius
    linarith
  by_contra! hs
  have far : ∃ i, 1 ≤ |⟪z, a i⟫| := by
    by_contra! near
    have le : ∑ i, ⟪z, t + p i⟫^2 ≤ ∑ _i : Fin 6, (1 : ℝ) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      change ⟪z, a i⟫^2 ≤ 1
      nlinarith [abs_lt.mp (near i)]
    rw [total_energy hc z hz] at le
    norm_num at le
    nlinarith [sq_nonneg ⟪z, t⟫]
  have split : (1 ≤ |⟪z, a 0⟫| ∨ 1 ≤ |⟪z, a 1⟫| ∨ 1 ≤ |⟪z, a 2⟫|) ∨
      (1 ≤ |⟪z, a 3⟫| ∨ 1 ≤ |⟪z, a 4⟫| ∨ 1 ≤ |⟪z, a 5⟫|) := by
    obtain ⟨i, hi⟩ := far
    fin_cases i <;> simp at hi <;> tauto
  have sl : 1 < s^2 := by nlinarith
  rcases split with left | right
  · linarith only [test.triple_bound _ _ _ (ha 0) (ha 1) (ha 2) left,
      test.general _ _ _ (ha 3) (ha 4) (ha 5), test.total, total, sl]
  · linarith only [test.triple_bound _ _ _ (ha 3) (ha 4) (ha 5) right,
      test.general _ _ _ (ha 0) (ha 1) (ha 2), test.total, total, sl]

end SpreadTest

/-- An inequality on the outer line alone. Each term uses one vertex from
each triangle and an arbitrary third vertex, possibly repeated. -/
def Separated (u : E4) : Prop :=
  ∀ i j k : Fin 6, i.val < 3 → 3 ≤ j.val →
    60 * |tiltA u - tiltB u| ≤
    ⟪first u, vertex i + vertex j + vertex k⟫^2 +
    ⟪second u, vertex i + vertex j + vertex k⟫^2

theorem test_direction {R : Rot}
    (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    {w : E4} (hw : ⟪axis R, w⟫ = 0) (hp : 0 < ⟪w, w⟫) :
    ∃ z : E3, ⟪z, z⟫ = 1 ∧ (∀ i, |⟪z, v R i⟫| ≤ 2) ∧
      ∀ i, ⟪w, vertex i⟫ = 0 → ⟪z, v R i⟫ = 0 := by
  let z := (Real.sqrt ⟪w, w⟫)⁻¹ • w
  have hz : ⟪z, z⟫ = 1 := by
    unfold z
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
      inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have ho : ⟪axis R, z⟫ = 0 := by rw [show z = _ from rfl, real_inner_smul_right, hw, mul_zero]
  refine ⟨view R z, (screen_inner hr ho z).trans hz, ?_, ?_⟩
  · intro i
    rw [screen_inner hr ho]
    have hn : ⟪vertex i, vertex i⟫ = 4 := by
      rw [PiLp.inner_apply]
      fin_cases i <;> norm_num [vertex, Fin.sum_univ_four,
        ← sq, Real.sq_sqrt]
    apply (abs_real_inner_le_norm _ _).trans
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hz, hn]
    norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 4)]
  · intro i hi
    rw [screen_inner hr ho]
    unfold z
    rw [real_inner_smul_left, hi, mul_zero]

theorem bound_of_separated {R : Rot} (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hg : Separated (axis R)) {s : ℝ} {t : E3} {p : Fin 6 → E3}
    (hc : Configuration R s t p) : s ≤ 1 := by
  let u := axis R
  let x := view R (first u)
  let y := view R (second u)
  obtain ⟨hx, hy, _⟩ := unit_pair hr
  obtain ⟨fx, fy, _⟩ := perpendicular u
  have gap (i j k : Fin 6) (hi : i.val < 3) (hj : 3 ≤ j.val) :
      60 * |tiltA u - tiltB u| ≤ radius x y (v R i + v R j + v R k) := by
    unfold radius x y v
    rw [← map_add, ← map_add, screen_inner hr fx, screen_inner hr fy]
    exact hg i j k hi hj
  have rad (i : Fin 6) : radius x y (v R i) =
      if i.val < 3 then 4*tiltB u else 4*tiltA u := circles hr i
  have total : tiltA u + tiltB u = 1 := tilt_sum hr
  rcases le_total (tiltB u) (tiltA u) with h|h
  · let w : E4 := WithLp.toLp 2 ![-u 1, u 0, 0, 0]
    have ho : ⟪u, w⟫ = 0 := by
      simp [w, PiLp.inner_apply, Fin.sum_univ_four]; ring
    have hp : 0 < ⟪w, w⟫ := by
      rw [PiLp.inner_apply]
      simp [w, Fin.sum_univ_four]
      unfold tiltA at total h
      nlinarith
    obtain ⟨z, hz, le, zero⟩ := test_direction hr ho hp
    suffices SpreadTest R x y z (tiltB u) (tiltA u) (fun i => i.val < 3) from this.bound hc
    refine ⟨⟨hx,hy,hz⟩, by linarith, h, ?_, ?_, ?_⟩
    · intro i hi
      exact ⟨by simpa [hi] using rad i, le i⟩
    · intro i hi
      refine ⟨by simpa [hi] using rad i, zero i ?_⟩
      fin_cases i <;> norm_num at hi <;> norm_num [w, vertex, PiLp.inner_apply, Fin.sum_univ_four]
    · intro i j k hi hj
      simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using gap i j k hi (le_of_not_gt hj)
  · let w : E4 := WithLp.toLp 2 ![0, 0, -u 3, u 2]
    have ho : ⟪u, w⟫ = 0 := by
      simp [w, PiLp.inner_apply, Fin.sum_univ_four]; ring
    have hp : 0 < ⟪w, w⟫ := by
      rw [PiLp.inner_apply]
      simp [w, Fin.sum_univ_four]
      unfold tiltB at total h
      nlinarith
    obtain ⟨z, hz, le, zero⟩ := test_direction hr ho hp
    suffices SpreadTest R x y z (tiltA u) (tiltB u) (fun i => ¬ i.val < 3) from this.bound hc
    refine ⟨⟨hx,hy,hz⟩, total, h, ?_, ?_, ?_⟩
    · intro i hi
      exact ⟨by simpa [hi] using rad i, le i⟩
    · intro i hi
      refine ⟨by simpa [not_not.mp hi] using rad i, zero i ?_⟩
      fin_cases i <;> norm_num at hi <;> norm_num [w, vertex, PiLp.inner_apply, Fin.sum_univ_four]
    · intro i j k hi hj
      rw [add_comm (v R i)]
      simpa only [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] using
        gap j i k (not_not.mp hj) (le_of_not_gt hi)

/-- A rational unit direction with unequal tilts and no parallel facet. -/
noncomputable def exampleAxis : E4 :=
  WithLp.toLp 2 ![4059/5741, 0, 4060/5741, 0]

theorem example_facts :
    tiltA exampleAxis + tiltB exampleAxis = 1 ∧
    tiltA exampleAxis < tiltB exampleAxis ∧
    ∀ i j, ⟪exampleAxis, normal i j⟫ ≠ 0 := by
  refine ⟨by norm_num [tiltA, tiltB, exampleAxis], by norm_num [tiltA, tiltB, exampleAxis], ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [normal, vertex, exampleAxis, PiLp.inner_apply, Fin.sum_univ_four]

private theorem example_margin (i j k : Fin 6) (hi : i.val < 3) (hj : 3 ≤ j.val) :
    60 * |tiltA exampleAxis - tiltB exampleAxis| <
    ⟪first exampleAxis, vertex i + vertex j + vertex k⟫^2 := by
  let a := fun i => ⟪first exampleAxis, vertex i⟫
  have left (r : Fin 6) (hr : r.val < 3) :
      a r = -8120/5741 ∨ a r = 4060/5741 := by
    fin_cases r <;> norm_num at hr <;>
      norm_num [a, first, exampleAxis, vertex, PiLp.inner_apply, Fin.sum_univ_four]
  have right (r : Fin 6) (hr : 3 ≤ r.val) :
      a r = 8118/5741 ∨ a r = -4059/5741 := by
    fin_cases r <;> norm_num at hr <;>
      norm_num [a, first, exampleAxis, vertex, PiLp.inner_apply, Fin.sum_univ_four]
  rw [inner_add_right, inner_add_right]
  change _ < (a i + a j + a k)^2
  rcases lt_or_ge k.val 3 with hk|hk
  · rcases left i hi with h|h <;> rcases right j hj with g|g <;> rcases left k hk with f|f <;>
      norm_num [h,g,f,tiltA,tiltB,exampleAxis]
  · rcases left i hi with h|h <;> rcases right j hj with g|g <;> rcases right k hk with f|f <;>
      norm_num [h,g,f,tiltA,tiltB,exampleAxis]

theorem separated_near_example :
    ∀ᶠ u in 𝓝 exampleAxis, Separated u ∧ tiltA u < tiltB u ∧
      ∀ i j, ⟪u, normal i j⟫ ≠ 0 := by
  have ca : Continuous tiltA := by unfold tiltA; fun_prop
  have cb : Continuous tiltB := by unfold tiltB; fun_prop
  have cf : Continuous first := by
    unfold first
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (f := fun u : E4 => ![-u 2, u 3, u 0, -u 1]) ?_
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  refine Filter.Eventually.and ?_ (Filter.Eventually.and
    (ca.continuousAt.eventually_lt cb.continuousAt example_facts.2.1) ?_)
  · unfold Separated
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      Filter.eventually_all.mpr fun k => ?_
    by_cases hi : i.val < 3
    · by_cases hj : 3 ≤ j.val
      · have c : Continuous (fun u => ⟪first u, vertex i + vertex j + vertex k⟫^2 -
            60 * |tiltA u - tiltB u|) := by fun_prop
        have e := c.continuousAt.eventually
          (lt_mem_nhds (sub_pos.mpr (example_margin i j k hi hj)))
        filter_upwards [e] with u hu _ _
        exact (sub_pos.mp hu).le.trans (le_add_of_nonneg_right (sq_nonneg _))
      · exact Filter.Eventually.of_forall fun u _ h => (hj h).elim
    · exact Filter.Eventually.of_forall fun u h => (hi h).elim
  · refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    have c : Continuous (fun u : E4 => ⟪u, normal i j⟫) := by fun_prop
    exact c.continuousAt.eventually_ne (example_facts.2.2 i j)

/-- If a vector projects to zero in the test plane then its two blocks
are the same complex multiple of the corresponding blocks of the axis. -/
private theorem kernel_facts (u w : E4) (hx : ⟪first u, w⟫ = 0)
    (hy : ⟪second u, w⟫ = 0) :
    tiltA u * tiltB w = tiltB u * tiltA w ∧
    tiltB w * (u 0*w 0 + u 1*w 1) = tiltA w * (u 2*w 2 + u 3*w 3) := by
  simp [first, second, PiLp.inner_apply, Fin.sum_univ_four] at hx hy
  unfold tiltA tiltB
  constructor
  · linear_combination
      (w 2*u 0 - w 3*u 1 + w 0*u 2 - w 1*u 3) * hx +
      (w 2*u 1 + w 3*u 0 + w 0*u 3 + w 1*u 2) * hy
  · linear_combination
      (w 0*w 2 - w 1*w 3) * hx + (w 0*w 3 + w 1*w 2) * hy

private theorem mixed_form (i j k : Fin 6) (hi : i.val < 3) (hj : 3 ≤ j.val) :
    let w := vertex i + vertex j + vertex k
    tiltA w ≠ tiltB w ∨
      (tiltA w = 4 ∧ tiltB w = 4 ∧ ∃ m n,
        (WithLp.toLp 2 ![w 0, w 1, -w 2, -w 3] : E4) = normal m n ∨
        (WithLp.toLp 2 ![w 0, w 1, -w 2, -w 3] : E4) = -normal m n) := by
  let A := fun r : Fin 3 => vertex (![0,1,2] r)
  let B := fun r : Fin 3 => vertex (![3,4,5] r)
  have ia : ∃ a, vertex i = A a := by
    fin_cases i <;> norm_num at hi
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  have jb : ∃ b, vertex j = B b := by
    fin_cases j <;> norm_num at hj
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨a, ha⟩ := ia
  obtain ⟨b, hb⟩ := jb
  have pair (f : Fin 3 → E4) (s : f 0 + f 1 + f 2 = 0) (p q : Fin 3) :
      f p + f q = 2 • f p ∨ ∃ r, f p + f q = -f r := by
    have h01 : f 0 + f 1 = -f 2 := eq_neg_of_add_eq_zero_left s
    have h02 : f 0 + f 2 = -f 1 := eq_neg_of_add_eq_zero_left (by rw [add_right_comm]; exact s)
    have h12 : f 1 + f 2 = -f 0 := eq_neg_of_add_eq_zero_left (by
      rw [add_comm, ← add_assoc]; exact s)
    fin_cases p <;> fin_cases q
    · exact .inl (two_smul ℕ _).symm
    · exact .inr ⟨2,h01⟩
    · exact .inr ⟨1,h02⟩
    · exact .inr ⟨2,(add_comm _ _).trans h01⟩
    · exact .inl (two_smul ℕ _).symm
    · exact .inr ⟨0,h12⟩
    · exact .inr ⟨1,(add_comm _ _).trans h02⟩
    · exact .inr ⟨0,(add_comm _ _).trans h12⟩
    · exact .inl (two_smul ℕ _).symm
  have aa (r : Fin 3) : tiltA (A r) = 4 ∧ A r 2 = 0 ∧ A r 3 = 0 := by
    fin_cases r <;> norm_num [A, vertex, tiltA, Real.sq_sqrt]
  have bb (r : Fin 3) : tiltB (B r) = 4 ∧ B r 0 = 0 ∧ B r 1 = 0 := by
    fin_cases r <;> norm_num [B, vertex, tiltB, Real.sq_sqrt]
  have shape :
      (∃ r s, vertex i + vertex j + vertex k = A r + A r + B s ∨
        vertex i + vertex j + vertex k = A r + (B s + B s)) ∨
      (∃ r s, vertex i + vertex j + vertex k = A r - B s ∨
        vertex i + vertex j + vertex k = -(A r - B s)) := by
    rw [ha,hb]
    have casesK : (∃ r, vertex k = A r) ∨ (∃ r, vertex k = B r) := by
      fin_cases k
      · exact .inl ⟨0,rfl⟩
      · exact .inl ⟨1,rfl⟩
      · exact .inl ⟨2,rfl⟩
      · exact .inr ⟨0,rfl⟩
      · exact .inr ⟨1,rfl⟩
      · exact .inr ⟨2,rfl⟩
    rcases casesK with ⟨q,h⟩|⟨q,h⟩
    · rw [h, add_right_comm]
      rcases pair A centers.1 a q with e|⟨r,e⟩
      · exact .inl ⟨a,b,.inl (by rw [e, two_smul])⟩
      · exact .inr ⟨r,b,.inr (by rw [e]; abel)⟩
    · rw [h, add_assoc]
      rcases pair B centers.2 b q with e|⟨r,e⟩
      · exact .inl ⟨a,b,.inr (by rw [e, two_smul])⟩
      · exact .inr ⟨a,r,.inl (by rw [e, sub_eq_add_neg])⟩
  dsimp only
  rcases shape with ⟨r,s,e⟩|⟨r,s,e⟩
  · left
    have a4 := (aa r).1
    have b4 := (bb s).1
    unfold tiltA at a4
    unfold tiltB at b4
    rcases e with e|e <;> rw [e] <;>
      simp [tiltA, tiltB, (aa r).2.1, (aa r).2.2, (bb s).2.1, (bb s).2.2] <;> linarith
  · right
    have a4 := (aa r).1
    have b4 := (bb s).1
    unfold tiltA at a4
    unfold tiltB at b4
    have n : normal r s = A r + B s := rfl
    rcases e with e|e <;> rw [e] <;>
      simp [tiltA, tiltB, (aa r).2.1, (aa r).2.2, (bb s).2.1, (bb s).2.2, a4, b4]
    · exact ⟨r,s,.inl (by rw [n]; ext d; fin_cases d <;>
        simp [(aa r).2.1, (aa r).2.2, (bb s).2.1, (bb s).2.2])⟩
    · exact ⟨r,s,.inr (by rw [n]; ext d; fin_cases d <;>
        simp [(aa r).2.1, (aa r).2.2, (bb s).2.1, (bb s).2.2])⟩

/-- Away from parallel facets every balanced view has a whole neighborhood
where the spread test works, including unequal inclinations. -/
theorem separated_near_transverse {u : E4} (ht : tiltA u = tiltB u)
    (hu : tiltA u + tiltB u = 1) (hn : ∀ i j, ⟪u, normal i j⟫ ≠ 0) :
    ∀ᶠ w in 𝓝 u, Separated w := by
  have ca : Continuous tiltA := by unfold tiltA; fun_prop
  have cb : Continuous tiltB := by unfold tiltB; fun_prop
  have cf : Continuous first := by
    unfold first
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      (f := fun v : E4 => ![-v 2, v 3, v 0, -v 1]) ?_
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have cs : Continuous second := by
    unfold second
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      (f := fun v : E4 => ![-v 3, -v 2, v 1, v 0]) ?_
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  unfold Separated
  refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
    Filter.eventually_all.mpr fun k => ?_
  by_cases hi : i.val < 3
  · by_cases hj : 3 ≤ j.val
    · let q := vertex i + vertex j + vertex k
      have pos : 0 < ⟪first u, q⟫^2 + ⟪second u, q⟫^2 := by
        by_contra! bad
        have h₁ : ⟪first u, q⟫ = 0 := by nlinarith [sq_nonneg ⟪second u, q⟫]
        have h₂ : ⟪second u, q⟫ = 0 := by nlinarith [sq_nonneg ⟪first u, q⟫]
        obtain ⟨e,f⟩ := kernel_facts u q h₁ h₂
        have shape := mixed_form i j k hi hj
        change tiltA q ≠ tiltB q ∨ (tiltA q = 4 ∧ tiltB q = 4 ∧ _) at shape
        rcases shape with ne|⟨a,b,m,n,eq⟩
        · apply ne
          rw [show tiltA u = 1/2 by linarith, show tiltB u = 1/2 by linarith] at e
          linarith
        · rw [a,b] at f
          have ort : ⟪u, (WithLp.toLp 2 ![q 0, q 1, -q 2, -q 3] : E4)⟫ = 0 := by
            simp [PiLp.inner_apply, Fin.sum_univ_four]
            linarith
          apply hn m n
          rcases eq with eq|eq
          · rw [← eq]; exact ort
          · rw [eq, inner_neg_right] at ort; exact neg_eq_zero.mp ort
      have lhs : Continuous (fun w => 60 * |tiltA w - tiltB w|) := by fun_prop
      have rhs : Continuous (fun w => ⟪first w, q⟫^2 + ⟪second w, q⟫^2) := by fun_prop
      have e := lhs.continuousAt.eventually_lt (x₀ := u) rhs.continuousAt (by simpa [ht])
      filter_upwards [e] with w hw _ _ using hw.le
    · exact Filter.Eventually.of_forall fun w _ h => (hj h).elim
  · exact Filter.Eventually.of_forall fun w h => (hi h).elim

/-- Only unbalanced, transverse views with a small mixed sum remain. -/
theorem isNypert_of_remaining
    (remaining : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      ¬ ParallelFacet R → ¬ EqualTilt R → ¬ Separated (axis R) →
      ∀ s t p, Configuration R s t p → s ≤ 1) : IsNypert := by
  apply isNypert_of_transverse
  intro R hr hf s t p hc
  by_cases ht : EqualTilt R
  · exact bound_of_equal_tilt hr ht hc
  by_cases hg : Separated (axis R)
  · exact bound_of_separated hr hg hc
  exact remaining R hr hf ht hg s t p hc

end TriangularDuopyramid
