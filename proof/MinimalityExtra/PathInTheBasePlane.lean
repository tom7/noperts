module

public import MinimalityExtra.TwoLargeCaps
public import MinimalityExtra.OuterFaceOrder

/-!
# Two paths in the plane of the base of a tetrahedron with three caps

Proofs of `TricappedWithCornerAtTheLevelOfTheHubIsLocallyRupert`, `TricappedWithTwoCornersAtOneLevelIsLocallyRupert` and `LevelsInTheBasePlaneOfTricappedNoperts`. The notation is that of `MinimalityExtra.TricappedInterval`: The hub is `0`, the base is `ijk`, and the caps `p`, `q`, `r` are opposite to `i`, `j`, `k`.
We look along `view x i j k a (1 - a)`, which is in the plane of the base. For `i`, `j`, `k` we take `1`, `2`, `3` in the first theorem and `2`, `1`, `3` in the second one.

* `level_near`: A view in the plane of the base can be tilted, so that `level_i` applies. Some comparisons may be equalities, if they become strict in the direction of the tilt. `level_hub`: The case in which `i` is at the level of the hub.
* `order`, `slope_le`, `acute_base`: The inequalities between the scalar products, for a solid that is not locally Rupert.
* `isLocallyRupert_of_hub_level`: The first theorem. `same_height`, `isLocallyRupert_of_same_height`: The second theorem.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace Minimality.PathInTheBasePlane

open Minimality.TricappedInterval

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {i j k p q r : Fin 7}

/-! ### A view next to the base plane -/

/-- A number that depends linearly on `ε` is positive next to `0`, if it is positive at `0`, or if it is `0` there and increases. -/
theorem ev_pos {g h : ℝ} (H : 0 < g ∨ g = 0 ∧ 0 < h) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < g + ε * h := by
  rcases H with g0 | ⟨rfl, h0⟩
  · exact ev0 (f := fun ε => g + ε * h) (by fun_prop) (by simpa using g0)
  · filter_upwards [self_mem_nhdsWithin] with ε e0
    rw [zero_add]; exact mul_pos e0 h0

/-- A small positive multiple of `Q` is less than `P`. -/
theorem exists_small {P : ℝ} (hP : 0 < P) (Q : ℝ) : ∃ t : ℝ, 0 < t ∧ t * Q < P := by
  have h := ev0 (f := fun t => P - t * Q) (by fun_prop) (by simpa using hP)
  obtain ⟨t, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨t, h2, by linarith⟩

/-- **The level of `i`, next to the plane of the base.** We tilt the view in the direction `(A, C)`. The hypothesis `A + C < 0` says that `j` is then hidden. The outline is `i k p 0 r`. The corner `k` is below `i`, and `i` is below the hub. The hypothesis `hd` says that
`i` is farther than `r` from the line `kp`. The heights of the caps are not needed, because they are not lower than the hub if the solid is not locally Rupert.
For example, `A = 1` and `C = -2` is possible if all comparisons are strict. -/
theorem level_near (H : Tent x d b i j k p q r) (hx : Function.Injective x) {a A C : ℝ} (a0 : 0 < a) (a1 : a < 1) (hs : A + C < 0)
    (h1 : b i j * a < d i ∨ b i j * a = d i ∧ A < 0) (h2 : b k j * (1 - a) < d k ∨ b k j * (1 - a) = d k ∧ C < 0)
    (h3 : d j * a < b j i) (h4 : d j * (1 - a) < b j k)
    (hi : ⟪x i - x 0, view x i j k a (1 - a)⟫ < 0 ∨ ⟪x i - x 0, view x i j k a (1 - a)⟫ = 0 ∧ 0 < A * ⟪x i - x 0, x i - x 0⟫ + C * ⟪x i - x 0, x k - x 0⟫)
    (hk : ⟪x k - x 0, view x i j k a (1 - a)⟫ < ⟪x i - x 0, view x i j k a (1 - a)⟫ ∨ ⟪x k - x 0, view x i j k a (1 - a)⟫ = ⟪x i - x 0, view x i j k a (1 - a)⟫ ∧
      A * ⟪x i - x 0, x i - x 0⟫ + C * ⟪x i - x 0, x k - x 0⟫ < A * ⟪x i - x 0, x k - x 0⟫ + C * ⟪x k - x 0, x k - x 0⟫)
    (hd : d i - b i j * a < 1 - d k + b k j * (1 - a)) : IsLocallyRupert (univ.image x) := by
  have bi := H.ci.b0
  have bk := H.ck.b1
  have hv : ∀ (l : Fin 7) (ε : ℝ), ⟪x l - x 0, view x i j k (a + ε * A) (1 - a + ε * C)⟫ =
      ⟪x l - x 0, view x i j k a (1 - a)⟫ - ε * (A * ⟪x l - x 0, x i - x 0⟫ + C * ⟪x l - x 0, x k - x 0⟫) := fun l ε => by
    rw [inner_view', inner_view']; ring
  have e1 := ev_pos (g := d i - b i j * a) (h := -(b i j * A)) (h1.imp sub_pos.2 fun h => ⟨by linarith [h.1], by linarith [mul_neg_of_pos_of_neg bi h.2]⟩)
  have e2 := ev_pos (g := d k - b k j * (1 - a)) (h := -(b k j * C)) (h2.imp sub_pos.2 fun h => ⟨by linarith [h.1], by linarith [mul_neg_of_pos_of_neg bk h.2]⟩)
  have e3 := ev0 (f := fun ε => b j i - d j * (a + ε * A)) (by fun_prop) (by simpa using h3)
  have e4 := ev0 (f := fun ε => b j k - d j * (1 - a + ε * C)) (by fun_prop) (by simpa using h4)
  have e5 := ev_pos (g := -⟪x i - x 0, view x i j k a (1 - a)⟫) (h := A * ⟪x i - x 0, x i - x 0⟫ + C * ⟪x i - x 0, x k - x 0⟫)
    (hi.imp neg_pos.2 fun h => ⟨by rw [h.1, neg_zero], h.2⟩)
  have e6 := ev_pos (g := ⟪x i - x 0, view x i j k a (1 - a)⟫ - ⟪x k - x 0, view x i j k a (1 - a)⟫)
    (h := (A * ⟪x i - x 0, x k - x 0⟫ + C * ⟪x k - x 0, x k - x 0⟫) - (A * ⟪x i - x 0, x i - x 0⟫ + C * ⟪x i - x 0, x k - x 0⟫))
    (hk.imp sub_pos.2 fun h => ⟨by rw [h.1, sub_self], sub_pos.2 h.2⟩)
  have e7 := ev0 (f := fun ε => (1 + b i j * (1 - (a + ε * A) - (1 - a + ε * C))) * (1 - d k + b k j * (1 - (a + ε * A))) -
      (1 + b k j * (1 - (a + ε * A) - (1 - a + ε * C))) * (d i - b i j * (a + ε * A))) (by fun_prop) (by simp; linarith)
  have e8 := ev0 (f := fun ε => a + ε * A) (by fun_prop) (by simpa using a0)
  have e9 := ev0 (f := fun ε => 1 - a + ε * C) (by fun_prop) (by simpa using a1)
  have e10 := ev0 (f := fun ε => 1 - d j * (1 - (a + ε * A) - (1 - a + ε * C))) (by fun_prop) (by simp)
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, ⟨⟨e1, e2⟩, e3, e4⟩, ⟨e5, e6⟩, e7, ⟨e8, e9⟩, e10, e0⟩ := (((e1.and e2).and (e3.and e4)).and ((e5.and e6).and (e7.and ((e8.and e9).and (e10.and pos))))).exists
  have s := mul_neg_of_pos_of_neg e0 hs
  refine level_i H hx ⟨e8, e9, by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_ (by linarith)
  · rw [hv]; linarith
  · rw [hv, hv, real_inner_comm (x i - x 0) (x k - x 0)]; linarith

/-- **A corner at the level of the hub.** In a view in the plane of the base, `i` has the height of the hub, and `k` is lower. The first four inequalities say which faces are visible. If `i` is farther than `r` from the line `kp`, then the solid is locally Rupert.
The hypothesis `ne` is needed for this proof: If it is wrong, then every small tilt that hides `j` lifts `i` above the hub. -/
theorem level_hub (H : Tent x d b i j k p q r) (hx : Function.Injective x) {a : ℝ} (a0 : 0 < a) (a1 : a < 1)
    (h1 : b i j * a < d i) (h2 : b k j * (1 - a) < d k) (h3 : d j * a < b j i) (h4 : d j * (1 - a) < b j k)
    (hi : ⟪x i - x 0, view x i j k a (1 - a)⟫ = 0) (hk : ⟪x k - x 0, view x i j k a (1 - a)⟫ < 0)
    (ne : ⟪x i - x 0, x k - x 0⟫ ≠ ⟪x i - x 0, x i - x 0⟫)
    (hd : d i - b i j * a < 1 - d k + b k j * (1 - a)) : IsLocallyRupert (univ.image x) := by
  rcases lt_or_gt_of_ne ne with g | g
  · obtain ⟨t, t0, t1⟩ := exists_small (sub_pos.2 g) ⟪x i - x 0, x k - x 0⟫
    exact level_near H hx (A := 1) (C := -1 - t) a0 a1 (by linarith) (Or.inl h1) (Or.inl h2) h3 h4 (Or.inr ⟨hi, by linarith⟩) (Or.inl (by rwa [hi])) hd
  · obtain ⟨t, t0, t1⟩ := exists_small (sub_pos.2 g) ⟪x i - x 0, x k - x 0⟫
    exact level_near H hx (A := -1) (C := 1 - t) a0 a1 (by linarith) (Or.inl h1) (Or.inl h2) h3 h4 (Or.inr ⟨hi, by linarith⟩) (Or.inl (by rwa [hi])) hd

/-! ### The inequalities for a solid that is not locally Rupert -/

/-- The scalar products of the edges at the hub that are used on both paths. -/
theorem order (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (c1 : b i j ≤ d i) (c2 : b i k ≤ d i) (c3 : b j k ≤ d j) :
    (⟪x i - x 0, x k - x 0⟫ < ⟪x i - x 0, x i - x 0⟫ ∧ ⟪x j - x 0, x k - x 0⟫ < ⟪x j - x 0, x j - x 0⟫) ∧
      (⟪x i - x 0, x k - x 0⟫ < ⟪x i - x 0, x j - x 0⟫ ∧ ⟪x j - x 0, x k - x 0⟫ < ⟪x i - x 0, x k - x 0⟫) ∧ d k < b k i ∧ d k < b k j ∧ d j < b j i := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, -⟩, a5, a6⟩ := acute H.swap.rot hx hN c2 c3
  have a7 : d j < b j i := one_lt_of_fold H.ij c1 H.ci.b0 H.cj.b0
  have a8 := inner_lt_inner H.rot hx hN a7
  rw [real_inner_comm (x j - x 0) (x k - x 0), real_inner_comm (x i - x 0) (x k - x 0)] at a8
  rw [real_inner_comm (x j - x 0) (x k - x 0)] at a2
  exact ⟨⟨by linarith, by linarith⟩, ⟨a3, a8⟩, a5, a6, a7⟩

/-- The product of `x k - x j` with `x k - x i` is at most `d j / b j i` times the square of its length. This is one inequality of the interval lemma, at the end of the interval. -/
theorem slope_le (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (h : d j < b j i) :
    b j i * ⟪x k - x j, x k - x i⟫ ≤ d j * ⟪x k - x j, x k - x j⟫ := by
  have b0 := H.cj.b0
  have hs : b j i * (d j / b j i) = d j := by field_simp
  have := (interval H.rot hx hN h (s := d j / b j i) (by rw [hs]) ((div_le_one b0).2 h.le)
    (le_of_mul_le_mul_left (a := b j i) (by linear_combination d i * hs + H.ij.le) b0)).2.2.1
  have e : view x k i j (1 - d j / b j i) (d j / b j i) = (d j / b j i) • (x k - x j) - (x k - x i) := by simp only [view]; module
  rw [e, inner_sub_right _ (_ • _), real_inner_smul_right] at this
  have := mul_nonneg b0.le this
  linear_combination this + ⟪x k - x j, x k - x j⟫ * hs

/-- The angle at `k` between the hub and `j` is acute. -/
theorem acute_base (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (h : d j < b j i) (h' : d k < b k j) :
    ⟪x j - x 0, x k - x 0⟫ < ⟪x k - x 0, x k - x 0⟫ := by
  have hn := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have Y0 : 0 < ⟪x k - x j, x k - x j⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (Ne.symm hn.2.2.1.1)))
  have s := slope_le H hx hN h
  have L := inner_cap_nonneg H.swap.rot hx hN h'.le
  have n := one_lt_D H.rot hx hN
  have c := H.ci.inner (x k - x j)
  rw [real_inner_comm] at L
  have L' := mul_nonneg H.ci.D0.le L
  have g1 : 0 < b i j * ⟪x k - x j, x k - x j⟫ - d i * ⟪x k - x j, x k - x i⟫ := by
    refine pos_of_mul_pos_right (a := b j i) ?_ H.cj.b0.le
    have t1 := mul_pos (sub_pos.2 H.ij) Y0
    have t2 := mul_le_mul_of_nonneg_left s H.ci.d0.le
    linarith
  have e1 : ⟪x k - x j, x k - x j⟫ = ⟪x k - x j, x k - x 0⟫ - ⟪x k - x j, x j - x 0⟫ := by rw [← inner_sub_right]; congr 1; abel
  have e2 : ⟪x k - x j, x k - x i⟫ = ⟪x k - x j, x k - x 0⟫ - ⟪x k - x j, x i - x 0⟫ := by rw [← inner_sub_right]; congr 1; abel
  have e3 : ⟪x k - x j, x k - x 0⟫ = ⟪x k - x 0, x k - x 0⟫ - ⟪x j - x 0, x k - x 0⟫ := by rw [← inner_sub_left]; congr 1; abel
  rw [c] at L'
  rw [e1, e2] at g1
  have : 0 < (D d b i j k - 1) * ⟪x k - x j, x k - x 0⟫ := by simp only [D]; linarith
  have := pos_of_mul_pos_right this (sub_pos.2 ((D_symm (d := d) (b := b)).symm ▸ n)).le
  linarith

/-! ### The level of the hub -/

/-- **The first theorem.** For `a = (ij - ik) / (ii - ik)` the corner `i` has the height of the hub. -/
theorem isLocallyRupert_of_hub_level (H : Tent x d b i j k p q r) (hx : Function.Injective x) (c1 : b i j ≤ d i) (c2 : b i k ≤ d i) (c3 : b j k ≤ d j)
    (hh : ⟪x i - x 0, x j - x 0⟫ < ⟪x i - x 0, x i - x 0⟫ ∨ b i j ≤ d i + d k - 1 ∧ d i + d k - 1 < b k j)
    (hl : (b k j - b i j) * (⟪x i - x 0, x j - x 0⟫ - ⟪x i - x 0, x k - x 0⟫) < (1 + b k j - d k - d i) * (⟪x i - x 0, x i - x 0⟫ - ⟪x i - x 0, x k - x 0⟫)) :
    IsLocallyRupert (univ.image x) := by
  by_contra hN
  obtain ⟨⟨a1, -⟩, ⟨a3, a4⟩, -, a6, a7⟩ := order H hx hN c1 c2 c3
  have V := acute_base H hx hN a7 a6
  have P := sub_pos.2 a1
  have g : ⟪x i - x 0, x j - x 0⟫ < ⟪x i - x 0, x i - x 0⟫ := by
    rcases hh with h | ⟨h, h'⟩
    · exact h
    · have t := mul_nonneg (sub_nonneg.2 h) P.le
      have J : 0 < b k j - b i j := by linarith
      have : (b k j - b i j) * (⟪x i - x 0, x j - x 0⟫ - ⟪x i - x 0, x k - x 0⟫) < (b k j - b i j) * (⟪x i - x 0, x i - x 0⟫ - ⟪x i - x 0, x k - x 0⟫) := by linarith
      linarith [lt_of_mul_lt_mul_left this J.le]
  obtain ⟨a, ha⟩ : ∃ a, a * (⟪x i - x 0, x i - x 0⟫ - ⟪x i - x 0, x k - x 0⟫) = ⟪x i - x 0, x j - x 0⟫ - ⟪x i - x 0, x k - x 0⟫ := ⟨_, div_mul_cancel₀ _ P.ne'⟩
  have a0 : 0 < a := pos_of_mul_pos_left (by rw [ha]; linarith) P.le
  have a1' : a < 1 := lt_of_mul_lt_mul_right (by rw [ha]; linarith) P.le
  have b0 := H.ck.b1
  have hs : b k j * (d k / b k j) = d k := by field_simp
  have I := (interval H hx hN a6 (s := d k / b k j) (by rw [hs]) ((div_le_one b0).2 a6.le)
    (le_of_mul_le_mul_left (a := b k j) (by linear_combination d j * hs + H.jk.le) b0)).1
  rw [inner_view'] at I
  have h2 : b k j * (1 - a) ≤ d k := by
    have : (1 - d k / b k j) * (⟪x i - x 0, x i - x 0⟫ - ⟪x i - x 0, x k - x 0⟫) ≤ a * (⟪x i - x 0, x i - x 0⟫ - ⟪x i - x 0, x k - x 0⟫) := by rw [ha]; linarith
    have := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right this P) b0.le
    linarith
  have h4 : d j * (1 - a) < b j k := by
    refine lt_of_mul_lt_mul_left (a := b k j) ?_ b0.le
    have := mul_le_mul_of_nonneg_left h2 H.cj.d0.le
    linarith [H.jk]
  have h1 : b i j * a < d i := by have := mul_pos H.ci.b0 (sub_pos.2 a1'); linarith
  have h3 : d j * a < b j i := by have := mul_pos H.cj.d0 (sub_pos.2 a1'); linarith
  have hd : d i - b i j * a < 1 - d k + b k j * (1 - a) := by
    have : ((b k j - b i j) * a) * (⟪x i - x 0, x i - x 0⟫ - ⟪x i - x 0, x k - x 0⟫) < (1 + b k j - d k - d i) * (⟪x i - x 0, x i - x 0⟫ - ⟪x i - x 0, x k - x 0⟫) := by
      rw [mul_assoc, ha]; exact hl
    linarith [lt_of_mul_lt_mul_right this P.le]
  obtain ⟨t, t0, t1⟩ := exists_small P ⟪x i - x 0, x k - x 0⟫
  have hi : ⟪x i - x 0, view x i j k a (1 - a)⟫ = 0 := by rw [inner_view']; linear_combination -ha
  refine hN (level_near H hx (A := 1) (C := -1 - t) a0 a1' (by linarith) (Or.inl h1) ?_ h3 h4 (Or.inr ⟨hi, by linarith⟩) (Or.inl ?_) hd)
  · rcases h2.lt_or_eq with h | h
    exacts [Or.inl h, Or.inr ⟨h, by linarith⟩]
  · rw [hi, inner_view', real_inner_comm (x j - x 0) (x k - x 0), real_inner_comm (x i - x 0) (x k - x 0)]
    have t2 := mul_pos (sub_pos.2 a1') (sub_pos.2 V)
    have t3 := mul_pos a0 (sub_pos.2 a4)
    linarith

/-! ### The level of `k` -/

/-- The view in the base plane in which `j` and `k` have the same height. -/
theorem same_height (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (c1 : b i j ≤ d i) (c2 : b i k ≤ d i) (c3 : b j k ≤ d j)
    (hK : ⟪x k - x j, x k - x 0⟫ * ⟪x k - x j, x k - x i⟫ < ⟪x k - x j, x k - x j⟫ * ⟪x k - x i, x k - x 0⟫) :
    ∃ a : ℝ, 0 < ⟪x k - x j, x k - x j⟫ ∧ a * ⟪x k - x j, x k - x j⟫ = ⟪x k - x j, x k - x i⟫ ∧ ⟪x k - x 0, view x j i k a (1 - a)⟫ < 0 ∧
      ⟪x k - x 0, view x j i k a (1 - a)⟫ = ⟪x j - x 0, view x j i k a (1 - a)⟫ ∧ b j i * a ≤ d j ∧ b k i * (1 - a) < d k := by
  have hn := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have Y0 : 0 < ⟪x k - x j, x k - x j⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (Ne.symm hn.2.2.1.1)))
  obtain ⟨⟨-, a2⟩, -, a5, -, a7⟩ := order H hx hN c1 c2 c3
  obtain ⟨a, ha⟩ : ∃ a, a * ⟪x k - x j, x k - x j⟫ = ⟪x k - x j, x k - x i⟫ := ⟨_, div_mul_cancel₀ _ Y0.ne'⟩
  have ev : view x j i k a (1 - a) = a • (x k - x j) - (x k - x i) := by simp only [view]; module
  have hk : ⟪x k - x 0, view x j i k a (1 - a)⟫ < 0 := by
    rw [ev, inner_sub_right _ (_ • _), real_inner_smul_right, real_inner_comm _ (x k - x 0), real_inner_comm _ (x k - x 0)]
    refine sub_neg.2 (lt_of_mul_lt_mul_left (a := ⟪x k - x j, x k - x j⟫) ?_ Y0.le)
    linear_combination hK + ⟪x k - x j, x k - x 0⟫ * ha
  have he : ⟪x k - x 0, view x j i k a (1 - a)⟫ = ⟪x j - x 0, view x j i k a (1 - a)⟫ := by
    refine sub_eq_zero.1 ?_
    rw [← inner_sub_left, show x k - x 0 - (x j - x 0) = x k - x j by abel, ev, inner_sub_right _ (_ • _), real_inner_smul_right, ha, sub_self]
  refine ⟨a, Y0, ha, hk, he, ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ Y0
    rw [mul_assoc, ha]; exact slope_le H hx hN a7
  · have b0 := H.ck.b0
    have hs : b k i * (d k / b k i) = d k := by field_simp
    have I := (interval H.swap.rot.rot hx hN a5 (s := d k / b k i) (by rw [hs]) ((div_le_one b0).2 a5.le)
      (le_of_mul_le_mul_left (a := b k i) (by linear_combination d i * hs + H.ik.le) b0)).1
    rw [he] at hk
    rw [inner_view'] at I hk
    have : (1 - d k / b k i) * (⟪x j - x 0, x j - x 0⟫ - ⟪x j - x 0, x k - x 0⟫) < a * (⟪x j - x 0, x j - x 0⟫ - ⟪x j - x 0, x k - x 0⟫) := by linarith
    have := mul_lt_mul_of_pos_left (lt_of_mul_lt_mul_right this (sub_pos.2 a2).le) b0
    linarith

/-- **The second theorem.** Here `i` is the hidden corner, and the level is that of `j`, just above `k`. -/
theorem isLocallyRupert_of_same_height (H : Tent x d b i j k p q r) (hx : Function.Injective x) (c1 : b i j ≤ d i) (c2 : b i k ≤ d i) (c3 : b j k ≤ d j)
    (hK : ⟪x k - x j, x k - x 0⟫ * ⟪x k - x j, x k - x i⟫ < ⟪x k - x j, x k - x j⟫ * ⟪x k - x i, x k - x 0⟫)
    (hG : (b k i - b j i) * ⟪x k - x j, x k - x i⟫ < (1 + b k i - d k - d j) * ⟪x k - x j, x k - x j⟫ ∨
      0 ≤ 1 - d j + b j i * (1 - d k / b k i) ∧ 0 < 1 - d k + b k i * (1 - d j / b j i)) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  obtain ⟨a, Y0, ha, hk, he, h1, h2⟩ := same_height H hx hN c1 c2 c3 hK
  obtain ⟨-, -, a5, -, a7⟩ := order H hx hN c1 c2 c3
  have bj := H.cj.b0
  have bk := H.ck.b0
  have a0 : 0 < a := by
    have : b k i * (1 - a) < b k i * 1 := by linarith
    linarith [lt_of_mul_lt_mul_left this bk.le]
  have a1 : a < 1 := lt_of_mul_lt_mul_left (a := b j i) (by linarith) bj.le
  have h3 : d i * a < b i j := by
    refine lt_of_mul_lt_mul_left (a := b j i) ?_ bj.le
    have := mul_le_mul_of_nonneg_left h1 H.ci.d0.le
    linarith [H.ij]
  have h4 : d i * (1 - a) < b i k := by
    refine lt_of_mul_lt_mul_left (a := b k i) ?_ bk.le
    have := mul_lt_mul_of_pos_left h2 H.ci.d0
    linarith [H.ik]
  have hd : d j - b j i * a < 1 - d k + b k i * (1 - a) := by
    rcases hG with h | ⟨g1, g2⟩
    · have : ((b k i - b j i) * a) * ⟪x k - x j, x k - x j⟫ < (1 + b k i - d k - d j) * ⟪x k - x j, x k - x j⟫ := by rw [mul_assoc, ha]; exact h
      linarith [lt_of_mul_lt_mul_right this Y0.le]
    · obtain ⟨s, hs⟩ : ∃ s, s = d k / b k i := ⟨_, rfl⟩
      obtain ⟨g, hg⟩ : ∃ g, g = d j / b j i := ⟨_, rfl⟩
      have hs' : b k i * s = d k := by rw [hs]; field_simp
      have hg' : b j i * g = d j := by rw [hg]; field_simp
      rw [← hs] at g1
      rw [← hg] at g2
      have k1 : a ≤ g := le_of_mul_le_mul_left (a := b j i) (by linarith) bj
      have k2 : 1 - s < a := by
        have : b k i * (1 - a) < b k i * s := by linarith
        linarith [lt_of_mul_lt_mul_left this bk.le]
      have m1 := mul_nonneg (sub_nonneg.2 k1) g1
      have m2 := mul_pos (sub_pos.2 k2) g2
      have : 0 < (g - (1 - s)) * (1 - d k + b k i * (1 - a) - (d j - b j i * a)) := by
        linear_combination m1 + m2 - (g - a) * hs' - (a - (1 - s)) * hg'
      linarith [pos_of_mul_pos_right this (by linarith)]
  have N : 0 < ⟪x j - x 0, x j - x 0⟫ - ⟪x j - x 0, x k - x 0⟫ + (⟪x k - x 0, x k - x 0⟫ - ⟪x j - x 0, x k - x 0⟫) := by
    have e : ⟪x k - x j, x k - x j⟫ = ⟪x j - x 0, x j - x 0⟫ - ⟪x j - x 0, x k - x 0⟫ + (⟪x k - x 0, x k - x 0⟫ - ⟪x j - x 0, x k - x 0⟫) := by
      rw [show x k - x j = (x k - x 0) - (x j - x 0) by abel, real_inner_sub_sub_self, real_inner_comm (x j - x 0) (x k - x 0)]; ring
    exact e ▸ Y0
  obtain ⟨t, t0, t1⟩ := exists_small N (⟪x k - x 0, x k - x 0⟫ - ⟪x j - x 0, x k - x 0⟫)
  refine hN (level_near H.swap.rot.rot hx (A := -1) (C := 1 - t) a0 a1 (by linarith) ?_ (Or.inl h2) h3 h4 (Or.inl (he ▸ hk)) (Or.inr ⟨he, by linarith⟩) hd)
  rcases h1.lt_or_eq with h | h
  exacts [Or.inl h, Or.inr ⟨h, by norm_num⟩]

/-! ### The theorems -/

/-- The nine numbers of the caps are those of `Tent`. -/
theorem tent_of_numbers (hS : Solid x) {d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ} (n1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃) (n2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃)
    (n3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂) : ∃ d b, Tent x d b 1 2 3 5 6 4 ∧ (d 1 = d₁ ∧ b 1 2 = b₁₂ ∧ b 1 3 = b₁₃) ∧ (d 2 = d₂ ∧ b 2 1 = b₂₁ ∧ b 2 3 = b₂₃) ∧ (d 3 = d₃ ∧ b 3 1 = b₃₁ ∧ b 3 2 = b₃₂) := by
  obtain ⟨d, b, T⟩ := tent_of_solid hS
  have sw : ∀ {i j k p : Fin 7} {d b c : ℝ}, IsCapWithNumbers x i j k p d b c → x 0 + c • x k + b • x j = d • x i + (1 + b + c - d) • x p := fun h => by rw [← show _ = _ from h]; abel
  obtain ⟨a1, a2⟩ := cap_unique T n1 (by ring)
  obtain ⟨-, a3⟩ := cap_unique T.swap.rot (sw n1) (by ring)
  obtain ⟨c1, c2⟩ := cap_unique T.swap.rot.rot n2 (by ring)
  obtain ⟨-, c3⟩ := cap_unique T.rot.rot (sw n2) (by ring)
  obtain ⟨e1, e2⟩ := cap_unique T.rot n3 (by ring)
  obtain ⟨-, e3⟩ := cap_unique T.swap (sw n3) (by ring)
  exact ⟨d, b, T, ⟨a1.symm, a2.symm, a3.symm⟩, ⟨c1.symm, c2.symm, c3.symm⟩, e1.symm, e2.symm, e3.symm⟩

theorem _root_.MinimalityExtra.tricappedWithCornerAtTheLevelOfTheHubIsLocallyRupert : TricappedWithCornerAtTheLevelOfTheHubIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c1 c2 c3 g hh hl
  replace hS : Solid x := hS
  obtain ⟨d, b, T, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := tent_of_numbers hS n1 n2 n3
  exact isLocallyRupert_of_hub_level T hS.injective c1 c2 c3 hh hl

theorem _root_.MinimalityExtra.tricappedWithTwoCornersAtOneLevelIsLocallyRupert : TricappedWithTwoCornersAtOneLevelIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c1 c2 c3 w y z hK hG
  replace hS : Solid x := hS
  obtain ⟨d, b, T, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := tent_of_numbers hS n1 n2 n3
  exact isLocallyRupert_of_same_height T hS.injective c1 c2 c3 hK hG

theorem _root_.MinimalityExtra.levelsInTheBasePlaneOfTricappedNoperts : LevelsInTheBasePlaneOfTricappedNoperts := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c1 c2 c3 hN g w y z
  exact ⟨fun h h' => not_lt.1 fun l => hN (tricappedWithCornerAtTheLevelOfTheHubIsLocallyRupert x _ _ _ _ _ _ _ _ _ hS n1 n2 n3 c1 c2 c3 (Or.inr ⟨h, h'⟩) l),
    fun h h' => not_lt.1 fun l => hN (tricappedWithTwoCornersAtOneLevelIsLocallyRupert x _ _ _ _ _ _ _ _ _ hS n1 n2 n3 c1 c2 c3 l (Or.inr ⟨h, h'⟩))⟩

/-! ### An example -/

/-- All three outer faces are parallel to the edges from the hub. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[1 / 2, 1 / 2, -1 / 4], !₂[-2 / 3, 1 / 2, 1 / 2], !₂[8 / 11, -4 / 11, 3 / 11]]

theorem ex_solid : Solid ex := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], ex j⟫ = ⟪!₂[a, c, e], ex i⟫) ∧ (j ∉ t → ⟪!₂[a, c, e], ex j⟫ < ⟪!₂[a, c, e], ex i⟫)) →
      ∃ m, IsOuterNormal ex t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 0 (-1) (-2) ?_
  on_goal 2 => refine key _ 0 (-3) (-4) ?_
  on_goal 3 => refine key _ (-1) 0 (-2) ?_
  on_goal 4 => refine key _ (-3) 0 (-4) ?_
  on_goal 5 => refine key _ (-3) (-4) 0 ?_
  on_goal 6 => refine key _ (-1) (-2) 0 ?_
  on_goal 7 => refine key _ 1 1 1 ?_
  on_goal 8 => refine key _ 1 1 0 ?_
  on_goal 9 => refine key _ 1 0 1 ?_
  on_goal 10 => refine key _ 0 1 1 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [ex, inner3] <;> norm_num)

theorem ex_numbers : IsCapWithNumbers ex 1 2 3 5 1 (3 / 4) (3 / 4) ∧ IsCapWithNumbers ex 2 1 3 6 1 2 (3 / 4) ∧ IsCapWithNumbers ex 3 1 2 4 1 2 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> · unfold IsCapWithNumbers; ext l; fin_cases l <;> norm_num [ex]

/-- The example satisfies the hypotheses of the first theorem. -/
theorem ex_isLocallyRupert : IsLocallyRupert (univ.image ex) := by
  obtain ⟨n1, n2, n3⟩ := ex_numbers
  refine tricappedWithCornerAtTheLevelOfTheHubIsLocallyRupert ex _ _ _ _ _ _ _ _ _ ex_solid n1 n2 n3 (by norm_num) (by norm_num) (by norm_num) (Or.inr (by norm_num)) ?_
  norm_num [ex, inner3]

/-- The example satisfies the hypotheses of the second theorem. -/
theorem ex_isLocallyRupert' : IsLocallyRupert (univ.image ex) := by
  obtain ⟨n1, n2, n3⟩ := ex_numbers
  refine tricappedWithTwoCornersAtOneLevelIsLocallyRupert ex _ _ _ _ _ _ _ _ _ ex_solid n1 n2 n3 (by norm_num) (by norm_num) (by norm_num) ?_ (Or.inr (by norm_num))
  have y : ex 3 - ex 2 = !₂[0, -1, 1] := by ext l; fin_cases l <;> norm_num [ex]
  have z : ex 3 - ex 1 = !₂[-1, 0, 1] := by ext l; fin_cases l <;> norm_num [ex]
  have w : ex 3 - ex 0 = !₂[0, 0, 1] := by ext l; fin_cases l <;> norm_num [ex]
  rw [y, z, w]
  simp only [inner3]
  norm_num [ex]

end Minimality.PathInTheBasePlane
