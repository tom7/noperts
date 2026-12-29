module

public import MinimalityExtra.ReciprocalViews

/-!
# Three views with quadrilateral outlines

For any finite set of points. If a direction is a combination of "front minus back" of the two diagonals of a quadrilateral outline, then
it rises in this view (`rises_front`, `rises_back`). If in three suitable views the three directions cancel, then the solid is locally Rupert
(`three`). Proof of `ThreeViewsThatCancelAreLocallyRupert`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.ThreeViews

/-! ## Any quadrilateral -/

/-- `d` is a combination of "a point of the diagonal `f1 f2`" minus "a point of the diagonal `g1 g2`", with the same total weight. -/
def InCone (f1 f2 g1 g2 d : ℝ³) : Prop :=
  ∃ l1 l2 m1 m2 : ℝ, 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ m1 ∧ 0 ≤ m2 ∧ l1 + l2 = m1 + m2 ∧ d = l1 • f1 + l2 • f2 - (m1 • g1 + m2 • g2)

/-- The same difference, seen from a base point. -/
theorem InCone.of_base {f1 f2 g1 g2 o d : ℝ³} (l1 l2 m1 m2 : ℝ) (h1 : 0 ≤ l1) (h2 : 0 ≤ l2) (h3 : 0 ≤ m1) (h4 : 0 ≤ m2) (s : l1 + l2 = m1 + m2)
    (e : d = l1 • (f1 - o) + l2 • (f2 - o) - (m1 • (g1 - o) + m2 • (g2 - o))) : InCone f1 f2 g1 g2 d := by
  refine ⟨l1, l2, m1, m2, h1, h2, h3, h4, s, e.trans ?_⟩
  obtain rfl : l2 = m1 + m2 - l1 := by linarith
  module

theorem InCone.points {f1 f2 g1 g2 d : ℝ³} (h : InCone f1 f2 g1 g2 d) (d0 : d ≠ 0) :
    ∃ p ∈ segment ℝ f1 f2, ∃ q ∈ segment ℝ g1 g2, ∃ s : ℝ, 0 < s ∧ p - q = s • d := by
  obtain ⟨l1, l2, m1, m2, h1, h2, h3, h4, s, e⟩ := h
  have M : 0 < l1 + l2 := by
    refine lt_of_le_of_ne (add_nonneg h1 h2) fun h => d0 ?_
    obtain rfl : l1 = 0 := by linarith
    obtain rfl : l2 = 0 := by linarith
    obtain rfl : m1 = 0 := by linarith
    obtain rfl : m2 = 0 := by linarith
    simp [e]
  have M' := M.ne'
  refine ⟨(l1 / (l1 + l2)) • f1 + (l2 / (l1 + l2)) • f2, ⟨_, _, div_nonneg h1 M.le, div_nonneg h2 M.le, by rw [← add_div, div_self M'], rfl⟩,
    (m1 / (l1 + l2)) • g1 + (m2 / (l1 + l2)) • g2, ⟨_, _, div_nonneg h3 M.le, div_nonneg h4 M.le, by rw [← add_div, ← s, div_self M'], rfl⟩,
    1 / (l1 + l2), one_div_pos.2 M, ?_⟩
  rw [e]
  simp only [div_eq_inv_mul, mul_one, mul_smul, smul_sub, smul_add]

variable {n : ℕ} {x : Fin n → ℝ³} {u d : ℝ³} {r : Fin 4 → Fin n} {lam mu t : ℝ}

/-- If a point inside the diagonal `0 2` and a point of the line of the diagonal `1 3` are seen at the same place, then the second one is inside its diagonal. -/
theorem other_weight (ho : HasOutline x u r) (hr : Function.Injective r) (l0 : 0 < lam)
    (e : (1 - lam) • x (r 0) + lam • x (r 2) - ((1 - mu) • x (r 1) + mu • x (r 3)) = t • u) : 0 < mu ∧ mu < 1 := by
  have key : ∀ m : ℝ³, ⟪m, u⟫ = 0 → (1 - lam) * ⟪m, x (r 0)⟫ + lam * ⟪m, x (r 2)⟫ - ((1 - mu) * ⟪m, x (r 1)⟫ + mu * ⟪m, x (r 3)⟫) = 0 := by
    intro m mu0
    have := congrArg (fun z => ⟪m, z⟫) e
    simpa only [inner_sub_right, inner_add_right, real_inner_smul_right, mu0, mul_zero] using this
  have ne : ∀ i j : Fin 4, i ≠ j → r i ≠ r j := fun i j h => hr.ne h
  constructor
  · obtain ⟨m, m0, m1, m2⟩ := ho.2 0
    have a2 := m2 (r 2) (ne 2 0 (by decide)) (ne 2 (0 + 1) (by decide))
    have a3 := m2 (r 3) (ne 3 0 (by decide)) (ne 3 (0 + 1) (by decide))
    rw [inner_sub_right] at m1 a2 a3
    have h := key m m0
    have m1 : ⟪m, x (r 1)⟫ = ⟪m, x (r 0)⟫ := by
      have : ⟪m, x (r (0 + 1))⟫ = ⟪m, x (r 0)⟫ := by linarith
      simpa using this
    rw [m1] at h
    have h' : mu * (⟪m, x (r 0)⟫ - ⟪m, x (r 3)⟫) = lam * (⟪m, x (r 0)⟫ - ⟪m, x (r 2)⟫) := by linear_combination h
    have p : 0 < mu * (⟪m, x (r 0)⟫ - ⟪m, x (r 3)⟫) := h' ▸ mul_pos l0 (by linarith)
    exact pos_of_mul_pos_left p (by linarith)
  · obtain ⟨m, m0, m1, m2⟩ := ho.2 3
    have e3 : (3 : Fin 4) + 1 = 0 := by decide
    rw [e3] at m1 m2
    have a1 := m2 (r 1) (ne 1 3 (by decide)) (ne 1 0 (by decide))
    have a2 := m2 (r 2) (ne 2 3 (by decide)) (ne 2 0 (by decide))
    rw [inner_sub_right] at m1 a1 a2
    have h := key m m0
    have m3 : ⟪m, x (r 3)⟫ = ⟪m, x (r 0)⟫ := by linarith
    rw [m3] at h
    have h' : (1 - mu) * (⟪m, x (r 0)⟫ - ⟪m, x (r 1)⟫) = lam * (⟪m, x (r 0)⟫ - ⟪m, x (r 2)⟫) := by linear_combination h
    have p : 0 < (1 - mu) * (⟪m, x (r 0)⟫ - ⟪m, x (r 1)⟫) := h' ▸ mul_pos l0 (by linarith)
    exact sub_pos.1 (pos_of_mul_pos_left p (by linarith))

/-- The diagonal `0 2` is in front, or meets the other one. -/
theorem rises_front (ho : HasOutline x u r) (hr : Function.Injective r) (l0 : 0 < lam) (l1 : lam < 1) (t0 : 0 ≤ t)
    (e : (1 - lam) • x (r 0) + lam • x (r 2) - ((1 - mu) • x (r 1) + mu • x (r 3)) = t • u)
    (c : InCone (x (r 0)) (x (r 2)) (x (r 1)) (x (r 3)) d) (d0 : d ≠ 0) : RisesInView x u d := by
  obtain ⟨m0, m1⟩ := other_weight ho hr l0 e
  exact ⟨r, hr, ho, ⟨_, ⟨1 - lam, lam, sub_pos.2 l1, l0, sub_add_cancel _ _, rfl⟩, _, ⟨1 - mu, mu, sub_pos.2 m1, m0, sub_add_cancel _ _, rfl⟩,
    t, t0, e⟩, c.points d0⟩

/-- The diagonal `1 3` is in front, or meets the other one. -/
theorem rises_back (ho : HasOutline x u r) (hr : Function.Injective r) (l0 : 0 < lam) (l1 : lam < 1) (t0 : t ≤ 0)
    (e : (1 - lam) • x (r 0) + lam • x (r 2) - ((1 - mu) • x (r 1) + mu • x (r 3)) = t • u)
    (c : InCone (x (r 1)) (x (r 3)) (x (r 2)) (x (r 0)) d) (d0 : d ≠ 0) : RisesInView x u d := by
  obtain ⟨m0, m1⟩ := other_weight ho hr l0 e
  have ho' : HasOutline x u (fun i => r (i + 1)) := ⟨ho.1, fun i => ho.2 (i + 1)⟩
  have hr' : Function.Injective (fun i => r (i + 1)) := hr.comp (add_left_injective 1)
  have h1 : (1 : Fin 4) + 1 = 2 := by decide
  have h2 : (2 : Fin 4) + 1 = 3 := by decide
  have h3 : (3 : Fin 4) + 1 = 0 := by decide
  refine ⟨_, hr', ho', ?_⟩
  simp only [zero_add, h1, h2, h3]
  refine ⟨⟨_, ⟨1 - mu, mu, sub_pos.2 m1, m0, sub_add_cancel _ _, rfl⟩, _, ⟨lam, 1 - lam, l0, sub_pos.2 l1, by ring, rfl⟩, -t, neg_nonneg.2 t0, ?_⟩,
    c.points d0⟩
  rw [neg_smul, ← e]; module

/-- **The three views cancel.** `v`, `v'`, `T` are any three vectors that are not all equal. -/
theorem three {v v' T : ℝ³} (h0 : RisesInView x (-T) (v' - v)) (h1 : RisesInView x v' (T - v)) (h2 : RisesInView x v (v' - T)) (ne : v' - v ≠ 0 ∨ T - v ≠ 0) :
    IsLocallyRupert (univ.image x) := by
  refine viewsWithoutMetricAreLocallyRupert n 3 x ![-T, v', v] ![v' - v, T - v, v' - T] (fun i => ?_) (ne.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩) fun y => ?_
  · fin_cases i
    exacts [h0, h1, h2]
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_sub_left, inner_neg_left]
    exact le_of_eq (by ring)

end MinimalityExtra.ThreeViews
