module

public import MinimalityExtra.TriangularShadow

@[expose] public section

/-!
# Symmetric solids near the Septopert that are locally Rupert

In the shadow of the Septopert along its axis `(1, 1, 1)`, the vertices `3`, `4`, `5` lie on the midpoints of the sides of the triangle `0 1 2`.
Move them a little toward the axis: then this shadow is a triangle with all other points strictly inside, so the solid is locally Rupert. The
symmetry and the three right angles at the vertex `6` stay.
-/

open scoped RealInnerProductSpace EuclideanGeometry
open Finset MinimalityExtra

namespace MinimalityExtra.SmallTriangle

/-- The points `(-7, 7, 7)`, `(c, d, d)`, their permutations, and `(7, 7, 7)`. The Septopert has `c = 3`, `d = -4`. -/
noncomputable def solid (c d : ℝ) : Fin 7 → ℝ³ :=
  ![!₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[c, d, d], !₂[d, c, d], !₂[d, d, c], !₂[7, 7, 7]]

/-- For `0 < c - d < 7` the shadow along the axis is a triangle. -/
theorem hasTriangularShadow {c d : ℝ} (h0 : d < c) (h1 : c < d + 7) : HasTriangularShadow (univ.image (solid c d)) := by
  have hm : ∀ i, solid c d i ∈ univ.image (solid c d) := fun i => mem_image_of_mem _ (mem_univ i)
  refine Minimality.TriangularShadow.hasTriangularShadow_of_weights (u := !₂[1, 1, 1]) (hm 0) (hm 1) (hm 2) ?_ ?_
  · simp [Minimality.det3_expand, solid]; norm_num
  · have key : ∀ x y z : ℝ, x + y + z = 1 → 0 < x → 0 < y → 0 < z → ∀ v : ℝ³, ∀ t : ℝ,
        v 0 + t = 7 - 14 * x → v 1 + t = 7 - 14 * y → v 2 + t = 7 - 14 * z →
        ∃ t α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
          v + t • !₂[1, 1, 1] = α • solid c d 0 + β • solid c d 1 + γ • solid c d 2 := by
      intro x y z hs hx hy hz v t e0 e1 e2
      refine ⟨t, x, y, z, hx, hy, hz, hs, ?_⟩
      ext i
      fin_cases i <;> simp [solid] <;> linarith
    intro v hv n0 n1 n2
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    have p : 0 < 1 / 3 - (c - d) / 21 := by linarith
    have q : 0 < 1 / 3 + (c - d) / 42 := by linarith
    fin_cases i
    · exact absurd rfl n0
    · exact absurd rfl n1
    · exact absurd rfl n2
    · refine key (1 / 3 - (c - d) / 21) (1 / 3 + (c - d) / 42) (1 / 3 + (c - d) / 42) (by ring) p q q _ ((7 - c - 2 * d) / 3) ?_ ?_ ?_ <;>
        simp [solid] <;> ring
    · refine key (1 / 3 + (c - d) / 42) (1 / 3 - (c - d) / 21) (1 / 3 + (c - d) / 42) (by ring) q p q _ ((7 - c - 2 * d) / 3) ?_ ?_ ?_ <;>
        simp [solid] <;> ring
    · refine key (1 / 3 + (c - d) / 42) (1 / 3 + (c - d) / 42) (1 / 3 - (c - d) / 21) (by ring) q q p _ ((7 - c - 2 * d) / 3) ?_ ?_ ?_ <;>
        simp [solid] <;> ring
    · refine key (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (-14 / 3) ?_ ?_ ?_ <;>
        simp [solid] <;> norm_num

theorem isLocallyRupert {c d : ℝ} (h0 : d < c) (h1 : c < d + 7) : IsLocallyRupert (univ.image (solid c d)) :=
  triangularShadowIsLocallyRupert _ (hasTriangularShadow h0 h1)

/-- The angles at the vertex `6` are right angles, for all `c` and `d`. -/
theorem angles (c d : ℝ) : ∠ (solid c d 0) (solid c d 6) (solid c d 1) = Real.pi / 2 ∧
    ∠ (solid c d 1) (solid c d 6) (solid c d 2) = Real.pi / 2 ∧ ∠ (solid c d 2) (solid c d 6) (solid c d 0) = Real.pi / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] <;>
    simp [solid, PiLp.inner_apply, Fin.sum_univ_three]

/-- **Arbitrarily close to the Septopert there are locally Rupert solids with its symmetry and with right angles at the apex.** So near the
Septopert the symmetry and the angles do not decide which solids are Noperts, unlike near the SeptopertM18 (`NopertsNearSeptopertM18`). -/
theorem symmetric_locallyRupert_near_septopert (ε : ℝ) (hε : 0 < ε) : ∃ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[3, -4, -4], !₂[-4, 3, -4], !₂[-4, -4, 3], !₂[7, 7, 7]] : Fin 7 → ℝ³) i‖ < ε) ∧
    (∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, w i (π k) = w j k) ∧
    ∠ (w 0) (w 6) (w 1) = Real.pi / 2 ∧ ∠ (w 1) (w 6) (w 2) = Real.pi / 2 ∧ ∠ (w 2) (w 6) (w 0) = Real.pi / 2 ∧
    IsLocallyRupert (univ.image w) := by
  have ht : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
  have h1 : min (ε / 2) 1 ≤ 1 := min_le_right _ _
  have h2 : min (ε / 2) 1 ≤ ε / 2 := min_le_left _ _
  generalize min (ε / 2) 1 = t at ht h1 h2
  obtain ⟨a1, a2, a3⟩ := angles (3 - t) (-4)
  refine ⟨solid (3 - t) (-4), fun i => ?_, fun π i => ?_, a1, a2, a3, isLocallyRupert (by linarith) (by linarith)⟩
  · have hs : √(t ^ 2) < ε := by rw [Real.sqrt_sq ht.le]; linarith
    fin_cases i <;> simp [solid, EuclideanSpace.norm_eq, Fin.sum_univ_three, hε] <;> simpa [abs_of_pos ht] using hs
  · have hp : (∀ k, π k = ![0, 1, 2] k) ∨ (∀ k, π k = ![0, 2, 1] k) ∨ (∀ k, π k = ![1, 0, 2] k) ∨ (∀ k, π k = ![1, 2, 0] k) ∨
        (∀ k, π k = ![2, 0, 1] k) ∨ (∀ k, π k = ![2, 1, 0] k) := by revert π; decide
    rcases hp with h | h | h | h | h | h <;> fin_cases i <;>
      first
        | (refine ⟨0, fun k => ?_⟩; rw [h k]; fin_cases k <;> (simp [solid]; done))
        | (refine ⟨1, fun k => ?_⟩; rw [h k]; fin_cases k <;> (simp [solid]; done))
        | (refine ⟨2, fun k => ?_⟩; rw [h k]; fin_cases k <;> (simp [solid]; done))
        | (refine ⟨3, fun k => ?_⟩; rw [h k]; fin_cases k <;> (simp [solid]; done))
        | (refine ⟨4, fun k => ?_⟩; rw [h k]; fin_cases k <;> (simp [solid]; done))
        | (refine ⟨5, fun k => ?_⟩; rw [h k]; fin_cases k <;> (simp [solid]; done))
        | (refine ⟨6, fun k => ?_⟩; rw [h k]; fin_cases k <;> (simp [solid]; done))

theorem _root_.MinimalityExtra.symmetricLocallyRupertSolidsNearSeptopert : SymmetricLocallyRupertSolidsNearSeptopert :=
  symmetric_locallyRupert_near_septopert

end MinimalityExtra.SmallTriangle
