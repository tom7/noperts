module

public import MinimalityExtra
public import MinimalityExtra.M12Unique
public import MinimalityExtra.NearSeptopert

/-!
# The Noperts near the SeptopertM12

The SeptopertM12 has right angles at its apex, and the sides of its small triangle have half the length of those of the large one. So it lies on the
same two boundaries as the Septopert, and the theorem about the solids near it has the same form (`NopertsNearSeptopertM12`). It follows from
`ThreefoldNear.Base.exists_radius_walls` and from facts about the single solid SeptopertM12:

* `base_m12`: its shape is `cap (7 / 9) (5 / 18)`, with integer coordinates;
* `septopertM12IsLocallyUnique`: near it only solids with its symmetry can be Noperts;
* `hrig`: it is rigid to first order (`SeptopertM12Rigid.lean`);
* `hfit`: it fits into itself only in the trivial ways (`CompactSeptopertM12.fits_trivial`).
-/

@[expose] public section

open scoped RealInnerProductSpace EuclideanGeometry

namespace MinimalityExtra

/-- **The Noperts near the SeptopertM12.** Move the seven vertices of the SeptopertM12, all at once and in any directions, by less than some `ε > 0`.
Then the new solid is not Rupert exactly if the same three things hold as in `NopertsNearSeptopert`: It still has the symmetry of a triangular
pyramid. The three angles between the edges at the apex `w 6` are at least 90 degrees. And the sides of the small triangle `w 3`, `w 4`, `w 5` are at
least half as long as the sides of the large triangle `w 0`, `w 1`, `w 2`. The SeptopertM12 lies on the boundary of both conditions, as the Septopert
does. No value of `ε` is given. The coordinates are 16 times those of the solid in `SeptopertM12.lean`. (A solid close enough to the SeptopertM12 is
not flat, so "not Rupert" means that it is a Nopert.) -/
def NopertsNearSeptopertM12 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-11, 7, 7], !₂[7, -11, 7], !₂[7, 7, -11], !₂[12, 3, 3], !₂[3, 12, 3], !₂[3, 3, 12], !₂[-5, -5, -5]] : Fin 7 → ℝ³) i‖ < ε) →
    (¬ IsRupert (Finset.univ.image w) ↔
      (∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, g (w i) (π k) = g (w j) k) ∧
        (Real.pi / 2 ≤ ∠ (w 0) (w 6) (w 1) ∧ Real.pi / 2 ≤ ∠ (w 1) (w 6) (w 2) ∧ Real.pi / 2 ≤ ∠ (w 2) (w 6) (w 0)) ∧
        dist (w 0) (w 1) ≤ 2 * dist (w 3) (w 4))

end MinimalityExtra

namespace ThreefoldNear

open Robust ArcCap MinimalityExtra

/-- The SeptopertM12, with integer coordinates. -/
noncomputable def m12 : Fin 7 → ℝ³ :=
  ![!₂[-11, 7, 7], !₂[7, -11, 7], !₂[7, 7, -11], !₂[12, 3, 3], !₂[3, 12, 3], !₂[3, 3, 12], !₂[-5, -5, -5]]

/-- The squares of the distances between the vertices of the SeptopertM12. -/
def sqdM12 : Fin 7 → Fin 7 → ℕ :=
  ![![0, 648, 648, 561, 237, 237, 324], ![648, 0, 648, 237, 561, 237, 324], ![648, 648, 0, 237, 237, 561, 324],
    ![561, 237, 237, 0, 162, 162, 417], ![237, 561, 237, 162, 0, 162, 417], ![237, 237, 561, 162, 162, 0, 417],
    ![324, 324, 324, 417, 417, 417, 0]]

theorem m12_eq (i : Fin 7) : m12 (![6, 0, 1, 2, 3, 4, 5] i) = m12 6 + (18 : ℝ) • cap (7 / 9) (5 / 18) edgesM18 i := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [m12, cap, capSolid, edgesM18] <;> norm_num

theorem labels_up_m12 : ∀ a b c d : Fin 7, sqdM12 b a = 324 → sqdM12 c a = 324 → sqdM12 d a = 324 → sqdM12 b c = 648 → sqdM12 b d = 648 →
    sqdM12 c d = 648 → a = 6 ∧ ∃ ρ : Equiv.Perm (Fin 3), b = up (ρ 0) ∧ c = up (ρ 1) ∧ d = up (ρ 2) := by decide +kernel

theorem labels_low_m12 : ∀ (e : Fin 7) (k : Fin 3), sqdM12 e (up k) = 561 → e = low k := by decide

theorem base_m12 : Base m12 sqdM12 (7 / 9) (5 / 18) 0 18 edgesM18 where
  sq_norm i j := by
    rw [← real_inner_self_eq_norm_sq, inner3]
    fin_cases i <;> fin_cases j <;> simp [m12, sqdM12] <;> norm_num
  labels σ h := by
    obtain ⟨h6, ρ, h0, h1, h2⟩ := labels_up_m12 (σ 6) (σ 0) (σ 1) (σ 2) (h 0 6) (h 1 6) (h 2 6) (h 0 1) (h 0 2) (h 1 2)
    have hu : ∀ k, σ (up k) = up (ρ k) := by
      intro k; fin_cases k
      exacts [h0, h1, h2]
    refine ⟨h6, ρ, fun k => ⟨hu k, labels_low_m12 _ _ ?_⟩⟩
    rw [← hu, h]
    revert k; decide
  one_le := by norm_num
  g_ge := by norm_num
  g_le := le_rfl
  sym := sym_edgesM18
  eq := m12_eq

end ThreefoldNear

namespace MinimalityExtra

open ThreefoldNear Robust

/-- **The Noperts near the SeptopertM12**, from two facts about the SeptopertM12 alone: its shadows fit into its closed shadows only in the trivial
ways, and it is rigid to first order with the rows of the sides, at all views except the mirror normals and the six arcs. -/
theorem nopertsNearSeptopertM12_of
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², (∀ i, o + sh Ri (cap (7 / 9) (5 / 18) edgesM18 i) ∈
      convexHull ℝ (Set.range fun j => sh Ro (cap (7 / 9) (5 / 18) edgesM18 j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (edgesM18 i) = sh Ro (edgesM18 (π i)))
    (hrig : ∀ u, u ≠ 0 → ¬ Degenerate (5 / 14) edgesM18 u → RigidWithSides (7 / 9) (5 / 18) edgesM18 u) :
    NopertsNearSeptopertM12 :=
  base_m12.exists_radius_walls (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) septopertM12IsLocallyUnique hfit
    (by rw [show (5 / 18 : ℝ) / (7 / 9) = 5 / 14 by norm_num]; exact hrig)

/-- **Near the SeptopertM12, a solid that is not Rupert has the symmetry and satisfies the two conditions** of `NopertsNearSeptopertM12`. This
direction needs no tables. -/
theorem nopertsNearSeptopertM12Satisfy : ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³, (∀ i, ‖w i - m12 i‖ < ε) →
    ¬ IsRupert (Finset.univ.image w) → Symm w ∧ AnglesAndTriangles w :=
  Base.exists_radius_of_eventually (base_m12.eventually_only_if (by norm_num) (by norm_num) (by norm_num) septopertM12IsLocallyUnique)

end MinimalityExtra
