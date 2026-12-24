module

public import MinimalityExtra
public import MinimalityExtra.ClassicUnique
public import MinimalityExtra.ThreefoldShapeNear

/-!
# The Noperts near Septopert Classic

A solid near Septopert Classic without its symmetry is Rupert (`septopertClassicIsLocallyUnique`). A solid near it with the symmetry is a Nopert, if
Septopert Classic is strictly rigid (`Base.eventually_not_isRupert`). So near Septopert Classic the Noperts are exactly the solids with the symmetry.
Septopert Classic has slightly obtuse angles at its apex, and its small triangle has more than half the size of the large one. So, unlike for the
Septopert (`NopertsNearSeptopert`), there is no condition on the angles or on the triangles.

The two hypotheses `hfit` and `hrig` are statements about the single solid Septopert Classic. `hrig` is proved in `SeptopertClassicRigid.lean`;
`hfit` follows from two tables that are checked by compiled programs (`ClassicFits.lean`).
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace

namespace ThreefoldNear

open Robust ArcCap MinimalityExtra

/-- Septopert Classic, with integer coordinates. -/
noncomputable def classic : Fin 7 → ℝ³ :=
    ![!₂[-940638, 327651, 327651], !₂[327651, -940638, 327651],
      !₂[327651, 327651, -940638], !₂[703968, 47788, 47788], !₂[47788, 703968, 47788],
      !₂[47788, 47788, 703968], !₂[-514207, -514207, -514207]]

/-- The squares of the distances between the vertices of Septopert Classic. -/
def sqdClassic : Fin 7 → Fin 7 → ℕ :=
  ![![0, 3217113975042, 3217113975042, 2861375492774, 1196923740734, 1196923740734, 1599293182089],
    ![3217113975042, 0, 3217113975042, 1196923740734, 2861375492774, 1196923740734, 1599293182089],
    ![3217113975042, 3217113975042, 0, 1196923740734, 1196923740734, 2861375492774, 1599293182089],
    ![2861375492774, 1196923740734, 1196923740734, 0, 861144384800, 861144384800, 2115627090675],
    ![1196923740734, 2861375492774, 1196923740734, 861144384800, 0, 861144384800, 2115627090675],
    ![1196923740734, 1196923740734, 2861375492774, 861144384800, 861144384800, 0, 2115627090675],
    ![1599293182089, 1599293182089, 1599293182089, 2115627090675, 2115627090675, 2115627090675, 0]]

/-- The length of the edges at the apex. -/
noncomputable def lenClassic : ℝ := √1599293182089

theorem lenClassic_sq : lenClassic ^ 2 = 1599293182089 := Real.sq_sqrt (by norm_num)

theorem one_le_lenClassic : 1 ≤ lenClassic := Real.one_le_sqrt.2 (by norm_num)

/-- The edges at the apex, divided by their length. -/
noncomputable def edgesClassic (k : Fin 3) : ℝ³ := lenClassic⁻¹ • (classic (up k) - classic 6)

theorem sym_edgesClassic : Sym (-3087935144 / 533097727363) edgesClassic := by
  have hL := lenClassic_sq
  have hL0 : lenClassic ≠ 0 := by linarith [one_le_lenClassic]
  intro i j
  rw [edgesClassic, edgesClassic, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv, ← pow_two, hL, inner3]
  fin_cases i <;> fin_cases j <;> simp [classic, up] <;> norm_num

theorem classic_eq (i : Fin 7) : classic (![6, 0, 1, 2, 3, 4, 5] i) =
    classic 6 + lenClassic • cap (253036491799 / 318920147073) (88035437539 / 318920147073) edgesClassic i := by
  have hL0 : lenClassic ≠ 0 := by linarith [one_le_lenClassic]
  have e : ∀ k, lenClassic • edgesClassic k = classic (up k) - classic 6 := fun k => smul_inv_smul₀ hL0 _
  have key : ∀ a b c : ℝ, lenClassic • (a • edgesClassic 0 + b • edgesClassic 1 + c • edgesClassic 2) =
      a • (classic (up 0) - classic 6) + b • (classic (up 1) - classic 6) + c • (classic (up 2) - classic 6) := by
    intro a b c
    rw [← e, ← e, ← e]; module
  fin_cases i
  · change classic 6 = classic 6 + lenClassic • (0 : ℝ³); simp
  · change classic (up 0) = classic 6 + lenClassic • edgesClassic 0; rw [e]; abel
  · change classic (up 1) = classic 6 + lenClassic • edgesClassic 1; rw [e]; abel
  · change classic (up 2) = classic 6 + lenClassic • edgesClassic 2; rw [e]; abel
  · change classic 3 = classic 6 + lenClassic • (_ • edgesClassic 0 + _ • edgesClassic 1 + _ • edgesClassic 2)
    rw [key]; ext j; fin_cases j <;> simp [classic, up] <;> norm_num
  · change classic 4 = classic 6 + lenClassic • (_ • edgesClassic 0 + _ • edgesClassic 1 + _ • edgesClassic 2)
    rw [key]; ext j; fin_cases j <;> simp [classic, up] <;> norm_num
  · change classic 5 = classic 6 + lenClassic • (_ • edgesClassic 0 + _ • edgesClassic 1 + _ • edgesClassic 2)
    rw [key]; ext j; fin_cases j <;> simp [classic, up] <;> norm_num

theorem labels_up_classic : ∀ a b c d : Fin 7, sqdClassic b a = 1599293182089 → sqdClassic c a = 1599293182089 → sqdClassic d a = 1599293182089 → sqdClassic b c = 3217113975042 →
    sqdClassic b d = 3217113975042 → sqdClassic c d = 3217113975042 → a = 6 ∧ ∃ ρ : Equiv.Perm (Fin 3), b = up (ρ 0) ∧ c = up (ρ 1) ∧ d = up (ρ 2) := by decide +kernel

theorem labels_low_classic : ∀ (e : Fin 7) (k : Fin 3), sqdClassic e (up k) = 2861375492774 → e = low k := by decide +kernel

theorem base_classic : Base classic sqdClassic (253036491799 / 318920147073) (88035437539 / 318920147073) (-3087935144 / 533097727363)
    lenClassic edgesClassic where
  sq_norm i j := by
    rw [← real_inner_self_eq_norm_sq, inner3]
    fin_cases i <;> fin_cases j <;> simp [classic, sqdClassic] <;> norm_num
  labels σ h := by
    obtain ⟨h6, ρ, h0, h1, h2⟩ := labels_up_classic (σ 6) (σ 0) (σ 1) (σ 2) (h 0 6) (h 1 6) (h 2 6) (h 0 1) (h 0 2) (h 1 2)
    have hu : ∀ k, σ (up k) = up (ρ k) := by
      intro k; fin_cases k
      exacts [h0, h1, h2]
    refine ⟨h6, ρ, fun k => ⟨hu k, labels_low_classic _ _ ?_⟩⟩
    rw [← hu, h]
    revert k; decide +kernel
  one_le := one_le_lenClassic
  g_ge := by norm_num
  g_le := by norm_num
  sym := sym_edgesClassic
  eq := classic_eq

end ThreefoldNear

namespace MinimalityExtra

open ThreefoldNear Robust

/-- **The Noperts near Septopert Classic.** Move the seven vertices of Septopert Classic, all at once and in any directions, by less than some
`ε > 0`. Then the new solid is not Rupert exactly if it still has the symmetry of a triangular pyramid, in the sense of `SeptopertIsLocallyUnique`.
The Septopert lies on the boundary of two more conditions (`NopertsNearSeptopert`). At Septopert Classic both hold with room to spare: its angles
at the apex are a little larger than right angles, and the sides of its small triangle are a little longer than half the sides of the large one. So
nothing more is needed here, and the Noperts near Septopert Classic form a family with three parameters, up to similarity. No value of `ε` is given.
(A solid close enough to Septopert Classic is not flat, so "not Rupert" means that it is a Nopert.) -/
def NopertsNearSeptopertClassic : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-940638, 327651, 327651], !₂[327651, -940638, 327651],
      !₂[327651, 327651, -940638], !₂[703968, 47788, 47788], !₂[47788, 703968, 47788],
      !₂[47788, 47788, 703968], !₂[-514207, -514207, -514207]] : Fin 7 → ℝ³) i‖ < ε) →
    (¬ IsRupert (Finset.univ.image w) ↔
      ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, g (w i) (π k) = g (w j) k)

/-- **The Noperts near Septopert Classic**, from two facts about Septopert Classic alone: its shadows fit into its closed shadows only in the trivial
ways, and it is rigid to first order at all views except the normals of its three mirrors. Then a solid close to Septopert Classic is a Nopert exactly
if it has the symmetry of a triangular pyramid. -/
theorem nopertsNearSeptopertClassic_of
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², (∀ i, o + sh Ri (classic i) ∈ convexHull ℝ (Set.range fun j => sh Ro (classic j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (classic (up i) - classic 6) = sh Ro (classic (up (π i)) - classic 6))
    (hrig : ∀ u, u ≠ 0 → (¬ ∃ i j, i ≠ j ∧ ∃ c : ℝ, u = c • (classic (up i) - classic (up j))) → RigidAt classic u) :
    NopertsNearSeptopertClassic := by
  obtain ⟨δ, hδ, U⟩ := septopertClassicIsLocallyUnique
  obtain ⟨ε, hε, N⟩ := Base.exists_radius_of_eventually
    (base_classic.eventually_not_isRupert (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfit hrig)
  exact ⟨min δ ε, lt_min hδ hε, fun w hw =>
    ⟨fun h => (U w fun i => (hw i).trans_le (min_le_left _ _)).resolve_left h, N w fun i => (hw i).trans_le (min_le_right _ _)⟩⟩

end MinimalityExtra
