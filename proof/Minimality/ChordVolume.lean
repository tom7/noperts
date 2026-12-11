module

public import Minimality.Farkas3D
public import Minimality.PlaneNormalSpin
public import Minimality.Type24CoverOB1

@[expose] public section

/-!
# Chord-Times-Volume Identities for Residue Pivot Rows (HT129)

This file formalizes HT129:
1. **`cross3 (cross3 d u₁) (cross3 d u₂) = det3 d u₁ u₂ • d`** for any `d, u₁, u₂ : Fin 3 → ℝ`.
2. **Row = Volume × Chord identities** for `Y : Fin 7 → (Fin 3 → ℝ)` with
   `Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0)` (`t ≠ 0` where divided),
   `vol i j k l := det3 (Y j - Y i) (Y k - Y i) (Y l - Y i)`,
   and `N a b c := cross3 (Y b - Y a) (Y c - Y a)`:
   - `z₄ - z₆` row B (`0,4,6,3,5`): `rho = N 2 3 5 × N 2 3 6 = vol(2,3,5,6) • (Y 3 - Y 2)`,
     `sigma = N 0 4 6 × N 3 4 6 = vol(0,3,4,6) • (Y 4 - Y 6)`.
   - `z₄ - z₆` row A (`0,4,3,2,5`): `rho = N 0 4 6 × N 3 4 6 = vol(0,3,4,6) • (Y 4 - Y 6)`,
     `sigma = N 2 3 5 × N 2 3 4 = ((s + t - 1) / t) * vol(0,2,3,4) • (Y 3 - Y 2)`.
   - `m₄₀` (`0,1,2,3,4`): `rho = N 0 6 1 × N 0 6 4 = -vol(0,1,4,6) • (Y 0 - Y 6)`,
     `sigma = N 0 4 1 × N 0 4 3 = -vol(0,1,3,4) • (Y 0 - Y 4)`.
   - `-r₆₄` (`0,4,3,2,5`): `rho = N 0 4 6 × N 3 4 6 = vol(0,3,4,6) • (Y 4 - Y 6)`,
     `sigma = N 2 5 0 × N 2 5 3 = (s / t) * vol(0,2,3,4) • (Y 5 - Y 2)`.
   - `z₄ - z₀` (`0,4,6,2,3,5`): `rho = N 2 3 0 × N 2 3 1 = vol(0,1,2,3) • (Y 3 - Y 2)`,
     `sigma` on chord `Y 4 - Y 0` is `N 0 4 6 × N 0 4 5 = (1 / t) * vol(0,3,4,6) • (Y 4 - Y 0)`
     (factor `1 / t`, NOT `s / t`, with explicit rational counterexample for `s / t` when `s = 2, t = 1`),
     while `N 0 5 3 × N 0 5 6 = (s / t) * vol(0,3,4,6) • (Y 5 - Y 0)`.
3. **`pivC` / `pairG` corollaries** (`Type24CoverOB1.pairG`, `Type24CoverOB1.pivC`):
   `pairG G (pivC (a • u) (b • v)) = -(a * b) * (u ⬝ᵥ (G *ᵥ v))` for symmetric `G`,
   specialized to the `z₄ - z₆` row B pairing.
4. **Satisfiability example**: concrete rational `Y : Fin 7 → (Fin 3 → ℝ)` with `s = 2, t = 1`
   and all 6 volumes nonzero.
-/

namespace Minimality.ChordVolume

open Matrix
open Minimality.Farkas3D
open Minimality.CoverOB1

/-! ### 1. Cross of Two Planes Through a Chord -/

/-- `(CROSS OF TWO PLANES THROUGH A CHORD)`:
for any `d, u₁, u₂ : Fin 3 → ℝ`, `(d × u₁) × (d × u₂) = det3 d u₁ u₂ • d`. -/
theorem cross3_plane_chord (d u₁ u₂ : Fin 3 → ℝ) :
    cross3 (cross3 d u₁) (cross3 d u₂) = Farkas3D.det3 d u₁ u₂ • d := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [Farkas3D.det3_eq, Pi.smul_apply, smul_eq_mul,
      cross3_apply_0, cross3_apply_1, cross3_apply_2] <;>
    ring

/-! ### 2. `ROW = VOLUME × CHORD` Identities -/

section CycleIdentities

variable (Y : Fin 7 → (Fin 3 → ℝ))

/-- Oriented volume `vol(i, j, k, l) := det3 (Y j - Y i) (Y k - Y i) (Y l - Y i)`. -/
def vol (i j k l : Fin 7) : ℝ :=
  Farkas3D.det3 (Y j - Y i) (Y k - Y i) (Y l - Y i)

/-- Plane normal `N(a, b, c) := (Y b - Y a) × (Y c - Y a)`. -/
def planeN (a b c : Fin 7) : Fin 3 → ℝ :=
  cross3 (Y b - Y a) (Y c - Y a)

private lemma planeN_swap_base_1 (a b c : Fin 7) :
    planeN Y a b c = -cross3 (Y b - Y c) (Y a - Y c) := by
  ext k; have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [planeN, Pi.neg_apply, Pi.sub_apply, cross3_apply_0, cross3_apply_1, cross3_apply_2] <;>
    ring

private lemma planeN_swap_base_2 (a b c : Fin 7) :
    planeN Y a b c = -cross3 (Y a - Y b) (Y c - Y b) := by
  ext k; have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [planeN, Pi.neg_apply, Pi.sub_apply, cross3_apply_0, cross3_apply_1, cross3_apply_2] <;>
    ring

private lemma det3_sub_shift_neg_13 (a b c d : Fin 3 → ℝ) :
    Farkas3D.det3 (c - d) (a - d) (b - d) =
      -(Farkas3D.det3 (b - a) (c - a) (d - a)) := by
  simp only [Farkas3D.det3_eq, Pi.sub_apply]
  ring

private lemma det3_sub_shift_neg (a b c d : Fin 3 → ℝ) :
    Farkas3D.det3 (a - d) (b - d) (c - d) =
      -(Farkas3D.det3 (b - a) (c - a) (d - a)) := by
  simp only [Farkas3D.det3_eq, Pi.sub_apply]
  ring

/-- `z₄ - z₆` row B (cycle `0,4,6,3,5`):
`rho = N 2 3 5 × N 2 3 6 = vol(2,3,5,6) • (Y 3 - Y 2)`,
`sigma = N 0 4 6 × N 3 4 6 = (-vol(0,3,4,6)) • (Y 4 - Y 6)`. -/
theorem row_z4z6_B :
    (cross3 (planeN Y 2 3 5) (planeN Y 2 3 6) =
      vol Y 2 3 5 6 • (Y 3 - Y 2)) ∧
    (cross3 (planeN Y 0 4 6) (planeN Y 3 4 6) =
      (-vol Y 0 3 4 6) • (Y 4 - Y 6)) := by
  refine ⟨?_, ?_⟩
  · exact cross3_plane_chord (Y 3 - Y 2) (Y 5 - Y 2) (Y 6 - Y 2)
  · rw [planeN_swap_base_1 Y 0 4 6, planeN_swap_base_1 Y 3 4 6]
    have hneg : ∀ u v : Fin 3 → ℝ, cross3 (-u) (-v) = cross3 u v := by
      intro u v; ext k; have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl <;>
        simp only [Pi.neg_apply, cross3_apply_0, cross3_apply_1, cross3_apply_2] <;> ring
    rw [hneg, cross3_plane_chord]
    congr 1
    exact det3_sub_shift_neg_13 (Y 0) (Y 3) (Y 4) (Y 6)

/-- `z₄ - z₆` row A (cycle `0,4,3,2,5`):
assuming `Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0)` and `t ≠ 0`,
`rho = N 0 4 6 × N 3 4 6 = (-vol(0,3,4,6)) • (Y 4 - Y 6)`,
`sigma = N 2 3 5 × N 2 3 4 = ((s + t - 1) / t) * vol(0,2,3,4) • (Y 3 - Y 2)`. -/
theorem row_z4z6_A {s t : ℝ} (ht : t ≠ 0)
    (hcopl : Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0)) :
    (cross3 (planeN Y 0 4 6) (planeN Y 3 4 6) =
      (-vol Y 0 3 4 6) • (Y 4 - Y 6)) ∧
    (cross3 (planeN Y 2 3 5) (planeN Y 2 3 4) =
      (((s + t - 1) / t) * vol Y 0 2 3 4) • (Y 3 - Y 2)) := by
  refine ⟨(row_z4z6_B Y).2, ?_⟩
  rw [show cross3 (planeN Y 2 3 5) (planeN Y 2 3 4) =
      Farkas3D.det3 (Y 3 - Y 2) (Y 5 - Y 2) (Y 4 - Y 2) • (Y 3 - Y 2) from
    cross3_plane_chord (Y 3 - Y 2) (Y 5 - Y 2) (Y 4 - Y 2)]
  congr 1
  have ht5 : t • (Y 5 - Y 2) =
      (Y 3 - Y 2) - s • (Y 4 - Y 2) + (s + t - 1) • (Y 0 - Y 2) := by
    ext k; have := congrFun hcopl k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    have h3 : Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := by linarith
    rw [h3]; ring
  have hdet : t * Farkas3D.det3 (Y 3 - Y 2) (Y 5 - Y 2) (Y 4 - Y 2) =
      (s + t - 1) * vol Y 0 2 3 4 := by
    have h1 : t * Farkas3D.det3 (Y 3 - Y 2) (Y 5 - Y 2) (Y 4 - Y 2) =
        Farkas3D.det3 (Y 3 - Y 2) (t • (Y 5 - Y 2)) (Y 4 - Y 2) := by
      simp only [Farkas3D.det3_eq, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, ht5]
    simp only [vol, Farkas3D.det3_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [div_mul_eq_mul_div, eq_div_iff ht, mul_comm _ t, hdet]

/-- `m₄₀` (cycle `0,1,2,3,4`):
`rho = N 0 6 1 × N 0 6 4 = -vol(0,1,4,6) • (Y 0 - Y 6)`,
`sigma = N 0 4 1 × N 0 4 3 = -vol(0,1,3,4) • (Y 0 - Y 4)`. -/
theorem row_m40 :
    (cross3 (planeN Y 0 6 1) (planeN Y 0 6 4) =
      (-vol Y 0 1 4 6) • (Y 0 - Y 6)) ∧
    (cross3 (planeN Y 0 4 1) (planeN Y 0 4 3) =
      (-vol Y 0 1 3 4) • (Y 0 - Y 4)) := by
  refine ⟨?_, ?_⟩
  · rw [planeN_swap_base_2 Y 0 6 1, planeN_swap_base_2 Y 0 6 4]
    have hneg : ∀ u v : Fin 3 → ℝ, cross3 (-u) (-v) = cross3 u v := by
      intro u v; ext k; have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl <;>
        simp only [Pi.neg_apply, cross3_apply_0, cross3_apply_1, cross3_apply_2] <;> ring
    rw [hneg, cross3_plane_chord]
    congr 1
    exact det3_sub_shift_neg (Y 0) (Y 1) (Y 4) (Y 6)
  · rw [planeN_swap_base_2 Y 0 4 1, planeN_swap_base_2 Y 0 4 3]
    have hneg : ∀ u v : Fin 3 → ℝ, cross3 (-u) (-v) = cross3 u v := by
      intro u v; ext k; have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl <;>
        simp only [Pi.neg_apply, cross3_apply_0, cross3_apply_1, cross3_apply_2] <;> ring
    rw [hneg, cross3_plane_chord]
    congr 1
    exact det3_sub_shift_neg (Y 0) (Y 1) (Y 3) (Y 4)

/-- `-r₆₄` (cycle `0,4,3,2,5`):
`rho = N 0 4 6 × N 3 4 6 = (-vol(0,3,4,6)) • (Y 4 - Y 6)`,
`sigma = N 2 5 0 × N 2 5 3 = (s / t) * vol(0,2,3,4) • (Y 5 - Y 2)`. -/
theorem row_neg_r64 {s t : ℝ} (ht : t ≠ 0)
    (hcopl : Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0)) :
    (cross3 (planeN Y 0 4 6) (planeN Y 3 4 6) =
      (-vol Y 0 3 4 6) • (Y 4 - Y 6)) ∧
    (cross3 (planeN Y 2 5 0) (planeN Y 2 5 3) =
      ((s / t) * vol Y 0 2 3 4) • (Y 5 - Y 2)) := by
  refine ⟨(row_z4z6_B Y).2, ?_⟩
  rw [show cross3 (planeN Y 2 5 0) (planeN Y 2 5 3) =
      Farkas3D.det3 (Y 5 - Y 2) (Y 0 - Y 2) (Y 3 - Y 2) • (Y 5 - Y 2) from
    cross3_plane_chord (Y 5 - Y 2) (Y 0 - Y 2) (Y 3 - Y 2)]
  congr 1
  have ht5 : t • (Y 5 - Y 2) =
      (Y 3 - Y 2) - s • (Y 4 - Y 2) + (s + t - 1) • (Y 0 - Y 2) := by
    ext k; have := congrFun hcopl k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    have h3 : Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := by linarith
    rw [h3]; ring
  have hdet : t * Farkas3D.det3 (Y 5 - Y 2) (Y 0 - Y 2) (Y 3 - Y 2) =
      s * vol Y 0 2 3 4 := by
    have h1 : t * Farkas3D.det3 (Y 5 - Y 2) (Y 0 - Y 2) (Y 3 - Y 2) =
        Farkas3D.det3 (t • (Y 5 - Y 2)) (Y 0 - Y 2) (Y 3 - Y 2) := by
      simp only [Farkas3D.det3_eq, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, ht5]
    simp only [vol, Farkas3D.det3_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [div_mul_eq_mul_div, eq_div_iff ht, mul_comm _ t, hdet]

/-- `z₄ - z₀` (cycle `0,4,6,2,3,5`):
`rho = N 2 3 0 × N 2 3 1 = vol(0,1,2,3) • (Y 3 - Y 2)`,
while on chord `Y 4 - Y 0`: `N 0 4 6 × N 0 4 5 = ((1 / t) * vol(0,3,4,6)) • (Y 4 - Y 0)`
(factor `1 / t`, NOT `s / t`!), and on chord `Y 5 - Y 0`:
`N 0 5 3 × N 0 5 6 = ((s / t) * vol(0,3,4,6)) • (Y 5 - Y 0)`. -/
theorem row_z4z0 {s t : ℝ} (ht : t ≠ 0)
    (hcopl : Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0)) :
    (cross3 (planeN Y 2 3 0) (planeN Y 2 3 1) =
      vol Y 0 1 2 3 • (Y 3 - Y 2)) ∧
    (cross3 (planeN Y 0 4 6) (planeN Y 0 4 5) =
      ((1 / t) * vol Y 0 3 4 6) • (Y 4 - Y 0)) ∧
    (cross3 (planeN Y 0 5 3) (planeN Y 0 5 6) =
      ((s / t) * vol Y 0 3 4 6) • (Y 5 - Y 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show cross3 (planeN Y 2 3 0) (planeN Y 2 3 1) =
        Farkas3D.det3 (Y 3 - Y 2) (Y 0 - Y 2) (Y 1 - Y 2) • (Y 3 - Y 2) from
      cross3_plane_chord (Y 3 - Y 2) (Y 0 - Y 2) (Y 1 - Y 2)]
    congr 1
    simp only [vol, Farkas3D.det3_eq, Pi.sub_apply]; ring
  · rw [show cross3 (planeN Y 0 4 6) (planeN Y 0 4 5) =
        Farkas3D.det3 (Y 4 - Y 0) (Y 6 - Y 0) (Y 5 - Y 0) • (Y 4 - Y 0) from
      cross3_plane_chord (Y 4 - Y 0) (Y 6 - Y 0) (Y 5 - Y 0)]
    congr 1
    have ht5 : t • (Y 5 - Y 0) = (Y 3 - Y 0) - s • (Y 4 - Y 0) := by
      ext k; have := congrFun hcopl k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linarith
    have hdet : t * Farkas3D.det3 (Y 4 - Y 0) (Y 6 - Y 0) (Y 5 - Y 0) =
        vol Y 0 3 4 6 := by
      have h1 : t * Farkas3D.det3 (Y 4 - Y 0) (Y 6 - Y 0) (Y 5 - Y 0) =
          Farkas3D.det3 (Y 4 - Y 0) (Y 6 - Y 0) (t • (Y 5 - Y 0)) := by
        simp only [Farkas3D.det3_eq, Pi.smul_apply, smul_eq_mul]; ring
      rw [h1, ht5]
      simp only [vol, Farkas3D.det3_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    field_simp [ht]; rw [mul_comm _ t, hdet]
  · rw [show cross3 (planeN Y 0 5 3) (planeN Y 0 5 6) =
        Farkas3D.det3 (Y 5 - Y 0) (Y 3 - Y 0) (Y 6 - Y 0) • (Y 5 - Y 0) from
      cross3_plane_chord (Y 5 - Y 0) (Y 3 - Y 0) (Y 6 - Y 0)]
    congr 1
    have ht5 : t • (Y 5 - Y 0) = (Y 3 - Y 0) - s • (Y 4 - Y 0) := by
      ext k; have := congrFun hcopl k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linarith
    have hdet : t * Farkas3D.det3 (Y 5 - Y 0) (Y 3 - Y 0) (Y 6 - Y 0) =
        s * vol Y 0 3 4 6 := by
      have h1 : t * Farkas3D.det3 (Y 5 - Y 0) (Y 3 - Y 0) (Y 6 - Y 0) =
          Farkas3D.det3 (t • (Y 5 - Y 0)) (Y 3 - Y 0) (Y 6 - Y 0) := by
        simp only [Farkas3D.det3_eq, Pi.smul_apply, smul_eq_mul]; ring
      rw [h1, ht5]
      simp only [vol, Farkas3D.det3_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [div_mul_eq_mul_div, eq_div_iff ht, mul_comm _ t, hdet]

/-! ### 3. `pivC` / `pairG` Corollaries (`Type24CoverOB1`) -/

/-- For symmetric `G`, `pairG G (pivC (a • u) (b • v)) = -(a * b) * (u ⬝ᵥ (G *ᵥ v))`. -/
theorem pairG_pivC_smul {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    (a b : ℝ) (u v : Fin 3 → ℝ) :
    pairG G (pivC (a • u) (b • v)) = -(a * b) * (u ⬝ᵥ (G *ᵥ v)) := by
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  simp only [pairG, pivC, Fin.sum_univ_three, Matrix.mulVec, dotProduct_fin3,
    Pi.smul_apply, smul_eq_mul, hG10, hG20, hG21]
  ring

/-- `z₄ - z₆` row B `pairG` corollary:
`pairG G (pivC (N 2 3 5 × N 2 3 6) (N 0 4 6 × N 3 4 6)) = (vol(2,3,5,6) * vol(0,3,4,6)) * ((Y 3 - Y 2) ⬝ᵥ (G *ᵥ (Y 4 - Y 6)))`. -/
theorem pairG_pivC_z4z6_B {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    pairG G (pivC (cross3 (planeN Y 2 3 5) (planeN Y 2 3 6))
        (cross3 (planeN Y 0 4 6) (planeN Y 3 4 6))) =
      (vol Y 2 3 5 6 * vol Y 0 3 4 6) *
        ((Y 3 - Y 2) ⬝ᵥ (G *ᵥ (Y 4 - Y 6))) := by
  rw [(row_z4z6_B Y).1, (row_z4z6_B Y).2, pairG_pivC_smul hG]
  ring

end CycleIdentities

/-! ### 4. Counterexample to `(s / t)` in `z₄ - z₀` and Satisfiability Example -/

/-- Concrete rational configuration `Y : Fin 7 → (Fin 3 → ℝ)` with
`Y 0 = e₀`, `Y 1 = 0`, `Y 2 = e₁`, `Y 6 = e₂`, `Y 4 = ![2, 1, 0]`,
`Y 3 = ![3, 2, 1/2]`, `Y 5 = ![1, 0, 1/2]` (`s = 2`, `t = 1`):
1. `Y 3 - Y 0 = 2 • (Y 4 - Y 0) + 1 • (Y 5 - Y 0)`,
2. All 6 volumes (`vol(2,3,5,6)`, `vol(0,3,4,6)`, `vol(0,2,3,4)`, `vol(0,1,4,6)`, `vol(0,1,3,4)`, `vol(0,1,2,3)`) are nonzero,
3. Counterexample to `(s / t)` on `Y 4 - Y 0` in `z₄ - z₀`:
   `N 0 4 6 × N 0 4 5 ≠ ((2 / 1) * vol(0,3,4,6)) • (Y 4 - Y 0)`. -/
theorem chord_volume_satisfiability_and_z4z0_counterexample :
    let Y : Fin 7 → (Fin 3 → ℝ) :=
      ![ ![1, 0, 0],
         ![0, 0, 0],
         ![0, 1, 0],
         ![3, 2, 1/2],
         ![2, 1, 0],
         ![1, 0, 1/2],
         ![0, 0, 1] ]
    (Y 3 - Y 0 = (2 : ℝ) • (Y 4 - Y 0) + (1 : ℝ) • (Y 5 - Y 0)) ∧
    vol Y 2 3 5 6 ≠ 0 ∧
    vol Y 0 3 4 6 ≠ 0 ∧
    vol Y 0 2 3 4 ≠ 0 ∧
    vol Y 0 1 4 6 ≠ 0 ∧
    vol Y 0 1 3 4 ≠ 0 ∧
    vol Y 0 1 2 3 ≠ 0 ∧
    cross3 (planeN Y 0 4 6) (planeN Y 0 4 5) ≠
      (((2 : ℝ) / 1) * vol Y 0 3 4 6) • (Y 4 - Y 0) := by
  intro Y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext k; fin_cases k <;>
      simp [Y, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · simp [vol, Y, Farkas3D.det3_eq]; norm_num
  · simp [vol, Y, Farkas3D.det3_eq]; norm_num
  · simp [vol, Y, Farkas3D.det3_eq]; norm_num
  · simp [vol, Y, Farkas3D.det3_eq]
  · simp [vol, Y, Farkas3D.det3_eq]
  · simp [vol, Y, Farkas3D.det3_eq]
  · intro h
    have h0 := congrFun h 0
    simp [planeN, vol, Y, Farkas3D.det3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2] at h0
    norm_num at h0

end Minimality.ChordVolume

#print axioms Minimality.ChordVolume.cross3_plane_chord
#print axioms Minimality.ChordVolume.row_z4z6_B
#print axioms Minimality.ChordVolume.row_z4z6_A
#print axioms Minimality.ChordVolume.row_m40
#print axioms Minimality.ChordVolume.row_neg_r64
#print axioms Minimality.ChordVolume.row_z4z0
#print axioms Minimality.ChordVolume.pairG_pivC_smul
#print axioms Minimality.ChordVolume.pairG_pivC_z4z6_B
#print axioms Minimality.ChordVolume.chord_volume_satisfiability_and_z4z0_counterexample
