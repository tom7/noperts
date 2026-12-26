module

public import Cayley
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# The distance of a pose from the trivial poses

`SqNormLe κ M` says that the matrix `M` stretches every vector by at most `√κ`. In contrast to a bound for the entries,
this does not change if `M` is multiplied by orthogonal matrices, so it survives all symmetry reductions. A bound for
the entries follows at the end (`SqNormLe.abs_entry_lt`).

`NearTrivial V κ Ri Ro` says that the inner rotation `Ri` is this close to a trivial pose over the outer rotation
`Ro`: first a linear symmetry `g` of the point set `V`, then `Ro`, and then, if `g` is a reflection, the
reflection in the screen plane, which does not change shadows.
-/

namespace Noperts

open Matrix

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-- `M` stretches every vector by at most the factor `√κ`. -/
def SqNormLe (κ : ℝ) (M : Mat3) : Prop :=
  ∀ v : Fin 3 → ℝ, (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ κ * (v ⬝ᵥ v)

theorem dotProduct_mulVec_orthogonal {A : Mat3} (hA : A ∈ orthogonalGroup (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ v := by
  have h : Aᵀ * A = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hA
  rw [dotProduct_mulVec, vecMul_mulVec, h, vecMul_one]

/-- Orthogonal matrices on both sides change nothing. -/
theorem SqNormLe.mul_mul {κ : ℝ} {M : Mat3} (h : SqNormLe κ M) {A B : Mat3}
    (hA : A ∈ orthogonalGroup (Fin 3) ℝ) (hB : B ∈ orthogonalGroup (Fin 3) ℝ) : SqNormLe κ (A * M * B) := by
  intro v
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec_orthogonal hA, ← dotProduct_mulVec_orthogonal hB v]
  exact h _

theorem SqNormLe.abs_entry_lt {κ ε : ℝ} {M : Mat3} (h : SqNormLe κ M) (hε : 0 ≤ ε) (hκ : κ < ε ^ 2)
    (i j : Fin 3) : |M i j| < ε := by
  have hj := h (Pi.single j 1)
  have h1 : (Pi.single j 1 : Fin 3 → ℝ) ⬝ᵥ Pi.single j 1 = 1 := by simp
  rw [h1, mul_one, mulVec_single_one] at hj
  have h2 : M i j ^ 2 ≤ M.col j ⬝ᵥ M.col j := by
    have := Finset.single_le_sum (f := fun k => M k j * M k j) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ i)
    simpa [dotProduct, sq] using this
  exact abs_lt_of_sq_lt_sq (by linarith) hε

/-- A rotation with the Cayley vector `w` moves a unit vector by at most `2 |w| / √(1 + |w|²)`. (The angle of the
rotation is `2 arctan |w|`, and this is the chord.) -/
theorem sqNormLe_cayley_sub_one {x y z ρ κ : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 ≤ ρ) (hκ : 4 * ρ ≤ κ * (1 + ρ)) :
    SqNormLe κ (cayleyMatrix x y z - 1) := by
  intro v
  have hd := cayleyDenom_pos x y z
  have hdne := hd.ne'
  have hκ' : 4 * (x ^ 2 + y ^ 2 + z ^ 2) ≤ κ * cayleyDenom x y z := by
    unfold cayleyDenom at *
    rcases le_total κ 4 with h4 | h4
    · nlinarith
    · nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have key : ((cayleyMatrix x y z - 1) *ᵥ v) ⬝ᵥ ((cayleyMatrix x y z - 1) *ᵥ v) * cayleyDenom x y z =
      4 * ((y * v 2 - z * v 1) ^ 2 + (z * v 0 - x * v 2) ^ 2 + (x * v 1 - y * v 0) ^ 2) := by
    simp [cayleyMatrix, mulVec, dotProduct, Fin.sum_univ_three]
    field_simp
    unfold cayleyDenom
    ring
  have hlag : (y * v 2 - z * v 1) ^ 2 + (z * v 0 - x * v 2) ^ 2 + (x * v 1 - y * v 0) ^ 2 ≤
      (x ^ 2 + y ^ 2 + z ^ 2) * (v ⬝ᵥ v) := by
    simp only [dotProduct, Fin.sum_univ_three]
    linarith only [sq_nonneg (x * v 0 + y * v 1 + z * v 2)]
  have hv : 0 ≤ v ⬝ᵥ v := by
    simp only [dotProduct, Fin.sum_univ_three]
    linarith only [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  refine le_of_mul_le_mul_right ?_ hd
  rw [key]
  linarith only [hlag, mul_le_mul_of_nonneg_right hκ' hv]

/-! ### Symmetries -/

/-- `g` is an orthogonal matrix that maps the point set `V` into itself. -/
def IsLinearSymmetry (V : Set (EuclideanSpace ℝ (Fin 3))) (g : Mat3) : Prop :=
  g ∈ orthogonalGroup (Fin 3) ℝ ∧ Set.MapsTo g.toEuclideanLin V V

theorem IsLinearSymmetry.one (V : Set (EuclideanSpace ℝ (Fin 3))) : IsLinearSymmetry V 1 :=
  ⟨one_mem _, fun x hx => by simpa using hx⟩

theorem IsLinearSymmetry.mul {V : Set (EuclideanSpace ℝ (Fin 3))} {g h : Mat3} (hg : IsLinearSymmetry V g)
    (hh : IsLinearSymmetry V h) : IsLinearSymmetry V (g * h) := by
  refine ⟨mul_mem hg.1 hh.1, fun x hx => ?_⟩
  have : (g * h).toEuclideanLin x = g.toEuclideanLin (h.toEuclideanLin x) := by
    simp [toLpLin_apply, mulVec_mulVec]
  rw [this]
  exact hg.2 (hh.2 hx)

/-- The reflection in the screen plane, if `s = -1`; the identity, if `s = 1`. -/
def screenSign (s : ℝ) : Mat3 := diagonal ![1, 1, s]

theorem screenSign_one : screenSign 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [screenSign]

/-- `Ri` is close to a trivial pose over `Ro`. -/
def NearTrivial (V : Set (EuclideanSpace ℝ (Fin 3))) (κ : ℝ) (Ri Ro : Mat3) : Prop :=
  ∃ g, IsLinearSymmetry V g ∧ SqNormLe κ (Ri - screenSign g.det * Ro * g)

/-- `Ri = Ro R` with a small rotation `R` is close to the trivial pose `Ro`. -/
theorem nearTrivial_mul {V : Set (EuclideanSpace ℝ (Fin 3))} {κ : ℝ} {R Ro : Mat3}
    (hRo : Ro ∈ orthogonalGroup (Fin 3) ℝ) (h : SqNormLe κ (R - 1)) : NearTrivial V κ (Ro * R) Ro := by
  refine ⟨1, .one V, ?_⟩
  have := h.mul_mul hRo (one_mem _)
  have e : Ro * R - screenSign (1 : Mat3).det * Ro * 1 = Ro * (R - 1) * 1 := by
    simp [screenSign_one, Matrix.mul_sub]
  rwa [e]

/-- If the inner copy is first turned by the symmetry `B` of determinant 1, a pose near a trivial one comes from a
pose near a trivial one. (`B'` is the inverse of `B`.) -/
theorem NearTrivial.of_right {V : Set (EuclideanSpace ℝ (Fin 3))} {κ : ℝ} {Ri Ro B B' : Mat3}
    (h : NearTrivial V κ (Ri * B) Ro) (hB' : IsLinearSymmetry V B') (hBB : B * B' = 1) (hdet : B'.det = 1) :
    NearTrivial V κ Ri Ro := by
  obtain ⟨g, hg, hn⟩ := h
  refine ⟨g * B', hg.mul hB', ?_⟩
  have := hn.mul_mul (one_mem _) hB'.1
  have e : Ri - screenSign (g * B').det * Ro * (g * B') = 1 * (Ri * B - screenSign g.det * Ro * g) * B' := by
    rw [det_mul, hdet, mul_one, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_assoc Ri, hBB, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rwa [e]

/-- The same if both copies are turned by `B`. -/
theorem NearTrivial.of_both_right {V : Set (EuclideanSpace ℝ (Fin 3))} {κ : ℝ} {Ri Ro B B' : Mat3}
    (h : NearTrivial V κ (Ri * B) (Ro * B)) (hB : IsLinearSymmetry V B) (hB' : IsLinearSymmetry V B')
    (hBB : B * B' = 1) : NearTrivial V κ Ri Ro := by
  obtain ⟨g, hg, hn⟩ := h
  have hd : B.det * B'.det = 1 := by rw [← det_mul, hBB, det_one]
  refine ⟨B * g * B', (hB.mul hg).mul hB', ?_⟩
  have := hn.mul_mul (one_mem _) hB'.1
  have e : Ri - screenSign (B * g * B').det * Ro * (B * g * B') =
      1 * (Ri * B - screenSign g.det * (Ro * B) * g) * B' := by
    rw [det_mul, det_mul, show B.det * g.det * B'.det = g.det by linear_combination g.det * hd,
      Matrix.one_mul, Matrix.sub_mul, Matrix.mul_assoc Ri, hBB, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rwa [e]

/-- The same if both copies are turned, after the projection, by `A`, which keeps the screen plane. (`A'` is the
inverse of `A`.) -/
theorem NearTrivial.of_left {V : Set (EuclideanSpace ℝ (Fin 3))} {κ : ℝ} {Ri Ro A A' : Mat3}
    (h : NearTrivial V κ (A * Ri) (A * Ro)) (hA' : A' ∈ orthogonalGroup (Fin 3) ℝ) (hAA : A' * A = 1)
    (hcomm : ∀ s, screenSign s * A = A * screenSign s) : NearTrivial V κ Ri Ro := by
  obtain ⟨g, hg, hn⟩ := h
  refine ⟨g, hg, ?_⟩
  have := hn.mul_mul hA' (one_mem _)
  have e : Ri - screenSign g.det * Ro * g = A' * (A * Ri - screenSign g.det * (A * Ro) * g) * 1 := by
    rw [Matrix.mul_one, Matrix.mul_sub, ← Matrix.mul_assoc A' A, hAA, Matrix.one_mul,
      ← Matrix.mul_assoc (screenSign _) A, hcomm]
    simp only [← Matrix.mul_assoc]
    rw [hAA, Matrix.one_mul]
  rwa [e]

/-- The mirror step: Let `σ` be a reflection symmetry (`σ σ = 1`, determinant `-1`), and `D` the reflection in the
screen plane. If `D Ri σ` is near a trivial pose, then so is `Ri`. -/
theorem NearTrivial.of_mirror {V : Set (EuclideanSpace ℝ (Fin 3))} {κ : ℝ} {Ri Ro σ : Mat3}
    (h : NearTrivial V κ (screenSign (-1) * Ri * σ) Ro) (hσ : IsLinearSymmetry V σ) (hσσ : σ * σ = 1)
    (hdet : σ.det = -1) : NearTrivial V κ Ri Ro := by
  obtain ⟨g, hg, hn⟩ := h
  have hDO : screenSign (-1) ∈ orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [screenSign]
  have hDD : screenSign (-1) * screenSign (-1) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [screenSign]
  have hDs : ∀ s, screenSign (-s) = screenSign (-1) * screenSign s := by
    intro s
    simp only [screenSign, diagonal_mul_diagonal]
    congr 1
    ext i; fin_cases i <;> simp
  refine ⟨g * σ, hg.mul hσ, ?_⟩
  have := hn.mul_mul hDO hσ.1
  have e : Ri - screenSign (g * σ).det * Ro * (g * σ) =
      screenSign (-1) * (screenSign (-1) * Ri * σ - screenSign g.det * Ro * g) * σ := by
    rw [det_mul, hdet, mul_neg_one, hDs, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hDD, Matrix.one_mul, Matrix.mul_assoc, hσσ, Matrix.mul_one]
    · simp only [Matrix.mul_assoc]
  rwa [e]

end Noperts
