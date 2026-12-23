module

public import MinimalityExtra

/-!
# The chirotope does not determine the silhouette: proof

The witness was found by a small exhaustive search over integer points (checked afterwards by an independent exact computation).
The sign equalities are checked by brute force over all index quadruples in `Fin 5`, in integer
arithmetic.
-/

@[expose] public section

namespace MinimalityExtra

open Matrix

/-- Integer witness configuration `x` (five points in `ℝ³`). -/
def chiWitnessXInt : Fin 5 → Fin 3 → ℤ :=
  ![![1, 0, 1], ![1, -2, -2], ![0, 1, 0], ![1, -1, 0], ![-2, 0, 2]]

/-- Integer witness configuration `y`, with the same chirotope as `x`. -/
def chiWitnessYInt : Fin 5 → Fin 3 → ℤ :=
  ![![0, -1, -1], ![0, -1, 2], ![-1, 0, 0], ![2, 0, 1], ![-1, 2, 0]]

/-- The witness `x` with real coordinates. -/
def chiWitnessX : Fin 5 → Fin 3 → ℝ := fun i c => (chiWitnessXInt i c : ℝ)

/-- The witness `y` with real coordinates. -/
def chiWitnessY : Fin 5 → Fin 3 → ℝ := fun i c => (chiWitnessYInt i c : ℝ)

/-- The determinant of the points `j`, `k`, `l` of `z` relative to the point `i`, over `ℤ`. -/
def chiDet (z : Fin 5 → Fin 3 → ℤ) (i j k l : Fin 5) : ℤ :=
  let a := z j - z i
  let b := z k - z i
  let c := z l - z i
  (a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 +
    (a 0 * b 1 - a 1 * b 0) * c 2

theorem tripleProduct_intCast (z : Fin 5 → Fin 3 → ℤ) (x : Fin 5 → Fin 3 → ℝ)
    (h : ∀ i c, x i c = (z i c : ℝ)) (i j k l : Fin 5) :
    tripleProduct (x j - x i) (x k - x i) (x l - x i) = (chiDet z i j k l : ℝ) := by
  simp [tripleProduct, chiDet, h]

/-- Two reals with the same positivity and the same negativity have the same sign. -/
theorem sign_eq_of_iff_pos_neg {a b : ℝ} (h1 : 0 < a ↔ 0 < b) (h2 : a < 0 ↔ b < 0) :
    SignType.sign a = SignType.sign b := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hb : b < 0 := h2.1 ha
    rw [sign_neg ha, sign_neg hb]
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · have := h2.2 hb
      linarith
    · simp [ha, hb]
    · have := h1.2 hb
      linarith
  · have hb : 0 < b := h1.1 ha
    rw [sign_pos ha, sign_pos hb]

theorem chiWitnessXInt_generic : ∀ i j k l : Fin 5, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
    k ≠ l → chiDet chiWitnessXInt i j k l ≠ 0 := by
  decide +kernel

theorem chiWitnessYInt_generic : ∀ i j k l : Fin 5, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
    k ≠ l → chiDet chiWitnessYInt i j k l ≠ 0 := by
  decide +kernel

theorem chiWitnessX_generic : ChirotopeGeneric chiWitnessX := by
  intro i j k l hij hik hil hjk hjl hkl
  rw [tripleProduct_intCast chiWitnessXInt chiWitnessX (fun _ _ => rfl)]
  exact_mod_cast chiWitnessXInt_generic i j k l hij hik hil hjk hjl hkl

theorem chiWitnessY_generic : ChirotopeGeneric chiWitnessY := by
  intro i j k l hij hik hil hjk hjl hkl
  rw [tripleProduct_intCast chiWitnessYInt chiWitnessY (fun _ _ => rfl)]
  exact_mod_cast chiWitnessYInt_generic i j k l hij hik hil hjk hjl hkl

theorem chiWitnessInt_same : ∀ i j k l : Fin 5,
    (0 < chiDet chiWitnessXInt i j k l ↔ 0 < chiDet chiWitnessYInt i j k l) ∧
      (chiDet chiWitnessXInt i j k l < 0 ↔ chiDet chiWitnessYInt i j k l < 0) := by
  decide +kernel

theorem chiWitness_same : SameChirotope chiWitnessX chiWitnessY := by
  intro i j k l
  rw [tripleProduct_intCast chiWitnessXInt chiWitnessX (fun _ _ => rfl),
    tripleProduct_intCast chiWitnessYInt chiWitnessY (fun _ _ => rfl)]
  apply sign_eq_of_iff_pos_neg
  · exact_mod_cast (chiWitnessInt_same i j k l).1
  · exact_mod_cast (chiWitnessInt_same i j k l).2

/-- The chirotope does not determine the silhouette (see the statement in `MinimalityExtra.lean`). -/
theorem chirotopeDoesNotDetermineSilhouette : ChirotopeDoesNotDetermineSilhouette := by
  refine ⟨chiWitnessX, chiWitnessY, chiWitnessX_generic, chiWitnessY_generic, chiWitness_same,
    0, 2, by decide, by decide, by decide, ?_, ?_⟩
  · intro m hm0 hm2 hm4
    fin_cases m
    all_goals first
      | exact absurd rfl hm0 | exact absurd rfl hm2 | exact absurd rfl hm4
      | norm_num [tripleProduct, chiWitnessX, chiWitnessXInt]
  · intro h
    have := h 1 (by decide) (by decide) (by decide)
    norm_num [tripleProduct, chiWitnessY, chiWitnessYInt] at this

end MinimalityExtra
