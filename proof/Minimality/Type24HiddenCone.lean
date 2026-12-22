module

public import Minimality.M4Type24
public import Minimality.HiddenCapFree
public import Minimality.Type24SAT.K24.CornerOB1

/-!
# Type 24: the hidden-cap cone at vertex `1`

For `F : S0xFac 9 s0x_S24 x` the corner frame at vertex `1` is `e_a = x 0 - x 1`, `e_b = x 2 - x 1`,
`e_c = x 6 - x 1`.  At a view `u = ca e_a + cb e_b + cc e_c` (`ca, cb, cc > 0`) vertex `1` is hidden
by the other six (`hiddenAt24_of_cone`), freedom of the six gives freedom of all seven
(`freeAt24_of_cone`), every positive covector `(ζ0, ζ1, ζ2) = (⟪e_a,u⟫, ⟪e_b,u⟫, ⟪e_c,u⟫)` is
realised by such a `u` under `OB1` (`cone24_of_zeta`), the depths are then metric free
(`depth24_metric_free`), and the three facets through `1` face back (`back24_of_cone`, converse
`cone24_of_back`).  Instances of `hiddenAt_of_cone`, `freeAt_insert_of_cone`, `pos_of_gram_solve`.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT

namespace Minimality.T24.HC

/-- The cone view `ca e_a + cb e_b + cc e_c` at vertex `1`. -/
noncomputable def capView (x : Fin 7 → ℝ³) (ca cb cc : ℝ) : ℝ³ :=
  ca • (x 0 - x 1) + cb • (x 2 - x 1) + cc • (x 6 - x 1)

theorem det3_e026_ne {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 := by
  have hne := (Minimality.T24.M4.type24OfFac F).det_ne
  have heq : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = det24 x := by
    simp only [det24, vol3, det3_expand]; ring
  rwa [heq]

theorem li_of_det3 (a b c : ℝ³) (h : det3 a b c ≠ 0) : LinearIndependent ℝ ![a, b, c] := by
  have h1 : Matrix.det (Matrix.of ![a, b, c]) ≠ 0 := by
    rw [Matrix.det_fin_three]
    intro h0; apply h
    simp only [det3_expand]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
    linarith
  have h2 := (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of ![a, b, c])).2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h1))
  have e := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  have h3 := h2.map' (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
    (LinearMap.ker_eq_bot.2 (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.injective)
  convert h3 using 1
  ext i : 1
  fin_cases i <;> rfl

theorem li24 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    LinearIndependent ℝ ![x 0 - x 1, x 2 - x 1, x 6 - x 1] :=
  li_of_det3 _ _ _ (det3_e026_ne F)

theorem inner_cross_right (b c d : ℝ³) : ⟪d, cross b c⟫ = det3 b c d := by
  rw [real_inner_comm]; rfl

theorem det3_cyc (a b c : ℝ³) : det3 b c a = det3 a b c := by
  simp only [det3_expand]; ring

theorem gram_pos (a b c : ℝ³) (h : LinearIndependent ℝ ![a, b, c]) (x y z : ℝ)
    (hxyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < ⟪a, a⟫ * x ^ 2 + ⟪b, b⟫ * y ^ 2 + ⟪c, c⟫ * z ^ 2 +
      2 * (⟪a, b⟫ * x * y + ⟪a, c⟫ * x * z + ⟪b, c⟫ * y * z) := by
  have hw : x • a + y • b + z • c ≠ 0 := by
    intro h0
    have := Fintype.linearIndependent_iff.1 h ![x, y, z]
      (by simpa [Fin.sum_univ_three] using h0)
    rcases hxyz with h1 | h1 | h1
    · exact h1 (by simpa using this 0)
    · exact h1 (by simpa using this 1)
    · exact h1 (by simpa using this 2)
  have := real_inner_self_pos.2 hw
  have e : ⟪x • a + y • b + z • c, x • a + y • b + z • c⟫ =
      ⟪a, a⟫ * x ^ 2 + ⟪b, b⟫ * y ^ 2 + ⟪c, c⟫ * z ^ 2 +
      2 * (⟪a, b⟫ * x * y + ⟪a, c⟫ * x * z + ⟪b, c⟫ * y * z) := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm a b, real_inner_comm a c, real_inner_comm b c]
    ring
  linarith

/-- The inner products of the three facets through vertex `1` with the frame edges
(`012` contains `a, b`; `016` contains `a, c`; `126` contains `b, c`). -/
theorem facet_back_vals {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    (⟪F.N 0, x 0 - x 1⟫ = 0 ∧ ⟪F.N 0, x 2 - x 1⟫ = 0 ∧ ⟪F.N 0, x 6 - x 1⟫ < 0) ∧
    (⟪F.N 1, x 0 - x 1⟫ = 0 ∧ ⟪F.N 1, x 6 - x 1⟫ = 0 ∧ ⟪F.N 1, x 2 - x 1⟫ < 0) ∧
    (⟪F.N 5, x 2 - x 1⟫ = 0 ∧ ⟪F.N 5, x 6 - x 1⟫ = 0 ∧ ⟪F.N 5, x 0 - x 1⟫ < 0) := by
  have z : ∀ (t : Fin 9) (i : Fin 7), i ∈ s0x_S24 t → F.f t (x i) = 0 := fun t i h => F.zero t i h
  have n : ∀ (t : Fin 9) (i : Fin 7), i ∉ s0x_S24 t → F.f t (x i) < 0 := fun t i h => F.neg t i h
  simp only [F.inner_sub]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [z 0 0 (by decide), z 0 1 (by decide)]; simp
  · rw [z 0 2 (by decide), z 0 1 (by decide)]; simp
  · rw [z 0 1 (by decide)]; simpa using n 0 6 (by decide)
  · rw [z 1 0 (by decide), z 1 1 (by decide)]; simp
  · rw [z 1 6 (by decide), z 1 1 (by decide)]; simp
  · rw [z 1 1 (by decide)]; simpa using n 1 2 (by decide)
  · rw [z 5 2 (by decide), z 5 1 (by decide)]; simp
  · rw [z 5 6 (by decide), z 5 1 (by decide)]; simp
  · rw [z 5 1 (by decide)]; simpa using n 5 0 (by decide)

end Minimality.T24.HC
