module

public import MinimalityExtra.Small10Views
public import MinimalityExtra.Small10RigidViews
public import MinimalityExtra.WideRigid
public import MinimalityExtra.NearShell

/-!
# A solid with 10 vertices that has no passage near the trivial poses, with an explicit radius

`small10` has 10 vertices with integer coordinates below 100 and 16 triangular faces. It is rigid to first order at every view
(`rigid_small10`). `small10_near`: if one shadow fits into another, even with contact, and the relative rotation has an angle
`θ` with `tan (θ / 2) ≤ 1 / 96` (that is, up to 1.19 degrees), then the two copies have the same orientation.
-/

@[expose] public section

namespace MinimalityExtra
open Matrix Noperts
open scoped RealInnerProductSpace

/-- The vertices of the solid. -/
noncomputable def small10 : Fin 10 → ℝ³ :=
  ![!₂[-70, 44, 62], !₂[45, -73, 43], !₂[9, 8, -56], !₂[53, 51, 41], !₂[-22, 69, 71], !₂[29, -24, 91],
    !₂[-34, -45, -18], !₂[-98, 3, 28], !₂[32, 76, -56], !₂[-60, -12, -27]]

namespace Small10

theorem scaled : NearCover.Scaled small10 1 pts := by
  refine ⟨one_pos, rfl, fun i => ?_⟩
  fin_cases i <;> simp [small10, pts]

theorem scaled_wide : WideCover.Scaled small10 1 Small10Rigid.pts := by
  refine ⟨⟨rfl, by norm_num, one_pos⟩, fun i => ?_, fun i hi => ?_⟩
  · fin_cases i <;> simp [small10, Small10Rigid.pts]
  · by_cases h : i < 14
    · interval_cases i <;> rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show Small10Rigid.pts.length ≤ i from not_lt.mp h)]
      rfl

/-- The origin is a convex combination of four vertices. -/
theorem zero_mem : (0 : ℝ³) ∈ convexHull ℝ (Set.range small10) := by
  have h := (convex_convexHull ℝ (Set.range small10)).sum_mem (t := (Finset.univ : Finset (Fin 4)))
    (w := ![6531 / 71060, 36537 / 71060, 20313 / 71060, 7679 / 71060]) (z := fun k => small10 (![0, 2, 5, 9] k))
    (by intro k _; fin_cases k <;> norm_num) (by simp [Fin.sum_univ_four]; norm_num)
    (fun k _ => subset_convexHull ℝ _ ⟨_, rfl⟩)
  convert h using 1
  ext i
  fin_cases i <;> simp [Fin.sum_univ_four, small10] <;> norm_num

end Small10

open Small10 in
/-- **The solid `small10` is rigid to first order at every view.** So it is not locally Rupert, and no solid with vertices close to its
vertices is. -/
theorem rigid_small10 : RigidToFirstOrder small10 :=
  WideCover.rigid_of_covers scaled_wide zero_mem Small10Rigid.root00 Small10Rigid.root01 Small10Rigid.root10 Small10Rigid.root11
    Small10Rigid.root20 Small10Rigid.root21

/-- **No fit near the trivial poses, with an explicit radius.** The relative rotation has the Cayley vector `(x, y, z)`. Its length is
the tangent of half the angle. -/
theorem small10_near_cayley {Ro : Matrix (Fin 3) (Fin 3) ℝ} (hRo : Ro ∈ specialOrthogonalGroup (Fin 3) ℝ) {x y z : ℝ}
    (hx : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 / 96 ^ 2) {o : EuclideanSpace ℝ (Fin 2)}
    (h : ShadowFits small10 (Ro * cayleyMatrix x y z) o Ro) : x = 0 ∧ y = 0 ∧ z = 0 :=
  NearCover.cayley_eq_zero_of_shadowFits Small10.scaled Small10.rows_ok Small10.good hRo
    (by show ((96 : ℕ) : ℝ) ^ 2 * _ ≤ 1; push_cast; linarith) h

/-- The same for two rotations: the trace of `Roᵀ Ri` is `1 + 2 cos θ`, and `27647 / 9217` belongs to `tan (θ / 2) = 1 / 96`. -/
theorem small10_near {Ri Ro : Matrix (Fin 3) (Fin 3) ℝ} (hRi : Ri ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hRo : Ro ∈ specialOrthogonalGroup (Fin 3) ℝ) (hnear : 27647 / 9217 ≤ (Roᵀ * Ri).trace) {o : EuclideanSpace ℝ (Fin 2)}
    (h : ShadowFits small10 Ri o Ro) : Ri = Ro :=
  NearCover.eq_of_shadowFits Small10.scaled Small10.rows_ok Small10.good (by decide) hRi hRo
    (by show (3 * ((96 : ℕ) : ℝ) ^ 2 - 1) / (((96 : ℕ) : ℝ) ^ 2 + 1) ≤ _; norm_num at hnear ⊢; exact hnear) h

/-- **A robust Nopert with 10 vertices**, given by its vertices. It is not Rupert, and neither is any solid with vertices close to these. -/
def Small10IsRobustNopert : Prop :=
  let v : Fin 10 → ℝ³ := ![!₂[-70, 44, 62], !₂[45, -73, 43], !₂[9, 8, -56], !₂[53, 51, 41], !₂[-22, 69, 71], !₂[29, -24, 91],
    !₂[-34, -45, -18], !₂[-98, 3, 28], !₂[32, 76, -56], !₂[-60, -12, -27]]
  ¬ IsRupert (Finset.univ.image v) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 10 → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsRupert (Finset.univ.image w)

/-- `small10` is a robust Nopert, if shadows fit into shadows only for relative rotations with `tan (θ / 2) ≤ 1 / 96`. -/
theorem small10IsRobustNopert_of_far (far : FitsOnlyWithin small10 96) : Small10IsRobustNopert :=
  robust_of_far_near rigid_small10 far fun _ hRi _ hRo _ hn hf => small10_near hRi hRo (by norm_num at hn ⊢; exact hn) hf

end MinimalityExtra
