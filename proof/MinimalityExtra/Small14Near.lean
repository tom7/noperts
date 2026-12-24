module

public import MinimalityExtra.Small14Views
public import MinimalityExtra.Small14RigidViews
public import MinimalityExtra.WideRigid

/-!
# A solid with 14 vertices that has no passage near the trivial poses, with an explicit radius

`small14` has 14 vertices with integer coordinates below 100 and 24 triangular faces. It is rigid to first order at every view
(`rigid_small14`). `small14_near`: if one shadow fits into another, even with contact, and the relative rotation has an angle
`θ` with `tan (θ / 2) ≤ 1 / 64` (that is, up to 1.79 degrees), then the two copies have the same orientation.
-/

@[expose] public section

namespace MinimalityExtra
open Matrix Noperts
open scoped RealInnerProductSpace

/-- The vertices of the solid. -/
noncomputable def small14 : Fin 14 → ℝ³ :=
  ![!₂[-14, 49, -83], !₂[36, -84, 0], !₂[39, 47, 68], !₂[-55, -5, 25], !₂[70, 15, -52], !₂[65, 70, 30], !₂[8, 1, -86], !₂[-7, -39, -65],
    !₂[2, 77, 38], !₂[-14, 10, 64], !₂[73, -2, 16], !₂[-81, 25, -53], !₂[4, -99, 16], !₂[67, -19, -72]]

namespace Small14

theorem scaled : NearCover.Scaled small14 1 pts := by
  refine ⟨one_pos, rfl, fun i => ?_⟩
  fin_cases i <;> simp [small14, pts]

theorem scaled_wide : WideCover.Scaled small14 1 Small14Rigid.pts := by
  refine ⟨⟨rfl, le_rfl, one_pos⟩, fun i => ?_, fun i hi => ?_⟩
  · fin_cases i <;> simp [small14, Small14Rigid.pts]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show Small14Rigid.pts.length ≤ i from hi)]
    rfl

/-- The origin is a convex combination of four vertices. -/
theorem zero_mem : (0 : ℝ³) ∈ convexHull ℝ (Set.range small14) := by
  have h := (convex_convexHull ℝ (Set.range small14)).sum_mem (t := (Finset.univ : Finset (Fin 4)))
    (w := ![777 / 2000, 368 / 2000, 545 / 2000, 310 / 2000]) (z := fun k => small14 (![3, 5, 7, 10] k))
    (by intro k _; fin_cases k <;> norm_num) (by simp [Fin.sum_univ_four]; norm_num)
    (fun k _ => subset_convexHull ℝ _ ⟨_, rfl⟩)
  convert h using 1
  ext i
  fin_cases i <;> simp [Fin.sum_univ_four, small14] <;> norm_num

end Small14

open Small14 in
/-- **The solid `small14` is rigid to first order at every view.** So it is not locally Rupert, and no solid with vertices close to its
vertices is. -/
theorem rigid_small14 : RigidToFirstOrder small14 :=
  WideCover.rigid_of_covers scaled_wide zero_mem Small14Rigid.root00 Small14Rigid.root01 Small14Rigid.root10 Small14Rigid.root11
    Small14Rigid.root20 Small14Rigid.root21

/-- **No fit near the trivial poses, with an explicit radius.** The relative rotation has the Cayley vector `(x, y, z)`. Its length is
the tangent of half the angle. -/
theorem small14_near_cayley {Ro : Matrix (Fin 3) (Fin 3) ℝ} (hRo : Ro ∈ specialOrthogonalGroup (Fin 3) ℝ) {x y z : ℝ}
    (hx : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 / 64 ^ 2) {o : EuclideanSpace ℝ (Fin 2)}
    (h : ShadowFits small14 (Ro * cayleyMatrix x y z) o Ro) : x = 0 ∧ y = 0 ∧ z = 0 :=
  NearCover.cayley_eq_zero_of_shadowFits Small14.scaled Small14.rows_ok Small14.good hRo
    (by show ((64 : ℕ) : ℝ) ^ 2 * _ ≤ 1; push_cast; linarith) h

/-- The same for two rotations: the trace of `Roᵀ Ri` is `1 + 2 cos θ`, and `12287 / 4097` belongs to `tan (θ / 2) = 1 / 64`. -/
theorem small14_near {Ri Ro : Matrix (Fin 3) (Fin 3) ℝ} (hRi : Ri ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hRo : Ro ∈ specialOrthogonalGroup (Fin 3) ℝ) (hnear : 12287 / 4097 ≤ (Roᵀ * Ri).trace) {o : EuclideanSpace ℝ (Fin 2)}
    (h : ShadowFits small14 Ri o Ro) : Ri = Ro :=
  NearCover.eq_of_shadowFits Small14.scaled Small14.rows_ok Small14.good (by decide) hRi hRo
    (by show (3 * ((64 : ℕ) : ℝ) ^ 2 - 1) / (((64 : ℕ) : ℝ) ^ 2 + 1) ≤ _; norm_num at hnear ⊢; exact hnear) h

end MinimalityExtra
