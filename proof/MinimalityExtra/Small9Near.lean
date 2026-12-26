module

public import MinimalityExtra.Small9Views
public import MinimalityExtra.Small9RigidViews
public import MinimalityExtra.WideRigid
public import MinimalityExtra.NearShell
public import MinimalityExtra.RobustNopertsFrom

/-!
# A solid with 9 vertices that has no passage near the trivial poses, with an explicit radius

`small9` has 9 vertices with integer coordinates below 100 and 14 triangular faces. It is rigid to first order at every view
(`rigid_small9`). `small9_near`: if one shadow fits into another, even with contact, and the relative rotation has an angle
`θ` with `tan (θ / 2) ≤ 1 / 176` (that is, up to 0.65 degrees), then the two copies have the same orientation.

`CompactSmall9/Final.lean` shows that a shadow fits into a shadow only for such small relative rotations. So `small9` is a robust Nopert.
-/

@[expose] public section

namespace MinimalityExtra
open Matrix Noperts
open scoped RealInnerProductSpace

/-- The vertices of the solid. -/
noncomputable def small9 : Fin 9 → ℝ³ :=
  ![!₂[-47, 26, 61], !₂[-7, 22, -93], !₂[-58, 21, -78], !₂[34, -82, 19], !₂[31, 73, -14], !₂[71, -33, 3],
    !₂[7, 76, 60], !₂[74, 25, -4], !₂[-51, -30, 13]]

namespace Small9

theorem scaled : NearCover.Scaled small9 1 pts := by
  refine ⟨one_pos, rfl, fun i => ?_⟩
  fin_cases i <;> simp [small9, pts]

theorem scaled_wide : WideCover.Scaled small9 1 Small9Rigid.pts := by
  refine ⟨⟨rfl, by norm_num, one_pos⟩, fun i => ?_, fun i hi => ?_⟩
  · fin_cases i <;> simp [small9, Small9Rigid.pts]
  · by_cases h : i < 14
    · interval_cases i <;> rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show Small9Rigid.pts.length ≤ i from not_lt.mp h)]
      rfl

/-- The origin is a convex combination of four vertices. -/
theorem zero_mem : (0 : ℝ³) ∈ convexHull ℝ (Set.range small9) := by
  have h := (convex_convexHull ℝ (Set.range small9)).sum_mem (t := (Finset.univ : Finset (Fin 4)))
    (w := ![17867 / 56707, 14873 / 56707, 23725 / 56707, 242 / 56707]) (z := fun k => small9 (![0, 2, 5, 7] k))
    (by intro k _; fin_cases k <;> norm_num) (by simp [Fin.sum_univ_four]; norm_num)
    (fun k _ => subset_convexHull ℝ _ ⟨_, rfl⟩)
  convert h using 1
  ext i
  fin_cases i <;> simp [Fin.sum_univ_four, small9] <;> norm_num

end Small9

open Small9 in
/-- **The solid `small9` is rigid to first order at every view.** So it is not locally Rupert, and no solid with vertices close to its
vertices is. -/
theorem rigid_small9 : RigidToFirstOrder small9 :=
  WideCover.rigid_of_covers scaled_wide zero_mem Small9Rigid.root00 Small9Rigid.root01 Small9Rigid.root10 Small9Rigid.root11
    Small9Rigid.root20 Small9Rigid.root21

/-- **No fit near the trivial poses, with an explicit radius.** The relative rotation has the Cayley vector `(x, y, z)`. Its length is
the tangent of half the angle. -/
theorem small9_near_cayley {Ro : Matrix (Fin 3) (Fin 3) ℝ} (hRo : Ro ∈ specialOrthogonalGroup (Fin 3) ℝ) {x y z : ℝ}
    (hx : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 / 176 ^ 2) {o : EuclideanSpace ℝ (Fin 2)}
    (h : ShadowFits small9 (Ro * cayleyMatrix x y z) o Ro) : x = 0 ∧ y = 0 ∧ z = 0 :=
  NearCover.cayley_eq_zero_of_shadowFits Small9.scaled Small9.rows_ok Small9.good hRo
    (by show ((176 : ℕ) : ℝ) ^ 2 * _ ≤ 1; push_cast; linarith) h

/-- The same for two rotations: the trace of `Roᵀ Ri` is `1 + 2 cos θ`, and `92927 / 30977` belongs to `tan (θ / 2) = 1 / 176`. -/
theorem small9_near {Ri Ro : Matrix (Fin 3) (Fin 3) ℝ} (hRi : Ri ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hRo : Ro ∈ specialOrthogonalGroup (Fin 3) ℝ) (hnear : 92927 / 30977 ≤ (Roᵀ * Ri).trace) {o : EuclideanSpace ℝ (Fin 2)}
    (h : ShadowFits small9 Ri o Ro) : Ri = Ro :=
  NearCover.eq_of_shadowFits Small9.scaled Small9.rows_ok Small9.good (by decide) hRi hRo
    (by show (3 * ((176 : ℕ) : ℝ) ^ 2 - 1) / (((176 : ℕ) : ℝ) ^ 2 + 1) ≤ _; norm_num at hnear ⊢; exact hnear) h

/-- **Every point of `small9` is a vertex of the convex hull.** For each point there is a vector with entries in `{-1, 0, 1}` whose
inner product is strictly larger at this point than at all other points. -/
theorem small9_notMem_convexHull : ∀ i, small9 i ∉ convexHull ℝ (small9 '' {j | j ≠ i}) := by
  let d : Fin 9 → ℝ³ := ![!₂[0, 0, 1], !₂[0, 0, -1], !₂[-1, 0, 0], !₂[0, -1, 0], !₂[1, 1, 0], !₂[1, 0, 1], !₂[0, 1, 0],
    !₂[1, 0, 0], !₂[-1, -1, 0]]
  refine notMem_convexHull_of_separated (d := d) fun i j hj => ?_
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | (norm_num [d, small9])

/-- **A robust Nopert with 9 vertices**, given by its vertices. It is not Rupert, and neither is any solid with vertices close to these. -/
def Small9IsRobustNopert : Prop :=
  let v : Fin 9 → ℝ³ := ![!₂[-47, 26, 61], !₂[-7, 22, -93], !₂[-58, 21, -78], !₂[34, -82, 19], !₂[31, 73, -14], !₂[71, -33, 3],
    !₂[7, 76, 60], !₂[74, 25, -4], !₂[-51, -30, 13]]
  ¬ IsRupert (Finset.univ.image v) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 9 → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsRupert (Finset.univ.image w)

/-- `small9` is a robust Nopert, if shadows fit into shadows only for relative rotations with `tan (θ / 2) ≤ 1 / 176`. -/
theorem small9IsRobustNopert_of_far (far : FitsOnlyWithin small9 176) : Small9IsRobustNopert :=
  robust_of_far_near rigid_small9 far fun _ hRi _ hRo _ hn hf => small9_near hRi hRo (by norm_num at hn ⊢; exact hn) hf

end MinimalityExtra
