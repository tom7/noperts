module

public import MinimalityExtra.NearShell
public import MinimalityExtra.Small14Near
public import MinimalityExtra.NineFacesNear
import Mathlib.Data.List.GetD
import Mathlib.Tactic.LinearCombination

/-!
# Two small robust Noperts, given their far parts

`small14` has 14 vertices with integer coordinates below 100. The second solid has nine faces. For both, the part near the trivial poses and
the rigidity are proved. The far part (`FitsOnlyWithin`) is a hypothesis of the theorems here. For `small14`, `CompactSmall14/Final.lean`
proves it.
-/

@[expose] public section

namespace MinimalityExtra
open Matrix Noperts
open scoped RealInnerProductSpace

/-- **A robust Nopert with 14 vertices**, given by its vertices. It is not Rupert, and neither is any solid with vertices close to these. -/
def Small14IsRobustNopert : Prop :=
  let v : Fin 14 → ℝ³ := ![!₂[-14, 49, -83], !₂[36, -84, 0], !₂[39, 47, 68], !₂[-55, -5, 25], !₂[70, 15, -52], !₂[65, 70, 30], !₂[8, 1, -86],
    !₂[-7, -39, -65], !₂[2, 77, 38], !₂[-14, 10, 64], !₂[73, -2, 16], !₂[-81, 25, -53], !₂[4, -99, 16], !₂[67, -19, -72]]
  ¬ IsRupert (Finset.univ.image v) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 14 → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsRupert (Finset.univ.image w)

/-- **A robust Nopert with nine faces**, given by its planes (`nineFaceNormals`). It has 14 vertices `v`. It is not Rupert, and neither is any
solid with vertices close to these. -/
def NineFacesIsRobustNopert : Prop :=
  ∃ v : Fin 14 → ℝ³, convexHull ℝ (Set.range v) = {x : ℝ³ | ∀ f, ⟪nineFaceNormals f, x⟫ ≤ 1000} ∧
    ¬ IsRupert (Finset.univ.image v) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 14 → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsRupert (Finset.univ.image w)

namespace NearCover

/-- The points number `i`, `j`, `k` of the list are independent, and no other point has the length of one of them. -/
def symOk (vs : List V3) (i j k : ℕ) : Bool :=
  let P := vs.getD i (0, 0, 0)
  let Q := vs.getD j (0, 0, 0)
  let T := vs.getD k (0, 0, 0)
  decide (dot P (crs Q T) ≠ 0) && vs.all fun q =>
    (decide (dot q q = dot P P → q = P)) && (decide (dot q q = dot Q Q → q = Q)) && decide (dot q q = dot T T → q = T)

/-- `1` is the only linear symmetry of the solid. -/
theorem symmetry_eq_one {n : ℕ} {v : Fin n → ℝ³} {L : ℕ} {vs : List V3} (hv : Scaled v L vs) {i j k : Fin n} (h : symOk vs i j k = true)
    (g : Matrix (Fin 3) (Fin 3) ℝ) (hg : IsLinearSymmetry (Set.range v) g) : g = 1 := by
  obtain ⟨hL, hlen, hv⟩ := hv
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  simp only [symOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hdet, h⟩ := h
  have mem : ∀ l : Fin n, vs.getD l (0, 0, 0) ∈ vs := fun l => by
    rw [List.getD_eq_getElem _ _ (hlen ▸ l.2)]; exact List.getElem_mem _
  have len : ∀ l : Fin n, ((dot (vs.getD l (0, 0, 0)) (vs.getD l (0, 0, 0)) : ℤ) : ℝ) = L ^ 2 * ⟪v l, v l⟫ := fun l => by
    obtain ⟨a, b, c⟩ := hv l
    simp only [dot, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    push_cast
    rw [a, b, c]
    ring
  have uni : ∀ m : Fin n, (∀ q ∈ vs, dot q q = dot (vs.getD m (0, 0, 0)) (vs.getD m (0, 0, 0)) → q = vs.getD m (0, 0, 0)) →
      ∀ q ∈ Set.range v, ⟪q, q⟫ = ⟪v m, v m⟫ → q = v m := by
    rintro m hm _ ⟨l, rfl⟩ e
    have e' := hm _ (mem l) (by
      have := len l
      rw [e, ← len m] at this
      exact_mod_cast this)
    obtain ⟨a, b, c⟩ := hv l
    obtain ⟨a', b', c'⟩ := hv m
    rw [e'] at a b c
    ext t
    fin_cases t
    · exact mul_left_cancel₀ hL' (a.symm.trans a')
    · exact mul_left_cancel₀ hL' (b.symm.trans b')
    · exact mul_left_cancel₀ hL' (c.symm.trans c')
  refine linearSymmetry_eq_one (p := ![v i, v j, v k]) (fun t => ?_) (fun t => ?_) ?_ g hg
  · fin_cases t <;> exact ⟨_, rfl⟩
  · fin_cases t
    · exact uni i fun q hq => (h q hq).1.1
    · exact uni j fun q hq => (h q hq).1.2
    · exact uni k fun q hq => (h q hq).2
  · intro h0
    refine hdet ?_
    obtain ⟨a, b, c⟩ := hv i
    obtain ⟨a', b', c'⟩ := hv j
    obtain ⟨a'', b'', c''⟩ := hv k
    have : ((dot (vs.getD i (0, 0, 0)) (crs (vs.getD j (0, 0, 0)) (vs.getD k (0, 0, 0))) : ℤ) : ℝ) = 0 := by
      simp only [dot, crs]
      push_cast
      rw [a, b, c, a', b', c', a'', b'', c'']
      rw [det_fin_three] at h0
      simp only [Matrix.of_apply, Matrix.cons_val] at h0
      linear_combination (L : ℝ) ^ 3 * h0
    exact_mod_cast this

end NearCover

/-- `1` is the only linear symmetry of `small14`. -/
theorem small14_symmetry (g : Matrix (Fin 3) (Fin 3) ℝ) (hg : IsLinearSymmetry (Set.range small14) g) : g = 1 :=
  NearCover.symmetry_eq_one Small14.scaled (i := 0) (j := 1) (k := 2) (by decide +kernel) g hg

/-- `1` is the only linear symmetry of the solid with nine faces. -/
theorem nineFaces_symmetry (g : Matrix (Fin 3) (Fin 3) ℝ) (hg : IsLinearSymmetry (Set.range nineVertices) g) : g = 1 :=
  NearCover.symmetry_eq_one NineFacesNear.scaled (i := 0) (j := 1) (k := 2) (by decide +kernel) g hg

/-- The solid with nine faces is rigid to first order, for the vertices `nineVertices`. -/
theorem rigid_nineVertices : RigidToFirstOrder nineVertices := by
  refine WideCover.rigid_of_covers (L := NineFaces.den) (P := NineFaces.pts) ⟨⟨rfl, le_rfl, NineFacesNear.den_pos⟩, fun i => ?_, NineFaces.pad⟩ ?_
    NineFaces.root00 NineFaces.root01 NineFaces.root10 NineFaces.root11 NineFaces.root20 NineFaces.root21
  · have h := NineFacesNear.scaled.2.2 i
    rwa [NineFacesNear.pts_eq] at h
  · rw [hull_nineVertices]
    intro f
    rw [inner_zero_right]
    norm_num

/-- `small14` is a robust Nopert, if shadows fit into shadows only for relative rotations with `tan (θ / 2) ≤ 1 / 64`. -/
theorem small14IsRobustNopert_of_far (far : FitsOnlyWithin small14 64) : Small14IsRobustNopert :=
  robust_of_far_near rigid_small14 far fun _ hRi _ hRo _ hn hf => small14_near hRi hRo (by norm_num at hn ⊢; exact hn) hf

/-- The solid with nine faces is a robust Nopert, if shadows fit into shadows only for relative rotations with `tan (θ / 2) ≤ 1 / 256`. -/
theorem nineFacesIsRobustNopert_of_far (far : FitsOnlyWithin nineVertices 256) : NineFacesIsRobustNopert :=
  ⟨nineVertices, hull_nineVertices, robust_of_far_near rigid_nineVertices far fun _ hRi _ hRo _ hn hf =>
    nineFaces_near hRi hRo (by norm_num at hn ⊢; exact hn) hf⟩

end MinimalityExtra
