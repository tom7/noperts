module

public import Compact.Similar
public import Compact.Cube
public import CompactSnubCube.Solid
public import CompactSnubCube.Curve.Tie
public import SnubCube.CurveDefinition

@[expose] public section

/-!
# Exact coordinates for the solids of the curve

`points` (`Tie.lean`) are the vertices of `curveSolid w`. For `w` near `t²` they are a positive combination of the three integer lists in `Solid.lean`, and the rotations of the cube permute
them. At `w = t²` they are the vertices of Wikipedia's snub cube times `t`.
-/

namespace CompactSnubCube.Curve

open Compact Noperts Noperts.Pipeline SnubCube
open Compact.Field (Elt)
open scoped Matrix

variable {x w : ℝ}

/-- The vertices, with the indices of the lists. -/
def V (x w : ℝ) (j : Fin solid.pts.length) : Fin 3 → ℝ := vert x w (j.cast rfl)

/-! ### The lists -/

/-- An integer combination of `x`, 1 and `w`, with the integers in `n` instead of them. -/
def eltInt (n : ℤ × ℤ × ℤ) (c : Elt) : ℤ := c.1 * n.2.1 + c.2.1 * n.1 + c.2.2 * n.2.2

/-- The integers that the three lists have instead of `x`, 1 and `w`. -/
def ints : Fin 3 → ℤ × ℤ × ℤ := ![(565440, 307420, 1040002), (565435, 307425, 1040002), (565435, 307420, 1039997)]

theorem lists_eq : ∀ (k : Fin solid.lists.length) (j : Fin solid.pts.length),
    let v := points[(j.cast rfl : Fin points.length)]
    pick solid.lists[k] j = (eltInt (ints k) v.1, eltInt (ints k) v.2.1, eltInt (ints k) v.2.2) := by
  decide +kernel

/-- The weights of the lists. -/
noncomputable def weight (x w : ℝ) : Fin 3 → ℝ :=
  let r := w - x - 1
  ![(167142 * x - 565435 * r) / 835710, (167142 - 307420 * r) / 835710, (872860 * r - 167142 * (x + 1)) / 835710]

theorem weight_pos (h : Near x w) (k : Fin 3) : 0 < weight x w k := by
  obtain ⟨x1, x2⟩ := h.x_bounds
  have w1 := h.lo
  have w2 := h.hi
  fin_cases k
  · show 0 < (167142 * x - 565435 * (w - x - 1)) / 835710
    linarith
  · show 0 < (167142 - 307420 * (w - x - 1)) / 835710
    linarith
  · show 0 < (872860 * (w - x - 1) - 167142 * (x + 1)) / 835710
    linarith

theorem weight_sum (c : Elt) : eltAt x w c = ∑ k, weight x w k * (eltInt (ints k) c : ℝ) := by
  simp [Fin.sum_univ_three, eltInt, ints, eltAt, weight]
  ring

/-- The vertices are a positive combination of the lists. -/
theorem between (h : Near x w) : solid.Between (V x w) := by
  refine ⟨weight x w, fun k => (weight_pos h k).le, Finset.sum_pos (fun k _ => weight_pos h k) ⟨(0 : Fin 3), Finset.mem_univ _⟩, fun j => ?_⟩
  funext i
  rw [Finset.sum_apply]
  simp only [lists_eq, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  exacts [weight_sum _, weight_sum _, weight_sum _]

/-! ### The symmetries -/

/-- An integer matrix times a point. -/
def turnPt (g : Matrix (Fin 3) (Fin 3) ℤ) (v : Field.Pt) : Field.Pt :=
  let c (i : Fin 3) : Elt := g i 0 • v.1 + g i 1 • v.2.1 + g i 2 • v.2.2
  (c 0, c 1, c 2)

theorem symmetric : ∀ g ∈ Symmetry.cubeList, ∀ v ∈ points, turnPt g v ∈ points := by decide +kernel

theorem acts : Acts (reals Symmetry.cubeList) (V x w) := by
  rintro _ ⟨g, hg, rfl⟩ i
  obtain ⟨j, hj, h⟩ := List.getElem_of_mem (symmetric g hg points[(i.cast rfl : Fin points.length)] (List.getElem_mem _))
  refine ⟨⟨j, hj⟩, ?_⟩
  show _ = ![eltAt x w points[j].1, eltAt x w points[j].2.1, eltAt x w points[j].2.2]
  rw [h]
  show real g *ᵥ vert x w (i.cast rfl) = _
  funext k
  fin_cases k <;> simp [turnPt, vert, eltAt, real, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-! ### The definition in the statements -/

/-- A point of Wikipedia's list, with `x`, 1 and `w`. -/
def wikiPt (ps : Equiv.Perm (Fin 3) × (Fin 3 → Bool)) : Field.Pt :=
  let c (i : Fin 3) : Elt := (if ps.2 i then 1 else -1 : ℤ) • (![(0, 1, 0), (1, 0, 0), (0, 0, 1)] : Fin 3 → Elt) (ps.1 i)
  (c 0, c 1, c 2)

instance (ps : Equiv.Perm (Fin 3) × (Fin 3 → Bool)) : Decidable (wikiPt ps ∈ points) := inferInstance

theorem wiki_points : (∀ ps ∈ wikiIndex, wikiPt ps ∈ points) ∧ ∀ v ∈ points, ∃ ps ∈ wikiIndex, wikiPt ps = v := by
  constructor <;> decide +kernel

theorem at_wikiPt (w : ℝ) (ps : Equiv.Perm (Fin 3) × (Fin 3 → Bool)) :
    WithLp.toLp 2 ![eltAt ((w + 1) / (w - 1)) w (wikiPt ps).1, eltAt ((w + 1) / (w - 1)) w (wikiPt ps).2.1, eltAt ((w + 1) / (w - 1)) w (wikiPt ps).2.2] = curvePoint w ps := by
  have e : ∀ i, eltAt ((w + 1) / (w - 1)) w ((if ps.2 i then 1 else -1 : ℤ) • (![(0, 1, 0), (1, 0, 0), (0, 0, 1)] : Fin 3 → Elt) (ps.1 i)) =
      (if ps.2 i then 1 else -1) * curveBase w (ps.1 i) := fun i => by
    generalize ps.1 i = j
    fin_cases j <;> cases ps.2 i <;> simp [eltAt, curveBase]
  ext i
  fin_cases i
  exacts [e 0, e 1, e 2]

theorem verts_eq (w : ℝ) : verts (V ((w + 1) / (w - 1)) w) = curveSolid w := by
  ext v
  simp only [verts, curveSolid, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨ps, hps, h⟩ := wiki_points.2 points[(j.cast rfl : Fin points.length)] (List.getElem_mem _)
    exact ⟨ps, hps, by rw [← at_wikiPt, h]; rfl⟩
  · rintro ⟨ps, hps, rfl⟩
    obtain ⟨j, hj, h⟩ := List.getElem_of_mem (wiki_points.1 ps hps)
    exact ⟨⟨j, hj⟩, by rw [← at_wikiPt, ← h]; rfl⟩

theorem not_coplanar (h : Near x w) : ¬ Coplanar ℝ (verts (V x w) : Set ℝ³) := by
  have m : ∀ (j : Fin solid.pts.length) (v : Fin 3 → ℝ), V x w j = v → WithLp.toLp 2 v ∈ verts (V x w) := fun j v h => h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have e : ∀ {v : Field.Pt} {y : Fin 3 → ℝ}, eltAt x w v.1 = y 0 → eltAt x w v.2.1 = y 1 → eltAt x w v.2.2 = y 2 → ![eltAt x w v.1, eltAt x w v.2.1, eltAt x w v.2.2] = y := fun h0 h1 h2 => by
    funext i; fin_cases i; exacts [h0, h1, h2]
  have v0 := m ⟨0, by decide⟩ ![x, 1, -w] (e (v := ((0, 1, 0), (1, 0, 0), (0, 0, -1))) (by simp [eltAt]) (by simp [eltAt]) (by simp [eltAt]))
  have v1 := m ⟨1, by decide⟩ ![x, -1, w] (e (v := ((0, 1, 0), (-1, 0, 0), (0, 0, 1))) (by simp [eltAt]) (by simp [eltAt]) (by simp [eltAt]))
  have v2 := m ⟨2, by decide⟩ ![-x, 1, w] (e (v := ((0, -1, 0), (1, 0, 0), (0, 0, 1))) (by simp [eltAt]) (by simp [eltAt]) (by simp [eltAt]))
  have v4 := m ⟨4, by decide⟩ ![x, w, 1] (e (v := ((0, 1, 0), (0, 0, 1), (1, 0, 0))) (by simp [eltAt]) (by simp [eltAt]) (by simp [eltAt]))
  refine Noperts.not_coplanar_of_det3_ne_zero v0 v1 v2 v4 ?_
  have x0 : 0 < x := by linarith [h.x_bounds.1]
  have : 0 < 4 * x * (1 + w ^ 2) := by positivity
  simp [Noperts.det3, Matrix.det_fin_three]
  intro h0
  linarith

/-! ### The snub cube -/

/-- At `w = t²`, `x` is `t`. -/
theorem x_tribonacci : (tribonacci ^ 2 + 1) / (tribonacci ^ 2 - 1) = tribonacci := by
  have h := tribonacci_cube
  have h1 := tribonacci_mem_Icc.1
  have : tribonacci ^ 2 - 1 ≠ 0 := by nlinarith
  rw [div_eq_iff this]
  linarith

/-- **At `w = t²` the solid is Wikipedia's snub cube times `t`.** -/
theorem curveSolid_tribonacci : curveSolid (tribonacci ^ 2) = snubCube.image fun v => tribonacci • v := by
  rw [curveSolid, snubCube, Finset.image_image]
  refine Finset.image_congr fun ps _ => ?_
  have h0 := tribonacci_pos.ne'
  ext i
  show _ * curveBase _ (ps.1 i) = tribonacci * (_ * wikiBase (ps.1 i))
  rw [mul_left_comm]
  congr 1
  generalize ps.1 i = j
  fin_cases j
  · exact x_tribonacci.trans (mul_one _).symm
  · exact (mul_one_div_cancel h0).symm
  · exact sq _

theorem isSnubCube_tribonacci : IsSnubCube (curveSolid (tribonacci ^ 2)) := by
  refine ⟨0, tribonacci, 1, tribonacci_pos, one_mem _, ?_⟩
  rw [curveSolid_tribonacci]
  simp

/-- `t²` with ten digits. -/
theorem sq_bounds : 33829757679 / 10 ^ 10 < tribonacci ^ 2 ∧ tribonacci ^ 2 < 33829757680 / 10 ^ 10 := by
  obtain ⟨l, u⟩ := tribonacci_enclosure
  have hl : (18392867552141 / 10 ^ 13 : ℝ) ≤ tribonacci := le_trans (by norm_num [tribLo]) l
  have hu : tribonacci ≤ 18392867552142 / 10 ^ 13 := u.trans (by norm_num [tribHi])
  constructor <;> nlinarith

end CompactSnubCube.Curve

end
