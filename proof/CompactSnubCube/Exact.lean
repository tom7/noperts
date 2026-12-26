module

public import Compact.Similar
public import Compact.Cube
public import CompactSnubCube.Solid
public import CompactSnubCube.Tie
public import SnubCube.Definition

@[expose] public section

/-!
# Exact coordinates for the snub cube

`points` (`Tie.lean`) are the vertices of Wikipedia's snub cube times the tribonacci constant `t`. They are a positive combination of the three integer lists in `Solid.lean`, and the
rotations of the cube permute them.
-/

namespace CompactSnubCube

open Compact Noperts Noperts.Pipeline SnubCube
open Compact.Field (Elt)
open scoped Matrix

variable {t : ℝ}

/-- The vertices, with the indices of the lists. -/
noncomputable def V (t : ℝ) (j : Fin solid.pts.length) : Fin 3 → ℝ := vert t (j.cast rfl)

/-! ### The lists -/

/-- An integer combination of `t`, 1 and `t²`, with the integers `x`, `y` and `z` instead of them. -/
def eltInt (x : ℤ × ℤ × ℤ) (c : Elt) : ℤ := c.1 * x.2.1 + c.2.1 * x.1 + c.2.2 * x.2.2

/-- The integers that the three lists have instead of `t`, 1 and `t²`. -/
def ints : Fin 3 → ℤ × ℤ × ℤ := ![(565440, 307420, 1040002), (565435, 307425, 1040002), (565435, 307420, 1039997)]

theorem lists_eq : ∀ (k : Fin solid.lists.length) (j : Fin solid.pts.length),
    let v := points[(j.cast rfl : Fin points.length)]
    pick solid.lists[k] j = (eltInt (ints k) v.1, eltInt (ints k) v.2.1, eltInt (ints k) v.2.2) := by
  decide +kernel

/-- `t` with nine digits. -/
theorem bounds (ht : t ^ 3 = t ^ 2 + t + 1) : 1839286755 / 10 ^ 9 < t ∧ t < 1839286756 / 10 ^ 9 := by
  have h : 1 < t := by nlinarith [sq_nonneg (t + 1), sq_nonneg t]
  constructor
  · by_contra h'
    push Not at h'
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (sq_nonneg t), mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h.le)]
  · by_contra h'
    push Not at h'
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (sq_nonneg t), mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h.le)]

/-- The weights of the lists. -/
noncomputable def weight (t : ℝ) : Fin 3 → ℝ :=
  let r := t ^ 2 - t - 1
  ![(167142 * t - 565435 * r) / 835710, (167142 - 307420 * r) / 835710, (872860 * r - 167142 * (t + 1)) / 835710]

theorem weight_pos (ht : t ^ 3 = t ^ 2 + t + 1) (k : Fin 3) : 0 < weight t k := by
  obtain ⟨t1, t2⟩ := bounds ht
  have q1 : 3382975767 / 10 ^ 9 < t ^ 2 := by nlinarith
  have q2 : t ^ 2 < 3382975772 / 10 ^ 9 := by nlinarith
  fin_cases k
  · show 0 < (167142 * t - 565435 * (t ^ 2 - t - 1)) / 835710
    linarith
  · show 0 < (167142 - 307420 * (t ^ 2 - t - 1)) / 835710
    linarith
  · show 0 < (872860 * (t ^ 2 - t - 1) - 167142 * (t + 1)) / 835710
    linarith

theorem weight_sum (c : Elt) : Field.Elt.val t c = ∑ k, weight t k * (eltInt (ints k) c : ℝ) := by
  simp [Fin.sum_univ_three, eltInt, ints, Field.Elt.val, weight]
  ring

/-- The vertices are a positive combination of the lists. -/
theorem between (ht : t ^ 3 = t ^ 2 + t + 1) : solid.Between (V t) := by
  refine ⟨weight t, fun k => (weight_pos ht k).le, Finset.sum_pos (fun k _ => weight_pos ht k) ⟨(0 : Fin 3), Finset.mem_univ _⟩, fun j => ?_⟩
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

theorem acts : Acts (reals Symmetry.cubeList) (V t) := by
  rintro _ ⟨g, hg, rfl⟩ i
  obtain ⟨j, hj, h⟩ := List.getElem_of_mem (symmetric g hg points[(i.cast rfl : Fin points.length)] (List.getElem_mem _))
  refine ⟨⟨j, hj⟩, ?_⟩
  show _ = Field.Pt.val t points[j]
  rw [h]
  show real g *ᵥ Field.Pt.val t points[(i.cast rfl : Fin points.length)] = _
  funext k
  fin_cases k <;> simp [turnPt, Field.Pt.val, Field.Elt.val, real, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-! ### Wikipedia's snub cube -/

/-- A point of Wikipedia's list times `t`. -/
def wikiPt (ps : Equiv.Perm (Fin 3) × (Fin 3 → Bool)) : Field.Pt :=
  let c (i : Fin 3) : Elt := (if ps.2 i then 1 else -1 : ℤ) • (![(0, 1, 0), (1, 0, 0), (0, 0, 1)] : Fin 3 → Elt) (ps.1 i)
  (c 0, c 1, c 2)

instance (ps : Equiv.Perm (Fin 3) × (Fin 3 → Bool)) : Decidable (wikiPt ps ∈ points) := inferInstance

theorem wiki_points : (∀ ps ∈ wikiIndex, wikiPt ps ∈ points) ∧ ∀ v ∈ points, ∃ ps ∈ wikiIndex, wikiPt ps = v := by
  constructor <;> decide +kernel

theorem val_wikiPt (ps : Equiv.Perm (Fin 3) × (Fin 3 → Bool)) : WithLp.toLp 2 (Field.Pt.val tribonacci (wikiPt ps)) = tribonacci • wikiPoint ps := by
  have ht := tribonacci_pos.ne'
  have e : ∀ i, Field.Elt.val tribonacci ((if ps.2 i then 1 else -1 : ℤ) • (![(0, 1, 0), (1, 0, 0), (0, 0, 1)] : Fin 3 → Elt) (ps.1 i)) =
      tribonacci * ((if ps.2 i then 1 else -1) * wikiBase (ps.1 i)) := fun i => by
    generalize ps.1 i = j
    fin_cases j <;> cases ps.2 i <;> simp [Field.Elt.val, wikiBase] <;> field_simp
  ext i
  fin_cases i
  exacts [e 0, e 1, e 2]

theorem verts_eq : verts (V tribonacci) = snubCube.image fun x => tribonacci • x := by
  ext x
  simp only [verts, snubCube, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨ps, hps, h⟩ := wiki_points.2 points[(j.cast rfl : Fin points.length)] (List.getElem_mem _)
    exact ⟨_, ⟨ps, hps, rfl⟩, by rw [← val_wikiPt, h]; rfl⟩
  · rintro ⟨_, ⟨ps, hps, rfl⟩, rfl⟩
    obtain ⟨j, hj, h⟩ := List.getElem_of_mem (wiki_points.1 ps hps)
    exact ⟨⟨j, hj⟩, by rw [← val_wikiPt, ← h]; rfl⟩

theorem not_coplanar (ht : t ^ 3 = t ^ 2 + t + 1) : ¬ Coplanar ℝ (verts (V t) : Set ℝ³) := by
  have m : ∀ (j : Fin solid.pts.length) (v : Fin 3 → ℝ), V t j = v → WithLp.toLp 2 v ∈ verts (V t) := fun j v h => h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have e : ∀ {v : Field.Pt} {x : Fin 3 → ℝ}, Field.Elt.val t v.1 = x 0 → Field.Elt.val t v.2.1 = x 1 → Field.Elt.val t v.2.2 = x 2 → Field.Pt.val t v = x := fun h0 h1 h2 => by
    funext i; fin_cases i; exacts [h0, h1, h2]
  have v0 := m ⟨0, by decide⟩ ![t, 1, -t ^ 2] (e (v := ((0, 1, 0), (1, 0, 0), (0, 0, -1))) (by simp [Field.Elt.val]) (by simp [Field.Elt.val]) (by simp [Field.Elt.val]))
  have v1 := m ⟨1, by decide⟩ ![t, -1, t ^ 2] (e (v := ((0, 1, 0), (-1, 0, 0), (0, 0, 1))) (by simp [Field.Elt.val]) (by simp [Field.Elt.val]) (by simp [Field.Elt.val]))
  have v2 := m ⟨2, by decide⟩ ![-t, 1, t ^ 2] (e (v := ((0, -1, 0), (1, 0, 0), (0, 0, 1))) (by simp [Field.Elt.val]) (by simp [Field.Elt.val]) (by simp [Field.Elt.val]))
  have v4 := m ⟨4, by decide⟩ ![t, t ^ 2, 1] (e (v := ((0, 1, 0), (0, 0, 1), (1, 0, 0))) (by simp [Field.Elt.val]) (by simp [Field.Elt.val]) (by simp [Field.Elt.val]))
  have h : 0 < t := by linarith [(bounds ht).1]
  refine Noperts.not_coplanar_of_det3_ne_zero v0 v1 v2 v4 ?_
  have : 0 < 4 * t * (1 + t ^ 4) := by positivity
  simp [Noperts.det3, Matrix.det_fin_three]
  intro h0
  linarith

end CompactSnubCube

end
