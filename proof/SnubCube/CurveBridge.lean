module

public import CompactSnubCube.Curve.Final
public import SnubCube.CurveFamily

@[expose] public section

/-!
# The old curve of solids is the new one

`SnubCube.Curve.V` (`CurveNopert.lean`, `CurveFamily.lean`) gets its vertices from the model that belongs to the tables of the old proof. Here is a proof that `V h` is
`curveSolid w` (`CurveDefinition.lean`) times a constant. So `CompactSnubCube.Curve.curve_of_noperts` implies the theorem `curve_of_noperts` of the old proof without its hypotheses.
-/

namespace SnubCube.Curve

open Noperts Noperts.Pipeline Compact
open Compact.Field (Elt)
open CompactSnubCube.Curve (points eltAt point)

/-- Vertex `i` of the model, in the notation of `points`. -/
def oldPoint (i : Fin 24) : Compact.Field.Pt :=
  let c (r : Fin 3) : Elt := (en i r 1, en i r 0, -en i r 2)
  (c 0, c 1, c 2)

instance (v : Compact.Field.Pt) : Decidable (v ∈ points) := List.instDecidableMemOfLawfulBEq v points

theorem oldPoint_mem : (∀ i, oldPoint i ∈ points) ∧ ∀ v ∈ points, ∃ i, oldPoint i = v := by
  constructor <;> decide +kernel

theorem Near.interval {w : ℝ} (h : Near w) : w ∈ CompactSnubCube.Curve.Interval := by
  have h1 : tribonacci ^ 2 ≤ w := h.1
  have h2 : w ≤ tribonacci ^ 2 + 1 / 10 ^ 15 := h.2
  exact CompactSnubCube.Curve.tribonacci_mem (by linarith) (by linarith)

theorem vertex_eq {w : ℝ} (h : Near w) (i : Fin 24) : (model h).toC4.vertex i = (snubScale : ℝ) •
    WithLp.toLp 2 ![eltAt (xx w) w (oldPoint i).1, eltAt (xx w) w (oldPoint i).2.1, eltAt (xx w) w (oldPoint i).2.2] := by
  ext r
  rw [vertex_apply]
  fin_cases r <;> simp [oldPoint, eltAt] <;> exact .inl (by ring)

/-- **The old solid is the new one times a constant.** -/
theorem V_eq {w : ℝ} (h : Near w) : V h = (curveSolid w).image fun v => (snubScale : ℝ) • v := by
  rw [CompactSnubCube.Curve.curveSolid_eq, Finset.image_image]
  ext v
  simp only [mem_V, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem (oldPoint_mem.1 i)
    exact ⟨⟨j, hj⟩, by rw [vertex_eq, ← e]; rfl⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, e⟩ := oldPoint_mem.2 points[j] (List.getElem_mem _)
    exact ⟨i, by rw [vertex_eq, e]; rfl⟩

/-- **The statement of the old theorem `curve_of_noperts`, without its hypotheses.** -/
theorem curve_of_noperts' : (∀ (w : ℝ) (h : Near w), IsNopert (V h)) ∧ (∀ (w w' : ℝ) (h : Near w) (h' : Near w'), w ≠ w' → ¬ Similar (V h) (V h')) ∧ V near_s0 = snubOModel.toC4.verts := by
  have hs := snubScale_pos
  refine ⟨fun w h => ?_, fun w w' h h' hne hS => ?_, V_s0⟩
  · refine isNopert_of_smul_image _ (inv_ne_zero hs.ne') ?_
    rw [V_eq, Finset.image_image]
    simpa [Function.comp_def, smul_smul, inv_mul_cancel₀ hs.ne'] using CompactSnubCube.Curve.isNopert_curveSolid h.interval
  · refine CompactSnubCube.Curve.not_similar h.interval h'.interval hne ?_
    rw [V_eq, V_eq] at hS
    obtain ⟨f, s, h0, hf, e⟩ := hS
    refine ⟨fun v => (snubScale : ℝ)⁻¹ • f ((snubScale : ℝ) • v), s, h0, fun x y => ?_, ?_⟩
    · rw [dist_smul₀, hf, dist_smul₀, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      field_simp
    · have := congrArg (Finset.image fun v => (snubScale : ℝ)⁻¹ • v) e
      simpa [Finset.image_image, Function.comp_def, smul_smul, inv_mul_cancel₀ hs.ne'] using this

end SnubCube.Curve

end

/-- info: 'SnubCube.Curve.curve_of_noperts'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SnubCube.Curve.curve_of_noperts'
