module

public import SnubCube.CurveCaps
public import SnubCube

@[expose] public section

/-!
# A curve of solids through the snub cube that are not Rupert

`V w` is the orbit of `σ ((w + 1)/(w - 1), 1, -w)` under the 24 rotations of the cube, `σ` the scale of the
model of the snub cube.  For `w = t²` it is a snub cube.  For `t² ≤ w ≤ t² + 10⁻¹⁵` its vertices are within
`6·10⁻¹⁶` of the rational model, so the solution tables of the snub cube apply to it, and the caps are excluded by
`SnubCube.Curve.capsHold`.
-/

namespace SnubCube.Curve

open Noperts Noperts.Pipeline Noperts.Pipeline.KCap Noperts.Pipeline.KCap.PVec Noperts.Pipeline.KCap.Curve
open scoped Matrix Pointwise

/-- An orbit whose base point lies in a box that passes the check is an `OModel`. -/
noncomputable def modelOfBox (B : RatBox) (hc : octaCloseCheck B = true) (v0 : ℝ³) (hv : B.Mem v0) : OModel where
  v0 := v0
  close i := by
    simp only [octaCloseCheck, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at hc
    have hi := hc i
    have hg : slotElemData.getD i.val 0 < 24 := slotIdx_lt i.isLt
    set w := (octaMatrix (slotOcta i)).toEuclideanLin v0
    have hw : ∀ r, (octaImageLo (slotElemData.getD i.val 0) B r : ℝ) ≤ w r ∧
        w r ≤ (octaImageHi (slotElemData.getD i.val 0) B r : ℝ) := fun r => octaImage_mem _ hg B hv r
    have hsq : ‖w - toR3 (rationalVertex i)‖ ^ 2 ≤ ((modelErrorQ : ℚ) : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
      have hb : ∀ r, (w r - rationalVertex i r) ^ 2 ≤
          (sqDistBound (octaImageLo (slotElemData.getD i.val 0) B r)
            (octaImageHi (slotElemData.getD i.val 0) B r) (rationalVertex i r) : ℝ) :=
        fun r => sq_le_sqDistBound (hw r)
      have hiR : ((∑ r, sqDistBound (octaImageLo (slotElemData.getD i.val 0) B r)
          (octaImageHi (slotElemData.getD i.val 0) B r) (rationalVerticesData i r) : ℚ) : ℝ) ≤
          (((6 / 10 ^ 16) ^ 2 : ℚ) : ℝ) := by exact_mod_cast hi
      push_cast at hiR
      calc ∑ r, ‖(w - toR3 (rationalVertex i)) r‖ ^ 2
          = ∑ r, (w r - rationalVertex i r) ^ 2 := by simp [toR3, Real.norm_eq_abs, sq_abs]
        _ ≤ _ := Finset.sum_le_sum fun r _ => hb r
        _ ≤ _ := by
          have e : modelErrorQ = 6 / 10 ^ 16 := rfl
          rw [e]; push_cast; exact hiR
    have hpos : (0 : ℝ) ≤ (modelErrorQ : ℝ) := by exact_mod_cast modelErrorQ_nonneg
    exact (sq_le_sq₀ (norm_nonneg _) hpos).mp hsq

/-- The base points for `t² ≤ w ≤ t² + 10⁻¹⁵`. -/
def box : RatBox where
  lo := ![snubScale * (tribLo - 4 / 10 ^ 16), snubScale, -(snubScale * (tribHi * tribHi + 1 / 10 ^ 15))]
  hi := ![snubScale * tribHi, snubScale, -(snubScale * (tribLo * tribLo))]

theorem box_check : octaCloseCheck box = true := by decide +kernel

/-- The parameters for which the tables of the snub cube apply. -/
def Near (w : ℝ) : Prop := s0 ≤ w ∧ w ≤ s0 + 1 / 10 ^ 15

theorem Near.onCurve {w : ℝ} (h : Near w) : OnCurve w := ⟨h.1, h.2.trans (by norm_num)⟩

noncomputable def base (w : ℝ) : ℝ³ :=
  WithLp.toLp 2 ![(snubScale : ℝ) * ((w + 1) / (w - 1)), snubScale, -((snubScale : ℝ) * w)]

/-- On the curve the first coordinate is `t` at the snub cube. -/
theorem trib_eq : tribonacci * (s0 - 1) = s0 + 1 := by unfold s0; linear_combination tribonacci_cube

theorem first_coord {w : ℝ} (h : Near w) :
    tribonacci - 4 / 10 ^ 16 ≤ (w + 1) / (w - 1) ∧ (w + 1) / (w - 1) ≤ tribonacci := by
  obtain ⟨b1, b2⟩ := s0_bounds
  have h1 := h.1
  have h2 := h.2
  have ht := trib_eq
  have hd : 0 < w - 1 := by linarith
  have ht1 := tribonacci_mem_Icc.1
  have e : tribonacci - (w + 1) / (w - 1) = 2 * (w - s0) / ((w - 1) * (s0 - 1)) := by
    have hs : s0 - 1 ≠ 0 := by intro h; linarith
    have : tribonacci = (s0 + 1) / (s0 - 1) := by rw [eq_div_iff hs]; exact ht
    rw [this]
    have := hd.ne'
    field_simp
    ring
  have hp : 5 ≤ (w - 1) * (s0 - 1) := by nlinarith
  have hp0 : 0 < (w - 1) * (s0 - 1) := by linarith
  constructor
  · have : 2 * (w - s0) / ((w - 1) * (s0 - 1)) ≤ 4 / 10 ^ 16 := by rw [div_le_iff₀ hp0]; nlinarith
    linarith
  · have : 0 ≤ 2 * (w - s0) / ((w - 1) * (s0 - 1)) := div_nonneg (by linarith) hp0.le
    linarith

theorem base_mem {w : ℝ} (h : Near w) : box.Mem (base w) := by
  obtain ⟨hl, hh⟩ := tribonacci_enclosure
  obtain ⟨hl2, hh2⟩ := TribQ.tribonacci_sq_enclosure
  obtain ⟨f1, f2⟩ := first_coord h
  have h1 : tribonacci ^ 2 ≤ w := h.1
  have h2 : w ≤ tribonacci ^ 2 + 1 / 10 ^ 15 := h.2
  push_cast at hl2 hh2
  have hs := snubScale_pos
  intro c
  fin_cases c <;> simp only [box, base] <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    push_cast
  · exact ⟨mul_le_mul_of_nonneg_left (by linarith) hs.le, mul_le_mul_of_nonneg_left (by linarith) hs.le⟩
  · exact ⟨le_rfl, le_rfl⟩
  · exact ⟨neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hs.le),
      neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hs.le)⟩

/-- The solid at `w`, in the size of the model. -/
noncomputable def model {w : ℝ} (h : Near w) : OModel := modelOfBox box box_check (base w) (base_mem h)

theorem kval_octaApply {w : ℝ} (hw : Good w) (g : ℕ) (hg : g < 24) (v : KVec WQ) :
    Cap.toEuc (@kval WQ _ (valAt hw) (octaApply g v)) =
      (octaMatrix ⟨g, hg⟩).toEuclideanLin (Cap.toEuc (@kval WQ _ (valAt hw) v)) := by
  let := valAt hw
  ext r
  simp only [Cap.toEuc, kval, octaApply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, octaMatrix, Matrix.of_apply, PiLp.toLp_apply, ExactScalarVal.val_add, ExactScalarVal.val_scale]
  simp

theorem kval_seed {w : ℝ} (hw : Good w) : @kval WQ _ (valAt hw) seed = ![w + 1, w - 1, -(w * (w - 1))] := by
  funext i; fin_cases i <;> simp [kval, seed, ExactScalarVal.val, WQ.eval, WQ.evalL] <;> ring

theorem model_orbit {w : ℝ} (h : Near w) (i : VertexIndex) :
    (model h).toC4.vertex i = ((snubScale : ℝ) / (w - 1)) •
      Cap.toEuc (@kval WQ _ (valAt h.onCurve.good) (verts.getD i.val (fun _ => ⟨[]⟩))) := by
  have hi : i.val < verts.size := by simp [verts]
  have hget : verts.getD i.val (fun _ => ⟨[]⟩) = octaApply (slotElemData.getD i.val 0) seed := by
    simp [verts, Array.getD]
  have hd : w - 1 ≠ 0 := by have := h.1; have := s0_bounds.1; intro h; linarith
  rw [OModel.toC4_vertex, OModel.orbit, hget,
    kval_octaApply _ (slotElemData.getD i.val 0) (by exact slotIdx_lt i.isLt), kval_seed]
  change (octaMatrix (slotOcta i)).toEuclideanLin (base w) = _
  rw [← map_smul]
  congr 1
  ext r
  fin_cases r <;> simp [base, Cap.toEuc] <;> field_simp

theorem model_hull {w : ℝ} (h : Near w) (charts : List (ChartId × KTree)) :
    (model h).toC4.polyhedron.hull = ((snubScale : ℝ) / (w - 1)) • solid h.onCurve charts := by
  let := valAt h.onCurve.good
  rw [CyclicModel.polyhedron_hull, solid, @KCert.hull.eq_def WQ _ (valAt h.onCurve.good), ← convexHull_smul]
  congr 1
  ext v
  simp only [CyclicModel.verts, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
    Set.mem_smul_set, Set.mem_ofPred_eq, List.mem_map, cert]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨_, ⟨@kval WQ _ (valAt h.onCurve.good) (verts.getD i.val (fun _ => ⟨[]⟩)), ⟨_, ?_, rfl⟩, rfl⟩,
      (model_orbit h i).symm⟩
    simp only [Array.getD, verts, Array.mem_toList_iff]
    simp
    exact ⟨i.val, i.isLt, rfl⟩
  · rintro ⟨_, ⟨_, ⟨vj, hvj, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvj
    have hj' : j < 24 := by simpa [verts] using hj
    refine ⟨⟨j, hj'⟩, ?_⟩
    rw [model_orbit]
    simp [Array.getD, verts, hj']

/-- **No solid of the curve is Rupert**, given the tables of the snub cube and one certificate for the caps. -/
theorem not_isRupert (hS : CertificatesValid) (charts : List (ChartId × KTree)) (hc : (cert charts).check = true)
    {w : ℝ} (h : Near w) : ¬ IsRupert (model h).toC4.verts := by
  obtain ⟨⟨table, hchart, hvalid⟩, hcover, -⟩ := hS
  refine OctaSolutionTree.not_rupert_of_valid_tables (model h) table hchart hvalid hcover ?_
  change CapsHold _
  rw [model_hull h charts]
  exact capsHold charts hc h.onCurve _ (div_pos snubScale_pos (by linarith [h.1, s0_bounds.1]))

end SnubCube.Curve
