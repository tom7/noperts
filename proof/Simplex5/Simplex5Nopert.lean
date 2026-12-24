module

public import Simplex5.Simplex5Score

/-!
# The 5-simplex is a nopert

Suppose there is a passage. The sorted heights `A < C ≤ Q < P` give two horizontal
segments in the inner simplex: from `C` to a point of the edge `AP`, and from `Q`
to a point of the edge `CP`. Neither is longer than its lift. But a weighted sum
of the two squared lengths is smaller for the lifts, by the score inequality.
-/

@[expose] public section

namespace Simplex5

open scoped Matrix RealInnerProductSpace
open NopertND

local notation "E5" => EuclideanSpace ℝ (Fin 5)
local notation "M5" => Matrix (Fin 5) (Fin 5) ℝ

variable {R S : M5}

/-! ## One segment -/

/-- The squared length of a segment to a point of an edge, in terms of the
squared distances. -/
theorem norm_segment {t : ℝ} (t0 : 0 < t) (t1 : t < 1) (x y p : E5) :
    ‖x - (1 - t) • y - t • p‖ ^ 2 / (t * (1 - t)) =
      1/t * ‖x - y‖ ^ 2 + 1/(1 - t) * ‖x - p‖ ^ 2 - ‖y - p‖ ^ 2 := by
  have h : 1 - t ≠ 0 := by linarith
  have e : x - (1 - t) • y - t • p = (1 - t) • (x - y) + t • (x - p) := by module
  have f := norm_sub_sq_real (x - y) (x - p)
  rw [sub_sub_sub_cancel_left, norm_sub_rev] at f
  rw [e, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, f]
  field_simp
  ring

/-- The vertex `j` is at the height of a point of the edge from `i` to `l`. -/
theorem segment_le_div (K : Coupling R S) (hR : Rᵀ * R = 1) (hS : Sᵀ * S = 1) (i j l : Fin 6)
    {t : ℝ} (t0 : 0 < t) (t1 : t < 1)
    (h : height (R 4) j = (1 - t) * height (R 4) i + t * height (R 4) l) :
    1/t * ‖vertex j - vertex i‖ ^ 2 + 1/(1 - t) * ‖vertex j - vertex l‖ ^ 2 -
        ‖vertex i - vertex l‖ ^ 2 ≤
      1/t * ‖mean (K.a j) - mean (K.a i)‖ ^ 2 + 1/(1 - t) * ‖mean (K.a j) - mean (K.a l)‖ ^ 2 -
        ‖mean (K.a i) - mean (K.a l)‖ ^ 2 := by
  rw [← norm_segment t0 t1, ← norm_segment t0 t1]
  exact div_le_div_of_nonneg_right (segment_le K hR hS j i l h)
    (mul_nonneg t0.le (by linarith))

/-- The position of `b` between `a` and `c`. -/
theorem exists_param {a b c : ℝ} (ab : a < b) (bc : b < c) :
    0 < (b - a) / (c - a) ∧ (b - a) / (c - a) < 1 ∧
      b = (1 - (b - a) / (c - a)) * a + (b - a) / (c - a) * c := by
  have p : 0 < c - a := by linarith
  refine ⟨div_pos (by linarith) p, (div_lt_one p).mpr (by linarith), ?_⟩
  field_simp
  ring

/-! ## The contradiction -/

theorem not_sorted_of_lt (K : Coupling R S) (hR : Rᵀ * R = 1) (hS : Sᵀ * S = 1)
    {σ : ℝ} (sig : σ = 1 ∨ σ = -1) {A C T B Q P I J k : Fin 6}
    (O : Sorted (fun i => σ * height (R 4) i) A C T B Q P)
    (lt : σ * height (R 4) C < σ * height (R 4) Q)
    (N : Matched (K.a A) (K.a C) (K.a Q) I J k) : False := by
  have s0 : σ ≠ 0 := by rcases sig with rfl | rfl <;> norm_num
  have AC := O.AC
  have QP := O.QP
  have ord : σ * height (R 4) C - σ * height (R 4) A ≤
      σ * height (R 4) P - σ * height (R 4) Q := by
    obtain ⟨r, s, f, sh, -⟩ := O.shape
    exact sh.order
  obtain ⟨ρ0, ρ1, hρ⟩ := exists_param AC (lt.trans QP)
  obtain ⟨u0, u1, hu⟩ := exists_param lt QP
  have half : (σ * height (R 4) C - σ * height (R 4) A) /
      (σ * height (R 4) P - σ * height (R 4) A) ≤ 1/2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  set ρ := (σ * height (R 4) C - σ * height (R 4) A) / (σ * height (R 4) P - σ * height (R 4) A)
  set u := (σ * height (R 4) Q - σ * height (R 4) C) / (σ * height (R 4) P - σ * height (R 4) C)
  have one := segment_le_div K hR hS A C P ρ0 ρ1
    (mul_left_cancel₀ s0 (hρ.trans (by ring)))
  have two := segment_le_div K hR hS C Q P u0 u1
    (mul_left_cancel₀ s0 (hu.trans (by ring)))
  -- The lengths of the inner edges.
  have nAC : C ≠ A := fun e => AC.ne (by rw [e])
  have nQP : Q ≠ P := fun e => QP.ne (by rw [e])
  have oAP : ¬ Same A P := fun h => O.opp (h.trans O.sBP.symm)
  have oCP : ¬ Same C P := fun h => oAP (O.sAC.trans h)
  have oQC : ¬ Same Q C := fun h => O.opp (O.sAC.trans (O.sBQ.trans h).symm)
  rw [dist_same nAC O.sAC.symm, dist_opposite oCP, dist_opposite oAP] at one
  rw [dist_opposite oQC, dist_same nQP (O.sBQ.symm.trans O.sBP), dist_opposite oCP] at two
  have b1 : 1 ≤ 1 / (1 - ρ) := (one_le_div (by linarith)).mpr (by linarith)
  have c0 : 0 < 1 / u := by positivity
  have d1 : 1 ≤ 1 / (1 - u) := (one_le_div (by linarith)).mpr (by linarith)
  have sc := score (K.row A) (K.row C) (K.row Q) (K.row P) N
    (l := (1 + 1 / (1 - ρ)) * (1 / (1 - u))) ρ0 half (by nlinarith)
  have short := N.short
  rw [norm_sub_rev] at short
  rw [norm_sub_rev (mean (K.a C)) (mean (K.a A))] at one
  -- With these weights the distances from `C` to `P` cancel except for `-1`.
  set b := 1 / (1 - ρ)
  set c := 1 / u
  set d := 1 / (1 - u)
  have k0 : 0 < 1 + b := by linarith
  have two' := mul_le_mul_of_nonneg_left two k0.le
  have short' := mul_lt_mul_of_pos_left short (mul_pos k0 c0)
  linarith only [one, two', sc, short']

theorem no_coupling (K : Coupling R S) (hR : Rᵀ * R = 1) (hS : Sᵀ * S = 1) : False := by
  -- Vertices of one triangle have different heights.
  have ties (i j : Fin 6) (ne : i ≠ j) (same : Same i j) :
      height (R 4) i ≠ height (R 4) j := by
    intro e
    have a := edge_le K hR hS i j
    rw [dist_same ne same, e] at a
    linarith [dist_mean_lt_three (K.row i) (K.row j) (K.pos i)]
  have unit : R 4 ⬝ᵥ R 4 = 1 := by
    have e : R * Rᵀ = 1 := mul_eq_one_comm.mp hR
    simpa [Matrix.mul_apply, dotProduct] using congrArg (fun A : M5 => A 4 4) e
  obtain ⟨σ, sig, A, C, T, B, Q, P, O⟩ := exists_sorted unit ties
  obtain ⟨I, J, k, N⟩ := exists_matched K hR hS sig O
  rcases O.CQ.eq_or_lt with e | lt
  · -- If the medians are tied, the edge `CQ` is horizontal.
    have s0 : σ ≠ 0 := by rcases sig with rfl | rfl <;> norm_num
    have e' : height (R 4) C = height (R 4) Q := mul_left_cancel₀ s0 e
    have opp : ¬ Same C Q := fun h => O.opp (O.sAC.trans (h.trans O.sBQ.symm))
    have a := edge_le K hR hS C Q
    rw [dist_opposite opp, e'] at a
    linarith [N.short]
  · exact not_sorted_of_lt K hR hS sig O lt N

/-- The convex hull of the six vertices is not Rupert. -/
theorem not_isRupert : ¬ IsRupertND (n := 5) vertices := by
  intro h
  obtain ⟨R, S, hR, hS, ⟨K⟩⟩ := exists_coupling h
  exact no_coupling K hR hS

theorem isNopert : IsNopertND (n := 5) vertices := ⟨affineSpan_vertices, not_isRupert⟩

end Simplex5
