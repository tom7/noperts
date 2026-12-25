module

public import TriTet6.TriTet6Select
public import TriTet6.TriTet6Score

/-!
# The 6-simplex is a nopert

Suppose there is a passage. The heights of the four selected vertices
`A < C ≤ Q < P` give two horizontal segments in the inner simplex: from `C` to a point of
the edge `AP`, and from `Q` to a point of the edge `CP`. Neither is longer than its
lift. But a weighted sum of the two squared lengths is smaller for the lifts, by the
score inequality.
-/

@[expose] public section

namespace TriTet6

open scoped Matrix RealInnerProductSpace
open NopertND

local notation "E6" => EuclideanSpace ℝ (Fin 6)
local notation "M6" => Matrix (Fin 6) (Fin 6) ℝ

variable {R S : M6}

/-! ## One segment -/

/-- The squared length of a segment to a point of an edge, in terms of the
squared distances. -/
theorem norm_segment {t : ℝ} (t0 : 0 < t) (t1 : t < 1) (x y p : E6) :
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
theorem segment_le_div (K : Coupling R S) (hR : Rᵀ * R = 1) (hS : Sᵀ * S = 1) (i j l : Fin 7)
    {t : ℝ} (t0 : 0 < t) (t1 : t < 1)
    (h : height (R 5) j = (1 - t) * height (R 5) i + t * height (R 5) l) :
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

theorem not_selected (K : Coupling R S) (hR : Rᵀ * R = 1) (hS : Sᵀ * S = 1) {s : ℝ}
    (hs : s ^ 2 = 4/3) {μ : Fin 7 → Fin 7} {A C Q P : Fin 7}
    (M : Modes (fun i => s * height (R 5) i) (fun i => 1/2 < K.a i (μ i)) μ)
    (bound : ∀ i j, Same i j → i ≠ j → (s * height (R 5) i - s * height (R 5) j) ^ 2 < 1 →
      ‖mean (K.a i) - mean (K.a j)‖ ^ 2 ≤
        3 - 3/2 * ((1 - K.a i (μ i)) + (1 - K.a j (μ j))))
    (O : Selected (fun i => s * height (R 5) i) (fun i => 1/2 < K.a i (μ i)) μ A C Q P) :
    False := by
  have s0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have AC := O.AC
  have QP := O.QP
  have ord := O.half
  have nAC : A ≠ C := fun e => AC.ne (by rw [e])
  have nQP : Q ≠ P := fun e => QP.ne (by rw [e])
  obtain ⟨-, mC, -, sIJ⟩ := M.edge A C O.sAC nAC O.long
  have short : ‖mean (K.a C) - mean (K.a Q)‖ ^ 2 < 841/392 :=
    dist_mean_opposite (K.row C) (K.row Q) (K.pos C) O.modes mC O.mQ
  have N : Matched (K.a A) (K.a C) (K.a Q) (μ A) (μ C) (μ Q) :=
    ⟨sIJ, fun h => O.modes (sIJ.symm.trans h), O.mQ, bound A C O.sAC nAC O.long⟩
  -- If the heights of `C` and `Q` are equal, the edge `CQ` is not shortened.
  rcases O.CQ.eq_or_lt with e | lt
  · have a := edge_scaled K hR hS hs C Q
    have e' : s * height (R 5) C = s * height (R 5) Q := e
    rw [dist_opposite O.opp, e'] at a
    linarith
  obtain ⟨ρ0, ρ1, hρ⟩ := exists_param AC (lt.trans QP)
  obtain ⟨u0, u1, hu⟩ := exists_param lt QP
  have half : (s * height (R 5) C - s * height (R 5) A) /
      (s * height (R 5) P - s * height (R 5) A) ≤ 1/2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  set ρ := (s * height (R 5) C - s * height (R 5) A) / (s * height (R 5) P - s * height (R 5) A)
  set u := (s * height (R 5) Q - s * height (R 5) C) / (s * height (R 5) P - s * height (R 5) C)
  have one := segment_le_div K hR hS A C P ρ0 ρ1
    (mul_left_cancel₀ s0 (hρ.trans (by ring)))
  have two := segment_le_div K hR hS C Q P u0 u1
    (mul_left_cancel₀ s0 (hu.trans (by ring)))
  -- The lengths of the inner edges.
  have oCP : ¬ Same C P := fun h => O.opp (h.trans O.sQP.symm)
  have oAP : ¬ Same A P := fun h => oCP (O.sAC.symm.trans h)
  rw [dist_same nAC.symm O.sAC.symm, dist_opposite oCP, dist_opposite oAP] at one
  rw [dist_opposite fun h => O.opp h.symm, dist_same nQP O.sQP, dist_opposite oCP] at two
  have b1 : 1 ≤ 1 / (1 - ρ) := (one_le_div (by linarith)).mpr (by linarith)
  have c0 : 0 < 1 / u := by positivity
  have d1 : 1 ≤ 1 / (1 - u) := (one_le_div (by linarith)).mpr (by linarith)
  have sc := score (K.row A) (K.row C) (K.row Q) (K.row P) N
    (l := (1 + 1 / (1 - ρ)) * (1 / (1 - u))) ρ0 half (by nlinarith)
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
  -- Vertices of one group have different heights.
  have ties (i j : Fin 7) (ne : i ≠ j) (same : Same i j) :
      height (R 5) i ≠ height (R 5) j := by
    intro e
    have a := edge_le K hR hS i j
    rw [dist_same ne same, e] at a
    linarith [dist_mean_lt_three (K.row i) (K.row j) (K.pos i)]
  have unit : R 5 ⬝ᵥ R 5 = 1 := by
    have e : R * Rᵀ = 1 := mul_eq_one_comm.mp hR
    simpa [Matrix.mul_apply, dotProduct] using congrArg (fun A : M6 => A 5 5) e
  have hs : (2 / √3) ^ 2 = (4/3 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs' : (-(2 / √3)) ^ 2 = (4/3 : ℝ) := by rw [neg_sq, hs]
  obtain ⟨μ, M, bound⟩ := exists_modes K hR hS hs
  obtain ⟨a, b, c, d, e, f, g, O⟩ := exists_sorted unit hs ties
  have n (i) : -(2 / √3 * height (R 5) i) = -(2 / √3) * height (R 5) i := (neg_mul _ _).symm
  rcases exists_selected O M with ⟨A, C, Q, P, W⟩ | ⟨A, C, Q, P, W⟩
  · exact not_selected K hR hS hs M bound W
  · have M' := M.neg
    simp only [n] at W M'
    refine not_selected K hR hS hs' M' (fun i j sm ne h => bound i j sm ne ?_) W
    linarith [show (-(2 / √3) * height (R 5) i - -(2 / √3) * height (R 5) j) ^ 2 =
      (2 / √3 * height (R 5) i - 2 / √3 * height (R 5) j) ^ 2 by ring]

/-- The convex hull of the seven vertices is not Rupert. -/
theorem not_isRupert : ¬ IsRupertND (n := 6) vertices := by
  intro h
  obtain ⟨R, S, hR, hS, ⟨K⟩⟩ := exists_coupling h
  exact no_coupling K hR hS

theorem isNopert : IsNopertND (n := 6) vertices := ⟨affineSpan_vertices, not_isRupert⟩

end TriTet6
