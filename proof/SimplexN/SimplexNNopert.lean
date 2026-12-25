module

public import SimplexN.SimplexNLift
public import SimplexN.SimplexNScore
public import Simplex5.Simplex5Nopert

/-!
# A simplex nopert in every dimension from five on

`exists_nopert`: for every `n ≥ 5` there are `n + 1` points in ℝⁿ whose hull is a
nopert. The last part of the proof follows `Simplex5Nopert`: the sorted heights
`A < C ≤ Q < P` give horizontal segments from `C` to the edge `AP`, and from `Q` to the
edge `CP`. Neither is longer than its lift, but a weighted sum of the two squared
lengths is smaller for the lifts.
-/

@[expose] public section

namespace SimplexN

open scoped Matrix
open NopertND
open Simplex5 (Same Sorted height exists_param exists_sorted)

local notation "E" n => EuclideanSpace ℝ (Fin n)

variable {k : ℕ}

/-! ## One segment -/

/-- The squared length of a segment to a point of an edge, in terms of the
squared distances. -/
theorem norm_segment {m : ℕ} {t : ℝ} (t0 : 0 < t) (t1 : t < 1) (x y p : E m) :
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
theorem segment_le_div (K : Coupling k) (i j l : Fin 6)
    {t : ℝ} (t0 : 0 < t) (t1 : t < 1)
    (h : height K.u j = (1 - t) * height K.u i + t * height K.u l) :
    1/t * ‖Simplex5.vertex j - Simplex5.vertex i‖ ^ 2 +
        1/(1 - t) * ‖Simplex5.vertex j - Simplex5.vertex l‖ ^ 2 -
        ‖Simplex5.vertex i - Simplex5.vertex l‖ ^ 2 ≤
      1/t * ‖mean (K.w j) - mean (K.w i)‖ ^ 2 + 1/(1 - t) * ‖mean (K.w j) - mean (K.w l)‖ ^ 2 -
        ‖mean (K.w i) - mean (K.w l)‖ ^ 2 := by
  rw [← norm_segment t0 t1, ← norm_segment t0 t1]
  exact div_le_div_of_nonneg_right (K.segment_le j i l t h)
    (mul_nonneg t0.le (by linarith))

/-! ## The contradiction -/

theorem not_sorted_of_lt (K : Coupling k)
    {σ : ℝ} (sig : σ = 1 ∨ σ = -1) {A C T B Q P I J L : Fin 6}
    (O : Sorted (fun i => σ * height K.u i) A C T B Q P)
    (lt : σ * height K.u C < σ * height K.u Q)
    (N : Matched (K.w A) (K.w C) (K.w Q) I J L) : False := by
  have s0 : σ ≠ 0 := by rcases sig with rfl | rfl <;> norm_num
  have AC := O.AC
  have QP := O.QP
  have ord : σ * height K.u C - σ * height K.u A ≤
      σ * height K.u P - σ * height K.u Q := by
    obtain ⟨r, s, f, sh, -⟩ := O.shape
    exact sh.order
  obtain ⟨ρ0, ρ1, hρ⟩ := exists_param AC (lt.trans QP)
  obtain ⟨u0, u1, hu⟩ := exists_param lt QP
  have half : (σ * height K.u C - σ * height K.u A) /
      (σ * height K.u P - σ * height K.u A) ≤ 1/2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  set ρ := (σ * height K.u C - σ * height K.u A) / (σ * height K.u P - σ * height K.u A)
  set u := (σ * height K.u Q - σ * height K.u C) / (σ * height K.u P - σ * height K.u C)
  have one := segment_le_div K A C P ρ0 ρ1
    (mul_left_cancel₀ s0 (hρ.trans (by ring)))
  have two := segment_le_div K C Q P u0 u1
    (mul_left_cancel₀ s0 (hu.trans (by ring)))
  -- The lengths of the inner edges.
  have nAC : C ≠ A := fun e => AC.ne (by rw [e])
  have nQP : Q ≠ P := fun e => QP.ne (by rw [e])
  have oAP : ¬ Same A P := fun h => O.opp (h.trans O.sBP.symm)
  have oCP : ¬ Same C P := fun h => oAP (O.sAC.trans h)
  have oQC : ¬ Same Q C := fun h => O.opp (O.sAC.trans (O.sBQ.trans h).symm)
  rw [Simplex5.dist_same nAC O.sAC.symm, Simplex5.dist_opposite oCP,
    Simplex5.dist_opposite oAP] at one
  rw [Simplex5.dist_opposite oQC, Simplex5.dist_same nQP (O.sBQ.symm.trans O.sBP),
    Simplex5.dist_opposite oCP] at two
  have b1 : 1 ≤ 1 / (1 - ρ) := (one_le_div (by linarith)).mpr (by linarith)
  have c0 : 0 < 1 / u := by positivity
  have d1 : 1 ≤ 1 / (1 - u) := (one_le_div (by linarith)).mpr (by linarith)
  have sc := score (K.row A) (K.row C) (K.row Q) (K.row P) N
    (l := (1 + 1 / (1 - ρ)) * (1 / (1 - u))) ρ0 half (by nlinarith)
  have short := N.short
  rw [norm_sub_rev] at short
  rw [norm_sub_rev (mean (K.w C)) (mean (K.w A))] at one
  -- With these weights the distances from `C` to `P` cancel except for `-1`.
  set b := 1 / (1 - ρ)
  set c := 1 / u
  set d := 1 / (1 - u)
  have k0 : 0 < 1 + b := by linarith
  have two' := mul_le_mul_of_nonneg_left two k0.le
  have short' := mul_lt_mul_of_pos_left short (mul_pos k0 c0)
  linarith only [one, two', sc, short']

theorem no_coupling (K : Coupling k) : False := by
  -- Vertices of one triangle have different heights.
  have ties (i j : Fin 6) (ne : i ≠ j) (same : Same i j) :
      height K.u i ≠ height K.u j := by
    intro e
    have a := K.edge_le i j
    rw [Simplex5.dist_same ne same, e] at a
    linarith [dist_mean_lt_three (K.row i) (K.row j) (K.pos i)]
  obtain ⟨σ, sig, A, C, T, B, Q, P, O⟩ := exists_sorted K.unit ties
  obtain ⟨I, J, L, N⟩ := exists_matched K sig O
  rcases O.CQ.eq_or_lt with e | lt
  · -- If the medians are tied, the edge `CQ` is horizontal.
    have s0 : σ ≠ 0 := by rcases sig with rfl | rfl <;> norm_num
    have e' : height K.u C = height K.u Q := mul_left_cancel₀ s0 e
    have opp : ¬ Same C Q := fun h => O.opp (O.sAC.trans (h.trans O.sBQ.symm))
    have a := K.edge_le C Q
    rw [Simplex5.dist_opposite opp, e'] at a
    linarith [N.short]
  · exact not_sorted_of_lt K sig O lt N

/-! ## The theorems -/

/-- The convex hull of `solid k` is not Rupert. -/
theorem not_isRupert (k : ℕ) : ¬ IsRupertND (n := k + 5) (solid k) := fun h =>
  let ⟨K⟩ := exists_coupling h
  no_coupling K

/-- The simplex `solid k` in ℝᵏ⁺⁵ is a nopert. -/
theorem nopert (k : ℕ) : IsNopertND (n := k + 5) (solid k) := ⟨affineSpan_solid, not_isRupert k⟩

/-- **There is a nopert in every dimension from five on**, with `n + 1` vertices, the
fewest that a solid can have. -/
theorem exists_nopert (n : ℕ) (hn : 5 ≤ n) :
    ∃ V : Finset (E n), IsNopertND V ∧ V.card = n + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨solid k, nopert k, card k⟩

end SimplexN
