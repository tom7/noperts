module

public import Duopyramid.DuopyramidMirror

/-!
# Two steps of the square pyramid argument

See DuopyramidApex.md for the geometric matching and estimates.
-/

@[expose] public section

namespace TriangularDuopyramid

open scoped RealInnerProductSpace Matrix

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Rot" => Matrix (Fin 4) (Fin 4) ℝ

/-- For one convex combination, m is the largest aggregated weight and
D the variance. The two lower bounds on D give a uniform rounding cost. -/
theorem apex_rounding {m D cost : ℝ}
    (total : D < 0.24) (rough : 0.75 * (1-m) ≤ D)
    (sharp : 1.5*m*(1-m) ≤ D) (nonneg : 0 ≤ cost)
    (weighted : m * cost ≤ Real.sqrt (2/3) * D) :
    0.8 < m ∧ cost ≤ 25/24 * D := by
  have hm : 0.8 < m := by
    by_contra! h
    linarith only [sharp,total,mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ m - 0.2 by linarith only [total,rough])]
  have hs : Real.sqrt (2/3) ≤ 5/6 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hd : 0 ≤ D := by
    by_contra! h
    exact (mul_neg_of_pos_of_neg (by positivity : 0 < Real.sqrt (2/3)) h).not_ge
      ((mul_nonneg (by linarith only [hm] : 0 ≤ m) nonneg).trans weighted)
  exact ⟨hm, by linarith only [mul_le_mul_of_nonneg_right hm.le nonneg,
    weighted, mul_le_mul_of_nonneg_right hs hd]⟩

/-- d and d₀ are the actual and limiting displacements to another
vertex. q and q₀ are P(x+v) and twice the horizontal part of the
matched reference vertex. -/
theorem apex_base_slope (d d₀ q q₀ : E3)
    (ref : ⟪d₀,q₀⟫ ≤ -1.5) (size : ‖q₀‖ ≤ 1.75)
    (err : ‖d-d₀‖ ≤ 0.04) (diam : ‖d‖ ≤ 2.04)
    (tilt : ‖q-q₀‖ ≤ 0.455) : ⟪d,q⟫ ≤ -0.48 := by
  have a := ((le_abs_self _).trans (abs_real_inner_le_norm (d-d₀) q₀)).trans
    (mul_le_mul err size (norm_nonneg _) (by norm_num))
  have b := ((le_abs_self _).trans (abs_real_inner_le_norm d (q-q₀))).trans
    (mul_le_mul diam tilt (norm_nonneg _) (by norm_num))
  rw [inner_sub_left] at a
  rw [inner_sub_right] at b
  linarith only [ref,a,b]


/-- X and V are already projected onto the plane perpendicular to the
sum of the four apex vectors. The apex rows are 0 and 3. -/
theorem apex_energy (X V : Fin 6 → E3)
    (hx : X 0 + X 1 + X 2 = X 3 + X 4 + X 5)
    (hv : V 0 + V 1 + V 2 = V 3 + V 4 + V 5)
    (cancel : X 0 + X 3 = -(V 0 + V 3))
    (small : ‖X 0 - X 3‖ + ‖V 0 - V 3‖ ≤ 0.33)
    (β : Fin 6 → ℝ)
    (base : ∀ i : Fin 6, i ≠ 0 → i ≠ 3 →
      ‖X i - V i‖ ≤ 2.04 * β i ∧ ‖X i‖^2 - ‖V i‖^2 ≤ -0.48 * β i) :
    (∑ i, ‖X i‖^2) - (∑ i, ‖V i‖^2) ≤ -0.14 * (β 1 + β 2 + β 4 + β 5) := by
  let d := fun i => X i - V i
  let b := β 1 + β 2 + β 4 + β 5
  have eq : (X 0 - X 3) - (V 0 - V 3) = d 4 + d 5 - (d 1 + d 2) := by
    dsimp [d]
    calc
      _ = (X 0 + X 1 + X 2) - (V 0 + V 1 + V 2) - X 3 + V 3 -
            (X 1 - V 1 + (X 2 - V 2)) := by abel
      _ = _ := by rw [hx, hv]; abel
  obtain ⟨h1,g1⟩ := base 1 (by decide) (by decide)
  obtain ⟨h2,g2⟩ := base 2 (by decide) (by decide)
  obtain ⟨h4,g4⟩ := base 4 (by decide) (by decide)
  obtain ⟨h5,g5⟩ := base 5 (by decide) (by decide)
  have err : ‖(X 0 - X 3) - (V 0 - V 3)‖ ≤ 2.04 * b := by
    rw [eq]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    dsimp [d,b]
    linarith only [h1,h2,h4,h5]
  have hb : 0 ≤ b := by linarith only [err, norm_nonneg ((X 0 - X 3) - (V 0 - V 3))]
  have prod := mul_le_mul ((norm_sub_norm_le _ _).trans err) small
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (show 0 ≤ 2.04*b by positivity)
  have px := parallelogram_law_with_norm ℝ (X 0) (X 3)
  have pv := parallelogram_law_with_norm ℝ (V 0) (V 3)
  rw [cancel, norm_neg] at px
  rw [Fin.sum_univ_six, Fin.sum_univ_six]
  dsimp [b] at prod hb
  linarith only [px,pv,prod,hb,g1,g2,g4,g5]

/-- The squared chord distance to the nearer sign of the unit cross
edge is 2 - 2 |dot| / √8. This reduces the entire band to the local
square pyramid estimate. -/
theorem band_of_apex {R : Rot} (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    {s : ℝ} {t : E3} {p : Fin 6 → E3} (hc : Configuration R s t p)
    (local_bound : ∀ i j : Fin 6, i.val < 3 → 3 ≤ j.val →
      2 - 2 * (|⟪axis R, vertex i - vertex j⟫| / Real.sqrt 8) ≤ 1/5000 → s ≤ 1)
    (band : |tiltA (axis R) - tiltB (axis R)| ≤ 1/15001) : s ≤ 1 := by
  by_contra! hs
  obtain ⟨i,j,hi,hj,h⟩ := near_cross_edge hr hc hs
  apply hs.not_ge
  apply local_bound i j hi hj
  unfold lineGap at h
  let z := |⟪axis R, vertex i - vertex j⟫| / Real.sqrt 8
  have hz : 0 ≤ z := by unfold z; positivity
  have sqz : z^2 = ⟪axis R, vertex i - vertex j⟫^2 / 8 := by
    unfold z
    rw [div_pow, sq_abs, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
  have lower : 9999/10000 ≤ z := by
    by_contra! e
    linarith only [h,band,sqz,mul_pos (sub_pos.mpr e) (show 0 < 9999/10000 + z by positivity)]
  change 2 - 2*z ≤ 1/5000
  linarith only [lower]

end TriangularDuopyramid
