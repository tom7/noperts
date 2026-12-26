module

public import MathlibSubset
public import SeptopertFamilyWithin.Rule

/-!
# A rule that passes opens the solids

If a rule and the rays of a cone pass the tests, every displacement `x ≠ 0` of the cone that is not longer than 2400 opens all solids of the box, with room for
the terms of higher order (`opensWithin_of_rulePasses`).
-/

@[expose] public section

namespace NearSept.Within
open Minimality NearSept.Cube NearSept.Bound SymOpen DoubleDescription
open scoped RealInnerProductSpace

/-! ## The terms of higher order -/

/-- The length of a displacement. -/
noncomputable def dispLen (x : Fin 6 → ℝ) : ℝ := √(∑ q, x q ^ 2)

theorem dispLen_nonneg (x : Fin 6 → ℝ) : 0 ≤ dispLen x := Real.sqrt_nonneg _

theorem dispLen_sq (x : Fin 6 → ℝ) : dispLen x ^ 2 = ∑ q, x q ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem dispLen_le_sum (x : Fin 6 → ℝ) : dispLen x ≤ ∑ q, |x q| := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [dispLen_sq]
  simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun q => |x q|) fun _ _ => abs_nonneg _

/-- A combination of six vectors. -/
theorem norm_comb_le (x : Fin 6 → ℝ) {v : Fin 6 → ℝ³} {B : ℝ} (hB : 0 ≤ B) (h : ∑ q, ‖v q‖ ^ 2 ≤ B ^ 2) : ‖∑ q, x q • v q‖ ≤ B * dispLen x := by
  have h1 : ‖∑ q, x q • v q‖ ≤ ∑ q, |x q| * ‖v q‖ := (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun q _ => by rw [norm_smul, Real.norm_eq_abs])
  refine h1.trans (le_of_sq_le_sq ?_ (mul_nonneg hB (dispLen_nonneg x)))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun q => |x q|) fun q => ‖v q‖
  simp only [sq_abs] at h2
  rw [mul_pow, dispLen_sq, mul_comm (B ^ 2)]
  exact h2.trans (mul_le_mul_of_nonneg_left h (Finset.sum_nonneg fun _ _ => sq_nonneg _))

section
variable {w D K K₀ Ω Ω₀ T T₀ : ℝ³} {o₀ o' u' v r : ℝ}

/-- The velocity of a vertex in the picture: `K₀`, `Ω₀` and `T₀` belong to the center of the box, and `K`, `Ω` and `T` to a solid of the box. -/
theorem speed_le (hw : ‖w‖ ≤ 10050) (hK : ‖K‖ ≤ 140000000) (hK₀ : ‖K - K₀‖ ≤ 2300000) (h₀ : ‖Ω₀‖ ≤ o₀ * r) (h' : ‖Ω - Ω₀‖ ≤ o' * r)
    (hT : ‖T - T₀‖ ≤ u' * r) (h : ‖cross w (D + cross Ω₀ K₀ + T₀)‖ ≤ v * r) :
    ‖cross w (D + cross Ω K + T)‖ ≤ (v + (o' * 140000000 + o₀ * 2300000 + u') * 10050) * r := by
  have e : cross w (D + cross Ω K + T) = cross w (D + cross Ω₀ K₀ + T₀) + cross w (cross (Ω - Ω₀) K + cross Ω₀ (K - K₀) + (T - T₀)) := by
    rw [← cross_add_right]; congr 1
    ext k; fin_cases k <;> simp [cross] <;> ring
  have h1 := (norm_cross_le (Ω - Ω₀) K).trans (mul_le_mul h' hK (norm_nonneg _) ((norm_nonneg _).trans h'))
  have h2 := (norm_cross_le Ω₀ (K - K₀)).trans (mul_le_mul h₀ hK₀ (norm_nonneg _) ((norm_nonneg _).trans h₀))
  have h3 := (norm_add_le (cross (Ω - Ω₀) K + cross Ω₀ (K - K₀)) (T - T₀)).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) hT)
  have h4 := (norm_cross_le w _).trans (mul_le_mul hw h3 (norm_nonneg _) (by norm_num))
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add h h4).trans_eq ?_)
  ring
end

/-- The velocity `V` of a corner to the inside of the side `f`: it is enough that `N V` is greater than `κ` times the size `l` of the displacement. -/
theorem gain_of {w f V W : ℝ³} {N s κ o S r l : ℝ} (hN : 0 < N) (hs : 0 ≤ s) (ho : 0 ≤ o) (hS : 0 ≤ S) (hl : 0 < l) (hr : r ≤ l) (hW : N * ‖W‖ ≤ o * r)
    (hV : N * ‖cross w V‖ ≤ S * r) (hκ : o * 803 * (‖cross w f‖ + s * ‖w‖) + s * S < κ) (h : κ * l ≤ N * det3 f V w) : Gain w 803 s ‖W‖ f V := by
  have hA : 0 ≤ ‖cross w f‖ + s * ‖w‖ := by positivity
  have h1 := mul_le_mul_of_nonneg_right (hW.trans (mul_le_mul_of_nonneg_left hr ho)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 803) hA)
  have h2 := mul_le_mul_of_nonneg_left (hV.trans (mul_le_mul_of_nonneg_left hr hS)) hs
  have h3 := mul_lt_mul_of_pos_right hκ hl
  refine lt_of_mul_lt_mul_left (a := N) ?_ hN.le
  linarith

/-! ## Vectors of integers and of polynomials -/

/-- The value of a vector of polynomials. -/
noncomputable def polyVec (t : Fin 3 → ℝ) (P : Fin 3 → Poly) : ℝ³ := realVec fun i => value t (P i)

theorem realVec_cross (u v : Fin 3 → ℝ) : realVec (crossProduct u v) = cross (realVec u) (realVec v) := by
  ext k; fin_cases k <;> simp [realVec, cross_apply, cross]

theorem inner_realVec (u v : Fin 3 → ℝ) : ⟪realVec u, realVec v⟫ = dotProduct u v := by
  simp [realVec, Matrix.vec3_dotProduct, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem intVec_cross (u v : Fin 3 → ℤ) : intVec (crossProduct u v) = cross (intVec u) (intVec v) := by
  rw [intVec, intVec, intVec, ← realVec_cross]; congr 1; exact map_crossProduct (Int.castRingHom ℝ) u v

theorem polyVec_cross (t : Fin 3 → ℝ) (u v : Fin 3 → Poly) : polyVec t (crossProduct u v) = cross (polyVec t u) (polyVec t v) := by
  rw [polyVec, polyVec, polyVec, ← realVec_cross]; congr 1; exact map_crossProduct (value t) u v

theorem value_dot (t : Fin 3 → ℝ) (u v : Fin 3 → Poly) : value t (dotProduct u v) = ⟪polyVec t u, polyVec t v⟫ := by
  rw [polyVec, polyVec, inner_realVec, map_dotProduct]

theorem norm_intVec_sq (u : Fin 3 → ℤ) : ‖intVec u‖ ^ 2 = (dotProduct u u : ℤ) := by
  rw [← real_inner_self_eq_norm_sq, intVec, inner_realVec]; exact (map_dotProduct (Int.castRingHom ℝ) u u).symm

theorem norm_intVec_le {u : Fin 3 → ℤ} {n : ℕ} (h : dotProduct u u ≤ (n : ℤ) ^ 2) : ‖intVec u‖ ≤ n := by
  refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
  rw [norm_intVec_sq]; exact_mod_cast h

theorem polyVec_C (t : Fin 3 → ℝ) (u : Fin 3 → ℤ) : polyVec t (fun i => MvPolynomial.C (u i)) = intVec u := by
  simp only [polyVec, intVec, value_C]

theorem intVec_add (u v : Fin 3 → ℤ) : intVec (u + v) = intVec u + intVec v := by ext k; simp [intVec, realVec]
theorem intVec_sub (u v : Fin 3 → ℤ) : intVec (u - v) = intVec u - intVec v := by ext k; simp [intVec, realVec]
theorem intVec_smul (a : ℤ) (u : Fin 3 → ℤ) : intVec (a • u) = (a : ℝ) • intVec u := by ext k; simp [intVec, realVec]

theorem sum_norm_intVec {u : Fin 6 → Fin 3 → ℤ} {n : ℕ} (h : ∑ q, dotProduct (u q) (u q) ≤ (n : ℤ) ^ 2) : ∑ q, ‖intVec (u q)‖ ^ 2 ≤ (n : ℝ) ^ 2 := by
  simp only [norm_intVec_sq]; exact_mod_cast h

/-! ## The map -/

/-- The value of an affine function is close to its constant. -/
theorem affine_sub_sq_le {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) (u : Affine) : (value t u.poly - toInt u.const) ^ 2 ≤ 3 * u.slopeSqInt := by
  have h : ∀ i, t i ^ 2 ≤ 1 := fun i => (sq_le_one_iff_abs_le_one _).mpr (ht i)
  rw [Affine.poly, value_affine, Affine.slopeSqInt, show (toInt u.const + toInt u.x * t 0 + toInt u.y * t 1 + toInt u.z * t 2 - toInt u.const : ℝ) =
    toInt u.x * t 0 + toInt u.y * t 1 + toInt u.z * t 2 by ring]
  push_cast
  have m : ∀ (a : ℝ) i, (a * t i) ^ 2 ≤ a ^ 2 := fun a i => by rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) (h i)
  nlinarith [m (toInt u.x) 0, m (toInt u.y) 1, m (toInt u.z) 2, sq_nonneg (toInt u.x * t 0 - toInt u.y * t 1 : ℝ),
    sq_nonneg (toInt u.y * t 1 - toInt u.z * t 2 : ℝ),
    sq_nonneg (toInt u.x * t 0 - toInt u.z * t 2 : ℝ)]

theorem norm_sub_center_sq_le {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) (a b c : Affine) :
    ‖polyVec t ![a.poly, b.poly, c.poly] - intVec ![toInt a.const, toInt b.const, toInt c.const]‖ ^ 2 ≤ 3 *
      (a.slopeSqInt + b.slopeSqInt + c.slopeSqInt : ℤ) := by
  have e : polyVec t ![a.poly, b.poly, c.poly] - intVec ![toInt a.const, toInt b.const, toInt c.const] = realVec ![value t a.poly - toInt a.const,
    value t b.poly - toInt b.const, value t c.poly - toInt c.const] := by
    ext k; fin_cases k <;> simp [polyVec, intVec, realVec]
  rw [e, ← real_inner_self_eq_norm_sq, inner_realVec]
  have h1 := affine_sub_sq_le ht a; have h2 := affine_sub_sq_le ht b; have h3 := affine_sub_sq_le ht c
  simp only [Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  linarith

/-- A combination of the six deviations. -/
theorem norm_sum_sub_center_le {u : Fin 6 → ℝ³} {d : Fin 6 → ℤ} {n : ℕ} (h : ∀ q, ‖u q‖ ^ 2 ≤ 3 * (d q : ℝ)) (hn : (∑ q, d q) * 3 ≤ (n : ℤ) ^ 2)
    (x : Fin 6 → ℝ) :
    ‖∑ q, x q • u q‖ ≤ n * dispLen x := by
  refine norm_comb_le x (Nat.cast_nonneg n) ((Finset.sum_le_sum fun q _ => h q).trans ?_)
  rw [← Finset.mul_sum]
  have : (((∑ q, d q) * 3 : ℤ) : ℝ) ≤ ((n : ℤ) ^ 2 : ℤ) := by exact_mod_cast hn
  push_cast at this ⊢
  linarith

/-- The displacement of a vertex. -/
theorem oddD_eq (x : Fin 6 → ℝ) (c : Fin 7) : oddD (displacement1 x) (displacement4 x) c = ∑ q, x q • intVec (unitMove q c) := by
  ext k
  rw [Fin.sum_univ_six]
  fin_cases c <;> fin_cases k <;> simp [oddD, displacement1, displacement4, intVec, realVec, unitMove]

/-! ## The velocity to the inside of a side -/

section
variable (M : SolidFamily) (w : Fin 3 → ℤ) (N : ℕ) (m : Fin 6 → Motion) (t : Fin 3 → ℝ) (x : Fin 6 → ℝ)

/-- `N` times the angular velocity for the displacement `x`. -/
noncomputable def rotationAt : ℝ³ := ∑ q, x q • polyVec t (rotationPoly m q)

/-- `N` times the velocity for the displacement `x`. -/
noncomputable def velocityAt : ℝ³ := ∑ q, x q • (2 ^ 27 : ℝ) • polyVec t (velocityPoly m q)

theorem polyVec_edge (a b : ℕ) : polyVec t (edgePoly M a b) = M.solid t (fin7 b) - M.solid t (fin7 a) := by
  ext i; simp [polyVec, realVec, edgePoly, value_vertex]

theorem value_orientation (s : Side) : value t (orientationPoly M w s) = det3 (M.solid t (fin7 s.stop) - M.solid t (fin7 s.start))
    (M.solid t (fin7 s.point) - M.solid t (fin7 s.start)) (intVec w) := by
  rw [orientationPoly, value_dot, normalPoly, polyVec_cross, polyVec_C, polyVec_edge, polyVec_edge, det3_eq_right]

theorem value_insideSpeedPoly (q : Fin 6) (s : Side) : value t (insideSpeedPoly M w N m q s) = det3 (M.solid t (fin7 s.stop) - M.solid t (fin7 s.start))
    ((N : ℝ) • intVec (unitMove q s.point) + cross (polyVec t (rotationPoly m q)) (M.solid t (fin7 s.point)) + (2 ^ 27 : ℝ) • polyVec t (velocityPoly m q))
      (intVec w) := by
  have hn : polyVec t (normalPoly M w s) = cross (intVec w) (M.solid t (fin7 s.stop) - M.solid t (fin7 s.start)) :=
    by rw [normalPoly, polyVec_cross, polyVec_C, polyVec_edge]
  have hv : polyVec t (vertexPoly M (fin7 s.point)) = M.solid t (fin7 s.point) := by ext i; exact value_vertex M t _ i
  have e1 : polyVec t (fun i => MvPolynomial.C (N : ℤ) * (onePoly * onePoly) * normalPoly M w s i) = (N : ℝ) • polyVec t (normalPoly M w s) := by
    ext i; simp [polyVec, realVec, value_one]
  have e2 : polyVec t (scaledNormal M w s) = (2 ^ 27 : ℝ) • polyVec t (normalPoly M w s) := by
    ext i; simp only [polyVec, realVec, scaledNormal, map_mul, value_one, value_C]; norm_num
  rw [insideSpeedPoly, map_add, map_add, displacementTerm, value_dot, value_dot, value_dot, e1, e2, polyVec_C, momentPoly, polyVec_cross, hv, hn, det3_eq_right]
  generalize cross (intVec w) _ = n
  simp only [cross, PiLp.inner_apply, Fin.sum_univ_three]; simp; ring

/-- The sum is the velocity of the point to the inside of the side, for the displacement `x`. -/
theorem sum_insideSpeedPoly (s : Side) (hs : s.point < 7) : ∑ q, x q * value t (insideSpeedPoly M w N m q s) = det3
    (M.solid t (fin7 s.stop) - M.solid t (fin7 s.start))
    ((N : ℝ) • oddD (displacement1 x) (displacement4 x) (fin7 s.point) + cross (rotationAt m t x) (M.solid t (fin7 s.point)) + velocityAt m t x)
      (intVec w) := by
  have e : (N : ℝ) • oddD (displacement1 x) (displacement4 x) (fin7 s.point) + cross (rotationAt m t x) (M.solid t (fin7 s.point)) + velocityAt m t x =
      ∑ q, x q • ((N : ℝ) • intVec (unitMove q s.point) + cross (polyVec t (rotationPoly m q)) (M.solid t (fin7 s.point)) +
        (2 ^ 27 : ℝ) • polyVec t (velocityPoly m q)) := by
    rw [oddD_eq, fin7_val hs, rotationAt, velocityAt]
    simp only [Fin.sum_univ_six]
    ext k; fin_cases k <;> simp [cross] <;> ring
  rw [e, det3_eq_right, inner_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [value_insideSpeedPoly, det3_eq_right, inner_smul_right]
end

/-! ## The cone -/

theorem rayVec_apply (r : Ray) (q : Fin 6) : (rayVec r).vec q = coord r q := by fin_cases q <;> rfl

/-- An inequality for a linear form and the sum of the absolute values holds on a cone if it holds for the rays. -/
theorem hull_le {l : List Ray} {κ : ℝ} {f : Fin 6 → ℝ} (hκ : 0 ≤ κ) {K : List Int6} (hG : ∀ r ∈ l, GoodRay K r)
    (h : ∀ r ∈ l, κ * r.size ≤ ∑ q : Fin 6, (coord r q : ℝ) * f q)
    {x : Fin 6 → ℝ} (hx : Hull (rayVectors l) x) : κ * ∑ q, |x q| ≤ ∑ q, x q * f q := by
  induction hx with
  | zero => simp
  | @add c _ x hc hr _ ih =>
    obtain ⟨r, hr, rfl⟩ := hr
    have h1 : ∑ q : Fin 6, |(coord r q : ℝ)| ≤ r.size := by
      have := (hG r hr).size
      rw [Fin.sum_univ_six]; exact_mod_cast this
    have h2 : ∑ q, |(c • (rayVec r).vec + x) q| ≤ c * r.size + ∑ q, |x q| := by
      calc _ ≤ ∑ q : Fin 6, (c * |(coord r q : ℝ)| + |x q|) := Finset.sum_le_sum fun q _ => by
            rw [Pi.add_apply, Pi.smul_apply, rayVec_apply, smul_eq_mul]
            exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hc])
        _ ≤ _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; exact add_le_add_left (mul_le_mul_of_nonneg_left h1 hc) _
    have h3 : ∑ q, (c • (rayVec r).vec + x) q * f q = c * ∑ q : Fin 6, (coord r q : ℝ) * f q + ∑ q, x q * f q := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by rw [Pi.add_apply, Pi.smul_apply, rayVec_apply, smul_eq_mul]; ring
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_left h2 hκ
    have h5 := mul_le_mul_of_nonneg_left (h r hr) hc
    linarith

/-- The size of a displacement that is not 0 is positive. -/
theorem sum_abs_pos {x : Fin 6 → ℝ} (h : x ≠ 0) : 0 < ∑ q, |x q| := by
  obtain ⟨q, hq⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨q, Finset.mem_univ _, abs_pos.mpr hq⟩

/-! ## The theorem -/

theorem fin7_coe (c : Fin 7) : fin7 c = c := by simp [fin7]

section
variable {M : SolidFamily} {D : RuleData} {R : InsideSpeeds} (hM : VerticesOK M) (H : RulePasses M D R) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1)
include H

theorem RulePasses.norm_w : 9950 ≤ ‖intVec D.view‖ ∧ ‖intVec D.view‖ ≤ 10050 := by
  have h1 : ((9950 ^ 2 : ℤ) : ℝ) ≤ ‖intVec D.view‖ ^ 2 := by rw [norm_intVec_sq]; exact_mod_cast H.view_length.1
  exact ⟨le_of_sq_le_sq (by exact_mod_cast h1) (norm_nonneg _), norm_intVec_le (n := 10050) (by exact_mod_cast H.view_length.2)⟩

/-- The angular velocity in the center of the box. -/
theorem RulePasses.norm_rot₀ (x : Fin 6 → ℝ) : ‖∑ q, x q • intVec (centerRotation D.map q)‖ ≤ D.rot₀ * dispLen x :=
    norm_comb_le x (Nat.cast_nonneg _) (sum_norm_intVec H.sum_rot₀)

include ht in
theorem RulePasses.norm_rot' (x : Fin 6 → ℝ) : ‖rotationAt D.map t x - ∑ q, x q • intVec (centerRotation D.map q)‖ ≤ D.rot' * dispLen x := by
  rw [rotationAt, ← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  exact norm_sum_sub_center_le (fun q => norm_sub_center_sq_le ht _ _ _) H.sum_rot' x

include ht in
theorem RulePasses.norm_rot (x : Fin 6 → ℝ) : ‖rotationAt D.map t x‖ ≤ (D.rot₀ + D.rot') * dispLen x := by
  have h := norm_add_le (∑ q, x q • intVec (centerRotation D.map q)) (rotationAt D.map t x - ∑ q, x q • intVec (centerRotation D.map q))
  rw [add_sub_cancel] at h
  linarith [H.norm_rot₀ x, H.norm_rot' ht x]

include ht in
theorem RulePasses.norm_tra' (x : Fin 6 → ℝ) : ‖velocityAt D.map t x - ∑ q, x q • (2 ^ 27 : ℝ) • intVec (centerVelocity D.map q)‖ ≤ (D.tra' * 2 ^ 27 : ℝ) *
    dispLen x := by
  have e : velocityAt D.map t x - ∑ q, x q • (2 ^ 27 : ℝ) • intVec (centerVelocity D.map q) = (2 ^ 27 : ℝ) • ∑ q, x q •
    (polyVec t (velocityPoly D.map q) - intVec (centerVelocity D.map q)) := by
    rw [velocityAt, ← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ => by module
  have h := norm_sum_sub_center_le (fun q => norm_sub_center_sq_le ht (D.map q).u (D.map q).v (D.map q).w) H.sum_tra' x
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc _ ≤ (2 ^ 27 : ℝ) * (D.tra' * dispLen x) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

include hM ht in
/-- The velocity of a vertex in the picture. -/
theorem RulePasses.norm_vel (x : Fin 6 → ℝ) (c : Fin 7) :
    ‖cross (intVec D.view) ((D.N : ℝ) • oddD (displacement1 x) (displacement4 x) c + cross (rotationAt D.map t x) (M.solid t c) + velocityAt D.map t x)‖ ≤
      D.speed c * dispLen x := by
  obtain ⟨v, hv, hS⟩ := H.speed_eq c
  have h0 : ‖cross (intVec D.view) ((D.N : ℝ) • oddD (displacement1 x) (displacement4 x) c + cross (∑ q, x q • intVec (centerRotation D.map q))
    (intVec (centerVertex M c)) + ∑ q, x q • (2 ^ 27 : ℝ) • intVec (centerVelocity D.map q))‖ ≤
      v * dispLen x := by
    have e : cross (intVec D.view) ((D.N : ℝ) • oddD (displacement1 x) (displacement4 x) c + cross (∑ q, x q • intVec (centerRotation D.map q))
      (intVec (centerVertex M c)) + ∑ q, x q • (2 ^ 27 : ℝ) • intVec (centerVelocity D.map q)) =
        ∑ q, x q • intVec (centerSpeed M D.view D.N D.map q c) := by
      simp only [centerSpeed, intVec_cross, intVec_add, intVec_smul, oddD_eq, Fin.sum_univ_six]
      push_cast
      ext k; fin_cases k <;> simp [cross] <;> ring
    rw [e]
    exact norm_comb_le x (Nat.cast_nonneg _) (sum_norm_intVec hv)
  refine (speed_le H.norm_w.2 (norm_solid_le hM ht c) (norm_solid_sub_le hM ht c) (H.norm_rot₀ x) (H.norm_rot' ht x) (H.norm_tra' ht x) h0).trans_eq ?_
  rw [hS]; push_cast; ring

include hM ht in
theorem RulePasses.stays {r : Side} (hr : r ∈ triangles D.outline 0) : Stays (M.solid t) (intVec D.view) D.reach (fin7 r.point) (fin7 r.start)
    (fin7 r.stop) := by
  have h := H.oriented r hr t ht
  rw [value_orientation] at h
  have hd : ∀ a b, ‖cross (intVec D.view) (M.solid t b - M.solid t a)‖ ≤ 10050 * 280000000 := fun a b =>
    (norm_cross_le _ _).trans (mul_le_mul H.norm_w.2 ((norm_sub_le _ _).trans (by linarith [norm_solid_le hM ht a, norm_solid_le hM ht b])) (norm_nonneg _)
      (by norm_num))
  have hs : (0 : ℝ) ≤ D.reach := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left (add_le_add (hd (fin7 r.start) (fin7 r.stop)) (hd (fin7 r.start) (fin7 r.point))) (mul_nonneg zero_le_two hs)
  have h2 := mul_le_mul_of_nonneg_left H.norm_w.2 (sq_nonneg (2 * (D.reach : ℝ)))
  unfold Stays
  nlinarith

/-! ### The motion -/

omit H in
variable (D t) in
/-- The angular velocity for the displacement `x`. -/
noncomputable def RuleData.rotation (x : Fin 6 → ℝ) : ℝ³ := (D.N : ℝ)⁻¹ • rotationAt D.map t x

omit H in
variable (D t) in
/-- The velocity for the displacement `x`. -/
noncomputable def RuleData.translation (x : Fin 6 → ℝ) : ℝ³ := (D.N : ℝ)⁻¹ • velocityAt D.map t x

theorem RulePasses.smul_velocity (x : Fin 6 → ℝ) (c : Fin 7) : (D.N : ℝ) • velocity (M.solid t) x (D.rotation t x) (D.translation t x) c =
    (D.N : ℝ) • oddD (displacement1 x) (displacement4 x) c + cross (rotationAt D.map t x) (M.solid t c) + velocityAt D.map t x := by
  have hN : (D.N : ℝ) ≠ 0 := by exact_mod_cast H.N_pos.ne'
  simp only [velocity, RuleData.rotation, RuleData.translation, cross_smul_left', smul_add, smul_inv_smul₀ hN]

include ht in
theorem RulePasses.norm_rotation (x : Fin 6 → ℝ) : (D.N : ℝ) * ‖D.rotation t x‖ ≤ (D.rot₀ + D.rot') * dispLen x := by
  have hN : (D.N : ℝ) ≠ 0 := by exact_mod_cast H.N_pos.ne'
  rw [RuleData.rotation, norm_smul, norm_inv, Real.norm_natCast, mul_inv_cancel_left₀ hN]
  exact H.norm_rot ht x

include hM ht in
theorem RulePasses.norm_velocity (x : Fin 6 → ℝ) (c : Fin 7) :
    (D.N : ℝ) * ‖cross (intVec D.view) (velocity (M.solid t) x (D.rotation t x) (D.translation t x) c)‖ ≤ D.speed c * dispLen x := by
  have h := H.norm_vel hM ht x c
  rwa [← H.smul_velocity, cross_smul_right, norm_smul, Real.norm_natCast] at h

include hM ht in
/-- The length of a side in the picture. -/
theorem RulePasses.side_length_le (a b : Fin 7) {v : ℕ}
    (h : crossProduct D.view (centerVertex M b - centerVertex M a) ⬝ᵥ crossProduct D.view (centerVertex M b - centerVertex M a) ≤ (v : ℤ) ^ 2) :
    ‖cross (intVec D.view) (M.solid t b - M.solid t a)‖ ≤ v + 10050 * 4600000 := by
  have h1 := norm_intVec_le h
  rw [intVec_cross, intVec_sub] at h1
  have h2 : ‖(M.solid t b - intVec (centerVertex M b)) - (M.solid t a - intVec (centerVertex M a))‖ ≤ 4600000 :=
    (norm_sub_le _ _).trans (by linarith [norm_solid_sub_le hM ht b, norm_solid_sub_le hM ht a])
  have h3 := (norm_cross_le (intVec D.view) _).trans (mul_le_mul H.norm_w.2 h2 (norm_nonneg _) (by norm_num))
  have h4 := norm_add_le (cross (intVec D.view) (intVec (centerVertex M b) - intVec (centerVertex M a)))
    (cross (intVec D.view) ((M.solid t b - intVec (centerVertex M b)) - (M.solid t a - intVec (centerVertex M a))))
  rw [← cross_add_right, show intVec (centerVertex M b) - intVec (centerVertex M a) +
    ((M.solid t b - intVec (centerVertex M b)) - (M.solid t a - intVec (centerVertex M a))) =
    M.solid t b - M.solid t a by abel] at h4
  linarith

section
variable {K : List Int6} {l : List Ray} (hG : ∀ r ∈ l, GoodRay K r) (hl : leafOK R l = true) {x : Fin 6 → ℝ} (h0 : x ≠ 0) (hx : Hull (rayVectors l) x)
include hM ht hG hl h0 hx

/-- The corners move to the inside of their sides. -/
theorem RulePasses.gain {r : Side} (hr : r ∈ cornerSides D.outline 0) :
    Gain (intVec D.view) 803 D.reach ‖D.rotation t x‖ (M.solid t (fin7 r.stop) - M.solid t (fin7 r.start))
    (velocity (M.solid t) x (D.rotation t x) (D.translation t x) (fin7 r.point)) := by
  have hN : (0 : ℝ) < D.N := by exact_mod_cast H.N_pos
  have hc := (cornerSides_ok H.outline_ok r hr).1
  obtain ⟨v, hv, hκ⟩ := H.margin_eq r hr
  have h1 := hull_le (Nat.cast_nonneg (D.margin r)) hG (fun ρ hρ => leafOK_spec hM H.view_le
    (by rw [Nat.abs_cast]; exact_mod_cast H.N_le) H.map_small H.margin_le H.speeds hG hl ρ hρ r hr t ht) hx
  rw [sum_insideSpeedPoly M D.view D.N D.map t x r hc, ← H.smul_velocity, det3_eq_right, inner_smul_right, ← det3_eq_right] at h1
  refine gain_of hN (Nat.cast_nonneg D.reach) (by positivity) (Nat.cast_nonneg (D.speed r.point)) (sum_abs_pos h0) (dispLen_le_sum x) (H.norm_rotation ht x)
    (by have := H.norm_velocity hM ht x (fin7 r.point); rwa [fin7_val hc] at this) ?_ h1
  have h2 := mul_le_mul_of_nonneg_left (add_le_add (H.side_length_le hM ht _ _ hv) (mul_le_mul_of_nonneg_left H.norm_w.2 (Nat.cast_nonneg (α := ℝ) D.reach)))
    (show (0 : ℝ) ≤ (D.rot₀ + D.rot') * 803 by positivity)
  rw [hκ]; push_cast
  linarith

/-- **Soundness of the tests of a rule and of the rays.** -/
theorem opensWithin_of_rulePasses (hn : dispLen x ≤ 2400) : OpensWithin 800 (M.solid t) x := by
  have hN : (0 : ℝ) < D.N := by exact_mod_cast H.N_pos
  refine ⟨intVec D.view, D.rotation t x, D.translation t x, fun c => (holdAt D.outline c).toHold, D.reach, by linarith [H.norm_w.1], ?_,
    fun c => ?_, fun c => ?_, fun c => ?_⟩
  · have h1 := (H.norm_rotation ht x).trans (mul_le_mul_of_nonneg_left hn (by positivity))
    have h2 : ((D.rot₀ : ℝ) + D.rot') * (2400 * 2048) ≤ D.N := by exact_mod_cast H.N_large
    refine le_of_mul_le_mul_left (h1.trans ?_) hN
    linarith
  · have h1 := (H.norm_velocity hM ht x c).trans (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))
    have h2 : (D.speed c : ℝ) * 1200 ≤ (D.reach - 1607) * (D.N * 9950) := by
      have a := H.reach_le c
      have b := Nat.lt_div_mul_add (a := D.speed c * 1200) (Nat.mul_pos H.N_pos (show 0 < 9950 by norm_num))
      have d : D.speed c * 1200 + 1607 * (D.N * 9950) ≤ D.reach * (D.N * 9950) := by nlinarith
      have d' : ((D.speed c * 1200 + 1607 * (D.N * 9950) : ℕ) : ℝ) ≤ (D.reach * (D.N * 9950) : ℕ) := by exact_mod_cast d
      push_cast at d'; linarith
    have h3 : (0 : ℝ) ≤ D.reach - 1607 := by
      have : 1608 ≤ D.reach := (Nat.le_add_left _ _).trans (H.reach_le c)
      have : (1608 : ℝ) ≤ D.reach := by exact_mod_cast this
      linarith
    have h4 := mul_le_mul_of_nonneg_left H.norm_w.1 (mul_nonneg h3 hN.le)
    refine le_of_mul_le_mul_left (h1.trans ?_) hN
    norm_num; linarith
  · have h := triangles_mem H.outline_ok c
    simp only
    generalize holdAt D.outline c = k at h
    cases k with
    | inner a b d =>
      simp only [trianglesAt, List.forall_mem_cons] at h
      have := fun r hr => H.stays hM ht (r := r) hr
      have a1 := this _ h.1; have a2 := this _ h.2.1; have a3 := this _ h.2.2.1; have a4 := this _ h.2.2.2.1
      simp only [fin7_coe] at a1 a2 a3 a4
      exact ⟨a1, a2, a3, a4⟩
    | corner a b =>
      have a1 := H.stays hM ht (h _ (List.mem_singleton_self _))
      simp only [fin7_coe] at a1
      exact a1
  · have h := cornerSides_mem H.outline_ok c
    rw [show (800 : ℝ) + 3 = 803 by norm_num]
    simp only
    generalize holdAt D.outline c = k at h
    cases k with
    | inner a b d => trivial
    | corner a b =>
      simp only [cornerSidesAt, List.forall_mem_cons] at h
      have a1 := H.gain hM ht hG hl h0 hx h.1; have a2 := H.gain hM ht hG hl h0 hx h.2.1
      simp only [fin7_coe] at a1 a2
      exact ⟨a1, a2⟩
end
end

end NearSept.Within
