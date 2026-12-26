module

public import MathlibSubset
public import MinimalityExtra.SeptopertUnique
public import MinimalityExtra.FamilyCube
public import MinimalityExtra.PassageBound

/-!
# Solids near the Septopert Classic, in real numbers

`M.solid t` is the solid of the family `M` at the parameters `t`. `AffineVec.norm_eval_le` and `Quadratic.lowerBound_le` are the bounds for `|tᵢ| ≤ 1`.

`OpensWithin e K x`: the mirror-odd displacement `x` of the solid `K` has a view and a motion with all bounds that `Bound.isRupert_of_bounds` needs, for
displacements that move no vertex by more than `e`. `HalfOpensWithin e K` says this for all such displacements in a half space. The other half space follows by
the mirror.
-/

@[expose] public section

namespace NearSept.Cube
open Minimality SymOpen SymReq NearSept.Bound

/-! ## Polynomials and lengths -/

/-- The value at the parameters `t`. -/
def AffineFn.eval (t : Fin 3 → ℝ) (u : AffineFn) : ℝ := u.p + u.q * t 0 + u.r * t 1 + u.s * t 2

/-- The value at the parameters `t`. -/
def Quadratic.eval (t : Fin 3 → ℝ) (u : Quadratic) : ℝ :=
  u.p + u.q * t 0 + u.r * t 1 + u.s * t 2 + u.qq * t 0 ^ 2 + u.rr * t 1 ^ 2 + u.ss * t 2 ^ 2 + u.qr * (t 0 * t 1) +
    u.qs * (t 0 * t 2) + u.rs * (t 1 * t 2)

/-- The vector at the parameters `t`. -/
noncomputable def AffineVec.eval (t : Fin 3 → ℝ) (u : AffineVec) : ℝ³ := !₂[u.x.eval t, u.y.eval t, u.z.eval t]

theorem AffineVec.dot_eval (t : Fin 3 → ℝ) (u v : AffineVec) :
    (u.dot v).eval t = u.x.eval t * v.x.eval t + u.y.eval t * v.y.eval t + u.z.eval t * v.z.eval t := by
  simp only [AffineVec.dot, Quadratic.eval, AffineFn.eval]; push_cast; ring

theorem neg_natAbs_le (n : ℤ) {s : ℝ} (hs : |s| ≤ 1) : -((n.natAbs : ℤ) : ℝ) ≤ n * s := by
  rw [Int.natCast_natAbs, Int.cast_abs]
  have h1 := neg_abs_le ((n : ℝ) * s)
  rw [abs_mul] at h1
  nlinarith [mul_le_mul_of_nonneg_left hs (abs_nonneg (n : ℝ))]

theorem min_zero_le (n : ℤ) {s : ℝ} (hs : |s| ≤ 1) : ((min n 0 : ℤ) : ℝ) ≤ n * s ^ 2 := by
  have h1 : s ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one s).mpr hs
  have h2 := sq_nonneg s
  push_cast
  rcases le_total (n : ℝ) 0 with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; positivity

theorem Quadratic.lowerBound_le (u : Quadratic) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) : (u.lowerBound : ℝ) ≤ u.eval t := by
  have h2 : ∀ i j, |t i * t j| ≤ 1 := fun i j => by
    rw [abs_mul]; nlinarith [ht i, ht j, abs_nonneg (t i), abs_nonneg (t j)]
  unfold lowerBound eval
  simp only [Int.cast_sub, Int.cast_add]
  linarith [neg_natAbs_le u.q (ht 0), neg_natAbs_le u.r (ht 1), neg_natAbs_le u.s (ht 2), min_zero_le u.qq (ht 0),
    min_zero_le u.rr (ht 1), min_zero_le u.ss (ht 2), neg_natAbs_le u.qr (h2 0 1), neg_natAbs_le u.qs (h2 0 2),
    neg_natAbs_le u.rs (h2 1 2)]

theorem le_newton (n : ℕ) {g : ℕ} (hg : 0 < g) : n ≤ (((g.add (n.div g)).div 2).add 1) ^ 2 := by
  change n ≤ ((g + n / g) / 2 + 1) ^ 2
  have h1 : n < g * (n / g + 1) := Nat.lt_mul_div_succ n hg
  have h2 : g + (n / g + 1) ≤ 2 * ((g + n / g) / 2 + 1) := by omega
  generalize n / g + 1 = q at *
  generalize (g + n / g) / 2 + 1 = r at *
  nlinarith [sq_nonneg ((g : ℤ) - q), Nat.mul_self_le_mul_self h2, four_mul_le_sq_add g q]

theorem le_sqrtUp (n : ℕ) : n ≤ sqrtUp n ^ 2 := by
  simp only [sqrtUp, letNat_eq]
  exact le_newton n (Nat.succ_pos _)

theorem norm_le_intLenBound (x y z : ℤ) : ‖(!₂[(x : ℝ), (y : ℝ), (z : ℝ)] : ℝ³)‖ ≤ intLenBound x y z := by
  refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  have h := le_sqrtUp (x * x + y * y + z * z).toNat
  rw [sq] at h
  have h1 : ((x * x + y * y + z * z).toNat : ℤ) = x * x + y * y + z * z :=
    Int.toNat_of_nonneg (by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z])
  have h2 : (x * x + y * y + z * z : ℤ) ≤ intLenBound x y z * intLenBound x y z := by
    rw [← h1]; exact_mod_cast h
  have h3 : ((x * x + y * y + z * z : ℤ) : ℝ) ≤ ((intLenBound x y z * intLenBound x y z : ℤ) : ℝ) := by exact_mod_cast h2
  push_cast at h3
  simp [Fin.sum_univ_three]
  nlinarith

theorem AffineVec.norm_eval_le (u : AffineVec) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) : ‖u.eval t‖ ≤ u.lenBound := by
  have e : u.eval t = !₂[(u.x.p : ℝ), (u.y.p : ℝ), (u.z.p : ℝ)] + t 0 • !₂[(u.x.q : ℝ), (u.y.q : ℝ), (u.z.q : ℝ)] +
      t 1 • !₂[(u.x.r : ℝ), (u.y.r : ℝ), (u.z.r : ℝ)] + t 2 • !₂[(u.x.s : ℝ), (u.y.s : ℝ), (u.z.s : ℝ)] := by
    ext k; fin_cases k <;> simp [AffineVec.eval, AffineFn.eval] <;> ring
  have h : ∀ (i : Fin 3) (v : ℝ³) (n : ℕ), ‖v‖ ≤ n → ‖t i • v‖ ≤ n := fun i v n hv => by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ht i)).trans hv
  rw [e, AffineVec.lenBound]
  push_cast
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_le_intLenBound _ _ _) (h _ _ _ (norm_le_intLenBound _ _ _)))) (h _ _ _ (norm_le_intLenBound _ _ _))))
      (h _ _ _ (norm_le_intLenBound _ _ _)))

/-! ## The solids -/

/-- The vertices of the solid at the parameters `t`. -/
noncomputable def SolidFamily.solid (M : SolidFamily) (t : Fin 3 → ℝ) (j : Fin 7) : ℝ³ := (M.vertex j).eval t

theorem SolidFamily.solid_eq (M : SolidFamily) (t : Fin 3 → ℝ) :
    M.solid t = fam (M.a.eval t) (M.b.eval t) (M.c.eval t) (M.d.eval t) (M.h.eval t) := by
  funext j; fin_cases j <;> rfl

theorem eval_edge (M : SolidFamily) (t : Fin 3 → ℝ) (a b : Fin 7) : (edge M a b).eval t = M.solid t b - M.solid t a := by
  ext k; fin_cases k <;> simp [edge, AffineVec.eval, SolidFamily.solid, AffineFn.sub, AffineFn.eval] <;> ring

/-- The solid of a box at the parameters `t`. -/
theorem Box.solid_family (b : Box) (t : Fin 3 → ℝ) :
    b.family.solid t = MinimalityExtra.septopertFamilyMember fun i => b.center.coord i + b.radius.coord i * t i := by
  rw [SolidFamily.solid_eq]
  change _ = fam _ _ _ _ _
  simp only [Box.family, AffineFn.eval, Int3.coord]
  push_cast
  congr 1 <;> ring

/-- The solid of a cube at the parameters `t`. -/
theorem solid_familyCube (c : Int3) (t : Fin 3 → ℝ) :
    (familyCube c).solid t = MinimalityExtra.septopertFamilyMember fun i => c.coord i + 16 * t i := by
  rw [familyCube, Box.solid_family]
  congr 1; funext i; fin_cases i <;> simp [Int3.coord]

/-! ## Displacements -/

/-- The displacement of the vertex 1; the vertex 2 is its mirror image. -/
noncomputable def displacement1 (x : Fin 6 → ℝ) : ℝ³ := !₂[x 0, x 1, x 2]
/-- The displacement of the vertex 4; the vertex 5 is its mirror image. -/
noncomputable def displacement4 (x : Fin 6 → ℝ) : ℝ³ := !₂[x 3, x 4, x 5]

/-- The linear form with these coefficients. -/
noncomputable def Int6.form (h : Int6) : (Fin 6 → ℝ) →ₗ[ℝ] ℝ :=
  (h.a : ℝ) • LinearMap.proj 0 + (h.b : ℝ) • LinearMap.proj 1 + (h.c : ℝ) • LinearMap.proj 2 +
    (h.d : ℝ) • LinearMap.proj 3 + (h.e : ℝ) • LinearMap.proj 4 + (h.f : ℝ) • LinearMap.proj 5

theorem Int6.form_apply (h : Int6) (x : Fin 6 → ℝ) :
    h.form x = h.a * x 0 + h.b * x 1 + h.c * x 2 + h.d * x 3 + h.e * x 4 + h.f * x 5 := by simp [form]

/-- The first-order velocity of the vertex `c`, for the displacement `x`, the angular velocity `W` and the velocity `T`. -/
noncomputable def velocity (K : Fin 7 → ℝ³) (x : Fin 6 → ℝ) (W T : ℝ³) (c : Fin 7) : ℝ³ :=
  oddD (displacement1 x) (displacement4 x) c + Minimality.cross W (K c) + T

/-- The displacement `x` has a view `w`, a motion `W`, `T` and an outline `C` with the bounds that `Bound.isRupert_of_bounds` needs. Here `s` bounds how far
a vertex moves in the picture. -/
def OpensWithin (e : ℝ) (K : Fin 7 → ℝ³) (x : Fin 6 → ℝ) : Prop :=
  ∃ (w W T : ℝ³) (C : Fin 7 → Hold) (s : ℝ), 0 < ‖w‖ ∧ ‖W‖ ≤ 1 / 2048 ∧
    (∀ c, ‖Minimality.cross w (velocity K x W T c)‖ ≤ 2 * (s - 2 * (e + 3) - 1) * ‖w‖) ∧ (∀ c, Holds K w s c (C c)) ∧
    ∀ c, Gains K w (e + 3) s ‖W‖ (velocity K x W T c) c (C c)

/-- All displacements in a half space that move no vertex by more than `e` have such a view and such a motion. -/
def HalfOpensWithin (e : ℕ) (K : Fin 7 → ℝ³) : Prop := ∃ u : Int6, ∀ x : Fin 6 → ℝ, x ≠ 0 → 0 ≤ u.form x →
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 ≤ (3 * e : ℝ) ^ 2 → OpensWithin e K x

end NearSept.Cube
