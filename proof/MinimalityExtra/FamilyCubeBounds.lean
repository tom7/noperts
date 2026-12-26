module

public import MathlibSubset
public import MinimalityExtra.SeptopertUnique
public import MinimalityExtra.FamilyCube
public import MinimalityExtra.PassageBound

/-!
# The 49 cubes of solids, in real numbers

`M.pt t` is the solid of the cube `M` at the parameters `t`, and `L3.norm_at_le`, `Q10.low_le` are the bounds on the whole cube.

`Strong e K x`: the mirror-odd displacement `x` of the solid `K` has a view and a motion with all bounds that `Bound.isRupert_of_bounds` needs, for displacements
that move no vertex by more than `e`.  `HalfStrong e K` says this for all such displacements in a half space.  The other half space follows by the mirror.
-/

@[expose] public section

namespace NearSept.Cube
open Minimality SymOpen SymReq NearSept.Bound

/-! ## Polynomials and lengths -/

def L4.ev (t : Fin 3 → ℝ) (u : L4) : ℝ := u.p + u.q * t 0 + u.r * t 1 + u.s * t 2

def Q10.ev (t : Fin 3 → ℝ) (u : Q10) : ℝ :=
  u.p + u.q * t 0 + u.r * t 1 + u.s * t 2 + u.qq * t 0 ^ 2 + u.rr * t 1 ^ 2 + u.ss * t 2 ^ 2 + u.qr * (t 0 * t 1) +
    u.qs * (t 0 * t 2) + u.rs * (t 1 * t 2)

/-- The vector at the parameter `t`. -/
noncomputable def L3.at (t : Fin 3 → ℝ) (u : L3) : ℝ³ := !₂[u.x.ev t, u.y.ev t, u.z.ev t]

theorem L3.dot_ev (t : Fin 3 → ℝ) (u v : L3) :
    (u.dot v).ev t = u.x.ev t * v.x.ev t + u.y.ev t * v.y.ev t + u.z.ev t * v.z.ev t := by
  simp only [L3.dot, Q10.ev, L4.ev]; push_cast; ring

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

theorem Q10.low_le (u : Q10) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) : (u.low : ℝ) ≤ u.ev t := by
  have h2 : ∀ i j, |t i * t j| ≤ 1 := fun i j => by
    rw [abs_mul]; nlinarith [ht i, ht j, abs_nonneg (t i), abs_nonneg (t j)]
  unfold low ev
  simp only [Int.cast_sub, Int.cast_add]
  linarith [neg_natAbs_le u.q (ht 0), neg_natAbs_le u.r (ht 1), neg_natAbs_le u.s (ht 2), min_zero_le u.qq (ht 0),
    min_zero_le u.rr (ht 1), min_zero_le u.ss (ht 2), neg_natAbs_le u.qr (h2 0 1), neg_natAbs_le u.qs (h2 0 2),
    neg_natAbs_le u.rs (h2 1 2)]

theorem le_rootUp (n : ℕ) : n ≤ rootUp n * rootUp n := by
  unfold rootUp
  extract_lets s
  split
  · assumption
  · nlinarith

theorem norm_le_len3 (x y z : ℤ) : ‖(!₂[(x : ℝ), (y : ℝ), (z : ℝ)] : ℝ³)‖ ≤ len3 x y z := by
  refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  have h := le_rootUp (x * x + y * y + z * z).toNat
  have h1 : ((x * x + y * y + z * z).toNat : ℤ) = x * x + y * y + z * z :=
    Int.toNat_of_nonneg (by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z])
  have h2 : (x * x + y * y + z * z : ℤ) ≤ len3 x y z * len3 x y z := by
    rw [← h1]; exact_mod_cast h
  have h3 : ((x * x + y * y + z * z : ℤ) : ℝ) ≤ ((len3 x y z * len3 x y z : ℤ) : ℝ) := by exact_mod_cast h2
  push_cast at h3
  simp [Fin.sum_univ_three]
  nlinarith

theorem L3.norm_at_le (u : L3) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) : ‖u.at t‖ ≤ u.len := by
  have e : u.at t = !₂[(u.x.p : ℝ), (u.y.p : ℝ), (u.z.p : ℝ)] + t 0 • !₂[(u.x.q : ℝ), (u.y.q : ℝ), (u.z.q : ℝ)] +
      t 1 • !₂[(u.x.r : ℝ), (u.y.r : ℝ), (u.z.r : ℝ)] + t 2 • !₂[(u.x.s : ℝ), (u.y.s : ℝ), (u.z.s : ℝ)] := by
    ext k; fin_cases k <;> simp [L3.at, L4.ev] <;> ring
  have h : ∀ (i : Fin 3) (v : ℝ³) (n : ℕ), ‖v‖ ≤ n → ‖t i • v‖ ≤ n := fun i v n hv => by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ht i)).trans hv
  rw [e, L3.len]
  push_cast
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_le_len3 _ _ _) (h _ _ _ (norm_le_len3 _ _ _)))) (h _ _ _ (norm_le_len3 _ _ _)))) (h _ _ _ (norm_le_len3 _ _ _)))

/-! ## The solids -/

/-- The solid at the parameter `t`. -/
noncomputable def Mem.pt (M : Mem) (t : Fin 3 → ℝ) (j : Fin 7) : ℝ³ := (M.x j).at t

theorem Mem.pt_eq (M : Mem) (t : Fin 3 → ℝ) :
    M.pt t = fam (M.a.ev t) (M.b.ev t) (M.c.ev t) (M.d.ev t) (M.h.ev t) := by
  funext j; fin_cases j <;> rfl

theorem edge_at (M : Mem) (t : Fin 3 → ℝ) (a b : Fin 7) : (edge M a b).at t = M.pt t b - M.pt t a := by
  ext k; fin_cases k <;> simp [edge, L3.at, Mem.pt, L4.sub, L4.ev] <;> ring

/-! ## Displacements -/

/-- The displacement of the vertices 1 and 4. -/
noncomputable def velA (x : Fin 6 → ℝ) : ℝ³ := !₂[x 0, x 1, x 2]
noncomputable def velB (x : Fin 6 → ℝ) : ℝ³ := !₂[x 3, x 4, x 5]

/-- The linear form on displacements. -/
noncomputable def V6.form (h : V6) : (Fin 6 → ℝ) →ₗ[ℝ] ℝ :=
  (h.a : ℝ) • LinearMap.proj 0 + (h.b : ℝ) • LinearMap.proj 1 + (h.c : ℝ) • LinearMap.proj 2 +
    (h.d : ℝ) • LinearMap.proj 3 + (h.e : ℝ) • LinearMap.proj 4 + (h.f : ℝ) • LinearMap.proj 5

theorem V6.form_apply (h : V6) (x : Fin 6 → ℝ) :
    h.form x = h.a * x 0 + h.b * x 1 + h.c * x 2 + h.d * x 3 + h.e * x 4 + h.f * x 5 := by simp [form]

/-- The first-order velocity of the vertex `c`. -/
noncomputable def vl (K : Fin 7 → ℝ³) (x : Fin 6 → ℝ) (W T : ℝ³) (c : Fin 7) : ℝ³ :=
  oddD (velA x) (velB x) c + Minimality.cross W (K c) + T

/-- The displacement `x` has a view and a motion with the bounds that `Bound.isRupert_of_bounds` needs. -/
def Strong (e : ℝ) (K : Fin 7 → ℝ³) (x : Fin 6 → ℝ) : Prop :=
  ∃ (w W T : ℝ³) (C : Fin 7 → Hold) (s : ℝ), 0 < ‖w‖ ∧ ‖W‖ ≤ 1 / 2048 ∧
    (∀ c, ‖Minimality.cross w (vl K x W T c)‖ ≤ 2 * (s - 2 * (e + 3) - 1) * ‖w‖) ∧ (∀ c, Holds K w s c (C c)) ∧
    ∀ c, Gains K w (e + 3) s ‖W‖ (vl K x W T c) c (C c)

/-- All displacements in a half space that move no vertex by more than `e` have such a view and such a motion. -/
def HalfStrong (e : ℕ) (K : Fin 7 → ℝ³) : Prop := ∃ u : V6, ∀ x : Fin 6 → ℝ, x ≠ 0 → 0 ≤ u.form x →
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 ≤ (3 * e : ℝ) ^ 2 → Strong e K x

end NearSept.Cube
