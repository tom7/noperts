module

public import MinimalityExtra
public import MinimalityExtra.NearCover
public import MinimalityExtra.CayleyNear
import Mathlib.Data.List.GetD
import Mathlib.Tactic.LinearCombination

/-!
# From the test to the poses: no fit near the trivial poses

`cayley_eq_zero_of_shadowFits`: Let `v` be the vertices of a polytope, and suppose that the test of `MinimalityExtra.NearCover` succeeds for
all views (`Good`). If the shadow of the copy turned by `Ro * R` lies in the closed shadow of the copy turned by `Ro`, up to a shift, where `R`
is the rotation with the Cayley vector `x` and `|x| ≤ 1 / D.R`, then `x = 0`. The length of `x` is the tangent of half the angle of `R`.
-/

@[expose] public section

namespace MinimalityExtra.NearCover

open Noperts Matrix
open scoped RealInnerProductSpace

def crs (a b : V3) : V3 := (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

/-- The rows belong to the points `vs`: the point of the row is one of them, it is extreme for both normals, and `c` is a positive
multiple of the product of the normals. -/
def rowsOk (tab : List Rw) (vs : List V3) : Bool :=
  tab.all fun r => vs.contains r.P && vs.all (fun q => decide (dot r.n₁ q ≤ dot r.n₁ r.P) && decide (dot r.n₂ q ≤ dot r.n₂ r.P)) &&
    decide (crs (crs r.n₁ r.n₂) r.c = (0, 0, 0)) && decide (0 < dot (crs r.n₁ r.n₂) r.c)

/-- The integer points `vs` are the points `v`, times `L`. -/
def Scaled {n : ℕ} (v : Fin n → ℝ³) (L : ℕ) (vs : List V3) : Prop :=
  0 < L ∧ vs.length = n ∧ ∀ i : Fin n, ((vs.getD i (0, 0, 0)).1 : ℝ) = L * v i 0 ∧ ((vs.getD i (0, 0, 0)).2.1 : ℝ) = L * v i 1 ∧
    ((vs.getD i (0, 0, 0)).2.2 : ℝ) = L * v i 2

/-- A screen direction in which a rim edge is extreme. -/
theorem extreme_of_row {n₁ n₂ c P q : V3} {u : ℝ × ℝ × ℝ} (h₁ : dot n₁ q ≤ dot n₁ P) (h₂ : dot n₂ q ≤ dot n₂ P)
    (h0 : crs (crs n₁ n₂) c = (0, 0, 0)) (hpos : 0 < dot (crs n₁ n₂) c) (hu₁ : 0 ≤ rdot n₁ u) (hu₂ : rdot n₂ u ≤ 0) :
    (c.2.1 * u.2.2 - c.2.2 * u.2.1) * (q.1 : ℝ) + (c.2.2 * u.1 - c.1 * u.2.2) * q.2.1 + (c.1 * u.2.1 - c.2.1 * u.1) * q.2.2 ≤
    (c.2.1 * u.2.2 - c.2.2 * u.2.1) * (P.1 : ℝ) + (c.2.2 * u.1 - c.1 * u.2.2) * P.2.1 + (c.1 * u.2.1 - c.2.1 * u.1) * P.2.2 := by
  have h₁' : (0 : ℝ) ≤ (dot n₁ P : ℤ) - (dot n₁ q : ℤ) := by rw [sub_nonneg]; exact_mod_cast h₁
  have h₂' : (0 : ℝ) ≤ (dot n₂ P : ℤ) - (dot n₂ q : ℤ) := by rw [sub_nonneg]; exact_mod_cast h₂
  have hpos' : (0 : ℝ) < (dot (crs n₁ n₂) c : ℤ) := by exact_mod_cast hpos
  -- the product of the normals, `X`, satisfies `(X · c) c = (c · c) X`
  generalize hX : crs n₁ n₂ = X at h0 hpos'
  have x1 := congrArg Prod.fst hX
  have x2 := congrArg (fun p => p.2.1) hX
  have x3 := congrArg (fun p => p.2.2) hX
  have y1 := congrArg Prod.fst h0
  have y2 := congrArg (fun p => p.2.1) h0
  have y3 := congrArg (fun p => p.2.2) h0
  simp only [crs] at x1 x2 x3 y1 y2 y3
  have x1' : (n₁.2.1 : ℝ) * n₂.2.2 - n₁.2.2 * n₂.2.1 = X.1 := by exact_mod_cast x1
  have x2' : (n₁.2.2 : ℝ) * n₂.1 - n₁.1 * n₂.2.2 = X.2.1 := by exact_mod_cast x2
  have x3' : (n₁.1 : ℝ) * n₂.2.1 - n₁.2.1 * n₂.1 = X.2.2 := by exact_mod_cast x3
  have y1' : (X.2.1 : ℝ) * c.2.2 - X.2.2 * c.2.1 = 0 := by exact_mod_cast y1
  have y2' : (X.2.2 : ℝ) * c.1 - X.1 * c.2.2 = 0 := by exact_mod_cast y2
  have y3' : (X.1 : ℝ) * c.2.1 - X.2.1 * c.1 = 0 := by exact_mod_cast y3
  have cc : (0 : ℝ) ≤ (c.1 : ℝ) ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2 := by positivity
  simp only [dot, rdot] at h₁' h₂' hu₁ hu₂ hpos'
  push_cast at h₁' h₂' hpos'
  obtain ⟨u₁, u₂, u₃⟩ := u
  simp only at *
  have k := mul_nonneg cc (add_nonneg (mul_nonneg hu₁ h₂') (mul_nonneg (neg_nonneg.mpr hu₂) h₁'))
  refine le_of_mul_le_mul_left ?_ hpos'
  have e₁ : ((X.1 : ℝ) * c.1 + X.2.1 * c.2.1 + X.2.2 * c.2.2) * c.1 = ((c.1 : ℝ) ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2) * X.1 := by
    linear_combination (c.2.2 : ℝ) * y2' - c.2.1 * y3'
  have e₂ : ((X.1 : ℝ) * c.1 + X.2.1 * c.2.1 + X.2.2 * c.2.2) * c.2.1 = ((c.1 : ℝ) ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2) * X.2.1 := by
    linear_combination (c.1 : ℝ) * y3' - c.2.2 * y1'
  have e₃ : ((X.1 : ℝ) * c.1 + X.2.1 * c.2.1 + X.2.2 * c.2.2) * c.2.2 = ((c.1 : ℝ) ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2) * X.2.2 := by
    linear_combination (c.2.1 : ℝ) * y1' - c.1 * y2'
  rw [← x1', ← x2', ← x3'] at e₁ e₂ e₃
  rw [← x1', ← x2', ← x3']
  rw [← sub_nonneg]
  refine le_of_le_of_eq k ?_
  linear_combination (-(u₂ * ((P.2.2 : ℝ) - q.2.2) - u₃ * ((P.2.1 : ℝ) - q.2.1))) * e₁ -
    (u₃ * ((P.1 : ℝ) - q.1) - u₁ * ((P.2.2 : ℝ) - q.2.2)) * e₂ - (u₁ * ((P.2.1 : ℝ) - q.2.1) - u₂ * ((P.1 : ℝ) - q.1)) * e₃

variable {n : ℕ} {v : Fin n → ℝ³}

/-- A fit, written in the frame of the outer copy: the third row of `Ro` is the view, and `T` is the shift. -/
theorem frame_of_shadowFits {Ro R : Matrix (Fin 3) (Fin 3) ℝ} {o : EuclideanSpace ℝ (Fin 2)}
    (hRo : Ro ∈ specialOrthogonalGroup (Fin 3) ℝ) (h : ShadowFits v (Ro * R) o Ro) :
    ∃ T : Fin 3 → ℝ, ∀ m : Fin 3 → ℝ, m ⬝ᵥ Ro 2 = 0 → ∀ i : Fin n, ∀ b : ℝ, (∀ j, m ⬝ᵥ (v j).ofLp ≤ b) →
      m ⬝ᵥ (R *ᵥ (v i).ofLp + T) ≤ b := by
  have hO : Roᵀ * Ro = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hRo.1
  refine ⟨fun j => Ro 0 j * o 0 + Ro 1 j * o 1, ?_⟩
  intro m hm i b hb
  -- the screen direction that belongs to `m`
  have key : ∀ y : Fin 3 → ℝ, (Ro *ᵥ m) 0 * (Ro *ᵥ y) 0 + (Ro *ᵥ m) 1 * (Ro *ᵥ y) 1 = m ⬝ᵥ y := by
    intro y
    have h2 : (Ro *ᵥ m) 2 = 0 := by rw [← hm, dotProduct_comm]; rfl
    have e : (Ro *ᵥ m) ⬝ᵥ (Ro *ᵥ y) = m ⬝ᵥ y := by rw [dotProduct_mulVec, vecMul_mulVec, hO, vecMul_one]
    rw [← e]
    simp [dotProduct, Fin.sum_univ_three, h2]
  have hsub : convexHull ℝ (Set.range fun j => proj_xy (Ro.toEuclideanLin (v j))) ⊆
      {y : ℝ² | ⟪(!₂[(Ro *ᵥ m) 0, (Ro *ᵥ m) 1] : ℝ²), y⟫ ≤ b} := by
    refine convexHull_min ?_ (convex_halfSpace_le (innerₗ ℝ² _).isLinear _)
    rintro _ ⟨j, rfl⟩
    have := hb j
    rw [← key] at this
    simpa [PiLp.inner_apply, Fin.sum_univ_two, proj_xy, toLpLin_apply, mul_comm] using this
  have h1 := hsub (h i)
  have e : (Ro * R) *ᵥ (v i).ofLp = Ro *ᵥ (R *ᵥ (v i).ofLp) := by rw [mulVec_mulVec]
  have h2 : (Ro *ᵥ m) 0 * (o 0 + (Ro *ᵥ (R *ᵥ (v i).ofLp)) 0) + (Ro *ᵥ m) 1 * (o 1 + (Ro *ᵥ (R *ᵥ (v i).ofLp)) 1) ≤ b := by
    rw [← e]
    simpa [PiLp.inner_apply, Fin.sum_univ_two, proj_xy, toLpLin_apply, mul_comm] using h1
  have h3 : m ⬝ᵥ (fun j => Ro 0 j * o 0 + Ro 1 j * o 1) = (Ro *ᵥ m) 0 * o 0 + (Ro *ᵥ m) 1 * o 1 := by
    simp [dotProduct, mulVec, Fin.sum_univ_three]; ring
  rw [dotProduct_add, h3, ← key]
  linarith

/-- The Cayley rotation moves `p` by a positive multiple of `x × p + x × (x × p)`. -/
theorem cayley_mulVec (x y z : ℝ) (p : Fin 3 → ℝ) : (1 + x ^ 2 + y ^ 2 + z ^ 2) • (cayleyMatrix x y z *ᵥ p) =
    (1 + x ^ 2 + y ^ 2 + z ^ 2) • p + (2 : ℝ) • ![(y * p 2 - z * p 1) + (y * (x * p 1 - y * p 0) - z * (z * p 0 - x * p 2)),
      (z * p 0 - x * p 2) + (z * (y * p 2 - z * p 1) - x * (x * p 1 - y * p 0)),
      (x * p 1 - y * p 0) + (x * (z * p 0 - x * p 2) - y * (y * p 2 - z * p 1))] := by
  have hd : (1 + x ^ 2 + y ^ 2 + z ^ 2) ≠ 0 := by positivity
  ext i
  fin_cases i <;> simp [cayleyMatrix, cayleyDenom, dotProduct, Fin.sum_univ_three] <;> field_simp <;> ring

/-- The direction `c × u`. -/
def dirv (c : V3) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(c.2.1 : ℝ) * u 2 - c.2.2 * u 1, c.2.2 * u 0 - c.1 * u 2, c.1 * u 1 - c.2.1 * u 0]

theorem dirv_dot_self (c : V3) (u : Fin 3 → ℝ) : dirv c u ⬝ᵥ u = 0 := by
  simp [dirv, dotProduct, Fin.sum_univ_three]; ring

/-- `T` is a shift for a fit of the copy turned by `A`, seen from the direction `u`: in each direction `m` orthogonal to `u`, every upper bound of the
points is also one of the turned and shifted points. -/
def FitShift (v : Fin n → ℝ³) (A : Matrix (Fin 3) (Fin 3) ℝ) (u T : Fin 3 → ℝ) : Prop :=
  ∀ m : Fin 3 → ℝ, m ⬝ᵥ u = 0 → ∀ i : Fin n, ∀ b : ℝ, (∀ j, m ⬝ᵥ (v j).ofLp ≤ b) → m ⬝ᵥ (A *ᵥ (v i).ofLp + T) ≤ b

/-- **No fit near the trivial poses, for one view `w`**, if every row follows from the fit (`hrow`). -/
theorem cayley_eq_zero_of_fitShift {D : Dat} {L : ℕ} (hL : 0 < L) {w T : Fin 3 → ℝ} (hg : NoFit D (w 0, w 1, w 2)) {x y z : ℝ}
    (hx : (D.R : ℝ) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤ 1)
    (hrow : ∀ r ∈ D.tab, 0 ≤ rdot r.n₁ (w 0, w 1, w 2) → rdot r.n₂ (w 0, w 1, w 2) ≤ 0 →
      ∃ i : Fin n, ((r.P.1 : ℝ) = L * v i 0 ∧ (r.P.2.1 : ℝ) = L * v i 1 ∧ (r.P.2.2 : ℝ) = L * v i 2) ∧
        dirv r.c w ⬝ᵥ (cayleyMatrix x y z *ᵥ (v i).ofLp + T) ≤ dirv r.c w ⬝ᵥ (v i).ofLp) : x = 0 ∧ y = 0 ∧ z = 0 := by
  by_contra hne
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hd : 0 < 1 + x ^ 2 + y ^ 2 + z ^ 2 := by positivity
  refine hg (x, y, z)
    (L * (1 + x ^ 2 + y ^ 2 + z ^ 2) / 2 * T 0, L * (1 + x ^ 2 + y ^ 2 + z ^ 2) / 2 * T 1, L * (1 + x ^ 2 + y ^ 2 + z ^ 2) / 2 * T 2)
    (by simpa using hne) hx ?_
  intro r hr h₁ h₂
  obtain ⟨i, ⟨p0, p1, p2⟩, hf⟩ := hrow r hr h₁ h₂
  have hc := cayley_mulVec x y z (v i).ofLp
  generalize v i = p at p0 p1 p2 hf hc
  generalize cayleyMatrix x y z *ᵥ p.ofLp = q at hf hc
  have c0 := congrFun hc 0
  have c1 := congrFun hc 1
  have c2 := congrFun hc 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] at c0 c1 c2
  simp only [dirv, dotProduct, Fin.sum_univ_three, Matrix.cons_val, Pi.add_apply] at hf
  have hf' := mul_le_mul_of_nonneg_left hf (mul_pos hL' hd).le
  simp only [rowv]
  rw [p0, p1, p2]
  refine le_of_mul_le_mul_left (a := (2 : ℝ)) ?_ two_pos
  rw [mul_zero, ← sub_nonpos] at *
  refine le_of_eq_of_le ?_ hf'
  linear_combination (-(L : ℝ) * (r.c.2.1 * w 2 - r.c.2.2 * w 1)) * c0 - (L * (r.c.2.2 * w 0 - r.c.1 * w 2)) * c1 -
    (L * (r.c.1 * w 1 - r.c.2.1 * w 0)) * c2

/-- **No fit near the trivial poses, for one view**, for two shadows. `w` is the view, that is, the third row of `Ro`, or its opposite. -/
theorem cayley_eq_zero_of_rows {D : Dat} {L : ℕ} (hL : 0 < L)
    {Ro : Matrix (Fin 3) (Fin 3) ℝ} (hRo : Ro ∈ specialOrthogonalGroup (Fin 3) ℝ) {w : Fin 3 → ℝ} (hw : w = Ro 2 ∨ w = -Ro 2)
    (hg : NoFit D (w 0, w 1, w 2)) {x y z : ℝ} (hx : (D.R : ℝ) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤ 1) {o : EuclideanSpace ℝ (Fin 2)}
    (h : ShadowFits v (Ro * cayleyMatrix x y z) o Ro)
    (hrow : ∀ T, FitShift v (cayleyMatrix x y z) w T → ∀ r ∈ D.tab, 0 ≤ rdot r.n₁ (w 0, w 1, w 2) → rdot r.n₂ (w 0, w 1, w 2) ≤ 0 →
      ∃ i : Fin n, ((r.P.1 : ℝ) = L * v i 0 ∧ (r.P.2.1 : ℝ) = L * v i 1 ∧ (r.P.2.2 : ℝ) = L * v i 2) ∧
        dirv r.c w ⬝ᵥ (cayleyMatrix x y z *ᵥ (v i).ofLp + T) ≤ dirv r.c w ⬝ᵥ (v i).ofLp) : x = 0 ∧ y = 0 ∧ z = 0 := by
  obtain ⟨T, hfit⟩ := frame_of_shadowFits hRo h
  refine cayley_eq_zero_of_fitShift hL hg hx (hrow T ?_)
  rcases hw with rfl | rfl
  · exact hfit
  · exact fun m hm => hfit m (by simpa using hm)

/-- An ordinary row: the point is extreme for both normals. -/
theorem row_of_extreme {L : ℕ} {vs : List V3} (hv : Scaled v L vs) {r : Rw} (hk : rowsOk [r] vs = true) {A : Matrix (Fin 3) (Fin 3) ℝ}
    {w T : Fin 3 → ℝ} (hfit : FitShift v A w T) (h₁ : 0 ≤ rdot r.n₁ (w 0, w 1, w 2)) (h₂ : rdot r.n₂ (w 0, w 1, w 2) ≤ 0) :
    ∃ i : Fin n, ((r.P.1 : ℝ) = L * v i 0 ∧ (r.P.2.1 : ℝ) = L * v i 1 ∧ (r.P.2.2 : ℝ) = L * v i 2) ∧
      dirv r.c w ⬝ᵥ (A *ᵥ (v i).ofLp + T) ≤ dirv r.c w ⬝ᵥ (v i).ofLp := by
  obtain ⟨hL, hlen, hv⟩ := hv
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  simp only [rowsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at hk
  obtain ⟨⟨⟨hP, hall⟩, h0⟩, hpos⟩ := hk
  obtain ⟨i, hi, hPi⟩ := List.mem_iff_getElem.mp hP
  have hv' : ∀ j : Fin n, ∃ q ∈ vs, (q.1 : ℝ) = L * v j 0 ∧ (q.2.1 : ℝ) = L * v j 1 ∧ (q.2.2 : ℝ) = L * v j 2 := by
    intro j
    refine ⟨vs[j.1]'(hlen ▸ j.2), List.getElem_mem _, ?_⟩
    have := hv j
    rwa [List.getD_eq_getElem _ _ (hlen ▸ j.2)] at this
  have hp := hv ⟨i, hlen ▸ hi⟩
  rw [List.getD_eq_getElem _ _ hi, hPi] at hp
  refine ⟨⟨i, hlen ▸ hi⟩, hp, hfit _ (dirv_dot_self _ _) _ _ fun j => ?_⟩
  obtain ⟨q, hq, q0, q1, q2⟩ := hv' j
  have k := extreme_of_row (hall q hq).1 (hall q hq).2 h0 hpos h₁ h₂
  rw [q0, q1, q2, hp.1, hp.2.1, hp.2.2] at k
  refine le_of_mul_le_mul_left (a := (L : ℝ)) ?_ hL'
  simp only [dirv, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
  linarith

/-- **No fit near the trivial poses, for one view.** `w` is the view, that is, the third row of `Ro`, or its opposite. -/
theorem cayley_eq_zero_of_noFit {D : Dat} {L : ℕ} {vs : List V3} (hv : Scaled v L vs) (hrows : rowsOk D.tab vs = true)
    {Ro : Matrix (Fin 3) (Fin 3) ℝ} (hRo : Ro ∈ specialOrthogonalGroup (Fin 3) ℝ) {w : Fin 3 → ℝ} (hw : w = Ro 2 ∨ w = -Ro 2)
    (hg : NoFit D (w 0, w 1, w 2)) {x y z : ℝ} (hx : (D.R : ℝ) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤ 1) {o : EuclideanSpace ℝ (Fin 2)}
    (h : ShadowFits v (Ro * cayleyMatrix x y z) o Ro) : x = 0 ∧ y = 0 ∧ z = 0 :=
  cayley_eq_zero_of_rows hv.1 hRo hw hg hx h fun _ hfit r hr =>
    row_of_extreme hv (by simpa [rowsOk] using List.all_eq_true.mp hrows r hr) hfit

/-- **No fit near the trivial poses**, given the test for the views `u` with `u₃ ≥ 0`. -/
theorem cayley_eq_zero_of_shadowFits {D : Dat} {L : ℕ} {vs : List V3} (hv : Scaled v L vs) (hrows : rowsOk D.tab vs = true)
    (hg : Good D [(0, 0, 1)]) {Ro : Matrix (Fin 3) (Fin 3) ℝ} (hRo : Ro ∈ specialOrthogonalGroup (Fin 3) ℝ) {x y z : ℝ}
    (hx : (D.R : ℝ) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤ 1) {o : EuclideanSpace ℝ (Fin 2)}
    (h : ShadowFits v (Ro * cayleyMatrix x y z) o Ro) : x = 0 ∧ y = 0 ∧ z = 0 := by
  obtain ⟨w, hw, h2⟩ : ∃ w : Fin 3 → ℝ, (w = Ro 2 ∨ w = -Ro 2) ∧ 0 ≤ w 2 := by
    rcases le_total 0 (Ro 2 2) with h2 | h2
    · exact ⟨_, .inl rfl, h2⟩
    · exact ⟨_, .inr rfl, by simpa using h2⟩
  refine cayley_eq_zero_of_noFit hv hrows hRo hw (hg _ ?_ (by simpa [rdot] using h2)) hx h
  intro h0
  simp only [Prod.mk_eq_zero] at h0
  have h1 : Ro 2 = 0 := by
    have : w = 0 := by ext i; fin_cases i; exacts [h0.1, h0.2.1, h0.2.2]
    rcases hw with rfl | rfl
    · exact this
    · exact neg_eq_zero.mp this
  have := congrFun (congrFun ((mem_orthogonalGroup_iff (Fin 3) ℝ).mp hRo.1) 2) 2
  rw [Matrix.mul_apply] at this
  simp [h1] at this

/-- The same for two rotations. The trace of a rotation by the angle `θ` is `1 + 2 cos θ`, so the hypothesis says `tan (θ / 2) ≤ 1 / D.R`
for the angle `θ` of the relative rotation. -/
theorem eq_of_shadowFits {D : Dat} {L : ℕ} {vs : List V3} (hv : Scaled v L vs) (hrows : rowsOk D.tab vs = true)
    (hg : Good D [(0, 0, 1)]) (hR : 0 < D.R) {Ri Ro : Matrix (Fin 3) (Fin 3) ℝ} (hRi : Ri ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hRo : Ro ∈ specialOrthogonalGroup (Fin 3) ℝ) (hnear : (3 * (D.R : ℝ) ^ 2 - 1) / ((D.R : ℝ) ^ 2 + 1) ≤ (Roᵀ * Ri).trace)
    {o : EuclideanSpace ℝ (Fin 2)} (h : ShadowFits v Ri o Ro) : Ri = Ro := by
  have hR' : (0 : ℝ) < D.R := by exact_mod_cast hR
  have hO' : Ro * Roᵀ = 1 := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hRo.1
  have hT : Roᵀ ∈ specialOrthogonalGroup (Fin 3) ℝ := by
    rw [mem_specialOrthogonalGroup_iff] at hRo ⊢
    exact ⟨(mem_orthogonalGroup_iff (Fin 3) ℝ).mpr (by simpa using (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hRo.1),
      by rw [det_transpose, hRo.2]⟩
  obtain ⟨x, y, z, hx, hA⟩ := exists_cayleyMatrix_of_trace_ge (Roᵀ * Ri) (mul_mem hT hRi) (1 / (D.R : ℝ) ^ 2) (by positivity)
    (by convert hnear using 1; field_simp)
  have e : Ri = Ro * cayleyMatrix x y z := by rw [← hA, ← Matrix.mul_assoc, hO', Matrix.one_mul]
  rw [e] at h
  have hx' : (D.R : ℝ) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hx
    linarith
  obtain ⟨rfl, rfl, rfl⟩ := cayley_eq_zero_of_shadowFits hv hrows hg hRo hx' h
  rw [e, cayleyMatrix_zero, Matrix.mul_one]

end MinimalityExtra.NearCover
