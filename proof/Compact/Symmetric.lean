module

public import Compact.Quaternion
public import Compact.Group

@[expose] public section

/-!
# The reduction for solids with symmetries

Let `G` be a group of symmetries of the vertices (`Acts`). Then each pose is equivalent to one in the domain of the checker (`exists_pose`):

* an element of `G` and a factor, perhaps a negative one, bring the view into the form `(1, p, q)` in the domain (`Symmetry.View`);
* the group acts on the relative rotations at a fixed view `n` by `R ↦ R g`, if `g` is a rotation, and else by `R ↦ F R g`, where `F` is the reflection along `n` (`act`).
  This changes neither the inequalities nor the determinant. No rotation in the orbit has a larger trace than some `R`, and this `R` lies in the cell;
* the quaternion of the rotation is scaled so that it is in one of the first `S.charts` charts.

`Symmetry.Reduces` has what depends on the group. `s3_reduces` and `td_reduces` prove it for the two groups of integer matrices.
-/

namespace Compact

open scoped Matrix

variable {J J' : Type*} {V : J → Fin 3 → ℝ} {r : ℝ → ℝ → Prop} {G : Set (Matrix (Fin 3) (Fin 3) ℝ)} {g h : Matrix (Fin 3) (Fin 3) ℝ}

/-! ### Operations that respect the inequalities -/

theorem InsideM.smul {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : InsideM r V n R) {c : ℝ} (hc : c ≠ 0) : InsideM r V (c • n) R := by
  obtain ⟨τ, h⟩ := h
  refine ⟨τ, fun d hd => h d ?_⟩
  rw [dotProduct_smul, smul_eq_mul] at hd
  exact (mul_eq_zero.mp hd).resolve_left hc

/-- Only the set of the vertices matters. -/
theorem InsideM.congr {V' : J' → Fin 3 → ℝ} (h1 : ∀ i', ∃ i, V i = V' i') (h2 : ∀ i, ∃ i', V' i' = V i) {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (h : InsideM r V n R) : InsideM r V' n R := by
  obtain ⟨τ, h⟩ := h
  refine ⟨τ, fun d hd hd0 i' => ?_⟩
  obtain ⟨i, hi⟩ := h1 i'
  obtain ⟨j, hj⟩ := h d hd hd0 i
  obtain ⟨j', hj'⟩ := h2 j
  exact ⟨j', by rw [← hi, hj']; exact hj⟩

/-- Move everything with an orthogonal matrix. -/
theorem InsideM.conj {n : Fin 3 → ℝ} {R g : Matrix (Fin 3) (Fin 3) ℝ} (hg : g * gᵀ = 1) (h : InsideM r V n R) : InsideM r (fun j => g *ᵥ V j) (g *ᵥ n) (g * R * gᵀ) := by
  obtain ⟨τ, h⟩ := h
  have hdot : ∀ d x : Fin 3 → ℝ, d ⬝ᵥ (g *ᵥ x) = (gᵀ *ᵥ d) ⬝ᵥ x := fun d x => by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  refine ⟨g *ᵥ τ, fun d hd hd0 i => ?_⟩
  obtain ⟨j, hj⟩ := h (gᵀ *ᵥ d) (by rw [← hdot, hd]) (fun h0 => hd0 (by rw [← Matrix.one_mulVec d, ← hg, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero])) i
  refine ⟨j, ?_⟩
  have e : (g * R * gᵀ) *ᵥ (g *ᵥ V i) = g *ᵥ (R *ᵥ V i) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, mul_eq_one_comm.mp hg, Matrix.mul_one, Matrix.mulVec_mulVec]
  rw [e, hdot, hdot, hdot]
  exact hj

theorem InsideM.move (hG : IsFiniteGroup G) (hV : Acts G V) {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : InsideM r V n R) (hg : g ∈ G) :
    InsideM r V (g *ᵥ n) (g * R * gᵀ) := by
  refine (h.conj (hG.orth g hg)).congr (fun i' => ?_) (fun i => (hV g hg i).imp fun _ e => e.symm)
  obtain ⟨i, hi⟩ := hV _ (hG.inv g hg) i'
  exact ⟨i, by rw [← hi, Matrix.mulVec_mulVec, hG.orth g hg, Matrix.one_mulVec]⟩

theorem conj_mem {R g : Matrix (Fin 3) (Fin 3) ℝ} (hg : g * gᵀ = 1) (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : g * R * gᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hR ⊢
  constructor
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc gᵀ, mul_eq_one_comm.mp hg, Matrix.one_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc R, hR.1, Matrix.one_mul, hg]
  · rw [Matrix.det_mul_right_comm, Matrix.det_mul, hg, Matrix.det_one, hR.2, one_mul]

/-! ### The action at a fixed view -/

/-- The reflection along `n`. -/
noncomputable def refl (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := 1 - (2 / (n ⬝ᵥ n)) • Matrix.vecMulVec n n

open Classical in
/-- The left factor in the action: a reflection for elements with determinant -1. -/
noncomputable def lfac (n : Fin 3 → ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := if g.det = 1 then 1 else refl n

/-- The action of the group on the relative rotations at the view `n`. -/
noncomputable def act (n : Fin 3 → ℝ) (R g : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := lfac n g * R * g

theorem refl_mul_self {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n ≠ 0) : refl n * refl n = 1 := by
  have h : Matrix.vecMulVec n n * Matrix.vecMulVec n n = (n ⬝ᵥ n) • Matrix.vecMulVec n n := by
    rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  simp only [refl, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]
  rw [div_mul_cancel₀ _ hn]
  module

theorem act_act (hG : IsFiniteGroup G) {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n ≠ 0) (R : Matrix (Fin 3) (Fin 3) ℝ) (hg : g ∈ G) (hh : h ∈ G) :
    act n (act n R g) h = act n R (g * h) := by
  have e : lfac n h * lfac n g = lfac n (g * h) := by
    unfold lfac
    rw [Matrix.det_mul]
    rcases hG.det_eq hg with e | e <;> rcases hG.det_eq hh with e' | e' <;> norm_num [e, e', refl_mul_self hn]
  simp only [act, ← e, Matrix.mul_assoc]

theorem refl_transpose (n : Fin 3 → ℝ) : (refl n)ᵀ = refl n := by
  simp [refl, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_vecMulVec]

theorem det_refl {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n ≠ 0) : (refl n).det = -1 := by
  have h : ∀ c : ℝ, (1 - c • Matrix.vecMulVec n n).det = 1 - c * (n ⬝ᵥ n) := by
    intro c
    rw [Matrix.det_fin_three]
    simp [Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three]
    ring
  rw [refl, h, div_mul_cancel₀ _ hn]
  norm_num

theorem act_mem (hG : IsFiniteGroup G) {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n ≠ 0) {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hg : g ∈ G) :
    act n R g ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hR ⊢
  have hP : g ∈ Matrix.orthogonalGroup (Fin 3) ℝ := (Matrix.mem_orthogonalGroup_iff _ _).mpr (hG.orth g hg)
  have hF : refl n ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, refl_transpose, refl_mul_self hn]
  unfold act lfac
  refine ⟨Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ hR.1) hP, ?_⟩
  · split_ifs
    exacts [Submonoid.one_mem _, hF]
  · rw [Matrix.det_mul, Matrix.det_mul, hR.2]
    rcases hG.det_eq hg with h | h <;> norm_num [h, det_refl hn]

theorem InsideM.act (hV : Acts G V) {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : InsideM r V n R) (hg : g ∈ G) : InsideM r V n (act n R g) := by
  obtain ⟨τ, h⟩ := h
  refine ⟨τ, fun d hd hd0 i => ?_⟩
  obtain ⟨i', hi'⟩ := hV g hg i
  have e : ∀ x, d ⬝ᵥ (lfac n g *ᵥ x) = d ⬝ᵥ x := by
    intro x
    unfold lfac
    split_ifs
    · rw [Matrix.one_mulVec]
    · simp [refl, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_sub, dotProduct_smul, hd]
  rw [Compact.act, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, hi']
  exact h d hd hd0 i'

/-- Some element of the orbit has the largest trace. -/
theorem exists_act_max (hG : IsFiniteGroup G) {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n ≠ 0) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ g ∈ G, ∀ h ∈ G, (Compact.act n (Compact.act n R g) h).trace ≤ (Compact.act n R g).trace := by
  obtain ⟨g, hg, h⟩ := hG.finite.exists_maximalFor (fun g => (Compact.act n R g).trace) _ ⟨1, hG.one⟩
  exact ⟨g, hg, fun k hk => act_act hG hn R hg hk ▸ (le_total _ _).elim id (h (hG.mul g hg k hk))⟩

/-! ### The cell -/

theorem det_turnMat {α : Type*} [CommRing α] (q₀ : α) (u : Fin 3 → α) : (turnMat q₀ u).det = (q₀ ^ 2 + u ⬝ᵥ u) ^ 3 := by
  rw [Matrix.det_fin_three]; simp [turnMat, dotProduct, Fin.sum_univ_three]; ring

theorem trace_turnMat (q₀ : ℝ) (u : Fin 3 → ℝ) : (turnMat q₀ u).trace = 4 * q₀ ^ 2 - qsq q₀ u := by
  simp [turnMat, Matrix.trace, Fin.sum_univ_three, qsq, dotProduct]; ring

/-- The trace of a product, in terms of the scalar part of the product of the quaternions. -/
theorem trace_mul_turnMat (q₀ m₀ : ℝ) (u m : Fin 3 → ℝ) : (turnMat q₀ u * turnMat m₀ m).trace = 4 * (q₀ * m₀ - u ⬝ᵥ m) ^ 2 - qsq q₀ u * qsq m₀ m := by
  simp [turnMat, Matrix.trace, Fin.sum_univ_three, qsq, dotProduct]; ring

theorem refl_mul_turnMat {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n ≠ 0) (q₀ : ℝ) (u : Fin 3 → ℝ) :
    (n ⬝ᵥ n) • (refl n * turnMat q₀ u) = -turnMat (-(n ⬝ᵥ u)) (q₀ • n + n ⨯₃ u) := by
  have h : (n ⬝ᵥ n) • refl n = -turnMat 0 n := by
    rw [refl, smul_sub, smul_smul, mul_div_cancel₀ _ hn]
    ext i j; fin_cases i <;> fin_cases j <;> simp [turnMat, dotProduct, Fin.sum_univ_three, Matrix.vecMulVec_apply] <;> ring
  rw [← Matrix.smul_mul, h, Matrix.neg_mul]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [turnMat, Matrix.mul_apply, dotProduct, Fin.sum_univ_three, crossProduct] <;> ring

theorem real_smul (k : ℤ) (g : Matrix (Fin 3) (Fin 3) ℤ) : real (k • g) = (k : ℝ) • real g := by
  ext i j; simp only [real, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, eq_intCast]

theorem real_turnMat (m₀ : ℤ) (m : Pt) : real (turnMat m₀ ![m.1, m.2.1, m.2.2]) = turnMat (m₀ : ℝ) (vec m) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [turnMat, vec]

/-- No element of the orbit of `R` at the view `n` has a larger trace. -/
def IsMax (G : Set (Matrix (Fin 3) (Fin 3) ℝ)) (n : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop := ∀ g ∈ G, (act n R g).trace ≤ R.trace

section
variable {n u m : Fin 3 → ℝ} {q₀ m₀ : ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}

/-- The inequality for a rotation `g` with the quaternion `(m₀, m)`. -/
theorem IsMax.turn (h : IsMax G n R) (hq : 0 < qsq q₀ u) (hR : qsq q₀ u • R = turnMat q₀ u) (hg : g ∈ G) (hd : g.det = 1) (hm : 0 ≤ qsq m₀ m)
    (he : qsq m₀ m • g = turnMat m₀ m) : (q₀ * m₀ - u ⬝ᵥ m) ^ 2 ≤ qsq m₀ m * q₀ ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h g hg) hq.le) hm
  have t2 := trace_mul_turnMat q₀ m₀ u m
  have t1 := trace_turnMat q₀ u
  rw [← hR, Matrix.trace_smul, smul_eq_mul] at t1
  rw [← he, ← hR, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at t2
  rw [act, lfac, ite_eq_left hd, Matrix.one_mul, t2, t1] at h1
  linarith

/-- For `g` and its inverse together. Here `k` is the length of the quaternion. -/
theorem IsMax.turn_abs (h : IsMax G n R) (hq : 0 < qsq q₀ u) (hR : qsq q₀ u • R = turnMat q₀ u) (hg : g ∈ G) (hg' : gᵀ ∈ G) (hd : g.det = 1) {k : ℝ} (hk : 0 ≤ k)
    (hm : qsq m₀ m = k ^ 2) (he : k ^ 2 • g = turnMat m₀ m) : |u ⬝ᵥ m| ≤ (k - m₀) * |q₀| := by
  have h1 := h.turn hq hR hg hd (hm ▸ sq_nonneg k) (hm ▸ he)
  have e2 : qsq m₀ (-m) = k ^ 2 := by rw [← hm]; simp [qsq]
  have h2 := h.turn hq hR hg' (by rw [Matrix.det_transpose, hd]) (m := -m) (e2 ▸ sq_nonneg k) (by
    rw [e2, ← Matrix.transpose_smul, he]
    ext i j; fin_cases i <;> fin_cases j <;> simp [turnMat] <;> ring)
  rw [hm, ← mul_pow] at h1
  rw [e2, ← mul_pow, dotProduct_neg, sub_neg_eq_add] at h2
  have a1 := abs_le.mp (abs_le_of_sq_le_sq (by rwa [mul_pow, sq_abs, ← mul_pow]) (by positivity) : |q₀ * m₀ - u ⬝ᵥ m| ≤ k * |q₀|)
  have a2 := abs_le.mp (abs_le_of_sq_le_sq (by rwa [mul_pow, sq_abs, ← mul_pow]) (by positivity) : |q₀ * m₀ + u ⬝ᵥ m| ≤ k * |q₀|)
  rw [abs_le]
  rcases abs_cases q₀ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at a1 a2 ⊢ <;> constructor <;> linarith

/-- The inequality for `g = -M`, where `M` is the rotation with the quaternion `(m₀, m)`. -/
theorem IsMax.flip (h : IsMax G n R) (hn : 0 < n ⬝ᵥ n) (hq : 0 < qsq q₀ u) (hR : qsq q₀ u • R = turnMat q₀ u) (hg : g ∈ G) (hd : g.det = -1) (hm : 0 ≤ qsq m₀ m)
    (he : qsq m₀ m • g = -turnMat m₀ m) : (q₀ * (n ⬝ᵥ m) + u ⬝ᵥ (m₀ • n + m ⨯₃ n)) ^ 2 ≤ qsq m₀ m * q₀ ^ 2 * (n ⬝ᵥ n) := by
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h g hg) hq.le) hn.le) hm
  have t1 := trace_turnMat q₀ u
  rw [← hR, Matrix.trace_smul, smul_eq_mul] at t1
  have t2 := trace_mul_turnMat (-(n ⬝ᵥ u)) m₀ (q₀ • n + n ⨯₃ u) m
  have e : turnMat (-(n ⬝ᵥ u)) (q₀ • n + n ⨯₃ u) * turnMat m₀ m = (qsq m₀ m * (qsq q₀ u * (n ⬝ᵥ n))) • (refl n * R * g) := by
    rw [← neg_neg (turnMat (-(n ⬝ᵥ u)) _), ← refl_mul_turnMat hn.ne', ← hR, ← neg_neg (turnMat m₀ m), ← he]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_neg, smul_smul]
    congr 1; ring
  rw [e, Matrix.trace_smul, smul_eq_mul] at t2
  have hq2 : qsq (-(n ⬝ᵥ u)) (q₀ • n + n ⨯₃ u) = (n ⬝ᵥ n) * qsq q₀ u := by
    simp [qsq, dotProduct, Fin.sum_univ_three, crossProduct]; ring
  have hs2 : -(n ⬝ᵥ u) * m₀ - (q₀ • n + n ⨯₃ u) ⬝ᵥ m = -(q₀ * (n ⬝ᵥ m) + u ⬝ᵥ (m₀ • n + m ⨯₃ n)) := by
    simp [dotProduct, Fin.sum_univ_three, crossProduct]; ring
  rw [hq2, hs2, neg_sq] at t2
  rw [act, lfac, ite_eq_right (by rw [hd]; norm_num), t1] at h1
  linarith

end

/-! ### The reduction -/

/-- The parts of the reduction that depend on the group. -/
structure Symmetry.Reduces (S : Symmetry) (G : Set (Matrix (Fin 3) (Fin 3) ℝ)) : Prop where
  group : IsFiniteGroup G
  low : -1 ≤ S.low
  /-- Each view has the form `(1, p, q)` in the domain, up to a symmetry and a factor of any sign. -/
  view : ∀ n : Fin 3 → ℝ, n ≠ 0 → ∃ g ∈ G, ∃ c p q : ℝ, c ≠ 0 ∧ S.View p q ∧ c • (g *ᵥ n) = ![1, p, q]
  /-- The rotation with the largest trace in its orbit is in the cell. -/
  cell : ∀ {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}, 0 < n ⬝ᵥ n → IsMax G n R → ∀ {q₀ : ℝ} {u : Fin 3 → ℝ}, 0 < qsq q₀ u → qsq q₀ u • R = turnMat q₀ u → Cell S.rad S.walls n q₀ u
  /-- The quaternions of the cell are in the charts. -/
  chart : ∀ {n : Fin 3 → ℝ} {q₀ : ℝ} {u : Fin 3 → ℝ}, 0 < qsq q₀ u → Cell S.rad S.walls n q₀ u → InChart S.charts q₀ u

/-- **Each pose is equivalent to one in the domain of the checker.** The view there is a multiple of `g n`, and the relative rotation is `act ![1, p, q] (g R gᵀ) h`, for two symmetries `g` and `h`. -/
theorem exists_pose {S : Symmetry} (hS : S.Reduces G) (hV : Acts G V) (hr : Homogeneous r) {n : Fin 3 → ℝ} (hn : n ≠ 0) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h : InsideM r V n R) :
    ∃ g ∈ G, ∃ h ∈ G, ∃ p q : ℝ, (∃ l : ℝ, l • (g *ᵥ n) = ![1, p, q]) ∧ S.View p q ∧ ∃ c < S.charts, ∃ x y z : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ |z| ≤ 1 ∧
      Cell S.rad S.walls ![1, p, q] (tq c 1 x y z) (uv c 1 x y z) ∧ Inside r V ![1, p, q] (tq c 1 x y z) (uv c 1 x y z) ∧ 0 < qsq (tq c 1 x y z) (uv c 1 x y z) ∧
      qsq (tq c 1 x y z) (uv c 1 x y z) • act ![1, p, q] (g * R * gᵀ) h = turnMat (tq c 1 x y z) (uv c 1 x y z) := by
  have hG := hS.group
  obtain ⟨g, hg, l, p, q, hl, hd, hv⟩ := hS.view n hn
  have h1 := (h.move hG hV hg).smul hl
  rw [hv] at h1
  have hn2 : 0 < (![1, p, q] : Fin 3 → ℝ) ⬝ᵥ ![1, p, q] := by
    simp [dotProduct, Fin.sum_univ_three]; nlinarith [mul_self_nonneg p, mul_self_nonneg q]
  obtain ⟨k, hk, hmax⟩ := exists_act_max hG hn2.ne' (g * R * gᵀ)
  obtain ⟨q₀, u, hpos, hQ⟩ := exists_quaternion _ (act_mem hG hn2.ne' (conj_mem (hG.orth g hg) hR) hk)
  have hcell := hS.cell hn2 hmax hpos hQ
  obtain ⟨c, hc, x, y, z, hx, hy, hz, ⟨m, e1, e2⟩, hpos, hQ⟩ := (hS.chart hpos hcell).pose hpos hQ
  have hcell := hcell.scale 1 m
  rw [one_smul, e1, e2] at hcell
  exact ⟨g, hg, k, hk, p, q, ⟨l, hv⟩, hd, c, hc, x, y, z, hx, hy, hz, hcell, (h1.act hV hk).inside hr hpos hQ, hpos, hQ⟩

/-! ### The inequalities for groups of integer matrices -/

/-- The length of the quaternion of an integer matrix `g` follows from the factor `k`: `k g` is the matrix of the quaternion. -/
theorem qsq_of_smul {g : Matrix (Fin 3) (Fin 3) ℝ} (k m₀ : ℝ) (m : Fin 3 → ℝ) (hd : k ^ 3 * g.det = |k| ^ 3) (e : k • g = turnMat m₀ m) : qsq m₀ m = |k| := by
  have h := congrArg Matrix.det e
  rw [det_turnMat, Matrix.det_smul, Fintype.card_fin, hd] at h
  exact ((pow_left_inj₀ (abs_nonneg k) (qsq_nonneg m₀ m) three_ne_zero).mp h).symm

/-- **The rotation with the largest trace is in the cell**, if the list has the symmetries of the inequalities. -/
theorem cell_of_isMax {L : List (Matrix (Fin 3) (Fin 3) ℤ)} (hL : IsIntegerGroup L) {W : List Wall} (hW : ∀ w ∈ W, w.In L) {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hn : 0 < n ⬝ᵥ n) (h : IsMax (reals L) n R) {q₀ : ℝ} {u : Fin 3 → ℝ} (hq : 0 < qsq q₀ u) (hR : qsq q₀ u • R = turnMat q₀ u) : Cell 2 W n q₀ u := by
  have hG := hL.isFiniteGroup
  intro w hw
  have hin := hW w hw
  -- the determinant of an integer matrix `g` from the sign of `k`
  have hs : ∀ {g : Matrix (Fin 3) (Fin 3) ℝ} {k m₀ : ℝ} {m : Fin 3 → ℝ}, g ∈ reals L → k ≠ 0 → k • g = turnMat m₀ m → k ^ 3 * g.det = |k| ^ 3 := fun {g k m₀ m} hg hk e => by
    have h1 := congrArg Matrix.det e
    rw [det_turnMat, Matrix.det_smul, Fintype.card_fin] at h1
    have h0 : 0 ≤ k ^ 3 * g.det := h1 ▸ pow_nonneg (qsq_nonneg m₀ m) 3
    rw [← abs_of_nonneg h0, abs_mul, abs_pow]
    rcases hG.det_eq hg with d | d <;> simp [d]
  cases w with
  | turn a k =>
    obtain ⟨rfl, ⟨g, hg, he⟩, -⟩ := hin
    have hg : real g ∈ reals L := ⟨g, hg, rfl⟩
    have e : (4 : ℝ) • real g = turnMat 1 (vec a) := by
      rw [← Int.cast_one, ← real_turnMat, ← he]
      ext i j; simp only [real, Matrix.map_apply, Matrix.smul_apply]; simp
    have d := hs hg (by norm_num) e
    have q := qsq_of_smul _ _ _ d e
    norm_num at d q
    have := h.turn_abs hq hR hg (hG.inv _ hg) (by linarith) (k := 2) (m₀ := 1) (m := vec a) (by norm_num) (by rw [q]; norm_num) (by rw [← e]; norm_num)
    show |vec a ⬝ᵥ u| ≤ ((1 : ℕ) : ℝ) * |q₀|
    rw [dotProduct_comm]
    exact this.trans_eq (by norm_num)
  | flip m₀ m k =>
    obtain ⟨rfl, g, hg, he⟩ := hin
    have hg : real g ∈ reals L := ⟨g, hg, rfl⟩
    have e : (-2 : ℝ) • real g = turnMat (m₀ : ℝ) (vec m) := by
      rw [← real_turnMat, ← neg_eq_iff_eq_neg.mpr he]
      ext i j; simp only [real, Matrix.map_apply, Matrix.neg_apply, Matrix.smul_apply]; simp
    have d := hs hg (by norm_num) e
    have q := qsq_of_smul _ _ _ d e
    norm_num at d q
    have := h.flip hn hq hR hg (by linarith) (m₀ := (m₀ : ℝ)) (m := vec m) (by rw [q]; norm_num) (by rw [q, ← e]; simp)
    rw [q] at this
    simpa only [Wall.Holds, Nat.cast_ofNat, Nat.cast_one, one_pow, mul_one] using this

/-! ### The two groups -/

/-- Each view has the form `(1, p, q)` with `-1 ≤ q ≤ p ≤ 1`, up to a permutation of the coordinates and a factor. -/
theorem exists_view_form (n : Fin 3 → ℝ) (hn : n ≠ 0) : ∃ (σ : Equiv.Perm (Fin 3)) (c p q : ℝ),
    c ≠ 0 ∧ -1 ≤ q ∧ q ≤ p ∧ p ≤ 1 ∧ c • (n ∘ σ) = ![1, p, q] := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => |n i|
  have h0 : n i ≠ 0 := by
    intro h
    apply hn
    funext k
    have := hi k
    rw [h, abs_zero] at this
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  have hb : ∀ k, -1 ≤ (n i)⁻¹ * n k ∧ (n i)⁻¹ * n k ≤ 1 := by
    intro k
    rw [← abs_le, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr h0), mul_one]
    exact hi k
  have key : ∀ σ : Equiv.Perm (Fin 3), σ 0 = i → (n i)⁻¹ * n (σ 2) ≤ (n i)⁻¹ * n (σ 1) →
      ∃ (σ : Equiv.Perm (Fin 3)) (c p q : ℝ), c ≠ 0 ∧ -1 ≤ q ∧ q ≤ p ∧ p ≤ 1 ∧ c • (n ∘ σ) = ![1, p, q] := by
    intro σ h1 h2
    refine ⟨σ, (n i)⁻¹, _, _, inv_ne_zero h0, (hb (σ 2)).1, h2, (hb (σ 1)).2, ?_⟩
    funext k
    fin_cases k <;> simp [h1, h0]
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 3), σ 0 = i := ⟨Equiv.swap 0 i, by simp⟩
  rcases le_total ((n i)⁻¹ * n (σ 2)) ((n i)⁻¹ * n (σ 1)) with h | h
  · exact key σ hσ h
  · exact key ((Equiv.swap (1 : Fin 3) 2).trans σ) (by simp [Equiv.swap_apply_of_ne_of_ne, hσ]) (by simpa using h)

theorem perms_mem (σ : Equiv.Perm (Fin 3)) : ∃ g ∈ Symmetry.perms, ∀ i j, g i j = if j = σ i then 1 else 0 := by
  have e : ∀ σ : Equiv.Perm (Fin 3), Matrix.of (fun i j => if j = σ i then (1 : ℤ) else 0) ∈ Symmetry.perms := by decide +kernel
  exact ⟨_, e σ, fun _ _ => rfl⟩

theorem perms_view (n : Fin 3 → ℝ) (hn : n ≠ 0) :
    ∃ g ∈ Symmetry.perms, ∃ c p q : ℝ, c ≠ 0 ∧ -1 ≤ q ∧ q ≤ p ∧ p ≤ 1 ∧ c • (real g *ᵥ n) = ![1, p, q] := by
  obtain ⟨σ, c, p, q, hc, hq, hqp, hp, e⟩ := exists_view_form n hn
  obtain ⟨g, hg, h⟩ := perms_mem σ
  refine ⟨g, hg, c, p, q, hc, hq, hqp, hp, ?_⟩
  rw [← e]; congr 1
  funext i; simp [Matrix.mulVec, dotProduct, h]

theorem s3_reduces : Symmetry.s3.Reduces (reals Symmetry.perms) where
  group := Symmetry.perms_group.isFiniteGroup
  cell := cell_of_isMax Symmetry.perms_group (by decide +kernel)
  low := by decide
  view n hn := by
    obtain ⟨g, hg, c, p, q, hc, hq, hqp, hp, hv⟩ := perms_view n hn
    have e : ((Symmetry.s3.low : ℤ) : ℝ) = -1 := by simp [Symmetry.s3]
    exact ⟨_, ⟨g, hg, rfl⟩, c, p, q, hc, ⟨by linarith, by linarith, hp, by linarith, fun _ => hqp, by simp [Symmetry.s3]⟩, hv⟩
  chart h _ := inChart_four h

/-- Up to a factor, an even number of changes of the sign makes all coordinates nonnegative. -/
theorem signs_view (n : Fin 3 → ℝ) : ∃ d ∈ Symmetry.signs, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ real d *ᵥ n = e • fun i => |n i| := by
  have key : ∀ d ∈ Symmetry.signs, ∀ e : ℝ, (e = 1 ∨ e = -1) → (∀ i, (d i i : ℝ) * n i = e * |n i|) →
      ∃ d ∈ Symmetry.signs, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ real d *ᵥ n = e • fun i => |n i| := fun d hd e he h => by
    refine ⟨d, hd, e, he, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, ← h i, Symmetry.signs_diag d hd, real, Matrix.diagonal_map (map_zero _), Matrix.mulVec_diagonal]
    simp
  rcases abs_cases (n 0) with ⟨h0, _⟩ | ⟨h0, _⟩ <;> rcases abs_cases (n 1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases (n 2) with ⟨h2, _⟩ | ⟨h2, _⟩
  · exact key !![1, 0, 0; 0, 1, 0; 0, 0, 1] (by decide +kernel) 1 (Or.inl rfl) (fun i => by fin_cases i <;> simp [h0, h1, h2])
  · exact key !![-1, 0, 0; 0, -1, 0; 0, 0, 1] (by decide +kernel) (-1) (Or.inr rfl) (fun i => by fin_cases i <;> simp [h0, h1, h2])
  · exact key !![-1, 0, 0; 0, 1, 0; 0, 0, -1] (by decide +kernel) (-1) (Or.inr rfl) (fun i => by fin_cases i <;> simp [h0, h1, h2])
  · exact key !![1, 0, 0; 0, -1, 0; 0, 0, -1] (by decide +kernel) 1 (Or.inl rfl) (fun i => by fin_cases i <;> simp [h0, h1, h2])
  · exact key !![1, 0, 0; 0, -1, 0; 0, 0, -1] (by decide +kernel) (-1) (Or.inr rfl) (fun i => by fin_cases i <;> simp [h0, h1, h2])
  · exact key !![-1, 0, 0; 0, 1, 0; 0, 0, -1] (by decide +kernel) 1 (Or.inl rfl) (fun i => by fin_cases i <;> simp [h0, h1, h2])
  · exact key !![-1, 0, 0; 0, -1, 0; 0, 0, 1] (by decide +kernel) 1 (Or.inl rfl) (fun i => by fin_cases i <;> simp [h0, h1, h2])
  · exact key !![1, 0, 0; 0, 1, 0; 0, 0, 1] (by decide +kernel) (-1) (Or.inr rfl) (fun i => by fin_cases i <;> simp [h0, h1, h2])

theorem td_reduces : Symmetry.td.Reduces (reals Symmetry.tetra) where
  group := Symmetry.tetra_group.isFiniteGroup
  cell := cell_of_isMax Symmetry.tetra_group (by decide +kernel)
  low := by decide
  view n hn := by
    obtain ⟨d, hd, e, he, h⟩ := signs_view n
    obtain ⟨g, hg, c, p, q, hc, _, hqp, hp, hv⟩ := perms_view (fun i => |n i|) fun h => hn (funext fun i => abs_eq_zero.mp (congrFun h i))
    have h0 : ∀ i, 0 ≤ (real g *ᵥ fun i => |n i|) i := fun i => by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (abs_nonneg _)
      exact Int.cast_nonneg (Symmetry.perms_nonneg g hg (i, j))
    have hq : 0 ≤ q := by
      have e0 : c * _ = 1 := congrFun hv 0
      have e2 : c * _ = q := congrFun hv 2
      have : 0 ≤ c := le_of_not_gt fun h => by nlinarith [h0 0]
      rw [← e2]; exact mul_nonneg this (h0 2)
    have e0 : ((Symmetry.td.low : ℤ) : ℝ) = 0 := by simp [Symmetry.td]
    refine ⟨_, ⟨g * d, ?_, rfl⟩, c * e, p, q, mul_ne_zero hc (by rcases he with rfl | rfl <;> norm_num),
      ⟨by linarith, by linarith, hp, by linarith, fun _ => hqp, by simp [Symmetry.td]⟩, ?_⟩
    · exact List.mem_flatMap.mpr ⟨d, hd, List.mem_map.mpr ⟨g, hg, rfl⟩⟩
    · rw [← hv, real, Matrix.map_mul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, smul_smul]
      congr 1
      rcases he with rfl | rfl <;> ring
  chart {n q₀ u} h hc := by
    have w : ∀ a ∈ [((1, 1, 1) : Pt), (-1, 1, 1), (1, -1, 1), (1, 1, -1)], |vec a ⬝ᵥ u| ≤ |q₀| := fun a ha => by
      simpa [Wall.Holds] using hc (.turn a) (List.mem_append_left _ (List.mem_map_of_mem (f := (Wall.turn · 1)) ha))
    have w0 := abs_le.mp (w (1, 1, 1) (by decide)); have w1 := abs_le.mp (w (-1, 1, 1) (by decide))
    have w2 := abs_le.mp (w (1, -1, 1) (by decide)); have w3 := abs_le.mp (w (1, 1, -1) (by decide))
    simp [vec, dotProduct, Fin.sum_univ_three] at w0 w1 w2 w3
    refine inChart_zero h (fun i => abs_le.mpr ?_) (by decide)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> constructor <;> linarith

end Compact

end
